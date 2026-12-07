module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max Kanovich, Tajana Ban Kirigin, Vivek
   Nigam, Andre Scedrov, Carolyn Talcott, "Timed Multiset Rewriting and the Verification of
   Time-Sensitive Distributed Systems", arXiv:1606.07886, https://arxiv.org/abs/1606.07886.
   Original paper copyright (c) 2016 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1606_07886.ComplexityEngine
public import Papers.arxiv_1606_07886.GroundPTS
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.Sort

/-!
# Executable General First-Order Delta-Configuration Checkers and Soundness

This module defines canonical bitstring-friendly representations (`RawFOFact`, `RawFODelta`,
`encConfig`) and executable boolean checkers (`isValidInitCfg`, `rawFOValid`, `rawFOCritical`,
`rawFOLazyStepWith`, `rawFOLazyStep`) for arbitrary finite first-order signatures `sig`, arbitrary
fact-size bounds `k`, arbitrary numeric bounds `Dmax`, and arbitrary finite lists of progressive
instantaneous rules and critical patterns, and proves full bidirectional soundness and completeness
against concrete `Configuration sig` lazy steps and `DeltaCritical`/`DeltaLazyStep`.
-/

public section

namespace Papers.arxiv_1606_07886

open Turing.MultiTapeTM

/-! ### General First-Order Fact, Configuration, and Raw Delta Encodings -/

/-- Raw bitstring-friendly representation of a `GroundFact sig`: predicate index and well-bracketed
preorder term list (`some fIdx` opens `f`, `none` closes `f`). -/
abbrev RawFOFact : Type := ℕ × List (Option ℕ)

/-- Raw representation of a first-order `δ`-configuration. -/
abbrev RawFODelta : Type := List RawFOFact × List (Option ℕ)

section FOEncoding

variable {sig : TypedSignature}

mutual
  /-- Preorder encoding of `GroundTerm sig.FunSym` into `List (Option ℕ)`. -/
  @[expose] noncomputable def encodeGroundTerm (sig : TypedSignature) [Fintype sig.FunSym] :
      GroundTerm sig.FunSym → List (Option ℕ)
    | .app f args =>
        some (Fintype.equivFin sig.FunSym f).val :: encodeGroundTerms sig args ++ [none]

  /-- Concatenated preorder encoding of a list of `GroundTerm sig.FunSym`. -/
  @[expose] noncomputable def encodeGroundTerms (sig : TypedSignature) [Fintype sig.FunSym] :
      List (GroundTerm sig.FunSym) → List (Option ℕ)
    | [] => []
    | t :: ts => encodeGroundTerm sig t ++ encodeGroundTerms sig ts
end

private noncomputable def parseGroundTerms (sig : TypedSignature) [Fintype sig.FunSym] :
    ℕ → List (Option ℕ) → Option (List (GroundTerm sig.FunSym) × List (Option ℕ))
  | 0, _ => none
  | _ + 1, [] => some ([], [])
  | _ + 1, none :: rest => some ([], none :: rest)
  | fuel + 1, some fIdx :: rest =>
      if h : fIdx < Fintype.card sig.FunSym then
        let f := (Fintype.equivFin sig.FunSym).symm ⟨fIdx, h⟩
        match parseGroundTerms sig fuel rest with
        | some (args, none :: rest₁) =>
            match parseGroundTerms sig fuel rest₁ with
            | some (ts, rest₂) => some (.app f args :: ts, rest₂)
            | none => none
        | _ => none
      else none

private theorem parseGroundTerms_encode_list (sig : TypedSignature) [Fintype sig.FunSym] :
    ∀ (fuel : ℕ) (ts : List (GroundTerm sig.FunSym)) (rest : List (Option ℕ)),
      (encodeGroundTerms sig ts).length + 1 ≤ fuel →
      (rest = [] ∨ ∃ r, rest = none :: r) →
      parseGroundTerms sig fuel (encodeGroundTerms sig ts ++ rest) = some (ts, rest) := by
  intro fuel
  induction fuel with
  | zero => intro ts rest hfuel _; omega
  | succ fuel ih =>
      intro ts rest hfuel hrest
      cases ts with
      | nil =>
          rcases hrest with rfl | ⟨r, rfl⟩ <;> rfl
      | cons t ts' =>
          cases t with
          | app f args =>
              simp only [encodeGroundTerms, encodeGroundTerm, List.cons_append, List.append_assoc,
                List.length_append, List.length_cons, List.length_nil] at hfuel ⊢
              have h1 := ih args (none :: (encodeGroundTerms sig ts' ++ rest)) (by omega)
                (Or.inr ⟨encodeGroundTerms sig ts' ++ rest, rfl⟩)
              have h2 := ih ts' rest (by omega) hrest
              have hlt : (Fintype.equivFin sig.FunSym f).val < Fintype.card sig.FunSym :=
                (Fintype.equivFin sig.FunSym f).isLt
              change (if h : (Fintype.equivFin sig.FunSym f).val < Fintype.card sig.FunSym then
                  match parseGroundTerms sig fuel
                      (encodeGroundTerms sig args ++
                        none :: (encodeGroundTerms sig ts' ++ rest)) with
                  | some (a, none :: r1) =>
                    match parseGroundTerms sig fuel r1 with
                    | some (b, r2) =>
                      some (.app ((Fintype.equivFin sig.FunSym).symm ⟨_, h⟩) a :: b, r2)
                    | none => none
                  | _ => none
                else none) = some (.app f args :: ts', rest)
              rw [dite_eq_left hlt, h1]
              dsimp only
              rw [h2]
              have hsymm : (Fintype.equivFin sig.FunSym).symm
                  ⟨(Fintype.equivFin sig.FunSym f).val, hlt⟩ = f :=
                Equiv.symm_apply_apply _ _
              dsimp only
              rw [hsymm]

theorem encodeGroundTerms_injective [Fintype sig.FunSym] :
    Function.Injective (encodeGroundTerms sig) := by
  intro ts₁ ts₂ heq
  let fuel := (encodeGroundTerms sig ts₁).length + (encodeGroundTerms sig ts₂).length + 1
  have h1 := parseGroundTerms_encode_list sig fuel ts₁ [] (by omega) (Or.inl rfl)
  have h2 := parseGroundTerms_encode_list sig fuel ts₂ [] (by omega) (Or.inl rfl)
  rw [List.append_nil] at h1 h2
  rw [heq] at h1
  have hsome : some (ts₁, ([] : List (Option ℕ))) = some (ts₂, []) := h1.symm.trans h2
  exact congrArg Prod.fst (Option.some.inj hsome)

theorem encodeGroundTerm_injective [Fintype sig.FunSym] :
    Function.Injective (encodeGroundTerm sig) := by
  intro t₁ t₂ h
  have hlist : encodeGroundTerms sig [t₁] = encodeGroundTerms sig [t₂] := by
    simp [encodeGroundTerms, h]
  exact List.singleton_injective (encodeGroundTerms_injective hlist)

/-- Raw encoding of a `GroundFact sig` into `RawFOFact`. -/
@[expose] noncomputable def encodeGroundFact (sig : TypedSignature) [Fintype sig.PredSym]
    [Fintype sig.FunSym] (F : GroundFact sig) : RawFOFact :=
  ((Fintype.equivFin sig.PredSym F.pred).val, encodeGroundTerms sig F.args)

theorem encodeGroundFact_injective [Fintype sig.PredSym] [Fintype sig.FunSym] :
    Function.Injective (encodeGroundFact sig) := by
  intro F₁ F₂ h
  simp only [encodeGroundFact, Prod.mk.injEq] at h
  have hp : F₁.pred = F₂.pred :=
    (Fintype.equivFin sig.PredSym).injective (Fin.ext h.1)
  have ha : F₁.args = F₂.args := encodeGroundTerms_injective h.2
  exact GroundFact.ext hp ha

/-- Canonical binary encoding of `RawFOFact`. -/
@[expose] def encRawFOFact : RawFOFact ↪ List Bool :=
  encPair encNat (encList (encOption encNat))

/-- Canonical binary encoding of `RawFODelta`. -/
@[expose] def encRawFODelta : RawFODelta ↪ List Bool :=
  encPair (encList encRawFOFact) (encList (encOption encNat))

/-- Total polynomial-time decoder for `encRawFODelta`. -/
@[expose] def decRawFODelta : Decoder encRawFODelta :=
  Decoder.pair
    (Decoder.list (Decoder.pair Decoder.nat (Decoder.list (Decoder.option Decoder.nat))))
    (Decoder.list (Decoder.option Decoder.nat))

/-- Raw `(globalTime, sortedFacts)` pair representing a concrete `Configuration sig`. -/
@[expose] noncomputable def toRawInitPairs [Fintype sig.PredSym] [Fintype sig.FunSym]
    [LinearOrder (GroundFact sig)] (S : Configuration sig) :
    ℕ × List (RawFOFact × ℕ) :=
  (S.globalTime, (sortedFacts S).map fun tf => (encodeGroundFact sig tf.fact, tf.time))

theorem toRawInitPairs_injective [Fintype sig.PredSym] [Fintype sig.FunSym]
    [LinearOrder (GroundFact sig)] :
    Function.Injective (toRawInitPairs (sig := sig)) := by
  intro S₁ S₂ h
  simp only [toRawInitPairs, Prod.mk.injEq] at h
  have ht : S₁.globalTime = S₂.globalTime := h.1
  have hf : sortedFacts S₁ = sortedFacts S₂ := by
    refine List.map_injective_iff.mpr ?_ h.2
    intro a b hab
    simp only [Prod.mk.injEq] at hab
    exact TimestampedFact.ext (encodeGroundFact_injective hab.1) hab.2
  have hm : S₁.toMultiset = S₂.toMultiset := by
    rw [← sortedFacts_coe S₁, ← sortedFacts_coe S₂, hf]
  rw [S₁.toMultiset_eq_singleton_add, S₂.toMultiset_eq_singleton_add, ht] at hm
  exact Configuration.ext ht (add_left_cancel hm)

/-- Canonical injective binary encoding of arbitrary `Configuration sig`. -/
@[expose] noncomputable def encConfig (sig : TypedSignature) [Fintype sig.PredSym]
    [Fintype sig.FunSym] [LinearOrder (GroundFact sig)] : Configuration sig ↪ List Bool :=
  (⟨toRawInitPairs, toRawInitPairs_injective⟩ : Configuration sig ↪ ℕ × List (RawFOFact × ℕ)).trans
    (encPair encNat (encList (encPair encRawFOFact encNat)))

end FOEncoding

/-! ### Bounded-Fact Finite Lookup and Raw First-Order Delta Validity -/

section FOValidation

variable (sig : TypedSignature)

theorem groundFact_eq_time_iff_pred {F : GroundFact sig} (hwt : GroundFact.WellTyped sig F) :
    F.pred = sig.timePred ↔ F = GroundFact.time sig := by
  constructor
  · intro hp
    have hlen : F.args.length = 0 := by
      have := hwt.length_args
      rw [hp, sig.timePred_args] at this
      exact this
    exact GroundFact.ext hp (List.eq_nil_of_length_eq_zero hlen)
  · intro h; subst h; rfl

variable [Fintype sig.PredSym] [Fintype sig.FunSym]

/-- Finite enumeration of all well-typed `GroundFact sig` of size `≤ k`. -/
@[expose] noncomputable def bfList (k : ℕ) : List (BoundedFact sig k) :=
  (Finset.univ : Finset (BoundedFact sig k)).toList

theorem mem_bfList {k : ℕ} (b : BoundedFact sig k) : b ∈ bfList sig k :=
  Finset.mem_toList.mpr (Finset.mem_univ b)

/-- Raw encoding of `GroundFact.time sig`. -/
@[expose] noncomputable def timeRaw : RawFOFact :=
  encodeGroundFact sig (GroundFact.time sig)

/-- Boolean check whether `f : RawFOFact` encodes a well-typed ground fact of size `≤ k`. -/
@[expose] noncomputable def isBoundedFactRaw (k : ℕ) (f : RawFOFact) : Bool :=
  (bfList sig k).any fun b => decide (encodeGroundFact sig b.val = f)

theorem isBoundedFactRaw_iff {k : ℕ} {f : RawFOFact} :
    isBoundedFactRaw sig k f = true ↔
      ∃ F : GroundFact sig, GroundFact.WellTyped sig F ∧ F.size ≤ k ∧
        encodeGroundFact sig F = f := by
  simp only [isBoundedFactRaw, List.any_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨b, -, rfl⟩
    exact ⟨b.val, b.property.1, b.property.2, rfl⟩
  · rintro ⟨F, hwt, hsz, rfl⟩
    exact ⟨⟨F, hwt, hsz⟩, mem_bfList sig _, rfl⟩

/-- Decode a `RawFOFact` back to `GroundFact sig` via `bfList sig k`. -/
@[expose] noncomputable def decodeBoundedFactRaw (k : ℕ) (f : RawFOFact) : GroundFact sig :=
  ((bfList sig k).find? fun b => decide (encodeGroundFact sig b.val = f)).elim
    (GroundFact.time sig) (·.val)

theorem decodeBoundedFactRaw_encode {k : ℕ} {F : GroundFact sig}
    (hwt : GroundFact.WellTyped sig F) (hsz : F.size ≤ k) :
    decodeBoundedFactRaw sig k (encodeGroundFact sig F) = F := by
  unfold decodeBoundedFactRaw
  cases hfind : (bfList sig k).find? (fun b => decide (encodeGroundFact sig b.val =
      encodeGroundFact sig F)) with
  | none =>
      exfalso
      have hnone := List.find?_eq_none.mp hfind ⟨F, hwt, hsz⟩ (mem_bfList sig _)
      simp at hnone
  | some b =>
      have hpred := List.find?_some hfind
      simp only [decide_eq_true_eq] at hpred
      exact encodeGroundFact_injective hpred

theorem encodeGroundFact_decodeBoundedFactRaw {k : ℕ} {f : RawFOFact}
    (hf : isBoundedFactRaw sig k f = true) :
    encodeGroundFact sig (decodeBoundedFactRaw sig k f) = f ∧
    GroundFact.WellTyped sig (decodeBoundedFactRaw sig k f) ∧
    (decodeBoundedFactRaw sig k f).size ≤ k := by
  obtain ⟨F, hwt, hsz, rfl⟩ := (isBoundedFactRaw_iff sig).mp hf
  rw [decodeBoundedFactRaw_encode sig hwt hsz]
  exact ⟨rfl, hwt, hsz⟩

/-- Boolean comparison `F₁ ≤ F₂` on `RawFOFact`s belonging to `bfList sig k`. -/
@[expose] noncomputable def leRawFOFact [LinearOrder (GroundFact sig)] (k : ℕ)
    (f₁ f₂ : RawFOFact) : Bool :=
  (bfList sig k).any fun b₁ =>
    decide (encodeGroundFact sig b₁.val = f₁) &&
      (bfList sig k).any fun b₂ =>
        decide (encodeGroundFact sig b₂.val = f₂) && decide (b₁.val ≤ b₂.val)

theorem leRawFOFact_encode_iff [LinearOrder (GroundFact sig)] {k : ℕ}
    {F₁ F₂ : GroundFact sig} (h₁ : GroundFact.WellTyped sig F₁ ∧ F₁.size ≤ k)
    (h₂ : GroundFact.WellTyped sig F₂ ∧ F₂.size ≤ k) :
    leRawFOFact sig k (encodeGroundFact sig F₁) (encodeGroundFact sig F₂) = true ↔ F₁ ≤ F₂ := by
  simp only [leRawFOFact, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨b₁, -, hb₁, b₂, -, hb₂, hle⟩
    rw [← encodeGroundFact_injective hb₁, ← encodeGroundFact_injective hb₂]
    exact hle
  · intro hle
    exact ⟨⟨F₁, h₁⟩, mem_bfList sig _, rfl, ⟨F₂, h₂⟩, mem_bfList sig _, rfl, hle⟩

/-- Boolean strict comparison `F₁ < F₂` on `RawFOFact`s belonging to `bfList sig k`. -/
@[expose] noncomputable def ltRawFOFact [LinearOrder (GroundFact sig)] (k : ℕ)
    (f₁ f₂ : RawFOFact) : Bool :=
  leRawFOFact sig k f₁ f₂ && !decide (f₁ = f₂)

/-- Boolean validity check for an initial configuration `(S₀, Dmax, k)`. -/
@[expose] noncomputable def isValidInitCfg [LinearOrder (GroundFact sig)]
    (Dmax k : ℕ) (S₀ : Configuration sig) : Bool :=
  let p := toRawInitPairs S₀
  p.2.all fun pt => decide (pt.2 ≤ p.1 + Dmax) && isBoundedFactRaw sig k pt.1

theorem isValidInitCfg_iff [LinearOrder (GroundFact sig)]
    {Dmax k : ℕ} {S₀ : Configuration sig} :
    isValidInitCfg sig Dmax k S₀ = true ↔ S₀.FutureBounded Dmax ∧ S₀.FactSizeBounded k := by
  simp only [isValidInitCfg, toRawInitPairs, List.all_eq_true, Bool.and_eq_true, List.mem_map]
  constructor
  · intro h
    refine ⟨fun tf htf => ?_, fun tf htf => ?_⟩
    · have hmem : tf ∈ sortedFacts S₀ := by
        rw [← Multiset.mem_coe, sortedFacts_coe]
        exact (S₀.mem_toMultiset_iff tf).mpr (Or.inr htf)
      exact of_decide_eq_true (h (encodeGroundFact sig tf.fact, tf.time) ⟨tf, hmem, rfl⟩).1
    · have hmem : tf ∈ sortedFacts S₀ := by
        rw [← Multiset.mem_coe, sortedFacts_coe]
        exact htf
      obtain ⟨F, -, hsz, heq⟩ :=
        (isBoundedFactRaw_iff sig).mp (h (encodeGroundFact sig tf.fact, tf.time) ⟨tf, hmem, rfl⟩).2
      rw [← encodeGroundFact_injective heq]
      exact hsz
  · rintro ⟨hfb, hsz⟩ ⟨f, t⟩ ⟨tf, htf, hft⟩
    cases hft
    have hm : tf ∈ S₀.toMultiset := by
      rw [← sortedFacts_coe]
      exact htf
    refine ⟨decide_eq_true ?_,
      (isBoundedFactRaw_iff sig).mpr ⟨tf.fact, S₀.toMultiset_wellTyped hm, hsz tf hm, rfl⟩⟩
    rcases (S₀.mem_toMultiset_iff tf).mp hm with rfl | hbody
    · exact Nat.le_add_right _ _
    · exact hfb tf hbody

/-- Boolean validity check for a `RawFODelta` of cardinality `m` with bounds `(Dmax, k)`. -/
@[expose] noncomputable def rawFOValid [LinearOrder (GroundFact sig)] (Dmax k m : ℕ)
    (W : RawFODelta) : Bool :=
  decide (W.1.length = m) &&
  decide (W.2.length = m - 1) &&
  W.1.all (isBoundedFactRaw sig k) &&
  decide (W.1.countP (fun f => decide (f = timeRaw sig)) = 1) &&
  W.2.all (fun d => d.isNone || decide (d.getD 0 ≤ Dmax)) &&
  (List.range (m - 1)).all (fun i =>
    !decide (W.2.getD i none = some 0) ||
      leRawFOFact sig k (W.1.getD i (0, [])) (W.1.getD (i + 1) (0, []))) &&
  decide (((W.2.drop (W.1.idxOf (timeRaw sig))).map (diffStep Dmax)).sum ≤ Dmax)

theorem rawFOValid_iff [LinearOrder (GroundFact sig)] {Dmax k m : ℕ} {W : RawFODelta} :
    rawFOValid sig Dmax k m W = true ↔
      W.1.length = m ∧
      W.2.length = m - 1 ∧
      (∀ f ∈ W.1, isBoundedFactRaw sig k f = true) ∧
      W.1.countP (fun f => decide (f = timeRaw sig)) = 1 ∧
      (∀ d ∈ W.2, d.isNone = true ∨ d.getD 0 ≤ Dmax) ∧
      (∀ i < m - 1, W.2.getD i none ≠ some 0 ∨
        leRawFOFact sig k (W.1.getD i (0, [])) (W.1.getD (i + 1) (0, [])) = true) ∧
      ((W.2.drop (W.1.idxOf (timeRaw sig))).map (diffStep Dmax)).sum ≤ Dmax := by
  simp only [rawFOValid, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, decide_eq_false_iff_not, List.all_eq_true, List.mem_range]
  tauto

/-- Project a typed `DeltaConfig sig Dmax` to `RawFODelta`. -/
@[expose] noncomputable def toRawFODelta {Dmax : ℕ} (W : DeltaConfig sig Dmax) : RawFODelta :=
  (W.facts.map (encodeGroundFact sig), W.diffs.map toRawDiff)

/-- Lift a valid `RawFODelta` back to `DeltaConfig sig Dmax`. -/
@[expose] noncomputable def ofRawFODelta [LinearOrder (GroundFact sig)] {Dmax k m : ℕ}
    (W : RawFODelta) (hW : rawFOValid sig Dmax k m W = true) : DeltaConfig sig Dmax where
  facts := W.1.map (decodeBoundedFactRaw sig k)
  diffs := W.2.map fun d =>
    match d with
    | none => .infty
    | some v => if h : v ≤ Dmax then .finite ⟨v, Nat.lt_succ_of_le h⟩ else .infty
  len_diffs := by
    have h := (rawFOValid_iff sig).mp hW
    simp [h.1, h.2.1]

theorem toRawFODelta_ofRawFODelta [LinearOrder (GroundFact sig)] {Dmax k m : ℕ}
    {W : RawFODelta} (hW : rawFOValid sig Dmax k m W = true) :
    toRawFODelta sig (ofRawFODelta sig W hW) = W := by
  have h := (rawFOValid_iff sig).mp hW
  simp only [toRawFODelta, ofRawFODelta, List.map_map]
  ext1
  · have h1 : W.1.map (encodeGroundFact sig ∘ decodeBoundedFactRaw sig k) = W.1.map id :=
      List.map_congr_left fun f hf => (encodeGroundFact_decodeBoundedFactRaw sig (h.2.2.1 f hf)).1
    simpa using h1
  · have h2 : W.2.map (toRawDiff ∘ fun d => match d with
        | none => .infty
        | some v => if h : v ≤ Dmax then .finite ⟨v, Nat.lt_succ_of_le h⟩ else .infty) =
        W.2.map id := by
      refine List.map_congr_left fun d hd => ?_
      cases d with
      | none => rfl
      | some v =>
          have hle : v ≤ Dmax := by
            rcases h.2.2.2.2.1 (some v) hd with hnone | hle
            · simp at hnone
            · exact hle
          simp only [Function.comp_def, dite_eq_left hle, toRawDiff_finite, id_eq]
    simpa using h2

theorem ofRawFODelta_toRawFODelta [LinearOrder (GroundFact sig)] {Dmax k m : ℕ}
    {D : DeltaConfig sig Dmax} (hsz : ∀ F ∈ D.facts, GroundFact.WellTyped sig F ∧ F.size ≤ k)
    (hD : rawFOValid sig Dmax k m (toRawFODelta sig D) = true) :
    ofRawFODelta sig (toRawFODelta sig D) hD = D := by
  ext1
  · simp only [ofRawFODelta, toRawFODelta, List.map_map]
    have h1 : D.facts.map (decodeBoundedFactRaw sig k ∘ encodeGroundFact sig) = D.facts.map id :=
      List.map_congr_left fun F hF => decodeBoundedFactRaw_encode sig (hsz F hF).1 (hsz F hF).2
    simpa using h1
  · simp only [ofRawFODelta, toRawFODelta, List.map_map]
    have h2 : D.diffs.map ((fun d => match d with
        | none => .infty
        | some v => if h : v ≤ Dmax then .finite ⟨v, Nat.lt_succ_of_le h⟩ else .infty) ∘
        toRawDiff) = D.diffs.map id := by
      refine List.map_congr_left fun d _ => ?_
      cases d with
      | infty => rfl
      | finite v =>
          simp only [Function.comp_def, toRawDiff_finite, dite_eq_left (Nat.le_of_lt_succ v.isLt)]
          rfl
    simpa using h2

/-! ### Non-Recursive Rank Sorting and Realization for General First-Order Pairs -/

/-- Strict lexicographic order on indexed `(RawFOFact, timestamp)` pairs. -/
@[expose] noncomputable def indexedFOPairLt [LinearOrder (GroundFact sig)] (k : ℕ)
    (a b : (RawFOFact × ℕ) × ℕ) : Bool :=
  decide (a.1.2 < b.1.2) ||
    (decide (a.1.2 = b.1.2) &&
      (ltRawFOFact sig k a.1.1 b.1.1 || (decide (a.1.1 = b.1.1) && decide (a.2 < b.2))))

private theorem indexedFOPairLt_irrefl [LinearOrder (GroundFact sig)] (k : ℕ)
    (a : (RawFOFact × ℕ) × ℕ) : indexedFOPairLt sig k a a = false := by
  simp [indexedFOPairLt, ltRawFOFact]

private theorem indexedFOPairLt_trans [LinearOrder (GroundFact sig)] {k : ℕ}
    {a b c : (RawFOFact × ℕ) × ℕ}
    (ha : isBoundedFactRaw sig k a.1.1 = true)
    (hb : isBoundedFactRaw sig k b.1.1 = true)
    (hc : isBoundedFactRaw sig k c.1.1 = true)
    (hab : indexedFOPairLt sig k a b = true)
    (hbc : indexedFOPairLt sig k b c = true) :
    indexedFOPairLt sig k a c = true := by
  have ha' := encodeGroundFact_decodeBoundedFactRaw sig ha
  have hb' := encodeGroundFact_decodeBoundedFactRaw sig hb
  have hc' := encodeGroundFact_decodeBoundedFactRaw sig hc
  simp only [indexedFOPairLt, ltRawFOFact, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, decide_eq_false_iff_not] at hab hbc ⊢
  rcases hab with h1 | ⟨ht1, h1⟩ <;> rcases hbc with h2 | ⟨ht2, h2⟩
  · exact Or.inl (lt_trans h1 h2)
  · exact Or.inl (ht2 ▸ h1)
  · exact Or.inl (ht1.symm ▸ h2)
  · right
    refine ⟨ht1.trans ht2, ?_⟩
    rcases h1 with ⟨hla, hna⟩ | ⟨hea, ha2⟩ <;> rcases h2 with ⟨hlb, hnb⟩ | ⟨heb, hb2⟩
    · rw [← ha'.1, ← hb'.1] at hla hna
      rw [← hb'.1, ← hc'.1] at hlb hnb
      rw [leRawFOFact_encode_iff sig ⟨ha'.2.1, ha'.2.2⟩ ⟨hb'.2.1, hb'.2.2⟩] at hla
      rw [leRawFOFact_encode_iff sig ⟨hb'.2.1, hb'.2.2⟩ ⟨hc'.2.1, hc'.2.2⟩] at hlb
      left
      refine ⟨?_, ?_⟩
      · rw [← ha'.1, ← hc'.1, leRawFOFact_encode_iff sig ⟨ha'.2.1, ha'.2.2⟩ ⟨hc'.2.1, hc'.2.2⟩]
        exact le_trans hla hlb
      · intro heq
        rw [← ha'.1, ← hc'.1] at heq
        have hd : decodeBoundedFactRaw sig k a.1.1 = decodeBoundedFactRaw sig k c.1.1 :=
          encodeGroundFact_injective heq
        have hab_eq : decodeBoundedFactRaw sig k a.1.1 = decodeBoundedFactRaw sig k b.1.1 :=
          le_antisymm hla (hd ▸ hlb)
        exact hna (congrArg (encodeGroundFact sig) hab_eq)
    · left; rw [← heb]; exact ⟨hla, hna⟩
    · left; rw [hea]; exact ⟨hlb, hnb⟩
    · right; exact ⟨hea.trans heb, lt_trans ha2 hb2⟩

private theorem indexedFOPairLt_trichotomy [LinearOrder (GroundFact sig)] {k : ℕ}
    {a b : (RawFOFact × ℕ) × ℕ}
    (ha : isBoundedFactRaw sig k a.1.1 = true)
    (hb : isBoundedFactRaw sig k b.1.1 = true)
    (hne : a ≠ b) :
    indexedFOPairLt sig k a b = true ∨ indexedFOPairLt sig k b a = true := by
  have ha' := encodeGroundFact_decodeBoundedFactRaw sig ha
  have hb' := encodeGroundFact_decodeBoundedFactRaw sig hb
  simp only [indexedFOPairLt, ltRawFOFact, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, decide_eq_false_iff_not]
  rcases lt_trichotomy a.1.2 b.1.2 with hlt | heq | hgt
  · exact Or.inl (Or.inl hlt)
  · by_cases hf : a.1.1 = b.1.1
    · rcases lt_trichotomy a.2 b.2 with h2 | h2 | h2
      · exact Or.inl (Or.inr ⟨heq, Or.inr ⟨hf, h2⟩⟩)
      · exfalso; apply hne; ext <;> simp_all
      · exact Or.inr (Or.inr ⟨heq.symm, Or.inr ⟨hf.symm, h2⟩⟩)
    · have hne_d : decodeBoundedFactRaw sig k a.1.1 ≠ decodeBoundedFactRaw sig k b.1.1 := by
        intro h; exact hf (by rw [← ha'.1, ← hb'.1, h])
      rcases lt_or_gt_of_ne hne_d with hlt | hgt
      · left; right; refine ⟨heq, Or.inl ⟨?_, hf⟩⟩
        rw [← ha'.1, ← hb'.1, leRawFOFact_encode_iff sig ⟨ha'.2.1, ha'.2.2⟩ ⟨hb'.2.1, hb'.2.2⟩]
        exact le_of_lt hlt
      · right; right; refine ⟨heq.symm, Or.inl ⟨?_, Ne.symm hf⟩⟩
        rw [← hb'.1, ← ha'.1, leRawFOFact_encode_iff sig ⟨hb'.2.1, hb'.2.2⟩ ⟨ha'.2.1, ha'.2.2⟩]
        exact le_of_lt hgt
  · exact Or.inr (Or.inl hgt)

/-- Non-recursive rank-based sort of `(RawFOFact, timestamp)` pairs by `(timestamp, fact)`. -/
@[expose] noncomputable def sortFOPairs [LinearOrder (GroundFact sig)] (k : ℕ)
    (L : List (RawFOFact × ℕ)) : List (RawFOFact × ℕ) :=
  let indexed := L.zipIdx
  (List.range L.length).map fun r =>
    ((indexed.find? fun x =>
      decide (indexed.countP (fun y => indexedFOPairLt sig k y x) = r)).getD (((0, []), 0), 0)).1

private theorem list_countP_le_of_imp {α : Type} {p q : α → Bool} {l : List α}
    (himp : ∀ z ∈ l, p z = true → q z = true) : l.countP p ≤ l.countP q := by
  induction l with
  | nil => simp
  | cons a t ih =>
      simp only [List.countP_cons]
      have iht := ih (fun z hz => himp z (List.mem_cons_of_mem _ hz))
      have ha := himp a (List.mem_cons_self ..)
      cases hp : p a <;> cases hq : q a <;> simp_all; omega

private theorem list_countP_lt_of_imp {α : Type} {p q : α → Bool} {l : List α}
    (himp : ∀ z ∈ l, p z = true → q z = true) {w : α} (hw : w ∈ l)
    (hp : p w = false) (hq : q w = true) : l.countP p < l.countP q := by
  induction l with
  | nil => cases hw
  | cons a t ih =>
      simp only [List.countP_cons]
      rcases List.mem_cons.mp hw with rfl | hwt
      · have hle := list_countP_le_of_imp (fun z hz => himp z (List.mem_cons_of_mem _ hz))
        simp [hp, hq]; omega
      · have hle : (if p a = true then 1 else 0) ≤ if q a = true then 1 else 0 := by
          have := himp a (List.mem_cons_self ..)
          cases hp' : p a <;> cases hq' : q a <;> simp_all
        have hlt := ih (fun z hz => himp z (List.mem_cons_of_mem _ hz)) hwt
        omega

private theorem list_countP_lt_length_of_mem_false {α : Type} {p : α → Bool} {l : List α}
    {w : α} (hw : w ∈ l) (hp : p w = false) : l.countP p < l.length := by
  have hlt := list_countP_lt_of_imp (p := p) (q := fun _ => true) (fun _ _ _ => rfl) hw hp rfl
  simpa using hlt

private theorem map_fst_zipIdx_fo {α : Type} (l : List α) : l.zipIdx.map Prod.fst = l := by
  apply List.ext_getElem (by simp)
  intro i hi _
  simp

private theorem nodup_zipIdx_fo {α : Type} (l : List α) : l.zipIdx.Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro ⟨i, hi⟩ ⟨j, hj⟩ heq
  have h2 := congrArg Prod.snd heq
  simp only [List.getElem_zipIdx, Nat.zero_add] at h2
  exact Fin.ext h2

theorem sortFOPairs_perm_and_sorted [LinearOrder (GroundFact sig)] {k : ℕ}
    {L : List (RawFOFact × ℕ)} (hbd : ∀ p ∈ L, isBoundedFactRaw sig k p.1 = true) :
    (sortFOPairs sig k L).Perm L ∧
    (sortFOPairs sig k L).Pairwise fun a b =>
      a.2 < b.2 ∨ (a.2 = b.2 ∧ leRawFOFact sig k a.1 b.1 = true) := by
  let indexed := L.zipIdx
  let rank : (RawFOFact × ℕ) × ℕ → ℕ := fun x => indexed.countP (fun y => indexedFOPairLt sig k y x)
  have hidx_bd : ∀ x ∈ indexed, isBoundedFactRaw sig k x.1.1 = true := by
    intro x hx
    have hmem : x.1 ∈ indexed.map Prod.fst := List.mem_map.mpr ⟨x, hx, rfl⟩
    rw [map_fst_zipIdx_fo] at hmem
    exact hbd _ hmem
  have hnodup : indexed.Nodup := nodup_zipIdx_fo L
  have hrank_lt : ∀ x ∈ indexed, rank x < L.length := fun x hx => by
    have := list_countP_lt_length_of_mem_false (p := fun y => indexedFOPairLt sig k y x)
      hx (indexedFOPairLt_irrefl sig k x)
    simpa [indexed, rank] using this
  have hrank_mono : ∀ {x y}, x ∈ indexed → y ∈ indexed → indexedFOPairLt sig k x y = true →
      rank x < rank y := fun {x y} hx hy hxy =>
    list_countP_lt_of_imp
      (fun z hz hzx => indexedFOPairLt_trans sig (hidx_bd z hz) (hidx_bd x hx) (hidx_bd y hy)
        hzx hxy)
      hx (indexedFOPairLt_irrefl sig k x) hxy
  have hrank_inj : ∀ {x y}, x ∈ indexed → y ∈ indexed → rank x = rank y → x = y := by
    intro x y hx hy heq
    by_contra hne
    rcases indexedFOPairLt_trichotomy sig (hidx_bd x hx) (hidx_bd y hy) hne with hxy | hyx
    · have := hrank_mono hx hy hxy; omega
    · have := hrank_mono hy hx hyx; omega
  have hnodup_ranks : (indexed.map rank).Nodup :=
    (List.nodup_map_iff_inj_on hnodup).mpr fun x hx y hy hxy => hrank_inj hx hy hxy
  have hperm_ranks : (indexed.map rank).Perm (List.range L.length) := by
    have hsub_fin : (indexed.map rank).toFinset ⊆ (List.range L.length).toFinset := by
      intro r hr
      rcases List.mem_map.mp (List.mem_toFinset.mp hr) with ⟨x, hx, rfl⟩
      exact List.mem_toFinset.mpr (List.mem_range.mpr (hrank_lt x hx))
    have hcard_eq : (indexed.map rank).toFinset.card = (List.range L.length).toFinset.card := by
      rw [List.toFinset_card_of_nodup hnodup_ranks,
        List.toFinset_card_of_nodup List.nodup_range]
      simp [indexed]
    have hfin_eq := Finset.eq_of_subset_of_card_le hsub_fin (le_of_eq hcard_eq.symm)
    rw [List.perm_ext_iff_of_nodup hnodup_ranks List.nodup_range]
    intro r
    simpa only [List.mem_toFinset] using Finset.ext_iff.mp hfin_eq r
  let sortedIdx : List ((RawFOFact × ℕ) × ℕ) :=
    (List.range L.length).map fun r =>
      (indexed.find? fun x => decide (rank x = r)).getD (((0, []), 0), 0)
  have hfind_spec : ∀ r < L.length,
      ∃ x ∈ indexed, rank x = r ∧ (indexed.find? fun y => decide (rank y = r)) = some x := by
    intro r hr
    have hmem : r ∈ indexed.map rank := hperm_ranks.mem_iff.mpr (List.mem_range.mpr hr)
    rcases List.mem_map.mp hmem with ⟨x, hx, hrx⟩
    cases hfind : indexed.find? (fun y => decide (rank y = r)) with
    | none =>
      exfalso
      have hfalse := List.find?_eq_none.mp hfind x hx
      simp [hrx] at hfalse
    | some y =>
      have hy_mem := List.mem_of_find?_eq_some hfind
      have hry : rank y = r :=
        of_decide_eq_true (List.find?_some (p := fun y => decide (rank y = r)) hfind)
      exact ⟨y, hy_mem, hry, rfl⟩
  have hsortedIdx_get : ∀ (r : ℕ) (hr : r < L.length),
      sortedIdx[r]'(by simp [sortedIdx, hr]) ∈ indexed ∧
        rank (sortedIdx[r]'(by simp [sortedIdx, hr])) = r := by
    intro r hr
    obtain ⟨x, hx, hrx, hfind⟩ := hfind_spec r hr
    have heq : sortedIdx[r]'(by simp [sortedIdx, hr]) = x := by simp [sortedIdx, hfind]
    rw [heq]; exact ⟨hx, hrx⟩
  have hnodup_s : sortedIdx.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro ⟨i, hi⟩ ⟨j, hj⟩ heq
    have hi' : i < L.length := by simpa [sortedIdx] using hi
    have hj' : j < L.length := by simpa [sortedIdx] using hj
    have hri := (hsortedIdx_get i hi').2
    have hrj := (hsortedIdx_get j hj').2
    exact Fin.ext (hri.symm.trans ((congrArg rank heq).trans hrj))
  have hperm_idx : sortedIdx.Perm indexed := by
    rw [List.perm_ext_iff_of_nodup hnodup_s hnodup]
    intro x
    constructor
    · intro hx
      rcases List.mem_iff_getElem.mp hx with ⟨r, hr, rfl⟩
      exact (hsortedIdx_get r (by simpa [sortedIdx] using hr)).1
    · intro hx
      have hr := hrank_lt x hx
      obtain ⟨y, hy, hry, hfind⟩ := hfind_spec (rank x) hr
      have hyx : y = x := hrank_inj hy hx hry
      exact List.mem_map.mpr ⟨rank x, List.mem_range.mpr hr, by simp [hfind, hyx]⟩
  have hsort_eq : sortFOPairs sig k L = sortedIdx.map Prod.fst := by
    simp [sortFOPairs, sortedIdx, rank, indexed, List.map_map]
  refine ⟨?_, ?_⟩
  · rw [hsort_eq, ← map_fst_zipIdx_fo L]
    exact hperm_idx.map Prod.fst
  · rw [hsort_eq, List.pairwise_iff_getElem]
    intro i j hi hj hij
    have hi' : i < L.length := by simpa [sortedIdx] using hi
    have hj' : j < L.length := by simpa [sortedIdx] using hj
    have hxi := hsortedIdx_get i hi'
    have hxj := hsortedIdx_get j hj'
    have hne : sortedIdx[i]'(by simp [sortedIdx, hi']) ≠
        sortedIdx[j]'(by simp [sortedIdx, hj']) := by
      intro heq; have := congrArg rank heq; omega
    have hlt : indexedFOPairLt sig k (sortedIdx[i]'(by simp [sortedIdx, hi']))
        (sortedIdx[j]'(by simp [sortedIdx, hj'])) = true := by
      rcases indexedFOPairLt_trichotomy sig (hidx_bd _ hxi.1) (hidx_bd _ hxj.1) hne with h | h
      · exact h
      · have := hrank_mono hxj.1 hxi.1 h; omega
    simp only [List.getElem_map]
    simp only [indexedFOPairLt, ltRawFOFact, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq] at hlt
    rcases hlt with h | ⟨ht, h⟩
    · exact Or.inl h
    · refine Or.inr ⟨ht, ?_⟩
      rcases h with ⟨hle, _⟩ | ⟨heq, _⟩
      · exact hle
      · have hmem : (sortedIdx[j]'(by simp [sortedIdx, hj'])).1 ∈ L := by
          have := hxj.1
          have hm : (sortedIdx[j]'(by simp [sortedIdx, hj'])).1 ∈ indexed.map Prod.fst :=
            List.mem_map.mpr ⟨_, this, rfl⟩
          simpa [indexed, map_fst_zipIdx_fo] using hm
        have hbj := hbd _ hmem
        rw [heq]
        obtain ⟨F, hwt, hsz, heqF⟩ := (isBoundedFactRaw_iff sig).mp hbj
        rw [← heqF]
        exact (leRawFOFact_encode_iff sig ⟨hwt, hsz⟩ ⟨hwt, hsz⟩).mpr le_rfl

/-- Compute the `RawFODelta` of a list of `(RawFOFact, timestamp)` pairs with threshold `Dmax`. -/
@[expose] noncomputable def deltaOfFOPairs [LinearOrder (GroundFact sig)] (Dmax k : ℕ)
    (L : List (RawFOFact × ℕ)) : RawFODelta :=
  let s := sortFOPairs sig k L
  let facts := s.map Prod.fst
  let diffs := (List.range (s.length - 1)).map fun i =>
    let t1 := (s.getD i ((0, []), 0)).2
    let t2 := (s.getD (i + 1) ((0, []), 0)).2
    let d := t2 - t1
    if decide (d ≤ Dmax) then some d else none
  (facts, diffs)

theorem deltaOfFOPairs_eq_toRawFODelta [LinearOrder (GroundFact sig)] {Dmax k : ℕ}
    (S : Configuration sig) (_hsz : S.FactSizeBounded k) (L : List (RawFOFact × ℕ))
    (hL_bd : ∀ pt ∈ L, isBoundedFactRaw sig k pt.1 = true)
    (hL_mult : Multiset.ofList (L.map fun pt =>
      (⟨decodeBoundedFactRaw sig k pt.1, pt.2⟩ : TimestampedFact (GroundFact sig))) =
        S.toMultiset) :
    deltaOfFOPairs sig Dmax k L = toRawFODelta sig (toDeltaConfig Dmax S) := by
  obtain ⟨hperm, hsorted⟩ := sortFOPairs_perm_and_sorted sig hL_bd
  let toTF : RawFOFact × ℕ → TimestampedFact (GroundFact sig) :=
    fun pt => ⟨decodeBoundedFactRaw sig k pt.1, pt.2⟩
  have hs_bd : ∀ pt ∈ sortFOPairs sig k L, isBoundedFactRaw sig k pt.1 = true :=
    fun pt hpt => hL_bd pt (hperm.mem_iff.mp hpt)
  have hcoe : ((sortFOPairs sig k L).map toTF : Multiset (TimestampedFact (GroundFact sig))) =
      S.toMultiset := by
    rw [← hL_mult]
    exact Multiset.coe_eq_coe.mpr (hperm.map toTF)
  have hpw : ((sortFOPairs sig k L).map toTF).Pairwise tfLe := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    have hi' : i < (sortFOPairs sig k L).length := by simpa using hi
    have hj' : j < (sortFOPairs sig k L).length := by simpa using hj
    have h := List.pairwise_iff_getElem.mp hsorted i j hi' hj' hij
    simp only [List.getElem_map, toTF, tfLe_iff]
    rcases h with hlt | ⟨heq, hle⟩
    · exact Or.inl hlt
    · refine Or.inr ⟨heq, ?_⟩
      have ha' := encodeGroundFact_decodeBoundedFactRaw sig (hs_bd _ (List.getElem_mem hi'))
      have hb' := encodeGroundFact_decodeBoundedFactRaw sig (hs_bd _ (List.getElem_mem hj'))
      rw [← leRawFOFact_encode_iff sig ⟨ha'.2.1, ha'.2.2⟩ ⟨hb'.2.1, hb'.2.2⟩,
        ha'.1, hb'.1]
      exact hle
  have hsf : (sortFOPairs sig k L).map toTF = sortedFacts S :=
    eq_sortedFacts_of_pairwise hcoe hpw
  have hlen : (sortFOPairs sig k L).length = (sortedFacts S).length := by
    simpa [List.length_map] using congrArg List.length hsf
  have hget : ∀ i (hi : i < (sortFOPairs sig k L).length),
      ((sortFOPairs sig k L)[i]'hi).2 = ((sortedFacts S)[i]'(hlen ▸ hi)).time := by
    intro i hi
    have heq : ((sortFOPairs sig k L).map toTF)[i]'(by simpa) =
        (sortedFacts S)[i]'(hlen ▸ hi) := by simp [hsf]
    simpa [toTF] using congrArg TimestampedFact.time heq
  ext1
  · simp only [deltaOfFOPairs, toRawFODelta, toDeltaConfig_facts, ← hsf, List.map_map]
    refine List.map_congr_left fun pt hpt => ?_
    exact (encodeGroundFact_decodeBoundedFactRaw sig (hs_bd pt hpt)).1.symm
  · simp only [deltaOfFOPairs, toRawFODelta, toDeltaConfig_diffs]
    apply List.ext_getElem
    · simp [length_adjDiffs, hlen]
    · intro i hi1 hi2
      have hi : i < (sortFOPairs sig k L).length - 1 := by simpa using hi1
      have hiS : i < (adjDiffs Dmax ((sortedFacts S).map TimestampedFact.time)).length := by
        simpa [length_adjDiffs, hlen] using hi
      rw [List.getElem_map, List.getElem_map, List.getElem_range, getElem_adjDiffs]
      have hg1 : ((sortFOPairs sig k L).getD i ((0, []), 0)).2 =
          ((sortedFacts S)[i]'(by rw [← hlen]; omega)).time := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
        exact hget i (by omega)
      have hg2 : ((sortFOPairs sig k L).getD (i + 1) ((0, []), 0)).2 =
          ((sortedFacts S)[i + 1]'(by rw [← hlen]; omega)).time := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
        exact hget (i + 1) (by omega)
      simp only [hg1, hg2, List.getElem_map]
      by_cases hle : ((sortedFacts S)[i + 1]'(by rw [← hlen]; omega)).time -
          ((sortedFacts S)[i]'(by rw [← hlen]; omega)).time ≤ Dmax
      · simp [hle, TruncDiff.ofNatSub_of_le, toRawDiff_finite]
      · simp [hle, TruncDiff.ofNatSub_of_gt, toRawDiff_infty]

/-- Canonical raw `δ`-configuration of an initial `Configuration sig`. -/
@[expose] noncomputable def rawFOInit [LinearOrder (GroundFact sig)] (Dmax k : ℕ)
    (S₀ : Configuration sig) : RawFODelta :=
  deltaOfFOPairs sig Dmax k (toRawInitPairs S₀).2

theorem rawFOInit_eq_toRawFODelta [LinearOrder (GroundFact sig)] {Dmax k : ℕ}
    {S₀ : Configuration sig} (hsz : S₀.FactSizeBounded k) :
    rawFOInit sig Dmax k S₀ = toRawFODelta sig (toDeltaConfig Dmax S₀) := by
  apply deltaOfFOPairs_eq_toRawFODelta sig S₀ hsz
  · intro pt hpt
    simp only [toRawInitPairs, List.mem_map] at hpt
    rcases hpt with ⟨tf, htf, rfl⟩
    have hm : tf ∈ S₀.toMultiset := by rw [← sortedFacts_coe]; exact htf
    exact (isBoundedFactRaw_iff sig).mpr ⟨tf.fact, S₀.toMultiset_wellTyped hm, hsz tf hm, rfl⟩
  · simp only [toRawInitPairs, List.map_map]
    have hcomp : ((fun pt : RawFOFact × ℕ =>
          (⟨decodeBoundedFactRaw sig k pt.1, pt.2⟩ : TimestampedFact (GroundFact sig))) ∘
        fun (tf : TimestampedFact (GroundFact sig)) => (encodeGroundFact sig tf.fact, tf.time)) =
        fun tf => ⟨decodeBoundedFactRaw sig k (encodeGroundFact sig tf.fact), tf.time⟩ := rfl
    rw [hcomp]
    have hmap : (sortedFacts S₀).map (fun tf =>
        (⟨decodeBoundedFactRaw sig k (encodeGroundFact sig tf.fact), tf.time⟩ :
          TimestampedFact (GroundFact sig))) = sortedFacts S₀ := by
      refine (List.map_congr_left fun tf htf => ?_).trans (List.map_id _)
      have hm : tf ∈ S₀.toMultiset := by rw [← sortedFacts_coe]; exact htf
      exact TimestampedFact.ext
        (decodeBoundedFactRaw_encode sig (S₀.toMultiset_wellTyped hm) (hsz tf hm)) rfl
    rw [hmap, sortedFacts_coe]

/-- Realize `(RawFOFact, timestamp)` pairs from a `RawFODelta`. -/
@[expose] def realizeFOPairs (Dmax : ℕ) (W : RawFODelta) : List (RawFOFact × ℕ) :=
  let dList := W.2.map (diffStep Dmax)
  (List.range W.1.length).map fun i =>
    (W.1.getD i (0, []), (dList.take i).sum)

@[simp] theorem length_realizeFOPairs (Dmax : ℕ) (W : RawFODelta) :
    (realizeFOPairs Dmax W).length = W.1.length := by
  simp [realizeFOPairs]

theorem realizeFOPairs_eq_map (Dmax : ℕ) (W : RawFODelta) :
    realizeFOPairs Dmax W = (List.range W.1.length).map fun i =>
      (W.1.getD i (0, []), ((W.2.map (diffStep Dmax)).take i).sum) := rfl

theorem mem_realizeFOPairs_iff (Dmax : ℕ) (W : RawFODelta) (pt : RawFOFact × ℕ) :
    pt ∈ realizeFOPairs Dmax W ↔
      ∃ i < W.1.length,
        (W.1.getD i (0, []), ((W.2.map (diffStep Dmax)).take i).sum) = pt := by
  simp [realizeFOPairs]

@[simp]
theorem getElem_realizeFOPairs (Dmax : ℕ) (W : RawFODelta) (i : ℕ)
    (hi : i < (realizeFOPairs Dmax W).length) :
    (realizeFOPairs Dmax W)[i]'hi =
      (W.1.getD i (0, []), ((W.2.map (diffStep Dmax)).take i).sum) := by
  simp [realizeFOPairs]

private theorem list_getD_eq_getElem {α : Type} (l : List α) {i : ℕ} (d : α) (hi : i < l.length) :
    l.getD i d = l[i]'hi := by
  simp [List.getD_eq_getElem?_getD, hi]

private theorem list_perm_filter_append_filter_not {α : Type} (p : α → Bool) (l : List α) :
    (l.filter p ++ l.filter (fun a => !p a)).Perm l := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.filter_cons]
    cases hp : p a
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]
      exact List.Perm.trans (List.perm_middle) (ih.cons a)
    · simp only [↓reduceIte, Bool.not_true, List.cons_append]
      exact ih.cons a

private theorem sum_take_succ (l : List ℕ) {k : ℕ} (hk : k < l.length) :
    (l.take (k + 1)).sum = (l.take k).sum + l[k] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, List.sum_append,
    List.sum_singleton]

private theorem sum_take_mono (l : List ℕ) {i j : ℕ} (hij : i ≤ j) :
    (l.take i).sum ≤ (l.take j).sum := by
  have h : l.take i ++ (l.drop i).take (j - i) = l.take j := by
    have h2 := List.take_append_drop i (l.take j)
    rwa [List.take_take, Nat.min_eq_left hij, List.drop_take] at h2
  rw [← h, List.sum_append]
  exact Nat.le_add_right _ _

/-- Unique index characterization for a list containing exactly one occurrence of `a`. -/
theorem unique_eq_idx {α : Type} [BEq α] [LawfulBEq α] [DecidableEq α] {l : List α} {a : α}
    (hcnt : l.countP (fun x => decide (x = a)) = 1) :
    l.idxOf a < l.length ∧
    l[l.idxOf a]'(by
      have ha : a ∈ l := by
        have hpos : 0 < l.countP (fun x => decide (x = a)) := by omega
        obtain ⟨x, hx, hpx⟩ := List.countP_pos_iff.mp hpos
        simpa [of_decide_eq_true hpx] using hx
      exact List.idxOf_lt_length_of_mem ha) = a ∧
    ∀ k (hk : k < l.length), l[k] = a ↔ k = l.idxOf a := by
  have ha : a ∈ l := by
    have hpos : 0 < l.countP (fun x => decide (x = a)) := by omega
    obtain ⟨x, hx, hpx⟩ := List.countP_pos_iff.mp hpos
    simpa [of_decide_eq_true hpx] using hx
  have hiT : l.idxOf a < l.length := List.idxOf_lt_length_of_mem ha
  have hget : l[l.idxOf a]'hiT = a := List.getElem_idxOf hiT
  refine ⟨hiT, hget, fun k hk => ?_⟩
  constructor
  · intro hka
    by_contra hne
    have hcount_ge2 : 2 ≤ l.countP (fun x => decide (x = a)) := by
      let p := fun x => decide (x = a)
      have hzip : (l.zipIdx.filter fun x => p x.1).length = l.countP p := by
        rw [List.countP_eq_length_filter]
        conv_rhs => rw [← map_fst_zipIdx_fo l, List.filter_map, List.length_map]
        rfl
      have hm1 : (l[l.idxOf a]'hiT, l.idxOf a) ∈ l.zipIdx.filter fun x => p x.1 :=
        List.mem_filter.mpr ⟨List.mem_iff_getElem.mpr ⟨l.idxOf a, by simpa using hiT, by simp⟩,
          by simp [p, hget]⟩
      have hm2 : (l[k]'hk, k) ∈ l.zipIdx.filter fun x => p x.1 :=
        List.mem_filter.mpr ⟨List.mem_iff_getElem.mpr ⟨k, by simpa using hk, by simp⟩,
          by simp [p, hka]⟩
      have hne_pair : (l[l.idxOf a]'hiT, l.idxOf a) ≠ (l[k]'hk, k) := by
        intro h; exact hne (congrArg Prod.snd h).symm
      have hnod : (l.zipIdx.filter fun x => p x.1).Nodup := (nodup_zipIdx_fo l).filter _
      have hcard : ({(l[l.idxOf a]'hiT, l.idxOf a), (l[k]'hk, k)} : Finset _).card = 2 :=
        Finset.card_pair hne_pair
      have hsub : ({(l[l.idxOf a]'hiT, l.idxOf a), (l[k]'hk, k)} : Finset _) ⊆
          (l.zipIdx.filter fun x => p x.1).toFinset := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rw [List.mem_toFinset]
        rcases hx with rfl | rfl <;> assumption
      have h2 := Finset.card_le_card hsub
      rw [hcard, List.toFinset_card_of_nodup hnod, hzip] at h2
      dsimp only [p] at h2
      exact h2
    omega
  · rintro rfl; exact hget

/-- Concrete future-bounded configuration realizing a valid `RawFODelta`. -/
@[expose] noncomputable def realizeFODelta [LinearOrder (GroundFact sig)] {Dmax k m : ℕ}
    (W : RawFODelta) (hW : rawFOValid sig Dmax k m W = true) : Configuration sig :=
  let pairs := realizeFOPairs Dmax W
  let iT := W.1.idxOf (timeRaw sig)
  let dList := W.2.map (diffStep Dmax)
  { globalTime := (dList.take iT).sum
    body := Multiset.ofList ((pairs.filter fun pt =>
      !decide (pt.1 = timeRaw sig)).map fun pt =>
        ⟨decodeBoundedFactRaw sig k pt.1, pt.2⟩)
    body_nonTime := by
      intro tf htf
      simp only [Multiset.mem_coe, List.mem_map, List.mem_filter, Bool.not_eq_true',
        decide_eq_false_iff_not] at htf
      rcases htf with ⟨pt, ⟨hmem, hne⟩, rfl⟩
      rcases (mem_realizeFOPairs_iff Dmax W pt).mp hmem with ⟨i, hi, rfl⟩
      have hbd : isBoundedFactRaw sig k (W.1.getD i (0, [])) = true := by
        rw [list_getD_eq_getElem _ _ hi]
        exact (rawFOValid_iff sig).mp hW |>.2.2.1 _ (List.getElem_mem hi)
      have hdec := encodeGroundFact_decodeBoundedFactRaw sig hbd
      intro hpred
      have htf_eq := (groundFact_eq_time_iff_pred sig hdec.2.1).mp hpred
      apply hne
      rw [← hdec.1, htf_eq]
      rfl
    body_wellTyped := by
      intro tf htf
      simp only [Multiset.mem_coe, List.mem_map, List.mem_filter] at htf
      rcases htf with ⟨pt, ⟨hmem, _⟩, rfl⟩
      rcases (mem_realizeFOPairs_iff Dmax W pt).mp hmem with ⟨i, hi, rfl⟩
      have hbd : isBoundedFactRaw sig k (W.1.getD i (0, [])) = true := by
        rw [list_getD_eq_getElem _ _ hi]
        exact (rawFOValid_iff sig).mp hW |>.2.2.1 _ (List.getElem_mem hi)
      exact (encodeGroundFact_decodeBoundedFactRaw sig hbd).2.1 }

theorem realizeFODelta_props [LinearOrder (GroundFact sig)] {Dmax k m : ℕ}
    (W : RawFODelta) (hW : rawFOValid sig Dmax k m W = true) :
    let S := realizeFODelta sig W hW
    S.FutureBounded Dmax ∧
    S.card = m ∧
    toDeltaConfig Dmax S = ofRawFODelta sig W hW ∧
    Multiset.ofList ((realizeFOPairs Dmax W).map fun pt =>
      (⟨decodeBoundedFactRaw sig k pt.1, pt.2⟩ : TimestampedFact (GroundFact sig))) =
      S.toMultiset := by
  have hW' := (rawFOValid_iff sig).mp hW
  have hlen1 : W.1.length = m := hW'.1
  have hlen2 : W.2.length = m - 1 := hW'.2.1
  have hbd : ∀ f ∈ W.1, isBoundedFactRaw sig k f = true := hW'.2.2.1
  have hcntT : W.1.countP (fun f => decide (f = timeRaw sig)) = 1 := hW'.2.2.2.1
  have hd_bd : ∀ d ∈ W.2, d.isNone = true ∨ d.getD 0 ≤ Dmax := hW'.2.2.2.2.1
  have hmono0 : ∀ i < m - 1, W.2.getD i none ≠ some 0 ∨
      leRawFOFact sig k (W.1.getD i (0, [])) (W.1.getD (i + 1) (0, [])) = true := hW'.2.2.2.2.2.1
  have hfut_sum : ((W.2.drop (W.1.idxOf (timeRaw sig))).map (diffStep Dmax)).sum ≤ Dmax :=
    hW'.2.2.2.2.2.2
  let iT := W.1.idxOf (timeRaw sig)
  have huniq := unique_eq_idx (l := W.1) (a := timeRaw sig) hcntT
  have hiT_lt : iT < W.1.length := huniq.1
  have hget_iT : W.1[iT]'hiT_lt = timeRaw sig := huniq.2.1
  have huniqT : ∀ (k : ℕ) (hk : k < W.1.length), W.1[k] = timeRaw sig ↔ k = iT := huniq.2.2
  have hfut_sum' : ((W.2.drop iT).map (diffStep Dmax)).sum ≤ Dmax := hfut_sum
  let dList := W.2.map (diffStep Dmax)
  have hdList_len : dList.length = m - 1 := by simp [dList, hlen2]
  let toTF : RawFOFact × ℕ → TimestampedFact (GroundFact sig) := fun pt =>
    ⟨decodeBoundedFactRaw sig k pt.1, pt.2⟩
  have hk_ge_1 : 1 ≤ k := by
    have hmemT : timeRaw sig ∈ W.1 := by rw [← hget_iT]; exact List.getElem_mem hiT_lt
    obtain ⟨F, _, hsz, heq⟩ := (isBoundedFactRaw_iff sig).mp (hbd _ hmemT)
    have : 1 ≤ F.size := F.size_pos
    omega
  have hdecT : decodeBoundedFactRaw sig k (timeRaw sig) = GroundFact.time sig :=
    decodeBoundedFactRaw_encode sig (GroundFact.wellTyped_time sig) hk_ge_1
  have hpart : (realizeFOPairs Dmax W).Perm
      ((timeRaw sig, (dList.take iT).sum) ::
        (realizeFOPairs Dmax W).filter fun pt => !decide (pt.1 = timeRaw sig)) := by
    have hp_filt := list_perm_filter_append_filter_not
      (fun pt : RawFOFact × ℕ => decide (pt.1 = timeRaw sig)) (realizeFOPairs Dmax W)
    have htimes : (realizeFOPairs Dmax W).filter (fun pt => decide (pt.1 = timeRaw sig)) =
        [(timeRaw sig, (dList.take iT).sum)] := by
      have h1 : (realizeFOPairs Dmax W).filter (fun pt => decide (pt.1 = timeRaw sig)) =
          ((List.range W.1.length).filter (fun j => decide (W.1.getD j (0, []) = timeRaw sig))).map
            (fun j => (W.1.getD j (0, []), (dList.take j).sum)) := by
        rw [realizeFOPairs_eq_map, List.filter_map]; rfl
      rw [h1]
      have hfr : (List.range W.1.length).filter
          (fun j => decide (W.1.getD j (0, []) = timeRaw sig)) = [iT] := by
        have hnod : ((List.range W.1.length).filter
            (fun j => decide (W.1.getD j (0, []) = timeRaw sig))).Nodup :=
          List.nodup_range.filter _
        have hmem_iff : ∀ j, j ∈ (List.range W.1.length).filter
            (fun j => decide (W.1.getD j (0, []) = timeRaw sig)) ↔ j = iT := by
          intro j
          simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
          constructor
          · rintro ⟨hj, h0⟩
            rw [list_getD_eq_getElem _ _ hj] at h0
            exact (huniqT j hj).mp h0
          · rintro rfl
            exact ⟨hiT_lt, by rw [list_getD_eq_getElem _ _ hiT_lt]; exact hget_iT⟩
        cases hlst : (List.range W.1.length).filter
            (fun j => decide (W.1.getD j (0, []) = timeRaw sig)) with
        | nil =>
          have := (hmem_iff iT).mpr rfl
          rw [hlst] at this; simp at this
        | cons a t =>
          have ha : a = iT := (hmem_iff a).mp (by rw [hlst]; exact List.mem_cons_self ..)
          cases t with
          | nil => rw [ha]
          | cons b t' =>
            have hb : b = iT := (hmem_iff b).mp (by
              rw [hlst]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..))
            rw [hlst, List.nodup_cons] at hnod
            exact False.elim (hnod.1 (ha.trans hb.symm ▸ List.mem_cons_self ..))
      rw [hfr, List.map_singleton, list_getD_eq_getElem _ _ hiT_lt, hget_iT]
    rw [htimes] at hp_filt
    simpa [List.singleton_append] using hp_filt.symm
  have hmult : Multiset.ofList ((realizeFOPairs Dmax W).map toTF) =
      (realizeFODelta sig W hW).toMultiset := by
    have hperm_tf := hpart.map toTF
    rw [Multiset.coe_eq_coe.mpr hperm_tf, List.map_cons]
    change (toTF (timeRaw sig, (dList.take iT).sum) ::ₘ Multiset.ofList _) = _
    rw [← Multiset.singleton_add, Configuration.toMultiset_eq_singleton_add]
    simp [realizeFODelta, toTF, hdecT, dList, iT]
  have hcard : (realizeFODelta sig W hW).card = m := by
    rw [Configuration.card_eq_toMultiset_card, ← hmult, Multiset.coe_card, List.length_map,
      length_realizeFOPairs, hlen1]
  have hfut : (realizeFODelta sig W hW).FutureBounded Dmax := by
    intro tf htf
    have hmem : tf ∈ (realizeFODelta sig W hW).toMultiset :=
      ((realizeFODelta sig W hW).mem_toMultiset_iff tf).mpr (Or.inr htf)
    rw [← hmult, Multiset.mem_coe, List.mem_map] at hmem
    rcases hmem with ⟨pt, hpt, rfl⟩
    rcases (mem_realizeFOPairs_iff Dmax W pt).mp hpt with ⟨j, hj, rfl⟩
    change (dList.take j).sum ≤ (dList.take iT).sum + Dmax
    by_cases hji : j ≤ iT
    · exact (sum_take_mono dList hji).trans (Nat.le_add_right _ _)
    · have hsplit : dList.take j = dList.take iT ++ (dList.drop iT).take (j - iT) := by
        have h2 := (List.take_append_drop iT (dList.take j)).symm
        rw [List.take_take, Nat.min_eq_left (by omega), List.drop_take] at h2
        exact h2
      rw [hsplit, List.sum_append]
      have htake_le : ((dList.drop iT).take (j - iT)).sum ≤ (dList.drop iT).sum := by
        have hsp := (List.take_append_drop (j - iT) (dList.drop iT)).symm
        conv_rhs => rw [hsp, List.sum_append]
        omega
      have hdrop_eq : (dList.drop iT).sum = ((W.2.drop iT).map (diffStep Dmax)).sum := by
        simp [dList, List.map_drop]
      omega
  have hsorted : (realizeFOPairs Dmax W).map toTF = sortedFacts (realizeFODelta sig W hW) := by
    apply eq_sortedFacts_of_pairwise hmult
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    have hi' : i < W.1.length := by simpa using hi
    have hj' : j < W.1.length := by simpa using hj
    simp only [List.getElem_map, getElem_realizeFOPairs, toTF, tfLe_iff]
    have hti : (dList.take i).sum ≤ (dList.take j).sum := sum_take_mono dList (by omega)
    rcases lt_or_eq_of_le hti with hlt | heq
    · exact Or.inl hlt
    · refine Or.inr ⟨heq, ?_⟩
      have hstep_le : ∀ r, i ≤ r → r < j →
          decodeBoundedFactRaw sig k (W.1.getD r (0, [])) ≤
            decodeBoundedFactRaw sig k (W.1.getD (r + 1) (0, [])) := by
        intro r hir hrj
        have hr_lt : r < m - 1 := by omega
        have hr_d : r < dList.length := by rw [hdList_len]; exact hr_lt
        have h2 : (dList.take (r + 1)).sum ≤ (dList.take j).sum := sum_take_mono dList (by omega)
        have h3 : (dList.take i).sum ≤ (dList.take r).sum := sum_take_mono dList hir
        rw [sum_take_succ dList hr_d] at h2
        have hzero : dList[r]'hr_d = 0 := by omega
        have hw2 : W.2.getD r none = some 0 := by
          rw [list_getD_eq_getElem _ _ (by rw [hlen2]; exact hr_lt)]
          simp only [dList, List.getElem_map] at hzero
          cases hopt : W.2[r]'(by rw [hlen2]; exact hr_lt) with
          | none => rw [hopt, diffStep_none] at hzero; omega
          | some v => rw [hopt, diffStep_some] at hzero; rw [hzero]
        rcases hmono0 r hr_lt with hne | hle
        · exact False.elim (hne hw2)
        · have hbr := encodeGroundFact_decodeBoundedFactRaw sig (f := W.1.getD r (0, []))
            (by rw [list_getD_eq_getElem _ _ (by omega)]; exact hbd _ (List.getElem_mem (by omega)))
          have hbr1 := encodeGroundFact_decodeBoundedFactRaw sig (f := W.1.getD (r + 1) (0, []))
            (by rw [list_getD_eq_getElem _ _ (by omega)]; exact hbd _ (List.getElem_mem (by omega)))
          rw [← hbr.1, ← hbr1.1] at hle
          exact (leRawFOFact_encode_iff sig hbr.2 hbr1.2).mp hle
      have hchain : ∀ d, i + d ≤ j →
          decodeBoundedFactRaw sig k (W.1.getD i (0, [])) ≤
            decodeBoundedFactRaw sig k (W.1.getD (i + d) (0, [])) := by
        intro d
        induction d with
        | zero => intro _; exact le_rfl
        | succ d ih =>
          intro hd
          exact (ih (by omega)).trans (hstep_le (i + d) (by omega) (by omega))
      have := hchain (j - i) (by omega)
      rwa [Nat.add_sub_of_le (by omega)] at this
  have hdelta : toDeltaConfig Dmax (realizeFODelta sig W hW) = ofRawFODelta sig W hW := by
    apply DeltaConfig.ext
    · simp only [toDeltaConfig_facts, ofRawFODelta, ← hsorted, List.map_map,
        realizeFOPairs_eq_map]
      apply List.ext_getElem (by simp)
      intro r hr1 hr2
      have hr : r < W.1.length := by simpa using hr2
      simp only [List.getElem_map, List.getElem_range, Function.comp_def, toTF,
        list_getD_eq_getElem _ _ hr]
    · simp only [toDeltaConfig_diffs, ofRawFODelta, ← hsorted, List.map_map,
        realizeFOPairs_eq_map]
      apply List.ext_getElem (by simp [length_adjDiffs, hlen1, hlen2])
      intro i hi1 hi2
      have hi : i < m - 1 := by simpa [hlen2] using hi2
      rw [getElem_adjDiffs]
      simp only [List.getElem_map, List.getElem_range, Function.comp_def, toTF]
      have hi_d : i < dList.length := by rw [hdList_len]; exact hi
      change TruncDiff.ofNatSub Dmax (dList.take i).sum (dList.take (i + 1)).sum = _
      rw [sum_take_succ dList hi_d]
      have hopt_fn : ∀ opt ∈ W.2,
          TruncDiff.ofNatSub Dmax (dList.take i).sum
            ((dList.take i).sum + diffStep Dmax opt) =
          (match opt with
           | none => .infty
           | some v => if h : v ≤ Dmax then .finite ⟨v, Nat.lt_succ_of_le h⟩ else .infty) := by
        intro opt hopt
        cases opt with
        | none => rw [diffStep_none, TruncDiff.ofNatSub_of_gt (by omega)]
        | some v =>
          have hv : v ≤ Dmax := by
            rcases hd_bd _ hopt with h | h
            · simp at h
            · simpa using h
          rw [diffStep_some, TruncDiff.ofNatSub_of_le (by omega)]
          simp only [Nat.add_sub_cancel_left, hv, ↓reduceDIte]
      have hd_get : dList[i]'hi_d = diffStep Dmax (W.2[i]'(by rw [hlen2]; exact hi)) := by
        simp [dList]
      rw [hd_get]
      exact hopt_fn _ (List.getElem_mem _)
  exact ⟨hfut, hcard, hdelta, hmult⟩

theorem rawFOValid_toRawFODelta [LinearOrder (GroundFact sig)] {Dmax k m : ℕ}
    (S : Configuration sig) (hfb : S.FutureBounded Dmax) (hsz : S.FactSizeBounded k)
    (hcard : S.card = m) :
    rawFOValid sig Dmax k m (toRawFODelta sig (toDeltaConfig Dmax S)) = true := by
  classical
  have hlenS : (sortedFacts S).length = m := by rw [sortedFacts_length, hcard]
  have hlenD : (adjDiffs Dmax ((sortedFacts S).map TimestampedFact.time)).length = m - 1 := by
    rw [length_adjDiffs, List.length_map, hlenS]
  have hbd_F : ∀ F ∈ (sortedFacts S).map TimestampedFact.fact,
      isBoundedFactRaw sig k (encodeGroundFact sig F) = true := by
    intro F hF
    rcases List.mem_map.mp hF with ⟨tf, htf, rfl⟩
    have hm : tf ∈ S.toMultiset := by rw [← sortedFacts_coe]; exact htf
    exact (isBoundedFactRaw_iff sig).mpr ⟨tf.fact, S.toMultiset_wellTyped hm, hsz tf hm, rfl⟩
  have hcntT : (((sortedFacts S).map TimestampedFact.fact).map (encodeGroundFact sig)).countP
      (fun f => decide (f = timeRaw sig)) = 1 := by
    have h1 := S.count_timePred_toMultiset
    rw [← sortedFacts_coe S, Multiset.filter_coe, Multiset.coe_card] at h1
    rw [List.countP_eq_length_filter, List.map_map, List.filter_map, List.length_map]
    convert h1 using 2
    refine List.filter_congr fun tf htf => ?_
    have hm : tf ∈ S.toMultiset := by rw [← sortedFacts_coe]; exact htf
    change decide (encodeGroundFact sig tf.fact = timeRaw sig) =
      decide (tf.fact.pred = sig.timePred)
    rw [decide_eq_decide]
    constructor
    · intro heq
      have htf_eq := encodeGroundFact_injective heq
      exact (groundFact_eq_time_iff_pred sig (S.toMultiset_wellTyped hm)).mpr htf_eq
    · intro hp
      have htf_eq := (groundFact_eq_time_iff_pred sig (S.toMultiset_wellTyped hm)).mp hp
      exact congrArg (encodeGroundFact sig) htf_eq
  have hd_bd : ∀ d ∈ (adjDiffs Dmax ((sortedFacts S).map TimestampedFact.time)).map toRawDiff,
      d.isNone = true ∨ d.getD 0 ≤ Dmax := by
    intro d hd
    rcases List.mem_map.mp hd with ⟨x, -, rfl⟩
    cases x with
    | finite v => exact Or.inr (Nat.lt_succ_iff.mp v.isLt)
    | infty => exact Or.inl rfl
  have hmono0 : ∀ i < m - 1,
      ((adjDiffs Dmax ((sortedFacts S).map TimestampedFact.time)).map toRawDiff).getD i none ≠
        some 0 ∨
      leRawFOFact sig k
        ((((sortedFacts S).map TimestampedFact.fact).map (encodeGroundFact sig)).getD i (0, []))
        ((((sortedFacts S).map TimestampedFact.fact).map (encodeGroundFact sig)).getD (i + 1)
          (0, [])) = true := by
    intro i hi'
    by_cases h0 : ((adjDiffs Dmax ((sortedFacts S).map TimestampedFact.time)).map
        toRawDiff).getD i none = some 0
    · right
      rw [list_getD_eq_getElem _ _ (by simp [hlenD, hi']), List.getElem_map, getElem_adjDiffs] at h0
      simp only [List.getElem_map] at h0
      have hteq : ((sortedFacts S)[i]'(by omega)).time =
          ((sortedFacts S)[i + 1]'(by omega)).time := by
        have hle := sortedFacts_time_mono S (i := i) (j := i + 1) (by omega) (by omega)
        by_cases hleD : ((sortedFacts S)[i + 1]'(by omega)).time -
            ((sortedFacts S)[i]'(by omega)).time ≤ Dmax
        · rw [TruncDiff.ofNatSub_of_le hleD, toRawDiff_finite, Option.some.injEq] at h0
          dsimp only at h0; omega
        · rw [TruncDiff.ofNatSub_of_gt (by omega), toRawDiff_infty] at h0; cases h0
      have hp := List.pairwise_iff_getElem.mp (sortedFacts_pairwise S) i (i + 1)
        (by omega) (by omega) (by omega)
      rcases hp with hlt | ⟨-, hfle⟩
      · omega
      · rw [list_getD_eq_getElem _ _ (by simp [hlenS]; omega),
          list_getD_eq_getElem _ _ (by simp [hlenS]; omega)]
        simp only [List.getElem_map]
        have hmi : (sortedFacts S)[i]'(by omega) ∈ S.toMultiset := by
          rw [← sortedFacts_coe S, Multiset.mem_coe]; exact List.getElem_mem (by omega)
        have hmj : (sortedFacts S)[i + 1]'(by omega) ∈ S.toMultiset := by
          rw [← sortedFacts_coe S, Multiset.mem_coe]; exact List.getElem_mem (by omega)
        exact (leRawFOFact_encode_iff sig
          ⟨S.toMultiset_wellTyped hmi, hsz _ hmi⟩
          ⟨S.toMultiset_wellTyped hmj, hsz _ hmj⟩).mpr hfle
    · exact Or.inl h0
  have hfut : ((((adjDiffs Dmax ((sortedFacts S).map TimestampedFact.time)).map toRawDiff).drop
      ((((sortedFacts S).map TimestampedFact.fact).map (encodeGroundFact sig)).idxOf
        (timeRaw sig))).map (diffStep Dmax)).sum ≤ Dmax := by
    let pList := ((sortedFacts S).map TimestampedFact.fact).map (encodeGroundFact sig)
    let iT := pList.idxOf (timeRaw sig)
    have huniq := unique_eq_idx (l := pList) (a := timeRaw sig) hcntT
    have hiT_lt : iT < pList.length := huniq.1
    have hget_iT : pList[iT]'hiT_lt = timeRaw sig := huniq.2.1
    have hlen_p : pList.length = (sortedFacts S).length := by simp [pList]
    have hiT_S : iT < (sortedFacts S).length := hlen_p ▸ hiT_lt
    have htime_iT : ((sortedFacts S)[iT]'hiT_S).time = S.globalTime := by
      have hmem : (sortedFacts S)[iT]'hiT_S ∈ S.toMultiset := by
        rw [← sortedFacts_coe S, Multiset.mem_coe]; exact List.getElem_mem hiT_S
      rcases (S.mem_toMultiset_iff _).mp hmem with heq | hbody
      · exact congrArg TimestampedFact.time heq
      · exfalso
        have hne := S.body_nonTime _ hbody
        have hg : encodeGroundFact sig ((sortedFacts S)[iT]'hiT_S).fact = timeRaw sig := by
          simpa [pList] using hget_iT
        have hfeq := encodeGroundFact_injective hg
        exact hne (by rw [hfeq]; rfl)
    have hmax_le : ∀ j (hj : j < (sortedFacts S).length),
        ((sortedFacts S)[j]'hj).time ≤ S.globalTime + Dmax := by
      intro j hj
      have hmem : (sortedFacts S)[j]'hj ∈ S.toMultiset := by
        rw [← sortedFacts_coe S, Multiset.mem_coe]; exact List.getElem_mem hj
      rcases (S.mem_toMultiset_iff _).mp hmem with heq | hbody
      · rw [heq]; dsimp only; omega
      · exact hfb _ hbody
    let diffsRaw := ((adjDiffs Dmax ((sortedFacts S).map TimestampedFact.time)).map
      toRawDiff).map (diffStep Dmax)
    have hdrop_map : (((adjDiffs Dmax ((sortedFacts S).map TimestampedFact.time)).map
        toRawDiff).drop iT).map (diffStep Dmax) = diffsRaw.drop iT := by
      simp [diffsRaw, List.map_drop]
    rw [hdrop_map]
    have htele : ∀ r (hr : iT + r < (sortedFacts S).length),
        ((diffsRaw.drop iT).take r).sum =
          ((sortedFacts S)[iT + r]'hr).time - ((sortedFacts S)[iT]'hiT_S).time := by
      intro r
      induction r with
      | zero => intro _; simp
      | succ r ih =>
        intro hr
        have hr' : iT + r < (sortedFacts S).length := by omega
        have hr_d : r < (diffsRaw.drop iT).length := by
          simp only [List.length_drop, diffsRaw, List.length_map, hlenD]
          omega
        rw [sum_take_succ (diffsRaw.drop iT) hr_d, ih hr']
        have hget_r : (diffsRaw.drop iT)[r]'hr_d =
            ((sortedFacts S)[iT + (r + 1)]'hr).time - ((sortedFacts S)[iT + r]'hr').time := by
          rw [List.getElem_drop]
          simp only [diffsRaw, List.getElem_map]
          rw [getElem_adjDiffs]
          simp only [List.getElem_map]
          have h1 := sortedFacts_time_mono S (i := iT) (j := iT + r) (by omega) hr'
          have h2 := sortedFacts_time_mono S (i := iT + r) (j := iT + (r + 1)) (by omega) hr
          have h3 := hmax_le (iT + (r + 1)) hr
          rw [htime_iT] at h1
          have hd_le : ((sortedFacts S)[iT + (r + 1)]'hr).time -
              ((sortedFacts S)[iT + r]'hr').time ≤ Dmax := by omega
          have heq_sub : ((sortedFacts S)[iT + r + 1]'(by omega)).time =
              ((sortedFacts S)[iT + (r + 1)]'hr).time := by congr 1
          rw [heq_sub, TruncDiff.ofNatSub_of_le hd_le, toRawDiff_finite, diffStep_some]
        rw [hget_r]
        have h1 := sortedFacts_time_mono S (i := iT) (j := iT + r) (by omega) hr'
        have h2 := sortedFacts_time_mono S (i := iT + r) (j := iT + (r + 1)) (by omega) hr
        omega
    have hlen_drop : (diffsRaw.drop iT).length = (sortedFacts S).length - 1 - iT := by
      simp [diffsRaw, hlenD, hlenS]
    have htake_all : (diffsRaw.drop iT).take ((sortedFacts S).length - 1 - iT) = diffsRaw.drop iT :=
      List.take_of_length_le (le_of_eq hlen_drop)
    rw [← htake_all, htele ((sortedFacts S).length - 1 - iT) (by omega), htime_iT]
    have hlast := hmax_le (iT + ((sortedFacts S).length - 1 - iT)) (by omega)
    omega
  rw [rawFOValid_iff]
  simp only [toRawFODelta, toDeltaConfig_facts, toDeltaConfig_diffs, List.length_map,
    hlenS, hlenD, true_and]
  refine ⟨?_, hcntT, hd_bd, hmono0, hfut⟩
  intro f hf
  rcases List.mem_map.mp hf with ⟨F, hF, rfl⟩
  exact hbd_F F hF

end FOValidation

end Papers.arxiv_1606_07886
