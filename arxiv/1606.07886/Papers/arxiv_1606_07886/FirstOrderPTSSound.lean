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

public import Papers.arxiv_1606_07886.FirstOrderPTSStep
import Mathlib.Data.List.Perm.Basic

/-!
# General First-Order Pattern Matching and Lazy-Step Soundness

This module defines executable pattern matching, fresh-variable bounded-term enumeration,
constraint checking, and raw lazy-step relations (`rawFOCritical`, `rawFORuleEnabled`,
`rawFORuleStep`, `rawFOLazyStepWith`, `rawFOLazyStep`) for arbitrary finite first-order PTSs
with arbitrary predicate/function arities, arbitrary fact-size bounds `k`, arbitrary rule lengths,
and arbitrary critical pattern lengths, and proves full bidirectional soundness and completeness
(`rawFOCritical_iff`, `rawFOLazyStepWith_iff`, `rawFOLazyStep_iff`) against `DeltaCritical` and
`DeltaLazyStep`.
-/

public section

namespace Papers.arxiv_1606_07886

/-! ### Pure First-Order Term/Fact Matching and Variable Enumeration -/

section Matching

mutual
  /-- Variable indices occurring in a pattern `Term FunSym`. -/
  @[expose] def termVars {FunSym : Type} : Term FunSym → List ℕ
    | .var i => [i]
    | .app _ args => termListVars args

  /-- Variable indices occurring in a list of pattern terms. -/
  @[expose] def termListVars {FunSym : Type} : List (Term FunSym) → List ℕ
    | [] => []
    | t :: ts => termVars t ++ termListVars ts
end

/-- Variable indices occurring in a `PatternFact sig`. -/
@[expose] def factVars {sig : TypedSignature} (P : PatternFact sig) : List ℕ :=
  termListVars P.args

/-- Variable indices occurring in a list of `(PatternFact, timeVar)` pairs. -/
@[expose] def factListVars {sig : TypedSignature} (l : List (PatternFact sig × ℕ)) : List ℕ :=
  (l.map (fun p => factVars p.1)).flatten

mutual
  /-- Structural matching of a pattern term against a ground term. -/
  @[expose] def matchTerm {FunSym : Type} [DecidableEq FunSym] :
      Term FunSym → GroundTerm FunSym → Option (List (ℕ × GroundTerm FunSym))
    | .var i, g => some [(i, g)]
    | .app f args, .app g gargs => if f = g then matchTermList args gargs else none

  /-- Structural matching of a pattern term list against a ground term list. -/
  @[expose] def matchTermList {FunSym : Type} [DecidableEq FunSym] :
      List (Term FunSym) → List (GroundTerm FunSym) → Option (List (ℕ × GroundTerm FunSym))
    | [], [] => some []
    | t :: ts, g :: gs =>
        match matchTerm t g, matchTermList ts gs with
        | some l₁, some l₂ => some (l₁ ++ l₂)
        | _, _ => none
    | _, _ => none
end

/-- Structural matching of a `PatternFact` against a `GroundFact`. -/
@[expose] def matchFact {sig : TypedSignature} [DecidableEq sig.PredSym] [DecidableEq sig.FunSym]
    (P : PatternFact sig) (F : GroundFact sig) : Option (List (ℕ × GroundTerm sig.FunSym)) :=
  if P.pred = F.pred then matchTermList P.args F.args else none

mutual
  theorem matchTerm_sound {FunSym : Type} [DecidableEq FunSym] {σ : ℕ → GroundTerm FunSym} :
      ∀ {t : Term FunSym} {g : GroundTerm FunSym} {l : List (ℕ × GroundTerm FunSym)},
        matchTerm t g = some l → (∀ p ∈ l, σ p.1 = p.2) → t.subst σ = g
    | .var i, g, l, hm, hσ => by
        simp only [matchTerm, Option.some.injEq] at hm
        subst hm
        exact hσ (i, g) (List.mem_cons_self ..)
    | .app f args, .app g gargs, l, hm, hσ => by
        simp only [matchTerm] at hm
        split_ifs at hm with hfg
        · subst hfg
          simp only [Term.subst_app, GroundTerm.app.injEq, true_and]
          exact matchTermList_sound hm hσ

  theorem matchTermList_sound {FunSym : Type} [DecidableEq FunSym]
      {σ : ℕ → GroundTerm FunSym} :
      ∀ {ts : List (Term FunSym)} {gs : List (GroundTerm FunSym)}
        {l : List (ℕ × GroundTerm FunSym)},
        matchTermList ts gs = some l → (∀ p ∈ l, σ p.1 = p.2) → Term.substList σ ts = gs
    | [], [], l, hm, _ => by simp [matchTermList] at hm; rfl
    | t :: ts, g :: gs, l, hm, hσ => by
        simp only [matchTermList] at hm
        cases h1 : matchTerm t g with
        | none => rw [h1] at hm; cases hm
        | some l₁ =>
          cases h2 : matchTermList ts gs with
          | none => rw [h1, h2] at hm; cases hm
          | some l₂ =>
            rw [h1, h2] at hm
            simp only [Option.some.injEq] at hm
            subst hm
            simp only [Term.substList, List.cons.injEq]
            exact ⟨matchTerm_sound h1 (fun p hp => hσ p (List.mem_append_left _ hp)),
              matchTermList_sound h2 (fun p hp => hσ p (List.mem_append_right _ hp))⟩
    | [], _ :: _, _, hm, _ => by cases hm
    | _ :: _, [], _, hm, _ => by cases hm
end

theorem matchFact_sound {sig : TypedSignature} [DecidableEq sig.PredSym] [DecidableEq sig.FunSym]
    {σ : ℕ → GroundTerm sig.FunSym} {P : PatternFact sig} {F : GroundFact sig}
    {l : List (ℕ × GroundTerm sig.FunSym)}
    (hm : matchFact P F = some l) (hσ : ∀ p ∈ l, σ p.1 = p.2) :
    P.subst σ = F := by
  simp only [matchFact] at hm
  split_ifs at hm with hp
  · exact GroundFact.ext hp (matchTermList_sound hm hσ)

mutual
  theorem matchTerm_vars_mem {FunSym : Type} [DecidableEq FunSym] :
      ∀ {t : Term FunSym} {g : GroundTerm FunSym} {l : List (ℕ × GroundTerm FunSym)},
        matchTerm t g = some l → ∀ v ∈ termVars t, ∃ p ∈ l, p.1 = v
    | .var i, g, l, hm, v, hv => by
        simp only [matchTerm, Option.some.injEq] at hm
        simp only [termVars, List.mem_singleton] at hv
        subst hv; subst hm
        exact ⟨_, List.mem_cons_self .., rfl⟩
    | .app f args, .app g gargs, l, hm, v, hv => by
        simp only [matchTerm] at hm
        split_ifs at hm
        exact matchTermList_vars_mem hm v (by simpa [termVars] using hv)

  theorem matchTermList_vars_mem {FunSym : Type} [DecidableEq FunSym] :
      ∀ {ts : List (Term FunSym)} {gs : List (GroundTerm FunSym)}
        {l : List (ℕ × GroundTerm FunSym)},
        matchTermList ts gs = some l → ∀ v ∈ termListVars ts, ∃ p ∈ l, p.1 = v
    | [], [], _, _, _, hv => by cases hv
    | [], _ :: _, _, hm, _, _ => by cases hm
    | _ :: _, [], _, hm, _, _ => by cases hm
    | t :: ts, g :: gs, l, hm, v, hv => by
        simp only [matchTermList] at hm
        cases h1 : matchTerm t g with
        | none => rw [h1] at hm; cases hm
        | some l₁ =>
          cases h2 : matchTermList ts gs with
          | none => rw [h1, h2] at hm; cases hm
          | some l₂ =>
            rw [h1, h2] at hm
            simp only [Option.some.injEq] at hm
            subst hm
            simp only [termListVars, List.mem_append] at hv
            rcases hv with hv | hv
            · obtain ⟨p, hp, rfl⟩ := matchTerm_vars_mem h1 v hv
              exact ⟨p, List.mem_append_left _ hp, rfl⟩
            · obtain ⟨p, hp, rfl⟩ := matchTermList_vars_mem h2 v hv
              exact ⟨p, List.mem_append_right _ hp, rfl⟩
end

theorem matchFact_vars_mem {sig : TypedSignature} [DecidableEq sig.PredSym]
    [DecidableEq sig.FunSym] {P : PatternFact sig} {F : GroundFact sig}
    {l : List (ℕ × GroundTerm sig.FunSym)} (hm : matchFact P F = some l) :
    ∀ v ∈ factVars P, ∃ p ∈ l, p.1 = v := by
  simp only [matchFact] at hm
  split_ifs at hm
  exact matchTermList_vars_mem hm

mutual
  theorem matchTerm_complete {FunSym : Type} [DecidableEq FunSym] (σ : ℕ → GroundTerm FunSym) :
      ∀ (t : Term FunSym),
        ∃ l : List (ℕ × GroundTerm FunSym),
          matchTerm t (t.subst σ) = some l ∧
          (∀ p ∈ l, σ p.1 = p.2) ∧
          (∀ v ∈ termVars t, ∃ p ∈ l, p.1 = v)
    | .var i => ⟨[(i, σ i)], by simp [matchTerm, termVars]⟩
    | .app f args => by
        obtain ⟨l, hm, hσ, hv⟩ := matchTermList_complete σ args
        exact ⟨l, by simpa [matchTerm, Term.subst] using hm, hσ, hv⟩

  theorem matchTermList_complete {FunSym : Type} [DecidableEq FunSym]
      (σ : ℕ → GroundTerm FunSym) :
      ∀ (ts : List (Term FunSym)),
        ∃ l : List (ℕ × GroundTerm FunSym),
          matchTermList ts (Term.substList σ ts) = some l ∧
          (∀ p ∈ l, σ p.1 = p.2) ∧
          (∀ v ∈ termListVars ts, ∃ p ∈ l, p.1 = v)
    | [] => ⟨[], by simp [Term.substList, matchTermList, termListVars]⟩
    | t :: ts => by
        obtain ⟨l₁, hm₁, hσ₁, hv₁⟩ := matchTerm_complete σ t
        obtain ⟨l₂, hm₂, hσ₂, hv₂⟩ := matchTermList_complete σ ts
        refine ⟨l₁ ++ l₂, ?_, ?_, ?_⟩
        · simp [Term.substList, matchTermList, hm₁, hm₂]
        · intro p hp
          rcases List.mem_append.mp hp with hp | hp
          · exact hσ₁ p hp
          · exact hσ₂ p hp
        · intro v hv
          rcases List.mem_append.mp (by simpa [termListVars] using hv) with hv | hv
          · obtain ⟨p, hp, rfl⟩ := hv₁ v hv
            exact ⟨p, List.mem_append_left _ hp, rfl⟩
          · obtain ⟨p, hp, rfl⟩ := hv₂ v hv
            exact ⟨p, List.mem_append_right _ hp, rfl⟩
end

theorem matchFact_complete {sig : TypedSignature} [DecidableEq sig.PredSym]
    [DecidableEq sig.FunSym] (σ : ℕ → GroundTerm sig.FunSym) (P : PatternFact sig) :
    ∃ l : List (ℕ × GroundTerm sig.FunSym),
      matchFact P (P.subst σ) = some l ∧
      (∀ p ∈ l, σ p.1 = p.2) ∧
      (∀ v ∈ factVars P, ∃ p ∈ l, p.1 = v) := by
  obtain ⟨l, hm, hσ, hv⟩ := matchTermList_complete σ P.args
  refine ⟨l, ?_, hσ, hv⟩
  cases P
  simpa only [matchFact, PatternFact.subst_mk, ↓reduceIte] using hm

mutual
  theorem matchTerm_wellTyped {sig : TypedSignature} [DecidableEq sig.FunSym]
      {varSort : ℕ → sig.SortSym} :
      ∀ {t : Term sig.FunSym} {g : GroundTerm sig.FunSym} {s : sig.SortSym}
        {l : List (ℕ × GroundTerm sig.FunSym)},
        Term.WellTyped sig varSort t s → GroundTerm.WellTyped sig g s →
        matchTerm t g = some l → ∀ p ∈ l, GroundTerm.WellTyped sig p.2 (varSort p.1)
    | .var i, g, s, l, ht, hg, hm, p, hp => by
        simp only [Term.WellTyped] at ht
        simp only [matchTerm, Option.some.injEq] at hm
        subst hm
        rcases List.mem_singleton.mp hp with rfl
        simpa [ht] using hg
    | .app f args, .app g gargs, s, l, ht, hg, hm, p, hp => by
        simp only [Term.WellTyped] at ht
        simp only [GroundTerm.WellTyped] at hg
        simp only [matchTerm] at hm
        split_ifs at hm with hfg
        · subst hfg
          exact matchTermList_wellTyped ht.2 hg.2 hm p hp

  theorem matchTermList_wellTyped {sig : TypedSignature} [DecidableEq sig.FunSym]
      {varSort : ℕ → sig.SortSym} :
      ∀ {ts : List (Term sig.FunSym)} {gs : List (GroundTerm sig.FunSym)}
        {sorts : List sig.SortSym} {l : List (ℕ × GroundTerm sig.FunSym)},
        Term.WellTypedList sig varSort ts sorts → GroundTerm.WellTypedList sig gs sorts →
        matchTermList ts gs = some l → ∀ p ∈ l, GroundTerm.WellTyped sig p.2 (varSort p.1)
    | [], [], [], l, _, _, hm, p, hp => by
        simp only [matchTermList, Option.some.injEq] at hm
        subst hm; cases hp
    | t :: ts, g :: gs, s :: ss, l, ht, hg, hm, p, hp => by
        simp only [Term.WellTypedList] at ht
        simp only [GroundTerm.WellTypedList] at hg
        simp only [matchTermList] at hm
        cases h1 : matchTerm t g with
        | none => rw [h1] at hm; cases hm
        | some l₁ =>
          cases h2 : matchTermList ts gs with
          | none => rw [h1, h2] at hm; cases hm
          | some l₂ =>
            rw [h1, h2] at hm
            simp only [Option.some.injEq] at hm
            subst hm
            rcases List.mem_append.mp hp with hp | hp
            · exact matchTerm_wellTyped ht.1 hg.1 h1 p hp
            · exact matchTermList_wellTyped ht.2 hg.2 h2 p hp
    | [], _ :: _, [], _, _, hg, _, _, _ => by cases hg
    | [], _, _ :: _, _, ht, _, _, _, _ => by cases ht
    | _ :: _, [], [], _, ht, _, _, _, _ => by cases ht
    | _ :: _, _, [], _, ht, _, _, _, _ => by cases ht
    | _ :: _, [], _ :: _, _, _, hg, _, _, _ => by cases hg
end

theorem matchFact_wellTyped {sig : TypedSignature} [DecidableEq sig.PredSym]
    [DecidableEq sig.FunSym] {varSort : ℕ → sig.SortSym}
    {P : PatternFact sig} {F : GroundFact sig} {l : List (ℕ × GroundTerm sig.FunSym)}
    (hP : PatternFact.WellTyped sig varSort P) (hF : GroundFact.WellTyped sig F)
    (hm : matchFact P F = some l) :
    ∀ p ∈ l, GroundTerm.WellTyped sig p.2 (varSort p.1) := by
  simp only [matchFact] at hm
  split_ifs at hm with hp
  · have hP' : Term.WellTypedList sig varSort P.args (sig.predArgSorts P.pred) := hP
    rw [GroundFact.wellTyped_iff, ← hp] at hF
    exact matchTermList_wellTyped hP' hF hm

mutual
  theorem term_var_size_le {FunSym : Type} (σ : ℕ → GroundTerm FunSym) :
      ∀ (t : Term FunSym) {v : ℕ}, v ∈ termVars t → (σ v).size ≤ (t.subst σ).size
    | .var i, v, hv => by
        simp only [termVars, List.mem_singleton] at hv
        subst hv; exact le_rfl
    | .app f args, v, hv => by
        have h := termList_var_size_le σ args (by simpa [termVars] using hv)
        simp only [Term.subst_app, GroundTerm.size_app]
        omega

  theorem termList_var_size_le {FunSym : Type} (σ : ℕ → GroundTerm FunSym) :
      ∀ (ts : List (Term FunSym)) {v : ℕ},
        v ∈ termListVars ts → (σ v).size ≤ GroundTerm.sizeList (Term.substList σ ts)
    | [], _, hv => by cases hv
    | t :: ts, v, hv => by
        simp only [termListVars, List.mem_append] at hv
        simp only [Term.substList, GroundTerm.sizeList_cons]
        rcases hv with hv | hv
        · exact (term_var_size_le σ t hv).trans (Nat.le_add_right _ _)
        · exact (termList_var_size_le σ ts hv).trans (Nat.le_add_left _ _)
end

theorem fact_var_size_le {sig : TypedSignature} (σ : ℕ → GroundTerm sig.FunSym)
    (Q : PatternFact sig) {v : ℕ} (hv : v ∈ factVars Q) :
    (σ v).size ≤ (Q.subst σ).size := by
  cases Q with
  | mk pred args =>
      have h := termList_var_size_le σ args (by simpa [factVars] using hv)
      simp only [PatternFact.subst_mk, GroundFact.size_eq_succ_sizeList]
      omega

end Matching

/-! ### Bounded Well-Typed Ground Terms Per Sort -/

section BoundedTerms

/-- Well-typed ground terms of sort `s` and symbol-count size at most `k`. -/
abbrev BoundedTerm (sig : TypedSignature) (s : sig.SortSym) (k : ℕ) : Type :=
  {t : GroundTerm sig.FunSym // GroundTerm.WellTyped sig t s ∧ t.size ≤ k}

/-- Injection of `BoundedTerm sig s k` into `Fin k → Option sig.FunSym` via Polish notation. -/
@[expose] def boundedTermEncode {sig : TypedSignature} {s : sig.SortSym} {k : ℕ}
    (t : BoundedTerm sig s k) : Fin k → Option sig.FunSym :=
  fun i => (GroundTerm.toPolish t.val)[i.val]?

theorem boundedTermEncode_injective {sig : TypedSignature} {s : sig.SortSym} {k : ℕ} :
    Function.Injective (boundedTermEncode (sig := sig) (s := s) (k := k)) := by
  intro t₁ t₂ h
  have hlen₁ : (GroundTerm.toPolish t₁.val).length ≤ k := by
    rw [GroundTerm.length_toPolish]; exact t₁.property.2
  have hlen₂ : (GroundTerm.toPolish t₂.val).length ≤ k := by
    rw [GroundTerm.length_toPolish]; exact t₂.property.2
  have hlist : GroundTerm.toPolish t₁.val = GroundTerm.toPolish t₂.val := by
    refine List.ext_getElem? fun i => ?_
    by_cases hi : i < k
    · exact congrFun h ⟨i, hi⟩
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
  have hpol : GroundTerm.toPolishList [t₁.val] = GroundTerm.toPolishList [t₂.val] := by
    simpa [GroundTerm.toPolishList] using hlist
  have hwt₁ : GroundTerm.WellTypedList sig [t₁.val] [s] := ⟨t₁.property.1, trivial⟩
  have hwt₂ : GroundTerm.WellTypedList sig [t₂.val] [s] := ⟨t₂.property.1, trivial⟩
  exact Subtype.ext (List.singleton_injective (GroundTerm.toPolishList_injective hwt₁ hwt₂ hpol))

/-- Noncomputable `Fintype` instance on `BoundedTerm sig s k` for finite signatures. -/
noncomputable instance instFintypeBoundedTerm {sig : TypedSignature} [Fintype sig.FunSym]
    (s : sig.SortSym) (k : ℕ) : Fintype (BoundedTerm sig s k) := by
  classical
  exact Fintype.ofInjective boundedTermEncode boundedTermEncode_injective

/-- Finite list of all well-typed ground terms of sort `s` and size `≤ k`. -/
@[expose] noncomputable def boundedTermsOfSort (sig : TypedSignature) [Fintype sig.FunSym]
    (s : sig.SortSym) (k : ℕ) : List (GroundTerm sig.FunSym) :=
  (Finset.univ : Finset (BoundedTerm sig s k)).toList.map Subtype.val

theorem mem_boundedTermsOfSort_iff (sig : TypedSignature) [Fintype sig.FunSym]
    {s : sig.SortSym} {k : ℕ} {t : GroundTerm sig.FunSym} :
    t ∈ boundedTermsOfSort sig s k ↔ GroundTerm.WellTyped sig t s ∧ t.size ≤ k := by
  simp only [boundedTermsOfSort, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨b, rfl⟩; exact b.property
  · rintro ⟨hw, hs⟩; exact ⟨⟨t, hw, hs⟩, rfl⟩

/-- Encoded list of all well-typed ground terms of sort `s` and size `≤ k`. -/
@[expose] noncomputable def boundedTermsOfSortEnc (sig : TypedSignature) [Fintype sig.FunSym]
    (s : sig.SortSym) (k : ℕ) : List (List (Option ℕ)) :=
  (boundedTermsOfSort sig s k).map (encodeGroundTerm sig)

theorem mem_boundedTermsOfSortEnc_iff (sig : TypedSignature) [Fintype sig.FunSym]
    {s : sig.SortSym} {k : ℕ} {e : List (Option ℕ)} :
    e ∈ boundedTermsOfSortEnc sig s k ↔
      ∃ t : GroundTerm sig.FunSym,
        GroundTerm.WellTyped sig t s ∧ t.size ≤ k ∧ encodeGroundTerm sig t = e := by
  simp only [boundedTermsOfSortEnc, List.mem_map, mem_boundedTermsOfSort_iff]
  constructor
  · rintro ⟨t, ⟨hw, hs⟩, rfl⟩; exact ⟨t, hw, hs, rfl⟩
  · rintro ⟨t, hw, hs, rfl⟩; exact ⟨t, ⟨hw, hs⟩, rfl⟩

end BoundedTerms

/-! ### Executable Raw Pattern Matching, Substitution, and Step Checkers -/

section RawFOMatching

variable (sig : TypedSignature)

/-- Fixed boolean indicator recording whether every variable sort `varSort i` is inhabited by
some well-typed ground term. -/
@[expose] noncomputable def allVarSortsInhabited (varSort : ℕ → sig.SortSym) : Bool := by
  classical
  exact decide (∀ i : ℕ, ∃ t : GroundTerm sig.FunSym, GroundTerm.WellTyped sig t (varSort i))

theorem allVarSortsInhabited_iff (varSort : ℕ → sig.SortSym) :
    allVarSortsInhabited sig varSort = true ↔
      ∀ i : ℕ, ∃ t : GroundTerm sig.FunSym, GroundTerm.WellTyped sig t (varSort i) := by
  simp [allVarSortsInhabited]

section
variable [Fintype sig.PredSym] [Fintype sig.FunSym]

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
      exact List.Perm.trans List.perm_middle (ih.cons a)
    · simp only [↓reduceIte, Bool.not_true, List.cons_append]
      exact ih.cons a

/-- Table-driven matching of a fixed `PatternFact` against a `RawFOFact` via `bfList sig k`. -/
@[expose] noncomputable def matchFactRaw (k : ℕ) (P : PatternFact sig) (f : RawFOFact) :
    Option (List (ℕ × List (Option ℕ))) := by
  classical
  exact (bfList sig k).foldr (fun b acc =>
    if decide (encodeGroundFact sig b.val = f) then
      (matchFact P b.val).map (List.map fun vt => (vt.1, encodeGroundTerm sig vt.2))
    else acc) none

theorem matchFactRaw_def (k : ℕ) (P : PatternFact sig) (f : RawFOFact) :
    matchFactRaw sig k P f =
      let _ := Classical.decEq sig.PredSym
      let _ := Classical.decEq sig.FunSym
      (bfList sig k).foldr (fun b acc =>
        if decide (encodeGroundFact sig b.val = f) then
          (matchFact P b.val).map (List.map fun vt => (vt.1, encodeGroundTerm sig vt.2))
        else acc) none := by
  classical
  rfl

theorem matchFactRaw_eq_of_isBounded {k : ℕ} (P : PatternFact sig) {f : RawFOFact}
    (hf : isBoundedFactRaw sig k f = true) :
    let _ := Classical.decEq sig.PredSym
    let _ := Classical.decEq sig.FunSym
    matchFactRaw sig k P f =
      (matchFact P (decodeBoundedFactRaw sig k f)).map
        (List.map fun vt => (vt.1, encodeGroundTerm sig vt.2)) := by
  classical
  unfold matchFactRaw
  have hdec := encodeGroundFact_decodeBoundedFactRaw sig hf
  let F := decodeBoundedFactRaw sig k f
  let res := (matchFact P F).map (List.map fun vt => (vt.1, encodeGroundTerm sig vt.2))
  have hfold : ∀ (l : List (BoundedFact sig k)),
      (∀ b ∈ l, encodeGroundFact sig b.val = f → b.val = F) →
      (l.foldr (fun b acc =>
        if decide (encodeGroundFact sig b.val = f) then
          (matchFact P b.val).map (List.map fun vt => (vt.1, encodeGroundTerm sig vt.2))
        else acc) none = res ∧ (⟨F, hdec.2.1, hdec.2.2⟩ ∈ l)) ∨
      (l.foldr (fun b acc =>
        if decide (encodeGroundFact sig b.val = f) then
          (matchFact P b.val).map (List.map fun vt => (vt.1, encodeGroundTerm sig vt.2))
        else acc) none = none ∧ (⟨F, hdec.2.1, hdec.2.2⟩ ∉ l)) := by
    intro l hl
    induction l with
    | nil => exact Or.inr ⟨rfl, by simp⟩
    | cons b t ih =>
      obtain ⟨ih_val, ih_mem⟩ | ⟨ih_none, ih_nmem⟩ :=
          ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
      · dsimp only [List.foldr]
        by_cases hb : encodeGroundFact sig b.val = f
        · have hbF : b.val = F := hl b (List.mem_cons_self ..) hb
          split_ifs with hif
          · rw [hbF]; exact Or.inl ⟨rfl, List.mem_cons_of_mem _ ih_mem⟩
          · exact False.elim (hif (decide_eq_true hb))
        · split_ifs with hif
          · exact False.elim (hb (of_decide_eq_true hif))
          · exact Or.inl ⟨ih_val, List.mem_cons_of_mem _ ih_mem⟩
      · dsimp only [List.foldr]
        by_cases hb : encodeGroundFact sig b.val = f
        · have hbF : b.val = F := hl b (List.mem_cons_self ..) hb
          have hsub : b = ⟨F, hdec.2.1, hdec.2.2⟩ := Subtype.ext hbF
          split_ifs with hif
          · rw [hbF]; exact Or.inl ⟨rfl, hsub ▸ List.mem_cons_self ..⟩
          · exact False.elim (hif (decide_eq_true hb))
        · split_ifs with hif
          · exact False.elim (hb (of_decide_eq_true hif))
          · have hne : (⟨F, hdec.2.1, hdec.2.2⟩ : BoundedFact sig k) ≠ b :=
              fun h => hb (by rw [← h]; exact hdec.1)
            exact Or.inr ⟨ih_none, by simp [hne, ih_nmem]⟩
  have huniq : ∀ b ∈ bfList sig k, encodeGroundFact sig b.val = f → b.val = F := by
    intro b _ hb
    exact encodeGroundFact_injective (hb.trans hdec.1.symm)
  rcases hfold (bfList sig k) huniq with ⟨heq, _⟩ | ⟨_, hnmem⟩
  · exact heq
  · exact False.elim (hnmem (mem_bfList sig ⟨F, hdec.2.1, hdec.2.2⟩))

/-- Check that an environment assigns consistent raw term encodings to repeated variables. -/
@[expose] def envConsistent (env : List (ℕ × List (Option ℕ))) : Bool :=
  env.all fun p => env.all fun q => !decide (p.1 = q.1) || decide (p.2 = q.2)

theorem envConsistent_def (env : List (ℕ × List (Option ℕ))) :
    envConsistent env =
      env.all fun p => env.all fun q => !decide (p.1 = q.1) || decide (p.2 = q.2) := rfl

theorem envConsistent_iff (env : List (ℕ × List (Option ℕ))) :
    envConsistent env = true ↔ ∀ p ∈ env, ∀ q ∈ env, p.1 = q.1 → p.2 = q.2 := by
  simp only [envConsistent, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq]
  constructor
  · intro h p hp q hq heq
    rcases h p hp q hq with hne | h2
    · exact absurd heq hne
    · exact h2
  · intro h p hp q hq
    by_cases heq : p.1 = q.1
    · exact Or.inr (h p hp q hq heq)
    · exact Or.inl heq

/-- Check that a time-variable assignment assigns consistent timestamps to repeated variables. -/
@[expose] def timeAssignConsistent (tAssign : List (ℕ × ℕ)) : Bool :=
  tAssign.all fun p => tAssign.all fun q => !decide (p.1 = q.1) || decide (p.2 = q.2)

theorem timeAssignConsistent_def (tAssign : List (ℕ × ℕ)) :
    timeAssignConsistent tAssign =
      tAssign.all fun p => tAssign.all fun q => !decide (p.1 = q.1) || decide (p.2 = q.2) := rfl

theorem timeAssignConsistent_iff (tAssign : List (ℕ × ℕ)) :
    timeAssignConsistent tAssign = true ↔
      ∀ p ∈ tAssign, ∀ q ∈ tAssign, p.1 = q.1 → p.2 = q.2 := by
  simp only [timeAssignConsistent, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq]
  constructor
  · intro h p hp q hq heq
    rcases h p hp q hq with hne | h2
    · exact absurd heq hne
    · exact h2
  · intro h p hp q hq
    by_cases heq : p.1 = q.1
    · exact Or.inr (h p hp q hq heq)
    · exact Or.inl heq

/-- Lookup a time variable's value in a time-variable assignment list. -/
@[expose] def lookupTime (tAssign : List (ℕ × ℕ)) (tv : ℕ) : ℕ :=
  ((tAssign.find? fun p => decide (p.1 = tv)).getD (0, 0)).2

theorem lookupTime_def (tAssign : List (ℕ × ℕ)) (tv : ℕ) :
    lookupTime tAssign tv = ((tAssign.find? fun p => decide (p.1 = tv)).getD (0, 0)).2 := rfl

theorem lookupTime_eq_of_mem {tAssign : List (ℕ × ℕ)}
    (hcons : timeAssignConsistent tAssign = true) {tv t : ℕ} (hmem : (tv, t) ∈ tAssign) :
    lookupTime tAssign tv = t := by
  unfold lookupTime
  cases hfind : tAssign.find? (fun p => decide (p.1 = tv)) with
  | none =>
      exfalso
      have := List.find?_eq_none.mp hfind (tv, t) hmem
      simp at this
  | some p =>
      have hp_mem := List.mem_of_find?_eq_some hfind
      have hp_eq : p.1 = tv :=
        of_decide_eq_true (List.find?_some (l := tAssign) (p := fun q => decide (q.1 = tv)) hfind)
      exact (timeAssignConsistent_iff tAssign).mp hcons p hp_mem (tv, t) hmem hp_eq

/-- Evaluate a two-variable time comparison constraint on `(off, a, b)`. -/
@[expose] def evalTwoTime (op : ConstraintOp) (off a b : ℕ) : Bool :=
  match op with
  | .gtAdd => decide (b + off < a)
  | .gtSub => decide (b < a + off)
  | .eqAdd => decide (a = b + off)
  | .eqSub => decide (a + off = b)
  | .geAdd => decide (b + off ≤ a)
  | .geSub => decide (b ≤ a + off)

/-- Evaluate a `TimeConstraint ℕ` against a time-variable assignment list. -/
@[expose] def evalTimeConstraint (tAssign : List (ℕ × ℕ)) (c : TimeConstraint ℕ) : Bool :=
  evalTwoTime c.op c.offset (lookupTime tAssign c.lhs) (lookupTime tAssign c.rhs)

theorem evalTimeConstraint_match (c : TimeConstraint ℕ) :
    (fun tAssign => evalTimeConstraint tAssign c) =
      match c.op with
      | .gtAdd => fun tAssign =>
          decide (lookupTime tAssign c.rhs + c.offset < lookupTime tAssign c.lhs)
      | .gtSub => fun tAssign =>
          decide (lookupTime tAssign c.rhs < lookupTime tAssign c.lhs + c.offset)
      | .eqAdd => fun tAssign =>
          decide (lookupTime tAssign c.lhs = lookupTime tAssign c.rhs + c.offset)
      | .eqSub => fun tAssign =>
          decide (lookupTime tAssign c.lhs + c.offset = lookupTime tAssign c.rhs)
      | .geAdd => fun tAssign =>
          decide (lookupTime tAssign c.rhs + c.offset ≤ lookupTime tAssign c.lhs)
      | .geSub => fun tAssign =>
          decide (lookupTime tAssign c.rhs ≤ lookupTime tAssign c.lhs + c.offset) := by
  rcases c with ⟨lhs, rhs, op, offset⟩
  cases op <;> rfl

theorem evalTimeConstraint_eq_iff {tAssign : List (ℕ × ℕ)} (τ : ℕ → ℕ) (c : TimeConstraint ℕ)
    (hl : lookupTime tAssign c.lhs = τ c.lhs) (hr : lookupTime tAssign c.rhs = τ c.rhs) :
    evalTimeConstraint tAssign c = true ↔ c.eval τ := by
  rcases c with ⟨lhs, rhs, op, offset⟩
  dsimp only [evalTimeConstraint, evalTwoTime] at *
  rw [hl, hr]
  cases op <;> simp

/-- Lookup a variable's raw term encoding in an environment list. -/
@[expose] def envLookup (env : List (ℕ × List (Option ℕ))) (v : ℕ) : List (Option ℕ) :=
  ((env.find? fun p => decide (p.1 = v)).getD (0, [])).2

theorem envLookup_def (env : List (ℕ × List (Option ℕ))) (v : ℕ) :
    envLookup env v = ((env.find? fun p => decide (p.1 = v)).getD (0, [])).2 := rfl

theorem envLookup_eq_of_mem {env : List (ℕ × List (Option ℕ))}
    (hcons : envConsistent env = true) {v : ℕ} {e : List (Option ℕ)} (hmem : (v, e) ∈ env) :
    envLookup env v = e := by
  unfold envLookup
  cases hfind : env.find? (fun p => decide (p.1 = v)) with
  | none =>
      exfalso
      have := List.find?_eq_none.mp hfind (v, e) hmem
      simp at this
  | some p =>
      have hp_mem := List.mem_of_find?_eq_some hfind
      have hp_eq : p.1 = v :=
        of_decide_eq_true (List.find?_some (l := env) (p := fun q => decide (q.1 = v)) hfind)
      exact (envConsistent_iff env).mp hcons p hp_mem (v, e) hmem hp_eq

/-- Substitute raw term encodings from `env` into a fixed `Term sig.FunSym`. -/
@[expose] noncomputable def substTermEnc :
    Term sig.FunSym → List (ℕ × List (Option ℕ)) → List (Option ℕ)
  | .var i, env => envLookup env i
  | .app f args, env =>
      some (Fintype.equivFin sig.FunSym f).val ::
        (args.map (fun a => substTermEnc a env)).flatten ++ [none]

omit [Fintype sig.PredSym] in
theorem substTermEnc_var (i : ℕ) (env : List (ℕ × List (Option ℕ))) :
    substTermEnc sig (.var i) env = envLookup env i := by simp [substTermEnc]

omit [Fintype sig.PredSym] in
theorem substTermEnc_app (f : sig.FunSym) (args : List (Term sig.FunSym))
    (env : List (ℕ × List (Option ℕ))) :
    substTermEnc sig (.app f args) env =
      some (Fintype.equivFin sig.FunSym f).val ::
        (args.map (fun a => substTermEnc sig a env)).flatten ++ [none] := by simp [substTermEnc]

/-- Substitute raw term encodings from `env` into a fixed `PatternFact sig`. -/
@[expose] noncomputable def substFactEnc
    (Q : PatternFact sig) (env : List (ℕ × List (Option ℕ))) : RawFOFact :=
  ((Fintype.equivFin sig.PredSym Q.pred).val,
    (Q.args.map (fun a => substTermEnc sig a env)).flatten)

theorem substFactEnc_def (Q : PatternFact sig) (env : List (ℕ × List (Option ℕ))) :
    substFactEnc sig Q env =
      ((Fintype.equivFin sig.PredSym Q.pred).val,
        (Q.args.map (fun a => substTermEnc sig a env)).flatten) := rfl

end

mutual
  theorem substTermEnc_eq {sig : TypedSignature} [Fintype sig.FunSym]
      {σ : ℕ → GroundTerm sig.FunSym} {env : List (ℕ × List (Option ℕ))}
      (hcons : envConsistent env = true)
      (henv : ∀ v ∈ env, encodeGroundTerm sig (σ v.1) = v.2) :
      ∀ (t : Term sig.FunSym),
        (∀ v ∈ termVars t, ∃ e, (v, e) ∈ env) →
        substTermEnc sig t env = encodeGroundTerm sig (t.subst σ)
    | .var i, hv => by
        obtain ⟨e, he⟩ := hv i (by simp [termVars])
        rw [substTermEnc, envLookup_eq_of_mem hcons he, Term.subst_var, henv _ he]
    | .app f args, hv => by
        rw [substTermEnc, Term.subst_app, encodeGroundTerm]
        congr 2
        exact substTermListEnc_eq hcons henv args (by simpa [termVars] using hv)

  theorem substTermListEnc_eq {sig : TypedSignature} [Fintype sig.FunSym]
      {σ : ℕ → GroundTerm sig.FunSym} {env : List (ℕ × List (Option ℕ))}
      (hcons : envConsistent env = true)
      (henv : ∀ v ∈ env, encodeGroundTerm sig (σ v.1) = v.2) :
      ∀ (ts : List (Term sig.FunSym)),
        (∀ v ∈ termListVars ts, ∃ e, (v, e) ∈ env) →
        (ts.map (fun a => substTermEnc sig a env)).flatten =
          encodeGroundTerms sig (Term.substList σ ts)
    | [], _ => by simp [Term.substList, encodeGroundTerms]
    | t :: ts, hv => by
        simp only [List.map_cons, List.flatten_cons, Term.substList, encodeGroundTerms]
        have h1 : substTermEnc sig t env = encodeGroundTerm sig (t.subst σ) :=
          substTermEnc_eq hcons henv t (fun v hvt =>
            hv v (by simp [termListVars, hvt]))
        have h2 : (ts.map (fun a => substTermEnc sig a env)).flatten =
            encodeGroundTerms sig (Term.substList σ ts) :=
          substTermListEnc_eq hcons henv ts (fun v hvts =>
            hv v (by simp [termListVars, hvts]))
        rw [h1, h2]
end

theorem substFactEnc_eq {sig : TypedSignature} [Fintype sig.PredSym] [Fintype sig.FunSym]
    {σ : ℕ → GroundTerm sig.FunSym} {env : List (ℕ × List (Option ℕ))}
    (hcons : envConsistent env = true)
    (henv : ∀ v ∈ env, encodeGroundTerm sig (σ v.1) = v.2)
    (Q : PatternFact sig) (hv : ∀ v ∈ factVars Q, ∃ e, (v, e) ∈ env) :
    substFactEnc sig Q env = encodeGroundFact sig (Q.subst σ) :=
  Prod.ext rfl (substTermListEnc_eq hcons henv Q.args (by simpa [factVars] using hv))

/-- Fixed list of variable indices appearing in `r.created` that do not appear in
`r.consumed ++ r.preserved`. -/
@[expose] def freshVarsOfRule (r : InstantaneousRule sig) : List ℕ :=
  let preVars := factListVars (r.consumed ++ r.preserved)
  (factListVars r.created).dedup.filter fun v => !(preVars.any fun u => decide (u = v))

theorem freshVarsOfRule_def (r : InstantaneousRule sig) :
    freshVarsOfRule sig r =
      (factListVars r.created).dedup.filter
        fun v => !((factListVars (r.consumed ++ r.preserved)).any fun u => decide (u = v)) := rfl

/-- Enumerate bounded well-typed ground-term extensions for fresh variables `vs` in `r.created`. -/
@[expose] noncomputable def extendEnvWithFresh [Fintype sig.FunSym] (k : ℕ)
    (r : InstantaneousRule sig) :
    List ℕ → List (ℕ × List (Option ℕ)) → (List (ℕ × List (Option ℕ)) → Bool) → Bool
  | [], env, cont => envConsistent env && cont env
  | v :: vs, env, cont =>
      (boundedTermsOfSortEnc sig (r.varSort v) k).any fun termEnc =>
        extendEnvWithFresh k r vs ((v, termEnc) :: env) cont

theorem extendEnvWithFresh_nil [Fintype sig.FunSym] (k : ℕ) (r : InstantaneousRule sig)
    (env : List (ℕ × List (Option ℕ))) (cont : List (ℕ × List (Option ℕ)) → Bool) :
    extendEnvWithFresh sig k r [] env cont = (envConsistent env && cont env) := rfl

theorem extendEnvWithFresh_cons [Fintype sig.FunSym] (k : ℕ) (r : InstantaneousRule sig)
    (v : ℕ) (vs : List ℕ) (env : List (ℕ × List (Option ℕ)))
    (cont : List (ℕ × List (Option ℕ)) → Bool) :
    extendEnvWithFresh sig k r (v :: vs) env cont =
      (boundedTermsOfSortEnc sig (r.varSort v) k).any fun termEnc =>
        extendEnvWithFresh sig k r vs ((v, termEnc) :: env) cont := rfl

theorem extendEnvWithFresh_sound {sig : TypedSignature} [Fintype sig.FunSym] (k : ℕ)
    (r : InstantaneousRule sig) :
    ∀ (vs : List ℕ) (env : List (ℕ × List (Option ℕ)))
      (cont : List (ℕ × List (Option ℕ)) → Bool),
      extendEnvWithFresh sig k r vs env cont = true →
      ∃ extra : List (ℕ × List (Option ℕ)),
        envConsistent (extra ++ env) = true ∧
        cont (extra ++ env) = true ∧
        (∀ v ∈ vs, ∃ e, (v, e) ∈ extra) ∧
        (∀ p ∈ extra, ∃ t : GroundTerm sig.FunSym,
          GroundTerm.WellTyped sig t (r.varSort p.1) ∧ encodeGroundTerm sig t = p.2)
  | [], env, cont, h => by
      simp only [extendEnvWithFresh, Bool.and_eq_true] at h
      exact ⟨[], h.1, h.2, (fun _ hv => by cases hv), (fun _ hp => by cases hp)⟩
  | v :: vs, env, cont, h => by
      simp only [extendEnvWithFresh, List.any_eq_true] at h
      rcases h with ⟨termEnc, hmem, hrec⟩
      obtain ⟨t, hwt, _, rfl⟩ := (mem_boundedTermsOfSortEnc_iff sig).mp hmem
      obtain ⟨extra, hcons, hcont, hvs, hext⟩ :=
        extendEnvWithFresh_sound k r vs ((v, encodeGroundTerm sig t) :: env) cont hrec
      refine ⟨extra ++ [(v, encodeGroundTerm sig t)], by simpa [List.append_assoc] using hcons,
        by simpa [List.append_assoc] using hcont, ?_, ?_⟩
      · intro w hw
        rcases List.mem_cons.mp hw with rfl | hws
        · exact ⟨encodeGroundTerm sig t, List.mem_append_right _ (List.mem_cons_self ..)⟩
        · obtain ⟨e, he⟩ := hvs w hws
          exact ⟨e, List.mem_append_left _ he⟩
      · intro p hp
        rcases List.mem_append.mp hp with hp | hp
        · exact hext p hp
        · rcases List.mem_singleton.mp hp with rfl
          exact ⟨t, hwt, rfl⟩

theorem extendEnvWithFresh_complete {sig : TypedSignature} [Fintype sig.FunSym] (k : ℕ)
    (r : InstantaneousRule sig) (σ : ℕ → GroundTerm sig.FunSym)
    (hσ_wt : ∀ i, GroundTerm.WellTyped sig (σ i) (r.varSort i)) :
    ∀ (vs : List ℕ) (env : List (ℕ × List (Option ℕ)))
      (cont : List (ℕ × List (Option ℕ)) → Bool),
      (∀ p ∈ env, encodeGroundTerm sig (σ p.1) = p.2) →
      (∀ v ∈ vs, (σ v).size ≤ k) →
      (∀ ext : List (ℕ × List (Option ℕ)),
        (∀ p ∈ ext, encodeGroundTerm sig (σ p.1) = p.2) →
        (∀ v ∈ vs, ∃ e, (v, e) ∈ ext) →
        cont (ext ++ env) = true) →
      extendEnvWithFresh sig k r vs env cont = true
  | [], env, cont, henv, _, hcont => by
      simp only [extendEnvWithFresh, Bool.and_eq_true]
      refine ⟨(envConsistent_iff env).mpr ?_, ?_⟩
      · intro p hp q hq heq
        rw [← henv p hp, ← henv q hq, heq]
      · simpa using hcont [] (fun _ h => by cases h) (fun _ hv => by cases hv)
  | v :: vs, env, cont, henv, hsz, hcont => by
      simp only [extendEnvWithFresh, List.any_eq_true]
      have hmem : encodeGroundTerm sig (σ v) ∈ boundedTermsOfSortEnc sig (r.varSort v) k :=
        (mem_boundedTermsOfSortEnc_iff sig).mpr
          ⟨σ v, hσ_wt v, hsz v (List.mem_cons_self ..), rfl⟩
      refine ⟨encodeGroundTerm sig (σ v), hmem, ?_⟩
      refine extendEnvWithFresh_complete k r σ hσ_wt vs ((v, encodeGroundTerm sig (σ v)) :: env)
        cont ?_ (fun w hw => hsz w (List.mem_cons_of_mem _ hw)) ?_
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · rfl
        · exact henv p hp
      · intro ext hext hvs
        have := hcont (ext ++ [(v, encodeGroundTerm sig (σ v))])
          (fun p hp => by
            rcases List.mem_append.mp hp with hp | hp
            · exact hext p hp
            · rcases List.mem_singleton.mp hp with rfl; rfl)
          (fun w hw => by
            rcases List.mem_cons.mp hw with rfl | hw
            · exact ⟨encodeGroundTerm sig (σ w), List.mem_append_right _ (List.mem_cons_self ..)⟩
            · obtain ⟨e, he⟩ := hvs w hw
              exact ⟨e, List.mem_append_left _ he⟩)
        simpa [List.append_assoc] using this

section
variable [Fintype sig.PredSym] [Fintype sig.FunSym]

/-- Lookup the global `Time` timestamp in a `(RawFOFact, timestamp)` list. -/
@[expose] noncomputable def timeOfFOPairs (pairs : List (RawFOFact × ℕ)) : ℕ :=
  ((pairs.find? fun pt => decide (pt.1 = timeRaw sig)).getD ((0, []), 0)).2

theorem timeOfFOPairs_def (pairs : List (RawFOFact × ℕ)) :
    timeOfFOPairs sig pairs =
      ((pairs.find? fun pt => decide (pt.1 = timeRaw sig)).getD ((0, []), 0)).2 := rfl

/-- Increment the timestamp of `Time` (`timeRaw sig`) in a `(RawFOFact, timestamp)` list. -/
@[expose] noncomputable def tickFOPairs (pairs : List (RawFOFact × ℕ)) : List (RawFOFact × ℕ) :=
  pairs.map fun pt => if decide (pt.1 = timeRaw sig) then (timeRaw sig, pt.2 + 1) else pt

theorem tickFOPairs_def (pairs : List (RawFOFact × ℕ)) :
    tickFOPairs sig pairs =
      pairs.map fun pt => if decide (pt.1 = timeRaw sig) then (timeRaw sig, pt.2 + 1) else pt := rfl

theorem timeOfFOPairs_eq [LinearOrder (GroundFact sig)] {Dmax k m : ℕ}
    {W : RawFODelta} (hW : rawFOValid sig Dmax k m W = true) :
    timeOfFOPairs sig (realizeFOPairs Dmax W) = (realizeFODelta sig W hW).globalTime := by
  have hW' := (rawFOValid_iff sig).mp hW
  obtain ⟨hiT_lt, hget_iT, huniqT⟩ := unique_eq_idx hW'.2.2.2.1
  let iT := W.1.idxOf (timeRaw sig)
  have hiT_lt' : iT < W.1.length := hiT_lt
  have hget_iT' : W.1[iT]'hiT_lt' = timeRaw sig := hget_iT
  unfold timeOfFOPairs
  cases hfind : (realizeFOPairs Dmax W).find? (fun pt => decide (pt.1 = timeRaw sig)) with
  | none =>
      exfalso
      have hmem : (realizeFOPairs Dmax W)[iT]'(by simpa using hiT_lt') ∈ realizeFOPairs Dmax W :=
        List.getElem_mem _
      have hnone := List.find?_eq_none.mp hfind _ hmem
      rw [getElem_realizeFOPairs, list_getD_eq_getElem _ _ hiT_lt', hget_iT'] at hnone
      exact hnone (decide_eq_true rfl)
  | some pt =>
      have hmem := List.mem_of_find?_eq_some hfind
      have hpred : pt.1 = timeRaw sig := of_decide_eq_true
        (List.find?_some (l := realizeFOPairs Dmax W) (p := fun x => decide (x.1 = timeRaw sig))
          hfind)
      rcases (mem_realizeFOPairs_iff Dmax W pt).mp hmem with ⟨j, hj, rfl⟩
      dsimp only at hpred
      rw [list_getD_eq_getElem _ _ hj] at hpred
      have hj_eq : j = iT := (huniqT j hj).mp hpred
      subst hj_eq
      rfl

theorem tickFOPairs_multiset [LinearOrder (GroundFact sig)] {Dmax k m : ℕ}
    {W : RawFODelta} (hW : rawFOValid sig Dmax k m W = true) :
    let toTF : RawFOFact × ℕ → TimestampedFact (GroundFact sig) :=
      fun pt => ⟨decodeBoundedFactRaw sig k pt.1, pt.2⟩
    (∀ pt ∈ tickFOPairs sig (realizeFOPairs Dmax W), isBoundedFactRaw sig k pt.1 = true) ∧
    Multiset.ofList ((tickFOPairs sig (realizeFOPairs Dmax W)).map toTF) =
      (realizeFODelta sig W hW).tick.toMultiset := by
  have hW' := (rawFOValid_iff sig).mp hW
  have hbd : ∀ f ∈ W.1, isBoundedFactRaw sig k f = true := hW'.2.2.1
  obtain ⟨hiT_lt, hget_iT, huniqT⟩ := unique_eq_idx hW'.2.2.2.1
  let iT := W.1.idxOf (timeRaw sig)
  have hiT_lt' : iT < W.1.length := hiT_lt
  have hget_iT' : W.1[iT]'hiT_lt' = timeRaw sig := hget_iT
  have hk_ge_1 : 1 ≤ k := by
    have hmemT : timeRaw sig ∈ W.1 := by rw [← hget_iT]; exact List.getElem_mem hiT_lt
    obtain ⟨F, _, hsz, _⟩ := (isBoundedFactRaw_iff sig).mp (hbd _ hmemT)
    have : 1 ≤ F.size := F.size_pos
    omega
  have hbd_pairs : ∀ pt ∈ realizeFOPairs Dmax W, isBoundedFactRaw sig k pt.1 = true := by
    intro pt hpt
    rcases (mem_realizeFOPairs_iff Dmax W pt).mp hpt with ⟨j, hj, rfl⟩
    rw [list_getD_eq_getElem _ _ hj]
    exact hbd _ (List.getElem_mem hj)
  have hbd_tick : ∀ pt ∈ tickFOPairs sig (realizeFOPairs Dmax W),
      isBoundedFactRaw sig k pt.1 = true := by
    intro pt hpt
    rcases List.mem_map.mp hpt with ⟨x, hx, rfl⟩
    split_ifs with h
    · exact (isBoundedFactRaw_iff sig).mpr
        ⟨GroundFact.time sig, GroundFact.wellTyped_time sig, hk_ge_1, rfl⟩
    · exact hbd_pairs x hx
  refine ⟨hbd_tick, ?_⟩
  let toTF : RawFOFact × ℕ → TimestampedFact (GroundFact sig) :=
    fun pt => ⟨decodeBoundedFactRaw sig k pt.1, pt.2⟩
  have hdecT : decodeBoundedFactRaw sig k (timeRaw sig) = GroundFact.time sig :=
    decodeBoundedFactRaw_encode sig (GroundFact.wellTyped_time sig) hk_ge_1
  have hprops := realizeFODelta_props sig W hW
  let S := realizeFODelta sig W hW
  have hpart : (realizeFOPairs Dmax W).Perm
      ((timeRaw sig, S.globalTime) ::
        (realizeFOPairs Dmax W).filter fun pt => !decide (pt.1 = timeRaw sig)) := by
    have hp := list_perm_filter_append_filter_not
      (fun pt : RawFOFact × ℕ => decide (pt.1 = timeRaw sig)) (realizeFOPairs Dmax W)
    have htimes : (realizeFOPairs Dmax W).filter (fun pt => decide (pt.1 = timeRaw sig)) =
        [(timeRaw sig, S.globalTime)] := by
      rw [realizeFOPairs_eq_map, List.filter_map]
      have hfr : (List.range W.1.length).filter
          (fun j => decide (W.1.getD j (0, []) = timeRaw sig)) = [iT] := by
        have hnod := (List.nodup_range (n := W.1.length)).filter
          (fun j => decide (W.1.getD j (0, []) = timeRaw sig))
        have hm : ∀ j, j ∈ (List.range W.1.length).filter
            (fun j => decide (W.1.getD j (0, []) = timeRaw sig)) ↔ j = iT := by
          intro j
          simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
          constructor
          · rintro ⟨hj, h0⟩; rw [list_getD_eq_getElem _ _ hj] at h0; exact (huniqT j hj).mp h0
          · rintro rfl; exact ⟨hiT_lt', by rw [list_getD_eq_getElem _ _ hiT_lt']; exact hget_iT'⟩
        cases hlst : (List.range W.1.length).filter
            (fun j => decide (W.1.getD j (0, []) = timeRaw sig)) with
        | nil => have := (hm iT).mpr rfl; rw [hlst] at this; simp at this
        | cons a t =>
          have ha := (hm a).mp (by rw [hlst]; exact List.mem_cons_self ..)
          cases t with
          | nil => rw [ha]
          | cons b t' =>
            have hb := (hm b).mp
              (by rw [hlst]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..))
            rw [hlst, List.nodup_cons] at hnod
            exact False.elim (hnod.1 (ha.trans hb.symm ▸ List.mem_cons_self ..))
      change ((List.range W.1.length).filter
        (fun j => decide (W.1.getD j (0, []) = timeRaw sig))).map
        (fun j => (W.1.getD j (0, []), ((W.2.map (diffStep Dmax)).take j).sum)) = _
      rw [hfr, List.map_singleton, list_getD_eq_getElem _ _ hiT_lt', hget_iT']
      rfl
    rw [htimes] at hp
    simpa [List.singleton_append] using hp.symm
  have htick_perm : (tickFOPairs sig (realizeFOPairs Dmax W)).Perm
      ((timeRaw sig, S.globalTime + 1) ::
        (realizeFOPairs Dmax W).filter fun pt => !decide (pt.1 = timeRaw sig)) := by
    have hmap := hpart.map (fun pt : RawFOFact × ℕ =>
      if decide (pt.1 = timeRaw sig) then (timeRaw sig, pt.2 + 1) else pt)
    refine hmap.trans ?_
    simp only [List.map_cons, decide_true, ↓reduceIte]
    have hf : ((realizeFOPairs Dmax W).filter fun pt => !decide (pt.1 = timeRaw sig)).map
        (fun pt => if decide (pt.1 = timeRaw sig) then (timeRaw sig, pt.2 + 1) else pt) =
        ((realizeFOPairs Dmax W).filter fun pt => !decide (pt.1 = timeRaw sig)) := by
      refine (List.map_congr_left fun pt hpt => ?_).trans (List.map_id _)
      have hne := (List.mem_filter.mp hpt).2
      simp only [Bool.not_eq_true'] at hne
      simp [hne]
    rw [hf]
  have hdecT_tf : toTF (timeRaw sig, S.globalTime) = ⟨GroundFact.time sig, S.globalTime⟩ :=
    TimestampedFact.ext hdecT rfl
  have hbody_eq : Multiset.ofList
      (((realizeFOPairs Dmax W).filter fun pt => !decide (pt.1 = timeRaw sig)).map toTF) =
      S.body := by
    have hm1 := Multiset.coe_eq_coe.mpr (hpart.map toTF)
    rw [List.map_cons, ← Multiset.cons_coe, ← Multiset.singleton_add, hdecT_tf,
      hprops.2.2.2, S.toMultiset_eq_singleton_add] at hm1
    exact (add_left_cancel hm1).symm
  rw [Multiset.coe_eq_coe.mpr (htick_perm.map toTF), List.map_cons, ← Multiset.cons_coe,
    ← Multiset.singleton_add, S.tick.toMultiset_eq_singleton_add, S.tick_globalTime,
    S.tick_body, hbody_eq,
    show toTF (timeRaw sig, S.globalTime + 1) = ⟨GroundFact.time sig, S.globalTime + 1⟩ from
      TimestampedFact.ext hdecT rfl]

/-- Recursive backtracking pattern matcher over `pairs : List (RawFOFact × ℕ)` for a fixed list
of `(PatternFact, timeVar)` pairs, ensuring distinct matched indices. -/
@[expose] noncomputable def matchPatsBool (k : ℕ) {γ : Type}
    (pats : List (PatternFact sig × ℕ))
    (cont : γ → List ℕ → List (ℕ × ℕ) → List (ℕ × List (Option ℕ)) → List (RawFOFact × ℕ) → Bool)
    (extra : γ) (usedIdxs : List ℕ) (tAssign : List (ℕ × ℕ))
    (env : List (ℕ × List (Option ℕ))) (pairs : List (RawFOFact × ℕ)) : Bool :=
  match pats with
  | [] => envConsistent env && timeAssignConsistent tAssign && cont extra usedIdxs tAssign env pairs
  | (P, tv) :: rest =>
      (List.range pairs.length).any fun j =>
        !(usedIdxs.any fun u => decide (u = j)) &&
        let ej := pairs.getD j ((0, []), 0)
        let m := matchFactRaw sig k P ej.1
        m.isSome &&
        matchPatsBool k rest cont extra (j :: usedIdxs) ((tv, ej.2) :: tAssign)
          (m.getD [] ++ env) pairs

theorem matchPatsBool_nil (k : ℕ) {γ : Type}
    (cont : γ → List ℕ → List (ℕ × ℕ) → List (ℕ × List (Option ℕ)) → List (RawFOFact × ℕ) → Bool)
    (extra : γ) (usedIdxs : List ℕ) (tAssign : List (ℕ × ℕ))
    (env : List (ℕ × List (Option ℕ))) (pairs : List (RawFOFact × ℕ)) :
    matchPatsBool sig k [] cont extra usedIdxs tAssign env pairs =
      (envConsistent env && timeAssignConsistent tAssign &&
        cont extra usedIdxs tAssign env pairs) :=
  rfl

theorem matchPatsBool_cons (k : ℕ) {γ : Type} (P : PatternFact sig) (tv : ℕ)
    (rest : List (PatternFact sig × ℕ))
    (cont : γ → List ℕ → List (ℕ × ℕ) → List (ℕ × List (Option ℕ)) → List (RawFOFact × ℕ) → Bool)
    (extra : γ) (usedIdxs : List ℕ) (tAssign : List (ℕ × ℕ))
    (env : List (ℕ × List (Option ℕ))) (pairs : List (RawFOFact × ℕ)) :
    matchPatsBool sig k ((P, tv) :: rest) cont extra usedIdxs tAssign env pairs =
      (List.range pairs.length).any fun j =>
        !(usedIdxs.any fun u => decide (u = j)) &&
        ((matchFactRaw sig k P (pairs.getD j ((0, []), 0)).1).isSome &&
        matchPatsBool sig k rest cont extra (j :: usedIdxs)
          ((tv, (pairs.getD j ((0, []), 0)).2) :: tAssign)
          ((matchFactRaw sig k P (pairs.getD j ((0, []), 0)).1).getD [] ++ env) pairs) :=
  rfl

end

theorem matchPatsBool_sound {sig : TypedSignature} [Fintype sig.PredSym] [Fintype sig.FunSym]
    {k : ℕ} {varSort : ℕ → sig.SortSym} {γ : Type}
    (cont : γ → List ℕ → List (ℕ × ℕ) → List (ℕ × List (Option ℕ)) → List (RawFOFact × ℕ) → Bool)
    (extra : γ) (pairs : List (RawFOFact × ℕ))
    (hbd : ∀ pt ∈ pairs, isBoundedFactRaw sig k pt.1 = true) :
    ∀ (pats : List (PatternFact sig × ℕ)) (usedIdxs : List ℕ) (tAssign : List (ℕ × ℕ))
      (env : List (ℕ × List (Option ℕ))),
      (∀ p ∈ pats, PatternFact.WellTyped sig varSort p.1) →
      matchPatsBool sig k pats cont extra usedIdxs tAssign env pairs = true →
      ∃ (picked : List ℕ) (tNew : List (ℕ × ℕ)) (binds : List (ℕ × List (Option ℕ))),
        ∃ (hlen : picked.length = pats.length),
        picked.Nodup ∧
        (∀ j ∈ picked, j < pairs.length ∧ j ∉ usedIdxs) ∧
        envConsistent (binds ++ env) = true ∧
        timeAssignConsistent (tNew ++ tAssign) = true ∧
        (∀ p ∈ binds, ∃ t : GroundTerm sig.FunSym,
          GroundTerm.WellTyped sig t (varSort p.1) ∧ encodeGroundTerm sig t = p.2) ∧
        cont extra (picked.reverse ++ usedIdxs) (tNew ++ tAssign) (binds ++ env) pairs = true ∧
        (∀ (σ : ℕ → GroundTerm sig.FunSym) (τ : ℕ → ℕ),
          (∀ p ∈ binds, encodeGroundTerm sig (σ p.1) = p.2) →
          (∀ p ∈ tNew, τ p.1 = p.2) →
          ∀ i (hi : i < pats.length),
            let j := picked[i]'(hlen ▸ hi)
            ∃ hj : j < pairs.length,
              decodeBoundedFactRaw sig k (pairs[j]'hj).1 = (pats[i]'hi).1.subst σ ∧
              (pairs[j]'hj).2 = τ (pats[i]'hi).2) ∧
        (∀ v ∈ factListVars pats, ∃ p ∈ binds, p.1 = v)
  | [], usedIdxs, tAssign, env, _, h => by
      simp only [matchPatsBool, Bool.and_eq_true] at h
      exact ⟨[], [], [], rfl, List.nodup_nil, (fun _ hj => by cases hj), h.1.1, h.1.2,
        (fun _ hp => by cases hp), h.2, (fun _ _ _ _ i hi => by cases hi),
        (fun _ hv => by cases hv)⟩
  | (P, tv) :: rest, usedIdxs, tAssign, env, hwt, h => by
      classical
      simp only [matchPatsBool, List.any_eq_true, List.mem_range, Bool.and_eq_true,
        Bool.not_eq_true'] at h
      rcases h with ⟨j, hj_lt, hnotused, hisSome, hrec⟩
      have hj_nmem : j ∉ usedIdxs := by
        intro hm
        have : (usedIdxs.any fun u => decide (u = j)) = true :=
          List.any_eq_true.mpr ⟨j, hm, decide_eq_true rfl⟩
        simp [this] at hnotused
      have hbd_j : isBoundedFactRaw sig k (pairs.getD j ((0, []), 0)).1 = true := by
        rw [list_getD_eq_getElem _ _ hj_lt]
        exact hbd _ (List.getElem_mem hj_lt)
      have hmr := matchFactRaw_eq_of_isBounded sig P hbd_j
      rw [hmr] at hisSome hrec
      cases hmf : matchFact P (decodeBoundedFactRaw sig k (pairs.getD j ((0, []), 0)).1) with
      | none => rw [hmf] at hisSome; simp at hisSome
      | some rawL =>
        let newBinds := rawL.map fun vt => (vt.1, encodeGroundTerm sig vt.2)
        have hmr_eq : (matchFact P (decodeBoundedFactRaw sig k (pairs.getD j ((0, []), 0)).1)).map
            (List.map fun vt => (vt.1, encodeGroundTerm sig vt.2)) = some newBinds := by
          rw [hmf]; rfl
        rw [hmr_eq] at hrec
        simp only [Option.getD_some] at hrec
        have hwt_P : PatternFact.WellTyped sig varSort P := hwt (P, tv) (List.mem_cons_self ..)
        have hwt_rest : ∀ p ∈ rest, PatternFact.WellTyped sig varSort p.1 :=
          fun p hp => hwt p (List.mem_cons_of_mem _ hp)
        obtain ⟨picked_r, tNew_r, binds_r, hlen_r, hnod_r, hmem_r, hcons_r, htcons_r,
          hbinds_r, hcont_r, hmatch_r, hvars_r⟩ :=
          matchPatsBool_sound cont extra pairs hbd rest (j :: usedIdxs)
            ((tv, (pairs.getD j ((0, []), 0)).2) :: tAssign) (newBinds ++ env) hwt_rest hrec
        refine ⟨j :: picked_r, tNew_r ++ [(tv, (pairs.getD j ((0, []), 0)).2)],
          binds_r ++ newBinds, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp [hlen_r]
        · refine List.nodup_cons.mpr ⟨?_, hnod_r⟩
          intro hjm
          exact (hmem_r j hjm).2 (List.mem_cons_self ..)
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact ⟨hj_lt, hj_nmem⟩
          · have := hmem_r x hx
            exact ⟨this.1, fun hxu => this.2 (List.mem_cons_of_mem _ hxu)⟩
        · simpa [List.append_assoc] using hcons_r
        · simpa [List.append_assoc] using htcons_r
        · intro p hp
          rcases List.mem_append.mp hp with hp | hp
          · exact hbinds_r p hp
          · rcases List.mem_map.mp hp with ⟨vt, hvt, rfl⟩
            have hdec := encodeGroundFact_decodeBoundedFactRaw sig hbd_j
            exact ⟨vt.2, matchFact_wellTyped hwt_P hdec.2.1 hmf vt hvt, rfl⟩
        · simpa [List.reverse_cons, List.append_assoc] using hcont_r
        · intro σ τ hσ hτ i hi
          cases i with
          | zero =>
            dsimp only [List.getElem_cons_zero]
            refine ⟨hj_lt, ?_, ?_⟩
            · have hσ_rawL : ∀ vt ∈ rawL, σ vt.1 = vt.2 := by
                intro vt hvt
                have hm := hσ (vt.1, encodeGroundTerm sig vt.2)
                  (List.mem_append_right _ (List.mem_map.mpr ⟨vt, hvt, rfl⟩))
                exact encodeGroundTerm_injective hm
              rw [← list_getD_eq_getElem pairs ((0, []), 0) hj_lt]
              exact (matchFact_sound hmf hσ_rawL).symm
            · have ht := hτ (tv, (pairs.getD j ((0, []), 0)).2)
                (List.mem_append_right _ (List.mem_singleton_self ..))
              rw [← list_getD_eq_getElem pairs ((0, []), 0) hj_lt]
              exact ht.symm
          | succ i' =>
            exact hmatch_r σ τ
              (fun p hp => hσ p (List.mem_append_left _ hp))
              (fun p hp => hτ p (List.mem_append_left _ hp))
              i' (Nat.lt_of_succ_lt_succ hi)
        · intro v hv
          simp only [factListVars, List.map_cons, List.flatten_cons, List.mem_append] at hv
          rcases hv with hvP | hvr
          · obtain ⟨p, hp, rfl⟩ := matchFact_vars_mem hmf v hvP
            exact ⟨(p.1, encodeGroundTerm sig p.2),
              List.mem_append_right _ (List.mem_map.mpr ⟨p, hp, rfl⟩), rfl⟩
          · obtain ⟨p, hp, rfl⟩ := hvars_r v hvr
            exact ⟨p, List.mem_append_left _ hp, rfl⟩

/-- Extract a well-typed substitution `σ : ℕ → GroundTerm sig.FunSym` from a well-typed raw
environment list and witness of sort inhabitation. -/
@[expose] noncomputable def substOfEnv {sig : TypedSignature} [Fintype sig.FunSym]
    (varSort : ℕ → sig.SortSym) (hinhab : allVarSortsInhabited sig varSort = true)
    (env : List (ℕ × List (Option ℕ))) : ℕ → GroundTerm sig.FunSym := fun i =>
  let _ := Classical.propDecidable
  if h : ∃ p ∈ env, p.1 = i then
    let p := Classical.choose h
    if hwt : ∃ t : GroundTerm sig.FunSym,
        GroundTerm.WellTyped sig t (varSort p.1) ∧ encodeGroundTerm sig t = p.2 then
      Classical.choose hwt
    else Classical.choose ((allVarSortsInhabited_iff sig varSort).mp hinhab i)
  else Classical.choose ((allVarSortsInhabited_iff sig varSort).mp hinhab i)

theorem substOfEnv_wellTyped {sig : TypedSignature} [Fintype sig.FunSym]
    (varSort : ℕ → sig.SortSym) (hinhab : allVarSortsInhabited sig varSort = true)
    {env : List (ℕ × List (Option ℕ))}
    (henv_wt : ∀ p ∈ env, ∃ t : GroundTerm sig.FunSym,
      GroundTerm.WellTyped sig t (varSort p.1) ∧ encodeGroundTerm sig t = p.2) :
    ∀ i, GroundTerm.WellTyped sig (substOfEnv varSort hinhab env i) (varSort i) := by
  intro i
  classical
  unfold substOfEnv
  by_cases h : ∃ p ∈ env, p.1 = i
  · rw [dite_eq_left h]
    have hspec := Classical.choose_spec h
    have hwt : ∃ t : GroundTerm sig.FunSym,
        GroundTerm.WellTyped sig t (varSort (Classical.choose h).1) ∧
        encodeGroundTerm sig t = (Classical.choose h).2 := henv_wt _ hspec.1
    rw [dite_eq_left hwt]
    simpa [hspec.2] using (Classical.choose_spec hwt).1
  · rw [dite_eq_right h]
    exact Classical.choose_spec ((allVarSortsInhabited_iff sig varSort).mp hinhab i)

theorem substOfEnv_eq_of_mem {sig : TypedSignature} [Fintype sig.FunSym]
    (varSort : ℕ → sig.SortSym) (hinhab : allVarSortsInhabited sig varSort = true)
    {env : List (ℕ × List (Option ℕ))}
    (hcons : envConsistent env = true)
    (henv_wt : ∀ p ∈ env, ∃ t : GroundTerm sig.FunSym,
      GroundTerm.WellTyped sig t (varSort p.1) ∧ encodeGroundTerm sig t = p.2) :
    ∀ p ∈ env, encodeGroundTerm sig (substOfEnv varSort hinhab env p.1) = p.2 := by
  intro p hp
  classical
  have hex : ∃ q ∈ env, q.1 = p.1 := ⟨p, hp, rfl⟩
  unfold substOfEnv
  rw [dite_eq_left hex]
  have hq := Classical.choose_spec hex
  have hwt : ∃ t : GroundTerm sig.FunSym,
      GroundTerm.WellTyped sig t (varSort (Classical.choose hex).1) ∧
      encodeGroundTerm sig t = (Classical.choose hex).2 := henv_wt _ hq.1
  rw [dite_eq_left hwt]
  have henc := (Classical.choose_spec hwt).2
  have heq_val := (envConsistent_iff env).mp hcons (Classical.choose hex) hq.1 p hp hq.2
  exact henc.trans heq_val

theorem matchPatsBool_complete {sig : TypedSignature} [Fintype sig.PredSym] [Fintype sig.FunSym]
    {k : ℕ} {γ : Type}
    (cont : γ → List ℕ → List (ℕ × ℕ) → List (ℕ × List (Option ℕ)) →
      List (RawFOFact × ℕ) → Bool)
    (extra : γ) (pairs : List (RawFOFact × ℕ))
    (hbd : ∀ pt ∈ pairs, isBoundedFactRaw sig k pt.1 = true)
    (σ : ℕ → GroundTerm sig.FunSym) (τ : ℕ → ℕ) :
    ∀ (pats : List (PatternFact sig × ℕ)) (picked usedIdxs : List ℕ)
      (tAssign : List (ℕ × ℕ)) (env : List (ℕ × List (Option ℕ)))
      (hlen : picked.length = pats.length),
      picked.Nodup →
      (∀ i (hi : i < pats.length),
        let j := picked[i]'(hlen ▸ hi)
        ∃ hj : j < pairs.length,
          j ∉ usedIdxs ∧
          decodeBoundedFactRaw sig k (pairs[j]'hj).1 = (pats[i]'hi).1.subst σ ∧
          (pairs[j]'hj).2 = τ (pats[i]'hi).2) →
      envConsistent env = true →
      (∀ p ∈ env, encodeGroundTerm sig (σ p.1) = p.2) →
      timeAssignConsistent tAssign = true →
      (∀ p ∈ tAssign, τ p.1 = p.2) →
      (∀ (tNew : List (ℕ × ℕ)) (binds : List (ℕ × List (Option ℕ))),
        (∀ p ∈ binds, encodeGroundTerm sig (σ p.1) = p.2) →
        (∀ p ∈ tNew, τ p.1 = p.2) →
        (∀ q ∈ pats, (q.2, τ q.2) ∈ tNew) →
        (∀ v ∈ factListVars pats, ∃ p ∈ binds, p.1 = v) →
        cont extra (picked.reverse ++ usedIdxs) (tNew ++ tAssign) (binds ++ env) pairs = true) →
      matchPatsBool sig k pats cont extra usedIdxs tAssign env pairs = true
  | [], [], usedIdxs, tAssign, env, _, _, _, hcons, _, htcons, _, hcont => by
      simp only [matchPatsBool, Bool.and_eq_true]
      refine ⟨⟨hcons, htcons⟩, ?_⟩
      simpa using hcont [] [] (fun _ h => by cases h) (fun _ h => by cases h)
        (fun _ hq => by cases hq) (fun _ hv => by cases hv)
  | [], _ :: _, _, _, _, hlen, _, _, _, _, _, _, _ => by simp at hlen
  | _ :: _, [], _, _, _, hlen, _, _, _, _, _, _, _ => by simp at hlen
  | (P, tv) :: rest, j :: picked_r, usedIdxs, tAssign, env,
      hlen, hnod, hmatch, hcons, henv, htcons, htassign, hcont => by
      classical
      have h0 := hmatch 0 (Nat.zero_lt_succ _)
      rcases h0 with ⟨hj_lt, hj_nmem, hdec_j, ht_j⟩
      dsimp only [List.getElem_cons_zero] at hj_lt hj_nmem hdec_j ht_j
      have hj_getD : pairs.getD j ((0, []), 0) = pairs[j]'hj_lt :=
        list_getD_eq_getElem pairs ((0, []), 0) hj_lt
      have hbd_j : isBoundedFactRaw sig k (pairs.getD j ((0, []), 0)).1 = true := by
        rw [hj_getD]; exact hbd _ (List.getElem_mem hj_lt)
      obtain ⟨rawL, hm_rawL, hσ_rawL, hv_rawL⟩ := matchFact_complete σ P
      have hm_eq : matchFact P (decodeBoundedFactRaw sig k (pairs.getD j ((0, []), 0)).1) =
          some rawL := by
        rw [hj_getD, hdec_j]; exact hm_rawL
      have hmr_eq : matchFactRaw sig k P (pairs.getD j ((0, []), 0)).1 =
          some (rawL.map fun vt => (vt.1, encodeGroundTerm sig vt.2)) := by
        rw [matchFactRaw_eq_of_isBounded sig P hbd_j, hm_eq]; rfl
      let newBinds := rawL.map fun vt => (vt.1, encodeGroundTerm sig vt.2)
      have hcons' : envConsistent (newBinds ++ env) = true := by
        refine (envConsistent_iff _).mpr fun p hp q hq hpq => ?_
        have hp' : encodeGroundTerm sig (σ p.1) = p.2 := by
          rcases List.mem_append.mp hp with hp | hp
          · rcases List.mem_map.mp hp with ⟨vt, hvt, rfl⟩
            exact congrArg (encodeGroundTerm sig) (hσ_rawL vt hvt)
          · exact henv p hp
        have hq' : encodeGroundTerm sig (σ q.1) = q.2 := by
          rcases List.mem_append.mp hq with hq | hq
          · rcases List.mem_map.mp hq with ⟨vt, hvt, rfl⟩
            exact congrArg (encodeGroundTerm sig) (hσ_rawL vt hvt)
          · exact henv q hq
        rw [← hp', ← hq', hpq]
      have htcons' : timeAssignConsistent ((tv, (pairs.getD j ((0, []), 0)).2) :: tAssign) =
          true := by
        refine (timeAssignConsistent_iff _).mpr fun p hp q hq hpq => ?_
        have hp' : τ p.1 = p.2 := by
          rcases List.mem_cons.mp hp with rfl | hp
          · rw [hj_getD, ht_j]
          · exact htassign p hp
        have hq' : τ q.1 = q.2 := by
          rcases List.mem_cons.mp hq with rfl | hq
          · rw [hj_getD, ht_j]
          · exact htassign q hq
        rw [← hp', ← hq', hpq]
      have hrec : matchPatsBool sig k rest cont extra (j :: usedIdxs)
          ((tv, (pairs.getD j ((0, []), 0)).2) :: tAssign) (newBinds ++ env) pairs = true := by
        refine matchPatsBool_complete cont extra pairs hbd σ τ rest picked_r (j :: usedIdxs)
          ((tv, (pairs.getD j ((0, []), 0)).2) :: tAssign) (newBinds ++ env)
          (by simpa using hlen) (List.nodup_cons.mp hnod).2 ?_ hcons' ?_ htcons' ?_ ?_
        · intro i hi
          have hi' := hmatch (i + 1) (Nat.succ_lt_succ hi)
          rcases hi' with ⟨hji, hjni, hdec_i, ht_i⟩
          refine ⟨hji, fun hmem => ?_, hdec_i, ht_i⟩
          rcases List.mem_cons.mp hmem with hjeq | hjold
          · have hnod_j : j ∉ picked_r := (List.nodup_cons.mp hnod).1
            exact hnod_j (hjeq ▸ List.getElem_mem _)
          · exact hjni hjold
        · intro p hp
          rcases List.mem_append.mp hp with hp | hp
          · rcases List.mem_map.mp hp with ⟨vt, hvt, rfl⟩
            exact congrArg (encodeGroundTerm sig) (hσ_rawL vt hvt)
          · exact henv p hp
        · intro p hp
          rcases List.mem_cons.mp hp with rfl | hp
          · rw [hj_getD, ht_j]
          · exact htassign p hp
        · intro tNew binds hb_r ht_r hq_r hv_r
          have hb' : ∀ p ∈ binds ++ newBinds, encodeGroundTerm sig (σ p.1) = p.2 := by
            intro p hp
            rcases List.mem_append.mp hp with hp | hp
            · exact hb_r p hp
            · rcases List.mem_map.mp hp with ⟨vt, hvt, rfl⟩
              exact congrArg (encodeGroundTerm sig) (hσ_rawL vt hvt)
          have ht' : ∀ p ∈ tNew ++ [(tv, (pairs.getD j ((0, []), 0)).2)], τ p.1 = p.2 := by
            intro p hp
            rcases List.mem_append.mp hp with hp | hp
            · exact ht_r p hp
            · rcases List.mem_singleton.mp hp with rfl
              rw [hj_getD, ht_j]
          have hq' : ∀ q ∈ (P, tv) :: rest,
              (q.2, τ q.2) ∈ tNew ++ [(tv, (pairs.getD j ((0, []), 0)).2)] := by
            intro q hq
            rcases List.mem_cons.mp hq with rfl | hq
            · apply List.mem_append_right
              rw [hj_getD, ht_j]
              exact List.mem_singleton_self _
            · exact List.mem_append_left _ (hq_r q hq)
          have hv' : ∀ v ∈ factListVars ((P, tv) :: rest), ∃ p ∈ binds ++ newBinds, p.1 = v := by
            intro v hv
            simp only [factListVars, List.map_cons, List.flatten_cons, List.mem_append] at hv
            rcases hv with hv | hv
            · obtain ⟨vt, hvt, rfl⟩ := hv_rawL v hv
              exact ⟨(vt.1, encodeGroundTerm sig vt.2),
                List.mem_append_right _ (List.mem_map.mpr ⟨vt, hvt, rfl⟩), rfl⟩
            · obtain ⟨p, hp, rfl⟩ := hv_r v hv
              exact ⟨p, List.mem_append_left _ hp, rfl⟩
          have hc := hcont (tNew ++ [(tv, (pairs.getD j ((0, []), 0)).2)]) (binds ++ newBinds)
            hb' ht' hq' hv'
          simpa [List.reverse_cons, List.append_assoc] using hc
      simp only [matchPatsBool, List.any_eq_true, List.mem_range, Bool.and_eq_true,
        Bool.not_eq_true']
      refine ⟨j, hj_lt, ?_, ?_, ?_⟩
      · refine Bool.eq_false_iff.mpr fun hmem => hj_nmem ?_
        obtain ⟨u, hu, heq⟩ := List.any_eq_true.mp hmem
        exact of_decide_eq_true heq ▸ hu
      · rw [hmr_eq]; rfl
      · rw [hmr_eq]; exact hrec

theorem list_nodup_idx_map_le {α : Type} {L : List α} {d : α} {picked : List ℕ}
    (hnod : picked.Nodup) (hlt : ∀ j ∈ picked, j < L.length) :
    Multiset.ofList (picked.map fun j => L.getD j d) ≤ Multiset.ofList L := by
  have hsub_nat : (picked : Multiset ℕ) ≤ (List.range L.length : Multiset ℕ) := by
    rw [Multiset.le_iff_count]
    intro a
    by_cases ha : a ∈ picked
    · have h1 : (picked : Multiset ℕ).count a = 1 :=
        Multiset.coe_count a picked ▸ List.count_eq_one_of_mem hnod ha
      have h2 : (List.range L.length : Multiset ℕ).count a = 1 :=
        Multiset.coe_count a _ ▸ List.count_eq_one_of_mem List.nodup_range
          (List.mem_range.mpr (hlt a ha))
      omega
    · have h0 : (picked : Multiset ℕ).count a = 0 :=
        Multiset.coe_count a picked ▸ List.count_eq_zero.mpr ha
      omega
  have hmap := Multiset.map_le_map (f := fun j => L.getD j d) hsub_nat
  have heq_L : (List.range L.length).map (fun j => L.getD j d) = L := by
    apply List.ext_getElem (by simp)
    intro i hi _
    simp only [List.getElem_map, List.getElem_range]
    exact list_getD_eq_getElem L d (by simpa using hi)
  have heq_m : Multiset.ofList ((List.range L.length).map fun j => L.getD j d) =
      Multiset.ofList L := congrArg Multiset.ofList heq_L
  exact hmap.trans_eq heq_m

/-- Check whether a single `CriticalPattern sig` matches a list of `(RawFOFact, timestamp)`
pairs. -/
@[expose] noncomputable def rawFOCritPat [Fintype sig.PredSym] [Fintype sig.FunSym]
    (k : ℕ) (cp : CriticalPattern sig) (pairs : List (RawFOFact × ℕ)) : Bool :=
  allVarSortsInhabited sig cp.varSort &&
  matchPatsBool sig k cp.facts
    (fun cp' _ tAssign _ _ => cp'.guard.all fun c => evalTimeConstraint tAssign c)
    cp [] [] [] pairs

theorem rawFOCritPat_def [Fintype sig.PredSym] [Fintype sig.FunSym]
    (k : ℕ) (cp : CriticalPattern sig) (pairs : List (RawFOFact × ℕ)) :
    rawFOCritPat sig k cp pairs =
      (allVarSortsInhabited sig cp.varSort &&
        matchPatsBool sig k cp.facts
          (fun cp' _ tAssign _ _ => cp'.guard.all fun c => evalTimeConstraint tAssign c)
          cp [] [] [] pairs) := rfl

/-- Check whether `W : RawFODelta` is critical with respect to a list of critical patterns
`critPats`. -/
@[expose] noncomputable def rawFOCritical [Fintype sig.PredSym] [Fintype sig.FunSym]
    (Dmax k : ℕ) (critPats : List (CriticalPattern sig)) (W : RawFODelta) : Bool :=
  let pairs := realizeFOPairs Dmax W
  critPats.any fun cp => rawFOCritPat sig k cp pairs

theorem rawFOCritical_def [Fintype sig.PredSym] [Fintype sig.FunSym]
    (Dmax k : ℕ) (critPats : List (CriticalPattern sig)) (W : RawFODelta) :
    rawFOCritical sig Dmax k critPats W =
      critPats.any fun cp => rawFOCritPat sig k cp (realizeFOPairs Dmax W) := rfl

theorem rawFOCritPat_iff [Fintype sig.PredSym] [Fintype sig.FunSym] [LinearOrder (GroundFact sig)]
    {Dmax k m : ℕ} {W : RawFODelta} (hW : rawFOValid sig Dmax k m W = true)
    (cp : CriticalPattern sig) :
    rawFOCritPat sig k cp (realizeFOPairs Dmax W) = true ↔
      ∃ (σ : ℕ → GroundTerm sig.FunSym) (τ : ℕ → ℕ),
        (∀ i, GroundTerm.WellTyped sig (σ i) (cp.varSort i)) ∧
        (∀ c ∈ cp.guard, c.eval τ) ∧
        Multiset.ofList (InstantaneousRule.instPre σ τ cp.facts) ≤
          (realizeFODelta sig W hW).toMultiset := by
  classical
  have hprops := realizeFODelta_props sig W hW
  let S := realizeFODelta sig W hW
  let toTF : RawFOFact × ℕ → TimestampedFact (GroundFact sig) :=
    fun pt => ⟨decodeBoundedFactRaw sig k pt.1, pt.2⟩
  have hbd_pairs : ∀ pt ∈ realizeFOPairs Dmax W, isBoundedFactRaw sig k pt.1 = true := by
    intro pt hpt
    rcases (mem_realizeFOPairs_iff Dmax W pt).mp hpt with ⟨j, hj, rfl⟩
    rw [list_getD_eq_getElem _ _ hj]
    exact ((rawFOValid_iff sig).mp hW).2.2.1 _ (List.getElem_mem hj)
  have hmult : Multiset.ofList ((realizeFOPairs Dmax W).map toTF) = S.toMultiset := hprops.2.2.2
  constructor
  · intro h
    simp only [rawFOCritPat, Bool.and_eq_true] at h
    obtain ⟨hinhab, hm⟩ := h
    obtain ⟨picked, tNew, binds, hlen, hnod, hmem, hcons, htcons, hbinds_wt,
      hguard, hmatch, _⟩ :=
      matchPatsBool_sound
        (fun cp' _ tAssign _ _ => cp'.guard.all fun c => evalTimeConstraint tAssign c)
        cp (realizeFOPairs Dmax W) hbd_pairs cp.facts [] [] []
        (fun p hp => cp.facts_wellTyped p hp) hm
    simp only [List.append_nil] at hcons htcons hguard
    let σ := substOfEnv cp.varSort hinhab binds
    let τ := lookupTime tNew
    refine ⟨σ, τ, substOfEnv_wellTyped cp.varSort hinhab hbinds_wt, ?_, ?_⟩
    · intro c hc
      have hc' : evalTimeConstraint tNew c = true := List.all_eq_true.mp hguard c hc
      exact (evalTimeConstraint_eq_iff τ c rfl rfl).mp hc'
    · have hσ_eq : ∀ p ∈ binds, encodeGroundTerm sig (σ p.1) = p.2 :=
        substOfEnv_eq_of_mem cp.varSort hinhab hcons hbinds_wt
      have hτ_eq : ∀ p ∈ tNew, τ p.1 = p.2 := fun p hp => lookupTime_eq_of_mem htcons hp
      have hm' := hmatch σ τ hσ_eq hτ_eq
      rw [← hmult]
      let L := (realizeFOPairs Dmax W).map toTF
      have hlenL : L.length = (realizeFOPairs Dmax W).length := List.length_map _
      have hpicked_map : picked.map (fun j => L.getD j ⟨GroundFact.time sig, 0⟩) =
          InstantaneousRule.instPre σ τ cp.facts := by
        apply List.ext_getElem
        · simp [hlen]
        · intro i hi1 hi2
          have hi : i < cp.facts.length := by simpa [hlen] using hi1
          obtain ⟨hj_lt, hfact_eq, htime_eq⟩ := hm' i hi
          rw [List.getElem_map]
          have hj_ltL : picked[i]'(hlen ▸ hi) < L.length := hlenL ▸ hj_lt
          rw [list_getD_eq_getElem L _ hj_ltL]
          simp only [L, List.getElem_map, toTF, InstantaneousRule.getElem_instPre]
          exact TimestampedFact.ext hfact_eq htime_eq
      rw [← hpicked_map]
      exact list_nodup_idx_map_le hnod (fun j hj => by rw [hlenL]; exact (hmem j hj).1)
  · rintro ⟨σ, τ, hσ_wt, hguard, hsub⟩
    have hinhab : allVarSortsInhabited sig cp.varSort = true :=
      (allVarSortsInhabited_iff sig cp.varSort).mpr fun i => ⟨σ i, hσ_wt i⟩
    simp only [rawFOCritPat, Bool.and_eq_true]
    refine ⟨hinhab, ?_⟩
    let L := (realizeFOPairs Dmax W).map toTF
    have hsubL : Multiset.ofList (InstantaneousRule.instPre σ τ cp.facts) ≤
        Multiset.ofList L := by
      dsimp only [L]; rw [hmult]; exact hsub
    obtain ⟨matched, _, hmlen, hmperm, hmget⟩ := exists_match_indices _ L hsubL
    have hnod_m : (matched.map Fin.val).Nodup := by
      have hnd_range := List.nodup_finRange L.length
      have hnd_app : (matched ++ _).Nodup := hmperm.nodup_iff.mpr hnd_range
      exact (List.nodup_append.mp hnd_app).1.map Fin.val_injective
    refine matchPatsBool_complete _ cp (realizeFOPairs Dmax W) hbd_pairs σ τ cp.facts
      (matched.map Fin.val) [] [] [] (by simp [hmlen]) hnod_m ?_ rfl
      (fun _ h => by cases h) rfl (fun _ h => by cases h) ?_
    · intro i hi
      have hmi : i < matched.length := by simpa [hmlen] using hi
      have hm_lt : (matched[i]'hmi).val < L.length := (matched[i]'hmi).isLt
      have hlt_pairs : (matched[i]'hmi).val < (realizeFOPairs Dmax W).length := by
        simpa [L] using hm_lt
      have heq_tf := hmget i (by simpa using hi)
      simp only [L, List.getElem_map, InstantaneousRule.getElem_instPre, toTF] at heq_tf
      simp only [List.getElem_map]
      refine ⟨hlt_pairs, by simp, ?_, ?_⟩
      · exact congrArg TimestampedFact.fact heq_tf
      · exact congrArg TimestampedFact.time heq_tf
    · intro tNew binds hb_eq ht_eq hq_tNew _
      simp only [List.append_nil, List.all_eq_true]
      intro c hc
      obtain ⟨⟨p1, hp1_mem, hp1_eq⟩, ⟨p2, hp2_mem, hp2_eq⟩⟩ := cp.guard_vars_bound c hc
      have htcons : timeAssignConsistent tNew = true :=
        (timeAssignConsistent_iff tNew).mpr fun a ha b hb hab => by
          rw [← ht_eq a ha, ← ht_eq b hb, hab]
      have hτ1 : lookupTime tNew c.lhs = τ c.lhs :=
        lookupTime_eq_of_mem htcons (hp1_eq ▸ hq_tNew p1 hp1_mem)
      have hτ2 : lookupTime tNew c.rhs = τ c.rhs :=
        lookupTime_eq_of_mem htcons (hp2_eq ▸ hq_tNew p2 hp2_mem)
      exact (evalTimeConstraint_eq_iff τ c hτ1 hτ2).mpr (hguard c hc)

/-- Check whether `W : RawFODelta` is critical for finite pattern list `critPats` iff
`DeltaCritical CS Dmax (ofRawFODelta sig W hW)`. -/
theorem rawFOCritical_iff [Fintype sig.PredSym] [Fintype sig.FunSym] [LinearOrder (GroundFact sig)]
    {Dmax k m : ℕ} {CS : CriticalSpec sig} {critPats : List (CriticalPattern sig)}
    (hCS : CS.OffsetsBounded Dmax)
    (hCS_list : ∀ cp, cp ∈ CS.patterns ↔ cp ∈ critPats)
    {W : RawFODelta} (hW : rawFOValid sig Dmax k m W = true) :
    rawFOCritical sig Dmax k critPats W = true ↔
      DeltaCritical CS Dmax (ofRawFODelta sig W hW) := by
  have hprops := realizeFODelta_props sig W hW
  rw [← hprops.2.2.1, deltaCritical_toDeltaConfig_iff hCS hprops.1]
  simp only [rawFOCritical, List.any_eq_true]
  constructor
  · rintro ⟨cp, hcp, hm⟩
    obtain ⟨σ, τ, hwt, hg, hsub⟩ := (rawFOCritPat_iff sig hW cp).mp hm
    exact ⟨cp, (hCS_list cp).mpr hcp, σ, τ, hwt, hg, hsub⟩
  · rintro ⟨cp, hcp, σ, τ, hwt, hg, hsub⟩
    exact ⟨cp, (hCS_list cp).mp hcp, (rawFOCritPat_iff sig hW cp).mpr ⟨σ, τ, hwt, hg, hsub⟩⟩

end RawFOMatching

end Papers.arxiv_1606_07886
