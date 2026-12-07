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

public import Papers.arxiv_1606_07886.FirstOrderPTSLazy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length

/-!
# Polynomial-Time Encodings and Checkers for General First-Order Progressive Timed Systems

This module proves MultiTape Turing machine `ComputableInPolyTime` certificates for every raw
first-order `δ`-configuration operation (`isValidInitCfg`, `rawFOInit`, `rawFOValid`,
`rawFOCritical`, `rawFOLazyStepWith`, `rawFOLazyStep`), together with explicit unary
polynomial-time encoding-length and state-space depth bounds (`rawFOBound`, `rawFODepth`) used in
`FirstOrderPTSComplexity.lean` to discharge Theorems 1–4 of Kanovich et al. (`arXiv:1606.07886`,
Section 5, `main.tex:708-771`) unconditionally for general finite first-order signatures.
-/

public section

namespace Papers.arxiv_1606_07886

open Cslib.Complexity Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-! ### Polynomial-Time Certificates for First-Order Checkers -/

section FOPolyTime

private theorem poly_toRawInitPairs (sig : TypedSignature) [Fintype sig.PredSym]
    [Fintype sig.FunSym] [LinearOrder (GroundFact sig)] :
    ComputableInPolyTime (toRawInitPairs (sig := sig)) (encConfig sig)
      (encPair encNat (encList (encPair encRawFOFact encNat))) :=
  of_eq fun _ => rfl

private theorem card_eq_length_toRawInitPairs {sig : TypedSignature} [Fintype sig.PredSym]
    [Fintype sig.FunSym] [LinearOrder (GroundFact sig)] (S : Configuration sig) :
    S.card = (toRawInitPairs S).2.length := by
  have h : (toRawInitPairs S).2 =
      (sortedFacts S).map fun tf => (encodeGroundFact sig tf.fact, tf.time) := rfl
  rw [h, List.length_map, sortedFacts_length]

/-- Configuration fact count `S.card` is computable in polynomial time (unary output). -/
@[local fun_prop]
theorem poly_cfg_card (sig : TypedSignature) [Fintype sig.PredSym]
    [Fintype sig.FunSym] [LinearOrder (GroundFact sig)] :
    ComputableInPolyTime (fun S : Configuration sig => S.card) (encConfig sig) encUnary := by
  have h1 : ComputableInPolyTime (fun S : Configuration sig => (toRawInitPairs S).2.length)
      (encConfig sig) encUnary :=
    (length_list (encPair encRawFOFact encNat)).comp
      ((snd encNat (encList (encPair encRawFOFact encNat))).comp (poly_toRawInitPairs sig))
  have heq : (fun S : Configuration sig => S.card) =
      fun S => (toRawInitPairs S).2.length := funext card_eq_length_toRawInitPairs
  rw [heq]
  exact h1

@[local fun_prop]
private theorem poly_binary_le' {α : Type} {enc : α ↪ List Bool} {l r : α → ℕ}
    (hl : ComputableInPolyTime l enc encNat) (hr : ComputableInPolyTime r enc encNat) :
    ComputableInPolyTime (fun x => decide (l x ≤ r x)) enc encBool :=
  binary_le.comp (hl.prod hr)

@[local fun_prop]
private theorem poly_option_isNone {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {f : α → Option β} (hf : ComputableInPolyTime f encA (encOption encB)) :
    ComputableInPolyTime (fun x => (f x).isNone) encA encBool := by
  have heq : (fun x => (f x).isNone) = fun x => !(f x).isSome := by
    funext x; cases f x <;> rfl
  rw [heq]
  exact bool_not.comp (optionIsSome hf)

@[local fun_prop]
private theorem poly_isBoundedFactRaw (sig : TypedSignature) [Fintype sig.PredSym]
    [Fintype sig.FunSym] (k : ℕ) :
    ComputableInPolyTime (isBoundedFactRaw sig k) encRawFOFact encBool := by
  have heq : isBoundedFactRaw sig k = fun f =>
      (bfList sig k).any fun b => decide (encodeGroundFact sig b.val = f) :=
    funext fun _ => rfl
  rw [heq]
  exact anyConst (bfList sig k) fun b _ =>
    decide_eq' (const (encodeGroundFact sig b.val)) id'

@[local fun_prop]
private theorem poly_leRawFOFact (sig : TypedSignature) [Fintype sig.PredSym]
    [Fintype sig.FunSym] [LinearOrder (GroundFact sig)] (k : ℕ) :
    ComputableInPolyTime (fun p : RawFOFact × RawFOFact => leRawFOFact sig k p.1 p.2)
      (encPair encRawFOFact encRawFOFact) encBool := by
  have heq : (fun p : RawFOFact × RawFOFact => leRawFOFact sig k p.1 p.2) = fun p =>
      (bfList sig k).any fun b₁ =>
        decide (encodeGroundFact sig b₁.val = p.1) &&
          (bfList sig k).any fun b₂ =>
            decide (encodeGroundFact sig b₂.val = p.2) && decide (b₁.val ≤ b₂.val) :=
    funext fun _ => rfl
  rw [heq]
  exact anyConst (bfList sig k) fun b₁ _ =>
    bool_and' (decide_eq' (const (encodeGroundFact sig b₁.val)) (fst _ _))
      (anyConst (bfList sig k) fun b₂ _ =>
        bool_and' (decide_eq' (const (encodeGroundFact sig b₂.val)) (snd _ _))
          (const (decide (b₁.val ≤ b₂.val))))

@[local fun_prop]
private theorem poly_ltRawFOFact (sig : TypedSignature) [Fintype sig.PredSym]
    [Fintype sig.FunSym] [LinearOrder (GroundFact sig)] (k : ℕ) :
    ComputableInPolyTime (fun p : RawFOFact × RawFOFact => ltRawFOFact sig k p.1 p.2)
      (encPair encRawFOFact encRawFOFact) encBool :=
  bool_and' (poly_leRawFOFact sig k)
    (bool_not.comp (decide_eq' (fst encRawFOFact encRawFOFact) (snd encRawFOFact encRawFOFact)))

/-- Initial-configuration validity checker `isValidInitCfg` is computable in polynomial time. -/
@[local fun_prop]
theorem poly_isValidInitCfg (sig : TypedSignature) [Fintype sig.PredSym]
    [Fintype sig.FunSym] [LinearOrder (GroundFact sig)] (Dmax k : ℕ) :
    ComputableInPolyTime (isValidInitCfg sig Dmax k) (encConfig sig) encBool := by
  have heq : isValidInitCfg sig Dmax k = fun S : Configuration sig =>
      (toRawInitPairs S).2.all fun pt =>
        decide (pt.2 ≤ (toRawInitPairs S).1 + Dmax) && isBoundedFactRaw sig k pt.1 := by
    funext S; rfl
  rw [heq]
  have hpairs : ComputableInPolyTime (fun S : Configuration sig => (toRawInitPairs S).2)
      (encConfig sig) (encList (encPair encRawFOFact encNat)) :=
    (snd encNat _).comp (poly_toRawInitPairs sig)
  have hT : ComputableInPolyTime (fun S : Configuration sig => (toRawInitPairs S).1)
      (encConfig sig) encNat :=
    (fst _ (encList (encPair encRawFOFact encNat))).comp (poly_toRawInitPairs sig)
  refine allWithInput hpairs ?_
  refine bool_and' ?_ ((poly_isBoundedFactRaw sig k).comp ((fst _ _).comp (snd _ _)))
  exact poly_binary_le' ((snd _ _).comp (snd _ _))
    (binary_add' (hT.comp (fst _ _)) (const Dmax))

@[local fun_prop]
private theorem poly_indexedFOPairLt (sig : TypedSignature) [Fintype sig.PredSym]
    [Fintype sig.FunSym] [LinearOrder (GroundFact sig)] (k : ℕ) :
    ComputableInPolyTime
      (fun p : ((RawFOFact × ℕ) × ℕ) × ((RawFOFact × ℕ) × ℕ) => indexedFOPairLt sig k p.1 p.2)
      (encPair (encPair (encPair encRawFOFact encNat) encUnary)
        (encPair (encPair encRawFOFact encNat) encUnary)) encBool := by
  let encFN := encPair encRawFOFact encNat
  let encEl := encPair encFN encUnary
  let encP := encPair encEl encEl
  have ha1 : ComputableInPolyTime (fun p : ((RawFOFact × ℕ) × ℕ) × ((RawFOFact × ℕ) × ℕ) =>
      p.1.1.1) encP encRawFOFact :=
    (fst encRawFOFact encNat).comp ((fst encFN encUnary).comp (fst encEl encEl))
  have ha2 : ComputableInPolyTime (fun p : ((RawFOFact × ℕ) × ℕ) × ((RawFOFact × ℕ) × ℕ) =>
      p.1.1.2) encP encNat :=
    (snd encRawFOFact encNat).comp ((fst encFN encUnary).comp (fst encEl encEl))
  have ha3 : ComputableInPolyTime (fun p : ((RawFOFact × ℕ) × ℕ) × ((RawFOFact × ℕ) × ℕ) =>
      p.1.2) encP encUnary :=
    (snd encFN encUnary).comp (fst encEl encEl)
  have hb1 : ComputableInPolyTime (fun p : ((RawFOFact × ℕ) × ℕ) × ((RawFOFact × ℕ) × ℕ) =>
      p.2.1.1) encP encRawFOFact :=
    (fst encRawFOFact encNat).comp ((fst encFN encUnary).comp (snd encEl encEl))
  have hb2 : ComputableInPolyTime (fun p : ((RawFOFact × ℕ) × ℕ) × ((RawFOFact × ℕ) × ℕ) =>
      p.2.1.2) encP encNat :=
    (snd encRawFOFact encNat).comp ((fst encFN encUnary).comp (snd encEl encEl))
  have hb3 : ComputableInPolyTime (fun p : ((RawFOFact × ℕ) × ℕ) × ((RawFOFact × ℕ) × ℕ) =>
      p.2.2) encP encUnary :=
    (snd encFN encUnary).comp (snd encEl encEl)
  have heq : (fun p : ((RawFOFact × ℕ) × ℕ) × ((RawFOFact × ℕ) × ℕ) =>
      indexedFOPairLt sig k p.1 p.2) = fun p =>
      decide (p.1.1.2 < p.2.1.2) ||
        (decide (p.1.1.2 = p.2.1.2) &&
          (ltRawFOFact sig k p.1.1.1 p.2.1.1 ||
            (decide (p.1.1.1 = p.2.1.1) && decide (p.1.2 < p.2.2)))) := by
    funext p; rfl
  rw [heq]
  exact bool_or' (binary_lt' ha2 hb2)
    (bool_and' (decide_eq' ha2 hb2)
      (bool_or' ((poly_ltRawFOFact sig k).comp (ha1.prod hb1))
        (bool_and' (decide_eq' ha1 hb1) (unary_lt' ha3 hb3))))

@[local fun_prop]
private theorem poly_sortFOPairs (sig : TypedSignature) [Fintype sig.PredSym]
    [Fintype sig.FunSym] [LinearOrder (GroundFact sig)] (k : ℕ) :
    ComputableInPolyTime (sortFOPairs sig k)
      (encList (encPair encRawFOFact encNat)) (encList (encPair encRawFOFact encNat)) := by
  have heq : sortFOPairs sig k = fun L : List (RawFOFact × ℕ) =>
      let indexed := L.zipIdx
      (List.range L.length).map fun r =>
        ((indexed.find? fun x =>
          decide (indexed.countP (fun y => indexedFOPairLt sig k y x) = r)).getD
            (((0, []), 0), 0)).1 := by
    funext L; rfl
  rw [heq]
  fun_prop

@[local fun_prop]
private theorem poly_deltaOfFOPairs (sig : TypedSignature) [Fintype sig.PredSym]
    [Fintype sig.FunSym] [LinearOrder (GroundFact sig)] (Dmax k : ℕ) :
    ComputableInPolyTime (deltaOfFOPairs sig Dmax k)
      (encList (encPair encRawFOFact encNat)) encRawFODelta := by
  have heq : deltaOfFOPairs sig Dmax k = fun L : List (RawFOFact × ℕ) =>
      let s := sortFOPairs sig k L
      let facts := s.map Prod.fst
      let diffs := (List.range (s.length - 1)).map fun i =>
        let t1 := (s.getD i ((0, []), 0)).2
        let t2 := (s.getD (i + 1) ((0, []), 0)).2
        let d := t2 - t1
        if decide (d ≤ Dmax) then some d else none
      (facts, diffs) := by
    funext L; rfl
  rw [heq]
  fun_prop

/-- Initial raw `δ`-configuration builder `rawFOInit` is computable in polynomial time. -/
@[local fun_prop]
theorem poly_rawFOInit (sig : TypedSignature) [Fintype sig.PredSym]
    [Fintype sig.FunSym] [LinearOrder (GroundFact sig)] (Dmax k : ℕ) :
    ComputableInPolyTime (rawFOInit sig Dmax k) (encConfig sig) encRawFODelta := by
  have heq : rawFOInit sig Dmax k = fun S => deltaOfFOPairs sig Dmax k (toRawInitPairs S).2 :=
    funext fun _ => rfl
  rw [heq]
  exact (poly_deltaOfFOPairs sig Dmax k).comp ((snd _ _).comp (poly_toRawInitPairs sig))

@[local fun_prop]
private theorem poly_diffStep (Dmax : ℕ) :
    ComputableInPolyTime (diffStep Dmax) (encOption encNat) encNat := by
  have heq : diffStep Dmax = fun d : Option ℕ => d.getD (Dmax + 1) := funext fun _ => rfl
  rw [heq]
  fun_prop

@[local fun_prop]
private theorem poly_realizeFOPairs (Dmax : ℕ) :
    ComputableInPolyTime (realizeFOPairs Dmax) encRawFODelta
      (encList (encPair encRawFOFact encNat)) := by
  have heq : realizeFOPairs Dmax = fun W : RawFODelta =>
      let dList := W.2.map (diffStep Dmax)
      (List.range W.1.length).map fun i => (W.1.getD i (0, []), (dList.take i).sum) := by
    funext W; rfl
  rw [heq]
  fun_prop

/-- Raw first-order `δ`-configuration validator `rawFOValid` is computable in polynomial time. -/
@[local fun_prop]
theorem poly_rawFOValid (sig : TypedSignature) [Fintype sig.PredSym]
    [Fintype sig.FunSym] [LinearOrder (GroundFact sig)] (Dmax k : ℕ) :
    ComputableInPolyTime (fun p : Configuration sig × RawFODelta =>
      rawFOValid sig Dmax k p.1.card p.2)
      (encPair (encConfig sig) encRawFODelta) encBool := by
  let encIn := encPair (encConfig sig) encRawFODelta
  have hS : ComputableInPolyTime (fun p : Configuration sig × RawFODelta => p.1.card)
      encIn encUnary := (poly_cfg_card sig).comp (fst (encConfig sig) encRawFODelta)
  have hW1 : ComputableInPolyTime (fun p : Configuration sig × RawFODelta => p.2.1)
      encIn (encList encRawFOFact) :=
    (fst (encList encRawFOFact) (encList (encOption encNat))).comp
      (snd (encConfig sig) encRawFODelta)
  have hW2 : ComputableInPolyTime (fun p : Configuration sig × RawFODelta => p.2.2)
      encIn (encList (encOption encNat)) :=
    (snd (encList encRawFOFact) (encList (encOption encNat))).comp
      (snd (encConfig sig) encRawFODelta)
  have h1 : ComputableInPolyTime (fun p : Configuration sig × RawFODelta =>
      decide (p.2.1.length = p.1.card)) encIn encBool :=
    decide_eq' ((length_list encRawFOFact).comp hW1) hS
  have h2 : ComputableInPolyTime (fun p : Configuration sig × RawFODelta =>
      decide (p.2.2.length = p.1.card - 1)) encIn encBool :=
    decide_eq' ((length_list (encOption encNat)).comp hW2) (unary_sub' hS (const 1))
  have h3 : ComputableInPolyTime (fun p : Configuration sig × RawFODelta =>
      p.2.1.all (isBoundedFactRaw sig k)) encIn encBool :=
    allWithInput hW1 ((poly_isBoundedFactRaw sig k).comp (snd encIn encRawFOFact))
  have h4 : ComputableInPolyTime (fun p : Configuration sig × RawFODelta =>
      decide (p.2.1.countP (fun f => decide (f = timeRaw sig)) = 1)) encIn encBool :=
    decide_eq' (countPWithInput hW1 (decide_eq' (snd encIn encRawFOFact) (const (timeRaw sig))))
      (const 1)
  have h5 : ComputableInPolyTime (fun p : Configuration sig × RawFODelta =>
      p.2.2.all (fun d => d.isNone || decide (d.getD 0 ≤ Dmax))) encIn encBool := by
    refine allWithInput hW2 ?_
    exact bool_or' (poly_option_isNone (snd encIn (encOption encNat)))
      (poly_binary_le' ((optionGetD encNat).comp ((snd encIn (encOption encNat)).prod (const 0)))
        (const Dmax))
  have h6 : ComputableInPolyTime (fun p : Configuration sig × RawFODelta =>
      (List.range (p.1.card - 1)).all (fun i =>
        !decide (p.2.2.getD i none = some 0) ||
          leRawFOFact sig k (p.2.1.getD i (0, []))
            (p.2.1.getD (i + 1) (0, [])))) encIn encBool := by
    refine allWithInput (range.comp (unary_sub' hS (const 1))) ?_
    have hi : ComputableInPolyTime (fun x : (Configuration sig × RawFODelta) × ℕ => x.2)
        (encPair encIn encUnary) encUnary := snd encIn encUnary
    have hw1x : ComputableInPolyTime
        (fun x : (Configuration sig × RawFODelta) × ℕ => x.1.2.1)
        (encPair encIn encUnary) (encList encRawFOFact) := hW1.comp (fst encIn encUnary)
    have hw2x : ComputableInPolyTime
        (fun x : (Configuration sig × RawFODelta) × ℕ => x.1.2.2)
        (encPair encIn encUnary) (encList (encOption encNat)) := hW2.comp (fst encIn encUnary)
    have hd : ComputableInPolyTime (fun x : (Configuration sig × RawFODelta) × ℕ =>
        x.1.2.2.getD x.2 none) (encPair encIn encUnary) (encOption encNat) :=
      listGetDWithInput hw2x hi none
    have hf0 : ComputableInPolyTime (fun x : (Configuration sig × RawFODelta) × ℕ =>
        x.1.2.1.getD x.2 (0, [])) (encPair encIn encUnary) encRawFOFact :=
      listGetDWithInput hw1x hi (0, [])
    have hf1 : ComputableInPolyTime (fun x : (Configuration sig × RawFODelta) × ℕ =>
        x.1.2.1.getD (x.2 + 1) (0, [])) (encPair encIn encUnary) encRawFOFact :=
      listGetDWithInput hw1x (unary_add' hi (const 1)) (0, [])
    exact bool_or' (bool_not.comp (decide_eq' hd (const (some 0))))
      ((poly_leRawFOFact sig k).comp (hf0.prod hf1))
  have h7 : ComputableInPolyTime (fun p : Configuration sig × RawFODelta =>
      decide (((p.2.2.drop (p.2.1.idxOf (timeRaw sig))).map (diffStep Dmax)).sum ≤ Dmax))
      encIn encBool := by
    have hidx : ComputableInPolyTime (fun p : Configuration sig × RawFODelta =>
        p.2.1.idxOf (timeRaw sig)) encIn encUnary := by
      convert idxOfWithInput hW1 (const (timeRaw sig))
    have hdrop : ComputableInPolyTime (fun p : Configuration sig × RawFODelta =>
        p.2.2.drop (p.2.1.idxOf (timeRaw sig))) encIn (encList (encOption encNat)) :=
      listDropWithInput hW2 hidx
    have hmap : ComputableInPolyTime (fun p : Configuration sig × RawFODelta =>
        (p.2.2.drop (p.2.1.idxOf (timeRaw sig))).map (diffStep Dmax)) encIn (encList encNat) :=
      mapWithInput hdrop ((poly_diffStep Dmax).comp (snd encIn (encOption encNat)))
    exact poly_binary_le' (binary_sum.comp hmap) (const Dmax)
  have heq : (fun p : Configuration sig × RawFODelta => rawFOValid sig Dmax k p.1.card p.2) =
      fun p =>
        decide (p.2.1.length = p.1.card) &&
        decide (p.2.2.length = p.1.card - 1) &&
        p.2.1.all (isBoundedFactRaw sig k) &&
        decide (p.2.1.countP (fun f => decide (f = timeRaw sig)) = 1) &&
        p.2.2.all (fun d => d.isNone || decide (d.getD 0 ≤ Dmax)) &&
        (List.range (p.1.card - 1)).all (fun i =>
          !decide (p.2.2.getD i none = some 0) ||
            leRawFOFact sig k (p.2.1.getD i (0, [])) (p.2.1.getD (i + 1) (0, []))) &&
        decide (((p.2.2.drop (p.2.1.idxOf (timeRaw sig))).map (diffStep Dmax)).sum ≤ Dmax) := by
    funext p; rfl
  rw [heq]
  exact bool_and' (bool_and' (bool_and' (bool_and' (bool_and' (bool_and' h1 h2) h3) h4) h5) h6) h7

@[local fun_prop]
private theorem poly_timeOfFOPairs (sig : TypedSignature) [Fintype sig.PredSym]
    [Fintype sig.FunSym] :
    ComputableInPolyTime (timeOfFOPairs sig) (encList (encPair encRawFOFact encNat)) encNat := by
  rw [funext (timeOfFOPairs_def sig)]
  fun_prop

@[local fun_prop]
private theorem poly_tickFOPairs (sig : TypedSignature) [Fintype sig.PredSym]
    [Fintype sig.FunSym] :
    ComputableInPolyTime (tickFOPairs sig)
      (encList (encPair encRawFOFact encNat)) (encList (encPair encRawFOFact encNat)) := by
  rw [funext (tickFOPairs_def sig)]
  fun_prop

private theorem poly_foldr_matchFact (sig : TypedSignature) [Fintype sig.PredSym]
    [Fintype sig.FunSym] {k : ℕ} (P : PatternFact sig) (l : List (BoundedFact sig k)) :
    ComputableInPolyTime (fun f : RawFOFact =>
      let _ := Classical.decEq sig.PredSym
      let _ := Classical.decEq sig.FunSym
      l.foldr (fun b acc =>
        if decide (encodeGroundFact sig b.val = f) then
          (matchFact P b.val).map (List.map fun vt => (vt.1, encodeGroundTerm sig vt.2))
        else acc) none)
      encRawFOFact (encOption (encList (encPair encNat (encList (encOption encNat))))) := by
  classical
  induction l with
  | nil => exact const none
  | cons b bs ih =>
      exact (decide_eq' (const (encodeGroundFact sig b.val)) id').ite
        (const ((matchFact P b.val).map
          (List.map fun vt => (vt.1, encodeGroundTerm sig vt.2)))) ih

@[local fun_prop]
private theorem poly_matchFactRaw (sig : TypedSignature) [Fintype sig.PredSym]
    [Fintype sig.FunSym] (k : ℕ) (P : PatternFact sig) :
    ComputableInPolyTime (matchFactRaw sig k P) encRawFOFact
      (encOption (encList (encPair encNat (encList (encOption encNat))))) := by
  classical
  rw [funext (matchFactRaw_def sig k P)]
  exact poly_foldr_matchFact sig P (bfList sig k)

@[local fun_prop]
private theorem poly_envConsistent :
    ComputableInPolyTime envConsistent
      (encList (encPair encNat (encList (encOption encNat)))) encBool := by
  rw [funext envConsistent_def]
  fun_prop

@[local fun_prop]
private theorem poly_timeAssignConsistent :
    ComputableInPolyTime timeAssignConsistent (encList (encPair encNat encNat)) encBool := by
  rw [funext timeAssignConsistent_def]
  fun_prop

@[local fun_prop]
private theorem poly_lookupTime :
    ComputableInPolyTime (fun p : List (ℕ × ℕ) × ℕ => lookupTime p.1 p.2)
      (encPair (encList (encPair encNat encNat)) encNat) encNat := by
  rw [funext fun p : List (ℕ × ℕ) × ℕ => lookupTime_def p.1 p.2]
  fun_prop

@[local fun_prop]
private theorem poly_evalTimeConstraint (c : TimeConstraint ℕ) :
    ComputableInPolyTime (fun tAssign : List (ℕ × ℕ) => evalTimeConstraint tAssign c)
      (encList (encPair encNat encNat)) encBool := by
  rw [evalTimeConstraint_match c]
  cases c.op <;> fun_prop

@[local fun_prop]
private theorem poly_envLookup :
    ComputableInPolyTime (fun p : List (ℕ × List (Option ℕ)) × ℕ => envLookup p.1 p.2)
      (encPair (encList (encPair encNat (encList (encOption encNat)))) encNat)
      (encList (encOption encNat)) := by
  rw [funext fun p : List (ℕ × List (Option ℕ)) × ℕ => envLookup_def p.1 p.2]
  fun_prop

private theorem poly_substTermEnc (sig : TypedSignature) [Fintype sig.FunSym] :
    ∀ t : Term sig.FunSym,
      ComputableInPolyTime (substTermEnc sig t)
        (encList (encPair encNat (encList (encOption encNat)))) (encList (encOption encNat))
  | .var i => by
      rw [funext (substTermEnc_var sig i)]
      exact poly_envLookup.comp (id'.prod (const i))
  | .app f args => by
      have ih : ∀ a ∈ args, ComputableInPolyTime (substTermEnc sig a)
          (encList (encPair encNat (encList (encOption encNat)))) (encList (encOption encNat)) :=
        fun a _ => poly_substTermEnc sig a
      rw [funext (substTermEnc_app sig f args)]
      have hmap : ComputableInPolyTime
          (fun env => args.map (fun a => substTermEnc sig a env))
          (encList (encPair encNat (encList (encOption encNat))))
          (encList (encList (encOption encNat))) :=
        mapConst args ih
      have hflat : ComputableInPolyTime
          (fun env => (args.map (fun a => substTermEnc sig a env)).flatten)
          (encList (encPair encNat (encList (encOption encNat))))
          (encList (encOption encNat)) :=
        (flatten (encOption encNat)).comp hmap
      exact (listAppend (encOption encNat)).comp
        (((cons (encOption encNat)).comp
          ((const (some (Fintype.equivFin sig.FunSym f).val)).prod hflat)).prod (const [none]))

@[local fun_prop]
private theorem poly_substFactEnc (sig : TypedSignature) [Fintype sig.PredSym]
    [Fintype sig.FunSym] (Q : PatternFact sig) :
    ComputableInPolyTime (substFactEnc sig Q)
      (encList (encPair encNat (encList (encOption encNat)))) encRawFOFact := by
  rw [funext (substFactEnc_def sig Q)]
  have hmap : ComputableInPolyTime
      (fun env => Q.args.map (fun a => substTermEnc sig a env))
      (encList (encPair encNat (encList (encOption encNat))))
      (encList (encList (encOption encNat))) :=
    mapConst Q.args fun a _ => poly_substTermEnc sig a
  have hflat : ComputableInPolyTime
      (fun env => (Q.args.map (fun a => substTermEnc sig a env)).flatten)
      (encList (encPair encNat (encList (encOption encNat))))
      (encList (encOption encNat)) :=
    (flatten (encOption encNat)).comp hmap
  exact (const (Fintype.equivFin sig.PredSym Q.pred).val).prod hflat

private theorem extendEnvWithFresh_congr {sig : TypedSignature} [Fintype sig.FunSym] (k : ℕ)
    (r : InstantaneousRule sig) (cont₁ cont₂ : List (ℕ × List (Option ℕ)) → Bool)
    (hcont : ∀ env, cont₁ env = cont₂ env) :
    ∀ (vs : List ℕ) (env : List (ℕ × List (Option ℕ))),
      extendEnvWithFresh sig k r vs env cont₁ = extendEnvWithFresh sig k r vs env cont₂
  | [], env => by
      rw [extendEnvWithFresh_nil, extendEnvWithFresh_nil, hcont]
  | v :: vs, env => by
      rw [extendEnvWithFresh_cons, extendEnvWithFresh_cons]
      congr 1; funext termEnc
      exact extendEnvWithFresh_congr k r cont₁ cont₂ hcont vs ((v, termEnc) :: env)

private theorem poly_extendEnvWithFresh (sig : TypedSignature) [Fintype sig.FunSym]
    (k : ℕ) (r : InstantaneousRule sig) {γ : Type} {encΓ : γ ↪ List Bool}
    {ctx : γ → List (ℕ × List (Option ℕ)) → Bool}
    (hctx : ComputableInPolyTime
      (fun p : γ × List (ℕ × List (Option ℕ)) => ctx p.1 p.2)
      (encPair encΓ (encList (encPair encNat (encList (encOption encNat))))) encBool) :
    ∀ (vs : List ℕ),
      ComputableInPolyTime
        (fun p : γ × List (ℕ × List (Option ℕ)) =>
          extendEnvWithFresh sig k r vs p.2 (ctx p.1))
        (encPair encΓ (encList (encPair encNat (encList (encOption encNat))))) encBool
  | [] => by
      have heq : (fun p : γ × List (ℕ × List (Option ℕ)) =>
          extendEnvWithFresh sig k r [] p.2 (ctx p.1)) =
          fun p => envConsistent p.2 && ctx p.1 p.2 :=
        funext fun p => extendEnvWithFresh_nil sig k r p.2 (ctx p.1)
      rw [heq]
      exact bool_and' (poly_envConsistent.comp (snd encΓ _)) hctx
  | v :: vs => by
      have ih := poly_extendEnvWithFresh sig k r hctx vs
      have heq : (fun p : γ × List (ℕ × List (Option ℕ)) =>
          extendEnvWithFresh sig k r (v :: vs) p.2 (ctx p.1)) = fun p =>
          (boundedTermsOfSortEnc sig (r.varSort v) k).any fun termEnc =>
            extendEnvWithFresh sig k r vs ((v, termEnc) :: p.2) (ctx p.1) :=
        funext fun p => extendEnvWithFresh_cons sig k r v vs p.2 (ctx p.1)
      rw [heq]
      exact anyConst (boundedTermsOfSortEnc sig (r.varSort v) k) fun termEnc _ =>
        ih.comp ((fst encΓ _).prod
          ((cons (encPair encNat (encList (encOption encNat)))).comp
            ((const (v, termEnc)).prod (snd encΓ _))))

private theorem matchPatsBool_congr {sig : TypedSignature} [Fintype sig.PredSym]
    [Fintype sig.FunSym] (k : ℕ) {γ₁ γ₂ : Type}
    (cont₁ : γ₁ → List ℕ → List (ℕ × ℕ) → List (ℕ × List (Option ℕ)) →
      List (RawFOFact × ℕ) → Bool)
    (cont₂ : γ₂ → List ℕ → List (ℕ × ℕ) → List (ℕ × List (Option ℕ)) →
      List (RawFOFact × ℕ) → Bool)
    (x₁ : γ₁) (x₂ : γ₂) (hcont : ∀ a b c d, cont₁ x₁ a b c d = cont₂ x₂ a b c d) :
    ∀ (pats : List (PatternFact sig × ℕ)) (usedIdxs : List ℕ)
      (tAssign : List (ℕ × ℕ)) (env : List (ℕ × List (Option ℕ)))
      (pairs : List (RawFOFact × ℕ)),
      matchPatsBool sig k pats cont₁ x₁ usedIdxs tAssign env pairs =
      matchPatsBool sig k pats cont₂ x₂ usedIdxs tAssign env pairs
  | [], usedIdxs, tAssign, env, pairs => by
      rw [matchPatsBool_nil, matchPatsBool_nil, hcont usedIdxs tAssign env pairs]
  | (P, tv) :: rest, usedIdxs, tAssign, env, pairs => by
      rw [matchPatsBool_cons, matchPatsBool_cons]
      congr 1
      funext j
      congr 2
      exact matchPatsBool_congr k cont₁ cont₂ x₁ x₂ hcont rest (j :: usedIdxs) _ _ pairs

private theorem poly_matchPatsBool (sig : TypedSignature) [Fintype sig.PredSym]
    [Fintype sig.FunSym] (k : ℕ) {γ : Type} {encΓ : γ ↪ List Bool}
    {cont : γ → List ℕ → List (ℕ × ℕ) → List (ℕ × List (Option ℕ)) →
      List (RawFOFact × ℕ) → Bool}
    (hcont : ComputableInPolyTime
      (fun p : γ × List ℕ × List (ℕ × ℕ) × List (ℕ × List (Option ℕ)) ×
          List (RawFOFact × ℕ) =>
        cont p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      (encPair encΓ (encPair (encList encUnary) (encPair (encList (encPair encNat encNat))
        (encPair (encList (encPair encNat (encList (encOption encNat))))
          (encList (encPair encRawFOFact encNat)))))) encBool) :
    ∀ (pats : List (PatternFact sig × ℕ)),
      ComputableInPolyTime
        (fun p : γ × List ℕ × List (ℕ × ℕ) × List (ℕ × List (Option ℕ)) ×
            List (RawFOFact × ℕ) =>
          matchPatsBool sig k pats cont p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
        (encPair encΓ (encPair (encList encUnary) (encPair (encList (encPair encNat encNat))
          (encPair (encList (encPair encNat (encList (encOption encNat))))
            (encList (encPair encRawFOFact encNat)))))) encBool
  | [] => by
      let encU := encList encUnary
      let encT := encList (encPair encNat encNat)
      let encE := encList (encPair encNat (encList (encOption encNat)))
      let encPs := encList (encPair encRawFOFact encNat)
      let encState := encPair encΓ (encPair encU (encPair encT (encPair encE encPs)))
      have heq : (fun p : γ × List ℕ × List (ℕ × ℕ) × List (ℕ × List (Option ℕ)) ×
          List (RawFOFact × ℕ) =>
          matchPatsBool sig k [] cont p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) = fun p =>
          envConsistent p.2.2.2.1 && timeAssignConsistent p.2.2.1 &&
            cont p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 :=
        funext fun p => matchPatsBool_nil sig k cont p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2
      rw [heq]
      have hEnv : ComputableInPolyTime
          (fun p : γ × List ℕ × List (ℕ × ℕ) × List (ℕ × List (Option ℕ)) ×
              List (RawFOFact × ℕ) => p.2.2.2.1) encState encE :=
        (fst encE encPs).comp ((snd encT _).comp ((snd encU _).comp (snd encΓ _)))
      have hTA : ComputableInPolyTime
          (fun p : γ × List ℕ × List (ℕ × ℕ) × List (ℕ × List (Option ℕ)) ×
              List (RawFOFact × ℕ) => p.2.2.1) encState encT :=
        (fst encT _).comp ((snd encU _).comp (snd encΓ _))
      exact bool_and'
        (bool_and' (poly_envConsistent.comp hEnv) (poly_timeAssignConsistent.comp hTA)) hcont
  | (P, tv) :: rest => by
      have ih := poly_matchPatsBool sig k hcont rest
      have heq : (fun p : γ × List ℕ × List (ℕ × ℕ) × List (ℕ × List (Option ℕ)) ×
          List (RawFOFact × ℕ) =>
          matchPatsBool sig k ((P, tv) :: rest) cont p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) =
          fun p =>
            (List.range p.2.2.2.2.length).any fun j =>
              !(p.2.1.any fun u => decide (u = j)) &&
              ((matchFactRaw sig k P (p.2.2.2.2.getD j ((0, []), 0)).1).isSome &&
              matchPatsBool sig k rest cont p.1 (j :: p.2.1)
                ((tv, (p.2.2.2.2.getD j ((0, []), 0)).2) :: p.2.2.1)
                ((matchFactRaw sig k P (p.2.2.2.2.getD j ((0, []), 0)).1).getD [] ++
                  p.2.2.2.1)
                p.2.2.2.2) :=
        funext fun p =>
          matchPatsBool_cons sig k P tv rest cont p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2
      rw [heq]
      let encState := encPair encΓ
        (encPair (encList encUnary) (encPair (encList (encPair encNat encNat))
          (encPair (encList (encPair encNat (encList (encOption encNat))))
            (encList (encPair encRawFOFact encNat)))))
      let encSJ := encPair encState encUnary
      have hPs : ComputableInPolyTime
          (fun p : γ × List ℕ × List (ℕ × ℕ) × List (ℕ × List (Option ℕ)) ×
              List (RawFOFact × ℕ) => p.2.2.2.2)
          encState (encList (encPair encRawFOFact encNat)) :=
        (snd _ _).comp ((snd _ _).comp ((snd _ _).comp (snd encΓ _)))
      have hrange : ComputableInPolyTime
          (fun p : γ × List ℕ × List (ℕ × ℕ) × List (ℕ × List (Option ℕ)) ×
              List (RawFOFact × ℕ) =>
            List.range p.2.2.2.2.length)
          encState (encList encUnary) := by
        have h := range.comp ((length_list (encPair encRawFOFact encNat)).comp hPs)
        dsimp only [Function.comp_def] at h
        exact h
      have hp1 : ComputableInPolyTime
          (fun x : (γ × List ℕ × List (ℕ × ℕ) × List (ℕ × List (Option ℕ)) ×
              List (RawFOFact × ℕ)) × ℕ => x.1.1) encSJ encΓ :=
        (fst encΓ _).comp (fst _ encUnary)
      have hUsed : ComputableInPolyTime
          (fun x : (γ × List ℕ × List (ℕ × ℕ) × List (ℕ × List (Option ℕ)) ×
              List (RawFOFact × ℕ)) × ℕ => x.1.2.1)
          encSJ (encList encUnary) :=
        (fst _ _).comp ((snd encΓ _).comp (fst _ encUnary))
      have hTA : ComputableInPolyTime
          (fun x : (γ × List ℕ × List (ℕ × ℕ) × List (ℕ × List (Option ℕ)) ×
              List (RawFOFact × ℕ)) × ℕ => x.1.2.2.1)
          encSJ (encList (encPair encNat encNat)) :=
        (fst _ _).comp ((snd _ _).comp ((snd encΓ _).comp (fst _ encUnary)))
      have hEnv : ComputableInPolyTime
          (fun x : (γ × List ℕ × List (ℕ × ℕ) × List (ℕ × List (Option ℕ)) ×
              List (RawFOFact × ℕ)) × ℕ => x.1.2.2.2.1)
          encSJ (encList (encPair encNat (encList (encOption encNat)))) :=
        (fst _ _).comp ((snd _ _).comp ((snd _ _).comp ((snd encΓ _).comp (fst _ encUnary))))
      have hPsX : ComputableInPolyTime
          (fun x : (γ × List ℕ × List (ℕ × ℕ) × List (ℕ × List (Option ℕ)) ×
              List (RawFOFact × ℕ)) × ℕ => x.1.2.2.2.2)
          encSJ (encList (encPair encRawFOFact encNat)) :=
        hPs.comp (fst _ encUnary)
      have hj : ComputableInPolyTime
          (fun x : (γ × List ℕ × List (ℕ × ℕ) × List (ℕ × List (Option ℕ)) ×
              List (RawFOFact × ℕ)) × ℕ => x.2) encSJ encUnary :=
        snd _ encUnary
      have hej : ComputableInPolyTime
          (fun x : (γ × List ℕ × List (ℕ × ℕ) × List (ℕ × List (Option ℕ)) ×
              List (RawFOFact × ℕ)) × ℕ => x.1.2.2.2.2.getD x.2 ((0, []), 0))
          encSJ (encPair encRawFOFact encNat) :=
        listGetDWithInput hPsX hj ((0, []), 0)
      have hm : ComputableInPolyTime
          (fun x : (γ × List ℕ × List (ℕ × ℕ) × List (ℕ × List (Option ℕ)) ×
              List (RawFOFact × ℕ)) × ℕ =>
            matchFactRaw sig k P (x.1.2.2.2.2.getD x.2 ((0, []), 0)).1)
          encSJ (encOption (encList (encPair encNat (encList (encOption encNat))))) := by
        have h := (poly_matchFactRaw sig k P).comp ((fst encRawFOFact encNat).comp hej)
        dsimp only [Function.comp_def] at h
        exact h
      have ht : ComputableInPolyTime
          (fun p : ((γ × List ℕ × List (ℕ × ℕ) × List (ℕ × List (Option ℕ)) ×
              List (RawFOFact × ℕ)) × ℕ) × ℕ => decide (p.2 = p.1.2))
          (encPair encSJ encUnary) encBool := by
        have h := decide_eq' (snd encSJ encUnary) (hj.comp (fst encSJ encUnary))
        dsimp only [Function.comp_def] at h
        exact h
      have hnotUsed : ComputableInPolyTime
          (fun x : (γ × List ℕ × List (ℕ × ℕ) × List (ℕ × List (Option ℕ)) ×
              List (RawFOFact × ℕ)) × ℕ =>
            !(x.1.2.1.any fun u => decide (u = x.2))) encSJ encBool := by
        have h := bool_not.comp (anyWithInput hUsed (test := fun x u => decide (u = x.2)) ht)
        dsimp only [Function.comp_def] at h
        exact h
      have hisSome : ComputableInPolyTime
          (fun x : (γ × List ℕ × List (ℕ × ℕ) × List (ℕ × List (Option ℕ)) ×
              List (RawFOFact × ℕ)) × ℕ =>
            (matchFactRaw sig k P (x.1.2.2.2.2.getD x.2 ((0, []), 0)).1).isSome)
          encSJ encBool := optionIsSome hm
      have hNewU : ComputableInPolyTime
          (fun x : (γ × List ℕ × List (ℕ × ℕ) × List (ℕ × List (Option ℕ)) ×
              List (RawFOFact × ℕ)) × ℕ => x.2 :: x.1.2.1)
          encSJ (encList encUnary) := by
        have h := (cons encUnary).comp (hj.prod hUsed)
        dsimp only [Function.comp_def] at h
        exact h
      have hNewTA : ComputableInPolyTime
          (fun x : (γ × List ℕ × List (ℕ × ℕ) × List (ℕ × List (Option ℕ)) ×
              List (RawFOFact × ℕ)) × ℕ =>
            (tv, (x.1.2.2.2.2.getD x.2 ((0, []), 0)).2) :: x.1.2.2.1)
          encSJ (encList (encPair encNat encNat)) := by
        have h := (cons (encPair encNat encNat)).comp
          (((const tv).prod ((snd encRawFOFact encNat).comp hej)).prod hTA)
        dsimp only [Function.comp_def] at h
        exact h
      have hNewEnv : ComputableInPolyTime
          (fun x : (γ × List ℕ × List (ℕ × ℕ) × List (ℕ × List (Option ℕ)) ×
              List (RawFOFact × ℕ)) × ℕ =>
            (matchFactRaw sig k P (x.1.2.2.2.2.getD x.2 ((0, []), 0)).1).getD [] ++ x.1.2.2.2.1)
          encSJ (encList (encPair encNat (encList (encOption encNat)))) := by
        have h := (listAppend (encPair encNat (encList (encOption encNat)))).comp
          (((optionGetD _).comp (hm.prod (const []))).prod hEnv)
        dsimp only [Function.comp_def] at h
        exact h
      have hrec : ComputableInPolyTime
          (fun x : (γ × List ℕ × List (ℕ × ℕ) × List (ℕ × List (Option ℕ)) ×
              List (RawFOFact × ℕ)) × ℕ =>
            matchPatsBool sig k rest cont x.1.1 (x.2 :: x.1.2.1)
              ((tv, (x.1.2.2.2.2.getD x.2 ((0, []), 0)).2) :: x.1.2.2.1)
              ((matchFactRaw sig k P (x.1.2.2.2.2.getD x.2 ((0, []), 0)).1).getD [] ++
                x.1.2.2.2.1)
              x.1.2.2.2.2)
          encSJ encBool := by
        have h := ih.comp (hp1.prod (hNewU.prod (hNewTA.prod (hNewEnv.prod hPsX))))
        dsimp only [Function.comp_def] at h
        exact h
      have hbody : ComputableInPolyTime
          (fun x : (γ × List ℕ × List (ℕ × ℕ) × List (ℕ × List (Option ℕ)) ×
              List (RawFOFact × ℕ)) × ℕ =>
            !(x.1.2.1.any fun u => decide (u = x.2)) &&
            ((matchFactRaw sig k P (x.1.2.2.2.2.getD x.2 ((0, []), 0)).1).isSome &&
            matchPatsBool sig k rest cont x.1.1 (x.2 :: x.1.2.1)
              ((tv, (x.1.2.2.2.2.getD x.2 ((0, []), 0)).2) :: x.1.2.2.1)
              ((matchFactRaw sig k P (x.1.2.2.2.2.getD x.2 ((0, []), 0)).1).getD [] ++
                x.1.2.2.2.1)
              x.1.2.2.2.2))
          encSJ encBool :=
        bool_and' hnotUsed (bool_and' hisSome hrec)
      exact anyWithInput hrange hbody

private theorem poly_rawFOCritPat (sig : TypedSignature) [Fintype sig.PredSym]
    [Fintype sig.FunSym] (k : ℕ) (cp : CriticalPattern sig) :
    ComputableInPolyTime (fun pairs => rawFOCritPat sig k cp pairs)
      (encList (encPair encRawFOFact encNat)) encBool := by
  let encU := encList encUnary
  let encT := encList (encPair encNat encNat)
  let encE := encList (encPair encNat (encList (encOption encNat)))
  let encPs := encList (encPair encRawFOFact encNat)
  let encState := encPair encUnit (encPair encU (encPair encT (encPair encE encPs)))
  let cont : Unit → List ℕ → List (ℕ × ℕ) → List (ℕ × List (Option ℕ)) →
      List (RawFOFact × ℕ) → Bool :=
    fun _ _ tAssign _ _ => cp.guard.all fun c => evalTimeConstraint tAssign c
  have hTA : ComputableInPolyTime
      (fun p : Unit × List ℕ × List (ℕ × ℕ) × List (ℕ × List (Option ℕ)) ×
          List (RawFOFact × ℕ) => p.2.2.1) encState encT :=
    (fst encT _).comp ((snd encU _).comp (snd encUnit _))
  have hcont : ComputableInPolyTime
      (fun p : Unit × List ℕ × List (ℕ × ℕ) × List (ℕ × List (Option ℕ)) ×
          List (RawFOFact × ℕ) => cont p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      encState encBool := by
    dsimp only [cont]
    exact allConst cp.guard fun c _ => (poly_evalTimeConstraint c).comp hTA
  have hm := poly_matchPatsBool sig k (encΓ := encUnit) hcont cp.facts
  have heq : (fun pairs : List (RawFOFact × ℕ) => rawFOCritPat sig k cp pairs) =
      fun pairs => allVarSortsInhabited sig cp.varSort &&
        matchPatsBool sig k cp.facts cont () [] [] [] pairs := by
    funext pairs
    rw [rawFOCritPat_def]
    congr 1
    exact matchPatsBool_congr k
      (fun cp' _ tAssign _ _ => cp'.guard.all fun c => evalTimeConstraint tAssign c)
      cont cp () (fun _ _ _ _ => rfl) cp.facts [] [] [] pairs
  rw [heq]
  exact bool_and' (const _) (hm.comp ((const ()).prod
    ((const []).prod ((const []).prod ((const []).prod id')))))

/-- Raw first-order critical-configuration checker `rawFOCritical` is computable in polynomial
time. -/
theorem poly_rawFOCritical (sig : TypedSignature) [Fintype sig.PredSym]
    [Fintype sig.FunSym] (Dmax k : ℕ) (critPats : List (CriticalPattern sig)) :
    ComputableInPolyTime (rawFOCritical sig Dmax k critPats) encRawFODelta encBool := by
  rw [funext (rawFOCritical_def sig Dmax k critPats)]
  exact anyConst critPats fun cp _ =>
    (poly_rawFOCritPat sig k cp).comp (poly_realizeFOPairs Dmax)

private theorem poly_rawFORuleEnabled (sig : TypedSignature) [Fintype sig.PredSym]
    [Fintype sig.FunSym] (k : ℕ) (r : InstantaneousRule sig) :
    ComputableInPolyTime (fun pairs => rawFORuleEnabled sig k r pairs)
      (encList (encPair encRawFOFact encNat)) encBool := by
  let encU := encList encUnary
  let encT := encList (encPair encNat encNat)
  let encE := encList (encPair encNat (encList (encOption encNat)))
  let encPs := encList (encPair encRawFOFact encNat)
  let encState := encPair encUnit (encPair encU (encPair encT (encPair encE encPs)))
  let cont : Unit → List ℕ → List (ℕ × ℕ) → List (ℕ × List (Option ℕ)) →
      List (RawFOFact × ℕ) → Bool :=
    fun _ _ tAssign _ _ => r.guard.all fun c => evalTimeConstraint tAssign c
  have hTA : ComputableInPolyTime
      (fun p : Unit × List ℕ × List (ℕ × ℕ) × List (ℕ × List (Option ℕ)) ×
          List (RawFOFact × ℕ) => p.2.2.1) encState encT :=
    (fst encT _).comp ((snd encU _).comp (snd encUnit _))
  have hcont : ComputableInPolyTime
      (fun p : Unit × List ℕ × List (ℕ × ℕ) × List (ℕ × List (Option ℕ)) ×
          List (RawFOFact × ℕ) => cont p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      encState encBool := by
    dsimp only [cont]
    exact allConst r.guard fun c _ => (poly_evalTimeConstraint c).comp hTA
  have hm := poly_matchPatsBool sig k (encΓ := encUnit) hcont (r.consumed ++ r.preserved)
  have heq : (fun pairs : List (RawFOFact × ℕ) => rawFORuleEnabled sig k r pairs) =
      fun pairs => allVarSortsInhabited sig r.varSort &&
        matchPatsBool sig k (r.consumed ++ r.preserved) cont () []
          [(r.timeVar, timeOfFOPairs sig pairs)] [] pairs := by
    funext pairs
    rw [rawFORuleEnabled_def]
    congr 1
    exact matchPatsBool_congr k
      (fun r' _ tAssign _ _ => r'.guard.all fun c => evalTimeConstraint tAssign c)
      cont r () (fun _ _ _ _ => rfl) (r.consumed ++ r.preserved) [] _ [] pairs
  rw [heq]
  have harg : ComputableInPolyTime
      (fun pairs : List (RawFOFact × ℕ) =>
        ((), [], [(r.timeVar, timeOfFOPairs sig pairs)], [], pairs))
      encPs encState :=
    (const ()).prod ((const []).prod
      ((((cons (encPair encNat encNat)).comp
        (((const r.timeVar).prod (poly_timeOfFOPairs sig)).prod (const []))).prod
          ((const []).prod id'))))
  exact bool_and' (const _) (hm.comp harg)

private theorem poly_rawFORuleStep (sig : TypedSignature) [Fintype sig.PredSym]
    [Fintype sig.FunSym] [LinearOrder (GroundFact sig)] (Dmax k : ℕ)
    (r : InstantaneousRule sig) :
    ComputableInPolyTime
      (fun p : List (RawFOFact × ℕ) × RawFODelta => rawFORuleStep sig Dmax k r p.1 p.2)
      (encPair (encList (encPair encRawFOFact encNat)) encRawFODelta) encBool := by
  let encPairList := encList (encPair encRawFOFact encNat)
  let encWT := encPair encRawFODelta encNat
  let encRem := encPair encWT encPairList
  let encU := encList encUnary
  let encT := encList (encPair encNat encNat)
  let encE := encList (encPair encNat (encList (encOption encNat)))
  let encState := encPair encWT (encPair encU (encPair encT (encPair encE encPairList)))
  let ctx : (RawFODelta × ℕ) × List (RawFOFact × ℕ) →
      List (ℕ × List (Option ℕ)) → Bool :=
    fun state fullEnv =>
      let createdPs := r.created.map fun q => (substFactEnc sig q.1 fullEnv, state.1.2 + q.2)
      (createdPs.all fun pt => isBoundedFactRaw sig k pt.1) &&
      decide (deltaOfFOPairs sig Dmax k (state.2 ++ createdPs) = state.1.1)
  have hcreated_poly : ComputableInPolyTime
      (fun p : ((RawFODelta × ℕ) × List (RawFOFact × ℕ)) × List (ℕ × List (Option ℕ)) =>
        r.created.map fun q => (substFactEnc sig q.1 p.2, p.1.1.2 + q.2))
      (encPair encRem encE) encPairList :=
    mapConst r.created fun q _ =>
      ((poly_substFactEnc sig q.1).comp (snd encRem encE)).prod
        (binary_add'
          ((snd encRawFODelta encNat).comp ((fst encWT encPairList).comp (fst encRem encE)))
          (const q.2))
  have hctx : ComputableInPolyTime
      (fun p : ((RawFODelta × ℕ) × List (RawFOFact × ℕ)) × List (ℕ × List (Option ℕ)) =>
        ctx p.1 p.2)
      (encPair encRem encE) encBool := by
    dsimp only [ctx]
    have h1 : ComputableInPolyTime
        (fun p : ((RawFODelta × ℕ) × List (RawFOFact × ℕ)) × List (ℕ × List (Option ℕ)) =>
          (r.created.map fun q => (substFactEnc sig q.1 p.2, p.1.1.2 + q.2)).all
            fun pt => isBoundedFactRaw sig k pt.1)
        (encPair encRem encE) encBool :=
      allWithInput hcreated_poly
        ((poly_isBoundedFactRaw sig k).comp ((fst encRawFOFact encNat).comp
          (snd (encPair encRem encE) (encPair encRawFOFact encNat))))
    have h2 : ComputableInPolyTime
        (fun p : ((RawFODelta × ℕ) × List (RawFOFact × ℕ)) × List (ℕ × List (Option ℕ)) =>
          decide (deltaOfFOPairs sig Dmax k
            (p.1.2 ++ r.created.map fun q => (substFactEnc sig q.1 p.2, p.1.1.2 + q.2)) =
            p.1.1.1))
        (encPair encRem encE) encBool :=
      decide_eq'
        ((poly_deltaOfFOPairs sig Dmax k).comp
          ((listAppend (encPair encRawFOFact encNat)).comp
            (((snd encWT encPairList).comp (fst encRem encE)).prod hcreated_poly)))
        ((fst encRawFODelta encNat).comp ((fst encWT encPairList).comp (fst encRem encE)))
    exact bool_and' h1 h2
  have hext := poly_extendEnvWithFresh sig k r (encΓ := encRem) hctx (freshVarsOfRule sig r)
  let cont : (RawFODelta × ℕ) → List ℕ → List (ℕ × ℕ) → List (ℕ × List (Option ℕ)) →
      List (RawFOFact × ℕ) → Bool :=
    fun wT usedCP tAssign env ps =>
      (r.guard.all fun c => evalTimeConstraint tAssign c) &&
      let usedC := usedCP.drop r.preserved.length
      let remPs := (ps.zipIdx.filter fun x => !(usedC.any fun u => decide (u = x.2))).map Prod.fst
      extendEnvWithFresh sig k r (freshVarsOfRule sig r) env (ctx (wT, remPs))
  have hcont : ComputableInPolyTime
      (fun p : (RawFODelta × ℕ) × List ℕ × List (ℕ × ℕ) × List (ℕ × List (Option ℕ)) ×
          List (RawFOFact × ℕ) =>
        cont p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      encState encBool := by
    dsimp only [cont]
    have hWT : ComputableInPolyTime
        (fun p : (RawFODelta × ℕ) × List ℕ × List (ℕ × ℕ) × List (ℕ × List (Option ℕ)) ×
            List (RawFOFact × ℕ) => p.1) encState encWT := fst encWT _
    have hUsed : ComputableInPolyTime
        (fun p : (RawFODelta × ℕ) × List ℕ × List (ℕ × ℕ) × List (ℕ × List (Option ℕ)) ×
            List (RawFOFact × ℕ) => p.2.1) encState encU :=
      (fst encU _).comp (snd encWT _)
    have hTA : ComputableInPolyTime
        (fun p : (RawFODelta × ℕ) × List ℕ × List (ℕ × ℕ) × List (ℕ × List (Option ℕ)) ×
            List (RawFOFact × ℕ) => p.2.2.1) encState encT :=
      (fst encT _).comp ((snd encU _).comp (snd encWT _))
    have hEnv : ComputableInPolyTime
        (fun p : (RawFODelta × ℕ) × List ℕ × List (ℕ × ℕ) × List (ℕ × List (Option ℕ)) ×
            List (RawFOFact × ℕ) => p.2.2.2.1) encState encE :=
      (fst encE encPairList).comp ((snd encT _).comp ((snd encU _).comp (snd encWT _)))
    have hPs : ComputableInPolyTime
        (fun p : (RawFODelta × ℕ) × List ℕ × List (ℕ × ℕ) × List (ℕ × List (Option ℕ)) ×
            List (RawFOFact × ℕ) => p.2.2.2.2) encState encPairList :=
      (snd encE encPairList).comp ((snd encT _).comp ((snd encU _).comp (snd encWT _)))
    have hg : ComputableInPolyTime
        (fun p : (RawFODelta × ℕ) × List ℕ × List (ℕ × ℕ) × List (ℕ × List (Option ℕ)) ×
            List (RawFOFact × ℕ) =>
          r.guard.all fun c => evalTimeConstraint p.2.2.1 c)
        encState encBool :=
      allConst r.guard fun c _ => (poly_evalTimeConstraint c).comp hTA
    have hdrop : ComputableInPolyTime
        (fun p : (RawFODelta × ℕ) × List ℕ × List (ℕ × ℕ) × List (ℕ × List (Option ℕ)) ×
            List (RawFOFact × ℕ) =>
          p.2.1.drop r.preserved.length)
        encState encU :=
      listDropWithInput hUsed (const r.preserved.length)
    have hzip : ComputableInPolyTime
        (fun p : (RawFODelta × ℕ) × List ℕ × List (ℕ × ℕ) × List (ℕ × List (Option ℕ)) ×
            List (RawFOFact × ℕ) =>
          p.2.2.2.2.zipIdx)
        encState (encList (encPair (encPair encRawFOFact encNat) encUnary)) :=
      (zipIdx (encPair encRawFOFact encNat)).comp hPs
    let encZI := encPair (encPair encRawFOFact encNat) encUnary
    have hfilt : ComputableInPolyTime
        (fun p : (RawFODelta × ℕ) × List ℕ × List (ℕ × ℕ) × List (ℕ × List (Option ℕ)) ×
            List (RawFOFact × ℕ) =>
          p.2.2.2.2.zipIdx.filter fun x =>
            !((p.2.1.drop r.preserved.length).any fun u => decide (u = x.2)))
        encState (encList encZI) :=
      filterWithInput hzip
        (bool_not.comp (anyWithInput (hdrop.comp (fst encState encZI))
          (decide_eq' (snd (encPair encState encZI) encUnary)
            ((snd (encPair encRawFOFact encNat) encUnary).comp
              ((snd encState encZI).comp (fst (encPair encState encZI) encUnary))))))
    have hrem : ComputableInPolyTime
        (fun p : (RawFODelta × ℕ) × List ℕ × List (ℕ × ℕ) × List (ℕ × List (Option ℕ)) ×
            List (RawFOFact × ℕ) =>
          (p.2.2.2.2.zipIdx.filter fun x =>
            !((p.2.1.drop r.preserved.length).any fun u => decide (u = x.2))).map Prod.fst)
        encState encPairList :=
      mapWithInput hfilt ((fst (encPair encRawFOFact encNat) encUnary).comp (snd encState encZI))
    exact bool_and' hg (hext.comp ((hWT.prod hrem).prod hEnv))
  have hm := poly_matchPatsBool sig k (encΓ := encWT) hcont (r.consumed ++ r.preserved)
  have heq : (fun p : List (RawFOFact × ℕ) × RawFODelta => rawFORuleStep sig Dmax k r p.1 p.2) =
      fun p => allVarSortsInhabited sig r.varSort &&
        matchPatsBool sig k (r.consumed ++ r.preserved) cont (p.2, timeOfFOPairs sig p.1) []
          [(r.timeVar, timeOfFOPairs sig p.1)] [] p.1 := by
    funext ⟨pairs, W₂⟩
    rw [rawFORuleStep_def]
    congr 1
    exact matchPatsBool_congr k _ cont (r, timeOfFOPairs sig pairs)
      (W₂, timeOfFOPairs sig pairs) (fun _ _ _ _ => rfl)
      (r.consumed ++ r.preserved) [] _ [] pairs
  rw [heq]
  have harg : ComputableInPolyTime
      (fun p : List (RawFOFact × ℕ) × RawFODelta =>
        ((p.2, timeOfFOPairs sig p.1), [], [(r.timeVar, timeOfFOPairs sig p.1)], [], p.1))
      (encPair encPairList encRawFODelta) encState :=
    (((snd encPairList encRawFODelta).prod
      ((poly_timeOfFOPairs sig).comp (fst encPairList encRawFODelta))).prod
      ((const []).prod
        ((((cons (encPair encNat encNat)).comp
          (((const r.timeVar).prod ((poly_timeOfFOPairs sig).comp
            (fst encPairList encRawFODelta))).prod (const []))).prod
          ((const []).prod (fst encPairList encRawFODelta))))))
  exact bool_and' (const _) (hm.comp harg)

/-- Raw labelled lazy transition checker `rawFOLazyStepWith` is computable in polynomial time. -/
theorem poly_rawFOLazyStepWith (sig : TypedSignature) [Fintype sig.PredSym]
    [Fintype sig.FunSym] [LinearOrder (GroundFact sig)] (Dmax k : ℕ)
    (rules : List (InstantaneousRule sig)) :
    ComputableInPolyTime
      (fun p : Bool × RawFODelta × RawFODelta => rawFOLazyStepWith sig Dmax k rules p.1 p.2.1 p.2.2)
      (encPair encBool (encPair encRawFODelta encRawFODelta)) encBool := by
  have hW1 : ComputableInPolyTime (fun p : Bool × RawFODelta × RawFODelta => p.2.1)
      (encPair encBool (encPair encRawFODelta encRawFODelta)) encRawFODelta :=
    (fst encRawFODelta encRawFODelta).comp (snd encBool (encPair encRawFODelta encRawFODelta))
  have hW2 : ComputableInPolyTime (fun p : Bool × RawFODelta × RawFODelta => p.2.2)
      (encPair encBool (encPair encRawFODelta encRawFODelta)) encRawFODelta :=
    (snd encRawFODelta encRawFODelta).comp (snd encBool (encPair encRawFODelta encRawFODelta))
  have hPairs : ComputableInPolyTime
      (fun p : Bool × RawFODelta × RawFODelta => realizeFOPairs Dmax p.2.1)
      (encPair encBool (encPair encRawFODelta encRawFODelta))
      (encList (encPair encRawFOFact encNat)) :=
    (poly_realizeFOPairs Dmax).comp hW1
  have h1 : ComputableInPolyTime
      (fun p : Bool × RawFODelta × RawFODelta =>
        !(rules.any fun r => rawFORuleEnabled sig k r (realizeFOPairs Dmax p.2.1)) &&
        decide (deltaOfFOPairs sig Dmax k (tickFOPairs sig (realizeFOPairs Dmax p.2.1)) = p.2.2))
      (encPair encBool (encPair encRawFODelta encRawFODelta)) encBool := by
    have ha : ComputableInPolyTime
        (fun p : Bool × RawFODelta × RawFODelta =>
          rules.any fun r => rawFORuleEnabled sig k r (realizeFOPairs Dmax p.2.1))
        (encPair encBool (encPair encRawFODelta encRawFODelta)) encBool := by
      refine anyConst rules fun r _ => ?_
      have h := (poly_rawFORuleEnabled sig k r).comp hPairs
      dsimp only [Function.comp_def] at h
      exact h
    have htick : ComputableInPolyTime
        (fun p : Bool × RawFODelta × RawFODelta =>
          decide (deltaOfFOPairs sig Dmax k (tickFOPairs sig (realizeFOPairs Dmax p.2.1)) = p.2.2))
        (encPair encBool (encPair encRawFODelta encRawFODelta)) encBool := by
      have hd := (poly_deltaOfFOPairs sig Dmax k).comp ((poly_tickFOPairs sig).comp hPairs)
      dsimp only [Function.comp_def] at hd
      exact decide_eq' hd hW2
    exact bool_and' (bool_not.comp ha) htick
  have h2 : ComputableInPolyTime
      (fun p : Bool × RawFODelta × RawFODelta =>
        rules.any fun r => rawFORuleStep sig Dmax k r (realizeFOPairs Dmax p.2.1) p.2.2)
      (encPair encBool (encPair encRawFODelta encRawFODelta)) encBool := by
    refine anyConst rules fun r _ => ?_
    have h := (poly_rawFORuleStep sig Dmax k r).comp (hPairs.prod hW2)
    dsimp only [Function.comp_def] at h
    exact h
  have hif : ComputableInPolyTime
      (fun p : Bool × RawFODelta × RawFODelta =>
        if p.1 then
          !(rules.any fun r => rawFORuleEnabled sig k r (realizeFOPairs Dmax p.2.1)) &&
          decide (deltaOfFOPairs sig Dmax k (tickFOPairs sig (realizeFOPairs Dmax p.2.1)) = p.2.2)
        else
          rules.any fun r => rawFORuleStep sig Dmax k r (realizeFOPairs Dmax p.2.1) p.2.2)
      (encPair encBool (encPair encRawFODelta encRawFODelta)) encBool :=
    (fst encBool (encPair encRawFODelta encRawFODelta)).ite h1 h2
  have heq : (fun p : Bool × RawFODelta × RawFODelta =>
      rawFOLazyStepWith sig Dmax k rules p.1 p.2.1 p.2.2) = fun p =>
      if p.1 then
        !(rules.any fun r => rawFORuleEnabled sig k r (realizeFOPairs Dmax p.2.1)) &&
        decide (deltaOfFOPairs sig Dmax k (tickFOPairs sig (realizeFOPairs Dmax p.2.1)) = p.2.2)
      else
        rules.any fun r => rawFORuleStep sig Dmax k r (realizeFOPairs Dmax p.2.1) p.2.2 := by
    funext ⟨b, w1, w2⟩
    cases b
    · exact rawFOLazyStepWith_false sig Dmax k rules w1 w2
    · exact rawFOLazyStepWith_true sig Dmax k rules w1 w2
  rw [heq]
  exact hif

/-- Raw unlabelled lazy transition checker `rawFOLazyStep` is computable in polynomial time. -/
theorem poly_rawFOLazyStep (sig : TypedSignature) [Fintype sig.PredSym]
    [Fintype sig.FunSym] [LinearOrder (GroundFact sig)] (Dmax k : ℕ)
    (rules : List (InstantaneousRule sig)) :
    ComputableInPolyTime
      (fun p : RawFODelta × RawFODelta => rawFOLazyStep sig Dmax k rules p.1 p.2)
      (encPair encRawFODelta encRawFODelta) encBool := by
  rw [funext fun p : RawFODelta × RawFODelta => rawFOLazyStep_def sig Dmax k rules p.1 p.2]
  exact bool_or'
    ((poly_rawFOLazyStepWith sig Dmax k rules).comp ((const true).prod id'))
    ((poly_rawFOLazyStepWith sig Dmax k rules).comp ((const false).prod id'))

end FOPolyTime

/-! ### General First-Order Encoding-Length and State-Space Bounds -/

section FOEncodingBounds

/-- Maximum binary encoding length over all bounded well-typed facts of size `≤ k`. -/
@[expose] noncomputable def maxBFLen (sig : TypedSignature) [Fintype sig.PredSym]
    [Fintype sig.FunSym] (k : ℕ) : ℕ :=
  (bfList sig k).foldr (fun b m => max (encRawFOFact (encodeGroundFact sig b.val)).length m) 0

private theorem length_encRawFOFact_le_maxBFLen {sig : TypedSignature} [Fintype sig.PredSym]
    [Fintype sig.FunSym] {k : ℕ} {f : RawFOFact} (hf : isBoundedFactRaw sig k f = true) :
    (encRawFOFact f).length ≤ maxBFLen sig k := by
  obtain ⟨b, hb, heq⟩ := List.any_eq_true.mp hf
  have hfold : ∀ (l : List (BoundedFact sig k)), b ∈ l →
      (encRawFOFact (encodeGroundFact sig b.val)).length ≤
        l.foldr (fun x m => max (encRawFOFact (encodeGroundFact sig x.val)).length m) 0 := by
    intro l hl
    induction l with
    | nil => cases hl
    | cons a as ih =>
        simp only [List.foldr_cons]
        rcases List.mem_cons.mp hl with rfl | has
        · exact le_max_left _ _
        · exact (ih has).trans (le_max_right _ _)
  rw [← of_decide_eq_true heq]
  exact hfold (bfList sig k) hb

/-- Unary polynomial-time upper bound on `(encRawFODelta W).length` for every valid `W` of size
`m` (and also for the dummy empty vertex `([], [])`). -/
@[expose] noncomputable def rawFOBound (sig : TypedSignature) [Fintype sig.PredSym]
    [Fintype sig.FunSym] (Dmax k m : ℕ) : ℕ :=
  2 * m * (2 * maxBFLen sig k + 1) + m * (2 * Dmax.size + 3) + 1

/-- Unary polynomial-time upper bound `d` on `log₂(numDeltaConfigs)` so that
`numDeltaConfigs sig m k Dmax ≤ 2 ^ d` whenever `1 ≤ m` and `1 ≤ k`. -/
@[expose] noncomputable def rawFODepth (sig : TypedSignature) [Fintype sig.PredSym]
    [Fintype sig.FunSym] (Dmax k m : ℕ) : ℕ :=
  m * (Dmax + 2).size + m * (Fintype.card sig.PredSym).size +
    (m * k) * (Fintype.card sig.FunSym + 2 * m * k)

/-- `rawFOBound` is computable in polynomial time (unary output). -/
theorem poly_rawFOBound (sig : TypedSignature) [Fintype sig.PredSym]
    [Fintype sig.FunSym] [LinearOrder (GroundFact sig)] (Dmax k : ℕ) :
    ComputableInPolyTime (fun S₀ : Configuration sig => rawFOBound sig Dmax k S₀.card)
      (encConfig sig) encUnary := by
  have hm := poly_cfg_card sig
  unfold rawFOBound
  exact unary_add'
    (unary_add'
      (unary_mul' (unary_mul' (const 2) hm) (const (2 * maxBFLen sig k + 1)))
      (unary_mul' hm (const (2 * Dmax.size + 3))))
    (const 1)

/-- `rawFODepth` is computable in polynomial time (unary output). -/
theorem poly_rawFODepth (sig : TypedSignature) [Fintype sig.PredSym]
    [Fintype sig.FunSym] [LinearOrder (GroundFact sig)] (Dmax k : ℕ) :
    ComputableInPolyTime (fun S₀ : Configuration sig => rawFODepth sig Dmax k S₀.card)
      (encConfig sig) encUnary := by
  have hm := poly_cfg_card sig
  unfold rawFODepth
  exact unary_add'
    (unary_add'
      (unary_mul' hm (const (Dmax + 2).size))
      (unary_mul' hm (const (Fintype.card sig.PredSym).size)))
    (unary_mul' (unary_mul' hm (const k))
      (unary_add' (const (Fintype.card sig.FunSym))
        (unary_mul' (unary_mul' (const 2) hm) (const k))))

/-- Every valid `RawFODelta` has binary encoding length at most `rawFOBound sig Dmax k m`. -/
theorem length_encRawFODelta_le_rawFOBound {sig : TypedSignature} [Fintype sig.PredSym]
    [Fintype sig.FunSym] [LinearOrder (GroundFact sig)] {Dmax k m : ℕ} {W : RawFODelta}
    (hW : rawFOValid sig Dmax k m W = true) :
    (encRawFODelta W).length ≤ rawFOBound sig Dmax k m := by
  have hW' := (rawFOValid_iff sig).mp hW
  have hlen1 : W.1.length = m := hW'.1
  have hlen2 : W.2.length = m - 1 := hW'.2.1
  have hf_bd : ∀ f ∈ W.1, isBoundedFactRaw sig k f = true := hW'.2.2.1
  have hd_bd : ∀ d ∈ W.2, d.isNone = true ∨ d.getD 0 ≤ Dmax := hW'.2.2.2.2.1
  have hsum : ∀ {α : Type} (l : List α) (f : α → ℕ) (B : ℕ),
      (∀ x ∈ l, f x ≤ B) → (l.map f).sum ≤ l.length * B := by
    intro α l f B hB
    induction l with
    | nil => simp
    | cons a rest ih =>
        simp only [List.mem_cons, forall_eq_or_imp] at hB
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
        have := ih hB.2
        have := hB.1
        omega
  have hL1 : (encList encRawFOFact W.1).length ≤ m * (2 * maxBFLen sig k + 1) := by
    rw [length_encList, ← hlen1]
    refine hsum W.1 _ _ fun f hf => ?_
    have hle := length_encRawFOFact_le_maxBFLen (hf_bd f hf)
    omega
  have hL2 : (encList (encOption encNat) W.2).length ≤ m * (2 * Dmax.size + 3) := by
    rw [length_encList]
    have hsub := hsum W.2 (fun d => 2 * (encOption encNat d).length + 1)
      (2 * Dmax.size + 3) fun d hd => ?_
    · rw [hlen2] at hsub
      exact hsub.trans (Nat.mul_le_mul_right _ (Nat.sub_le m 1))
    · have hsz : (encOption encNat d).length ≤ Dmax.size + 1 := by
        cases d with
        | none => simp [encOption]
        | some v =>
            rcases hd_bd (some v) hd with h | h
            · simp at h
            · simp only [Option.getD_some] at h
              have hv : (encNat v).length ≤ Dmax.size := by
                simp only [encNat_apply]
                rw [Nat.size_eq_bits_len v]
                exact Nat.size_le_size h
              simp only [encOption_some, List.length_cons]
              omega
      omega
  change (encPair (encList encRawFOFact) (encList (encOption encNat)) W).length ≤
    rawFOBound sig Dmax k m
  rw [length_encPair]
  unfold rawFOBound
  have hmul : 2 * (encList encRawFOFact W.1).length ≤ 2 * (m * (2 * maxBFLen sig k + 1)) :=
    Nat.mul_le_mul_left 2 hL1
  rw [← Nat.mul_assoc] at hmul
  omega

/-- The empty dummy `RawFODelta` has binary encoding length at most `rawFOBound sig Dmax k m`. -/
theorem length_encRawFODelta_nil_le_rawFOBound (sig : TypedSignature) [Fintype sig.PredSym]
    [Fintype sig.FunSym] (Dmax k m : ℕ) :
    (encRawFODelta ([], [])).length ≤ rawFOBound sig Dmax k m := by
  change (encPair (encList encRawFOFact) (encList (encOption encNat)) ([], [])).length ≤
    rawFOBound sig Dmax k m
  rw [length_encPair]
  simp only [encList_nil, List.length_nil, rawFOBound]
  omega

/-- State-space cardinality bound via Lemma 1 (`card_validDeltaConfig_le`):
`numDeltaConfigs sig m k Dmax ≤ 2 ^ rawFODepth sig Dmax k m`. -/
theorem numDeltaConfigs_le_two_pow_rawFODepth (sig : TypedSignature) [Fintype sig.PredSym]
    [Fintype sig.FunSym] {Dmax k m : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    numDeltaConfigs sig m k Dmax ≤ 2 ^ rawFODepth sig Dmax k m := by
  have hcard := card_validDeltaConfig_le sig hm hk (Dmax := Dmax)
  have h1 : (Dmax + 2) ^ (m - 1) ≤ 2 ^ (m * (Dmax + 2).size) := by
    calc (Dmax + 2) ^ (m - 1)
        ≤ (2 ^ (Dmax + 2).size) ^ (m - 1) := Nat.pow_le_pow_left (Nat.lt_size_self _).le _
      _ = 2 ^ ((Dmax + 2).size * (m - 1)) := (pow_mul _ _ _).symm
      _ ≤ 2 ^ (m * (Dmax + 2).size) :=
          Nat.pow_le_pow_right (by omega)
            (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ (Nat.sub_le m 1))
  have h2 : (Fintype.card sig.PredSym) ^ m ≤ 2 ^ (m * (Fintype.card sig.PredSym).size) := by
    calc (Fintype.card sig.PredSym) ^ m
        ≤ (2 ^ (Fintype.card sig.PredSym).size) ^ m :=
          Nat.pow_le_pow_left (Nat.lt_size_self _).le _
      _ = 2 ^ (m * (Fintype.card sig.PredSym).size) := by rw [← pow_mul, Nat.mul_comm]
  have h3 : (Fintype.card sig.FunSym + 2 * m * k) ^ (m * k) ≤
      2 ^ ((m * k) * (Fintype.card sig.FunSym + 2 * m * k)) := by
    have hle : Fintype.card sig.FunSym + 2 * m * k ≤ 2 ^ (Fintype.card sig.FunSym + 2 * m * k) :=
      (Nat.lt_two_pow_self (n := Fintype.card sig.FunSym + 2 * m * k)).le
    calc (Fintype.card sig.FunSym + 2 * m * k) ^ (m * k)
        ≤ (2 ^ (Fintype.card sig.FunSym + 2 * m * k)) ^ (m * k) := Nat.pow_le_pow_left hle _
      _ = 2 ^ ((m * k) * (Fintype.card sig.FunSym + 2 * m * k)) := by
          rw [← pow_mul, Nat.mul_comm]
  calc numDeltaConfigs sig m k Dmax
      ≤ (Dmax + 2) ^ (m - 1) * (Fintype.card sig.PredSym) ^ m *
          (Fintype.card sig.FunSym + 2 * m * k) ^ (m * k) := hcard
    _ ≤ 2 ^ (m * (Dmax + 2).size) * 2 ^ (m * (Fintype.card sig.PredSym).size) *
          2 ^ ((m * k) * (Fintype.card sig.FunSym + 2 * m * k)) :=
        Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
    _ = 2 ^ rawFODepth sig Dmax k m := by
        rw [← Nat.pow_add, ← Nat.pow_add]
        rfl

/-- Every configuration has at least one fact (`Time@T`). -/
theorem cfg_card_pos (sig : TypedSignature) (S : Configuration sig) : 1 ≤ S.card :=
  @Configuration.card_pos sig S

/-- Any valid initial configuration satisfies `1 ≤ k` because `Time@T` has size `1`. -/
theorem isValidInitCfg_one_le_k {sig : TypedSignature} [Fintype sig.PredSym]
    [Fintype sig.FunSym] [LinearOrder (GroundFact sig)] {Dmax k : ℕ} {S₀ : Configuration sig}
    (hval : isValidInitCfg sig Dmax k S₀ = true) : 1 ≤ k := by
  have hsz := ((isValidInitCfg_iff sig).mp hval).2
  have h1 := hsz ⟨GroundFact.time sig, S₀.globalTime⟩
    ((S₀.mem_toMultiset_iff _).mpr (Or.inl rfl))
  simpa using h1

end FOEncodingBounds

end Papers.arxiv_1606_07886
