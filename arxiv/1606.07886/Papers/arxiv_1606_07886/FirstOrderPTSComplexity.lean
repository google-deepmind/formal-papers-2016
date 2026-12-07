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
public import Papers.arxiv_1606_07886.FirstOrderPTSEncoding
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-!
# Unconditional Complexity Upper Bounds for General First-Order Progressive Timed Systems

This module discharges Theorems 1–4 of Kanovich et al. (`arXiv:1606.07886`, Section 5,
`main.tex:708-771`) **unconditionally** (with zero oracle assumptions) on MultiTape Turing machines
for arbitrary finite first-order signatures `sig`, arbitrary fact-size bounds `k`, arbitrary
numeric bounds `Dmax`, and arbitrary finite lists of progressive instantaneous rules and critical
patterns (with arbitrary predicate/function arities, arbitrary rule precondition/postcondition
lengths, and arbitrary critical pattern lengths), taking initial configurations `S₀` as input:

* **Theorem 1 (`main.tex:708-711`, `FirstOrderPTSRealizability_mem_PSPACE`)**: realizability of
  general first-order PTSs lies in `PSPACE`.
* **Theorem 2 (`main.tex:722-725`, `FirstOrderPTSSurvivability_mem_PSPACE`)**: survivability of
  general first-order PTSs lies in `PSPACE`.
* **Theorem 3 (`main.tex:748-751`, `FirstOrderBoundedPTSRealizability_mem_NP` &
  `FirstOrderUniformBoundedPTSRealizability_mem_NP`)**: `n`-time-bounded realizability lies in
  `NP`.
* **Theorem 4 (`main.tex:768-771`, `FirstOrderBoundedPTSSurvivability_mem_Delta2P` &
  `FirstOrderUniformBoundedPTSSurvivability_mem_Delta2P`)**: `n`-time-bounded survivability lies
  in `Δ₂ᵖ = P^{NP}`.
-/

public section

namespace Papers.arxiv_1606_07886

open Cslib.Complexity Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-! ### General First-Order Verification Languages -/

section FOLanguages

/-- **General First-Order PTS Realizability** (Definition 6 / Theorem 1,
`main.tex:578-590, 708-711`): valid future-bounded and fact-size-bounded initial configurations
`S₀` admitting an infinite compliant lazy trace in which global time tends to infinity. -/
@[expose] def FirstOrderPTSRealizability {sig : TypedSignature}
    (A : TimedMSR sig) (CS : CriticalSpec sig) (Dmax k : ℕ) : Set (Configuration sig) :=
  { S₀ | S₀.FutureBounded Dmax ∧ S₀.FactSizeBounded k ∧ Realizable A CS S₀ }

theorem mem_FirstOrderPTSRealizability_iff {sig : TypedSignature}
    {A : TimedMSR sig} {CS : CriticalSpec sig} {Dmax k : ℕ} {S₀ : Configuration sig} :
    S₀ ∈ FirstOrderPTSRealizability A CS Dmax k ↔
      S₀.FutureBounded Dmax ∧ S₀.FactSizeBounded k ∧ Realizable A CS S₀ :=
  Iff.rfl

/-- **General First-Order PTS Survivability** (Definition 7 / Theorem 2,
`main.tex:601-612, 722-725`): valid future-bounded and fact-size-bounded initial configurations
`S₀` for which `A` is realizable and every infinite lazy trace is compliant and has time tending
to infinity. -/
@[expose] def FirstOrderPTSSurvivability {sig : TypedSignature}
    (A : TimedMSR sig) (CS : CriticalSpec sig) (Dmax k : ℕ) : Set (Configuration sig) :=
  { S₀ | S₀.FutureBounded Dmax ∧ S₀.FactSizeBounded k ∧ Survivable A CS S₀ }

theorem mem_FirstOrderPTSSurvivability_iff {sig : TypedSignature}
    {A : TimedMSR sig} {CS : CriticalSpec sig} {Dmax k : ℕ} {S₀ : Configuration sig} :
    S₀ ∈ FirstOrderPTSSurvivability A CS Dmax k ↔
      S₀.FutureBounded Dmax ∧ S₀.FactSizeBounded k ∧ Survivable A CS S₀ :=
  Iff.rfl

/-- **Fixed-`n` General First-Order Time-Bounded PTS Realizability** (Definition 6 / Theorem 3,
`main.tex:578-590, 748-751`). -/
@[expose] def FirstOrderBoundedPTSRealizability {sig : TypedSignature} (n : ℕ)
    (A : TimedMSR sig) (CS : CriticalSpec sig) (Dmax k : ℕ) : Set (Configuration sig) :=
  { S₀ | S₀.FutureBounded Dmax ∧ S₀.FactSizeBounded k ∧ TimeBoundedRealizable n A CS S₀ }

theorem mem_FirstOrderBoundedPTSRealizability_iff {sig : TypedSignature} {n : ℕ}
    {A : TimedMSR sig} {CS : CriticalSpec sig} {Dmax k : ℕ} {S₀ : Configuration sig} :
    S₀ ∈ FirstOrderBoundedPTSRealizability n A CS Dmax k ↔
      S₀.FutureBounded Dmax ∧ S₀.FactSizeBounded k ∧ TimeBoundedRealizable n A CS S₀ :=
  Iff.rfl

/-- **Fixed-`n` General First-Order Time-Bounded PTS Survivability** (Definition 7 / Theorem 4,
`main.tex:601-612, 768-771`). -/
@[expose] def FirstOrderBoundedPTSSurvivability {sig : TypedSignature} (n : ℕ)
    (A : TimedMSR sig) (CS : CriticalSpec sig) (Dmax k : ℕ) : Set (Configuration sig) :=
  { S₀ | S₀.FutureBounded Dmax ∧ S₀.FactSizeBounded k ∧ TimeBoundedSurvivable n A CS S₀ }

theorem mem_FirstOrderBoundedPTSSurvivability_iff {sig : TypedSignature} {n : ℕ}
    {A : TimedMSR sig} {CS : CriticalSpec sig} {Dmax k : ℕ} {S₀ : Configuration sig} :
    S₀ ∈ FirstOrderBoundedPTSSurvivability n A CS Dmax k ↔
      S₀.FutureBounded Dmax ∧ S₀.FactSizeBounded k ∧ TimeBoundedSurvivable n A CS S₀ :=
  Iff.rfl

/-- **Uniform General First-Order Time-Bounded PTS Realizability** (Definition 6 / Theorem 3,
`main.tex:578-590, 748-751`, with `n` in unary). -/
@[expose] def FirstOrderUniformBoundedPTSRealizability {sig : TypedSignature}
    (A : TimedMSR sig) (CS : CriticalSpec sig) (Dmax k : ℕ) : Set (Configuration sig × ℕ) :=
  { p | p.1.FutureBounded Dmax ∧ p.1.FactSizeBounded k ∧ TimeBoundedRealizable p.2 A CS p.1 }

theorem mem_FirstOrderUniformBoundedPTSRealizability_iff {sig : TypedSignature}
    {A : TimedMSR sig} {CS : CriticalSpec sig} {Dmax k : ℕ} {p : Configuration sig × ℕ} :
    p ∈ FirstOrderUniformBoundedPTSRealizability A CS Dmax k ↔
      p.1.FutureBounded Dmax ∧ p.1.FactSizeBounded k ∧ TimeBoundedRealizable p.2 A CS p.1 :=
  Iff.rfl

/-- **Uniform General First-Order Time-Bounded PTS Survivability** (Definition 7 / Theorem 4,
`main.tex:601-612, 768-771`, with `n` in unary). -/
@[expose] def FirstOrderUniformBoundedPTSSurvivability {sig : TypedSignature}
    (A : TimedMSR sig) (CS : CriticalSpec sig) (Dmax k : ℕ) : Set (Configuration sig × ℕ) :=
  { p | p.1.FutureBounded Dmax ∧ p.1.FactSizeBounded k ∧ TimeBoundedSurvivable p.2 A CS p.1 }

theorem mem_FirstOrderUniformBoundedPTSSurvivability_iff {sig : TypedSignature}
    {A : TimedMSR sig} {CS : CriticalSpec sig} {Dmax k : ℕ} {p : Configuration sig × ℕ} :
    p ∈ FirstOrderUniformBoundedPTSSurvivability A CS Dmax k ↔
      p.1.FutureBounded Dmax ∧ p.1.FactSizeBounded k ∧ TimeBoundedSurvivable p.2 A CS p.1 :=
  Iff.rfl

end FOLanguages

/-! ### Shared Bridges Between `ValidDeltaConfig` and `RawFODelta` -/

section FOComplexityEngine

private theorem factSizeBounded_of_toDeltaConfig {sig : TypedSignature}
    [LinearOrder (GroundFact sig)] {Dmax k : ℕ} {S : Configuration sig}
    (h : ∀ F ∈ (toDeltaConfig Dmax S).facts, GroundFact.WellTyped sig F ∧ F.size ≤ k) :
    S.FactSizeBounded k := by
  intro tf htf
  have hmem : tf ∈ sortedFacts S := by
    rw [← Multiset.mem_coe, sortedFacts_coe]; exact htf
  exact (h tf.fact (List.mem_map.mpr ⟨tf, hmem, rfl⟩)).2

private theorem toDeltaConfig_facts_length {sig : TypedSignature}
    [LinearOrder (GroundFact sig)] (Dmax : ℕ) (S : Configuration sig) :
    (toDeltaConfig Dmax S).facts.length = S.card := by
  rw [toDeltaConfig_facts, List.length_map, sortedFacts_length]

private theorem lazyStep_factSizeBounded_trace {sig : TypedSignature} {A : TimedMSR sig}
    {k : ℕ} (hsz_inv : ∀ S S', S.FactSizeBounded k → A.LazyStep S S' → S'.FactSizeBounded k)
    {S₀ : Configuration sig} (hsz₀ : S₀.FactSizeBounded k) {L : ℕ}
    (P : FiniteTrace A S₀ L) (hPlazy : P.IsLazy) :
    ∀ i : Fin (L + 1), (P.cfg i).FactSizeBounded k := by
  intro ⟨i, hi⟩
  induction i with
  | zero => simpa [P.start_eq] using hsz₀
  | succ i ih =>
      have ih' := ih (by omega)
      exact hsz_inv (P.cfg ⟨i, by omega⟩) (P.cfg ⟨i + 1, hi⟩) ih' (hPlazy ⟨i, by omega⟩)

private theorem rawFOValid_of_deltaLazyStep {sig : TypedSignature} [Fintype sig.PredSym]
    [Fintype sig.FunSym] [LinearOrder (GroundFact sig)] {Dmax k m : ℕ}
    {A : TimedMSR sig} (hbal : A.IsBalanced) (hA : A.OffsetsBounded Dmax)
    (hsz_inv : ∀ S S', S.FactSizeBounded k → A.LazyStep S S' → S'.FactSizeBounded k)
    {W₁ W₂ : DeltaConfig sig Dmax}
    (hval₁ : W₁.facts.length = m ∧ ∀ F ∈ W₁.facts, GroundFact.WellTyped sig F ∧ F.size ≤ k)
    (hstep : DeltaLazyStep A Dmax W₁ W₂) :
    rawFOValid sig Dmax k m (toRawFODelta sig W₂) = true := by
  rcases hstep with ⟨_, S₁, S₂, hfb₁, hW₁, hW₂, hlazy, -⟩
  have hlen₁ : (toDeltaConfig Dmax S₁).facts.length = m := by rw [hW₁]; exact hval₁.1
  have hcard₁ : S₁.card = m := (toDeltaConfig_facts_length Dmax S₁).symm.trans hlen₁
  have hcard₂ : S₂.card = m := (balanced_step_card hbal hlazy.toStep).trans hcard₁
  have hsz₁ : S₁.FactSizeBounded k :=
    factSizeBounded_of_toDeltaConfig (fun F hF => hval₁.2 F (hW₁ ▸ hF))
  have hsz₂ : S₂.FactSizeBounded k := hsz_inv S₁ S₂ hsz₁ hlazy
  have hfb₂ : S₂.FutureBounded Dmax := hlazy.toStep.futureBounded hA hfb₁
  rw [← hW₂]
  exact rawFOValid_toRawFODelta sig S₂ hfb₂ hsz₂ hcard₂

private theorem ofRawFODelta_validDelta {sig : TypedSignature} [Fintype sig.PredSym]
    [Fintype sig.FunSym] [LinearOrder (GroundFact sig)] {Dmax k m : ℕ}
    {W : RawFODelta} (hW : rawFOValid sig Dmax k m W = true) :
    (ofRawFODelta sig W hW).facts.length = m ∧
    ∀ F ∈ (ofRawFODelta sig W hW).facts, GroundFact.WellTyped sig F ∧ F.size ≤ k := by
  have hprops := realizeFODelta_props sig W hW
  have htd := toDeltaConfig_valid (realizeFODelta_factSizeBounded sig W hW) (Dmax := Dmax)
  rw [hprops.2.2.1, hprops.2.1] at htd
  exact htd

private theorem ofRawFODelta_eq_of_rawEq {sig : TypedSignature} [Fintype sig.PredSym]
    [Fintype sig.FunSym] [LinearOrder (GroundFact sig)] {Dmax k m : ℕ}
    {W₁ : RawFODelta} (hW₁ : rawFOValid sig Dmax k m W₁ = true)
    {D : DeltaConfig sig Dmax}
    (hsz : ∀ F ∈ D.facts, GroundFact.WellTyped sig F ∧ F.size ≤ k)
    (heq : toRawFODelta sig D = W₁) :
    ofRawFODelta sig W₁ hW₁ = D := by
  have hD : rawFOValid sig Dmax k m (toRawFODelta sig D) = true := heq.symm ▸ hW₁
  have h1 : ofRawFODelta sig W₁ hW₁ = ofRawFODelta sig (toRawFODelta sig D) hD := by
    congr 1; exact heq.symm
  rw [h1, ofRawFODelta_toRawFODelta sig hsz hD]

private noncomputable def initFG (sig : TypedSignature) [Fintype sig.PredSym]
    [Fintype sig.FunSym] [LinearOrder (GroundFact sig)] (Dmax k : ℕ)
    (S₀ : Configuration sig) : RawFODelta :=
  if isValidInitCfg sig Dmax k S₀ then rawFOInit sig Dmax k S₀ else ([], [])

private noncomputable def validFG (sig : TypedSignature) [Fintype sig.PredSym]
    [Fintype sig.FunSym] [LinearOrder (GroundFact sig)] (Dmax k : ℕ)
    (S₀ : Configuration sig) (W : RawFODelta) : Bool :=
  if isValidInitCfg sig Dmax k S₀ then rawFOValid sig Dmax k S₀.card W
  else decide (W = ([], []))

private noncomputable def badFG (sig : TypedSignature) [Fintype sig.PredSym]
    [Fintype sig.FunSym] [LinearOrder (GroundFact sig)] (Dmax k : ℕ)
    (critPats : List (CriticalPattern sig)) (S₀ : Configuration sig) (W : RawFODelta) : Bool :=
  if isValidInitCfg sig Dmax k S₀ then rawFOCritical sig Dmax k critPats W else true

private noncomputable def badEndFG (sig : TypedSignature) [Fintype sig.PredSym]
    [Fintype sig.FunSym] [LinearOrder (GroundFact sig)] (Dmax k : ℕ)
    (critPats : List (CriticalPattern sig)) (S₀ : Configuration sig) (W : RawFODelta) : Bool :=
  if isValidInitCfg sig Dmax k S₀ then rawFOCritical sig Dmax k critPats W else false

private noncomputable def stepWithFG (sig : TypedSignature) [Fintype sig.PredSym]
    [Fintype sig.FunSym] [LinearOrder (GroundFact sig)] (Dmax k : ℕ)
    (rules : List (InstantaneousRule sig)) (S₀ : Configuration sig) (b : Bool)
    (W₁ W₂ : RawFODelta) : Bool :=
  if isValidInitCfg sig Dmax k S₀ then rawFOLazyStepWith sig Dmax k rules b W₁ W₂ else false

private noncomputable def stepFG (sig : TypedSignature) [Fintype sig.PredSym]
    [Fintype sig.FunSym] [LinearOrder (GroundFact sig)] (Dmax k : ℕ)
    (rules : List (InstantaneousRule sig)) (S₀ : Configuration sig)
    (W₁ W₂ : RawFODelta) : Bool :=
  if isValidInitCfg sig Dmax k S₀ then rawFOLazyStep sig Dmax k rules W₁ W₂ else false

private theorem poly_initFG (sig : TypedSignature) [Fintype sig.PredSym]
    [Fintype sig.FunSym] [LinearOrder (GroundFact sig)] (Dmax k : ℕ) :
    ComputableInPolyTime (initFG sig Dmax k) (encConfig sig) encRawFODelta := by
  unfold initFG
  exact (poly_isValidInitCfg sig Dmax k).ite (poly_rawFOInit sig Dmax k) (const ([], []))

private theorem poly_validFG (sig : TypedSignature) [Fintype sig.PredSym]
    [Fintype sig.FunSym] [LinearOrder (GroundFact sig)] (Dmax k : ℕ) :
    ComputableInPolyTime
      (fun p : Configuration sig × RawFODelta => validFG sig Dmax k p.1 p.2)
      (encPair (encConfig sig) encRawFODelta) encBool := by
  unfold validFG
  exact ((poly_isValidInitCfg sig Dmax k).comp (fst _ _)).ite
    (poly_rawFOValid sig Dmax k) (decide_eq' (snd _ _) (const ([], [])))

private theorem poly_badFG (sig : TypedSignature) [Fintype sig.PredSym]
    [Fintype sig.FunSym] [LinearOrder (GroundFact sig)] (Dmax k : ℕ)
    (critPats : List (CriticalPattern sig)) :
    ComputableInPolyTime
      (fun p : Configuration sig × RawFODelta => badFG sig Dmax k critPats p.1 p.2)
      (encPair (encConfig sig) encRawFODelta) encBool := by
  unfold badFG
  exact ((poly_isValidInitCfg sig Dmax k).comp (fst _ _)).ite
    ((poly_rawFOCritical sig Dmax k critPats).comp (snd _ _)) (const true)

private theorem poly_badEndFG (sig : TypedSignature) [Fintype sig.PredSym]
    [Fintype sig.FunSym] [LinearOrder (GroundFact sig)] (Dmax k : ℕ)
    (critPats : List (CriticalPattern sig)) :
    ComputableInPolyTime
      (fun p : Configuration sig × RawFODelta => badEndFG sig Dmax k critPats p.1 p.2)
      (encPair (encConfig sig) encRawFODelta) encBool := by
  unfold badEndFG
  exact ((poly_isValidInitCfg sig Dmax k).comp (fst _ _)).ite
    ((poly_rawFOCritical sig Dmax k critPats).comp (snd _ _)) (const false)

private theorem poly_stepWithFG (sig : TypedSignature) [Fintype sig.PredSym]
    [Fintype sig.FunSym] [LinearOrder (GroundFact sig)] (Dmax k : ℕ)
    (rules : List (InstantaneousRule sig)) :
    ComputableInPolyTime
      (fun p : Configuration sig × Bool × RawFODelta × RawFODelta =>
        stepWithFG sig Dmax k rules p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encPair (encConfig sig)
        (encPair encBool (encPair encRawFODelta encRawFODelta))) encBool := by
  unfold stepWithFG
  exact ((poly_isValidInitCfg sig Dmax k).comp (fst _ _)).ite
    ((poly_rawFOLazyStepWith sig Dmax k rules).comp (snd _ _)) (const false)

private theorem poly_stepFG (sig : TypedSignature) [Fintype sig.PredSym]
    [Fintype sig.FunSym] [LinearOrder (GroundFact sig)] (Dmax k : ℕ)
    (rules : List (InstantaneousRule sig)) :
    ComputableInPolyTime
      (fun p : Configuration sig × RawFODelta × RawFODelta =>
        stepFG sig Dmax k rules p.1 p.2.1 p.2.2)
      (encPair (encConfig sig) (encPair encRawFODelta encRawFODelta)) encBool := by
  unfold stepFG
  exact ((poly_isValidInitCfg sig Dmax k).comp (fst _ _)).ite
    ((poly_rawFOLazyStep sig Dmax k rules).comp (snd _ _)) (const false)

private theorem validFG_initFG {sig : TypedSignature} [Fintype sig.PredSym]
    [Fintype sig.FunSym] [LinearOrder (GroundFact sig)] (Dmax k : ℕ) (S₀ : Configuration sig) :
    validFG sig Dmax k S₀ (initFG sig Dmax k S₀) = true := by
  unfold validFG initFG
  cases hval : isValidInitCfg sig Dmax k S₀
  · simp
  · simp only [↓reduceIte]
    obtain ⟨hfb, hsz⟩ := (isValidInitCfg_iff sig).mp hval
    rw [rawFOInit_eq_toRawFODelta sig hsz]
    exact rawFOValid_toRawFODelta sig S₀ hfb hsz rfl

private theorem validFG_len {sig : TypedSignature} [Fintype sig.PredSym]
    [Fintype sig.FunSym] [LinearOrder (GroundFact sig)] (Dmax k : ℕ)
    (S₀ : Configuration sig) (W : RawFODelta) (hW : validFG sig Dmax k S₀ W = true) :
    (encRawFODelta W).length ≤ rawFOBound sig Dmax k S₀.card := by
  unfold validFG at hW
  cases hval : isValidInitCfg sig Dmax k S₀
  · simp only [hval, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hW
    rw [hW]
    exact length_encRawFODelta_nil_le_rawFOBound sig Dmax k S₀.card
  · simp only [hval, ↓reduceIte] at hW
    exact length_encRawFODelta_le_rawFOBound hW

private theorem initFG_len {sig : TypedSignature} [Fintype sig.PredSym]
    [Fintype sig.FunSym] [LinearOrder (GroundFact sig)] (Dmax k : ℕ) (S₀ : Configuration sig) :
    (encRawFODelta (initFG sig Dmax k S₀)).length ≤ rawFOBound sig Dmax k S₀.card :=
  validFG_len Dmax k S₀ (initFG sig Dmax k S₀) (validFG_initFG Dmax k S₀)

private theorem rawFOTrace_iff_concrete {sig : TypedSignature} [Fintype sig.PredSym]
    [Fintype sig.FunSym] [LinearOrder (GroundFact sig)] {Dmax k : ℕ}
    {A : TimedMSR sig} {CS : CriticalSpec sig}
    {rules : List (InstantaneousRule sig)} {critPats : List (CriticalPattern sig)}
    (hprog : A.IsProgressive) (hA : A.OffsetsBounded Dmax) (hCS : CS.OffsetsBounded Dmax)
    (hsz_inv : ∀ S S', S.FactSizeBounded k → A.LazyStep S S' → S'.FactSizeBounded k)
    (hA_list : ∀ r, r ∈ A.rules ↔ r ∈ rules) (hCS_list : ∀ cp, cp ∈ CS.patterns ↔ cp ∈ critPats)
    {S₀ : Configuration sig} (hval : isValidInitCfg sig Dmax k S₀ = true)
    {badFn : Configuration sig → RawFODelta → Bool}
    (hbad_eq : ∀ W, badFn S₀ W = rawFOCritical sig Dmax k critPats W)
    {maxLen targetTicks : ℕ} {exactTicks wantBadEnd : Bool} :
    (∃ (L : ℕ) (P : FiniteTrace A S₀ L),
        L ≤ maxLen ∧ P.IsLazy ∧
        (if exactTicks then P.tickCount = targetTicks else P.tickCount ≤ targetTicks) ∧
        (if wantBadEnd then CS.IsCritical (P.cfg (Fin.last L)) else P.IsCompliant CS)) ↔
      ∃ steps : List (RawFODelta × Bool),
        checkTraceSteps (initFG sig Dmax k) (validFG sig Dmax k)
          (stepWithFG sig Dmax k rules) badFn
          (fun _ => maxLen) (fun _ => targetTicks) exactTicks wantBadEnd (S₀, steps) = true := by
  obtain ⟨hfb0, hsz0⟩ := (isValidInitCfg_iff sig).mp hval
  let W₀ := toDeltaConfig Dmax S₀
  have hinit_eq : initFG sig Dmax k S₀ = toRawFODelta sig W₀ := by
    simp [initFG, hval, rawFOInit_eq_toRawFODelta sig hsz0, W₀]
  constructor
  · rintro ⟨L, P, hL, hPlazy, hticks, hcond⟩
    let steps : List (RawFODelta × Bool) :=
      (List.finRange L).map fun i =>
        (toRawFODelta sig (toDeltaConfig Dmax (P.cfg i.succ)),
         decide ((P.cfg i.castSucc).globalTime < (P.cfg i.succ).globalTime))
    refine ⟨steps, checkTraceSteps_eq_true_iff.mpr ?_⟩
    have hPraw : ∀ i : Fin (L + 1),
        rawFOValid sig Dmax k S₀.card (toRawFODelta sig (toDeltaConfig Dmax (P.cfg i))) = true :=
      fun i =>
        rawFOValid_toRawFODelta sig (P.cfg i) (P.futureBounded hA hfb0 i)
          (lazyStep_factSizeBounded_trace hsz_inv hsz0 P hPlazy i)
          (balanced_finiteTrace_card hprog.1 P i)
    have hPsz : ∀ (i : Fin (L + 1)) (F : GroundFact sig),
        F ∈ (toDeltaConfig Dmax (P.cfg i)).facts → GroundFact.WellTyped sig F ∧ F.size ≤ k :=
      fun i F hF =>
        (toDeltaConfig_valid (lazyStep_factSizeBounded_trace hsz_inv hsz0 P hPlazy i)).2 F hF
    have hstates_get : ∀ (i : ℕ) (hi : i < L + 1),
        (initFG sig Dmax k S₀ :: steps.map Prod.fst)[i]'(by simp [steps]; omega) =
          toRawFODelta sig (toDeltaConfig Dmax (P.cfg ⟨i, hi⟩)) := by
      intro i hi
      cases i with
      | zero => simp [hinit_eq, W₀, P.start_eq]
      | succ i => simp [steps]
    have hcount : steps.countP Prod.snd = P.tickCount := by
      rw [FiniteTrace.tickCount_eq_card_filter, List.countP_eq_length_filter]
      simp only [steps, List.filter_map, List.length_map]; rfl
    refine ⟨by simpa [steps] using hL, by simpa [hcount] using hticks,
      validFG_initFG Dmax k S₀, ?_, ?_⟩
    · intro i hi
      have hiL : i < L := by simpa [steps] using hi
      have hprev := hstates_get i (by omega)
      simp only [hprev, steps, List.getElem_map, List.getElem_finRange, Fin.cast_mk,
        Fin.castSucc_mk, Fin.succ_mk]
      have hvi := hPraw ⟨i, by omega⟩
      have hvi1 := hPraw ⟨i + 1, by omega⟩
      refine ⟨by simp [validFG, hval, hvi1], ?_⟩
      simp only [stepWithFG, hval, ↓reduceIte]
      rw [rawFOLazyStepWith_iff sig hA hsz_inv hA_list hvi hvi1,
        ofRawFODelta_toRawFODelta sig (hPsz ⟨i, by omega⟩) hvi,
        ofRawFODelta_toRawFODelta sig (hPsz ⟨i + 1, by omega⟩) hvi1]
      exact ⟨P.cfg ⟨i, by omega⟩, P.cfg ⟨i + 1, by omega⟩,
        P.futureBounded hA hfb0 ⟨i, by omega⟩, rfl, rfl, hPlazy ⟨i, hiL⟩, decide_eq_true_iff⟩
    · cases wantBadEnd
      · simp only [Bool.false_eq_true, ↓reduceIte] at hcond ⊢
        intro v hv
        obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hv
        have hidx' : idx < L + 1 := by simp [steps] at hidx; omega
        rw [hstates_get idx hidx', hbad_eq]
        cases hc : rawFOCritical sig Dmax k critPats
            (toRawFODelta sig (toDeltaConfig Dmax (P.cfg ⟨idx, hidx'⟩)))
        · rfl
        · exfalso
          have hdc := (rawFOCritical_iff sig hCS hCS_list (hPraw ⟨idx, hidx'⟩)).mp hc
          rw [ofRawFODelta_toRawFODelta sig (hPsz ⟨idx, hidx'⟩) (hPraw ⟨idx, hidx'⟩)] at hdc
          exact hcond ⟨idx, hidx'⟩
            ((deltaCritical_toDeltaConfig_iff hCS (P.futureBounded hA hfb0 ⟨idx, hidx'⟩)).mp hdc)
      · simp only [↓reduceIte] at hcond ⊢
        have hlast_eq : (initFG sig Dmax k S₀ :: steps.map Prod.fst)[steps.length]'(by simp) =
            toRawFODelta sig (toDeltaConfig Dmax (P.cfg (Fin.last L))) := by
          simpa [steps, Fin.last] using hstates_get L (Nat.lt_succ_self L)
        rw [hlast_eq, hbad_eq, rawFOCritical_iff sig hCS hCS_list (hPraw (Fin.last L)),
          ofRawFODelta_toRawFODelta sig (hPsz (Fin.last L)) (hPraw (Fin.last L)),
          deltaCritical_toDeltaConfig_iff hCS (P.futureBounded hA hfb0 (Fin.last L))]
        exact hcond
  · rintro ⟨steps, hcheck⟩
    have hok := checkTraceSteps_eq_true_iff.mp hcheck
    let L := steps.length
    let states := initFG sig Dmax k S₀ :: steps.map Prod.fst
    have hstates_len : states.length = L + 1 := by simp [states, L]
    have hraw_st : ∀ (i : ℕ) (hi : i < L + 1),
        rawFOValid sig Dmax k S₀.card (states[i]'(by omega)) = true := by
      intro i hi
      cases i with
      | zero => simpa [states, validFG, hval] using hok.2.2.1
      | succ i =>
          have hi' : i < steps.length := by omega
          have h := (hok.2.2.2.1 i hi').1
          simpa [states, validFG, hval, List.getElem_cons_succ, List.getElem_map] using h
    have hlift : ∀ (n : ℕ) (hn : n ≤ L),
        ∃ P : FiniteTrace A S₀ n, P.IsLazy ∧
          (∀ i : Fin (n + 1),
            toRawFODelta sig (toDeltaConfig Dmax (P.cfg i)) = states[i.val]'(by omega)) ∧
          (∀ i : Fin n,
            (steps[i.val]'(by omega)).2 = true ↔
              (P.cfg i.castSucc).globalTime < (P.cfg i.succ).globalTime) := by
      intro n
      induction n with
      | zero =>
          intro _
          refine ⟨⟨fun _ => S₀, rfl, fun i => Fin.elim0 i⟩,
            fun i => Fin.elim0 i, fun i => ?_, fun i => Fin.elim0 i⟩
          rw [Fin.eq_zero i]; simp [states, hinit_eq, W₀]
      | succ n ih =>
          intro hn
          obtain ⟨P, hPlazy, hPeq, hPtick⟩ := ih (by omega)
          have hfb_last := P.futureBounded hA hfb0 (Fin.last n)
          have hsz_last := lazyStep_factSizeBounded_trace hsz_inv hsz0 P hPlazy (Fin.last n)
          have hst_n := hok.2.2.2.1 n (by omega)
          have hvn := hraw_st n (by omega)
          have hvnext : rawFOValid sig Dmax k S₀.card (steps[n]'(by omega)).1 = true := by
            simpa [validFG, hval] using hst_n.1
          have hstep_raw : rawFOLazyStepWith sig Dmax k rules (steps[n]'(by omega)).2
              (states[n]'(by omega)) (steps[n]'(by omega)).1 = true := by
            simpa [stepWithFG, hval] using hst_n.2
          have hstep_d := (rawFOLazyStepWith_iff sig hA hsz_inv hA_list hvn hvnext).mp hstep_raw
          rw [ofRawFODelta_eq_of_rawEq hvn (toDeltaConfig_valid hsz_last).2 (hPeq (Fin.last n))]
            at hstep_d
          obtain ⟨S_next, -, hS_next_eq, hstep_next, htick_next⟩ :=
            deltaLazyStepWith_lift hA hfb_last hstep_d
          let cfgs : Fin (n + 2) → Configuration sig := fun i =>
            if h : i.val ≤ n then P.cfg ⟨i.val, Nat.lt_succ_of_le h⟩ else S_next
          have hcfgs_lazy : ∀ i : Fin (n + 1), A.LazyStep (cfgs i.castSucc) (cfgs i.succ) := by
            intro i
            by_cases hi : i.val < n
            · simp only [cfgs, Fin.val_castSucc, Fin.val_succ,
                dite_eq_left (by omega : i.val ≤ n), dite_eq_left (by omega : i.val + 1 ≤ n)]
              exact hPlazy ⟨i.val, hi⟩
            · have heq : i.val = n := by omega
              simp only [cfgs, Fin.val_castSucc, Fin.val_succ,
                dite_eq_left (by omega : i.val ≤ n), dite_eq_right (by omega : ¬ (i.val + 1 ≤ n))]
              have hidx : (⟨i.val, Nat.lt_succ_of_le (by omega)⟩ : Fin (n + 1)) = Fin.last n :=
                Fin.ext heq
              rw [hidx]; exact hstep_next
          refine ⟨⟨cfgs, by simp [cfgs, P.start_eq], fun i => (hcfgs_lazy i).toStep⟩,
            hcfgs_lazy, fun i => ?_, fun i => ?_⟩
          · by_cases hi : i.val ≤ n
            · simp only [cfgs, dite_eq_left hi]; exact hPeq ⟨i.val, Nat.lt_succ_of_le hi⟩
            · have heq : i.val = n + 1 := by omega
              simp only [cfgs, dite_eq_right hi, hS_next_eq, toRawFODelta_ofRawFODelta]
              simp only [states, heq, List.getElem_cons_succ, List.getElem_map]
          · by_cases hi : i.val < n
            · simp only [cfgs, Fin.val_castSucc, Fin.val_succ,
                dite_eq_left (by omega : i.val ≤ n), dite_eq_left (by omega : i.val + 1 ≤ n)]
              exact hPtick ⟨i.val, hi⟩
            · have heq : i.val = n := by omega
              simp only [cfgs, Fin.val_castSucc, Fin.val_succ,
                dite_eq_left (by omega : i.val ≤ n), dite_eq_right (by omega : ¬ (i.val + 1 ≤ n))]
              have hidx : (⟨i.val, Nat.lt_succ_of_le (by omega)⟩ : Fin (n + 1)) = Fin.last n :=
                Fin.ext heq
              rw [hidx]; simpa [heq] using htick_next
    obtain ⟨P, hPlazy, hPeq, hPtick⟩ := hlift L le_rfl
    have hcount : P.tickCount = steps.countP Prod.snd := by
      rw [FiniteTrace.tickCount_eq_card_filter, List.countP_eq_length_filter]
      have h1 : steps = (List.finRange L).map fun i => steps[i.val] := by
        apply List.ext_getElem (by simp [L]); intro k _ _; simp
      conv_rhs => rw [h1, List.filter_map, List.length_map]
      congr 1
      refine List.filter_congr fun i _ => ?_
      change decide ((P.cfg i.castSucc).globalTime < (P.cfg i.succ).globalTime) = (steps[i.val]).2
      rw [Bool.eq_iff_iff, decide_eq_true_iff]
      exact (hPtick i).symm
    refine ⟨L, P, hok.1, hPlazy, by simpa [hcount] using hok.2.1, ?_⟩
    have hcond := hok.2.2.2.2
    cases wantBadEnd
    · simp only [Bool.false_eq_true, ↓reduceIte] at hcond ⊢
      intro i hcrit
      have hi_lt : i.val < states.length := by rw [hstates_len]; exact i.isLt
      have hvi : rawFOValid sig Dmax k S₀.card (states[i.val]'hi_lt) = true := hraw_st i.val i.isLt
      have hsz_i := lazyStep_factSizeBounded_trace hsz_inv hsz0 P hPlazy i
      have hdc := (deltaCritical_toDeltaConfig_iff hCS (P.futureBounded hA hfb0 i)).mpr hcrit
      have htrue : rawFOCritical sig Dmax k critPats (states[i.val]'hi_lt) = true := by
        rw [rawFOCritical_iff sig hCS hCS_list hvi,
          ofRawFODelta_eq_of_rawEq hvi (toDeltaConfig_valid hsz_i).2 (hPeq i)]
        exact hdc
      have hfalse := hcond _ (List.getElem_mem hi_lt)
      rw [hbad_eq, htrue] at hfalse
      simp at hfalse
    · simp only [↓reduceIte] at hcond ⊢
      have hL_lt : L < states.length := by rw [hstates_len]; omega
      have hvL : rawFOValid sig Dmax k S₀.card (states[L]'hL_lt) = true :=
        hraw_st L (Nat.lt_succ_self L)
      have hsz_L := lazyStep_factSizeBounded_trace hsz_inv hsz0 P hPlazy (Fin.last L)
      have htrue : rawFOCritical sig Dmax k critPats (states[L]'hL_lt) = true := by
        simpa [states, L, hbad_eq] using hcond
      have hdc := (rawFOCritical_iff sig hCS hCS_list hvL).mp htrue
      rw [ofRawFODelta_eq_of_rawEq hvL (toDeltaConfig_valid hsz_L).2 (hPeq (Fin.last L))] at hdc
      exact (deltaCritical_toDeltaConfig_iff hCS (P.futureBounded hA hfb0 (Fin.last L))).mp hdc

/-! ### Unconditional Theorems 1–4 for General First-Order PTSs -/

/-- **Theorem 1 (Section 5.1, `main.tex:708-711`, general first-order, unconditional)**:
realizability of any general finite first-order PTS lies in `PSPACE` (with zero oracle assumptions)
over arbitrary encoded initial configurations `S₀ : Configuration sig`. -/
theorem FirstOrderPTSRealizability_mem_PSPACE {sig : TypedSignature} [Fintype sig.PredSym]
    [Fintype sig.FunSym] [LinearOrder (GroundFact sig)] {Dmax k : ℕ}
    {A : TimedMSR sig} {CS : CriticalSpec sig}
    {rules : List (InstantaneousRule sig)} {critPats : List (CriticalPattern sig)}
    (hprog : A.IsProgressive) (hA : A.OffsetsBounded Dmax) (hCS : CS.OffsetsBounded Dmax)
    (hsz_inv : ∀ S S', S.FactSizeBounded k → A.LazyStep S S' → S'.FactSizeBounded k)
    (hA_list : ∀ r, r ∈ A.rules ↔ r ∈ rules) (hCS_list : ∀ cp, cp ∈ CS.patterns ↔ cp ∈ critPats) :
    FirstOrderPTSRealizability A CS Dmax k ∈ PSPACE (encConfig sig) := by
  have hps := graph_lasso_mem_PSPACE decRawFODelta
    (poly_rawFOBound sig Dmax k) (poly_rawFODepth sig Dmax k)
    (poly_initFG sig Dmax k) (poly_validFG sig Dmax k) (poly_badFG sig Dmax k critPats)
    (poly_stepFG sig Dmax k rules) (validFG_initFG Dmax k) (initFG_len Dmax k)
  convert hps using 1
  ext S₀
  rw [mem_FirstOrderPTSRealizability_iff, Set.mem_ofPred_eq]
  cases hval : isValidInitCfg sig Dmax k S₀ with
  | false =>
      have hnval : ¬ (S₀.FutureBounded Dmax ∧ S₀.FactSizeBounded k) := by
        intro h; rw [← isValidInitCfg_iff sig] at h; rw [h] at hval; cases hval
      constructor
      · rintro ⟨hfb, hsz, -⟩; exact False.elim (hnval ⟨hfb, hsz⟩)
      · rintro ⟨hbad0, -⟩; simp [badFG, hval] at hbad0
  | true =>
      obtain ⟨hfb0, hsz0⟩ := (isValidInitCfg_iff sig).mp hval
      simp only [hfb0, hsz0, true_and]
      have hk1 : 1 ≤ k := isValidInitCfg_one_le_k hval
      have hm1 : 1 ≤ S₀.card := cfg_card_pos sig S₀
      have hiff := realizable_iff_delta_lasso hprog hA hCS hfb0 hsz0 hsz_inv
      dsimp only at hiff
      rw [hiff]
      let W₀ := toDeltaConfig Dmax S₀
      have hW₀_sz : ∀ F ∈ W₀.facts, GroundFact.WellTyped sig F ∧ F.size ≤ k :=
        (toDeltaConfig_valid hsz0).2
      have hinit_eq : initFG sig Dmax k S₀ = toRawFODelta sig W₀ := by
        simp [initFG, hval, rawFOInit_eq_toRawFODelta sig hsz0, W₀]
      have hW₀_raw : rawFOValid sig Dmax k S₀.card (toRawFODelta sig W₀) = true :=
        rawFOValid_toRawFODelta sig S₀ hfb0 hsz0 rfl
      have hbad0 : ¬ DeltaCritical CS Dmax W₀ ↔
          badFG sig Dmax k critPats S₀ (initFG sig Dmax k S₀) = false := by
        rw [hinit_eq, badFG, ite_eq_left hval]
        have hc := rawFOCritical_iff sig hCS hCS_list hW₀_raw
        rw [ofRawFODelta_toRawFODelta sig hW₀_sz hW₀_raw] at hc
        rw [← hc]
        cases rawFOCritical sig Dmax k critPats (toRawFODelta sig W₀) <;> simp
      refine and_congr hbad0 ?_
      let V := ValidDeltaConfig sig S₀.card k Dmax
      let compV (a b : V) : Prop :=
        ¬ DeltaCritical CS Dmax a.val ∧
        ¬ DeltaCritical CS Dmax b.val ∧
        DeltaLazyStep A Dmax a.val b.val
      let compR (a b : RawFODelta) : Prop :=
        validFG sig Dmax k S₀ a = true ∧ validFG sig Dmax k S₀ b = true ∧
        (encRawFODelta a).length ≤ rawFOBound sig Dmax k S₀.card ∧
        (encRawFODelta b).length ≤ rawFOBound sig Dmax k S₀.card ∧
        badFG sig Dmax k critPats S₀ a = false ∧
        badFG sig Dmax k critPats S₀ b = false ∧
        stepFG sig Dmax k rules S₀ a b = true
      have hstep_toRaw : ∀ {a b : V},
          rawFOValid sig Dmax k S₀.card (toRawFODelta sig a.val) = true → compV a b →
          compR (toRawFODelta sig a.val) (toRawFODelta sig b.val) ∧
          rawFOValid sig Dmax k S₀.card (toRawFODelta sig b.val) = true := by
        intro a b ha hcab
        have hb : rawFOValid sig Dmax k S₀.card (toRawFODelta sig b.val) = true :=
          rawFOValid_of_deltaLazyStep hprog.1 hA hsz_inv a.property hcab.2.2
        have hba : rawFOCritical sig Dmax k critPats (toRawFODelta sig a.val) = false := by
          cases h : rawFOCritical sig Dmax k critPats (toRawFODelta sig a.val)
          · rfl
          · exfalso
            have hc := (rawFOCritical_iff sig hCS hCS_list ha).mp h
            rw [ofRawFODelta_toRawFODelta sig a.property.2 ha] at hc
            exact hcab.1 hc
        have hbb : rawFOCritical sig Dmax k critPats (toRawFODelta sig b.val) = false := by
          cases h : rawFOCritical sig Dmax k critPats (toRawFODelta sig b.val)
          · rfl
          · exfalso
            have hc := (rawFOCritical_iff sig hCS hCS_list hb).mp h
            rw [ofRawFODelta_toRawFODelta sig b.property.2 hb] at hc
            exact hcab.2.1 hc
        have hst : rawFOLazyStep sig Dmax k rules (toRawFODelta sig a.val)
            (toRawFODelta sig b.val) = true := by
          rw [rawFOLazyStep_iff sig hA hsz_inv hA_list ha hb,
            ofRawFODelta_toRawFODelta sig a.property.2 ha,
            ofRawFODelta_toRawFODelta sig b.property.2 hb]
          exact hcab.2.2
        exact ⟨⟨by simp [validFG, hval, ha], by simp [validFG, hval, hb],
          length_encRawFODelta_le_rawFOBound ha, length_encRawFODelta_le_rawFOBound hb,
          by simp [badFG, hval, hba], by simp [badFG, hval, hbb],
          by simp [stepFG, hval, hst]⟩, hb⟩
      have hstep_ofRaw : ∀ {a b : RawFODelta}
          (ha : rawFOValid sig Dmax k S₀.card a = true)
          (hb : rawFOValid sig Dmax k S₀.card b = true),
          compR a b → compV ⟨ofRawFODelta sig a ha, ofRawFODelta_validDelta ha⟩
            ⟨ofRawFODelta sig b hb, ofRawFODelta_validDelta hb⟩ := by
        intro a b ha hb hcab
        simp only [compR, validFG, badFG, stepFG, hval, ↓reduceIte] at hcab
        refine ⟨?_, ?_, (rawFOLazyStep_iff sig hA hsz_inv hA_list ha hb).mp hcab.2.2.2.2.2.2⟩
        · rw [← rawFOCritical_iff sig hCS hCS_list ha, hcab.2.2.2.2.1]; decide
        · rw [← rawFOCritical_iff sig hCS hCS_list hb, hcab.2.2.2.2.2.1]; decide
      have hreach_toRaw : ∀ {a b : V}
          (ha : rawFOValid sig Dmax k S₀.card (toRawFODelta sig a.val) = true),
          (∃ L ≤ numDeltaConfigs sig S₀.card k Dmax,
            ∃ s : Fin (L + 1) → V, s 0 = a ∧ s (Fin.last L) = b ∧
              ∀ i : Fin L, compV (s i.castSucc) (s i.succ)) →
          Relation.RelatesWithinSteps compR (toRawFODelta sig a.val) (toRawFODelta sig b.val)
            (2 ^ rawFODepth sig Dmax k S₀.card) ∧
          rawFOValid sig Dmax k S₀.card (toRawFODelta sig b.val) = true := by
        intro a b ha ⟨L, hL, s, hs0, hsl, hs⟩
        have hL' : L ≤ 2 ^ rawFODepth sig Dmax k S₀.card :=
          hL.trans (numDeltaConfigs_le_two_pow_rawFODepth sig hm1 hk1)
        suffices ∀ (step : ℕ) (hstep : step ≤ L),
            Relation.RelatesInSteps compR (toRawFODelta sig a.val)
              (toRawFODelta sig (s ⟨step, Nat.lt_succ_of_le hstep⟩).val) step ∧
            rawFOValid sig Dmax k S₀.card
              (toRawFODelta sig (s ⟨step, Nat.lt_succ_of_le hstep⟩).val) = true by
          have hfin := this L le_rfl
          have hlast : (⟨L, Nat.lt_succ_self L⟩ : Fin (L + 1)) = Fin.last L := rfl
          rw [hlast, hsl] at hfin
          exact ⟨⟨L, hL', hfin.1⟩, hfin.2⟩
        intro step
        induction step with
        | zero =>
            intro _
            have h0 : (⟨0, Nat.zero_lt_succ L⟩ : Fin (L + 1)) = 0 := rfl
            rw [h0, hs0]
            exact ⟨.refl _, ha⟩
        | succ step ih =>
            intro hstep
            obtain ⟨hrk, hvk⟩ := ih (by omega)
            have hst := hstep_toRaw hvk (hs ⟨step, by omega⟩)
            exact ⟨.tail _ _ _ step hrk hst.1, hst.2⟩
      have hreach_ofRaw : ∀ {a b : RawFODelta}
          (ha : rawFOValid sig Dmax k S₀.card a = true)
          (hb : rawFOValid sig Dmax k S₀.card b = true),
          Relation.RelatesWithinSteps compR a b (2 ^ rawFODepth sig Dmax k S₀.card) →
          ∃ L ≤ numDeltaConfigs sig S₀.card k Dmax,
            ∃ s : Fin (L + 1) → V,
              s 0 = ⟨ofRawFODelta sig a ha, ofRawFODelta_validDelta ha⟩ ∧
              s (Fin.last L) = ⟨ofRawFODelta sig b hb, ofRawFODelta_validDelta hb⟩ ∧
              ∀ i : Fin L, compV (s i.castSucc) (s i.succ) := by
        intro a b ha hb hrel
        have hrt : Relation.ReflTransGen compV
            ⟨ofRawFODelta sig a ha, ofRawFODelta_validDelta ha⟩
            ⟨ofRawFODelta sig b hb, ofRawFODelta_validDelta hb⟩ := by
          have hrtR := hrel.reflTransGen
          suffices ∀ {x y : RawFODelta}, Relation.ReflTransGen compR x y →
              ∀ (hx : rawFOValid sig Dmax k S₀.card x = true)
                (hy : rawFOValid sig Dmax k S₀.card y = true),
                Relation.ReflTransGen compV
                  ⟨ofRawFODelta sig x hx, ofRawFODelta_validDelta hx⟩
                  ⟨ofRawFODelta sig y hy, ofRawFODelta_validDelta hy⟩ from this hrtR ha hb
          intro x y hrtR
          induction hrtR with
          | refl => intro hx hy; exact .refl
          | @tail y z hyz hst ih =>
              intro hx hz
              have hy : rawFOValid sig Dmax k S₀.card y = true := by
                simpa [compR, validFG, hval] using hst.1
              exact (ih hx hy).tail (hstep_ofRaw hy hz hst)
        obtain ⟨L, seq, hL, hs0, hsl, hs⟩ := reachable_within_card hrt
        exact ⟨L, hL, seq, hs0, hsl, hs⟩
      constructor
      · rintro ⟨u, v, hr1, huv, hr2⟩
        obtain ⟨hr1', hu_raw⟩ :=
          hreach_toRaw (a := ⟨W₀, toDeltaConfig_valid hsz0⟩) (b := u) hW₀_raw hr1
        obtain ⟨huv', hv_raw⟩ := hstep_toRaw (a := u) (b := v) hu_raw huv
        obtain ⟨hr2', -⟩ := hreach_toRaw (a := v) (b := u) hv_raw hr2
        have hr1'' : Relation.RelatesWithinSteps compR (initFG sig Dmax k S₀)
            (toRawFODelta sig u.val) (2 ^ rawFODepth sig Dmax k S₀.card) := by
          rw [hinit_eq]; exact hr1'
        exact ⟨toRawFODelta sig u.val, toRawFODelta sig v.val,
          by simp [validFG, hval, hu_raw], by simp [validFG, hval, hv_raw],
          length_encRawFODelta_le_rawFOBound hu_raw, length_encRawFODelta_le_rawFOBound hv_raw,
          huv'.2.2.2.2.1, huv'.2.2.2.2.2.1, huv'.2.2.2.2.2.2, hr1'', hr2'⟩
      · rintro ⟨u, v, hu_v, hv_v, -, -, hbu, hbv, huv, hr1, hr2⟩
        have hu_raw : rawFOValid sig Dmax k S₀.card u = true := by
          simpa [validFG, hval] using hu_v
        have hv_raw : rawFOValid sig Dmax k S₀.card v = true := by
          simpa [validFG, hval] using hv_v
        rw [hinit_eq] at hr1
        have h1 := hreach_ofRaw hW₀_raw hu_raw hr1
        have h2 := hreach_ofRaw hv_raw hu_raw hr2
        have h0eq : (⟨ofRawFODelta sig (toRawFODelta sig W₀) hW₀_raw,
              ofRawFODelta_validDelta hW₀_raw⟩ : V) =
            ⟨W₀, toDeltaConfig_valid hsz0⟩ :=
          Subtype.ext (ofRawFODelta_toRawFODelta sig hW₀_sz hW₀_raw)
        rw [h0eq] at h1
        exact ⟨⟨ofRawFODelta sig u hu_raw, ofRawFODelta_validDelta hu_raw⟩,
          ⟨ofRawFODelta sig v hv_raw, ofRawFODelta_validDelta hv_raw⟩,
          h1, hstep_ofRaw hu_raw hv_raw
            ⟨hu_v, hv_v, length_encRawFODelta_le_rawFOBound hu_raw,
              length_encRawFODelta_le_rawFOBound hv_raw, hbu, hbv, huv⟩, h2⟩

/-- **Theorem 2 (Section 5.1, `main.tex:722-725`, general first-order, unconditional)**:
survivability of any general finite first-order PTS lies in `PSPACE` (with zero oracle assumptions)
over arbitrary encoded initial configurations `S₀ : Configuration sig`. -/
theorem FirstOrderPTSSurvivability_mem_PSPACE {sig : TypedSignature} [Fintype sig.PredSym]
    [Fintype sig.FunSym] [LinearOrder (GroundFact sig)] {Dmax k : ℕ}
    {A : TimedMSR sig} {CS : CriticalSpec sig}
    {rules : List (InstantaneousRule sig)} {critPats : List (CriticalPattern sig)}
    (hprog : A.IsProgressive) (hA : A.OffsetsBounded Dmax) (hCS : CS.OffsetsBounded Dmax)
    (hsz_inv : ∀ S S', S.FactSizeBounded k → A.LazyStep S S' → S'.FactSizeBounded k)
    (hA_list : ∀ r, r ∈ A.rules ↔ r ∈ rules) (hCS_list : ∀ cp, cp ∈ CS.patterns ↔ cp ∈ critPats) :
    FirstOrderPTSSurvivability A CS Dmax k ∈ PSPACE (encConfig sig) := by
  have hps := graph_noBadReachable_mem_PSPACE decRawFODelta
    (poly_rawFOBound sig Dmax k) (poly_rawFODepth sig Dmax k)
    (poly_initFG sig Dmax k) (poly_validFG sig Dmax k) (poly_badFG sig Dmax k critPats)
    (poly_stepFG sig Dmax k rules) (validFG_initFG Dmax k) (initFG_len Dmax k)
  convert hps using 1
  ext S₀
  rw [mem_FirstOrderPTSSurvivability_iff, Set.mem_ofPred_eq]
  cases hval : isValidInitCfg sig Dmax k S₀ with
  | false =>
      have hnval : ¬ (S₀.FutureBounded Dmax ∧ S₀.FactSizeBounded k) := by
        intro h; rw [← isValidInitCfg_iff sig] at h; rw [h] at hval; cases hval
      constructor
      · rintro ⟨hfb, hsz, -⟩; exact False.elim (hnval ⟨hfb, hsz⟩)
      · intro hnot
        exact False.elim (hnot ⟨initFG sig Dmax k S₀, validFG_initFG Dmax k S₀,
          initFG_len Dmax k S₀, by simp [badFG, hval], ⟨0, Nat.zero_le _, .refl _⟩⟩)
  | true =>
      obtain ⟨hfb0, hsz0⟩ := (isValidInitCfg_iff sig).mp hval
      simp only [hfb0, hsz0, true_and]
      have hk1 : 1 ≤ k := isValidInitCfg_one_le_k hval
      have hm1 : 1 ≤ S₀.card := cfg_card_pos sig S₀
      have hiff := survivable_iff_no_delta_critical_within_bound hprog hA hCS hfb0 hsz0 hsz_inv
      dsimp only at hiff
      rw [hiff]
      let W₀ := toDeltaConfig Dmax S₀
      have hW₀_sz : ∀ F ∈ W₀.facts, GroundFact.WellTyped sig F ∧ F.size ≤ k :=
        (toDeltaConfig_valid hsz0).2
      have hinit_eq : initFG sig Dmax k S₀ = toRawFODelta sig W₀ := by
        simp [initFG, hval, rawFOInit_eq_toRawFODelta sig hsz0, W₀]
      have hW₀_raw : rawFOValid sig Dmax k S₀.card (toRawFODelta sig W₀) = true :=
        rawFOValid_toRawFODelta sig S₀ hfb0 hsz0 rfl
      let V := ValidDeltaConfig sig S₀.card k Dmax
      let edgeV (a b : V) : Prop := DeltaLazyStep A Dmax a.val b.val
      let edgeR (a b : RawFODelta) : Prop :=
        validFG sig Dmax k S₀ a = true ∧ validFG sig Dmax k S₀ b = true ∧
        (encRawFODelta a).length ≤ rawFOBound sig Dmax k S₀.card ∧
        (encRawFODelta b).length ≤ rawFOBound sig Dmax k S₀.card ∧
        stepFG sig Dmax k rules S₀ a b = true
      have hstep_toRaw : ∀ {a b : V},
          rawFOValid sig Dmax k S₀.card (toRawFODelta sig a.val) = true → edgeV a b →
          edgeR (toRawFODelta sig a.val) (toRawFODelta sig b.val) ∧
          rawFOValid sig Dmax k S₀.card (toRawFODelta sig b.val) = true := by
        intro a b ha hst
        have hb : rawFOValid sig Dmax k S₀.card (toRawFODelta sig b.val) = true :=
          rawFOValid_of_deltaLazyStep hprog.1 hA hsz_inv a.property hst
        have hraw : rawFOLazyStep sig Dmax k rules (toRawFODelta sig a.val)
            (toRawFODelta sig b.val) = true := by
          rw [rawFOLazyStep_iff sig hA hsz_inv hA_list ha hb,
            ofRawFODelta_toRawFODelta sig a.property.2 ha,
            ofRawFODelta_toRawFODelta sig b.property.2 hb]
          exact hst
        exact ⟨⟨by simp [validFG, hval, ha], by simp [validFG, hval, hb],
          length_encRawFODelta_le_rawFOBound ha, length_encRawFODelta_le_rawFOBound hb,
          by simp [stepFG, hval, hraw]⟩, hb⟩
      apply not_congr
      constructor
      · rintro ⟨L, seq, hL, h0, hcrit, hsteps⟩
        have hL' : L ≤ 2 ^ rawFODepth sig Dmax k S₀.card :=
          hL.trans (numDeltaConfigs_le_two_pow_rawFODepth sig hm1 hk1)
        have hwalk : ∀ (step : ℕ) (hstep : step ≤ L),
            Relation.RelatesInSteps edgeR (initFG sig Dmax k S₀)
              (toRawFODelta sig (seq ⟨step, Nat.lt_succ_of_le hstep⟩).val) step ∧
            rawFOValid sig Dmax k S₀.card
              (toRawFODelta sig (seq ⟨step, Nat.lt_succ_of_le hstep⟩).val) = true := by
          intro step
          induction step with
          | zero =>
              intro _
              have hz : (⟨0, Nat.zero_lt_succ L⟩ : Fin (L + 1)) = 0 := rfl
              rw [hz, h0, hinit_eq]
              exact ⟨.refl _, hW₀_raw⟩
          | succ step ih =>
              intro hstep
              obtain ⟨hrk, hvk⟩ := ih (by omega)
              have hst := hstep_toRaw hvk (hsteps ⟨step, by omega⟩)
              exact ⟨.tail _ _ _ step hrk hst.1, hst.2⟩
        obtain ⟨hrL, hvL⟩ := hwalk L le_rfl
        have hlast : (⟨L, Nat.lt_succ_self L⟩ : Fin (L + 1)) = Fin.last L := rfl
        rw [hlast] at hrL hvL
        have hbadL : badFG sig Dmax k critPats S₀
            (toRawFODelta sig (seq (Fin.last L)).val) = true := by
          simp only [badFG, hval, ↓reduceIte]
          rw [rawFOCritical_iff sig hCS hCS_list hvL,
            ofRawFODelta_toRawFODelta sig (seq (Fin.last L)).property.2 hvL]
          exact hcrit
        exact ⟨_, by simp [validFG, hval, hvL], length_encRawFODelta_le_rawFOBound hvL,
          hbadL, ⟨L, hL', hrL⟩⟩
      · rintro ⟨v, hv_v, -, hbv, hrel⟩
        have hv_raw : rawFOValid sig Dmax k S₀.card v = true := by
          simpa [validFG, hval] using hv_v
        have hrt : Relation.ReflTransGen edgeV
            ⟨ofRawFODelta sig (toRawFODelta sig W₀) hW₀_raw, ofRawFODelta_validDelta hW₀_raw⟩
            ⟨ofRawFODelta sig v hv_raw, ofRawFODelta_validDelta hv_raw⟩ := by
          rw [hinit_eq] at hrel
          have hrtR := hrel.reflTransGen
          suffices ∀ {x y : RawFODelta}, Relation.ReflTransGen edgeR x y →
              ∀ (hx : rawFOValid sig Dmax k S₀.card x = true)
                (hy : rawFOValid sig Dmax k S₀.card y = true),
                Relation.ReflTransGen edgeV
                  ⟨ofRawFODelta sig x hx, ofRawFODelta_validDelta hx⟩
                  ⟨ofRawFODelta sig y hy, ofRawFODelta_validDelta hy⟩ from
            this hrtR hW₀_raw hv_raw
          intro x y hrtR
          induction hrtR with
          | refl => intro hx hy; exact .refl
          | @tail y z hyz hst ih =>
              intro hx hz
              have hy : rawFOValid sig Dmax k S₀.card y = true := by
                simpa [edgeR, validFG, hval] using hst.1
              have hst' : rawFOLazyStep sig Dmax k rules y z = true := by
                simpa [edgeR, stepFG, hval] using hst.2.2.2.2
              exact (ih hx hy).tail ((rawFOLazyStep_iff sig hA hsz_inv hA_list hy hz).mp hst')
        obtain ⟨L, seq, hL, h0, hlast, hsteps⟩ := reachable_within_card hrt
        have h0eq : (⟨ofRawFODelta sig (toRawFODelta sig W₀) hW₀_raw,
              ofRawFODelta_validDelta hW₀_raw⟩ : V) =
            ⟨W₀, toDeltaConfig_valid hsz0⟩ :=
          Subtype.ext (ofRawFODelta_toRawFODelta sig hW₀_sz hW₀_raw)
        rw [h0eq] at h0
        have hcrit : DeltaCritical CS Dmax (seq (Fin.last L)).val := by
          rw [hlast]
          exact (rawFOCritical_iff sig hCS hCS_list hv_raw).mp (by simpa [badFG, hval] using hbv)
        exact ⟨L, seq, hL, h0, hcrit, hsteps⟩

private theorem fo_boundedTrace_mem_NP {sig : TypedSignature} [Fintype sig.PredSym]
    [Fintype sig.FunSym] [LinearOrder (GroundFact sig)] {Dmax k : ℕ}
    (rules : List (InstantaneousRule sig)) (critPats : List (CriticalPattern sig))
    {ι : Type} {encIn : ι ↪ List Bool}
    (cfgOf : ι → Configuration sig) (nOf : ι → ℕ)
    (hcfgOf : ComputableInPolyTime cfgOf encIn (encConfig sig))
    (hnOf : ComputableInPolyTime nOf encIn encUnary)
    (exactTicks wantBadEnd : Bool) :
    {x : ι | ∃ steps : List (RawFODelta × Bool),
      checkTraceSteps (fun y => initFG sig Dmax k (cfgOf y))
        (fun y W => validFG sig Dmax k (cfgOf y) W)
        (fun y b W₁ W₂ => stepWithFG sig Dmax k rules (cfgOf y) b W₁ W₂)
        (fun y W => (if wantBadEnd then badEndFG sig Dmax k critPats
          else badFG sig Dmax k critPats) (cfgOf y) W)
        (fun y => (nOf y + 1) * (cfgOf y).card)
        nOf exactTicks wantBadEnd (x, steps) = true} ∈ NP encIn := by
  have hmaxLen : ComputableInPolyTime (fun y : ι => (nOf y + 1) * (cfgOf y).card)
      encIn encUnary :=
    unary_mul' (unary_add' hnOf (const 1)) ((poly_cfg_card sig).comp hcfgOf)
  have hbad : ComputableInPolyTime
      (fun p : ι × RawFODelta =>
        (if wantBadEnd then badEndFG sig Dmax k critPats else badFG sig Dmax k critPats)
          (cfgOf p.1) p.2)
      (encPair encIn encRawFODelta) encBool := by
    cases wantBadEnd
    · exact (poly_badFG sig Dmax k critPats).comp ((hcfgOf.comp (fst _ _)).prod (snd _ _))
    · exact (poly_badEndFG sig Dmax k critPats).comp ((hcfgOf.comp (fst _ _)).prod (snd _ _))
  exact graph_boundedTrace_mem_NP decRawFODelta exactTicks wantBadEnd
    ((poly_rawFOBound sig Dmax k).comp hcfgOf) hmaxLen hnOf
    ((poly_initFG sig Dmax k).comp hcfgOf)
    ((poly_validFG sig Dmax k).comp ((hcfgOf.comp (fst _ _)).prod (snd _ _))) hbad
    ((poly_stepWithFG sig Dmax k rules).comp ((hcfgOf.comp (fst _ _)).prod (snd _ _)))
    (fun y W hW => validFG_len Dmax k (cfgOf y) W hW)

private theorem fo_boundedRealizable_iff_rawTrace {sig : TypedSignature} [Fintype sig.PredSym]
    [Fintype sig.FunSym] [LinearOrder (GroundFact sig)] {Dmax k : ℕ}
    {A : TimedMSR sig} {CS : CriticalSpec sig}
    {rules : List (InstantaneousRule sig)} {critPats : List (CriticalPattern sig)}
    (hprog : A.IsProgressive) (hA : A.OffsetsBounded Dmax) (hCS : CS.OffsetsBounded Dmax)
    (hsz_inv : ∀ S S', S.FactSizeBounded k → A.LazyStep S S' → S'.FactSizeBounded k)
    (hA_list : ∀ r, r ∈ A.rules ↔ r ∈ rules) (hCS_list : ∀ cp, cp ∈ CS.patterns ↔ cp ∈ critPats)
    (S₀ : Configuration sig) (n : ℕ) :
    (S₀.FutureBounded Dmax ∧ S₀.FactSizeBounded k ∧ TimeBoundedRealizable n A CS S₀) ↔
      ∃ steps : List (RawFODelta × Bool),
        checkTraceSteps (initFG sig Dmax k) (validFG sig Dmax k) (stepWithFG sig Dmax k rules)
          (badFG sig Dmax k critPats) (fun S => (n + 1) * S.card) (fun _ => n) true false
          (S₀, steps) = true := by
  cases hval : isValidInitCfg sig Dmax k S₀ with
  | false =>
      have hnval : ¬ (S₀.FutureBounded Dmax ∧ S₀.FactSizeBounded k) := by
        intro h; rw [← isValidInitCfg_iff sig] at h; rw [h] at hval; cases hval
      constructor
      · rintro ⟨hfb, hsz, -⟩; exact False.elim (hnval ⟨hfb, hsz⟩)
      · rintro ⟨steps, hcheck⟩
        have hok := checkTraceSteps_eq_true_iff.mp hcheck
        have h0 := hok.2.2.2.2 (initFG sig Dmax k S₀) (List.mem_cons_self ..)
        simp [badFG, hval] at h0
  | true =>
      obtain ⟨hfb0, hsz0⟩ := (isValidInitCfg_iff sig).mp hval
      simp only [hfb0, hsz0, true_and]
      have hch : ∀ steps,
          checkTraceSteps (initFG sig Dmax k) (validFG sig Dmax k) (stepWithFG sig Dmax k rules)
            (badFG sig Dmax k critPats) (fun S => (n + 1) * S.card) (fun _ => n) true false
            (S₀, steps) =
          checkTraceSteps (initFG sig Dmax k) (validFG sig Dmax k) (stepWithFG sig Dmax k rules)
            (badFG sig Dmax k critPats) (fun _ => (n + 1) * S₀.card) (fun _ => n) true false
            (S₀, steps) := fun _ => rfl
      simp_rw [hch]
      rw [← rawFOTrace_iff_concrete hprog hA hCS hsz_inv hA_list hCS_list hval
        (badFn := badFG sig Dmax k critPats) (fun W => by simp [badFG, hval])
        (exactTicks := true) (wantBadEnd := false), timeBoundedRealizable_iff]
      simp only [Bool.false_eq_true, ↓reduceIte]
      constructor
      · rintro ⟨L, P, hPlazy, hcomp, hticks⟩
        have hsharp := progressive_finiteTrace_length_le_sharp hprog P
        rw [hticks] at hsharp
        have hm1 : 1 ≤ S₀.card := cfg_card_pos sig S₀
        have hmul : (n + 1) * (S₀.card - 1) + n ≤ (n + 1) * S₀.card := by
          have hsub : S₀.card - 1 + 1 = S₀.card := Nat.sub_add_cancel hm1
          calc (n + 1) * (S₀.card - 1) + n
              ≤ (n + 1) * (S₀.card - 1) + (n + 1) := by omega
            _ = (n + 1) * (S₀.card - 1 + 1) := by rw [Nat.mul_add, Nat.mul_one]
            _ = (n + 1) * S₀.card := by rw [hsub]
        exact ⟨L, P, hsharp.trans hmul, hPlazy, hticks, hcomp⟩
      · rintro ⟨L, P, -, hPlazy, hticks, hcomp⟩
        exact ⟨L, P, hPlazy, hcomp, hticks⟩

private theorem fo_boundedBadReachable_iff_rawTrace {sig : TypedSignature} [Fintype sig.PredSym]
    [Fintype sig.FunSym] [LinearOrder (GroundFact sig)] {Dmax k : ℕ}
    {A : TimedMSR sig} {CS : CriticalSpec sig}
    {rules : List (InstantaneousRule sig)} {critPats : List (CriticalPattern sig)}
    (hprog : A.IsProgressive) (hA : A.OffsetsBounded Dmax) (hCS : CS.OffsetsBounded Dmax)
    (hsz_inv : ∀ S S', S.FactSizeBounded k → A.LazyStep S S' → S'.FactSizeBounded k)
    (hA_list : ∀ r, r ∈ A.rules ↔ r ∈ rules) (hCS_list : ∀ cp, cp ∈ CS.patterns ↔ cp ∈ critPats)
    (S₀ : Configuration sig) (n : ℕ) :
    (S₀.FutureBounded Dmax ∧ S₀.FactSizeBounded k ∧
      ∃ (L : ℕ) (P : FiniteTrace A S₀ L),
        P.IsLazy ∧ P.tickCount ≤ n ∧ CS.IsCritical (P.cfg (Fin.last L))) ↔
      ∃ steps : List (RawFODelta × Bool),
        checkTraceSteps (initFG sig Dmax k) (validFG sig Dmax k) (stepWithFG sig Dmax k rules)
          (badEndFG sig Dmax k critPats) (fun S => (n + 1) * S.card) (fun _ => n) false true
          (S₀, steps) = true := by
  cases hval : isValidInitCfg sig Dmax k S₀ with
  | false =>
      have hnval : ¬ (S₀.FutureBounded Dmax ∧ S₀.FactSizeBounded k) := by
        intro h; rw [← isValidInitCfg_iff sig] at h; rw [h] at hval; cases hval
      constructor
      · rintro ⟨hfb, hsz, -⟩; exact False.elim (hnval ⟨hfb, hsz⟩)
      · rintro ⟨steps, hcheck⟩
        have hok := checkTraceSteps_eq_true_iff.mp hcheck
        have hlast := hok.2.2.2.2
        simp [badEndFG, hval] at hlast
  | true =>
      obtain ⟨hfb0, hsz0⟩ := (isValidInitCfg_iff sig).mp hval
      simp only [hfb0, hsz0, true_and]
      have hch : ∀ steps,
          checkTraceSteps (initFG sig Dmax k) (validFG sig Dmax k) (stepWithFG sig Dmax k rules)
            (badEndFG sig Dmax k critPats) (fun S => (n + 1) * S.card) (fun _ => n) false true
            (S₀, steps) =
          checkTraceSteps (initFG sig Dmax k) (validFG sig Dmax k) (stepWithFG sig Dmax k rules)
            (badEndFG sig Dmax k critPats) (fun _ => (n + 1) * S₀.card) (fun _ => n) false true
            (S₀, steps) := fun _ => rfl
      simp_rw [hch]
      rw [← rawFOTrace_iff_concrete hprog hA hCS hsz_inv hA_list hCS_list hval
        (badFn := badEndFG sig Dmax k critPats) (fun W => by simp [badEndFG, hval])
        (exactTicks := false) (wantBadEnd := true)]
      simp only [Bool.false_eq_true, ↓reduceIte]
      constructor
      · rintro ⟨L, P, hPlazy, hticks, hcrit⟩
        have hsharp := progressive_finiteTrace_length_le_sharp hprog P
        have hm1 : 1 ≤ S₀.card := cfg_card_pos sig S₀
        have hsub : S₀.card - 1 + 1 = S₀.card := Nat.sub_add_cancel hm1
        have hm := Nat.mul_le_mul_right (S₀.card - 1) (by omega : P.tickCount + 1 ≤ n + 1)
        have hle : (P.tickCount + 1) * (S₀.card - 1) + P.tickCount ≤ (n + 1) * S₀.card := by
          calc (P.tickCount + 1) * (S₀.card - 1) + P.tickCount
              ≤ (n + 1) * (S₀.card - 1) + (n + 1) := by omega
            _ = (n + 1) * (S₀.card - 1 + 1) := by rw [Nat.mul_add, Nat.mul_one]
            _ = (n + 1) * S₀.card := by rw [hsub]
        exact ⟨L, P, hsharp.trans hle, hPlazy, hticks, hcrit⟩
      · rintro ⟨L, P, -, hPlazy, hticks, hcrit⟩
        exact ⟨L, P, hPlazy, hticks, hcrit⟩

/-- **Theorem 3 (Section 5.2, `main.tex:748-751`, general first-order, uniform unary `n`,
unconditional)**: uniform `n`-time-bounded realizability of any general finite first-order PTS lies
in `NP`. -/
theorem FirstOrderUniformBoundedPTSRealizability_mem_NP {sig : TypedSignature} [Fintype sig.PredSym]
    [Fintype sig.FunSym] [LinearOrder (GroundFact sig)] {Dmax k : ℕ}
    {A : TimedMSR sig} {CS : CriticalSpec sig}
    {rules : List (InstantaneousRule sig)} {critPats : List (CriticalPattern sig)}
    (hprog : A.IsProgressive) (hA : A.OffsetsBounded Dmax) (hCS : CS.OffsetsBounded Dmax)
    (hsz_inv : ∀ S S', S.FactSizeBounded k → A.LazyStep S S' → S'.FactSizeBounded k)
    (hA_list : ∀ r, r ∈ A.rules ↔ r ∈ rules) (hCS_list : ∀ cp, cp ∈ CS.patterns ↔ cp ∈ critPats) :
    FirstOrderUniformBoundedPTSRealizability A CS Dmax k ∈
      NP (encPair (encConfig sig) encUnary) := by
  have hnp := fo_boundedTrace_mem_NP (sig := sig) (Dmax := Dmax) (k := k) rules critPats
    (encIn := encPair (encConfig sig) encUnary) Prod.fst Prod.snd
    (fst (encConfig sig) encUnary) (snd (encConfig sig) encUnary) true false
  convert hnp using 1
  ext ⟨S₀, n⟩
  rw [mem_FirstOrderUniformBoundedPTSRealizability_iff, Set.mem_ofPred_eq]
  exact fo_boundedRealizable_iff_rawTrace hprog hA hCS hsz_inv hA_list hCS_list S₀ n

/-- **Theorem 3 (Section 5.2, `main.tex:748-751`, general first-order, fixed `n`, unconditional)**:
for every fixed `n : ℕ`, `n`-time-bounded realizability of any general finite first-order PTS lies
in `NP`. -/
theorem FirstOrderBoundedPTSRealizability_mem_NP {sig : TypedSignature} [Fintype sig.PredSym]
    [Fintype sig.FunSym] [LinearOrder (GroundFact sig)] (n : ℕ) {Dmax k : ℕ}
    {A : TimedMSR sig} {CS : CriticalSpec sig}
    {rules : List (InstantaneousRule sig)} {critPats : List (CriticalPattern sig)}
    (hprog : A.IsProgressive) (hA : A.OffsetsBounded Dmax) (hCS : CS.OffsetsBounded Dmax)
    (hsz_inv : ∀ S S', S.FactSizeBounded k → A.LazyStep S S' → S'.FactSizeBounded k)
    (hA_list : ∀ r, r ∈ A.rules ↔ r ∈ rules) (hCS_list : ∀ cp, cp ∈ CS.patterns ↔ cp ∈ critPats) :
    FirstOrderBoundedPTSRealizability n A CS Dmax k ∈ NP (encConfig sig) := by
  have hnp := fo_boundedTrace_mem_NP (sig := sig) (Dmax := Dmax) (k := k) rules critPats
    (encIn := encConfig sig) id (fun _ => n) id' (const n) true false
  convert hnp using 1
  ext S₀
  rw [mem_FirstOrderBoundedPTSRealizability_iff, Set.mem_ofPred_eq]
  exact fo_boundedRealizable_iff_rawTrace hprog hA hCS hsz_inv hA_list hCS_list S₀ n

/-- **Theorem 4 (Section 5.2, `main.tex:768-771`, general first-order, uniform unary `n`,
unconditional)**: uniform `n`-time-bounded survivability of any general finite first-order PTS lies
in `Δ₂ᵖ = P^{NP}`. -/
theorem FirstOrderUniformBoundedPTSSurvivability_mem_Delta2P {sig : TypedSignature}
    [Fintype sig.PredSym] [Fintype sig.FunSym] [LinearOrder (GroundFact sig)] {Dmax k : ℕ}
    {A : TimedMSR sig} {CS : CriticalSpec sig}
    {rules : List (InstantaneousRule sig)} {critPats : List (CriticalPattern sig)}
    (hprog : A.IsProgressive) (hA : A.OffsetsBounded Dmax) (hCS : CS.OffsetsBounded Dmax)
    (hsz_inv : ∀ S S', S.FactSizeBounded k → A.LazyStep S S' → S'.FactSizeBounded k)
    (hA_list : ∀ r, r ∈ A.rules ↔ r ∈ rules) (hCS_list : ∀ cp, cp ∈ CS.patterns ↔ cp ∈ critPats) :
    FirstOrderUniformBoundedPTSSurvivability A CS Dmax k ∈
      Delta2P (encPair (encConfig sig) encUnary) := by
  let encP := encPair (encConfig sig) encUnary
  let Aset := FirstOrderUniformBoundedPTSRealizability A CS Dmax k
  let Bbad : Set (Configuration sig × ℕ) :=
    {p | p.1.FutureBounded Dmax ∧ p.1.FactSizeBounded k ∧
      ∃ (L : ℕ) (P : FiniteTrace A p.1 L),
        P.IsLazy ∧ P.tickCount ≤ p.2 ∧ CS.IsCritical (P.cfg (Fin.last L))}
  have hAset : Aset ∈ NP encP :=
    FirstOrderUniformBoundedPTSRealizability_mem_NP hprog hA hCS hsz_inv hA_list hCS_list
  have hBbad : Bbad ∈ NP encP := by
    have hnp := fo_boundedTrace_mem_NP (sig := sig) (Dmax := Dmax) (k := k) rules critPats
      (encIn := encP) Prod.fst Prod.snd
      (fst (encConfig sig) encUnary) (snd (encConfig sig) encUnary) false true
    convert hnp using 1
    ext ⟨S₀, n⟩
    simp only [Bbad, Set.mem_ofPred_eq]
    exact fo_boundedBadReachable_iff_rawTrace hprog hA hCS hsz_inv hA_list hCS_list S₀ n
  have hB : Bbadᶜ ∈ coNP encP := by
    change Bbadᶜᶜ ∈ NP encP
    simpa only [compl_compl] using hBbad
  have hmem := inter_NP_coNP_mem_Delta2P hAset hB
  convert hmem using 1
  ext ⟨S₀, n⟩
  simp only [Aset, Bbad, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_ofPred_eq,
    mem_FirstOrderUniformBoundedPTSSurvivability_iff,
    mem_FirstOrderUniformBoundedPTSRealizability_iff]
  constructor
  · rintro ⟨hfb, hsz, hsurv⟩
    have htr := (progressive_timeBoundedSurvivable_iff hprog n CS S₀).mp hsurv
    refine ⟨⟨hfb, hsz, htr.1⟩, ?_⟩
    rintro ⟨-, -, hbad⟩
    exact htr.2 hbad
  · rintro ⟨⟨hfb, hsz, hreal⟩, hnbad⟩
    refine ⟨hfb, hsz, (progressive_timeBoundedSurvivable_iff hprog n CS S₀).mpr ⟨hreal, ?_⟩⟩
    intro hbad
    exact hnbad ⟨hfb, hsz, hbad⟩

/-- **Theorem 4 (Section 5.2, `main.tex:768-771`, general first-order, fixed `n`, unconditional)**:
for every fixed `n : ℕ`, `n`-time-bounded survivability of any general finite first-order PTS lies
in `Δ₂ᵖ = P^{NP}`. -/
theorem FirstOrderBoundedPTSSurvivability_mem_Delta2P {sig : TypedSignature} [Fintype sig.PredSym]
    [Fintype sig.FunSym] [LinearOrder (GroundFact sig)] (n : ℕ) {Dmax k : ℕ}
    {A : TimedMSR sig} {CS : CriticalSpec sig}
    {rules : List (InstantaneousRule sig)} {critPats : List (CriticalPattern sig)}
    (hprog : A.IsProgressive) (hA : A.OffsetsBounded Dmax) (hCS : CS.OffsetsBounded Dmax)
    (hsz_inv : ∀ S S', S.FactSizeBounded k → A.LazyStep S S' → S'.FactSizeBounded k)
    (hA_list : ∀ r, r ∈ A.rules ↔ r ∈ rules) (hCS_list : ∀ cp, cp ∈ CS.patterns ↔ cp ∈ critPats) :
    FirstOrderBoundedPTSSurvivability n A CS Dmax k ∈ Delta2P (encConfig sig) := by
  let Aset := FirstOrderBoundedPTSRealizability n A CS Dmax k
  let Bbad : Set (Configuration sig) :=
    {S₀ | S₀.FutureBounded Dmax ∧ S₀.FactSizeBounded k ∧
      ∃ (L : ℕ) (P : FiniteTrace A S₀ L),
        P.IsLazy ∧ P.tickCount ≤ n ∧ CS.IsCritical (P.cfg (Fin.last L))}
  have hAset : Aset ∈ NP (encConfig sig) :=
    FirstOrderBoundedPTSRealizability_mem_NP n hprog hA hCS hsz_inv hA_list hCS_list
  have hBbad : Bbad ∈ NP (encConfig sig) := by
    have hnp := fo_boundedTrace_mem_NP (sig := sig) (Dmax := Dmax) (k := k) rules critPats
      (encIn := encConfig sig) id (fun _ => n) id' (const n) false true
    convert hnp using 1
    ext S₀
    simp only [Bbad, Set.mem_ofPred_eq]
    exact fo_boundedBadReachable_iff_rawTrace hprog hA hCS hsz_inv hA_list hCS_list S₀ n
  have hB : Bbadᶜ ∈ coNP (encConfig sig) := by
    change Bbadᶜᶜ ∈ NP (encConfig sig)
    simpa only [compl_compl] using hBbad
  have hmem := inter_NP_coNP_mem_Delta2P hAset hB
  convert hmem using 1
  ext S₀
  simp only [Aset, Bbad, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_ofPred_eq,
    mem_FirstOrderBoundedPTSSurvivability_iff, mem_FirstOrderBoundedPTSRealizability_iff]
  constructor
  · rintro ⟨hfb, hsz, hsurv⟩
    have htr := (progressive_timeBoundedSurvivable_iff hprog n CS S₀).mp hsurv
    refine ⟨⟨hfb, hsz, htr.1⟩, ?_⟩
    rintro ⟨-, -, hbad⟩
    exact htr.2 hbad
  · rintro ⟨⟨hfb, hsz, hreal⟩, hnbad⟩
    refine ⟨hfb, hsz, (progressive_timeBoundedSurvivable_iff hprog n CS S₀).mpr ⟨hreal, ?_⟩⟩
    intro hbad
    exact hnbad ⟨hfb, hsz, hbad⟩

end FOComplexityEngine

/-! ### Unconditional Non-Degenerate Joint-Hypothesis Non-Vacuity Witness -/

section FONonVacuity

private def bitsToNat : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 2 else 1) + 3 * bitsToNat bs

private theorem bitsToNat_inj : Function.Injective bitsToNat := by
  intro l₁ l₂ h
  induction l₁ generalizing l₂ with
  | nil =>
      cases l₂ with
      | nil => rfl
      | cons b bs =>
          simp only [bitsToNat] at h
          cases b <;> dsimp at h <;> omega
  | cons b₁ bs₁ ih =>
      cases l₂ with
      | nil =>
          simp only [bitsToNat] at h
          cases b₁ <;> dsimp at h <;> omega
      | cons b₂ bs₂ =>
          cases b₁ <;> cases b₂ <;> simp only [bitsToNat, Bool.false_eq_true, ↓reduceIte] at h
          · have htail : bitsToNat bs₁ = bitsToNat bs₂ := by omega
            simp [ih htail]
          · omega
          · omega
          · have htail : bitsToNat bs₁ = bitsToNat bs₂ := by omega
            simp [ih htail]

/-- **Intended-Domain Joint-Hypothesis Non-Vacuity Witness (Sections 4–5, Theorems 1–4)**:
there exists a finite first-order signature `sig` with a unary function symbol (`arity = 1`) and a
ternary predicate symbol (`arity = 3`), together with a non-trivial progressive `TimedMSR`,
`CriticalSpec`, numeric bound `Dmax = 1`, fact-size bound `k = 5`, and initial configuration
`S₀` satisfying every hypothesis of `FirstOrderPTSRealizability_mem_PSPACE`,
`FirstOrderPTSSurvivability_mem_PSPACE`, `FirstOrderBoundedPTSRealizability_mem_NP`,
`FirstOrderUniformBoundedPTSRealizability_mem_NP`, `FirstOrderBoundedPTSSurvivability_mem_Delta2P`,
and `FirstOrderUniformBoundedPTSSurvivability_mem_Delta2P` simultaneously, while membership in all
bounded and unbounded realizability/survivability languages holds for `S₀`. -/
theorem witness_firstOrderPTS_upper_bounds :
    ∃ (sig : TypedSignature) (_ : Fintype sig.PredSym) (_ : Fintype sig.FunSym)
      (_ : LinearOrder (GroundFact sig)) (Dmax k : ℕ)
      (A : TimedMSR sig) (CS : CriticalSpec sig)
      (rules : List (InstantaneousRule sig)) (critPats : List (CriticalPattern sig))
      (S₀ : Configuration sig),
      (∃ f : sig.FunSym, (sig.funArgSorts f).length = 1) ∧
      (∃ p : sig.PredSym, 3 ≤ (sig.predArgSorts p).length) ∧
      1 ≤ Dmax ∧ 4 ≤ k ∧
      A.IsProgressive ∧ A.OffsetsBounded Dmax ∧ CS.OffsetsBounded Dmax ∧
      (∀ S S', S.FactSizeBounded k → A.LazyStep S S' → S'.FactSizeBounded k) ∧
      (∀ r, r ∈ A.rules ↔ r ∈ rules) ∧
      (∀ cp, cp ∈ CS.patterns ↔ cp ∈ critPats) ∧
      S₀ ∈ FirstOrderPTSRealizability A CS Dmax k ∧
      S₀ ∈ FirstOrderPTSSurvivability A CS Dmax k ∧
      (∀ n : ℕ, S₀ ∈ FirstOrderBoundedPTSRealizability n A CS Dmax k ∧
        S₀ ∈ FirstOrderBoundedPTSSurvivability n A CS Dmax k) ∧
      FirstOrderPTSRealizability A CS Dmax k ∈ PSPACE (encConfig sig) ∧
      FirstOrderPTSSurvivability A CS Dmax k ∈ PSPACE (encConfig sig) ∧
      FirstOrderUniformBoundedPTSRealizability A CS Dmax k ∈
        NP (encPair (encConfig sig) encUnary) ∧
      FirstOrderUniformBoundedPTSSurvivability A CS Dmax k ∈
        Delta2P (encPair (encConfig sig) encUnary) := by
  let foWitSig : TypedSignature :=
    { SortSym := Bool
      PredSym := Bool
      FunSym := Fin 3
      predArgSorts := fun b => if b then [true, false, false] else []
      funArgSorts := fun f => if f = 2 then [true] else []
      funRetSort := fun f => if f = 0 then false else true
      timePred := false
      timePred_args := rfl }
  let instPred : Fintype foWitSig.PredSym := inferInstanceAs (Fintype Bool)
  let instFun : Fintype foWitSig.FunSym := inferInstanceAs (Fintype (Fin 3))
  let foWitFactCode : GroundFact foWitSig → ℕ :=
    fun F => bitsToNat (encRawFOFact (encodeGroundFact foWitSig F))
  have hcode_inj : Function.Injective foWitFactCode :=
    bitsToNat_inj.comp (encRawFOFact.injective.comp encodeGroundFact_injective)
  let instFactLO : LinearOrder (GroundFact foWitSig) :=
    LinearOrder.lift' foWitFactCode hcode_inj
  let foWitRule : InstantaneousRule foWitSig :=
    { varSort := fun i => if i = 0 then true else false
      timeVar := 0
      preserved := []
      consumed := [(⟨true, [.app 2 [.var 0], .var 1, .var 2]⟩, 1)]
      created := [(⟨true, [.app 2 [.var 0], .var 1, .var 2]⟩, 1)]
      guard := [TimeConstraint.ge 0 1]
      preserved_valid := by intro _ h; cases h
      consumed_valid := by
        intro p hp
        simp only [List.mem_singleton] at hp
        subst hp
        refine ⟨by simp [foWitSig], ?_⟩
        rw [PatternFact.wellTyped_mk]
        exact ⟨⟨rfl, rfl, trivial⟩, rfl, rfl, trivial⟩
      created_valid := by
        intro p hp
        simp only [List.mem_singleton] at hp
        subst hp
        refine ⟨by simp [foWitSig], ?_⟩
        rw [PatternFact.wellTyped_mk]
        exact ⟨⟨rfl, rfl, trivial⟩, rfl, rfl, trivial⟩
      guard_vars_bound := by
        intro c hc
        simp only [List.mem_singleton] at hc
        subst hc
        refine ⟨Or.inl rfl, Or.inr (Or.inr ?_)⟩
        exact ⟨(⟨true, [.app 2 [.var 0], .var 1, .var 2]⟩, 1), by simp, rfl⟩ }
  let foWitCritPat : CriticalPattern foWitSig :=
    { varSort := fun _ => false
      facts := [(⟨true, [.app 1 [], .app 0 [], .app 0 []]⟩, 1)]
      guard := []
      facts_wellTyped := by
        intro p hp
        simp only [List.mem_singleton] at hp
        subst hp
        rw [PatternFact.wellTyped_mk]
        exact ⟨⟨rfl, trivial⟩, ⟨rfl, trivial⟩, ⟨rfl, trivial⟩, trivial⟩
      guard_vars_bound := by intro _ h; cases h }
  let foWitFact0 : GroundFact foWitSig :=
    ⟨true, [.app 2 [.app 1 []], .app 0 [], .app 0 []]⟩
  let foWitInit : Configuration foWitSig :=
    { globalTime := 0
      body := {⟨foWitFact0, 0⟩}
      body_nonTime := by
        intro tf htf
        simp only [Multiset.mem_singleton] at htf
        subst htf
        simp [foWitFact0, foWitSig]
      body_wellTyped := by
        intro tf htf
        simp only [Multiset.mem_singleton] at htf
        subst htf
        rw [GroundFact.wellTyped_mk]
        exact ⟨⟨rfl, ⟨rfl, trivial⟩, trivial⟩, ⟨rfl, trivial⟩, ⟨rfl, trivial⟩, trivial⟩ }
  let A : TimedMSR foWitSig := { rules := {foWitRule} }
  let CS : CriticalSpec foWitSig := { patterns := {foWitCritPat} }
  have hprog : A.IsProgressive := by
    refine ⟨?_, ?_⟩
    · intro r hr
      simp only [A, Set.mem_singleton_iff] at hr
      subst hr
      rfl
    · intro r hr
      simp only [A, Set.mem_singleton_iff] at hr
      subst hr
      refine ⟨⟨(⟨true, [.app 2 [.var 0], .var 1, .var 2]⟩, 1), by simp [foWitRule], by omega⟩,
        ?_⟩
      intro f hf
      simp only [foWitRule, List.mem_singleton] at hf
      subst hf
      simp [foWitRule]
  have hA : A.OffsetsBounded 1 := by
    intro r hr
    simp only [A, Set.mem_singleton_iff] at hr
    subst hr
    refine ⟨?_, ?_⟩
    · intro x hx
      simp only [foWitRule, List.mem_singleton] at hx
      subst hx
      exact le_rfl
    · intro c hc
      simp only [foWitRule, List.mem_singleton] at hc
      subst hc
      decide
  have hCS : CS.OffsetsBounded 1 := by
    intro cp hcp c hc
    simp only [CS, Set.mem_singleton_iff] at hcp
    subst hcp
    cases hc
  have hstep_facts : ∀ {S S' : Configuration foWitSig}, A.Step S S' →
      ∀ tf' ∈ S'.body, ∃ tf ∈ S.body, tf'.fact = tf.fact := by
    intro S S' hstep tf' htf'
    rcases hstep with rfl | ⟨r, hr, hap⟩
    · exact ⟨tf', htf', rfl⟩
    · simp only [A, Set.mem_singleton_iff] at hr
      subst hr
      rcases hap with ⟨σ, τ, rest, _, _, _, _, hS, -, hS'⟩
      rw [hS'] at htf'
      change tf' ∈ rest + Multiset.ofList (InstantaneousRule.instCreated σ S.globalTime
        [(⟨true, [.app 2 [.var 0], .var 1, .var 2]⟩, 1)]) at htf'
      rw [InstantaneousRule.instCreated_cons, InstantaneousRule.instCreated_nil,
        PatternFact.subst_mk, Term.substList_eq_map, Multiset.coe_singleton, Multiset.mem_add,
        Multiset.mem_singleton] at htf'
      rcases htf' with hrest | rfl
      · refine ⟨tf', ?_, rfl⟩
        rw [hS]
        exact Multiset.mem_add.mpr (Or.inr hrest)
      · refine ⟨⟨⟨true, [.app 2 [σ 0], σ 1, σ 2]⟩, τ 1⟩, ?_, ?_⟩
        · rw [hS]
          refine Multiset.mem_add.mpr (Or.inl ?_)
          rw [Multiset.mem_coe, InstantaneousRule.mem_instPre_iff]
          refine ⟨(⟨true, [.app 2 [.var 0], .var 1, .var 2]⟩, 1), ?_, ?_⟩
          · simp [foWitRule]
          · simp [PatternFact.subst_mk, Term.substList_eq_map]
        · simp only [List.map_cons, List.map_nil, Term.subst_app, Term.subst_var,
            Term.substList_eq_map]
  have hsz_inv : ∀ S S', S.FactSizeBounded 5 → A.LazyStep S S' → S'.FactSizeBounded 5 := by
    intro S S' hsz hlazy tf' htf'
    rw [Configuration.mem_toMultiset_iff] at htf'
    rcases htf' with rfl | hbody'
    · simp only [GroundFact.size_time]; omega
    · rcases hstep_facts hlazy.toStep tf' hbody' with ⟨tf, htf, hfeq⟩
      rw [hfeq]
      exact hsz tf ((Configuration.mem_toMultiset_iff S tf).mpr (Or.inr htf))
  have hA_list : ∀ r, r ∈ A.rules ↔ r ∈ [foWitRule] := by
    intro r; simp [A]
  have hCS_list : ∀ cp, cp ∈ CS.patterns ↔ cp ∈ [foWitCritPat] := by
    intro cp; simp [CS]
  have hfb₀ : foWitInit.FutureBounded 1 := by
    intro tf htf
    simp only [foWitInit, Multiset.mem_singleton] at htf
    subst htf
    decide
  have hsz₀ : foWitInit.FactSizeBounded 5 := by
    intro tf htf
    rw [Configuration.mem_toMultiset_iff] at htf
    rcases htf with rfl | hbody
    · simp only [GroundFact.size_time]; omega
    · simp only [foWitInit, Multiset.mem_singleton] at hbody
      subst hbody
      simp only [foWitFact0, GroundFact.size_eq_succ_sizeList, GroundTerm.sizeList_cons,
        GroundTerm.sizeList_nil]
      decide
  have hstep_only0 : ∀ {S S' : Configuration foWitSig}, A.Step S S' →
      (∀ tf ∈ S.body, tf.fact = foWitFact0) → ∀ tf' ∈ S'.body, tf'.fact = foWitFact0 := by
    intro S S' hstep hS tf' htf'
    rcases hstep_facts hstep tf' htf' with ⟨tf, htf, hfeq⟩
    rw [hfeq]
    exact hS tf htf
  have hnot_crit_only0 : ∀ {S : Configuration foWitSig},
      (∀ tf ∈ S.body, tf.fact = foWitFact0) → ¬ CS.IsCritical S := by
    intro S hS ⟨cp, hcp, σ, τ, _, _, hle⟩
    simp only [CS, Set.mem_singleton_iff] at hcp
    subst hcp
    have hmem : (⟨⟨true, [.app 1 [], .app 0 [], .app 0 []]⟩, τ 1⟩ :
        TimestampedFact (GroundFact foWitSig)) ∈ S.toMultiset := by
      apply Multiset.mem_of_le hle
      rw [Multiset.mem_coe, InstantaneousRule.mem_instPre_iff]
      refine ⟨(⟨true, [.app 1 [], .app 0 [], .app 0 []]⟩, 1), ?_, ?_⟩
      · simp [foWitCritPat]
      · simp [PatternFact.subst_mk, Term.substList_eq_map]
    rw [Configuration.mem_toMultiset_iff] at hmem
    rcases hmem with htime | hbody
    · have hp := congrArg (fun x => x.fact.pred) htime
      rw [GroundFact.time_pred] at hp
      simp [foWitSig] at hp
    · have hfeq := hS _ hbody
      have hargs := congrArg GroundFact.args hfeq
      simp only [foWitFact0, List.cons.injEq] at hargs
      have hhd := congrArg (fun t => match t with | .app f _ => f) hargs.1
      exact absurd hhd (by decide)
  have htrace_only0 : ∀ {L : ℕ} (P : FiniteTrace A foWitInit L) (i : Fin (L + 1)),
      ∀ tf ∈ (P.cfg i).body, tf.fact = foWitFact0 := by
    intro L P i
    induction i using Fin.induction with
    | zero =>
        intro tf htf
        rw [P.start_eq] at htf
        simp only [foWitInit, Multiset.mem_singleton] at htf
        subst htf
        rfl
    | succ j ih => exact hstep_only0 (P.step_valid j) ih
  have hinf_only0 : ∀ (Q : InfTrace A foWitInit) (i : ℕ),
      ∀ tf ∈ (Q.cfg i).body, tf.fact = foWitFact0 := by
    intro Q i
    induction i with
    | zero =>
        intro tf htf
        rw [Q.start_eq] at htf
        simp only [foWitInit, Multiset.mem_singleton] at htf
        subst htf
        rfl
    | succ k ih => exact hstep_only0 (Q.step_valid k) ih
  have hreal : Realizable A CS foWitInit := by
    let P₀ : FiniteTrace A foWitInit 0 :=
      { cfg := fun _ => foWitInit, start_eq := rfl, step_valid := fun i => Fin.elim0 i }
    rcases FiniteTrace.exists_inf_extension_lazy P₀ (fun i => Fin.elim0 i) with ⟨Q, hQlazy, _⟩
    refine ⟨Q, hQlazy, ?_, progressive_infTrace_timeTendsToInfty hprog Q⟩
    intro i
    exact hnot_crit_only0 (hinf_only0 Q i)
  have hsurv : Survivable A CS foWitInit := by
    refine ⟨hreal, fun Q _ => ⟨?_, progressive_infTrace_timeTendsToInfty hprog Q⟩⟩
    intro i
    exact hnot_crit_only0 (hinf_only0 Q i)
  have hbounded : ∀ n : ℕ,
      foWitInit ∈ FirstOrderBoundedPTSRealizability n A CS 1 5 ∧
      foWitInit ∈ FirstOrderBoundedPTSSurvivability n A CS 1 5 := by
    intro n
    let P₀ : FiniteTrace A foWitInit 0 :=
      { cfg := fun _ => foWitInit, start_eq := rfl, step_valid := fun i => Fin.elim0 i }
    rcases progressive_extend_lazy_to_exact_ticks hprog P₀
        (fun i => Fin.elim0 i) (Nat.zero_le n) with
      ⟨L, _, Q, hQlazy, hQticks, _⟩
    have htreal : TimeBoundedRealizable n A CS foWitInit :=
      ⟨L, Q, hQlazy, fun i => hnot_crit_only0 (htrace_only0 Q i), hQticks⟩
    have htsurv : TimeBoundedSurvivable n A CS foWitInit :=
      ⟨htreal, fun _ P _ _ i => hnot_crit_only0 (htrace_only0 P i)⟩
    exact ⟨⟨hfb₀, hsz₀, htreal⟩, ⟨hfb₀, hsz₀, htsurv⟩⟩
  refine ⟨foWitSig, instPred, instFun, instFactLO, 1, 5, A, CS,
    [foWitRule], [foWitCritPat], foWitInit, ⟨2, rfl⟩, ⟨true, by simp [foWitSig]⟩,
    le_rfl, by omega, hprog, hA, hCS, hsz_inv, hA_list, hCS_list,
    ⟨hfb₀, hsz₀, hreal⟩, ⟨hfb₀, hsz₀, hsurv⟩, hbounded,
    @FirstOrderPTSRealizability_mem_PSPACE foWitSig instPred instFun instFactLO
      1 5 A CS [foWitRule] [foWitCritPat] hprog hA hCS hsz_inv hA_list hCS_list,
    @FirstOrderPTSSurvivability_mem_PSPACE foWitSig instPred instFun instFactLO
      1 5 A CS [foWitRule] [foWitCritPat] hprog hA hCS hsz_inv hA_list hCS_list,
    @FirstOrderUniformBoundedPTSRealizability_mem_NP foWitSig instPred instFun instFactLO
      1 5 A CS [foWitRule] [foWitCritPat] hprog hA hCS hsz_inv hA_list hCS_list,
    @FirstOrderUniformBoundedPTSSurvivability_mem_Delta2P foWitSig instPred instFun instFactLO
      1 5 A CS [foWitRule] [foWitCritPat] hprog hA hCS hsz_inv hA_list hCS_list⟩

end FONonVacuity

end Papers.arxiv_1606_07886
