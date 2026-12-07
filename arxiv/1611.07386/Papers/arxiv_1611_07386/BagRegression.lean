module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Aleksandr Vasilievich Bobyl, Andrei Georgievich Zabrodskii, Mikhail Evgenievich Kompan,
Vladislav Gennadievich Malyshkin, Olga Valentinovna Novikova, Ekaterina Evgenievna Terukova, and
Dmitry Valentinovich Agafonov, "Generalized Radon--Nikodym Spectral Approach. Application to
Relaxation Dynamics Study", arXiv:1611.07386v5 (2018-07-18), https://arxiv.org/abs/1611.07386.
Original paper copyright (c) 2018 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.NumericalAnalysis.Approximation.RadonNikodymSpectral
public import Papers.arxiv_1611_07386.Moments

/-!
# Multi-Instance Bag Distribution Regression and Value-Basis Derivative Moment Matrix

This module formalizes the multi-instance bag distribution regression operators and value-basis
derivative moment matrix from
Bobyl--Zabrodskii--Kompan--Malyshkin--Novikova--Terukova--Agafonov (`arXiv:1611.07386v5`,
2018-07-18):

1. **Multi-instance bag distribution regression** (Sec. III.A, Eq. (32)): empirical bag-averaged
   features `bagFeature`, bag Gram and observable matrices `bagGramMatrix`, `bagObsMatrix`,
   symmetry, positive semidefiniteness, `[c, C]` range preservation `bag_rnApprox_bounds`, and
   spectral localization `bag_pencilEigenvalues_bounds`.
2. **Value-basis derivative moment matrix** (Sec. IV.B): `timeSeriesValBasisDiffMatrix`
   (`⟨(df/dx) Q_j(f) Q_k(f)⟩`), its symmetry, quadratic form, and positive semidefiniteness for
   nondecreasing signals.

## Main declarations

All declarations live in `namespace Papers.arxiv_1611_07386`:

* `bagFeature`, `bagFeature_def`, `bagFeature_const`, `bagGramMatrix`, `bagGramMatrix_def`,
  `bagGramMatrix_apply`, `bagObsMatrix`, `bagObsMatrix_def`, `bagObsMatrix_apply`,
  `isHermitian_bagGramMatrix`, `isHermitian_bagObsMatrix`, `dotProduct_bagGramMatrix_mulVec`,
  `dotProduct_bagObsMatrix_mulVec`, `posSemidef_bagGramMatrix`, `posSemidef_bagObsMatrix`,
  `bag_rnApprox_bounds`, `bag_pencilEigenvalues_bounds`.
* `timeSeriesValBasisDiffMatrix`, `timeSeriesValBasisDiffMatrix_def`,
  `timeSeriesValBasisDiffMatrix_apply`, `isHermitian_timeSeriesValBasisDiffMatrix`,
  `dotProduct_timeSeriesValBasisDiffMatrix_mulVec`, `posSemidef_timeSeriesValBasisDiffMatrix`.

## Source correspondence

`arXiv:1611.07386v5` (2018-07-18):
* Sec. III.A, Eq. (32): `bagFeature`, `bagGramMatrix`, `bagObsMatrix`, `bag_rnApprox_bounds`,
  `bag_pencilEigenvalues_bounds`.
* Sec. IV.B (value-basis moments): `timeSeriesValBasisDiffMatrix`,
  `isHermitian_timeSeriesValBasisDiffMatrix`, `posSemidef_timeSeriesValBasisDiffMatrix`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_1611_07386

section BagDistributionRegression

/-- Empirical bag-averaged basis feature `Q̄_k(bag) = (∑_{r=0}^{N-1} Q_k(bag_r)) / N` for a bag
`bag : Fin N → X` of `N` realizations. -/
@[expose] noncomputable def bagFeature {ι X : Type*} {N : ℕ} (Q : ι → X → ℝ) (bag : Fin N → X)
    (k : ι) : ℝ :=
  (∑ r : Fin N, Q k (bag r)) / (N : ℝ)

/-- Definitional unfolding of `bagFeature`. -/
theorem bagFeature_def {ι X : Type*} {N : ℕ} (Q : ι → X → ℝ) (bag : Fin N → X) (k : ι) :
    bagFeature Q bag k = (∑ r : Fin N, Q k (bag r)) / (N : ℝ) := rfl

/-- Evaluating `bagFeature` on a constant basis component `a` over a nonempty bag (`N ≠ 0`)
returns `a`. -/
theorem bagFeature_const {ι X : Type*} {N : ℕ} (hN : N ≠ 0) (a : ℝ) (bag : Fin N → X) (k : ι) :
    bagFeature (fun _ _ ↦ a) bag k = a := by
  rw [bagFeature_def, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_div_cancel_left₀ a (Nat.cast_ne_zero.mpr hN)

/-- Multi-instance bag Gram matrix `G_{jk} = ∑_{l=0}^{M-1} w_l * Q̄_j(bags_l) * Q̄_k(bags_l)`
for `M` bags of `N` realizations with weights `w : Fin M → ℝ`. -/
@[expose] noncomputable def bagGramMatrix {ι X : Type*} {M N : ℕ} (bags : Fin M → Fin N → X)
    (w : Fin M → ℝ) (Q : ι → X → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun j k ↦ ∑ l : Fin M, w l * bagFeature Q (bags l) j * bagFeature Q (bags l) k

/-- Definitional unfolding of `bagGramMatrix`. -/
theorem bagGramMatrix_def {ι X : Type*} {M N : ℕ} (bags : Fin M → Fin N → X) (w : Fin M → ℝ)
    (Q : ι → X → ℝ) :
    bagGramMatrix bags w Q =
      Matrix.of fun j k ↦
        ∑ l : Fin M, w l * bagFeature Q (bags l) j * bagFeature Q (bags l) k := rfl

@[scoped simp]
theorem bagGramMatrix_apply {ι X : Type*} {M N : ℕ} (bags : Fin M → Fin N → X) (w : Fin M → ℝ)
    (Q : ι → X → ℝ) (j k : ι) :
    bagGramMatrix bags w Q j k =
      ∑ l : Fin M, w l * bagFeature Q (bags l) j * bagFeature Q (bags l) k := rfl

/-- Multi-instance bag observable moment matrix `M_{jk} = ∑_{l=0}^{M-1} w_l * f_l * Q̄_j(bags_l)
* Q̄_k(bags_l)` mapping `M` bags to scalar targets `f : Fin M → ℝ` with weights `w : Fin M → ℝ`. -/
@[expose] noncomputable def bagObsMatrix {ι X : Type*} {M N : ℕ} (bags : Fin M → Fin N → X)
    (f w : Fin M → ℝ) (Q : ι → X → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun j k ↦ ∑ l : Fin M, w l * f l * bagFeature Q (bags l) j * bagFeature Q (bags l) k

/-- Definitional unfolding of `bagObsMatrix`. -/
theorem bagObsMatrix_def {ι X : Type*} {M N : ℕ} (bags : Fin M → Fin N → X) (f w : Fin M → ℝ)
    (Q : ι → X → ℝ) :
    bagObsMatrix bags f w Q =
      Matrix.of fun j k ↦
        ∑ l : Fin M, w l * f l * bagFeature Q (bags l) j * bagFeature Q (bags l) k := rfl

@[scoped simp]
theorem bagObsMatrix_apply {ι X : Type*} {M N : ℕ} (bags : Fin M → Fin N → X) (f w : Fin M → ℝ)
    (Q : ι → X → ℝ) (j k : ι) :
    bagObsMatrix bags f w Q j k =
      ∑ l : Fin M, w l * f l * bagFeature Q (bags l) j * bagFeature Q (bags l) k := rfl

/-- Symmetry of `bagGramMatrix`. -/
theorem isHermitian_bagGramMatrix {ι X : Type*} {M N : ℕ} (bags : Fin M → Fin N → X)
    (w : Fin M → ℝ) (Q : ι → X → ℝ) :
    (bagGramMatrix bags w Q).IsHermitian := by
  ext j k
  simp only [Matrix.conjTranspose_apply, star_trivial, bagGramMatrix_apply]
  refine Finset.sum_congr rfl fun l _ ↦ by ring

/-- Symmetry of `bagObsMatrix`. -/
theorem isHermitian_bagObsMatrix {ι X : Type*} {M N : ℕ} (bags : Fin M → Fin N → X)
    (f w : Fin M → ℝ) (Q : ι → X → ℝ) :
    (bagObsMatrix bags f w Q).IsHermitian := by
  ext j k
  simp only [Matrix.conjTranspose_apply, star_trivial, bagObsMatrix_apply]
  refine Finset.sum_congr rfl fun l _ ↦ by ring

private lemma dotProduct_weighted_sum_sq {ι α : Type*} [Fintype ι] [Fintype α]
    (weight : α → ℝ) (feat : α → ι → ℝ) (v : ι → ℝ) :
    dotProduct v ((Matrix.of fun j k ↦ ∑ l : α, weight l * feat l j * feat l k) *ᵥ v) =
      ∑ l : α, weight l * (∑ j : ι, v j * feat l j) ^ 2 := by
  rw [dotProduct]
  calc ∑ j : ι, v j * ((Matrix.of fun j k ↦ ∑ l : α, weight l * feat l j * feat l k) *ᵥ v) j
      = ∑ j : ι, ∑ k : ι, ∑ l : α, weight l * ((v j * feat l j) * (v k * feat l k)) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp only [Matrix.of_apply, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ ↦ by ring
    _ = ∑ j : ι, ∑ l : α, ∑ k : ι, weight l * ((v j * feat l j) * (v k * feat l k)) := by
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
    _ = ∑ l : α, ∑ j : ι, ∑ k : ι, weight l * ((v j * feat l j) * (v k * feat l k)) :=
          Finset.sum_comm
    _ = ∑ l : α, weight l * (∑ j : ι, v j * feat l j) ^ 2 := by
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [sq, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]

/-- Quadratic form of `bagGramMatrix`: `vᵀ G v = ∑ l, w_l * (∑ j, v_j Q̄_j(bags_l))^2`. -/
theorem dotProduct_bagGramMatrix_mulVec {ι X : Type*} [Fintype ι] {M N : ℕ}
    (bags : Fin M → Fin N → X) (w : Fin M → ℝ) (Q : ι → X → ℝ) (v : ι → ℝ) :
    dotProduct v (bagGramMatrix bags w Q *ᵥ v) =
      ∑ l : Fin M, w l * (∑ j : ι, v j * bagFeature Q (bags l) j) ^ 2 :=
  dotProduct_weighted_sum_sq w (fun l j ↦ bagFeature Q (bags l) j) v

/-- Quadratic form of `bagObsMatrix`: `vᵀ M_f v = ∑ l, w_l * f_l * (∑ j, v_j Q̄_j(bags_l))^2`. -/
theorem dotProduct_bagObsMatrix_mulVec {ι X : Type*} [Fintype ι] {M N : ℕ}
    (bags : Fin M → Fin N → X) (f w : Fin M → ℝ) (Q : ι → X → ℝ) (v : ι → ℝ) :
    dotProduct v (bagObsMatrix bags f w Q *ᵥ v) =
      ∑ l : Fin M, w l * f l * (∑ j : ι, v j * bagFeature Q (bags l) j) ^ 2 :=
  dotProduct_weighted_sum_sq (fun l ↦ w l * f l) (fun l j ↦ bagFeature Q (bags l) j) v

/-- Positive semidefiniteness of `bagGramMatrix` for nonnegative bag weights `w ≥ 0`. -/
theorem posSemidef_bagGramMatrix {ι X : Type*} [Finite ι] {M N : ℕ}
    (bags : Fin M → Fin N → X) {w : Fin M → ℝ} (hw : ∀ l, 0 ≤ w l) (Q : ι → X → ℝ) :
    (bagGramMatrix bags w Q).PosSemidef := by
  let _ : Fintype ι := Fintype.ofFinite ι
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    ⟨isHermitian_bagGramMatrix bags w Q, fun v ↦ ?_⟩
  simp only [star_trivial, dotProduct_bagGramMatrix_mulVec]
  exact Finset.sum_nonneg fun l _ ↦ mul_nonneg (hw l) (sq_nonneg _)

/-- Positive semidefiniteness of `bagObsMatrix` for nonnegative bag weights `w ≥ 0` and
nonnegative bag labels `f ≥ 0`. -/
theorem posSemidef_bagObsMatrix {ι X : Type*} [Finite ι] {M N : ℕ}
    (bags : Fin M → Fin N → X) {f w : Fin M → ℝ} (hf : ∀ l, 0 ≤ f l) (hw : ∀ l, 0 ≤ w l)
    (Q : ι → X → ℝ) :
    (bagObsMatrix bags f w Q).PosSemidef := by
  let _ : Fintype ι := Fintype.ofFinite ι
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    ⟨isHermitian_bagObsMatrix bags f w Q, fun v ↦ ?_⟩
  simp only [star_trivial, dotProduct_bagObsMatrix_mulVec]
  exact Finset.sum_nonneg fun l _ ↦ mul_nonneg (mul_nonneg (hw l) (hf l)) (sq_nonneg _)

private lemma bag_loewner_bounds {ι X : Type*} [Fintype ι] {M N : ℕ}
    (bags : Fin M → Fin N → X) {f w : Fin M → ℝ} {c C : ℝ} (hw : ∀ l, 0 ≤ w l)
    (hlo : ∀ l, c ≤ f l) (hhi : ∀ l, f l ≤ C) (Q : ι → X → ℝ) (v : ι → ℝ) :
    c * dotProduct v (bagGramMatrix bags w Q *ᵥ v) ≤
        dotProduct v (bagObsMatrix bags f w Q *ᵥ v) ∧
      dotProduct v (bagObsMatrix bags f w Q *ᵥ v) ≤
        C * dotProduct v (bagGramMatrix bags w Q *ᵥ v) := by
  rw [dotProduct_bagGramMatrix_mulVec, dotProduct_bagObsMatrix_mulVec, Finset.mul_sum,
    Finset.mul_sum]
  constructor <;> refine Finset.sum_le_sum fun l _ ↦ ?_
  · have hnn : 0 ≤ w l * (∑ j : ι, v j * bagFeature Q (bags l) j) ^ 2 :=
      mul_nonneg (hw l) (sq_nonneg _)
    linarith [mul_le_mul_of_nonneg_right (hlo l) hnn]
  · have hnn : 0 ≤ w l * (∑ j : ι, v j * bagFeature Q (bags l) j) ^ 2 :=
      mul_nonneg (hw l) (sq_nonneg _)
    linarith [mul_le_mul_of_nonneg_right (hhi l) hnn]

/-- **Range preservation `[c, C]` for multi-instance bag Radon--Nikodym regression**: if `w ≥
0`, `c ≤ f_l ≤ C` for all bags `l`, and `bagGramMatrix` is positive definite, then for every
query bag `yBag : Fin N → X` with nonzero feature vector, `rnApprox` lies in `[c, C]`. -/
theorem bag_rnApprox_bounds {ι X : Type*} [Fintype ι] [DecidableEq ι] {M N : ℕ}
    (bags : Fin M → Fin N → X) {f w : Fin M → ℝ} {c C : ℝ} (hw : ∀ l, 0 ≤ w l)
    (hlo : ∀ l, c ≤ f l) (hhi : ∀ l, f l ≤ C) {Q : ι → X → ℝ}
    (hG : (bagGramMatrix bags w Q).PosDef) {yBag : Fin N → X}
    (hy : ∃ k : ι, bagFeature Q yBag k ≠ 0) :
    c ≤ Matrix.rnApprox (bagObsMatrix bags f w Q) (bagGramMatrix bags w Q)
        (fun k bag ↦ bagFeature Q bag k) yBag ∧
      Matrix.rnApprox (bagObsMatrix bags f w Q) (bagGramMatrix bags w Q)
        (fun k bag ↦ bagFeature Q bag k) yBag ≤ C :=
  ⟨Matrix.le_rnApprox_of_loewner hG
      (fun v ↦ (bag_loewner_bounds bags hw hlo hhi Q v).1) (fun k bag ↦ bagFeature Q bag k) hy,
   Matrix.rnApprox_le_of_loewner hG
      (fun v ↦ (bag_loewner_bounds bags hw hlo hhi Q v).2) (fun k bag ↦ bagFeature Q bag k) hy⟩

/-- **Spectral optimization bounds for multi-instance bag distribution regression**: when `w ≥
0`, `c ≤ f_l ≤ C`, and `bagGramMatrix` is positive definite, every generalized eigenvalue of
`(bagObsMatrix, bagGramMatrix)` lies in `[c, C]`. -/
theorem bag_pencilEigenvalues_bounds {ι X : Type*} [Fintype ι] [DecidableEq ι] {M N : ℕ}
    (bags : Fin M → Fin N → X) {f w : Fin M → ℝ} {c C : ℝ} (hw : ∀ l, 0 ≤ w l)
    (hlo : ∀ l, c ≤ f l) (hhi : ∀ l, f l ≤ C) {Q : ι → X → ℝ}
    (hG : (bagGramMatrix bags w Q).PosDef) (i : ι) :
    c ≤ Matrix.pencilEigenvalues (isHermitian_bagObsMatrix bags f w Q) hG i ∧
      Matrix.pencilEigenvalues (isHermitian_bagObsMatrix bags f w Q) hG i ≤ C := by
  set hL := isHermitian_bagObsMatrix bags f w Q
  set vi := Matrix.pencilEigenvector hL hG i
  have hvi_norm : dotProduct vi (bagGramMatrix bags w Q *ᵥ vi) = 1 := by
    have h := Matrix.dotProduct_pencilEigenvector_mulVec_right hL hG i i
    rwa [ite_eq_left rfl] at h
  have hvi_left : dotProduct vi (bagObsMatrix bags f w Q *ᵥ vi) =
      Matrix.pencilEigenvalues hL hG i := by
    have h := Matrix.dotProduct_pencilEigenvector_mulVec_left hL hG i i
    rwa [ite_eq_left rfl] at h
  have hbounds := bag_loewner_bounds bags hw hlo hhi Q vi
  rw [hvi_norm, mul_one, mul_one, hvi_left] at hbounds
  exact hbounds

end BagDistributionRegression

section ValueBasisDiffMatrix

/-- Discrete derivative moment matrix evaluated in the value-argument basis `Q_j(f(x_l))`:
`D^{val}_{jk} = ⟨(df/dx) Q_j(f) Q_k(f)⟩ = ∑_{l=1}^M Q_j(f_l) Q_k(f_l) (f_l - f_{l-1}) ω(x_l)`. -/
@[expose] def timeSeriesValBasisDiffMatrix {M n : ℕ} (x f : Fin (M + 1) → ℝ) (ω : ℝ → ℝ)
    (Q : Fin n → ℝ → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun j k ↦ timeSeriesValBasisDiffMoment x f ω (fun u ↦ Q j u * Q k u)

/-- Definitional unfolding of `timeSeriesValBasisDiffMatrix`. -/
theorem timeSeriesValBasisDiffMatrix_def {M n : ℕ} (x f : Fin (M + 1) → ℝ) (ω : ℝ → ℝ)
    (Q : Fin n → ℝ → ℝ) :
    timeSeriesValBasisDiffMatrix x f ω Q =
      Matrix.of fun j k ↦ timeSeriesValBasisDiffMoment x f ω (fun u ↦ Q j u * Q k u) := rfl

@[scoped simp]
theorem timeSeriesValBasisDiffMatrix_apply {M n : ℕ} (x f : Fin (M + 1) → ℝ) (ω : ℝ → ℝ)
    (Q : Fin n → ℝ → ℝ) (j k : Fin n) :
    timeSeriesValBasisDiffMatrix x f ω Q j k =
      timeSeriesValBasisDiffMoment x f ω (fun u ↦ Q j u * Q k u) := rfl

/-- Symmetry of `timeSeriesValBasisDiffMatrix`. -/
theorem isHermitian_timeSeriesValBasisDiffMatrix {M n : ℕ} (x f : Fin (M + 1) → ℝ) (ω : ℝ → ℝ)
    (Q : Fin n → ℝ → ℝ) :
    (timeSeriesValBasisDiffMatrix x f ω Q).IsHermitian := by
  ext j k
  simp only [Matrix.conjTranspose_apply, star_trivial, timeSeriesValBasisDiffMatrix_apply,
    timeSeriesValBasisDiffMoment_def]
  refine Finset.sum_congr rfl fun l _ ↦ by ring

/-- Quadratic form of `timeSeriesValBasisDiffMatrix`: `vᵀ D^{val} v = ∑ l, (f_{l+1} - f_l) *
ω(x_{l+1}) * (∑ j, v_j Q_j(f_{l+1}))^2`. -/
theorem dotProduct_timeSeriesValBasisDiffMatrix_mulVec {M n : ℕ} (x f : Fin (M + 1) → ℝ)
    (ω : ℝ → ℝ) (Q : Fin n → ℝ → ℝ) (v : Fin n → ℝ) :
    dotProduct v (timeSeriesValBasisDiffMatrix x f ω Q *ᵥ v) =
      ∑ l : Fin M, (f l.succ - f l.castSucc) * ω (x l.succ) *
        (∑ j : Fin n, v j * Q j (f l.succ)) ^ 2 := by
  have heq : timeSeriesValBasisDiffMatrix x f ω Q =
      Matrix.of fun j k ↦
        ∑ l : Fin M, ((f l.succ - f l.castSucc) * ω (x l.succ)) *
          Q j (f l.succ) * Q k (f l.succ) := by
    ext j k
    simp only [timeSeriesValBasisDiffMatrix_apply, timeSeriesValBasisDiffMoment_def,
      Matrix.of_apply]
    refine Finset.sum_congr rfl fun l _ ↦ by ring
  rw [heq]
  exact dotProduct_weighted_sum_sq
    (fun l : Fin M ↦ (f l.succ - f l.castSucc) * ω (x l.succ))
    (fun l j ↦ Q j (f l.succ)) v

/-- Positive semidefiniteness of `timeSeriesValBasisDiffMatrix` for nondecreasing signal `f` and
nonnegative weight `ω ≥ 0`. -/
theorem posSemidef_timeSeriesValBasisDiffMatrix {M n : ℕ} (x : Fin (M + 1) → ℝ)
    {f : Fin (M + 1) → ℝ} (hf : Monotone f) {ω : ℝ → ℝ} (hω : ∀ t, 0 ≤ ω t)
    (Q : Fin n → ℝ → ℝ) :
    (timeSeriesValBasisDiffMatrix x f ω Q).PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    ⟨isHermitian_timeSeriesValBasisDiffMatrix x f ω Q, fun v ↦ ?_⟩
  simp only [star_trivial, dotProduct_timeSeriesValBasisDiffMatrix_mulVec]
  refine Finset.sum_nonneg fun l _ ↦ ?_
  have hdf : 0 ≤ f l.succ - f l.castSucc := sub_nonneg.mpr (hf (Fin.castSucc_le_succ l))
  exact mul_nonneg (mul_nonneg hdf (hω _)) (sq_nonneg _)

end ValueBasisDiffMatrix

end Papers.arxiv_1611_07386
