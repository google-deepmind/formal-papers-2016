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

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Polynomial Basis Multiplication, Rational Order, and Extremal Eigenpolynomial Roots

This module formalizes the polynomial-basis structure theorems, rational-polynomial order and
asymptotic finiteness properties, derivative-interpolation non-commutation witnesses, and extremal
eigenpolynomial root-simplicity theorems from
Bobyl--Zabrodskii--Kompan--Malyshkin--Novikova--Terukova--Agafonov (`arXiv:1611.07386v5`,
2018-07-18):

1. **General degree-graded polynomial basis multiplication** (Sec. II, Eq. (5) & App. A): for any
   degree-graded polynomial sequence `P : ℕ → ℝ[X]` with `(P k).natDegree = k` and `P 0 ≠ 0`
   (covering monomial, Chebyshev, Legendre, Laguerre, and Hermite bases simultaneously), every
   polynomial of degree at most `m` expands constructively in `{P 0, ..., P m}`, yielding basis
   multiplication coefficients `c_l^{jk}` satisfying
   `P_j(x) P_k(x) = ∑_{l=0}^{j+k} c_l^{jk} P_l(x)`.
2. **Order `2n - 2` rational-polynomial representation & finite limit at `±∞`** (Sec. II, Eq. (7)
   & Sec. II.A): `Matrix.rnApprox ML MR` is the ratio of `rnNumPoly ML MR P` (degree `≤ 2n - 2`,
   and exact degree `2n - 2` for positive-definite `ML`) and `rnDenPoly MR P` (exact degree
   `2n - 2` and strictly positive everywhere), with common finite real limits as `y → +∞` and
   `y → -∞`.
3. **Non-commutation of interpolation and differentiation** (Sec. II, following Eq. (9)): explicit
   proof on `[-1, 1]` for `f(x) = x^3`, `f'(x) = 3 x^2`, `n = 2`, and monomial basis `![1, x]` that
   differentiating the `f`-interpolant at `0` disagrees with directly interpolating `f'` at `0` for
   both least squares (`3 / 5 ≠ 1`) and Radon--Nikodym (`6 / 5 ≠ 1`).
4. **1D extremal eigenpolynomial `n - 1` simple real distinct roots & sharpness witnesses**
   (Sec. III.A, following Eq. (27)): for any Hankel-type polynomial moment pencil `(ML, MR)` on a
   basis spanning `Polynomial.degreeLT ℝ n`, a simple global minimum (or maximum) eigenpolynomial
   splits over `ℝ` with `ψ.natDegree` simple distinct real roots (and `n - 1` when `ψ.natDegree =
   n - 1`); paired with an explicit `n = 2` off-support root witness (`2 ∉ [-1, 1]`) and explicit
   counterexamples showing necessity of both simple extremal eigenvalue and `natDegree = n - 1`.

## Main declarations

All declarations live in `namespace Papers.arxiv_1611_07386`:

* `degreeGradedExpand`, `eq_sum_degreeGradedExpand_of_natDegree_le`, `degreeGradedMulCoeff`,
  `mul_eq_sum_degreeGradedMulCoeff`, `hasBasisMulCoeff_degreeGradedMulCoeff`,
  `exists_hasBasisMulCoeff_of_natDegree_eq`, `span_range_eq_degreeLT_of_natDegree_eq`.
* `rnNumPoly`, `rnNumPoly_def`, `eval_rnNumPoly`, `rnDenPoly`, `rnDenPoly_def`, `eval_rnDenPoly`,
  `rnApprox_poly_eq_div`, `rnNumPoly_mem_degreeLE`, `rnDenPoly_mem_degreeLE`,
  `eval_rnDenPoly_pos`, `coeff_rnDenPoly_top_eq`, `natDegree_rnDenPoly_eq`,
  `natDegree_rnNumPoly_eq_of_posDef`, `tendsto_rnApprox_poly_atTop`,
  `tendsto_rnApprox_poly_atBot`, `exists_tendsto_rnApprox_poly_atTop_atBot`.
* `deriv_lsApprox_cubic_zero_eq`, `lsApprox_deriv_cubic_zero_eq`,
  `deriv_lsApprox_ne_lsApprox_deriv`, `deriv_rnApprox_cubic_zero_eq`,
  `rnApprox_deriv_cubic_zero_eq`, `deriv_rnApprox_ne_rnApprox_deriv`,
  `interp_deriv_noncommutation_cubic`.
* `isHermitian_linearMap_momentMatrix`, `extremalEigenpoly_splits_nodup_of_simple_min`,
  `extremalEigenpoly_splits_nodup_of_simple_max`, `extremalEigenpoly_splits_nodup_of_min`,
  `extremalEigenpoly_splits_nodup_of_max`, `extremalEigenpoly_off_support_witness`,
  `extremalEigenpoly_deg_lt_counterexample`, `extremalEigenpoly_nonSimple_counterexample`.

## Source correspondence

`arXiv:1611.07386v5` (2018-07-18):
* Sec. II, Eq. (5) & App. A: `degreeGradedMulCoeff`, `hasBasisMulCoeff_degreeGradedMulCoeff`,
  `exists_hasBasisMulCoeff_of_natDegree_eq`.
* Sec. II, Eq. (7) & Sec. II.A: `rnNumPoly`, `rnDenPoly`, `rnApprox_poly_eq_div`,
  `rnNumPoly_mem_degreeLE`, `rnDenPoly_mem_degreeLE`, `natDegree_rnDenPoly_eq`,
  `natDegree_rnNumPoly_eq_of_posDef`, `tendsto_rnApprox_poly_atTop`,
  `tendsto_rnApprox_poly_atBot`, `exists_tendsto_rnApprox_poly_atTop_atBot`.
* Sec. II (following Eq. (9)): `deriv_lsApprox_ne_lsApprox_deriv`,
  `deriv_rnApprox_ne_rnApprox_deriv`, `interp_deriv_noncommutation_cubic`.
* Sec. III.A (following Eq. (27)): `extremalEigenpoly_splits_nodup_of_simple_min`,
  `extremalEigenpoly_splits_nodup_of_simple_max`, `extremalEigenpoly_splits_nodup_of_min`,
  `extremalEigenpoly_splits_nodup_of_max`, `extremalEigenpoly_off_support_witness`,
  `extremalEigenpoly_deg_lt_counterexample`, `extremalEigenpoly_nonSimple_counterexample`.
-/

public section

open scoped Matrix Polynomial Topology

namespace Papers.arxiv_1611_07386

private lemma contMomentMatrix_apply_aux {n : ℕ} (a b : ℝ) (g : ℝ → ℝ) (Q : Fin n → ℝ → ℝ)
    (j k : Fin n) :
    contMomentMatrix a b g Q j k = ∫ x in a..b, g x * Q j x * Q k x := rfl

private lemma integral_pow_symm_unit (k : ℕ) :
    ∫ x in (-1 : ℝ)..1, x ^ k = ((1 : ℝ) ^ (k + 1) - (-1 : ℝ) ^ (k + 1)) / (k + 1 : ℝ) := by
  have hk_ne : (k + 1 : ℝ) ≠ 0 := by positivity
  have hd : ∀ x ∈ Set.uIcc (-1 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ t ^ (k + 1) / (k + 1 : ℝ)) (x ^ k) x := by
    intro x _
    convert (hasDerivAt_pow (k + 1) x).div_const (k + 1 : ℝ) using 1
    have hcast : ((k + 1 : ℕ) : ℝ) = (k + 1 : ℝ) := by push_cast; rfl
    rw [Nat.add_sub_cancel, hcast, mul_div_cancel_left₀ _ hk_ne]
  have hint := (continuous_pow k).intervalIntegrable (μ := MeasureTheory.volume) (-1) 1
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint).trans (sub_div _ _ _).symm

private lemma contGram_finTwo_eq :
    contMomentMatrix (-1) 1 (fun _ ↦ 1) (![fun _ ↦ (1 : ℝ), fun x ↦ x]) =
      Matrix.diagonal ![2, 2 / 3] := by
  rw [← Matrix.ext_iff, Fin.forall_fin_two]
  simp only [Fin.forall_fin_two, contMomentMatrix_apply_aux, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.diagonal_apply, Fin.zero_eq_one_iff, one_ne_zero, ↓reduceIte]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · norm_num
  · have h := integral_pow_symm_unit 1; norm_num at h; simpa using h
  · have h := integral_pow_symm_unit 1; norm_num at h; simpa using h
  · have h := integral_pow_symm_unit 2; norm_num at h; simpa [sq] using h

private lemma contGram_finTwo_inv_eq :
    (contMomentMatrix (-1) 1 (fun _ ↦ 1) (![fun _ ↦ (1 : ℝ), fun x ↦ x]))⁻¹ =
      Matrix.diagonal ![1 / 2, 3 / 2] := by
  rw [contGram_finTwo_eq]
  refine Matrix.inv_eq_left_inv ?_
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.ext_iff, Fin.forall_fin_two]
  simp only [Fin.forall_fin_two, Matrix.diagonal_apply, Matrix.one_apply, Fin.zero_eq_one_iff,
    one_ne_zero, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

private lemma contGram_finTwo_posDef :
    (contMomentMatrix (-1) 1 (fun _ ↦ 1) (![fun _ ↦ (1 : ℝ), fun x ↦ x])).PosDef := by
  rw [contGram_finTwo_eq]
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr
    ⟨contGram_finTwo_eq ▸
      isHermitian_contMomentMatrix (-1) 1 (fun _ ↦ 1) _, fun v hv ↦ ?_⟩
  have hvne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
    by_contra h0
    push Not at h0
    exact hv (funext (Fin.forall_fin_two.mpr h0))
  simp only [star_trivial, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  rcases hvne with h0 | h1
  · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (v 1)]
  · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (v 0)]

/-! ### 1. General Degree-Graded Polynomial Basis Multiplication -/

section DegreeGradedAndRational

open Polynomial

section DegreeGradedBasis

/-- Recursive coefficient extraction expanding a polynomial `q : ℝ[X]` of degree at most `m` in
a degree-graded polynomial sequence `P : ℕ → ℝ[X]`. -/
@[expose] noncomputable def degreeGradedExpand (P : ℕ → ℝ[X]) : ℕ → ℝ[X] → ℕ → ℝ
  | 0, q, l => if l = 0 then q.coeff 0 / (P 0).coeff 0 else 0
  | m + 1, q, l =>
    let α := q.coeff (m + 1) / (P (m + 1)).coeff (m + 1)
    if l = m + 1 then α else degreeGradedExpand P m (q - C α * P (m + 1)) l

private lemma coeff_self_ne_zero_of_natDegree_eq {P : ℕ → ℝ[X]}
    (hdeg : ∀ k : ℕ, (P k).natDegree = k) (hP0 : P 0 ≠ 0) (k : ℕ) :
    (P k).coeff k ≠ 0 := by
  have hne : P k ≠ 0 := by
    rcases eq_or_ne k 0 with rfl | hk
    · exact hP0
    · intro h0; have hk0 := hdeg k; rw [h0, natDegree_zero] at hk0; exact hk hk0.symm
  have hlc : (P k).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hne
  rwa [leadingCoeff, hdeg k] at hlc

/-- Every polynomial `q : ℝ[X]` with `q.natDegree ≤ m` is reconstructed identically from its
`degreeGradedExpand` coefficients along any sequence `P : ℕ → ℝ[X]` with `(P k).natDegree = k`
and `P 0 ≠ 0`. -/
theorem eq_sum_degreeGradedExpand_of_natDegree_le {P : ℕ → ℝ[X]}
    (hdeg : ∀ k : ℕ, (P k).natDegree = k) (hP0 : P 0 ≠ 0) :
    ∀ (m : ℕ) (q : ℝ[X]), q.natDegree ≤ m →
      q = ∑ l ∈ Finset.range (m + 1), C (degreeGradedExpand P m q l) * P l
  | 0, q, hq => by
    have hqC : q = C (q.coeff 0) := eq_C_of_natDegree_le_zero hq
    have hP0C : P 0 = C ((P 0).coeff 0) := eq_C_of_natDegree_eq_zero (hdeg 0)
    have hc0 : (P 0).coeff 0 ≠ 0 := coeff_self_ne_zero_of_natDegree_eq hdeg hP0 0
    rw [Finset.range_one, Finset.sum_singleton]
    simp only [degreeGradedExpand, ↓reduceIte]
    nth_rw 1 [hqC]
    nth_rw 2 [hP0C]
    rw [← map_mul, div_mul_cancel₀ _ hc0]
  | m + 1, q, hq => by
    set α : ℝ := q.coeff (m + 1) / (P (m + 1)).coeff (m + 1)
    set r : ℝ[X] := q - C α * P (m + 1)
    have hc_ne : (P (m + 1)).coeff (m + 1) ≠ 0 :=
      coeff_self_ne_zero_of_natDegree_eq hdeg hP0 (m + 1)
    have hr_deg : r.natDegree ≤ m := by
      rw [natDegree_le_iff_coeff_eq_zero]
      intro N hN
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hN) with rfl | hgt
      · simp only [r, coeff_sub, coeff_C_mul]
        rw [div_mul_cancel₀ _ hc_ne, sub_self]
      · simp only [r, coeff_sub, coeff_C_mul]
        rw [coeff_eq_zero_of_natDegree_lt (hq.trans_lt hgt),
          coeff_eq_zero_of_natDegree_lt ((hdeg (m + 1)).trans_lt hgt), mul_zero, sub_zero]
    have ihr := eq_sum_degreeGradedExpand_of_natDegree_le hdeg hP0 m r hr_deg
    rw [Finset.sum_range_succ]
    have hlast : degreeGradedExpand P (m + 1) q (m + 1) = α := by simp [degreeGradedExpand, α]
    have hinit : ∑ x ∈ Finset.range (m + 1), C (degreeGradedExpand P (m + 1) q x) * P x =
        ∑ x ∈ Finset.range (m + 1), C (degreeGradedExpand P m r x) * P x :=
      Finset.sum_congr rfl fun l hl ↦ by
        simp [degreeGradedExpand, ne_of_lt (Finset.mem_range.mp hl), α, r]
    rw [hlast, hinit, ← ihr]
    simp [r]

/-- Canonical multiplication coefficients `c_l^{jk}` for any degree-graded polynomial basis `P :
ℕ → ℝ[X]`, defined by expanding `P j * P k` up to degree `j + k`. -/
@[expose] noncomputable def degreeGradedMulCoeff (P : ℕ → ℝ[X]) (j k l : ℕ) : ℝ :=
  degreeGradedExpand P (j + k) (P j * P k) l

/-- Definitional unfolding of `degreeGradedMulCoeff`. -/
theorem degreeGradedMulCoeff_def (P : ℕ → ℝ[X]) (j k l : ℕ) :
    degreeGradedMulCoeff P j k l = degreeGradedExpand P (j + k) (P j * P k) l := rfl

/-- Polynomial-level product expansion `P j * P k = ∑_{l=0}^{j+k} C (c_l^{jk}) * P l` for any
degree-graded polynomial family `P : ℕ → ℝ[X]` with `(P k).natDegree = k` and `P 0 ≠ 0`. -/
theorem mul_eq_sum_degreeGradedMulCoeff {P : ℕ → ℝ[X]} (hdeg : ∀ k : ℕ, (P k).natDegree = k)
    (hP0 : P 0 ≠ 0) (j k : ℕ) :
    P j * P k = ∑ l ∈ Finset.range (j + k + 1), C (degreeGradedMulCoeff P j k l) * P l :=
  eq_sum_degreeGradedExpand_of_natDegree_le hdeg hP0 (j + k) (P j * P k)
    (natDegree_mul_le.trans (by rw [hdeg j, hdeg k]))

/-- Pointwise basis multiplication identity `HasBasisMulCoeff` for `degreeGradedMulCoeff P`. -/
theorem hasBasisMulCoeff_degreeGradedMulCoeff {P : ℕ → ℝ[X]}
    (hdeg : ∀ k : ℕ, (P k).natDegree = k) (hP0 : P 0 ≠ 0) :
    HasBasisMulCoeff (fun k x ↦ (P k).eval x) (degreeGradedMulCoeff P) := by
  rw [hasBasisMulCoeff_iff]
  intro j k x
  have hpoly := congrArg (evalRingHom x) (mul_eq_sum_degreeGradedMulCoeff hdeg hP0 j k)
  simpa only [coe_evalRingHom, map_mul, map_sum, eval_C] using hpoly

/-- **General degree-graded polynomial basis multiplication**: for *any* polynomial family `P :
ℕ → ℝ[X]` with `(P k).natDegree = k` and `P 0 ≠ 0` (covering monomial, Chebyshev, Legendre,
Laguerre, and Hermite bases simultaneously), there exist coefficients `c : ℕ → ℕ → ℕ → ℝ`
satisfying `HasBasisMulCoeff (fun k x ↦ (P k).eval x) c`. -/
theorem exists_hasBasisMulCoeff_of_natDegree_eq {P : ℕ → ℝ[X]}
    (hdeg : ∀ k : ℕ, (P k).natDegree = k) (hP0 : P 0 ≠ 0) :
    ∃ c : ℕ → ℕ → ℕ → ℝ, HasBasisMulCoeff (fun k x ↦ (P k).eval x) c :=
  ⟨degreeGradedMulCoeff P, hasBasisMulCoeff_degreeGradedMulCoeff hdeg hP0⟩

/-- Any finite degree-graded family `P : Fin n → ℝ[X]` (`1 ≤ n`, `(P i).natDegree = i`, `P ⟨0,
hn⟩ ≠ 0`) spans `Polynomial.degreeLT ℝ n`. -/
theorem span_range_eq_degreeLT_of_natDegree_eq {n : ℕ} (hn : 1 ≤ n) {P : Fin n → ℝ[X]}
    (hdeg : ∀ i : Fin n, (P i).natDegree = (i : ℕ)) (hP0 : P ⟨0, hn⟩ ≠ 0) :
    Submodule.span ℝ (Set.range P) = Polynomial.degreeLT ℝ n := by
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, mem_degreeLT]
    exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (by rw [hdeg i]; exact i.isLt))
  · let Pext : ℕ → ℝ[X] := fun k ↦ if hk : k < n then P ⟨k, hk⟩ else X ^ k
    have hext_deg : ∀ k : ℕ, (Pext k).natDegree = k := fun k ↦ by
      dsimp only [Pext]
      split_ifs with hk
      · exact hdeg ⟨k, hk⟩
      · exact natDegree_X_pow k
    have hext_zero : Pext 0 ≠ 0 := by
      dsimp only [Pext]
      split_ifs with h0
      · exact hP0
      · omega
    intro q hq
    rw [mem_degreeLT] at hq
    by_cases hq0 : q = 0
    · rw [hq0]; exact Submodule.zero_mem _
    have hq_nat : q.natDegree ≤ n - 1 := by
      have hlt : q.natDegree < n := (natDegree_lt_iff_degree_lt hq0).mpr hq
      omega
    have hexp := eq_sum_degreeGradedExpand_of_natDegree_le hext_deg hext_zero (n - 1) q hq_nat
    rw [Nat.sub_add_cancel hn] at hexp
    rw [hexp]
    refine Submodule.sum_mem _ fun l hl ↦ ?_
    have hln : l < n := Finset.mem_range.mp hl
    have hPl : Pext l = P ⟨l, hln⟩ := by
      simp [Pext, hln]
    rw [hPl, C_mul']
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨l, hln⟩, rfl⟩)

end DegreeGradedBasis

/-! ### 2. Order `2n - 2` Rational-Polynomial Representation & Finite Limit at `±∞` -/

section RationalOrderAndAsymptotics

/-- Numerator polynomial of the Radon--Nikodym approximator `Matrix.rnApprox ML MR` in a
polynomial basis `P : Fin n → ℝ[X]`: `∑ i, ∑ m, C (((MR⁻¹)ᵀ * ML * MR⁻¹) i m) * (P i * P m)`. -/
@[expose] noncomputable def rnNumPoly {n : ℕ} (ML MR : Matrix (Fin n) (Fin n) ℝ)
    (P : Fin n → ℝ[X]) : ℝ[X] :=
  ∑ i : Fin n, ∑ m : Fin n, C (((MR⁻¹)ᵀ * ML * MR⁻¹) i m) * (P i * P m)

/-- Definitional unfolding of `rnNumPoly`. -/
theorem rnNumPoly_def {n : ℕ} (ML MR : Matrix (Fin n) (Fin n) ℝ) (P : Fin n → ℝ[X]) :
    rnNumPoly ML MR P =
      ∑ i : Fin n, ∑ m : Fin n, C (((MR⁻¹)ᵀ * ML * MR⁻¹) i m) * (P i * P m) := rfl

/-- Denominator polynomial of the Radon--Nikodym approximator `Matrix.rnApprox ML MR` in a
polynomial basis `P : Fin n → ℝ[X]`: `∑ i, ∑ j, C (MR⁻¹ i j) * (P i * P j)`. -/
@[expose] noncomputable def rnDenPoly {n : ℕ} (MR : Matrix (Fin n) (Fin n) ℝ)
    (P : Fin n → ℝ[X]) : ℝ[X] :=
  ∑ i : Fin n, ∑ j : Fin n, C (MR⁻¹ i j) * (P i * P j)

/-- Definitional unfolding of `rnDenPoly`. -/
theorem rnDenPoly_def {n : ℕ} (MR : Matrix (Fin n) (Fin n) ℝ) (P : Fin n → ℝ[X]) :
    rnDenPoly MR P = ∑ i : Fin n, ∑ j : Fin n, C (MR⁻¹ i j) * (P i * P j) := rfl

@[scoped simp]
theorem eval_rnNumPoly {n : ℕ} (ML MR : Matrix (Fin n) (Fin n) ℝ) (P : Fin n → ℝ[X]) (y : ℝ) :
    (rnNumPoly ML MR P).eval y =
      dotProduct (MR⁻¹ *ᵥ fun i ↦ (P i).eval y) (ML *ᵥ (MR⁻¹ *ᵥ fun j ↦ (P j).eval y)) := by
  set q : Fin n → ℝ := fun i ↦ (P i).eval y
  have hrhs : dotProduct (MR⁻¹ *ᵥ q) (ML *ᵥ (MR⁻¹ *ᵥ q)) =
      dotProduct q (((MR⁻¹)ᵀ * ML * MR⁻¹) *ᵥ q) := by
    calc dotProduct (MR⁻¹ *ᵥ q) (ML *ᵥ (MR⁻¹ *ᵥ q))
        = dotProduct (q ᵥ* (MR⁻¹)ᵀ) (ML *ᵥ (MR⁻¹ *ᵥ q)) := by rw [Matrix.vecMul_transpose]
      _ = dotProduct q ((MR⁻¹)ᵀ *ᵥ (ML *ᵥ (MR⁻¹ *ᵥ q))) := by rw [← Matrix.dotProduct_mulVec]
      _ = dotProduct q (((MR⁻¹)ᵀ * ML * MR⁻¹) *ᵥ q) := by
            rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [hrhs]
  change evalRingHom y (rnNumPoly ML MR P) = _
  rw [rnNumPoly_def, map_sum, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_sum, Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp only [coe_evalRingHom, map_mul, eval_C, q]
  ring

@[scoped simp]
theorem eval_rnDenPoly {n : ℕ} (MR : Matrix (Fin n) (Fin n) ℝ) (P : Fin n → ℝ[X]) (y : ℝ) :
    (rnDenPoly MR P).eval y =
      dotProduct (fun i ↦ (P i).eval y) (MR⁻¹ *ᵥ fun j ↦ (P j).eval y) := by
  change evalRingHom y (rnDenPoly MR P) = _
  rw [rnDenPoly_def, map_sum, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_sum, Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [coe_evalRingHom, map_mul, eval_C]
  ring

/-- **Rational-polynomial representation of `Matrix.rnApprox`**: for any polynomial basis `P :
Fin n → ℝ[X]`, `rnApprox ML MR` is identically the ratio of `rnNumPoly ML MR P` and `rnDenPoly
MR P`. -/
theorem rnApprox_poly_eq_div {n : ℕ} (ML MR : Matrix (Fin n) (Fin n) ℝ)
    (P : Fin n → ℝ[X]) (y : ℝ) :
    Matrix.rnApprox ML MR (fun i x ↦ (P i).eval x) y =
      (rnNumPoly ML MR P).eval y / (rnDenPoly MR P).eval y := by
  rw [Matrix.rnApprox_def, eval_rnNumPoly, eval_rnDenPoly]

private lemma mul_mem_degreeLE_two_mul_sub_two {n : ℕ} (hn : 1 ≤ n) {p q : ℝ[X]}
    (hp : p ∈ degreeLE ℝ (n - 1 : ℕ)) (hq : q ∈ degreeLE ℝ (n - 1 : ℕ)) :
    p * q ∈ degreeLE ℝ (2 * n - 2 : ℕ) := by
  rw [mem_degreeLE] at hp hq ⊢
  calc (p * q).degree
      ≤ p.degree + q.degree := degree_mul_le p q
    _ ≤ (n - 1 : ℕ) + (n - 1 : ℕ) := add_le_add hp hq
    _ = ((n - 1 + (n - 1) : ℕ) : WithBot ℕ) := rfl
    _ = (2 * n - 2 : ℕ) := by congr 1; omega

/-- When `1 ≤ n` and every `P i` has degree at most `n - 1`, `rnNumPoly ML MR P` has degree at
most `2n - 2`. -/
theorem rnNumPoly_mem_degreeLE {n : ℕ} (hn : 1 ≤ n) (ML MR : Matrix (Fin n) (Fin n) ℝ)
    {P : Fin n → ℝ[X]} (hP : ∀ i : Fin n, P i ∈ degreeLE ℝ (n - 1 : ℕ)) :
    rnNumPoly ML MR P ∈ degreeLE ℝ (2 * n - 2 : ℕ) := by
  rw [rnNumPoly_def]
  refine Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun m _ ↦ ?_
  rw [C_mul']
  exact Submodule.smul_mem _ _ (mul_mem_degreeLE_two_mul_sub_two hn (hP i) (hP m))

/-- When `1 ≤ n` and every `P i` has degree at most `n - 1`, `rnDenPoly MR P` has degree at most
`2n - 2`. -/
theorem rnDenPoly_mem_degreeLE {n : ℕ} (hn : 1 ≤ n) (MR : Matrix (Fin n) (Fin n) ℝ)
    {P : Fin n → ℝ[X]} (hP : ∀ i : Fin n, P i ∈ degreeLE ℝ (n - 1 : ℕ)) :
    rnDenPoly MR P ∈ degreeLE ℝ (2 * n - 2 : ℕ) := by
  rw [rnDenPoly_def]
  refine Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦ ?_
  rw [C_mul']
  exact Submodule.smul_mem _ _ (mul_mem_degreeLE_two_mul_sub_two hn (hP i) (hP j))

private lemma deg_graded_fin_mem_degreeLE {n : ℕ} {P : Fin n → ℝ[X]}
    (hdeg : ∀ i : Fin n, (P i).natDegree = (i : ℕ)) (i : Fin n) :
    P i ∈ degreeLE ℝ (n - 1 : ℕ) := by
  have hi_le : (P i).natDegree ≤ n - 1 := by
    have hi := i.isLt
    rw [hdeg i]
    omega
  exact mem_degreeLE.mpr (degree_le_natDegree.trans (WithBot.coe_le_coe.mpr hi_le))

/-- Strict positivity of `(rnDenPoly MR P).eval y` for all `y : ℝ` when `MR` is positive
definite and `P : Fin n → ℝ[X]` is degree-graded with `P ⟨0, hn⟩ ≠ 0`. -/
theorem eval_rnDenPoly_pos {n : ℕ} (hn : 1 ≤ n) {MR : Matrix (Fin n) (Fin n) ℝ} (hR : MR.PosDef)
    {P : Fin n → ℝ[X]} (hdeg : ∀ i : Fin n, (P i).natDegree = (i : ℕ)) (hP0 : P ⟨0, hn⟩ ≠ 0)
    (y : ℝ) :
    0 < (rnDenPoly MR P).eval y := by
  rw [eval_rnDenPoly]
  have hP0_eq : P ⟨0, hn⟩ = C ((P ⟨0, hn⟩).coeff 0) := eq_C_of_natDegree_eq_zero (hdeg ⟨0, hn⟩)
  have hc0 : (P ⟨0, hn⟩).coeff 0 ≠ 0 := fun hc ↦ hP0 (by rwa [hc, map_zero] at hP0_eq)
  have hne : (fun i : Fin n ↦ (P i).eval y) ≠ 0 := fun h0 ↦ by
    have hy0 : (P ⟨0, hn⟩).eval y = 0 := congrFun h0 ⟨0, hn⟩
    rw [hP0_eq, eval_C] at hy0
    exact hc0 hy0
  simpa only [star_trivial] using hR.inv.dotProduct_mulVec_pos hne

private lemma coeff_bilinearPoly_top_eq {n : ℕ} (hn : 1 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    {P : Fin n → ℝ[X]} (hdeg : ∀ i : Fin n, (P i).natDegree = (i : ℕ)) :
    let iMax : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
    (∑ i : Fin n, ∑ j : Fin n, C (A i j) * (P i * P j)).coeff (2 * n - 2) =
      A iMax iMax * (P iMax).leadingCoeff ^ 2 := by
  intro iMax
  rw [← lcoeff_apply, map_sum]
  have houter : ∀ i : Fin n, i ≠ iMax →
      (lcoeff ℝ (2 * n - 2)) (∑ j : Fin n, C (A i j) * (P i * P j)) = 0 := by
    intro i hi
    rw [map_sum]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [lcoeff_apply, coeff_C_mul]
    have hilt : (i : ℕ) < n - 1 := by
      have hi_lt := i.isLt
      have hne_val : (i : ℕ) ≠ n - 1 := fun hv ↦ hi (Fin.ext hv)
      omega
    have hmul_lt : (P i * P j).natDegree < 2 * n - 2 := by
      have hj_lt := j.isLt
      calc (P i * P j).natDegree
          ≤ (P i).natDegree + (P j).natDegree := natDegree_mul_le
        _ = (i : ℕ) + (j : ℕ) := by rw [hdeg i, hdeg j]
        _ < 2 * n - 2 := by omega
    rw [coeff_eq_zero_of_natDegree_lt hmul_lt, mul_zero]
  rw [Finset.sum_eq_single iMax (fun i _ hi ↦ houter i hi)
    (fun hmem ↦ (hmem (Finset.mem_univ iMax)).elim), map_sum]
  have hinner : ∀ j : Fin n, j ≠ iMax →
      (lcoeff ℝ (2 * n - 2)) (C (A iMax j) * (P iMax * P j)) = 0 := by
    intro j hj
    rw [lcoeff_apply, coeff_C_mul]
    have hjlt : (j : ℕ) < n - 1 := by
      have hj_lt := j.isLt
      have hne_val : (j : ℕ) ≠ n - 1 := fun hv ↦ hj (Fin.ext hv)
      omega
    have hmul_lt : (P iMax * P j).natDegree < 2 * n - 2 := by
      calc (P iMax * P j).natDegree
          ≤ (P iMax).natDegree + (P j).natDegree := natDegree_mul_le
        _ = (n - 1) + (j : ℕ) := by rw [hdeg iMax, hdeg j]
        _ < 2 * n - 2 := by omega
    rw [coeff_eq_zero_of_natDegree_lt hmul_lt, mul_zero]
  rw [Finset.sum_eq_single iMax (fun j _ hj ↦ hinner j hj)
    (fun hmem ↦ (hmem (Finset.mem_univ iMax)).elim), lcoeff_apply, coeff_C_mul]
  congr 1
  by_cases hPmax : P iMax = 0
  · simp [hPmax]
  · have hdeg_sq : (P iMax * P iMax).natDegree = 2 * n - 2 := by
      rw [natDegree_mul hPmax hPmax, hdeg iMax]
      change (n - 1) + (n - 1) = 2 * n - 2
      omega
    rw [← hdeg_sq, ← leadingCoeff, leadingCoeff_mul, sq]

/-- Top degree coefficient of `rnDenPoly MR P` at `2n - 2`: `(rnDenPoly MR P).coeff (2 * n - 2)
= MR⁻¹ ⟨n - 1, _⟩ ⟨n - 1, _⟩ * (P ⟨n - 1, _⟩).leadingCoeff ^ 2`. -/
theorem coeff_rnDenPoly_top_eq {n : ℕ} (hn : 1 ≤ n) (MR : Matrix (Fin n) (Fin n) ℝ)
    {P : Fin n → ℝ[X]} (hdeg : ∀ i : Fin n, (P i).natDegree = (i : ℕ)) :
    let iMax : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
    (rnDenPoly MR P).coeff (2 * n - 2) = MR⁻¹ iMax iMax * (P iMax).leadingCoeff ^ 2 :=
  coeff_bilinearPoly_top_eq hn MR⁻¹ hdeg

private lemma coeff_rnDenPoly_top_pos {n : ℕ} (hn : 1 ≤ n) {MR : Matrix (Fin n) (Fin n) ℝ}
    (hR : MR.PosDef) {P : Fin n → ℝ[X]} (hdeg : ∀ i : Fin n, (P i).natDegree = (i : ℕ))
    (hP0 : P ⟨0, hn⟩ ≠ 0) :
    0 < (rnDenPoly MR P).coeff (2 * n - 2) := by
  let iMax : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
  rw [coeff_rnDenPoly_top_eq hn MR hdeg]
  have hdiag_pos : 0 < MR⁻¹ iMax iMax := by
    let e : Fin n → ℝ := fun k ↦ if k = iMax then 1 else 0
    have he : e ≠ 0 := fun h0 ↦ by
      have h1 : e iMax = 0 := congrFun h0 iMax
      simp only [e, ↓reduceIte] at h1
      exact one_ne_zero h1
    have hpos : 0 < dotProduct e (MR⁻¹ *ᵥ e) := by
      simpa only [star_trivial] using hR.inv.dotProduct_mulVec_pos he
    simpa [e, dotProduct, Matrix.mulVec] using hpos
  have hPmax_ne : P iMax ≠ 0 := by
    rcases eq_or_lt_of_le hn with rfl | hn2
    · exact hP0
    · intro h0
      have hd := hdeg iMax
      rw [h0, natDegree_zero] at hd
      change 0 = n - 1 at hd
      omega
  exact mul_pos hdiag_pos (sq_pos_of_ne_zero (leadingCoeff_ne_zero.mpr hPmax_ne))

/-- **Exact order `2n - 2` of the Radon--Nikodym denominator polynomial**: when `MR` is positive
definite and `P : Fin n → ℝ[X]` is degree-graded with `P ⟨0, hn⟩ ≠ 0`, `(rnDenPoly MR
P).natDegree = 2 * n - 2`. -/
theorem natDegree_rnDenPoly_eq {n : ℕ} (hn : 1 ≤ n) {MR : Matrix (Fin n) (Fin n) ℝ}
    (hR : MR.PosDef) {P : Fin n → ℝ[X]} (hdeg : ∀ i : Fin n, (P i).natDegree = (i : ℕ))
    (hP0 : P ⟨0, hn⟩ ≠ 0) :
    (rnDenPoly MR P).natDegree = 2 * n - 2 :=
  le_antisymm
    (natDegree_le_of_degree_le
      (mem_degreeLE.mp (rnDenPoly_mem_degreeLE hn MR (deg_graded_fin_mem_degreeLE hdeg))))
    (le_natDegree_of_ne_zero (coeff_rnDenPoly_top_pos hn hR hdeg hP0).ne')

/-- **Exact order `2n - 2` of the Radon--Nikodym numerator polynomial for positive-definite `ML`**:
when `ML` and `MR` are positive definite and `P : Fin n → ℝ[X]` is degree-graded with `P ⟨0, hn⟩
≠ 0`, `(rnNumPoly ML MR P).natDegree = 2 * n - 2`. -/
theorem natDegree_rnNumPoly_eq_of_posDef {n : ℕ} (hn : 1 ≤ n)
    {ML MR : Matrix (Fin n) (Fin n) ℝ} (hL : ML.PosDef) (hR : MR.PosDef)
    {P : Fin n → ℝ[X]} (hdeg : ∀ i : Fin n, (P i).natDegree = (i : ℕ)) (hP0 : P ⟨0, hn⟩ ≠ 0) :
    (rnNumPoly ML MR P).natDegree = 2 * n - 2 := by
  let iMax : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
  have htop : (rnNumPoly ML MR P).coeff (2 * n - 2) =
      ((MR⁻¹)ᵀ * ML * MR⁻¹) iMax iMax * (P iMax).leadingCoeff ^ 2 :=
    coeff_bilinearPoly_top_eq hn ((MR⁻¹)ᵀ * ML * MR⁻¹) hdeg
  have hdiag_pos : 0 < ((MR⁻¹)ᵀ * ML * MR⁻¹) iMax iMax := by
    let e : Fin n → ℝ := fun k ↦ if k = iMax then 1 else 0
    have he : e ≠ 0 := fun h0 ↦ by
      have h1 : e iMax = 0 := congrFun h0 iMax
      simp only [e, ↓reduceIte] at h1
      exact one_ne_zero h1
    have hRinv_pos : 0 < dotProduct e (MR⁻¹ *ᵥ e) := by
      simpa only [star_trivial] using hR.inv.dotProduct_mulVec_pos he
    have hMRinv_e : MR⁻¹ *ᵥ e ≠ 0 := fun h0 ↦ by
      rw [h0, dotProduct_zero] at hRinv_pos
      exact lt_irrefl 0 hRinv_pos
    have hpos : 0 < dotProduct (MR⁻¹ *ᵥ e) (ML *ᵥ (MR⁻¹ *ᵥ e)) := by
      simpa only [star_trivial] using hL.dotProduct_mulVec_pos hMRinv_e
    have hquad : dotProduct e (((MR⁻¹)ᵀ * ML * MR⁻¹) *ᵥ e) =
        dotProduct (MR⁻¹ *ᵥ e) (ML *ᵥ (MR⁻¹ *ᵥ e)) := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    rw [← hquad] at hpos
    simpa [e, dotProduct, Matrix.mulVec] using hpos
  have hPmax_ne : P iMax ≠ 0 := by
    rcases eq_or_lt_of_le hn with rfl | hn2
    · exact hP0
    · intro h0
      have hd := hdeg iMax
      rw [h0, natDegree_zero] at hd
      change 0 = n - 1 at hd
      omega
  have htop_pos : 0 < (rnNumPoly ML MR P).coeff (2 * n - 2) := by
    rw [htop]
    exact mul_pos hdiag_pos (sq_pos_of_ne_zero (leadingCoeff_ne_zero.mpr hPmax_ne))
  exact le_antisymm
    (natDegree_le_of_degree_le
      (mem_degreeLE.mp (rnNumPoly_mem_degreeLE hn ML MR (deg_graded_fin_mem_degreeLE hdeg))))
    (le_natDegree_of_ne_zero htop_pos.ne')

private lemma rnNumPoly_degree_cases {n : ℕ} (hn : 1 ≤ n) (ML : Matrix (Fin n) (Fin n) ℝ)
    {MR : Matrix (Fin n) (Fin n) ℝ} (hR : MR.PosDef) {P : Fin n → ℝ[X]}
    (hdeg : ∀ i : Fin n, (P i).natDegree = (i : ℕ)) (hP0 : P ⟨0, hn⟩ ≠ 0) :
    ((rnNumPoly ML MR P).degree < (rnDenPoly MR P).degree ∧
        (rnNumPoly ML MR P).coeff (2 * n - 2) = 0) ∨
      ((rnNumPoly ML MR P).degree = (rnDenPoly MR P).degree ∧
        (rnNumPoly ML MR P).coeff (2 * n - 2) = (rnNumPoly ML MR P).leadingCoeff ∧
        (rnDenPoly MR P).coeff (2 * n - 2) = (rnDenPoly MR P).leadingCoeff) := by
  set N := rnNumPoly ML MR P
  set D := rnDenPoly MR P
  have hD_ne : D ≠ 0 := fun h0 ↦ by
    have hpos : 0 < D.eval 0 := eval_rnDenPoly_pos hn hR hdeg hP0 0
    rw [h0, eval_zero] at hpos
    exact lt_irrefl 0 hpos
  have hD_nat : D.natDegree = 2 * n - 2 := natDegree_rnDenPoly_eq hn hR hdeg hP0
  have hD_deg : D.degree = (2 * n - 2 : ℕ) := by rw [degree_eq_natDegree hD_ne, hD_nat]
  have hN_le : N.degree ≤ D.degree := by
    rw [hD_deg]
    exact mem_degreeLE.mp (rnNumPoly_mem_degreeLE hn ML MR (deg_graded_fin_mem_degreeLE hdeg))
  rcases lt_or_eq_of_le hN_le with hlt | heq
  · refine Or.inl ⟨hlt, ?_⟩
    rw [hD_deg] at hlt
    exact coeff_eq_zero_of_degree_lt hlt
  · have hN_ne : N ≠ 0 := fun h0 ↦ by
      rw [h0, degree_zero, hD_deg] at heq; exact WithBot.bot_ne_coe heq
    have hN_nat : N.natDegree = 2 * n - 2 := by
      rw [degree_eq_natDegree hN_ne, hD_deg] at heq
      exact WithBot.coe_inj.mp heq
    exact Or.inr ⟨heq, by rw [leadingCoeff, hN_nat], by rw [leadingCoeff, hD_nat]⟩

/-- **Finite limit at `+∞` for Radon--Nikodym polynomial interpolation**: `Matrix.rnApprox ML
MR` converges as `y → +∞` to `(rnNumPoly ML MR P).coeff (2 * n - 2) / (rnDenPoly MR P).coeff (2
* n - 2)`. -/
theorem tendsto_rnApprox_poly_atTop {n : ℕ} (hn : 1 ≤ n) (ML : Matrix (Fin n) (Fin n) ℝ)
    {MR : Matrix (Fin n) (Fin n) ℝ} (hR : MR.PosDef) {P : Fin n → ℝ[X]}
    (hdeg : ∀ i : Fin n, (P i).natDegree = (i : ℕ)) (hP0 : P ⟨0, hn⟩ ≠ 0) :
    Filter.Tendsto (Matrix.rnApprox ML MR (fun i x ↦ (P i).eval x)) Filter.atTop
      (𝓝 ((rnNumPoly ML MR P).coeff (2 * n - 2) / (rnDenPoly MR P).coeff (2 * n - 2))) := by
  have hfun : Matrix.rnApprox ML MR (fun i x ↦ (P i).eval x) =
      fun y ↦ (rnNumPoly ML MR P).eval y / (rnDenPoly MR P).eval y := by
    ext y; exact rnApprox_poly_eq_div ML MR P y
  rw [hfun]
  rcases rnNumPoly_degree_cases hn ML hR hdeg hP0 with ⟨hlt, hN0⟩ | ⟨heq, hlcN, hlcD⟩
  · rw [hN0, zero_div]
    exact (rnNumPoly ML MR P).div_tendsto_atTop_zero_of_degree_lt hlt
  · rw [hlcN, hlcD]
    exact (rnNumPoly ML MR P).div_tendsto_atTop_leadingCoeff_div_of_degree_eq heq

/-- **Finite limit at `-∞` for Radon--Nikodym polynomial interpolation**: `Matrix.rnApprox ML
MR` converges as `y → -∞` to the same finite limit `(rnNumPoly ML MR P).coeff (2 * n - 2) /
(rnDenPoly MR P).coeff (2 * n - 2)`. -/
theorem tendsto_rnApprox_poly_atBot {n : ℕ} (hn : 1 ≤ n) (ML : Matrix (Fin n) (Fin n) ℝ)
    {MR : Matrix (Fin n) (Fin n) ℝ} (hR : MR.PosDef) {P : Fin n → ℝ[X]}
    (hdeg : ∀ i : Fin n, (P i).natDegree = (i : ℕ)) (hP0 : P ⟨0, hn⟩ ≠ 0) :
    Filter.Tendsto (Matrix.rnApprox ML MR (fun i x ↦ (P i).eval x)) Filter.atBot
      (𝓝 ((rnNumPoly ML MR P).coeff (2 * n - 2) / (rnDenPoly MR P).coeff (2 * n - 2))) := by
  have hfun : Matrix.rnApprox ML MR (fun i x ↦ (P i).eval x) =
      fun y ↦ (rnNumPoly ML MR P).eval y / (rnDenPoly MR P).eval y := by
    ext y; exact rnApprox_poly_eq_div ML MR P y
  rw [hfun]
  rcases rnNumPoly_degree_cases hn ML hR hdeg hP0 with ⟨hlt, hN0⟩ | ⟨heq, hlcN, hlcD⟩
  · rw [hN0, zero_div]
    exact (rnNumPoly ML MR P).div_tendsto_atBot_zero_of_degree_lt hlt
  · rw [hlcN, hlcD]
    exact (rnNumPoly ML MR P).div_tendsto_atBot_leadingCoeff_div_of_degree_eq heq

/-- Combined asymptotic finiteness theorem: `Matrix.rnApprox ML MR` converges to a common finite
real limit as `y → +∞` and as `y → -∞`. -/
theorem exists_tendsto_rnApprox_poly_atTop_atBot {n : ℕ} (hn : 1 ≤ n)
    (ML : Matrix (Fin n) (Fin n) ℝ) {MR : Matrix (Fin n) (Fin n) ℝ} (hR : MR.PosDef)
    {P : Fin n → ℝ[X]} (hdeg : ∀ i : Fin n, (P i).natDegree = (i : ℕ)) (hP0 : P ⟨0, hn⟩ ≠ 0) :
    ∃ L : ℝ,
      Filter.Tendsto (Matrix.rnApprox ML MR (fun i x ↦ (P i).eval x)) Filter.atTop (𝓝 L) ∧
      Filter.Tendsto (Matrix.rnApprox ML MR (fun i x ↦ (P i).eval x)) Filter.atBot (𝓝 L) :=
  ⟨(rnNumPoly ML MR P).coeff (2 * n - 2) / (rnDenPoly MR P).coeff (2 * n - 2),
    tendsto_rnApprox_poly_atTop hn ML hR hdeg hP0,
    tendsto_rnApprox_poly_atBot hn ML hR hdeg hP0⟩

end RationalOrderAndAsymptotics

end DegreeGradedAndRational

/-! ### 3. Non-Commutation of Interpolation and Differentiation -/

section InterpDerivNonCommutation

open MeasureTheory

/-- Differentiating the `n = 2` least-squares interpolant of `f(x) = x^3` on `[-1, 1]` at `0`
yields `3 / 5`. -/
theorem deriv_lsApprox_cubic_zero_eq :
    let Q : Fin 2 → ℝ → ℝ := ![fun _ ↦ 1, fun x ↦ x]
    let G := contMomentMatrix (-1) 1 (fun _ ↦ 1) Q
    let bf : Fin 2 → ℝ := fun j ↦ ∫ x in (-1 : ℝ)..1, x ^ 3 * Q j x
    deriv (Matrix.lsApprox G bf Q) 0 = 3 / 5 := by
  intro Q G bf
  have hbf0 : bf 0 = 0 := by
    have h := integral_pow_symm_unit 3; norm_num at h; simpa [bf, Q] using h
  have hbf1 : bf 1 = 2 / 5 := by
    have h := integral_pow_symm_unit 4; norm_num at h
    have hQ1 : Q 1 = fun x ↦ x := rfl
    change (∫ x in (-1 : ℝ)..1, x ^ 3 * Q 1 x) = 2 / 5
    rw [hQ1, intervalIntegral.integral_congr (fun x _ ↦ show x ^ 3 * x = x ^ 4 by ring), h]
  have hls : Matrix.lsApprox G bf Q = fun y : ℝ ↦ (3 / 5 : ℝ) * y := by
    ext y
    rw [Matrix.lsApprox_def, show G⁻¹ = Matrix.diagonal ![1 / 2, 3 / 2] from contGram_finTwo_inv_eq]
    simp [Q, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two, hbf0, hbf1]
    ring
  rw [hls]
  exact (by simpa using (hasDerivAt_id (0 : ℝ)).const_mul (3 / 5 : ℝ) :
    HasDerivAt (fun y : ℝ ↦ (3 / 5 : ℝ) * y) (3 / 5) 0).deriv

/-- Directly interpolating `f'(x) = 3 x^2` at `0` by `n = 2` least squares on `[-1, 1]` yields
`1`. -/
theorem lsApprox_deriv_cubic_zero_eq :
    let Q : Fin 2 → ℝ → ℝ := ![fun _ ↦ 1, fun x ↦ x]
    let G := contMomentMatrix (-1) 1 (fun _ ↦ 1) Q
    let bdf : Fin 2 → ℝ := fun j ↦ ∫ x in (-1 : ℝ)..1, (3 * x ^ 2) * Q j x
    Matrix.lsApprox G bdf Q 0 = 1 := by
  intro Q G bdf
  have hbdf0 : bdf 0 = 2 := by
    have h := integral_pow_symm_unit 2; norm_num at h
    have hQ0 : Q 0 = fun _ ↦ 1 := rfl
    change (∫ x in (-1 : ℝ)..1, 3 * x ^ 2 * Q 0 x) = 2
    rw [hQ0, intervalIntegral.integral_congr (fun x _ ↦ show 3 * x ^ 2 * 1 = 3 * x ^ 2 by ring),
      intervalIntegral.integral_const_mul, h]
    norm_num
  have hbdf1 : bdf 1 = 0 := by
    have h := integral_pow_symm_unit 3; norm_num at h
    have hQ1 : Q 1 = fun x ↦ x := rfl
    change (∫ x in (-1 : ℝ)..1, 3 * x ^ 2 * Q 1 x) = 0
    rw [hQ1, intervalIntegral.integral_congr (fun x _ ↦ show 3 * x ^ 2 * x = 3 * x ^ 3 by ring),
      intervalIntegral.integral_const_mul, h]
    norm_num
  rw [Matrix.lsApprox_def, show G⁻¹ = Matrix.diagonal ![1 / 2, 3 / 2] from contGram_finTwo_inv_eq]
  simp [Q, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two, hbdf0, hbdf1]

/-- **Non-commutation of least-squares interpolation and differentiation**: on `[-1, 1]` with
`f(x) = x^3`, `f'(x) = 3 x^2`, and basis `![1, x]`, `deriv (Matrix.lsApprox G bf Q) 0 ≠
Matrix.lsApprox G bdf Q 0`. -/
theorem deriv_lsApprox_ne_lsApprox_deriv :
    let Q : Fin 2 → ℝ → ℝ := ![fun _ ↦ 1, fun x ↦ x]
    let G := contMomentMatrix (-1) 1 (fun _ ↦ 1) Q
    let bf : Fin 2 → ℝ := fun j ↦ ∫ x in (-1 : ℝ)..1, x ^ 3 * Q j x
    let bdf : Fin 2 → ℝ := fun j ↦ ∫ x in (-1 : ℝ)..1, (3 * x ^ 2) * Q j x
    deriv (Matrix.lsApprox G bf Q) 0 ≠ Matrix.lsApprox G bdf Q 0 := by
  intro Q G bf bdf
  rw [show deriv (Matrix.lsApprox G bf Q) 0 = 3 / 5 from deriv_lsApprox_cubic_zero_eq,
    show Matrix.lsApprox G bdf Q 0 = 1 from lsApprox_deriv_cubic_zero_eq]
  norm_num

/-- Differentiating the `n = 2` Radon--Nikodym interpolant of `f(x) = x^3` on `[-1, 1]` at `0`
yields `6 / 5`. -/
theorem deriv_rnApprox_cubic_zero_eq :
    let Q : Fin 2 → ℝ → ℝ := ![fun _ ↦ 1, fun x ↦ x]
    let G := contMomentMatrix (-1) 1 (fun _ ↦ 1) Q
    let Mf := contMomentMatrix (-1) 1 (fun x ↦ x ^ 3) Q
    deriv (Matrix.rnApprox Mf G Q) 0 = 6 / 5 := by
  intro Q G Mf
  have hMf : Mf = Matrix.of ![![0, 2 / 5], ![2 / 5, 0]] := by
    rw [← Matrix.ext_iff, Fin.forall_fin_two]
    simp only [Fin.forall_fin_two, Mf, contMomentMatrix_apply_aux, Q, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.of_apply]
    have h3 := integral_pow_symm_unit 3; norm_num at h3
    have h4 := integral_pow_symm_unit 4; norm_num at h4
    have h5 := integral_pow_symm_unit 5; norm_num at h5
    refine ⟨⟨by simpa using h3, ?_⟩, ⟨?_, ?_⟩⟩
    · rw [intervalIntegral.integral_congr (fun x _ ↦ show x ^ 3 * 1 * x = x ^ 4 by ring), h4]
    · rw [intervalIntegral.integral_congr (fun x _ ↦ show x ^ 3 * x * 1 = x ^ 4 by ring), h4]
    · rw [intervalIntegral.integral_congr (fun x _ ↦ show x ^ 3 * x * x = x ^ 5 by ring), h5]
  have hrn : Matrix.rnApprox Mf G Q =
      fun y : ℝ ↦ ((3 / 5 : ℝ) * y) / (1 / 2 + (3 / 2 : ℝ) * y ^ 2) := by
    ext y
    rw [Matrix.rnApprox_def, show G⁻¹ = Matrix.diagonal ![1 / 2, 3 / 2] from contGram_finTwo_inv_eq,
      hMf]
    simp [Q, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    ring
  rw [hrn]
  have hnum : HasDerivAt (fun y : ℝ ↦ (3 / 5 : ℝ) * y) (3 / 5) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul (3 / 5 : ℝ)
  have hden : HasDerivAt (fun y : ℝ ↦ (1 / 2 : ℝ) + (3 / 2 : ℝ) * y ^ 2) 0 0 := by
    convert ((hasDerivAt_pow 2 (0 : ℝ)).const_mul (3 / 2 : ℝ)).const_add (1 / 2 : ℝ) using 1
    norm_num
  convert (hnum.div hden (by norm_num)).deriv using 1
  norm_num

/-- Directly interpolating `f'(x) = 3 x^2` at `0` by `n = 2` Radon--Nikodym on `[-1, 1]` yields
`1`. -/
theorem rnApprox_deriv_cubic_zero_eq :
    let Q : Fin 2 → ℝ → ℝ := ![fun _ ↦ 1, fun x ↦ x]
    let G := contMomentMatrix (-1) 1 (fun _ ↦ 1) Q
    let Mdf := contMomentMatrix (-1) 1 (fun x ↦ 3 * x ^ 2) Q
    Matrix.rnApprox Mdf G Q 0 = 1 := by
  intro Q G Mdf
  have hMdf00 : Mdf 0 0 = 2 := by
    have h := integral_pow_symm_unit 2; norm_num at h
    simp only [Mdf, contMomentMatrix_apply_aux, Q, Matrix.cons_val_zero, mul_one,
      intervalIntegral.integral_const_mul, h]
    norm_num
  rw [Matrix.rnApprox_def, show G⁻¹ = Matrix.diagonal ![1 / 2, 3 / 2] from contGram_finTwo_inv_eq]
  simp [Q, dotProduct, Matrix.mulVec, Fin.sum_univ_two, hMdf00]

/-- **Non-commutation of Radon--Nikodym interpolation and differentiation**: on `[-1, 1]` with
`f(x) = x^3`, `f'(x) = 3 x^2`, and basis `![1, x]`, `deriv (Matrix.rnApprox Mf G Q) 0 ≠
Matrix.rnApprox Mdf G Q 0`. -/
theorem deriv_rnApprox_ne_rnApprox_deriv :
    let Q : Fin 2 → ℝ → ℝ := ![fun _ ↦ 1, fun x ↦ x]
    let G := contMomentMatrix (-1) 1 (fun _ ↦ 1) Q
    let Mf := contMomentMatrix (-1) 1 (fun x ↦ x ^ 3) Q
    let Mdf := contMomentMatrix (-1) 1 (fun x ↦ 3 * x ^ 2) Q
    deriv (Matrix.rnApprox Mf G Q) 0 ≠ Matrix.rnApprox Mdf G Q 0 := by
  intro Q G Mf Mdf
  rw [show deriv (Matrix.rnApprox Mf G Q) 0 = 6 / 5 from deriv_rnApprox_cubic_zero_eq,
    show Matrix.rnApprox Mdf G Q 0 = 1 from rnApprox_deriv_cubic_zero_eq]
  norm_num

/-- **Combined witness for non-commutation of interpolation and differentiation**: for `f(x) =
x^3` with exact derivative `deriv f = fun x ↦ 3 * x^2` on `[-1, 1]` and positive-definite Gram
matrix `G`, differentiating the interpolant of `f` fails to recover the interpolant of `deriv f`
for both least squares (`3 / 5 ≠ 1`) and Radon--Nikodym (`6 / 5 ≠ 1`). -/
theorem interp_deriv_noncommutation_cubic :
    let f : ℝ → ℝ := fun x ↦ x ^ 3
    let df : ℝ → ℝ := fun x ↦ 3 * x ^ 2
    let Q : Fin 2 → ℝ → ℝ := ![fun _ ↦ 1, fun x ↦ x]
    let G := contMomentMatrix (-1) 1 (fun _ ↦ 1) Q
    let bf : Fin 2 → ℝ := fun j ↦ ∫ x in (-1 : ℝ)..1, f x * Q j x
    let bdf : Fin 2 → ℝ := fun j ↦ ∫ x in (-1 : ℝ)..1, df x * Q j x
    let Mf := contMomentMatrix (-1) 1 f Q
    let Mdf := contMomentMatrix (-1) 1 df Q
    deriv f = df ∧ G.PosDef ∧
      deriv (Matrix.lsApprox G bf Q) 0 = 3 / 5 ∧ Matrix.lsApprox G bdf Q 0 = 1 ∧
      deriv (Matrix.lsApprox G bf Q) 0 ≠ Matrix.lsApprox G bdf Q 0 ∧
      deriv (Matrix.rnApprox Mf G Q) 0 = 6 / 5 ∧ Matrix.rnApprox Mdf G Q 0 = 1 ∧
      deriv (Matrix.rnApprox Mf G Q) 0 ≠ Matrix.rnApprox Mdf G Q 0 := by
  intro f df Q G bf bdf Mf Mdf
  have hdf : deriv f = df := by ext x; simp [f, df]
  exact ⟨hdf, contGram_finTwo_posDef, deriv_lsApprox_cubic_zero_eq, lsApprox_deriv_cubic_zero_eq,
    deriv_lsApprox_ne_lsApprox_deriv, deriv_rnApprox_cubic_zero_eq, rnApprox_deriv_cubic_zero_eq,
    deriv_rnApprox_ne_rnApprox_deriv⟩

end InterpDerivNonCommutation

/-! ### 4. 1D Extremal Eigenpolynomial `n - 1` Simple Real Distinct Roots & Off-Support Witness -/

section ExtremalEigenpolynomialRoots

open Polynomial

/-- Every Hankel-type polynomial moment matrix `M_{jk} = L (P_j * P_k)` built from a linear
functional `L : ℝ[X] →ₗ[ℝ] ℝ` is symmetric. -/
theorem isHermitian_linearMap_momentMatrix {n : ℕ} (L : ℝ[X] →ₗ[ℝ] ℝ) (P : Fin n → ℝ[X]) :
    (Matrix.of fun j k ↦ L (P j * P k)).IsHermitian := by
  ext j k
  simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.of_apply, mul_comm (P k) (P j)]

private lemma map_sum_C_mul_mul {n : ℕ} (Φ : ℝ[X] →ₗ[ℝ] ℝ) (P : Fin n → ℝ[X])
    (u w : Fin n → ℝ) :
    Φ ((∑ j : Fin n, C (u j) * P j) * (∑ k : Fin n, C (w k) * P k)) =
      dotProduct u ((Matrix.of fun j k ↦ Φ (P j * P k)) *ᵥ w) := by
  have hexp : (∑ j : Fin n, C (u j) * P j) * (∑ k : Fin n, C (w k) * P k) =
      ∑ j : Fin n, ∑ k : Fin n, (u j * w k) • (P j * P k) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Algebra.smul_def, algebraMap_eq, map_mul]
    ring
  rw [hexp, map_sum, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_sum, Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, smul_eq_mul, Matrix.of_apply]
  ring

private lemma exists_quadratic_sq_add_sq_dvd_of_not_splits_nodup {ψ : ℝ[X]} (hψ : ψ ≠ 0)
    (hnot : ¬ (ψ.Splits ∧ ψ.roots.Nodup)) :
    ∃ a b : ℝ, ((X - C a) ^ 2 + C (b ^ 2)) ∣ ψ := by
  by_cases hcomplex : ∃ z : ℂ, aeval z ψ = 0 ∧ z.im ≠ 0
  · obtain ⟨z, hz0, hzim⟩ := hcomplex
    refine ⟨z.re, z.im, ?_⟩
    have hdvd := ψ.quadratic_dvd_of_aeval_eq_zero_im_ne_zero hz0 hzim
    have hnorm : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have hpoly : X ^ 2 - C (2 * z.re) * X + C (‖z‖ ^ 2) = (X - C z.re) ^ 2 + C (z.im ^ 2) := by
      rw [hnorm]; simp only [map_add, map_pow, map_mul, map_ofNat]; ring
    rwa [hpoly] at hdvd
  · push Not at hcomplex
    have hsplit : ψ.Splits :=
      (IsAlgClosed.splits (ψ.map (algebraMap ℝ ℂ))).of_splits_algebraMap fun z hz ↦
        ⟨z.re, Complex.ext rfl (hcomplex z (mem_rootSet.mp hz).2).symm⟩
    have hnnodup : ¬ ψ.roots.Nodup := fun hnd ↦ hnot ⟨hsplit, hnd⟩
    classical
    rw [Multiset.nodup_iff_count_le_one] at hnnodup
    push Not at hnnodup
    obtain ⟨r, hr⟩ := hnnodup
    have hmult : 2 ≤ ψ.rootMultiplicity r := by rw [← count_roots]; omega
    exact ⟨r, 0, by simpa using (le_rootMultiplicity_iff hψ).mp hmult⟩

private lemma splits_nodup_of_pos_semidef_functional {n : ℕ} {ψ : ℝ[X]} (hψ : ψ ≠ 0)
    (hdeg_le : ψ.natDegree ≤ n - 1) {Φ : ℝ[X] →ₗ[ℝ] ℝ}
    (horth : ∀ r ∈ degreeLT ℝ n, Φ (ψ * r) = 0)
    (hnonneg : ∀ q ∈ degreeLT ℝ n, 0 ≤ Φ (q ^ 2))
    (heq_zero : ∀ q ∈ degreeLT ℝ n, Φ (q ^ 2) = 0 → ∃ c : ℝ, q = C c * ψ) :
    ψ.Splits ∧ ψ.roots.Nodup ∧ ψ.roots.toFinset.card = ψ.natDegree := by
  have hmain : ψ.Splits ∧ ψ.roots.Nodup := by
    by_contra hnot
    obtain ⟨a, b, q, hψ_eq⟩ := exists_quadratic_sq_add_sq_dvd_of_not_splits_nodup hψ hnot
    have hq_ne : q ≠ 0 := right_ne_zero_of_mul (hψ_eq ▸ hψ)
    set Q₂ : ℝ[X] := (X - C a) ^ 2 + C (b ^ 2)
    have hXa_deg : ((X - C a) ^ 2).natDegree = 2 := by
      rw [(monic_X_sub_C a).natDegree_pow 2, natDegree_X_sub_C, mul_one]
    have hQ₂_deg : Q₂.natDegree = 2 := by
      have hlt : (C (b ^ 2) : ℝ[X]).natDegree < ((X - C a) ^ 2).natDegree := by
        rw [natDegree_C, hXa_deg]
        exact Nat.zero_lt_two
      exact (natDegree_add_eq_left_of_natDegree_lt hlt).trans hXa_deg
    have hQ₂_ne : Q₂ ≠ 0 := fun h0 ↦ by rw [h0, natDegree_zero] at hQ₂_deg; norm_num at hQ₂_deg
    have hsum_deg : ψ.natDegree = 2 + q.natDegree := by
      have hm := congrArg natDegree hψ_eq
      rwa [natDegree_mul hQ₂_ne hq_ne, hQ₂_deg] at hm
    have hψ2 : 2 ≤ ψ.natDegree := by omega
    have hn3 : 3 ≤ n := by omega
    have hq_deg : q.natDegree = ψ.natDegree - 2 := by omega
    let p₁ : ℝ[X] := (X - C a) * q
    let p₂ : ℝ[X] := C b * q
    have hp₁_ne : p₁ ≠ 0 := mul_ne_zero (X_sub_C_ne_zero a) hq_ne
    have hp₁_deg : p₁.natDegree = ψ.natDegree - 1 := by
      rw [natDegree_mul (X_sub_C_ne_zero a) hq_ne, natDegree_X_sub_C, hq_deg]; omega
    have hp₂_deg : p₂.natDegree ≤ ψ.natDegree - 2 :=
      natDegree_mul_le.trans (by rw [@natDegree_C ℝ _ b, zero_add, hq_deg])
    have hq_lt : q.natDegree < n := by omega
    have hp₁_lt : p₁.natDegree < n := by omega
    have hp₂_lt : p₂.natDegree < n := hp₂_deg.trans_lt (by omega)
    have hq_mem : q ∈ degreeLT ℝ n :=
      mem_degreeLT.mpr (degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hq_lt))
    have hp₁_mem : p₁ ∈ degreeLT ℝ n :=
      mem_degreeLT.mpr (degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hp₁_lt))
    have hp₂_mem : p₂ ∈ degreeLT ℝ n :=
      mem_degreeLT.mpr (degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hp₂_lt))
    have hsq_id : p₁ ^ 2 + p₂ ^ 2 = ψ * q := by
      dsimp only [p₁, p₂]; rw [hψ_eq]; dsimp only [Q₂]; rw [map_pow]; ring
    have hsum_zero : Φ (p₁ ^ 2) + Φ (p₂ ^ 2) = 0 := by
      rw [← map_add, hsq_id, horth q hq_mem]
    have hp₁_zero : Φ (p₁ ^ 2) = 0 := by
      linarith [hnonneg p₁ hp₁_mem, hnonneg p₂ hp₂_mem]
    obtain ⟨c, hc⟩ := heq_zero p₁ hp₁_mem hp₁_zero
    have hc_ne : c ≠ 0 := fun hc0 ↦ hp₁_ne (by rwa [hc0, map_zero, zero_mul] at hc)
    have hdeg_eq : p₁.natDegree = ψ.natDegree := by rw [hc, natDegree_C_mul hc_ne]
    rw [hp₁_deg] at hdeg_eq
    omega
  exact ⟨hmain.1, hmain.2,
    by rw [Multiset.toFinset_card_of_nodup hmain.2, ← hmain.1.natDegree_eq_card_roots]⟩

private lemma extremalEigenpoly_splits_nodup_signed {n : ℕ} {P : Fin n → ℝ[X]}
    (hspan : Submodule.span ℝ (Set.range P) = degreeLT ℝ n) (L Lg : ℝ[X] →ₗ[ℝ] ℝ)
    (hL : (Matrix.of fun j k ↦ Lg (P j * P k)).IsHermitian)
    (hR : (Matrix.of fun j k ↦ L (P j * P k)).PosDef) {i₀ : Fin n} (s : ℝ)
    (hs : ∀ i : Fin n, i ≠ i₀ →
      0 < s * (Matrix.pencilEigenvalues hL hR i - Matrix.pencilEigenvalues hL hR i₀)) :
    let ψ := ∑ k : Fin n, C (Matrix.pencilEigenvector hL hR i₀ k) * P k
    ψ.Splits ∧ ψ.roots.Nodup ∧ ψ.roots.toFinset.card = ψ.natDegree := by
  intro ψ
  set ML := Matrix.of fun j k ↦ Lg (P j * P k)
  set MR := Matrix.of fun j k ↦ L (P j * P k)
  set lam := Matrix.pencilEigenvalues hL hR i₀
  set v₀ := Matrix.pencilEigenvector hL hR i₀
  let Φ : ℝ[X] →ₗ[ℝ] ℝ := s • (Lg - lam • L)
  have hMΦ : (Matrix.of fun j k ↦ Φ (P j * P k)) = s • (ML - lam • MR) := by
    ext j k; simp [Φ, ML, MR]
  have hψ_ne : ψ ≠ 0 := fun h0 ↦ by
    have hnorm := Matrix.dotProduct_pencilEigenvector_mulVec_right hL hR i₀ i₀
    rw [ite_eq_left rfl, ← map_sum_C_mul_mul L P v₀ v₀] at hnorm
    change L (ψ * ψ) = 1 at hnorm
    rw [h0, zero_mul, map_zero] at hnorm
    norm_num at hnorm
  have hψ_mem : ψ ∈ degreeLT ℝ n := by
    rw [← hspan]
    refine Submodule.sum_mem _ fun k _ ↦ ?_
    rw [C_mul']
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  have hψ_lt : ψ.natDegree < n := by
    have hdeg_lt := mem_degreeLT.mp hψ_mem
    rwa [degree_eq_natDegree hψ_ne, Nat.cast_lt] at hdeg_lt
  have hdeg_le : ψ.natDegree ≤ n - 1 := Nat.le_sub_one_of_lt hψ_lt
  have hexists_coords : ∀ q ∈ degreeLT ℝ n, ∃ u : Fin n → ℝ, q = ∑ k : Fin n, C (u k) * P k := by
    intro q hq
    rw [← hspan, Submodule.mem_span_range_iff_exists_fun] at hq
    obtain ⟨u, rfl⟩ := hq
    exact ⟨u, Finset.sum_congr rfl fun k _ ↦ (C_mul' (u k) (P k)).symm⟩
  have hquad_eq : ∀ u : Fin n → ℝ,
      dotProduct u ((s • (ML - lam • MR)) *ᵥ u) =
        ∑ i : Fin n, s * (Matrix.pencilEigenvalues hL hR i - lam) *
          dotProduct (Matrix.pencilEigenvector hL hR i) (MR *ᵥ u) ^ 2 := by
    intro u
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Matrix.sub_mulVec, Matrix.smul_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul,
      Matrix.dotProduct_mulVec_left_eq_sum_mul_sq hL hR u,
      Matrix.dotProduct_mulVec_right_eq_sum_sq hL hR u, Finset.mul_sum,
      ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hterm_nonneg : ∀ (u : Fin n → ℝ) (i : Fin n),
      0 ≤ s * (Matrix.pencilEigenvalues hL hR i - lam) *
        dotProduct (Matrix.pencilEigenvector hL hR i) (MR *ᵥ u) ^ 2 := by
    intro u i
    by_cases hi : i = i₀
    · subst hi; simp [lam]
    · exact mul_nonneg (hs i hi).le (sq_nonneg _)
  refine splits_nodup_of_pos_semidef_functional hψ_ne hdeg_le (Φ := Φ) ?_ ?_ ?_
  · intro r hr
    obtain ⟨w, rfl⟩ := hexists_coords r hr
    rw [mul_comm, map_sum_C_mul_mul Φ P w v₀, hMΦ, Matrix.smul_mulVec, Matrix.sub_mulVec,
      Matrix.smul_mulVec, Matrix.pencilEigenvector_mulVec_eq hL hR i₀, sub_self, smul_zero,
      dotProduct_zero]
  · intro q hq
    obtain ⟨u, rfl⟩ := hexists_coords q hq
    rw [sq, map_sum_C_mul_mul Φ P u u, hMΦ, hquad_eq u]
    exact Finset.sum_nonneg fun i _ ↦ hterm_nonneg u i
  · intro q hq hzero
    obtain ⟨u, rfl⟩ := hexists_coords q hq
    rw [sq, map_sum_C_mul_mul Φ P u u, hMΦ, hquad_eq u] at hzero
    have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ hterm_nonneg u i)).mp hzero
    have horth_i : ∀ i : Fin n, i ≠ i₀ →
        dotProduct (Matrix.pencilEigenvector hL hR i) (MR *ᵥ u) = 0 := by
      intro i hi
      rcases mul_eq_zero.mp (hall i (Finset.mem_univ i)) with hpos | hsq
      · exact ((hs i hi).ne' hpos).elim
      · exact sq_eq_zero_iff.mp hsq
    set c : ℝ := dotProduct v₀ (MR *ᵥ u)
    have hu_eq : u = c • v₀ := by
      nth_rw 1 [Matrix.pencilEigenvector_expand hL hR u]
      rw [Finset.sum_eq_single i₀]
      · intro i _ hi; rw [horth_i i hi, zero_smul]
      · intro hmem; exact (hmem (Finset.mem_univ i₀)).elim
    refine ⟨c, ?_⟩
    rw [hu_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change C (c * v₀ k) * P k = C c * (C (v₀ k) * P k)
    rw [map_mul, mul_assoc]

/-- **1D extremal eigenpolynomial root splitting without degree maximality (simple minimum)**:
for a polynomial family `P : Fin n → ℝ[X]` spanning `Polynomial.degreeLT ℝ n` and linear
functionals `L Lg : ℝ[X] →ₗ[ℝ] ℝ` with positive-definite Gram matrix `MR`, if `i₀ : Fin n` is a
simple global minimum generalized eigenvalue, then `ψ = ∑ k, C (v_{i₀} k) * P k` splits over `ℝ`
with `ψ.natDegree` simple distinct real roots (even when `ψ.natDegree < n - 1`). -/
theorem extremalEigenpoly_splits_nodup_of_simple_min {n : ℕ} {P : Fin n → ℝ[X]}
    (hspan : Submodule.span ℝ (Set.range P) = degreeLT ℝ n) (L Lg : ℝ[X] →ₗ[ℝ] ℝ)
    (hL : (Matrix.of fun j k ↦ Lg (P j * P k)).IsHermitian)
    (hR : (Matrix.of fun j k ↦ L (P j * P k)).PosDef) {i₀ : Fin n}
    (hmin : ∀ i : Fin n, i ≠ i₀ →
      Matrix.pencilEigenvalues hL hR i₀ < Matrix.pencilEigenvalues hL hR i) :
    let ψ := ∑ k : Fin n, C (Matrix.pencilEigenvector hL hR i₀ k) * P k
    ψ.Splits ∧ ψ.roots.Nodup ∧ ψ.roots.toFinset.card = ψ.natDegree :=
  extremalEigenpoly_splits_nodup_signed hspan L Lg hL hR 1
    (fun i hi ↦ by linarith [hmin i hi])

/-- **1D extremal eigenpolynomial root splitting without degree maximality (simple maximum)**:
if `i₀ : Fin n` is a simple global maximum generalized eigenvalue, then `ψ = ∑ k, C (v_{i₀} k) *
P k` splits over `ℝ` with `ψ.natDegree` simple distinct real roots. -/
theorem extremalEigenpoly_splits_nodup_of_simple_max {n : ℕ} {P : Fin n → ℝ[X]}
    (hspan : Submodule.span ℝ (Set.range P) = degreeLT ℝ n) (L Lg : ℝ[X] →ₗ[ℝ] ℝ)
    (hL : (Matrix.of fun j k ↦ Lg (P j * P k)).IsHermitian)
    (hR : (Matrix.of fun j k ↦ L (P j * P k)).PosDef) {i₀ : Fin n}
    (hmax : ∀ i : Fin n, i ≠ i₀ →
      Matrix.pencilEigenvalues hL hR i < Matrix.pencilEigenvalues hL hR i₀) :
    let ψ := ∑ k : Fin n, C (Matrix.pencilEigenvector hL hR i₀ k) * P k
    ψ.Splits ∧ ψ.roots.Nodup ∧ ψ.roots.toFinset.card = ψ.natDegree :=
  extremalEigenpoly_splits_nodup_signed hspan L Lg hL hR (-1)
    (fun i hi ↦ by linarith [hmax i hi])

/-- **1D extremal eigenpolynomial root theorem (simple global minimum)**: for a polynomial
family `P : Fin n → ℝ[X]` spanning `Polynomial.degreeLT ℝ n` and linear functionals `L Lg : ℝ[X]
→ₗ[ℝ] ℝ` with positive-definite Gram matrix `MR = Matrix.of fun j k ↦ L (P j * P k)`, if `i₀ :
Fin n` is a simple global minimum generalized eigenvalue and `ψ = ∑ k, C (v_{i₀} k) * P k` has
exact degree `n - 1`, then `ψ` splits over `ℝ` with `n - 1` simple distinct real roots. -/
theorem extremalEigenpoly_splits_nodup_of_min {n : ℕ} {P : Fin n → ℝ[X]}
    (hspan : Submodule.span ℝ (Set.range P) = degreeLT ℝ n) (L Lg : ℝ[X] →ₗ[ℝ] ℝ)
    (hL : (Matrix.of fun j k ↦ Lg (P j * P k)).IsHermitian)
    (hR : (Matrix.of fun j k ↦ L (P j * P k)).PosDef) {i₀ : Fin n}
    (hmin : ∀ i : Fin n, i ≠ i₀ →
      Matrix.pencilEigenvalues hL hR i₀ < Matrix.pencilEigenvalues hL hR i)
    (hdeg : (∑ k : Fin n, C (Matrix.pencilEigenvector hL hR i₀ k) * P k).natDegree = n - 1) :
    let ψ := ∑ k : Fin n, C (Matrix.pencilEigenvector hL hR i₀ k) * P k
    ψ.Splits ∧ ψ.roots.Nodup ∧ ψ.roots.toFinset.card = n - 1 := by
  have h := extremalEigenpoly_splits_nodup_of_simple_min hspan L Lg hL hR hmin
  exact ⟨h.1, h.2.1, h.2.2.trans hdeg⟩

/-- **1D extremal eigenpolynomial root theorem (simple global maximum)**: for a polynomial
family `P : Fin n → ℝ[X]` spanning `Polynomial.degreeLT ℝ n` and linear functionals `L Lg : ℝ[X]
→ₗ[ℝ] ℝ` with positive-definite Gram matrix `MR = Matrix.of fun j k ↦ L (P j * P k)`, if `i₀ :
Fin n` is a simple global maximum generalized eigenvalue and `ψ = ∑ k, C (v_{i₀} k) * P k` has
exact degree `n - 1`, then `ψ` splits over `ℝ` with `n - 1` simple distinct real roots. -/
theorem extremalEigenpoly_splits_nodup_of_max {n : ℕ} {P : Fin n → ℝ[X]}
    (hspan : Submodule.span ℝ (Set.range P) = degreeLT ℝ n) (L Lg : ℝ[X] →ₗ[ℝ] ℝ)
    (hL : (Matrix.of fun j k ↦ Lg (P j * P k)).IsHermitian)
    (hR : (Matrix.of fun j k ↦ L (P j * P k)).PosDef) {i₀ : Fin n}
    (hmax : ∀ i : Fin n, i ≠ i₀ →
      Matrix.pencilEigenvalues hL hR i < Matrix.pencilEigenvalues hL hR i₀)
    (hdeg : (∑ k : Fin n, C (Matrix.pencilEigenvector hL hR i₀ k) * P k).natDegree = n - 1) :
    let ψ := ∑ k : Fin n, C (Matrix.pencilEigenvector hL hR i₀ k) * P k
    ψ.Splits ∧ ψ.roots.Nodup ∧ ψ.roots.toFinset.card = n - 1 := by
  have h := extremalEigenpoly_splits_nodup_of_simple_max hspan L Lg hL hR hmax
  exact ⟨h.1, h.2.1, h.2.2.trans hdeg⟩

private lemma integral_quad_mul_pow_symm_unit (m : ℕ) :
    ∫ x in (-1 : ℝ)..1, (165 * x ^ 2 + 24 * x) * x ^ m =
      165 * (((1 : ℝ) ^ (m + 3) - (-1 : ℝ) ^ (m + 3)) / (m + 2 + 1 : ℝ)) +
        24 * (((1 : ℝ) ^ (m + 2) - (-1 : ℝ) ^ (m + 2)) / (m + 1 + 1 : ℝ)) := by
  have ha : IntervalIntegrable (fun x : ℝ ↦ 165 * x ^ (m + 2)) MeasureTheory.volume (-1) 1 :=
    (continuous_const.mul (continuous_pow (m + 2))).intervalIntegrable (-1) 1
  have hb : IntervalIntegrable (fun x : ℝ ↦ 24 * x ^ (m + 1)) MeasureTheory.volume (-1) 1 :=
    (continuous_const.mul (continuous_pow (m + 1))).intervalIntegrable (-1) 1
  have hcongr : (∫ x in (-1 : ℝ)..1, (165 * x ^ 2 + 24 * x) * x ^ m) =
      ∫ x in (-1 : ℝ)..1, (165 * x ^ (m + 2) + 24 * x ^ (m + 1)) :=
    intervalIntegral.integral_congr fun x _ ↦ by ring
  rw [hcongr, intervalIntegral.integral_add ha hb, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_pow_symm_unit (m + 2),
    integral_pow_symm_unit (m + 1)]
  push_cast
  rfl

private lemma finTwo_simple_min_of_rankOne {ML MR : Matrix (Fin 2) (Fin 2) ℝ}
    (hL : ML.IsHermitian) (hR : MR.PosDef) {lam₀ c a b : ℝ} (hc : 0 < c)
    (hab : a ≠ 0 ∨ b ≠ 0)
    (hquad : ∀ u : Fin 2 → ℝ, dotProduct u ((ML - lam₀ • MR) *ᵥ u) = c * (a * u 0 + b * u 1) ^ 2) :
    ∃ i₀ : Fin 2,
      Matrix.pencilEigenvalues hL hR i₀ = lam₀ ∧
      (∀ i : Fin 2, i ≠ i₀ → lam₀ < Matrix.pencilEigenvalues hL hR i) ∧
      a * Matrix.pencilEigenvector hL hR i₀ 0 + b * Matrix.pencilEigenvector hL hR i₀ 1 = 0 := by
  obtain ⟨i₀, hi₀_min⟩ := Matrix.exists_min_pencilEigenvalue hL hR
  have hray_ge : ∀ u : Fin 2 → ℝ, u ≠ 0 → lam₀ ≤ Matrix.genRayleighQuotient ML MR u := by
    intro u hu
    have hden : 0 < dotProduct u (MR *ᵥ u) := by
      simpa only [star_trivial] using hR.dotProduct_mulVec_pos hu
    rw [Matrix.genRayleighQuotient_def, le_div_iff₀ hden]
    have hq := hquad u
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul] at hq
    nlinarith [mul_nonneg hc.le (sq_nonneg (a * u 0 + b * u 1))]
  have hlam_ge : lam₀ ≤ Matrix.pencilEigenvalues hL hR i₀ := by
    rw [← Matrix.genRayleighQuotient_pencilEigenvector hL hR i₀]
    exact hray_ge _ (Matrix.pencilEigenvector_ne_zero hL hR i₀)
  let w : Fin 2 → ℝ := ![b, -a]
  have hw_ne : w ≠ 0 := fun h0 ↦ by
    rcases hab with ha | hb
    · have := congrFun h0 1; simp [w, ha] at this
    · have := congrFun h0 0; simp [w, hb] at this
  have hlam_le : Matrix.pencilEigenvalues hL hR i₀ ≤ lam₀ := by
    have hw_ray : Matrix.genRayleighQuotient ML MR w = lam₀ := by
      have hden : 0 < dotProduct w (MR *ᵥ w) := by
        simpa only [star_trivial] using hR.dotProduct_mulVec_pos hw_ne
      rw [Matrix.genRayleighQuotient_def, div_eq_iff hden.ne']
      have hq := hquad w
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
        smul_eq_mul] at hq
      simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one] at hq
      linarith [show c * (a * b + b * -a) ^ 2 = 0 by ring]
    rw [← hw_ray]
    exact Matrix.min_pencilEigenvalue_le_genRayleighQuotient hL hR hi₀_min hw_ne
  have hlam_eq : Matrix.pencilEigenvalues hL hR i₀ = lam₀ := le_antisymm hlam_le hlam_ge
  have hker : ∀ u : Fin 2 → ℝ, ML *ᵥ u = lam₀ • (MR *ᵥ u) → a * u 0 + b * u 1 = 0 := by
    intro u hu
    have hq := hquad u
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, hu, sub_self, dotProduct_zero] at hq
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hq.symm).resolve_left hc.ne')
  set v₀ := Matrix.pencilEigenvector hL hR i₀
  have hv₀_ker : a * v₀ 0 + b * v₀ 1 = 0 :=
    hker v₀ (by simpa only [hlam_eq] using Matrix.pencilEigenvector_mulVec_eq hL hR i₀)
  refine ⟨i₀, hlam_eq, fun i hi ↦ ?_, hv₀_ker⟩
  refine lt_of_le_of_ne (hlam_eq ▸ hi₀_min i) fun heq ↦ ?_
  set vi := Matrix.pencilEigenvector hL hR i
  have hvi_ker : a * vi 0 + b * vi 1 = 0 :=
    hker vi (by simpa only [← heq] using Matrix.pencilEigenvector_mulVec_eq hL hR i)
  have horth := Matrix.dotProduct_pencilEigenvector_mulVec_right hL hR i i₀
  change dotProduct vi (MR *ᵥ v₀) = _ at horth
  rw [ite_eq_right hi] at horth
  have hMR_self := Matrix.dotProduct_pencilEigenvector_mulVec_right hL hR i₀ i₀
  change dotProduct v₀ (MR *ᵥ v₀) = _ at hMR_self
  rw [ite_eq_left rfl] at hMR_self
  rcases hab with ha | hb
  · have hprop : vi = (vi 1 / v₀ 1) • v₀ := by
      have hv₀1 : v₀ 1 ≠ 0 := fun h0 ↦ Matrix.pencilEigenvector_ne_zero hL hR i₀ (by
        ext j; fin_cases j
        · exact mul_eq_zero.mp (by simpa [h0] using hv₀_ker) |>.resolve_left ha
        · exact h0)
      ext j; fin_cases j
      · simp only [Pi.smul_apply, smul_eq_mul]
        have : a * (vi 0 - (vi 1 / v₀ 1) * v₀ 0) = 0 := by
          field_simp [hv₀1]
          linear_combination v₀ 1 * hvi_ker - vi 1 * hv₀_ker
        exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left ha)
      · simp [div_mul_cancel₀ _ hv₀1]
    rw [hprop, smul_dotProduct, smul_eq_mul, hMR_self, mul_one] at horth
    exact Matrix.pencilEigenvector_ne_zero hL hR i (show vi = 0 by rw [hprop, horth, zero_smul])
  · have hprop : vi = (vi 0 / v₀ 0) • v₀ := by
      have hv₀0 : v₀ 0 ≠ 0 := fun h0 ↦ Matrix.pencilEigenvector_ne_zero hL hR i₀ (by
        ext j; fin_cases j
        · exact h0
        · exact mul_eq_zero.mp (by simpa [h0] using hv₀_ker) |>.resolve_left hb)
      ext j; fin_cases j
      · simp [div_mul_cancel₀ _ hv₀0]
      · simp only [Pi.smul_apply, smul_eq_mul]
        have : b * (vi 1 - (vi 0 / v₀ 0) * v₀ 1) = 0 := by
          field_simp [hv₀0]
          linear_combination v₀ 0 * hvi_ker - vi 0 * hv₀_ker
        exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hb)
    rw [hprop, smul_dotProduct, smul_eq_mul, hMR_self, mul_one] at horth
    exact Matrix.pencilEigenvector_ne_zero hL hR i (show vi = 0 by rw [hprop, horth, zero_smul])

/-- **Off-support root witness for 1D extremal eigenpolynomials**: on `[-1, 1]` with `dμ = dx`,
polynomial basis `P = ![1, X]`, and `g(x) = 165 x^2 + 24 x`, the minimum generalized eigenvalue is
`51` (simple), and the minimum eigenpolynomial `ψ^{[min]}` is a nonzero scalar multiple of `X - 2`,
whose unique real root `2` lies strictly outside `[-1, 1]`. -/
theorem extremalEigenpoly_off_support_witness :
    let P : Fin 2 → ℝ[X] := ![1, X]
    let Q : Fin 2 → ℝ → ℝ := fun j x ↦ (P j).eval x
    let g : ℝ → ℝ := fun x ↦ 165 * x ^ 2 + 24 * x
    let MR := contMomentMatrix (-1) 1 (fun _ ↦ 1) Q
    let ML := contMomentMatrix (-1) 1 g Q
    ∃ (hL : ML.IsHermitian) (hR : MR.PosDef) (i₀ : Fin 2),
      Submodule.span ℝ (Set.range P) = degreeLT ℝ 2 ∧
      ML - (51 : ℝ) • MR = Matrix.of ![![8, 16], ![16, 32]] ∧
      Matrix.pencilEigenvalues hL hR i₀ = 51 ∧
      (∀ i : Fin 2, i ≠ i₀ → 51 < Matrix.pencilEigenvalues hL hR i) ∧
      (let ψ := ∑ k : Fin 2, C (Matrix.pencilEigenvector hL hR i₀ k) * P k
       ψ.natDegree = 1 ∧ (∃ c : ℝ, c ≠ 0 ∧ ψ = C c * (X - C 2)) ∧
       ψ.roots = {2} ∧ (2 : ℝ) ∉ Set.Icc (-1 : ℝ) 1) := by
  intro P Q g MR ML
  have hQ_eq : Q = ![fun _ ↦ (1 : ℝ), fun x ↦ x] := by
    ext j x; fin_cases j <;> simp [Q, P]
  have hMR_eq : MR = Matrix.diagonal ![2, 2 / 3] := by
    change contMomentMatrix (-1) 1 (fun _ ↦ 1) Q = _; rw [hQ_eq, contGram_finTwo_eq]
  have hML_eq : ML = Matrix.of ![![110, 16], ![16, 66]] := by
    change contMomentMatrix (-1) 1 g Q = _
    rw [hQ_eq, ← Matrix.ext_iff, Fin.forall_fin_two]
    simp only [Fin.forall_fin_two, contMomentMatrix_apply_aux, g, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.of_apply]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · have h := integral_quad_mul_pow_symm_unit 0; norm_num at h; simpa using h
    · have h := integral_quad_mul_pow_symm_unit 1; norm_num at h
      rw [intervalIntegral.integral_congr
        (fun x _ ↦ show (165 * x ^ 2 + 24 * x) * 1 * x = (165 * x ^ 2 + 24 * x) * x by ring), h]
    · have h := integral_quad_mul_pow_symm_unit 1; norm_num at h
      rw [intervalIntegral.integral_congr
        (fun x _ ↦ show (165 * x ^ 2 + 24 * x) * x * 1 = (165 * x ^ 2 + 24 * x) * x by ring), h]
    · have h := integral_quad_mul_pow_symm_unit 2; norm_num at h
      rw [intervalIntegral.integral_congr
        (fun x _ ↦ show (165 * x ^ 2 + 24 * x) * x * x = (165 * x ^ 2 + 24 * x) * x ^ 2 by ring),
        h]
  have hshift : ML - (51 : ℝ) • MR = Matrix.of ![![8, 16], ![16, 32]] := by
    rw [hML_eq, hMR_eq, ← Matrix.ext_iff, Fin.forall_fin_two]
    simp only [Fin.forall_fin_two]; norm_num
  have hL : ML.IsHermitian := isHermitian_contMomentMatrix (-1) 1 g Q
  have hR : MR.PosDef := by
    change (contMomentMatrix (-1) 1 (fun _ ↦ 1) Q).PosDef; rw [hQ_eq]; exact contGram_finTwo_posDef
  have hP_deg : ∀ i : Fin 2, (P i).natDegree = (i : ℕ) :=
    Fin.forall_fin_two.mpr ⟨by simp [P], by simp [P]⟩
  have hspan : Submodule.span ℝ (Set.range P) = degreeLT ℝ 2 :=
    span_range_eq_degreeLT_of_natDegree_eq (by omega) hP_deg (by simp [P])
  have hquad_shift : ∀ u : Fin 2 → ℝ,
      dotProduct u ((ML - (51 : ℝ) • MR) *ᵥ u) = 8 * (1 * u 0 + 2 * u 1) ^ 2 := by
    intro u; rw [hshift]
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  obtain ⟨i₀, hlam_eq, hstrict, hker⟩ :=
    finTwo_simple_min_of_rankOne hL hR (by norm_num) (Or.inl one_ne_zero) hquad_shift
  set v₀ := Matrix.pencilEigenvector hL hR i₀
  have hv₀_rel : v₀ 0 = -2 * v₀ 1 := by linarith
  have hv₀1_ne : v₀ 1 ≠ 0 := fun h0 ↦ Matrix.pencilEigenvector_ne_zero hL hR i₀ (by
    ext j; fin_cases j <;> dsimp
    · linarith
    · exact h0)
  refine ⟨hL, hR, i₀, hspan, hshift, hlam_eq, hstrict, ?_⟩
  set ψ := ∑ k : Fin 2, C (v₀ k) * P k
  have hψ_fac : ψ = C (v₀ 1) * (X - C 2) := by
    simp only [ψ, Fin.sum_univ_two, P, Matrix.cons_val_zero, Matrix.cons_val_one, hv₀_rel,
      map_mul, map_neg, map_ofNat]
    ring
  exact ⟨by rw [hψ_fac, natDegree_C_mul hv₀1_ne, natDegree_X_sub_C],
    ⟨v₀ 1, hv₀1_ne, hψ_fac⟩,
    by rw [hψ_fac, roots_C_mul _ hv₀1_ne, roots_X_sub_C],
    by simp only [Set.mem_Icc]; norm_num⟩

/-- **Sharpness counterexample for the `natDegree = n - 1` hypothesis**: on `[-1, 1]` with `dμ =
dx`, basis `P = ![1, X]` (`n = 2`), and `g(x) = x^2`, the minimal generalized eigenvalue `λ^{[min]}
= 1 / 3` is strictly simple (`λ^{[min]} < 3 / 5 = λ^{[max]}`), yet `ψ^{[min]}` is a nonzero
constant (`natDegree = 0 < 1`) and thus has `0 ≠ n - 1` real roots. -/
theorem extremalEigenpoly_deg_lt_counterexample :
    let P : Fin 2 → ℝ[X] := ![1, X]
    let Q : Fin 2 → ℝ → ℝ := fun j x ↦ (P j).eval x
    let g : ℝ → ℝ := fun x ↦ x ^ 2
    let MR := contMomentMatrix (-1) 1 (fun _ ↦ 1) Q
    let ML := contMomentMatrix (-1) 1 g Q
    ∃ (hL : ML.IsHermitian) (hR : MR.PosDef) (i₀ : Fin 2),
      Submodule.span ℝ (Set.range P) = degreeLT ℝ 2 ∧
      Matrix.pencilEigenvalues hL hR i₀ = 1 / 3 ∧
      (∀ i : Fin 2, i ≠ i₀ → 1 / 3 < Matrix.pencilEigenvalues hL hR i) ∧
      (let ψ := ∑ k : Fin 2, C (Matrix.pencilEigenvector hL hR i₀ k) * P k
       ψ.natDegree = 0 ∧ ψ.roots.toFinset.card = 0 ∧ ψ.roots.toFinset.card ≠ 2 - 1) := by
  intro P Q g MR ML
  have hQ_eq : Q = ![fun _ ↦ (1 : ℝ), fun x ↦ x] := by ext j x; fin_cases j <;> simp [Q, P]
  have hMR_eq : MR = Matrix.diagonal ![2, 2 / 3] := by
    change contMomentMatrix (-1) 1 (fun _ ↦ 1) Q = _; rw [hQ_eq, contGram_finTwo_eq]
  have hML_eq : ML = Matrix.diagonal ![2 / 3, 2 / 5] := by
    change contMomentMatrix (-1) 1 g Q = _
    rw [hQ_eq, ← Matrix.ext_iff, Fin.forall_fin_two]
    simp only [Fin.forall_fin_two, contMomentMatrix_apply_aux, g, Matrix.diagonal_apply,
      Fin.ext_iff, Fin.val_zero, Fin.val_one, zero_ne_one, one_ne_zero, ↓reduceIte,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    have h2 := integral_pow_symm_unit 2; norm_num at h2
    have h3 := integral_pow_symm_unit 3; norm_num at h3
    have h4 := integral_pow_symm_unit 4; norm_num at h4
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · simpa using h2
    · rw [intervalIntegral.integral_congr (fun x _ ↦ show x ^ 2 * 1 * x = x ^ 3 by ring), h3]
    · rw [intervalIntegral.integral_congr (fun x _ ↦ show x ^ 2 * x * 1 = x ^ 3 by ring), h3]
    · rw [intervalIntegral.integral_congr (fun x _ ↦ show x ^ 2 * x * x = x ^ 4 by ring), h4]
  have hL : ML.IsHermitian := isHermitian_contMomentMatrix (-1) 1 g Q
  have hR : MR.PosDef := by
    change (contMomentMatrix (-1) 1 (fun _ ↦ 1) Q).PosDef; rw [hQ_eq]; exact contGram_finTwo_posDef
  have hP_deg : ∀ i : Fin 2, (P i).natDegree = (i : ℕ) :=
    Fin.forall_fin_two.mpr ⟨by simp [P], by simp [P]⟩
  have hspan : Submodule.span ℝ (Set.range P) = degreeLT ℝ 2 :=
    span_range_eq_degreeLT_of_natDegree_eq (by omega) hP_deg (by simp [P])
  have hquad_shift : ∀ u : Fin 2 → ℝ,
      dotProduct u ((ML - (1 / 3 : ℝ) • MR) *ᵥ u) = (8 / 45 : ℝ) * (0 * u 0 + 1 * u 1) ^ 2 := by
    intro u; rw [hML_eq, hMR_eq]
    simp only [dotProduct, Matrix.mulVec, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Fin.sum_univ_two, Matrix.diagonal_apply, Fin.ext_iff, Fin.val_zero, Fin.val_one,
      zero_ne_one, one_ne_zero, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  obtain ⟨i₀, hlam_eq, hstrict, hker⟩ :=
    finTwo_simple_min_of_rankOne hL hR (by norm_num) (Or.inr one_ne_zero) hquad_shift
  set v₀ := Matrix.pencilEigenvector hL hR i₀
  have hv₀1 : v₀ 1 = 0 := by linarith
  refine ⟨hL, hR, i₀, hspan, hlam_eq, hstrict, ?_⟩
  set ψ := ∑ k : Fin 2, C (v₀ k) * P k
  have hψ_eq : ψ = C (v₀ 0) := by
    simp [ψ, Fin.sum_univ_two, P, hv₀1]
  dsimp only
  rw [hψ_eq, natDegree_C, roots_C]
  simp

/-- **Sharpness counterexample for strict simplicity of the extremal eigenvalue**: for `n = 3`,
`P = ![1, X, X^2]`, the positive-definite discrete measure `L(p) = p(-1) + p(0) + p(1)`, and
`Lg(p) = L((1 - X^2) * p)`, `MR` is positive definite, `ML` is symmetric, the minimal eigenvalue
`0` is repeated (attained at two distinct eigenindices), and `ψ = X^2` is a minimal
eigenpolynomial (`ML *ᵥ ![0, 0, 1] = 0 • (MR *ᵥ ![0, 0, 1])`) of exact degree `n - 1 = 2` whose
roots are not distinct (`¬ ψ.roots.Nodup` and `ψ.roots.toFinset.card = 1 ≠ 2`). -/
theorem extremalEigenpoly_nonSimple_counterexample :
    let P : Fin 3 → ℝ[X] := ![1, X, X ^ 2]
    let L : ℝ[X] →ₗ[ℝ] ℝ :=
      { toFun := fun p ↦ p.eval (-1) + p.eval 0 + p.eval 1
        map_add' := fun p q ↦ by simp; ring
        map_smul' := fun c p ↦ by simp; ring }
    let Lg : ℝ[X] →ₗ[ℝ] ℝ :=
      { toFun := fun p ↦ L ((1 - X ^ 2) * p)
        map_add' := fun p q ↦ by simp only [mul_add, map_add]
        map_smul' := fun c p ↦ by
          change L ((1 - X ^ 2) * (c • p)) = c • L ((1 - X ^ 2) * p)
          rw [mul_smul_comm, map_smul] }
    let MR := Matrix.of fun j k ↦ L (P j * P k)
    let ML := Matrix.of fun j k ↦ Lg (P j * P k)
    ∃ (hL : ML.IsHermitian) (hR : MR.PosDef),
      Submodule.span ℝ (Set.range P) = degreeLT ℝ 3 ∧
      (∃ i₀ i₁ : Fin 3, i₀ ≠ i₁ ∧
        Matrix.pencilEigenvalues hL hR i₀ = 0 ∧ Matrix.pencilEigenvalues hL hR i₁ = 0) ∧
      (∀ v : Fin 3 → ℝ, 0 ≤ dotProduct v (ML *ᵥ v)) ∧
      (let α : Fin 3 → ℝ := ![0, 0, 1]
       let ψ := ∑ k : Fin 3, C (α k) * P k
       ML *ᵥ α = (0 : ℝ) • (MR *ᵥ α) ∧
       ψ.natDegree = 3 - 1 ∧ ¬ ψ.roots.Nodup ∧ ψ.roots.toFinset.card ≠ 3 - 1) := by
  intro P L Lg MR ML
  have hL : ML.IsHermitian := isHermitian_linearMap_momentMatrix Lg P
  have hMR_quad : ∀ v : Fin 3 → ℝ,
      let q := ∑ k : Fin 3, C (v k) * P k
      dotProduct v (MR *ᵥ v) = q.eval (-1) ^ 2 + q.eval 0 ^ 2 + q.eval 1 ^ 2 := by
    intro v q
    rw [← map_sum_C_mul_mul L P v v, ← sq]
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk, eval_pow, q]
  have hR : MR.PosDef := by
    refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨isHermitian_linearMap_momentMatrix L P,
      fun v hv ↦ ?_⟩
    rw [star_trivial, hMR_quad v]
    set q := ∑ k : Fin 3, C (v k) * P k
    have hq_ev : ∀ x : ℝ, q.eval x = v 0 + v 1 * x + v 2 * x ^ 2 := fun x ↦ by
      simp [q, Fin.sum_univ_three, P]
    have hnn : 0 ≤ q.eval (-1) ^ 2 + q.eval 0 ^ 2 + q.eval 1 ^ 2 := by positivity
    refine lt_of_le_of_ne hnn fun h0 ↦ hv ?_
    have hq0 : q.eval 0 = 0 := by nlinarith [sq_nonneg (q.eval (-1)), sq_nonneg (q.eval 1)]
    have hqm : q.eval (-1) = 0 := by nlinarith [sq_nonneg (q.eval 0), sq_nonneg (q.eval 1)]
    have hqp : q.eval 1 = 0 := by nlinarith [sq_nonneg (q.eval (-1)), sq_nonneg (q.eval 0)]
    rw [hq_ev] at hq0 hqm hqp
    norm_num at hq0 hqm hqp
    ext k; fin_cases k <;> dsimp <;> linarith
  have hML_eq : ML = Matrix.of ![![1, 0, 0], ![0, 0, 0], ![0, 0, 0]] := by
    ext j k
    fin_cases j <;> fin_cases k <;>
      simp [ML, Lg, L, P, eval_mul, eval_sub, eval_one, eval_pow, eval_X]
  have hML_quad : ∀ v : Fin 3 → ℝ, dotProduct v (ML *ᵥ v) = v 0 ^ 2 := by
    intro v; rw [hML_eq]
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three]
    ring
  have hP_deg : ∀ i : Fin 3, (P i).natDegree = (i : ℕ) := fun i ↦ by
    fin_cases i <;> simp [P]
  have hspan : Submodule.span ℝ (Set.range P) = degreeLT ℝ 3 :=
    span_range_eq_degreeLT_of_natDegree_eq (by omega) hP_deg (by simp [P])
  have hnonneg : ∀ i : Fin 3, 0 ≤ Matrix.pencilEigenvalues hL hR i := fun i ↦ by
    have hq := hML_quad (Matrix.pencilEigenvector hL hR i)
    have hnum : dotProduct (Matrix.pencilEigenvector hL hR i)
        (ML *ᵥ Matrix.pencilEigenvector hL hR i) = Matrix.pencilEigenvalues hL hR i := by
      have h := Matrix.dotProduct_pencilEigenvector_mulVec_left hL hR i i
      rwa [ite_eq_left rfl] at h
    linarith [sq_nonneg (Matrix.pencilEigenvector hL hR i 0)]
  have hnot_two_pos : ¬ ∃ i j : Fin 3, i ≠ j ∧
      0 < Matrix.pencilEigenvalues hL hR i ∧ 0 < Matrix.pencilEigenvalues hL hR j := by
    rintro ⟨i, j, hij, hi, hj⟩
    set vi := Matrix.pencilEigenvector hL hR i
    set vj := Matrix.pencilEigenvector hL hR j
    let u : Fin 3 → ℝ := vj 0 • vi - vi 0 • vj
    have hu0 : u 0 = 0 := by simp [u]; ring
    have hu_quad : dotProduct u (ML *ᵥ u) = 0 := by rw [hML_quad u, hu0, zero_pow two_ne_zero]
    have hvi_ML : dotProduct vi (ML *ᵥ vi) = Matrix.pencilEigenvalues hL hR i := by
      have h := Matrix.dotProduct_pencilEigenvector_mulVec_left hL hR i i
      rwa [ite_eq_left rfl] at h
    have hvj_ML : dotProduct vj (ML *ᵥ vj) = Matrix.pencilEigenvalues hL hR j := by
      have h := Matrix.dotProduct_pencilEigenvector_mulVec_left hL hR j j
      rwa [ite_eq_left rfl] at h
    have hvij_ML : dotProduct vi (ML *ᵥ vj) = 0 := by
      have h := Matrix.dotProduct_pencilEigenvector_mulVec_left hL hR i j
      rwa [ite_eq_right hij] at h
    have hvji_ML : dotProduct vj (ML *ᵥ vi) = 0 := by
      have h := Matrix.dotProduct_pencilEigenvector_mulVec_left hL hR j i
      rwa [ite_eq_right hij.symm] at h
    have hu_expand : dotProduct u (ML *ᵥ u) =
        vj 0 ^ 2 * Matrix.pencilEigenvalues hL hR i +
          vi 0 ^ 2 * Matrix.pencilEigenvalues hL hR j := by
      simp only [u, sub_dotProduct, smul_dotProduct, Matrix.mulVec_sub, Matrix.mulVec_smul,
        dotProduct_sub, dotProduct_smul, smul_eq_mul, hvi_ML, hvj_ML, hvij_ML, hvji_ML]
      ring
    have hvi0 : vi 0 = 0 := by
      by_contra hne
      have h1 : 0 ≤ vj 0 ^ 2 * Matrix.pencilEigenvalues hL hR i :=
        mul_nonneg (sq_nonneg _) hi.le
      have h2 : 0 < vi 0 ^ 2 * Matrix.pencilEigenvalues hL hR j :=
        mul_pos (sq_pos_of_ne_zero hne) hj
      linarith
    have hvi_ML' : dotProduct vi (ML *ᵥ vi) = 0 := by rw [hML_quad vi, hvi0, zero_pow two_ne_zero]
    linarith
  have htwo_zero : ∃ i₀ i₁ : Fin 3, i₀ ≠ i₁ ∧
      Matrix.pencilEigenvalues hL hR i₀ = 0 ∧ Matrix.pencilEigenvalues hL hR i₁ = 0 := by
    by_contra hnone
    have hz : ∀ i j : Fin 3, i ≠ j →
        0 < Matrix.pencilEigenvalues hL hR i ∨ 0 < Matrix.pencilEigenvalues hL hR j := by
      intro i j hij
      by_contra hboth
      push Not at hboth
      exact hnone ⟨i, j, hij, le_antisymm hboth.1 (hnonneg i), le_antisymm hboth.2 (hnonneg j)⟩
    have h01 := hz 0 1 (by decide)
    have h02 := hz 0 2 (by decide)
    have h12 := hz 1 2 (by decide)
    rcases h01 with h0 | h1
    · rcases h12 with h1 | h2
      · exact hnot_two_pos ⟨0, 1, by decide, h0, h1⟩
      · exact hnot_two_pos ⟨0, 2, by decide, h0, h2⟩
    · rcases h02 with h0 | h2
      · exact hnot_two_pos ⟨0, 1, by decide, h0, h1⟩
      · exact hnot_two_pos ⟨1, 2, by decide, h1, h2⟩
  refine ⟨hL, hR, hspan, htwo_zero, fun v ↦ by rw [hML_quad v]; positivity, ?_⟩
  intro α ψ
  have hmul : ML *ᵥ α = (0 : ℝ) • (MR *ᵥ α) := by
    rw [hML_eq, zero_smul]
    ext i; fin_cases i <;> simp [α, Matrix.mulVec]
  have hψ_eq : ψ = X ^ 2 := by
    simp [ψ, α, Fin.sum_univ_three, P]
  refine ⟨hmul, by rw [hψ_eq, natDegree_X_pow], ?_, ?_⟩
  · rw [hψ_eq, roots_X_pow]
    intro hnd
    have hcnt := Multiset.nodup_iff_count_le_one.mp hnd 0
    simp at hcnt
  · rw [hψ_eq, roots_X_pow]
    simp

end ExtremalEigenpolynomialRoots

end Papers.arxiv_1611_07386
