module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Jordan S. Ellenberg, "Sumsets as Unions of Sumsets of
Subsets", arXiv:1612.01929 (submitted 2016-12-06, updated 2017-09-07; published
in Discrete Analysis 2017:14 on 2017-09-06, DOI 10.19086/da.2103),
https://arxiv.org/abs/1612.01929. Original paper copyright (c) 2016 the author,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.MvPolynomial.Basic

import PaperLib.RingTheory.MvPolynomial.ProductVanishing
import Mathlib.FieldTheory.Finite.Basic

/-!
# Croot–Lev–Pach Polynomial Rank Bound and Truncated Monomial Asymptotics

This module develops the general finite-field Croot–Lev–Pach polynomial matrix rank method,
truncated multivariate polynomial spaces, evaluation injectivity and vanishing-subspace dimension
bounds on `Fin n → F`, complementary monomial duality, and the Ellenberg–Gijswijt saddle-point
exponential decay bound `c_q < q` for all `q ≥ 2`:

1. **Bounded Exponents and Truncated Monomial Counts (`MvPolynomial.boundedExponents`,
   `MvPolynomial.truncatedMonomialCount`)**: Multi-indices `α : Fin n → ℕ` with coordinatewise
   degree `< q` and total degree `≤ d`, boundary evaluations, monotonicity in `d` and `q`, and
   saturation at `(q - 1) * n ≤ d`.
2. **Truncated Polynomial Space, Basis, Evaluation Injectivity, and Vanishing Dimension
   (`MvPolynomial.truncatedSpace`, `MvPolynomial.truncatedBasis`,
   `MvPolynomial.evalLinearMap`, `MvPolynomial.vanishingTruncatedSpace`)**: Exact monomial basis
   and dimension `MvPolynomial.truncatedMonomialCount q n d`, injectivity of polynomial evaluation
   on `Fin n → F` when `q = Fintype.card F`, full-degree linear equivalence with `(Fin n → F) → F`,
   codimension lower bounds for vanishing subspaces, and maximum-support witness selection.
3. **General Croot–Lev–Pach Matrix Rank Bound (`MvPolynomial.evalAddMatrixLinearMap`,
   `MvPolynomial.rank_matrix_eval_add_le`,
   `MvPolynomial.exists_subspace_matrix_rank_le_of_subset_add`,
   `MvPolynomial.card_add_truncatedMonomialCount_le_of_inj_add`)**: For any `P` in
   `MvPolynomial.truncatedSpace F q n d` over a field `F` and arbitrary maps `f : S → Fin n → F`
   and `g : T → Fin n → F`, the matrix `(s, t) ↦ P.eval (f s + g t)` has rank at most
   `2 * MvPolynomial.truncatedMonomialCount q n (d / 2)`, producing high-dimension subspaces of
   bounded-rank matrices on sumsets and the diagonal sumset cardinality bound over finite fields.
4. **Complementary Monomial Duality and Exponential Decay `c_q < q`
   (`MvPolynomial.truncatedMonomialCount_add_compl`, `MvPolynomial.ellenbergGijswijtBound`,
   `MvPolynomial.ellenbergGijswijtBase`)**: Exact complement involution identity
   `m_d + m_{(q - 1)n - 1 - d} = q^n` for `d < (q - 1) * n`, optimal degree specialization
   `d = 2 * ((q - 1) * n) / 3`, and the Chernoff saddle-point base
   `MvPolynomial.ellenbergGijswijtBase q = sInf (MvPolynomial.chernoffGrowthRatio q '' Set.Ioo 0 1)`
   satisfying `1 < c_q < q` for all `q ≥ 2`, `MvPolynomial.ellenbergGijswijtBound q n ≤ 3 * c_q ^ n`
   for all `n`, and eventual strict decay `< c ^ n` for every `c > c_q`.
5. **Non-Vacuity and Sharpness Witnesses**: Concrete counts at `(q, n) = (3, 2)`, Fermat-polynomial
   sharpness of `< Fintype.card F` over `ZMod p`, exact rank attainment `2 = 2 * m_0`, and an
   intended-domain unit-square witness in `Fin 2 → ZMod 3`.

## Main declarations

* `MvPolynomial.boundedExponents`, `MvPolynomial.truncatedMonomialCount`,
  `MvPolynomial.truncatedMonomialCount_le_pow`, `MvPolynomial.truncatedMonomialCount_eq_pow_of_le`:
  bounded multi-index sets and truncated monomial counts.
* `MvPolynomial.truncatedSpace`, `MvPolynomial.truncatedBasis`,
  `MvPolynomial.finrank_truncatedSpace`, `MvPolynomial.evalLinearMap`,
  `MvPolynomial.eq_zero_of_mem_truncatedSpace_of_eval_eq_zero`,
  `MvPolynomial.truncatedEvalEquiv`, `MvPolynomial.vanishingTruncatedSpace`,
  `MvPolynomial.le_finrank_vanishingTruncatedSpace_add_card`,
  `MvPolynomial.le_finrank_vanishingTruncatedSpace_compl_add_pow`,
  `MvPolynomial.exists_mem_vanishingTruncatedSpace_compl_card_ge`: truncated polynomial spaces,
  exact dimension, evaluation injectivity, and vanishing-subspace support bounds.
* `MvPolynomial.evalAddMatrixLinearMap`,
  `MvPolynomial.injOn_evalAddMatrixLinearMap_vanishingTruncatedSpace`,
  `MvPolynomial.rank_matrix_eval_add_le`,
  `MvPolynomial.exists_subspace_matrix_rank_le_of_subset_add`,
  `MvPolynomial.card_add_truncatedMonomialCount_le_of_inj_add`: Croot–Lev–Pach polynomial matrix
  rank bound, bounded-rank matrix subspace construction, and finite-field diagonal sumset bound.
* `MvPolynomial.truncatedMonomialCount_add_compl`,
  `MvPolynomial.pow_sub_truncatedMonomialCount_le`, `MvPolynomial.ellenbergGijswijtBound`,
  `MvPolynomial.two_mul_truncatedMonomialCount_add_sub_le`,
  `MvPolynomial.card_le_ellenbergGijswijtBound_of_inj_add`, `MvPolynomial.chernoffGrowthRatio`,
  `MvPolynomial.ellenbergGijswijtBase`, `MvPolynomial.one_lt_ellenbergGijswijtBase`,
  `MvPolynomial.ellenbergGijswijtBase_lt`,
  `MvPolynomial.truncatedMonomialCount_le_ellenbergGijswijtBase_pow`,
  `MvPolynomial.ellenbergGijswijtBound_le_three_mul_pow`,
  `MvPolynomial.exists_ellenbergGijswijtBound_le_three_mul_pow`,
  `MvPolynomial.eventually_ellenbergGijswijtBound_lt_pow_of_lt`,
  `MvPolynomial.exists_eventually_ellenbergGijswijtBound_lt_pow`: complement duality, optimal degree
  bound, and exponential decay `c_q < q`.
* `MvPolynomial.truncatedMonomialCount_three_two_witness`,
  `MvPolynomial.not_mem_truncatedSpace_pow_sub_X_zmod`,
  `MvPolynomial.rank_matrix_eval_add_eq_two_witness`,
  `MvPolynomial.card_le_ellenbergGijswijtBound_unitSquare_witness`: concrete and sharpness
  witnesses.
-/

@[expose] public section

namespace MvPolynomial

/-! ### 1. Bounded Exponent Multi-Indices and Truncated Monomial Counts -/

/-- Multi-indices `α : Fin n → ℕ` with individual degrees strictly less than `q` and total degree
at most `d`. -/
def boundedExponents (q n d : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun _ : Fin n ↦ Finset.range q).filter fun α ↦ (∑ i : Fin n, α i) ≤ d

theorem boundedExponents_def (q n d : ℕ) :
    boundedExponents q n d =
      (Fintype.piFinset fun _ : Fin n ↦ Finset.range q).filter fun α ↦ (∑ i : Fin n, α i) ≤ d :=
  rfl

theorem mem_boundedExponents {q n d : ℕ} {α : Fin n → ℕ} :
    α ∈ boundedExponents q n d ↔ (∀ i : Fin n, α i < q) ∧ (∑ i : Fin n, α i) ≤ d := by
  simp [boundedExponents]

/-- Monotonicity of `boundedExponents` in the total degree bound `d`. -/
theorem boundedExponents_mono_degree {q n d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) :
    boundedExponents q n d₁ ⊆ boundedExponents q n d₂ := by
  intro α hα
  rw [mem_boundedExponents] at hα ⊢
  exact ⟨hα.1, hα.2.trans hd⟩

/-- Monotonicity of `boundedExponents` in the per-coordinate bound `q`. -/
theorem boundedExponents_mono_base {q₁ q₂ n d : ℕ} (hq : q₁ ≤ q₂) :
    boundedExponents q₁ n d ⊆ boundedExponents q₂ n d := by
  intro α hα
  rw [mem_boundedExponents] at hα ⊢
  exact ⟨fun i ↦ (hα.1 i).trans_le hq, hα.2⟩

@[simp]
theorem boundedExponents_zero_vars (q d : ℕ) :
    boundedExponents q 0 d = {0} := by
  ext α
  simp [mem_boundedExponents, Subsingleton.elim α 0]

@[simp]
theorem boundedExponents_zero_base_succ (n d : ℕ) :
    boundedExponents 0 (n + 1) d = ∅ := by
  ext α
  simp only [mem_boundedExponents, Nat.not_lt_zero, Finset.notMem_empty, iff_false, not_and]
  exact fun h ↦ False.elim (h 0)

@[simp]
theorem boundedExponents_zero_degree {q : ℕ} (hq : 0 < q) (n : ℕ) :
    boundedExponents q n 0 = {0} := by
  ext α
  simp only [mem_boundedExponents, Nat.le_zero, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
    Nat.zero_le _, Finset.mem_univ, forall_true_left, Finset.mem_singleton]
  constructor
  · rintro ⟨_, h0⟩
    exact funext h0
  · rintro rfl
    exact ⟨fun _ ↦ hq, fun _ ↦ rfl⟩

/-- When `(q - 1) * n ≤ d`, the total degree filter is redundant and `boundedExponents q n d`
coincides with the full grid `{0, ..., q - 1}^n`. -/
theorem boundedExponents_eq_piFinset_of_le {q n d : ℕ} (hd : (q - 1) * n ≤ d) :
    boundedExponents q n d = Fintype.piFinset fun _ : Fin n ↦ Finset.range q := by
  ext α
  simp only [mem_boundedExponents, Fintype.mem_piFinset, Finset.mem_range, and_iff_left_iff_imp]
  intro hα
  have hsum : (∑ i : Fin n, α i) ≤ ∑ _i : Fin n, (q - 1) :=
    Finset.sum_le_sum fun i _ ↦ Nat.le_sub_one_of_lt (hα i)
  simpa [mul_comm] using hsum.trans (by simpa [mul_comm] using hd)

/-- Number of monomials in `n` variables with individual coordinate degrees `< q` and total degree
at most `d`. -/
def truncatedMonomialCount (q n d : ℕ) : ℕ :=
  (boundedExponents q n d).card

theorem truncatedMonomialCount_def (q n d : ℕ) :
    truncatedMonomialCount q n d = (boundedExponents q n d).card :=
  rfl

@[simp]
theorem truncatedMonomialCount_zero_vars (q d : ℕ) :
    truncatedMonomialCount q 0 d = 1 := by
  simp [truncatedMonomialCount]

@[simp]
theorem truncatedMonomialCount_zero_base_succ (n d : ℕ) :
    truncatedMonomialCount 0 (n + 1) d = 0 := by
  simp [truncatedMonomialCount]

@[simp]
theorem truncatedMonomialCount_zero_degree {q : ℕ} (hq : 0 < q) (n : ℕ) :
    truncatedMonomialCount q n 0 = 1 := by
  simp [truncatedMonomialCount, hq]

/-- For `0 < q`, `truncatedMonomialCount q n d` is strictly positive (witnessed by `0`). -/
theorem truncatedMonomialCount_pos {q : ℕ} (hq : 0 < q) (n d : ℕ) :
    0 < truncatedMonomialCount q n d :=
  Finset.card_pos.mpr ⟨0, mem_boundedExponents.mpr ⟨fun _ ↦ hq, by simp⟩⟩

/-- Monotonicity of `truncatedMonomialCount` in the total degree bound `d`. -/
theorem truncatedMonomialCount_mono_degree {q n d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) :
    truncatedMonomialCount q n d₁ ≤ truncatedMonomialCount q n d₂ :=
  Finset.card_le_card (boundedExponents_mono_degree hd)

/-- Monotonicity of `truncatedMonomialCount` in the per-coordinate bound `q`. -/
theorem truncatedMonomialCount_mono_base {q₁ q₂ n d : ℕ} (hq : q₁ ≤ q₂) :
    truncatedMonomialCount q₁ n d ≤ truncatedMonomialCount q₂ n d :=
  Finset.card_le_card (boundedExponents_mono_base hq)

/-- Every truncated monomial count in `n` variables with coordinate bound `q` is at most `q ^ n`. -/
theorem truncatedMonomialCount_le_pow (q n d : ℕ) :
    truncatedMonomialCount q n d ≤ q ^ n := by
  calc truncatedMonomialCount q n d
      ≤ (Fintype.piFinset fun _ : Fin n ↦ Finset.range q).card :=
        Finset.card_filter_le _ _
    _ = q ^ n := by simp [Fintype.card_piFinset]

/-- When `(q - 1) * n ≤ d`, `truncatedMonomialCount q n d = q ^ n`. -/
theorem truncatedMonomialCount_eq_pow_of_le {q n d : ℕ} (hd : (q - 1) * n ≤ d) :
    truncatedMonomialCount q n d = q ^ n := by
  rw [truncatedMonomialCount_def, boundedExponents_eq_piFinset_of_le hd]
  simp [Fintype.card_piFinset]

/-! ### 2. Truncated Polynomial Space, Basis, Evaluation Injectivity, and Vanishing Dimension -/

/-- The `F`-submodule of `MvPolynomial (Fin n) F` spanned by monomials whose exponents satisfy
`∀ i, α i < q` and `∑ i, α i ≤ d`. -/
noncomputable def truncatedSpace (F : Type*) [CommSemiring F] (q n d : ℕ) :
    Submodule F (MvPolynomial (Fin n) F) :=
  restrictSupport F {α : Fin n →₀ ℕ | (∀ i : Fin n, α i < q) ∧ (∑ i : Fin n, α i) ≤ d}

theorem truncatedSpace_def (F : Type*) [CommSemiring F] (q n d : ℕ) :
    truncatedSpace F q n d =
      restrictSupport F {α : Fin n →₀ ℕ | (∀ i : Fin n, α i < q) ∧ (∑ i : Fin n, α i) ≤ d} :=
  rfl

theorem mem_truncatedSpace_iff {F : Type*} [CommSemiring F] {q n d : ℕ}
    {P : MvPolynomial (Fin n) F} :
    P ∈ truncatedSpace F q n d ↔
      ∀ α ∈ P.support, (∀ i : Fin n, α i < q) ∧ (∑ i : Fin n, α i) ≤ d :=
  Iff.rfl

/-- For `0 < q`, membership in `truncatedSpace F q n d` is equivalent to having coordinate degrees
strictly below `q` and total degree at most `d`. -/
theorem mem_truncatedSpace_iff_degreeOf_and_totalDegree {F : Type*} [CommSemiring F]
    {q n d : ℕ} (hq : 0 < q) {P : MvPolynomial (Fin n) F} :
    P ∈ truncatedSpace F q n d ↔ (∀ i : Fin n, P.degreeOf i < q) ∧ P.totalDegree ≤ d := by
  have hdeg : (∀ i : Fin n, P.degreeOf i < q) ↔ ∀ α ∈ P.support, ∀ i : Fin n, α i < q := by
    constructor
    · intro h α hα i
      exact (monomial_le_degreeOf i hα).trans_lt (h i)
    · intro h i
      rw [degreeOf_eq_sup, Finset.sup_lt_iff hq]
      exact fun α hα ↦ h α hα i
  have htot : P.totalDegree ≤ d ↔ ∀ α ∈ P.support, (∑ i : Fin n, α i) ≤ d := by
    rw [totalDegree, Finset.sup_le_iff]
    refine forall₂_congr fun α _ ↦ ?_
    rw [Finsupp.sum_fintype _ _ fun _ ↦ rfl]
  rw [mem_truncatedSpace_iff, hdeg, htot]
  exact ⟨fun h ↦ ⟨fun α hα i ↦ (h α hα).1 i, fun α hα ↦ (h α hα).2⟩,
    fun ⟨h1, h2⟩ α hα ↦ ⟨h1 α hα, h2 α hα⟩⟩

/-- A monomial `monomial α c` lies in `truncatedSpace F q n d` iff `α` obeys the degree bounds
or `c = 0`. -/
theorem monomial_mem_truncatedSpace {F : Type*} [CommSemiring F] {q n d : ℕ}
    {α : Fin n →₀ ℕ} {c : F} :
    monomial α c ∈ truncatedSpace F q n d ↔
      ((∀ i : Fin n, α i < q) ∧ (∑ i : Fin n, α i) ≤ d) ∨ c = 0 :=
  monomial_mem_restrictSupport _

/-- Monotonicity of `truncatedSpace` in the total degree bound `d`. -/
theorem truncatedSpace_mono_degree {F : Type*} [CommSemiring F] {q n d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) :
    truncatedSpace F q n d₁ ≤ truncatedSpace F q n d₂ :=
  restrictSupport_mono F fun _ h ↦ ⟨h.1, h.2.trans hd⟩

/-- Monotonicity of `truncatedSpace` in the per-coordinate bound `q`. -/
theorem truncatedSpace_mono_base {F : Type*} [CommSemiring F] {q₁ q₂ n d : ℕ} (hq : q₁ ≤ q₂) :
    truncatedSpace F q₁ n d ≤ truncatedSpace F q₂ n d :=
  restrictSupport_mono F fun _ h ↦ ⟨fun i ↦ (h.1 i).trans_le hq, h.2⟩

/-- Canonical monomial `F`-basis of `truncatedSpace F q n d` indexed by `boundedExponents q n d`. -/
noncomputable def truncatedBasis (F : Type*) [CommSemiring F] (q n d : ℕ) :
    Module.Basis (boundedExponents q n d) F (truncatedSpace F q n d) :=
  (basisRestrictSupport F _).reindex <|
    Finsupp.equivFunOnFinite.subtypeEquiv fun α ↦ by
      simp [mem_boundedExponents, Finsupp.equivFunOnFinite]

@[simp]
theorem coe_truncatedBasis_apply (F : Type*) [CommSemiring F] (q n d : ℕ)
    (β : boundedExponents q n d) :
    ((truncatedBasis F q n d β : truncatedSpace F q n d) : MvPolynomial (Fin n) F) =
      monomial (Finsupp.equivFunOnFinite.symm β.1) 1 := by
  classical
  let s : Set (Fin n →₀ ℕ) := {α : Fin n →₀ ℕ | (∀ i : Fin n, α i < q) ∧ (∑ i : Fin n, α i) ≤ d}
  let e : s ≃ {β : Fin n → ℕ // β ∈ boundedExponents q n d} :=
    Finsupp.equivFunOnFinite.subtypeEquiv fun α ↦ by
      simp [s, mem_boundedExponents, Finsupp.equivFunOnFinite]
  have hb : truncatedBasis F q n d β = basisRestrictSupport F s (e.symm β) :=
    Module.Basis.reindex_apply (basisRestrictSupport F s) e β
  have hmem : monomial (e.symm β).1 (1 : F) ∈ restrictSupport F s :=
    (monomial_mem_restrictSupport F).mpr (Or.inl (e.symm β).2)
  have hbase : basisRestrictSupport F s (e.symm β) = ⟨monomial (e.symm β).1 1, hmem⟩ := by
    apply (basisRestrictSupport F s).repr.injective
    rw [Module.Basis.repr_self]
    ext γ
    rw [Finsupp.single_apply]
    change (if e.symm β = γ then (1 : F) else 0) = (monomial (e.symm β).1 (1 : F)).coeff γ.1
    simp [coeff_monomial, Subtype.ext_iff]
  simpa [hb, e] using congrArg Subtype.val hbase

instance instModuleFreeTruncatedSpace (F : Type*) [CommSemiring F] (q n d : ℕ) :
    Module.Free F (truncatedSpace F q n d) :=
  Module.Free.of_basis (truncatedBasis F q n d)

instance instModuleFiniteTruncatedSpace (F : Type*) [CommSemiring F] (q n d : ℕ) :
    Module.Finite F (truncatedSpace F q n d) :=
  Module.Finite.of_basis (truncatedBasis F q n d)

/-- Over any nontrivial commutative ring `F` (in particular any field), the rank of
`truncatedSpace F q n d` is `truncatedMonomialCount q n d`. -/
@[simp]
theorem finrank_truncatedSpace (F : Type*) [CommRing F] [Nontrivial F] (q n d : ℕ) :
    Module.finrank F (truncatedSpace F q n d) = truncatedMonomialCount q n d := by
  rw [Module.finrank_eq_card_basis (truncatedBasis F q n d), Fintype.card_coe,
    truncatedMonomialCount_def]

/-- Polynomial evaluation `P ↦ (x ↦ P.eval x)` on `Fin n → F` bundled as an `F`-linear map. -/
def evalLinearMap (F : Type*) [CommSemiring F] (n : ℕ) :
    MvPolynomial (Fin n) F →ₗ[F] ((Fin n → F) → F) where
  toFun P x := P.eval x
  map_add' P Q := by ext x; simp
  map_smul' c P := by ext x; simp [Algebra.smul_def]

theorem evalLinearMap_def (F : Type*) [CommSemiring F] (n : ℕ) :
    evalLinearMap F n =
      { toFun := fun P x ↦ P.eval x
        map_add' := fun P Q ↦ by ext x; simp
        map_smul' := fun c P ↦ by ext x; simp [Algebra.smul_def] } :=
  rfl

@[simp, grind =]
theorem evalLinearMap_apply (F : Type*) [CommSemiring F] (n : ℕ)
    (P : MvPolynomial (Fin n) F) (x : Fin n → F) :
    evalLinearMap F n P x = P.eval x :=
  rfl

/-- **Injectivity of evaluation on `truncatedSpace`**: over a finite integral domain `F` (in
particular any finite field), any polynomial `P ∈ truncatedSpace F (Fintype.card F) n d` vanishing
at every point of `Fin n → F` is zero. -/
theorem eq_zero_of_mem_truncatedSpace_of_eval_eq_zero {F : Type*} [CommRing F] [IsDomain F]
    [Fintype F] {n d : ℕ} {P : MvPolynomial (Fin n) F}
    (hP : P ∈ truncatedSpace F (Fintype.card F) n d)
    (heval : ∀ x : Fin n → F, P.eval x = 0) :
    P = 0 := by
  have hdeg : ∀ i : Fin n, P.degreeOf i < (Finset.univ : Finset F).card := by
    rw [Finset.card_univ]
    exact ((mem_truncatedSpace_iff_degreeOf_and_totalDegree Fintype.card_pos).mp hP).1
  exact eq_zero_of_degreeOf_lt_card_of_eval_eq_zero hdeg fun x _ ↦ heval x

/-- Two polynomials in `truncatedSpace F (Fintype.card F) n d` over a finite integral domain that
have equal evaluations on `Fin n → F` are equal. -/
theorem eq_of_mem_truncatedSpace_of_eval_eq {F : Type*} [CommRing F] [IsDomain F] [Fintype F]
    {n d : ℕ} {P Q : MvPolynomial (Fin n) F}
    (hP : P ∈ truncatedSpace F (Fintype.card F) n d)
    (hQ : Q ∈ truncatedSpace F (Fintype.card F) n d)
    (heval : ∀ x : Fin n → F, P.eval x = Q.eval x) :
    P = Q := by
  rw [← sub_eq_zero]
  refine eq_zero_of_mem_truncatedSpace_of_eval_eq_zero
    ((truncatedSpace F (Fintype.card F) n d).sub_mem hP hQ) fun x ↦ ?_
  rw [map_sub, sub_eq_zero, heval x]

/-- Polynomial evaluation `evalLinearMap F n` is injective on
`truncatedSpace F (Fintype.card F) n d`. -/
theorem injOn_evalLinearMap_truncatedSpace {F : Type*} [CommRing F] [IsDomain F] [Fintype F]
    (n d : ℕ) :
    Set.InjOn (evalLinearMap F n) (truncatedSpace F (Fintype.card F) n d) :=
  fun _ hP _ hQ hPQ ↦ eq_of_mem_truncatedSpace_of_eval_eq hP hQ (congrFun hPQ)

/-- Over a finite field `F`, when `(Fintype.card F - 1) * n ≤ d`, evaluation induces an `F`-linear
equivalence between `truncatedSpace F (Fintype.card F) n d` and the full function space
`(Fin n → F) → F`. -/
noncomputable def truncatedEvalEquiv (F : Type*) [Field F] [Fintype F] {n d : ℕ}
    (hd : (Fintype.card F - 1) * n ≤ d) :
    truncatedSpace F (Fintype.card F) n d ≃ₗ[F] ((Fin n → F) → F) :=
  LinearEquiv.ofBijective
    ((evalLinearMap F n).comp (truncatedSpace F (Fintype.card F) n d).subtype)
    (by
      let φ := (evalLinearMap F n).comp (truncatedSpace F (Fintype.card F) n d).subtype
      have hinj : Function.Injective φ := fun P Q hPQ ↦
        Subtype.ext (injOn_evalLinearMap_truncatedSpace n d P.2 Q.2 hPQ)
      have hdim : Module.finrank F (truncatedSpace F (Fintype.card F) n d) =
          Module.finrank F ((Fin n → F) → F) := by
        rw [finrank_truncatedSpace, truncatedMonomialCount_eq_pow_of_le hd,
          Module.finrank_fintype_fun_eq_card, Fintype.card_pi, Finset.prod_const,
          Finset.card_univ, Fintype.card_fin]
      exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj⟩)

@[simp]
theorem truncatedEvalEquiv_apply (F : Type*) [Field F] [Fintype F] {n d : ℕ}
    (hd : (Fintype.card F - 1) * n ≤ d)
    (P : truncatedSpace F (Fintype.card F) n d) (x : Fin n → F) :
    truncatedEvalEquiv F hd P x = P.1.eval x :=
  rfl

/-- The `F`-submodule of `truncatedSpace F q n d` consisting of polynomials vanishing at every
point of `Z : Set (Fin n → F)`. -/
noncomputable def vanishingTruncatedSpace (F : Type*) [CommSemiring F] (q n d : ℕ)
    (Z : Set (Fin n → F)) : Submodule F (MvPolynomial (Fin n) F) where
  carrier := {P | P ∈ truncatedSpace F q n d ∧ ∀ x ∈ Z, P.eval x = 0}
  zero_mem' := ⟨Submodule.zero_mem _, fun _ _ ↦ map_zero _⟩
  add_mem' ha hb := ⟨Submodule.add_mem _ ha.1 hb.1, fun x hx ↦ by simp [ha.2 x hx, hb.2 x hx]⟩
  smul_mem' c P hP := ⟨Submodule.smul_mem _ c hP.1,
    fun x hx ↦ by simp [Algebra.smul_def, hP.2 x hx]⟩

theorem vanishingTruncatedSpace_def (F : Type*) [CommSemiring F] (q n d : ℕ)
    (Z : Set (Fin n → F)) :
    (vanishingTruncatedSpace F q n d Z : Set (MvPolynomial (Fin n) F)) =
      {P | P ∈ truncatedSpace F q n d ∧ ∀ x ∈ Z, P.eval x = 0} :=
  rfl

theorem mem_vanishingTruncatedSpace_iff {F : Type*} [CommSemiring F] {q n d : ℕ}
    {Z : Set (Fin n → F)} {P : MvPolynomial (Fin n) F} :
    P ∈ vanishingTruncatedSpace F q n d Z ↔
      P ∈ truncatedSpace F q n d ∧ ∀ x ∈ Z, P.eval x = 0 :=
  Iff.rfl

/-- `vanishingTruncatedSpace F q n d Z` is a submodule of `truncatedSpace F q n d`. -/
theorem vanishingTruncatedSpace_le (F : Type*) [CommSemiring F] (q n d : ℕ)
    (Z : Set (Fin n → F)) :
    vanishingTruncatedSpace F q n d Z ≤ truncatedSpace F q n d :=
  fun _ hP ↦ hP.1

/-- Over any field `F`, imposing vanishing on a finite set `Z : Finset (Fin n → F)` cuts down the
dimension of `truncatedSpace F q n d` by at most `Z.card`. -/
theorem le_finrank_vanishingTruncatedSpace_add_card {F : Type*} [Field F] (q n d : ℕ)
    (Z : Finset (Fin n → F)) :
    truncatedMonomialCount q n d ≤
      Module.finrank F (vanishingTruncatedSpace F q n d (Z : Set (Fin n → F))) + Z.card := by
  let ρ : truncatedSpace F q n d →ₗ[F] ({x : Fin n → F // x ∈ Z} → F) :=
    { toFun := fun P x ↦ P.1.eval x.1
      map_add' := fun _ _ ↦ by ext x; simp
      map_smul' := fun _ _ ↦ by ext x; simp [Algebra.smul_def] }
  let ι : LinearMap.ker ρ →ₗ[F] MvPolynomial (Fin n) F :=
    (truncatedSpace F q n d).subtype.comp (LinearMap.ker ρ).subtype
  have hι_inj : Function.Injective ι :=
    (Submodule.subtype_injective _).comp (Submodule.subtype_injective _)
  have hrange : LinearMap.range ι = vanishingTruncatedSpace F q n d (Z : Set (Fin n → F)) := by
    ext P
    simp only [ι, LinearMap.mem_range, LinearMap.comp_apply, Submodule.coe_subtype,
      mem_vanishingTruncatedSpace_iff, Finset.mem_coe]
    constructor
    · rintro ⟨Q, rfl⟩
      exact ⟨Q.1.2, fun x hx ↦ congrFun Q.2 ⟨x, hx⟩⟩
    · rintro ⟨hP, hZ⟩
      exact ⟨⟨⟨P, hP⟩, funext fun x ↦ hZ x.1 x.2⟩, rfl⟩
  have hker : Module.finrank F (LinearMap.ker ρ) =
      Module.finrank F (vanishingTruncatedSpace F q n d (Z : Set (Fin n → F))) := by
    rw [← hrange]
    exact (LinearMap.finrank_range_of_inj hι_inj).symm
  have hrn := LinearMap.finrank_range_add_finrank_ker ρ
  rw [finrank_truncatedSpace, hker] at hrn
  have hcod : Module.finrank F (LinearMap.range ρ) ≤ Z.card :=
    (Submodule.finrank_le _).trans_eq <|
      (Module.finrank_fintype_fun_eq_card F).trans (Fintype.card_coe Z)
  omega

/-- Over a finite field `F`, the subspace of `truncatedSpace F (Fintype.card F) n d` vanishing
outside `W : Finset (Fin n → F)` satisfies
`truncatedMonomialCount (Fintype.card F) n d + W.card ≤ finrank + (Fintype.card F) ^ n`. -/
theorem le_finrank_vanishingTruncatedSpace_compl_add_pow {F : Type*} [Field F] [Fintype F]
    (n d : ℕ) (W : Finset (Fin n → F)) :
    truncatedMonomialCount (Fintype.card F) n d + W.card ≤
      Module.finrank F
        (vanishingTruncatedSpace F (Fintype.card F) n d (W : Set (Fin n → F))ᶜ) +
      (Fintype.card F) ^ n := by
  classical
  let Z : Finset (Fin n → F) := Finset.univ \ W
  have hZ_coe : (Z : Set (Fin n → F)) = (W : Set (Fin n → F))ᶜ := by
    simp [Z, Set.compl_eq_univ_sdiff]
  have hZ_card : Z.card + W.card = (Fintype.card F) ^ n := by
    have hu := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ W)
    simpa [Z, Fintype.card_pi] using hu
  have hbase := le_finrank_vanishingTruncatedSpace_add_card (Fintype.card F) n d Z
  rw [hZ_coe] at hbase
  omega

private lemma exists_mem_support_card_ge_finrank_fun {I K : Type*} [Field K] [Finite I]
    (U : Submodule K (I → K)) :
    ∃ u ∈ U, Module.finrank K U ≤ Nat.card {x : I // u x ≠ 0} := by
  classical
  cases nonempty_fintype I
  let P : ℕ → Prop := fun k ↦ ∃ u ∈ U, (Finset.univ.filter fun x : I ↦ u x ≠ 0).card = k
  have hP0 : P 0 := ⟨0, U.zero_mem, by simp⟩
  let k₀ : ℕ := Nat.findGreatest P (Fintype.card I)
  rcases Nat.findGreatest_spec (P := P) (Nat.zero_le _) hP0 with ⟨u, huU, hu_card⟩
  have hu_max : ∀ u' ∈ U, (Finset.univ.filter fun x : I ↦ u' x ≠ 0).card ≤ k₀ := fun u' hu' ↦
    Nat.le_findGreatest ((Finset.card_filter_le _ _).trans_eq Finset.card_univ) ⟨u', hu', rfl⟩
  let S : Finset I := Finset.univ.filter fun x : I ↦ u x ≠ 0
  refine ⟨u, huU, ?_⟩
  have hScard : Nat.card {x : I // u x ≠ 0} = S.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hScard]
  by_contra hlt
  push Not at hlt
  let ρ : U →ₗ[K] ({x : I // x ∈ S} → K) :=
    { toFun := fun v s ↦ v.1 s.1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hker_pos : 0 < Module.finrank K (LinearMap.ker ρ) := by
    have h1 := LinearMap.finrank_range_add_finrank_ker ρ
    have h2 : Module.finrank K (LinearMap.range ρ) ≤ S.card :=
      (Submodule.finrank_le _).trans_eq <|
        (Module.finrank_fintype_fun_eq_card K).trans (Fintype.card_coe S)
    omega
  have hker_ne : LinearMap.ker ρ ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hker_pos; omega
  obtain ⟨v, hv_ker, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  have hv_zero_on_S : ∀ x ∈ S, v.1 x = 0 := fun x hx ↦ congrFun hv_ker ⟨x, hx⟩
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : I, v.1 x₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hv_ne (Subtype.ext (funext hall))
  have hx₀_notMem : x₀ ∉ S := fun hx₀S ↦ hx₀ (hv_zero_on_S x₀ hx₀S)
  have hu_x₀ : u x₀ = 0 := by
    by_contra hne; exact hx₀_notMem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
  let S' : Finset I := Finset.univ.filter fun x : I ↦ (u + v.1) x ≠ 0
  have hsub : S ⊂ S' := by
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨x₀, ?_, hx₀_notMem⟩
      simp only [S', Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply, hu_x₀, zero_add]
      exact hx₀
    · intro x hx
      simp only [S', Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply,
        hv_zero_on_S x hx, add_zero]
      exact (Finset.mem_filter.mp hx).2
  have hcard_lt : S.card < S'.card := Finset.card_lt_card hsub
  have hcard_le : S'.card ≤ S.card := hu_card.symm ▸ hu_max (u + v.1) (U.add_mem huU v.2)
  omega

/-- Over a finite field `F`, any submodule `V ≤ truncatedSpace F (Fintype.card F) n d` contains a
polynomial `P ∈ V` whose evaluation is nonzero at least `Module.finrank F V` points of
`Fin n → F`. -/
theorem exists_mem_card_eval_ne_zero_ge_finrank {F : Type*} [Field F] [Fintype F]
    {n d : ℕ} {V : Submodule F (MvPolynomial (Fin n) F)}
    (hV : V ≤ truncatedSpace F (Fintype.card F) n d) :
    ∃ P ∈ V, Module.finrank F V ≤ Nat.card {x : Fin n → F // P.eval x ≠ 0} := by
  let ψ : V →ₗ[F] ((Fin n → F) → F) := (evalLinearMap F n).comp V.subtype
  have hinj : Function.Injective ψ := fun P Q hPQ ↦
    Subtype.ext (injOn_evalLinearMap_truncatedSpace n d (hV P.2) (hV Q.2) hPQ)
  obtain ⟨u, hu, hcard⟩ := exists_mem_support_card_ge_finrank_fun (LinearMap.range ψ)
  rcases hu with ⟨P, rfl⟩
  have hr : Module.finrank F (LinearMap.range ψ) = Module.finrank F V :=
    LinearMap.finrank_range_of_inj hinj
  exact ⟨P.1, P.2, hr ▸ hcard⟩

/-- Over a finite field `F`, for any `W : Finset (Fin n → F)`, there exists a polynomial
`P ∈ truncatedSpace F (Fintype.card F) n d` vanishing outside `W` whose nonzero locus has size at
least `truncatedMonomialCount (Fintype.card F) n d + W.card - (Fintype.card F) ^ n`. -/
theorem exists_mem_vanishingTruncatedSpace_compl_card_ge {F : Type*} [Field F] [Fintype F]
    (n d : ℕ) (W : Finset (Fin n → F)) :
    ∃ P ∈ truncatedSpace F (Fintype.card F) n d,
      (∀ x : Fin n → F, x ∉ W → P.eval x = 0) ∧
        truncatedMonomialCount (Fintype.card F) n d + W.card ≤
          Nat.card {x : Fin n → F // P.eval x ≠ 0} + (Fintype.card F) ^ n := by
  obtain ⟨P, hPV, hcard⟩ := exists_mem_card_eval_ne_zero_ge_finrank
    (vanishingTruncatedSpace_le F (Fintype.card F) n d (W : Set (Fin n → F))ᶜ)
  have hdim := le_finrank_vanishingTruncatedSpace_compl_add_pow n d W
  rcases mem_vanishingTruncatedSpace_iff.mp hPV with ⟨hPtrunc, hPvan⟩
  refine ⟨P, hPtrunc, fun x hx ↦ hPvan x (by simpa using hx), ?_⟩
  omega

/-! ### 3. General Croot–Lev–Pach Polynomial Matrix Rank Bound -/

/-- The `F`-linear map sending `P : MvPolynomial (Fin n) F` to the matrix
`Matrix.of fun s t ↦ P.eval (f s + g t)`. -/
def evalAddMatrixLinearMap (F : Type*) [CommSemiring F] {S T : Type*} (n : ℕ)
    (f : S → Fin n → F) (g : T → Fin n → F) :
    MvPolynomial (Fin n) F →ₗ[F] Matrix S T F where
  toFun P := Matrix.of fun s t ↦ P.eval (f s + g t)
  map_add' P Q := by ext s t; simp
  map_smul' c P := by ext s t; simp [Algebra.smul_def]

theorem evalAddMatrixLinearMap_def (F : Type*) [CommSemiring F] {S T : Type*} (n : ℕ)
    (f : S → Fin n → F) (g : T → Fin n → F) :
    evalAddMatrixLinearMap F n f g =
      { toFun := fun P ↦ Matrix.of fun s t ↦ P.eval (f s + g t)
        map_add' := fun P Q ↦ by ext s t; simp
        map_smul' := fun c P ↦ by ext s t; simp [Algebra.smul_def] } :=
  rfl

@[simp, grind =]
theorem evalAddMatrixLinearMap_apply (F : Type*) [CommSemiring F] {S T : Type*} (n : ℕ)
    (f : S → Fin n → F) (g : T → Fin n → F) (P : MvPolynomial (Fin n) F) (s : S) (t : T) :
    evalAddMatrixLinearMap F n f g P s t = P.eval (f s + g t) :=
  rfl

/-- Over a finite integral domain `F`, if every point of `W : Set (Fin n → F)` is of the form
`f s + g t`, then `evalAddMatrixLinearMap F n f g` is injective on the subspace of
`truncatedSpace F (Fintype.card F) n d` vanishing outside `W`. -/
theorem injOn_evalAddMatrixLinearMap_vanishingTruncatedSpace {F S T : Type*} [CommRing F]
    [IsDomain F] [Fintype F] {n d : ℕ} {f : S → Fin n → F} {g : T → Fin n → F}
    {W : Set (Fin n → F)} (hW : ∀ x ∈ W, ∃ s t, f s + g t = x) :
    Set.InjOn (evalAddMatrixLinearMap F n f g)
      (vanishingTruncatedSpace F (Fintype.card F) n d Wᶜ) := by
  intro P hP Q hQ hPQ
  rcases mem_vanishingTruncatedSpace_iff.mp hP with ⟨hPt, hPv⟩
  rcases mem_vanishingTruncatedSpace_iff.mp hQ with ⟨hQt, hQv⟩
  refine eq_of_mem_truncatedSpace_of_eval_eq hPt hQt fun x ↦ ?_
  by_cases hx : x ∈ W
  · rcases hW x hx with ⟨s, t, rfl⟩
    simpa using congrArg (fun M : Matrix S T F ↦ M s t) hPQ
  · rw [hPv x hx, hQv x hx]

private lemma matrix_rank_add_le {S T F : Type*} [Field F] [Fintype T]
    (A B : Matrix S T F) : (A + B).rank ≤ A.rank + B.rank := by
  rw [Matrix.rank, Matrix.rank, Matrix.rank, Matrix.mulVecLin_add]
  have hle : LinearMap.range (A.mulVecLin + B.mulVecLin) ≤
      LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin := by
    rintro _ ⟨v, rfl⟩
    exact Submodule.add_mem_sup ⟨v, rfl⟩ ⟨v, rfl⟩
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range A.mulVecLin) (LinearMap.range B.mulVecLin)
  have hmono := Submodule.finrank_mono hle
  omega

private lemma matrix_rank_sum_le {S T F ι : Type*} [Field F] [Fintype T]
    (I : Finset ι) (M : ι → Matrix S T F) :
    (∑ a ∈ I, M a).rank ≤ ∑ a ∈ I, (M a).rank := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert a I ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (matrix_rank_add_le (M a) (∑ b ∈ I, M b)).trans (Nat.add_le_add_left ih _)

/-- **Croot–Lev–Pach Polynomial Matrix Rank Bound**: over any field `F`, arbitrary row index type
`S`, and finite column index type `T`, if `P ∈ truncatedSpace F q n d`, then for any
`f : S → Fin n → F` and `g : T → Fin n → F`, the matrix `(s, t) ↦ P.eval (f s + g t)` has rank at
most `2 * truncatedMonomialCount q n (d / 2)`. -/
theorem rank_matrix_eval_add_le {F S T : Type*} [Field F] [Fintype T]
    {q n d : ℕ} {P : MvPolynomial (Fin n) F} (hP : P ∈ truncatedSpace F q n d)
    (f : S → Fin n → F) (g : T → Fin n → F) :
    (Matrix.of fun s t ↦ P.eval (f s + g t)).rank ≤ 2 * truncatedMonomialCount q n (d / 2) := by
  classical
  let E : Finset (Fin n → ℕ) := boundedExponents q n (d / 2)
  let box : (Fin n →₀ ℕ) → Finset (Fin n → ℕ) :=
    fun γ ↦ Fintype.piFinset fun i : Fin n ↦ Finset.range (γ i + 1)
  let box₁ : (Fin n →₀ ℕ) → Finset (Fin n → ℕ) :=
    fun γ ↦ (box γ).filter fun α ↦ (∑ i : Fin n, α i) ≤ d / 2
  let box₂ : (Fin n →₀ ℕ) → Finset (Fin n → ℕ) :=
    fun γ ↦ (box γ).filter fun α ↦ ¬ ((∑ i : Fin n, α i) ≤ d / 2)
  let binomCoeff : (Fin n →₀ ℕ) → (Fin n → ℕ) → F :=
    fun γ α ↦ P.coeff γ * ∏ i : Fin n, ((γ i).choose (α i) : F)
  let monF : (Fin n → ℕ) → S → F := fun α s ↦ ∏ i : Fin n, (f s i) ^ (α i)
  let monG : (Fin n → ℕ) → T → F := fun β t ↦ ∏ i : Fin n, (g t i) ^ (β i)
  let compExp : (Fin n →₀ ℕ) → (Fin n → ℕ) → (Fin n → ℕ) := fun γ α i ↦ γ i - α i
  let rightVec : (Fin n → ℕ) → T → F := fun μ t ↦
    ∑ γ ∈ P.support, ∑ α ∈ (box₁ γ).filter (· = μ), binomCoeff γ α * monG (compExp γ α) t
  let leftVec : (Fin n → ℕ) → S → F := fun ν s ↦
    ∑ γ ∈ P.support, ∑ α ∈ (box₂ γ).filter (fun α ↦ compExp γ α = ν), binomCoeff γ α * monF α s
  have hbox₁_maps : ∀ γ ∈ P.support, ∀ α ∈ box₁ γ, α ∈ E := fun γ hγ α hα ↦ by
    rcases Finset.mem_filter.mp hα with ⟨hαb, hαd⟩
    have hγq := (mem_truncatedSpace_iff.mp hP γ hγ).1
    refine mem_boundedExponents.mpr ⟨fun i ↦ ?_, hαd⟩
    have hle : α i < γ i + 1 := Finset.mem_range.mp (Fintype.mem_piFinset.mp hαb i)
    exact (Nat.lt_succ_iff.mp hle).trans_lt (hγq i)
  have hbox₂_maps : ∀ γ ∈ P.support, ∀ α ∈ box₂ γ, compExp γ α ∈ E := fun γ hγ α hα ↦ by
    rcases Finset.mem_filter.mp hα with ⟨hαb, hαnd⟩
    rcases mem_truncatedSpace_iff.mp hP γ hγ with ⟨hγq, hγd⟩
    have hle_coord : ∀ i : Fin n, α i ≤ γ i := fun i ↦
      Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hαb i))
    refine mem_boundedExponents.mpr ⟨fun i ↦ (Nat.sub_le _ _).trans_lt (hγq i), ?_⟩
    have hsum_eq : (∑ i : Fin n, α i) + (∑ i : Fin n, compExp γ α i) = ∑ i : Fin n, γ i := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ Nat.add_sub_of_le (hle_coord i)
    omega
  have hM_eq : (Matrix.of fun s t ↦ P.eval (f s + g t)) =
      (∑ μ ∈ E, Matrix.vecMulVec (monF μ) (rightVec μ)) +
      (∑ ν ∈ E, Matrix.vecMulVec (leftVec ν) (monG ν)) := by
    ext s t
    simp only [Matrix.of_apply, Matrix.add_apply, Matrix.sum_apply, Matrix.vecMulVec_apply]
    rw [eval_eq']
    have hterm : ∀ γ ∈ P.support,
        P.coeff γ * (∏ i : Fin n, (f s + g t) i ^ γ i) =
          (∑ μ ∈ E, monF μ s *
            ∑ α ∈ (box₁ γ).filter (· = μ), binomCoeff γ α * monG (compExp γ α) t) +
          (∑ ν ∈ E, (∑ α ∈ (box₂ γ).filter (fun α ↦ compExp γ α = ν),
            binomCoeff γ α * monF α s) * monG ν t) := by
      intro γ hγ
      have hexp : (∏ i : Fin n, (f s + g t) i ^ γ i) =
          ∑ α ∈ box γ, (∏ i : Fin n, ((γ i).choose (α i) : F)) *
            monF α s * monG (compExp γ α) t := by
        simp only [Pi.add_apply, add_pow, box]
        rw [Finset.prod_univ_sum]
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        simp only [monF, monG, compExp, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ ↦ by ring
      have hmul_exp : P.coeff γ * (∏ i : Fin n, (f s + g t) i ^ γ i) =
          ∑ α ∈ box γ, binomCoeff γ α * monF α s * monG (compExp γ α) t := by
        rw [hexp, Finset.mul_sum]
        refine Finset.sum_congr rfl fun α _ ↦ by simp only [binomCoeff]; ring
      have hunion : box γ = box₁ γ ∪ box₂ γ := by
        ext α
        simp only [box₁, box₂, Finset.mem_union, Finset.mem_filter]
        by_cases h : (∑ i : Fin n, α i) ≤ d / 2 <;> simp [h]
      have hdisj : Disjoint (box₁ γ) (box₂ γ) := Finset.disjoint_left.mpr fun α h1 h2 ↦
        (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
      rw [hmul_exp, hunion, Finset.sum_union hdisj]
      congr 1
      · rw [← Finset.sum_fiberwise_of_maps_to (hbox₁_maps γ hγ)]
        refine Finset.sum_congr rfl fun μ _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun α hα ↦ ?_
        rw [(Finset.mem_filter.mp hα).2]; ring
      · rw [← Finset.sum_fiberwise_of_maps_to (hbox₂_maps γ hγ)]
        refine Finset.sum_congr rfl fun ν _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun α hα ↦ ?_
        rw [(Finset.mem_filter.mp hα).2]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun μ _ ↦ ?_
      simp only [rightVec, Finset.mul_sum]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ν _ ↦ ?_
      simp only [leftVec, Finset.sum_mul]
  rw [hM_eq]
  refine (matrix_rank_add_le _ _).trans ?_
  have h1 : (∑ μ ∈ E, Matrix.vecMulVec (monF μ) (rightVec μ)).rank ≤ E.card :=
    (matrix_rank_sum_le _ _).trans <|
      (Finset.sum_le_sum fun _ _ ↦ Matrix.rank_vecMulVec_le _ _).trans_eq (by simp)
  have h2 : (∑ ν ∈ E, Matrix.vecMulVec (leftVec ν) (monG ν)).rank ≤ E.card :=
    (matrix_rank_sum_le _ _).trans <|
      (Finset.sum_le_sum fun _ _ ↦ Matrix.rank_vecMulVec_le _ _).trans_eq (by simp)
  have hE : E.card = truncatedMonomialCount q n (d / 2) := rfl
  omega

/-- **Bounded-Rank Sumset Matrix Subspace**: over a finite field `F`, if every element of
`W : Finset (Fin n → F)` is of the form `f s + g t`, then for every `d : ℕ` there is an
`F`-subspace `U : Submodule F (Matrix S T F)` of dimension at least
`truncatedMonomialCount (Fintype.card F) n d + W.card - (Fintype.card F) ^ n` in which every matrix
has rank at most `2 * truncatedMonomialCount (Fintype.card F) n (d / 2)` and entry `(s, t)` depends
only on `f s + g t` (vanishing when `f s + g t ∉ W`). -/
theorem exists_subspace_matrix_rank_le_of_subset_add {F S T : Type*} [Field F] [Fintype F]
    [Fintype T] {n : ℕ} {f : S → Fin n → F} {g : T → Fin n → F} {W : Finset (Fin n → F)}
    (hW : ∀ x ∈ W, ∃ s t, f s + g t = x) (d : ℕ) :
    ∃ U : Submodule F (Matrix S T F),
      truncatedMonomialCount (Fintype.card F) n d + W.card ≤
        Module.finrank F U + (Fintype.card F) ^ n ∧
      (∀ M ∈ U, M.rank ≤ 2 * truncatedMonomialCount (Fintype.card F) n (d / 2)) ∧
      (∀ M ∈ U, ∀ s t, f s + g t ∉ W → M s t = 0) := by
  let V := vanishingTruncatedSpace F (Fintype.card F) n d (W : Set (Fin n → F))ᶜ
  let Φ : V →ₗ[F] Matrix S T F := (evalAddMatrixLinearMap F n f g).comp V.subtype
  have hΦ_inj : Function.Injective Φ := fun P Q hPQ ↦
    Subtype.ext <| injOn_evalAddMatrixLinearMap_vanishingTruncatedSpace
      (fun x hx ↦ hW x (Finset.mem_coe.mp hx)) P.2 Q.2 hPQ
  refine ⟨LinearMap.range Φ, ?_, ?_, ?_⟩
  · have hr : Module.finrank F (LinearMap.range Φ) = Module.finrank F V :=
      LinearMap.finrank_range_of_inj hΦ_inj
    have hdim := le_finrank_vanishingTruncatedSpace_compl_add_pow n d W
    change truncatedMonomialCount (Fintype.card F) n d + W.card ≤ Module.finrank F V + _ at hdim
    omega
  · rintro _ ⟨P, rfl⟩
    exact rank_matrix_eval_add_le (mem_vanishingTruncatedSpace_iff.mp P.2).1 f g
  · rintro _ ⟨P, rfl⟩ s t hnot
    exact (mem_vanishingTruncatedSpace_iff.mp P.2).2 (f s + g t) (by simpa using hnot)

/-- **Finite-Field Diagonal Sumset Cardinality Bound**: over a finite field `F`, if
`f, g : S → Fin n → F` have injective diagonal sums `s ↦ f s + g s` and off-diagonal sums never
hit any diagonal sum (`s ≠ t → f s + g t ≠ f u + g u`), then for every `d : ℕ`,
`Fintype.card S + truncatedMonomialCount (Fintype.card F) n d ≤
  2 * truncatedMonomialCount (Fintype.card F) n (d / 2) + (Fintype.card F) ^ n`. -/
theorem card_add_truncatedMonomialCount_le_of_inj_add {F S : Type*} [Field F] [Fintype F]
    [Fintype S] {n : ℕ} {f g : S → Fin n → F}
    (hinj : Function.Injective fun s ↦ f s + g s)
    (hoff : ∀ s t : S, s ≠ t → ∀ u : S, f s + g t ≠ f u + g u) (d : ℕ) :
    Fintype.card S + truncatedMonomialCount (Fintype.card F) n d ≤
      2 * truncatedMonomialCount (Fintype.card F) n (d / 2) + (Fintype.card F) ^ n := by
  classical
  let W : Finset (Fin n → F) := Finset.univ.image fun s : S ↦ f s + g s
  have hW_card : W.card = Fintype.card S :=
    (Finset.card_image_of_injective _ hinj).trans Finset.card_univ
  obtain ⟨P, hPtrunc, hPvan, hPcard⟩ := exists_mem_vanishingTruncatedSpace_compl_card_ge n d W
  let M : Matrix S S F := Matrix.of fun s t ↦ P.eval (f s + g t)
  have hM_diag : M = Matrix.diagonal (fun s ↦ P.eval (f s + g s)) := by
    ext s t
    simp only [M, Matrix.of_apply, Matrix.diagonal_apply]
    by_cases hst : s = t
    · subst hst; simp
    · simp only [hst, ↓reduceIte]
      refine hPvan (f s + g t) fun hmem ↦ ?_
      rcases Finset.mem_image.mp hmem with ⟨u, _, hu⟩
      exact hoff s t hst u hu.symm
  have hM_rank : M.rank = Nat.card {x : Fin n → F // P.eval x ≠ 0} := by
    rw [hM_diag, Matrix.rank_diagonal, ← Nat.card_eq_fintype_card]
    refine Nat.card_congr
      { toFun := fun s ↦ ⟨f s.1 + g s.1, s.2⟩
        invFun := fun x ↦ by
          have hxW : x.1 ∈ W := by by_contra hnot; exact x.2 (hPvan x.1 hnot)
          let s := Classical.choose (Finset.mem_image.mp hxW)
          have hs := (Classical.choose_spec (Finset.mem_image.mp hxW)).2
          exact ⟨s, hs.symm ▸ x.2⟩
        left_inv := fun s ↦ by
          apply Subtype.ext
          have hxW : f s.1 + g s.1 ∈ W := Finset.mem_image_of_mem _ (Finset.mem_univ s.1)
          exact hinj (Classical.choose_spec (Finset.mem_image.mp hxW)).2
        right_inv := fun x ↦ by
          apply Subtype.ext
          have hxW : x.1 ∈ W := by by_contra hnot; exact x.2 (hPvan x.1 hnot)
          exact (Classical.choose_spec (Finset.mem_image.mp hxW)).2 }
  have hclp := rank_matrix_eval_add_le hPtrunc f g
  change M.rank ≤ _ at hclp
  rw [hM_rank] at hclp
  rw [hW_card] at hPcard
  omega

/-! ### 4. Complementary Monomial Duality, Optimal Degree, and Exponential Decay `c_q < q` -/

section ComplementAndDecay

/-- **Complementary Monomial Duality**: for `1 ≤ q` and `d < (q - 1) * n`, complementing each
coordinate `α i ↦ (q - 1) - α i` gives the exact identity
`truncatedMonomialCount q n d + truncatedMonomialCount q n ((q - 1) * n - 1 - d) = q ^ n`. -/
theorem truncatedMonomialCount_add_compl {q n d : ℕ} (hq : 1 ≤ q) (hd : d < (q - 1) * n) :
    truncatedMonomialCount q n d + truncatedMonomialCount q n ((q - 1) * n - 1 - d) = q ^ n := by
  let U : Finset (Fin n → ℕ) := Fintype.piFinset fun _ : Fin n ↦ Finset.range q
  have hsub : boundedExponents q n d ⊆ U := Finset.filter_subset _ _
  have hcard_U : U.card = q ^ n := by simp [U, Fintype.card_piFinset]
  have hsdiff : (U \ boundedExponents q n d).card =
      truncatedMonomialCount q n ((q - 1) * n - 1 - d) := by
    rw [truncatedMonomialCount_def]
    refine Finset.card_bij (fun α _ i ↦ q - 1 - α i) (fun α hα ↦ ?_) (fun α₁ hα₁ α₂ hα₂ h ↦ ?_)
      (fun β hβ ↦ ?_)
    · rcases Finset.mem_sdiff.mp hα with ⟨hαU, hαnot⟩
      have hlt : ∀ i : Fin n, α i < q :=
        fun i ↦ Finset.mem_range.mp (Fintype.mem_piFinset.mp hαU i)
      have hnd : ¬ ((∑ i : Fin n, α i) ≤ d) := fun hle ↦
        hαnot (mem_boundedExponents.mpr ⟨hlt, hle⟩)
      refine mem_boundedExponents.mpr ⟨fun i ↦ by omega, ?_⟩
      have hsum : (∑ i : Fin n, α i) + (∑ i : Fin n, (q - 1 - α i)) = (q - 1) * n := by
        rw [← Finset.sum_add_distrib]
        calc ∑ i : Fin n, (α i + (q - 1 - α i))
            = ∑ _i : Fin n, (q - 1) :=
              Finset.sum_congr rfl fun i _ ↦ Nat.add_sub_of_le (Nat.le_sub_one_of_lt (hlt i))
          _ = (q - 1) * n := by simp [mul_comm]
      omega
    · ext i
      have h1 : α₁ i < q :=
        Finset.mem_range.mp (Fintype.mem_piFinset.mp (Finset.mem_sdiff.mp hα₁).1 i)
      have h2 : α₂ i < q :=
        Finset.mem_range.mp (Fintype.mem_piFinset.mp (Finset.mem_sdiff.mp hα₂).1 i)
      have hi := congrFun h i
      change q - 1 - α₁ i = q - 1 - α₂ i at hi
      omega
    · rcases mem_boundedExponents.mp hβ with ⟨hβq, hβd⟩
      refine ⟨fun i ↦ q - 1 - β i, Finset.mem_sdiff.mpr ⟨?_, ?_⟩, ?_⟩
      · exact Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_range.mpr (by omega)
      · intro hmem
        have hle := (mem_boundedExponents.mp hmem).2
        have hsum : (∑ i : Fin n, β i) + (∑ i : Fin n, (q - 1 - β i)) = (q - 1) * n := by
          rw [← Finset.sum_add_distrib]
          calc ∑ i : Fin n, (β i + (q - 1 - β i))
              = ∑ _i : Fin n, (q - 1) :=
                Finset.sum_congr rfl fun i _ ↦ Nat.add_sub_of_le (Nat.le_sub_one_of_lt (hβq i))
            _ = (q - 1) * n := by simp [mul_comm]
        omega
      · ext i
        have hi := hβq i
        change q - 1 - (q - 1 - β i) = β i
        omega
  have hpart := Finset.card_sdiff_add_card_eq_card hsub
  rw [hsdiff, hcard_U, truncatedMonomialCount_def, add_comm] at hpart
  exact hpart

/-- For all `1 ≤ q` and `n, d : ℕ`,
`q ^ n - truncatedMonomialCount q n d ≤ truncatedMonomialCount q n ((q - 1) * n - 1 - d)`. -/
theorem pow_sub_truncatedMonomialCount_le {q n d : ℕ} (hq : 1 ≤ q) :
    q ^ n - truncatedMonomialCount q n d ≤ truncatedMonomialCount q n ((q - 1) * n - 1 - d) := by
  by_cases hd : d < (q - 1) * n
  · have h := truncatedMonomialCount_add_compl hq hd
    omega
  · push Not at hd
    rw [truncatedMonomialCount_eq_pow_of_le hd, Nat.sub_self]
    exact Nat.zero_le _

/-- The Ellenberg–Gijswijt upper-bound quantity `3 * truncatedMonomialCount q n ((q - 1) * n / 3)`.
-/
def ellenbergGijswijtBound (q n : ℕ) : ℕ :=
  3 * truncatedMonomialCount q n ((q - 1) * n / 3)

theorem ellenbergGijswijtBound_def (q n : ℕ) :
    ellenbergGijswijtBound q n = 3 * truncatedMonomialCount q n ((q - 1) * n / 3) :=
  rfl

@[simp]
theorem ellenbergGijswijtBound_zero_right (q : ℕ) :
    ellenbergGijswijtBound q 0 = 3 := by
  simp [ellenbergGijswijtBound]

@[simp]
theorem ellenbergGijswijtBound_one_left (n : ℕ) :
    ellenbergGijswijtBound 1 n = 3 := by
  simp [ellenbergGijswijtBound]

/-- **Ellenberg–Gijswijt Optimal-Degree Inequality**: for all `1 ≤ q` and `n : ℕ`, choosing
`d = 2 * ((q - 1) * n) / 3` bounds `2 * m_{d / 2} + (q ^ n - m_d)` by
`ellenbergGijswijtBound q n`. -/
theorem two_mul_truncatedMonomialCount_add_sub_le {q : ℕ} (hq : 1 ≤ q) (n : ℕ) :
    2 * truncatedMonomialCount q n ((2 * ((q - 1) * n) / 3) / 2) +
      (q ^ n - truncatedMonomialCount q n (2 * ((q - 1) * n) / 3)) ≤
      ellenbergGijswijtBound q n := by
  have hd_half : (2 * ((q - 1) * n) / 3) / 2 = (q - 1) * n / 3 := by omega
  have hd_compl : (q - 1) * n - 1 - 2 * ((q - 1) * n) / 3 ≤ (q - 1) * n / 3 := by omega
  have h1 := pow_sub_truncatedMonomialCount_le (n := n) (d := 2 * ((q - 1) * n) / 3) hq
  have h2 := truncatedMonomialCount_mono_degree (q := q) (n := n) hd_compl
  rw [hd_half, ellenbergGijswijtBound_def]
  omega

/-- **Ellenberg–Gijswijt Diagonal Sumset Bound**: over any finite field `F`, if
`f, g : S → Fin n → F` have injective diagonal sums `s ↦ f s + g s` and off-diagonal sums avoid
all diagonal sums, then `Fintype.card S ≤ ellenbergGijswijtBound (Fintype.card F) n`. -/
theorem card_le_ellenbergGijswijtBound_of_inj_add {F S : Type*} [Field F] [Fintype F]
    [Fintype S] {n : ℕ} {f g : S → Fin n → F}
    (hinj : Function.Injective fun s ↦ f s + g s)
    (hoff : ∀ s t : S, s ≠ t → ∀ u : S, f s + g t ≠ f u + g u) :
    Fintype.card S ≤ ellenbergGijswijtBound (Fintype.card F) n := by
  have hq : 1 ≤ Fintype.card F := Fintype.card_pos
  have hclp := card_add_truncatedMonomialCount_le_of_inj_add hinj hoff
    (2 * ((Fintype.card F - 1) * n) / 3)
  have hle_pow := truncatedMonomialCount_le_pow (Fintype.card F) n
    (2 * ((Fintype.card F - 1) * n) / 3)
  have hopt := two_mul_truncatedMonomialCount_add_sub_le hq n
  omega

/-- Per-coordinate Chernoff moment-generating ratio
`(∑ j ∈ Finset.range q, t ^ j) / t ^ (((q - 1 : ℕ) : ℝ) / 3)`. -/
noncomputable def chernoffGrowthRatio (q : ℕ) (t : ℝ) : ℝ :=
  (∑ j ∈ Finset.range q, t ^ j) / t ^ (((q - 1 : ℕ) : ℝ) / 3)

theorem chernoffGrowthRatio_def (q : ℕ) (t : ℝ) :
    chernoffGrowthRatio q t = (∑ j ∈ Finset.range q, t ^ j) / t ^ (((q - 1 : ℕ) : ℝ) / 3) :=
  rfl

/-- The exact saddle-point exponential base `c_q = inf_{0 < t < 1} chernoffGrowthRatio q t`
governing `truncatedMonomialCount q n ((q - 1) * n / 3)`. -/
noncomputable def ellenbergGijswijtBase (q : ℕ) : ℝ :=
  sInf (chernoffGrowthRatio q '' Set.Ioo 0 1)

theorem ellenbergGijswijtBase_def (q : ℕ) :
    ellenbergGijswijtBase q = sInf (chernoffGrowthRatio q '' Set.Ioo 0 1) :=
  rfl

private lemma chernoffGrowthRatio_pow_three {q : ℕ} {t : ℝ} (ht : 0 < t) :
    chernoffGrowthRatio q t ^ 3 = (∑ j ∈ Finset.range q, t ^ j) ^ 3 / t ^ (q - 1) := by
  rw [chernoffGrowthRatio_def, div_pow]
  congr 1
  rw [← Real.rpow_natCast (t ^ _) 3, ← Real.rpow_mul ht.le]
  have hexp : ((q - 1 : ℕ) : ℝ) / 3 * (3 : ℕ) = ((q - 1 : ℕ) : ℝ) := by push_cast; ring
  rw [hexp, Real.rpow_natCast]

private lemma one_le_chernoffGrowthRatio {q : ℕ} (hq : 1 ≤ q) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    1 ≤ chernoffGrowthRatio q t := by
  rcases ht with ⟨ht0, ht1⟩
  rw [chernoffGrowthRatio_def, one_le_div (Real.rpow_pos_of_pos ht0 _)]
  have hden : t ^ (((q - 1 : ℕ) : ℝ) / 3) ≤ 1 :=
    Real.rpow_le_one ht0.le ht1.le (by positivity)
  have hnum : (1 : ℝ) ≤ ∑ j ∈ Finset.range q, t ^ j := by
    have h0 : (0 : ℕ) ∈ Finset.range q := Finset.mem_range.mpr hq
    calc (1 : ℝ) = t ^ 0 := by simp
      _ ≤ ∑ j ∈ Finset.range q, t ^ j :=
        Finset.single_le_sum (fun j _ ↦ pow_nonneg ht0.le j) h0
  exact hden.trans hnum

private lemma bddBelow_chernoffGrowthRatio_image {q : ℕ} (hq : 1 ≤ q) :
    BddBelow (chernoffGrowthRatio q '' Set.Ioo 0 1) :=
  ⟨1, by rintro _ ⟨t, ht, rfl⟩; exact one_le_chernoffGrowthRatio hq ht⟩

private lemma nonempty_Ioo_zero_one : (Set.Ioo (0 : ℝ) 1).Nonempty :=
  ⟨1 / 2, by norm_num⟩

private lemma one_le_ellenbergGijswijtBase {q : ℕ} (hq : 1 ≤ q) :
    1 ≤ ellenbergGijswijtBase q := by
  refine le_csInf (nonempty_Ioo_zero_one.image _) ?_
  rintro _ ⟨t, ht, rfl⟩
  exact one_le_chernoffGrowthRatio hq ht

@[simp]
theorem ellenbergGijswijtBase_one : ellenbergGijswijtBase 1 = 1 := by
  have himg : chernoffGrowthRatio 1 '' Set.Ioo 0 1 = {1} := by
    ext y
    simp only [Set.mem_image, Set.mem_singleton_iff]
    constructor
    · rintro ⟨t, _, rfl⟩
      simp [chernoffGrowthRatio_def]
    · rintro rfl
      refine ⟨1 / 2, by norm_num, ?_⟩
      simp [chernoffGrowthRatio_def]
  rw [ellenbergGijswijtBase_def, himg, csInf_singleton]

/-- For every `q ≥ 2`, `1 < ellenbergGijswijtBase q` (in particular
`0 < ellenbergGijswijtBase q`). -/
theorem one_lt_ellenbergGijswijtBase {q : ℕ} (hq : 2 ≤ q) :
    1 < ellenbergGijswijtBase q := by
  suffices h54 : (5 / 4 : ℝ) ≤ ellenbergGijswijtBase q by linarith
  refine le_csInf (nonempty_Ioo_zero_one.image _) ?_
  rintro _ ⟨t, ⟨ht0, ht1⟩, rfl⟩
  have h01 : ({0, 1} : Finset ℕ) ⊆ Finset.range q := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
  have hsum_ge : 1 + t ≤ ∑ j ∈ Finset.range q, t ^ j := by
    calc 1 + t = ∑ j ∈ ({0, 1} : Finset ℕ), t ^ j := by simp
      _ ≤ ∑ j ∈ Finset.range q, t ^ j :=
        Finset.sum_le_sum_of_subset_of_nonneg h01 fun j _ _ ↦ pow_nonneg ht0.le j
  by_cases ht_half : t ≤ 1 / 2
  · have hq1 : (1 : ℝ) / 3 ≤ ((q - 1 : ℕ) : ℝ) / 3 := by
      have hle : (1 : ℕ) ≤ q - 1 := by omega
      have hcast : (1 : ℝ) ≤ ((q - 1 : ℕ) : ℝ) := by simpa using (Nat.cast_le (α := ℝ)).mpr hle
      linarith
    have hrpow_le : t ^ (((q - 1 : ℕ) : ℝ) / 3) ≤ (4 / 5 : ℝ) := by
      have hstep1 : t ^ (((q - 1 : ℕ) : ℝ) / 3) ≤ t ^ ((1 : ℝ) / 3) :=
        Real.rpow_le_rpow_of_exponent_ge ht0 ht1.le hq1
      have hstep2 : t ^ ((1 : ℝ) / 3) ≤ (1 / 2 : ℝ) ^ ((1 : ℝ) / 3) :=
        Real.rpow_le_rpow ht0.le ht_half (by norm_num)
      have hstep3 : (1 / 2 : ℝ) ^ ((1 : ℝ) / 3) ≤ 4 / 5 := by
        refine le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by positivity) ?_
        rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by norm_num)]
        norm_num
      exact (hstep1.trans hstep2).trans hstep3
    rw [chernoffGrowthRatio_def, le_div_iff₀ (Real.rpow_pos_of_pos ht0 _)]
    calc (5 / 4 : ℝ) * t ^ (((q - 1 : ℕ) : ℝ) / 3)
        ≤ (5 / 4 : ℝ) * (4 / 5 : ℝ) := by gcongr
      _ = 1 := by norm_num
      _ ≤ 1 + t := by linarith
      _ ≤ ∑ j ∈ Finset.range q, t ^ j := hsum_ge
  · push Not at ht_half
    have hrpow_le : t ^ (((q - 1 : ℕ) : ℝ) / 3) ≤ 1 :=
      Real.rpow_le_one ht0.le ht1.le (by positivity)
    rw [chernoffGrowthRatio_def, le_div_iff₀ (Real.rpow_pos_of_pos ht0 _)]
    calc (5 / 4 : ℝ) * t ^ (((q - 1 : ℕ) : ℝ) / 3)
        ≤ (5 / 4 : ℝ) * 1 := by gcongr
      _ ≤ 3 / 2 := by norm_num
      _ ≤ 1 + t := by linarith
      _ ≤ ∑ j ∈ Finset.range q, t ^ j := hsum_ge

private lemma one_sub_pow_le_quad {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    ∀ j : ℕ, (1 - δ) ^ j ≤ 1 - (j : ℝ) * δ + (j : ℝ) ^ 2 * δ ^ 2
  | 0 => by simp
  | j + 1 => by
    have ih := one_sub_pow_le_quad hδ0 hδ1 j
    have hmul : (1 - δ) ^ (j + 1) ≤ (1 - (j : ℝ) * δ + (j : ℝ) ^ 2 * δ ^ 2) * (1 - δ) := by
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_right ih (by linarith)
    refine hmul.trans ?_
    push_cast
    have hdiff : 1 - ((j : ℝ) + 1) * δ + ((j : ℝ) + 1) ^ 2 * δ ^ 2 -
        (1 - (j : ℝ) * δ + (j : ℝ) ^ 2 * δ ^ 2) * (1 - δ) =
        ((j : ℝ) + 1) * δ ^ 2 + (j : ℝ) ^ 2 * δ ^ 3 := by ring
    have hnn : 0 ≤ ((j : ℝ) + 1) * δ ^ 2 + (j : ℝ) ^ 2 * δ ^ 3 := by positivity
    linarith

private lemma two_mul_sum_range_cast (q : ℕ) :
    2 * (∑ j ∈ Finset.range q, (j : ℝ)) = (q : ℝ) * ((q : ℝ) - 1) := by
  induction q with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add]
    push_cast
    linarith

/-- **Strict Exponential Decay Base Bound (`c_q < q`)**: for every integer `q ≥ 2`,
`ellenbergGijswijtBase q < q`. -/
theorem ellenbergGijswijtBase_lt {q : ℕ} (hq : 2 ≤ q) :
    ellenbergGijswijtBase q < q := by
  let qR : ℝ := q
  have hqR : (2 : ℝ) ≤ qR := by simpa [qR] using (Nat.cast_le (α := ℝ)).mpr hq
  let δ : ℝ := 1 / (8 * qR ^ 2)
  have hδ_pos : 0 < δ := by positivity
  have hδ_le : δ ≤ 1 / 32 := by
    dsimp only [δ]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  let t : ℝ := 1 - δ
  have ht_mem : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hle_inf : ellenbergGijswijtBase q ≤ chernoffGrowthRatio q t :=
    csInf_le (bddBelow_chernoffGrowthRatio_image (by omega)) ⟨t, ht_mem, rfl⟩
  refine hle_inf.trans_lt ?_
  have hcube_lt : chernoffGrowthRatio q t ^ 3 < qR ^ 3 := by
    rw [chernoffGrowthRatio_pow_three ht_mem.1, div_lt_iff₀ (pow_pos ht_mem.1 _)]
    have hsum_le : (∑ j ∈ Finset.range q, t ^ j) ≤ qR * (1 - (3 / 8 : ℝ) * ((qR - 1) * δ)) := by
      have hterm : ∀ j ∈ Finset.range q, t ^ j ≤ 1 - (j : ℝ) * δ + qR ^ 2 * δ ^ 2 := fun j hj ↦ by
        have hjq : (j : ℝ) ≤ qR := Nat.cast_le.mpr (Finset.mem_range.mp hj).le
        have h1 := one_sub_pow_le_quad hδ_pos.le (by linarith) j
        have h2 : (j : ℝ) ^ 2 * δ ^ 2 ≤ qR ^ 2 * δ ^ 2 := by gcongr
        linarith
      have hsum1 : (∑ j ∈ Finset.range q, t ^ j) ≤
          ∑ j ∈ Finset.range q, (1 - (j : ℝ) * δ + qR ^ 2 * δ ^ 2) :=
        Finset.sum_le_sum hterm
      have hsum2 : (∑ j ∈ Finset.range q, (1 - (j : ℝ) * δ + qR ^ 2 * δ ^ 2)) =
          qR - (∑ j ∈ Finset.range q, (j : ℝ)) * δ + qR ^ 3 * δ ^ 2 := by
        simp only [sub_add_eq_add_sub, Finset.sum_sub_distrib, Finset.sum_add_distrib,
          Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.sum_mul]
        dsimp only [qR]
        ring
      have hgauss := two_mul_sum_range_cast q
      have hqδ : qR ^ 2 * δ = 1 / 8 := by
        dsimp only [δ]
        field_simp
      have hq3δ2 : qR ^ 3 * δ ^ 2 = (1 / 8 : ℝ) * qR * δ := by
        calc qR ^ 3 * δ ^ 2 = qR * (qR ^ 2 * δ) * δ := by ring
          _ = (1 / 8 : ℝ) * qR * δ := by rw [hqδ]; ring
      have hlin : qR - (∑ j ∈ Finset.range q, (j : ℝ)) * δ + qR ^ 3 * δ ^ 2 ≤
          qR * (1 - (3 / 8 : ℝ) * ((qR - 1) * δ)) := by
        rw [hq3δ2]
        nlinarith
      exact (hsum1.trans_eq hsum2).trans hlin
    let x : ℝ := (qR - 1) * δ
    have hx_pos : 0 < x := mul_pos (by linarith) hδ_pos
    have hx_lt : x < 1 / 8 := by
      dsimp only [x, δ]
      rw [mul_one_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have hsum_nonneg : 0 ≤ ∑ j ∈ Finset.range q, t ^ j :=
      Finset.sum_nonneg fun j _ ↦ pow_nonneg ht_mem.1.le j
    have hpow3_le : (∑ j ∈ Finset.range q, t ^ j) ^ 3 ≤ qR ^ 3 * (1 - (3 / 8 : ℝ) * x) ^ 3 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ hsum_nonneg hsum_le 3
    have hpoly_lt : (1 - (3 / 8 : ℝ) * x) ^ 3 < 1 - x := by
      have hid : (1 - x) - (1 - (3 / 8 : ℝ) * x) ^ 3 =
          x * (1 / 8 - (27 / 64 : ℝ) * x) + (27 / 512 : ℝ) * x ^ 3 := by ring
      have hpos1 : 0 < x * (1 / 8 - (27 / 64 : ℝ) * x) := mul_pos hx_pos (by linarith)
      have hpos2 : 0 < (27 / 512 : ℝ) * x ^ 3 := by positivity
      linarith
    have hbern : 1 - x ≤ t ^ (q - 1) := by
      have h1 : 1 + ((q - 1 : ℕ) : ℝ) * (-δ) ≤ (1 + (-δ)) ^ (q - 1) :=
        one_add_mul_le_pow (by linarith) (q - 1)
      have hq_sub : ((q - 1 : ℕ) : ℝ) = qR - 1 := by
        dsimp only [qR]
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      rw [hq_sub] at h1
      simpa only [t, x, sub_eq_add_neg, mul_neg] using h1
    have hstrict : qR ^ 3 * (1 - (3 / 8 : ℝ) * x) ^ 3 < qR ^ 3 * t ^ (q - 1) :=
      mul_lt_mul_of_pos_left (hpoly_lt.trans_le hbern) (by positivity)
    exact hpow3_le.trans_lt hstrict
  by_contra hge
  push Not at hge
  have hpow_ge : qR ^ 3 ≤ chernoffGrowthRatio q t ^ 3 :=
    pow_le_pow_left₀ (by positivity) hge 3
  linarith

private lemma truncatedMonomialCount_le_chernoffGrowthRatio_pow (q n : ℕ) {t : ℝ}
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    (truncatedMonomialCount q n ((q - 1) * n / 3) : ℝ) ≤ chernoffGrowthRatio q t ^ n := by
  rcases ht with ⟨ht0, ht1⟩
  let d := (q - 1) * n / 3
  let Mlow := boundedExponents q n d
  let U := Fintype.piFinset fun _ : Fin n ↦ Finset.range q
  have hsum_U : ∑ α ∈ U, t ^ (∑ i : Fin n, α i) = (∑ j ∈ Finset.range q, t ^ j) ^ n := by
    rw [Finset.sum_pow']
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    exact (Finset.prod_pow_eq_pow_sum Finset.univ α t).symm
  have hd_le : (d : ℝ) ≤ ((q - 1 : ℕ) : ℝ) * (n : ℝ) / 3 := by
    have hnat : 3 * d ≤ (q - 1) * n := Nat.mul_div_le ((q - 1) * n) 3
    have hcast : ((3 * d : ℕ) : ℝ) ≤ (((q - 1) * n : ℕ) : ℝ) := Nat.cast_le.mpr hnat
    push_cast at hcast
    linarith
  have htd_ge : t ^ (((q - 1 : ℕ) : ℝ) * (n : ℝ) / 3) ≤ t ^ d := by
    rw [← Real.rpow_natCast t d]
    exact Real.rpow_le_rpow_of_exponent_ge ht0 ht1.le hd_le
  have hlow : (truncatedMonomialCount q n d : ℝ) * t ^ d ≤ ∑ α ∈ U, t ^ (∑ i : Fin n, α i) := by
    have hcard : (truncatedMonomialCount q n d : ℝ) * t ^ d = ∑ _α ∈ Mlow, t ^ d := by
      simp [Mlow, truncatedMonomialCount_def]
    rw [hcard]
    refine (Finset.sum_le_sum fun α hα ↦ ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun _ _ _ ↦ pow_nonneg ht0.le _)
    exact pow_le_pow_of_le_one ht0.le ht1.le (mem_boundedExponents.mp hα).2
  have hden_eq : t ^ (((q - 1 : ℕ) : ℝ) * (n : ℝ) / 3) = (t ^ (((q - 1 : ℕ) : ℝ) / 3)) ^ n := by
    rw [← Real.rpow_natCast _ n, ← Real.rpow_mul ht0.le]
    congr 1
    ring
  have hmul : (truncatedMonomialCount q n d : ℝ) * (t ^ (((q - 1 : ℕ) : ℝ) / 3)) ^ n ≤
      (∑ j ∈ Finset.range q, t ^ j) ^ n := by
    calc (truncatedMonomialCount q n d : ℝ) * (t ^ (((q - 1 : ℕ) : ℝ) / 3)) ^ n
        = (truncatedMonomialCount q n d : ℝ) * t ^ (((q - 1 : ℕ) : ℝ) * (n : ℝ) / 3) := by
          rw [hden_eq]
      _ ≤ (truncatedMonomialCount q n d : ℝ) * t ^ d := by gcongr
      _ ≤ ∑ α ∈ U, t ^ (∑ i : Fin n, α i) := hlow
      _ = (∑ j ∈ Finset.range q, t ^ j) ^ n := hsum_U
  rw [chernoffGrowthRatio_def, div_pow, le_div_iff₀ (pow_pos (Real.rpow_pos_of_pos ht0 _) n)]
  exact hmul

/-- For all `1 ≤ q` and `n : ℕ`,
`(truncatedMonomialCount q n ((q - 1) * n / 3) : ℝ) ≤ ellenbergGijswijtBase q ^ n`. -/
theorem truncatedMonomialCount_le_ellenbergGijswijtBase_pow {q : ℕ} (hq : 1 ≤ q) (n : ℕ) :
    (truncatedMonomialCount q n ((q - 1) * n / 3) : ℝ) ≤ ellenbergGijswijtBase q ^ n := by
  by_cases hn : n = 0
  · subst hn; simp
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    let mR : ℝ := truncatedMonomialCount q n ((q - 1) * n / 3)
    have hmR_nn : 0 ≤ mR := by positivity
    have hroot_le : mR ^ (1 / (n : ℝ)) ≤ ellenbergGijswijtBase q := by
      refine le_csInf (nonempty_Ioo_zero_one.image _) ?_
      rintro _ ⟨t, ht, rfl⟩
      have h1 := truncatedMonomialCount_le_chernoffGrowthRatio_pow q n ht
      have hR_nn : 0 ≤ chernoffGrowthRatio q t :=
        (zero_le_one.trans (one_le_chernoffGrowthRatio hq ht))
      have hrpow := Real.rpow_le_rpow hmR_nn h1 (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))
      have hrhs : (chernoffGrowthRatio q t ^ n) ^ (1 / (n : ℝ)) = chernoffGrowthRatio q t := by
        rw [← Real.rpow_natCast _ n, ← Real.rpow_mul hR_nn, mul_one_div_cancel hn_pos.ne',
          Real.rpow_one]
      rwa [hrhs] at hrpow
    have hpow := pow_le_pow_left₀ (by positivity) hroot_le n
    have hlhs : (mR ^ (1 / (n : ℝ))) ^ n = mR := by
      rw [← Real.rpow_natCast _ n, ← Real.rpow_mul hmR_nn, one_div_mul_cancel hn_pos.ne',
        Real.rpow_one]
    rwa [hlhs] at hpow

/-- For all `1 ≤ q` and `n : ℕ`,
`(ellenbergGijswijtBound q n : ℝ) ≤ 3 * ellenbergGijswijtBase q ^ n`. -/
theorem ellenbergGijswijtBound_le_three_mul_pow {q : ℕ} (hq : 1 ≤ q) (n : ℕ) :
    (ellenbergGijswijtBound q n : ℝ) ≤ 3 * ellenbergGijswijtBase q ^ n := by
  rw [ellenbergGijswijtBound_def]
  push_cast
  gcongr
  exact truncatedMonomialCount_le_ellenbergGijswijtBase_pow hq n

/-- For every `q ≥ 2`, there exists a constant `c ∈ (0, q)` such that
`(ellenbergGijswijtBound q n : ℝ) ≤ 3 * c ^ n` for all `n : ℕ`. -/
theorem exists_ellenbergGijswijtBound_le_three_mul_pow {q : ℕ} (hq : 2 ≤ q) :
    ∃ c : ℝ, 0 < c ∧ c < q ∧ ∀ n : ℕ, (ellenbergGijswijtBound q n : ℝ) ≤ 3 * c ^ n :=
  ⟨ellenbergGijswijtBase q, zero_lt_one.trans (one_lt_ellenbergGijswijtBase hq),
    ellenbergGijswijtBase_lt hq, ellenbergGijswijtBound_le_three_mul_pow (by omega)⟩

/-- For every `1 ≤ q` and every `c > ellenbergGijswijtBase q`,
`(ellenbergGijswijtBound q n : ℝ) < c ^ n` holds for all sufficiently large `n`. -/
theorem eventually_ellenbergGijswijtBound_lt_pow_of_lt {q : ℕ} (hq : 1 ≤ q) {c : ℝ}
    (hc : ellenbergGijswijtBase q < c) :
    ∀ᶠ n : ℕ in Filter.atTop, (ellenbergGijswijtBound q n : ℝ) < c ^ n := by
  have hb1 : 1 ≤ ellenbergGijswijtBase q := one_le_ellenbergGijswijtBase hq
  have hc_pos : 0 < c := by linarith
  let r : ℝ := ellenbergGijswijtBase q / c
  have hr_nn : 0 ≤ r := by positivity
  have hr_lt : r < 1 := (div_lt_one hc_pos).mpr hc
  have htend : Filter.Tendsto (fun n : ℕ ↦ 3 * r ^ n) Filter.atTop (nhds (3 * 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hr_nn hr_lt).const_mul 3
  have hev : ∀ᶠ n : ℕ in Filter.atTop, 3 * r ^ n < 1 :=
    htend.eventually (Iio_mem_nhds (by norm_num : (3 : ℝ) * 0 < 1))
  refine hev.mono fun n hn ↦ ?_
  have h1 := ellenbergGijswijtBound_le_three_mul_pow hq n
  have hmul : 3 * r ^ n * c ^ n < 1 * c ^ n := mul_lt_mul_of_pos_right hn (pow_pos hc_pos n)
  have hid : 3 * r ^ n * c ^ n = 3 * ellenbergGijswijtBase q ^ n := by
    dsimp only [r]
    rw [div_pow, mul_assoc, div_mul_cancel₀ _ (pow_ne_zero n hc_pos.ne')]
  linarith

/-- For every `q ≥ 2`, there exists `c ∈ (0, q)` such that
`(ellenbergGijswijtBound q n : ℝ) < c ^ n` for all sufficiently large `n`. -/
theorem exists_eventually_ellenbergGijswijtBound_lt_pow {q : ℕ} (hq : 2 ≤ q) :
    ∃ c : ℝ, 0 < c ∧ c < q ∧
      ∀ᶠ n : ℕ in Filter.atTop, (ellenbergGijswijtBound q n : ℝ) < c ^ n := by
  have hlt := ellenbergGijswijtBase_lt hq
  have hgt1 := one_lt_ellenbergGijswijtBase hq
  refine ⟨(ellenbergGijswijtBase q + q) / 2, by linarith, by linarith, ?_⟩
  exact eventually_ellenbergGijswijtBound_lt_pow_of_lt (by omega) (by linarith)

end ComplementAndDecay

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Concrete values at `(q, n) = (3, 2)`: `m_{3, 2}(1) = 3`, `m_{3, 2}(2) = 6`, complementary sum
`3 + 6 = 9 = 3^2`, and `ellenbergGijswijtBound 3 2 = 9`. -/
theorem truncatedMonomialCount_three_two_witness :
    truncatedMonomialCount 3 2 1 = 3 ∧
      truncatedMonomialCount 3 2 2 = 6 ∧
      ellenbergGijswijtBound 3 2 = 9 := by
  decide

/-- **Sharpness of `< Fintype.card F` for evaluation injectivity**: for every prime `p`, the Fermat
polynomial `X 0 ^ p - X 0` over `ZMod p` vanishes everywhere on `Fin 1 → ZMod p` yet is nonzero,
so it cannot lie in `truncatedSpace (ZMod p) (Fintype.card (ZMod p)) 1 p`. -/
theorem not_mem_truncatedSpace_pow_sub_X_zmod (p : ℕ) [Fact p.Prime] :
    let P : MvPolynomial (Fin 1) (ZMod p) := X 0 ^ p - X 0
    (∀ x : Fin 1 → ZMod p, P.eval x = 0) ∧
      P ≠ 0 ∧
      P ∉ truncatedSpace (ZMod p) (Fintype.card (ZMod p)) 1 p := by
  intro P
  have heval : ∀ x : Fin 1 → ZMod p, P.eval x = 0 := fun x ↦ by
    simp [P, ZMod.pow_card]
  have hne : P ≠ 0 := by
    intro h0
    have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    have hp1 : p ≠ 1 := by omega
    have hc := congrArg (fun Q : MvPolynomial (Fin 1) (ZMod p) ↦ Q.coeff (Finsupp.single 0 p)) h0
    simp [P, hp1, X_pow_eq_monomial] at hc
  refine ⟨heval, hne, fun hmem ↦ hne ?_⟩
  exact eq_zero_of_mem_truncatedSpace_of_eval_eq_zero hmem heval

/-- **Sharpness of `2 * truncatedMonomialCount q n (d / 2)`**: over `ZMod 3` with `n = 1` and
`d = 1`, `P = X 0 ∈ truncatedSpace (ZMod 3) 3 1 1` evaluated on `{0, 1}` achieves rank
`2 = 2 * truncatedMonomialCount 3 1 (1 / 2)`. -/
theorem rank_matrix_eval_add_eq_two_witness :
    let P : MvPolynomial (Fin 1) (ZMod 3) := X 0
    let f : Fin 2 → Fin 1 → ZMod 3 := fun s _ ↦ (s : ZMod 3)
    P ∈ truncatedSpace (ZMod 3) 3 1 1 ∧
      (Matrix.of fun s t : Fin 2 ↦ P.eval (f s + f t)).rank =
        2 * truncatedMonomialCount 3 1 (1 / 2) ∧
      2 * truncatedMonomialCount 3 1 (1 / 2) = 2 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  intro P f
  have hP : P ∈ truncatedSpace (ZMod 3) 3 1 1 := by
    change monomial (Finsupp.single 0 1) (1 : ZMod 3) ∈ _
    rw [monomial_mem_truncatedSpace]
    left
    simp
  let M : Matrix (Fin 2) (Fin 2) (ZMod 3) := Matrix.of fun s t ↦ P.eval (f s + f t)
  have hinj : Function.Injective M.mulVecLin := by
    intro u v huv
    have h0 : M.mulVecLin (u - v) = 0 := by rw [map_sub, huv, sub_self]
    have hrow0 := congrFun h0 0
    have hrow1 := congrFun h0 1
    simp only [M, P, f, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.of_apply, Pi.add_apply, eval_X, Pi.sub_apply, Pi.zero_apply, Fin.val_zero,
      Fin.val_one, Nat.cast_zero, Nat.cast_one] at hrow0 hrow1
    have hd1 : u 1 - v 1 = 0 := by simpa using hrow0
    have hd0 : u 0 - v 0 = 0 := by
      rw [hd1, mul_zero, add_zero] at hrow1
      simpa using hrow1
    ext i
    fin_cases i
    · exact sub_eq_zero.mp hd0
    · exact sub_eq_zero.mp hd1
  have hrank : M.rank = 2 := by
    rw [Matrix.rank, LinearMap.finrank_range_of_inj hinj, Module.finrank_fintype_fun_eq_card,
      Fintype.card_fin]
  have hcnt : 2 * truncatedMonomialCount 3 1 (1 / 2) = 2 := by decide
  exact ⟨hP, hrank.trans hcnt.symm, hcnt⟩

/-- **Non-vacuity of the diagonal sumset hypotheses**: in `Fin 2 → ZMod 3`, the 4-element unit
square `{0, 1}^2` satisfies the diagonal-injectivity and off-diagonal-avoidance hypotheses of
`card_le_ellenbergGijswijtBound_of_inj_add` with `4 ≤ 9 = ellenbergGijswijtBound 3 2`. -/
theorem card_le_ellenbergGijswijtBound_unitSquare_witness :
    let A : Finset (Fin 2 → ZMod 3) := {![0, 0], ![0, 1], ![1, 0], ![1, 1]}
    A.card = 4 ∧
      (Function.Injective fun s : {x // x ∈ A} ↦ s.1 + s.1) ∧
      (∀ s t : {x // x ∈ A}, s ≠ t → ∀ u : {x // x ∈ A}, s.1 + t.1 ≠ u.1 + u.1) ∧
      Fintype.card {x // x ∈ A} ≤ ellenbergGijswijtBound (Fintype.card (ZMod 3)) 2 := by
  have h01 : ∀ a b c : ZMod 3,
      (a = 0 ∨ a = 1) → (b = 0 ∨ b = 1) → (c = 0 ∨ c = 1) → a + b = c + c → a = b := by
    rintro a b c (rfl | rfl) (rfl | rfl) (rfl | rfl) <;> decide
  have hdouble : ∀ a b : ZMod 3,
      (a = 0 ∨ a = 1) → (b = 0 ∨ b = 1) → a + a = b + b → a = b := by
    rintro a b (rfl | rfl) (rfl | rfl) <;> decide
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  intro A
  have hcard : A.card = 4 := by decide
  have hcoord : ∀ v ∈ A, ∀ i : Fin 2, v i = 0 ∨ v i = 1 := by
    intro v hv i
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> fin_cases i <;> simp
  have hinj : Function.Injective fun s : {x // x ∈ A} ↦ s.1 + s.1 := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
    apply Subtype.ext
    ext i
    exact hdouble (x i) (y i) (hcoord x hx i) (hcoord y hy i) (congrFun hxy i)
  have hoff : ∀ s t : {x // x ∈ A}, s ≠ t → ∀ u : {x // x ∈ A}, s.1 + t.1 ≠ u.1 + u.1 := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩ hne ⟨u, hu⟩ heq
    apply hne
    apply Subtype.ext
    ext i
    exact h01 (x i) (y i) (u i) (hcoord x hx i) (hcoord y hy i) (hcoord u hu i) (congrFun heq i)
  exact ⟨hcard, hinj, hoff, card_le_ellenbergGijswijtBound_of_inj_add hinj hoff⟩

end Witnesses

end MvPolynomial
