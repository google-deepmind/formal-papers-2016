module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rui Chao, Ben W. Reichardt, Chris
   Sutherland, Thomas Vidick, "Test for a large amount of entanglement, using few measurements",
   arXiv:1610.00771, https://arxiv.org/abs/1610.00771, DOI:
   https://doi.org/10.22331/q-2018-09-03-92. Original paper copyright (c) 2016 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1610_00771.AppendixPsiSwapsBase

/-!
# Appendix A.1 (Part 3b): Multi-Qubit Ancilla SWAP Circuit (Lemma A.4)

Formalizes the full `n`-qubit ancilla SWAP circuit and **Repaired Lemma A.4**
(`main.tex:770–801`) of Chao–Reichardt–Sutherland–Vidick (`arXiv:1610.00771`),
building on the single-qubit core in `Papers.arxiv_1610_00771.AppendixPsiSwapsBase`:

* **Repaired Lemma A.4 (`psi_swap_lemma`)**: proves Eq. (12) (`ε`),
  Eq. (13) (`2 ε`), and Eq. (14) (`10 ε` for `i ≠ j`) for
  the reversed gate order `U_rev = (CTL-X) H (CTL-Z) H`.

## Main definitions

* `Papers.arxiv_1610_00771.liftAncOp`, `Papers.arxiv_1610_00771.psiAncillaExtendedState`,
  `Papers.arxiv_1610_00771.psiSwapAnc1`, `Papers.arxiv_1610_00771.psiSwapAnc2`:
  `n`-qubit ancilla-extended state `|ψ'⟩` (L727) and SWAP operators `S_i, S'_i`.

## Main results

* `Papers.arxiv_1610_00771.psi_swap_lemma`: repaired **Lemma A.4**.
-/

public section

namespace Papers.arxiv_1610_00771

open Matrix Finset Cslib.Quantum
open scoped BigOperators Kronecker


private theorem sub_kronecker {l m n p : Type*} (A B : Matrix l m ℂ) (C : Matrix n p ℂ) :
    (A - B) ⊗ₖ C = A ⊗ₖ C - B ⊗ₖ C := by
  ext ⟨i, k⟩ ⟨j, l⟩; simp [kroneckerMap_apply]; ring

private theorem neg_kronecker {l m n p : Type*} (A : Matrix l m ℂ) (C : Matrix n p ℂ) :
    (-A) ⊗ₖ C = -(A ⊗ₖ C) := by
  ext ⟨i, k⟩ ⟨j, l⟩; simp [kroneckerMap_apply]

private theorem reindexVec_symm_reindexVec {ι κ : Type*} (e : ι ≃ κ) (v : EuclideanSpace ℂ ι) :
    reindexVec e.symm (reindexVec e v) = v := by
  ext p; simp [reindexVec_apply]

/-! ### Full `n`-qubit Lemma A.4 (`main.tex:768–805`) -/

private def splitAncEquiv {ι : Type*} {n : ℕ} (j : Fin n) :
    (ι × (Fin n → Bool)) ≃ ((ι × Bool) × ({k : Fin n // k ≠ j} → Bool)) where
  toFun p := ((p.1, p.2 j), fun k => p.2 k.1)
  invFun q := (q.1.1, fun k => if h : k = j then q.1.2 else q.2 ⟨k, h⟩)
  left_inv p := by
    refine Prod.ext rfl (funext fun k => ?_)
    by_cases h : k = j <;> simp [h]
  right_inv q := by
    refine Prod.ext (Prod.ext rfl (by simp)) (funext fun ⟨k, hk⟩ => by simp [hk])

private theorem reindex_mul_self {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (A B : Matrix α α ℂ) :
    Matrix.reindex e e A * Matrix.reindex e e B = Matrix.reindex e e (A * B) := by
  ext x y
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply]
  exact Equiv.sum_comp e.symm (fun k => A (e.symm x) k * B k (e.symm y))

private theorem reindex_conjTranspose_self {α β : Type*}
    (e : α ≃ β) (A : Matrix α α ℂ) :
    (Matrix.reindex e e A)ᴴ = Matrix.reindex e e Aᴴ := by
  ext x y; rfl

private theorem reindex_sub {α β : Type*} (e : α ≃ β) (A B : Matrix α α ℂ) :
    Matrix.reindex e e (A - B) = Matrix.reindex e e A - Matrix.reindex e e B := by
  ext x y; rfl

/-- Embed a single-ancilla operator `M` on `ι × Bool` onto `ι × (Fin n → Bool)` at ancilla
coordinate `j`, acting as the identity on all ancilla coordinates `k ≠ j`. -/
noncomputable def liftAncOp {ι : Type*} {n : ℕ} (j : Fin n)
    (M : Matrix (ι × Bool) (ι × Bool) ℂ) :
    Matrix (ι × (Fin n → Bool)) (ι × (Fin n → Bool)) ℂ :=
  fun p q => if (∀ k, k ≠ j → p.2 k = q.2 k) then M (p.1, p.2 j) (q.1, q.2 j) else 0

/-- Matrix entry evaluation of `liftAncOp j M`. -/
theorem liftAncOp_apply {ι : Type*} {n : ℕ} (j : Fin n)
    (M : Matrix (ι × Bool) (ι × Bool) ℂ) (p q : ι × (Fin n → Bool)) :
    liftAncOp j M p q =
      if (∀ k, k ≠ j → p.2 k = q.2 k) then M (p.1, p.2 j) (q.1, q.2 j) else 0 := by
  rfl

private theorem liftAncOp_eq_reindex {ι : Type*} {n : ℕ} (j : Fin n)
    (M : Matrix (ι × Bool) (ι × Bool) ℂ) :
    liftAncOp j M = Matrix.reindex (splitAncEquiv j).symm (splitAncEquiv j).symm
      (M ⊗ₖ (1 : Matrix ({k : Fin n // k ≠ j} → Bool) ({k : Fin n // k ≠ j} → Bool) ℂ)) := by
  ext ⟨a, x⟩ ⟨b, y⟩
  simp only [liftAncOp, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
    splitAncEquiv, Equiv.coe_fn_mk, kroneckerMap_apply, Matrix.one_apply, funext_iff,
    Subtype.forall]
  split_ifs <;> simp

private theorem liftAncOp_conjTranspose {ι : Type*} {n : ℕ} (j : Fin n)
    (M : Matrix (ι × Bool) (ι × Bool) ℂ) :
    (liftAncOp j M)ᴴ = liftAncOp j Mᴴ := by
  ext ⟨a, x⟩ ⟨b, y⟩
  simp only [liftAncOp, conjTranspose_apply]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (fun k hk => (h1 k hk).symm) h2
  · exact absurd (fun k hk => (h2 k hk).symm) h1
  · simp

private theorem liftAncOp_mul {ι : Type*} {n : ℕ} [Fintype ι] (j : Fin n)
    (M N : Matrix (ι × Bool) (ι × Bool) ℂ) :
    liftAncOp j M * liftAncOp j N = liftAncOp j (M * N) := by
  classical
  rw [liftAncOp_eq_reindex, liftAncOp_eq_reindex, liftAncOp_eq_reindex,
    reindex_mul_self, ← mul_kronecker_mul, Matrix.mul_one]

private theorem liftAncOp_one {ι : Type*} {n : ℕ} [DecidableEq ι] (j : Fin n) :
    liftAncOp j (1 : Matrix (ι × Bool) (ι × Bool) ℂ) = 1 := by
  ext ⟨a, x⟩ ⟨b, y⟩
  simp only [liftAncOp, Matrix.one_apply, Prod.mk.injEq]
  by_cases h1 : ∀ k, k ≠ j → x k = y k
  · by_cases h2 : a = b ∧ x j = y j
    · have hxy : x = y := funext fun k => if hk : k = j then hk ▸ h2.2 else h1 k hk
      simp [h2.1, hxy]
    · have hne : ¬ (a = b ∧ x = y) := fun ⟨ha, hx⟩ => h2 ⟨ha, congrFun hx j⟩
      simp [h2, hne]
  · have hne : ¬ (a = b ∧ x = y) := fun ⟨_, hx⟩ => h1 fun k _ => congrFun hx k
    simp [h1, hne]

private theorem liftAncOp_kronecker {ι : Type*} {n : ℕ} (j : Fin n)
    (A : Matrix ι ι ℂ) (B : Matrix Bool Bool ℂ) :
    liftAncOp j (A ⊗ₖ B) = A ⊗ₖ qubitOp n j B := by
  classical
  ext ⟨a, x⟩ ⟨b, y⟩
  simp only [liftAncOp, kroneckerMap_apply, qubitOp_apply]
  split_ifs <;> simp

private theorem liftAncOp_comm_ne {ι : Type*} {n : ℕ} [Fintype ι] [DecidableEq ι]
    {i j : Fin n} (hij : i ≠ j) (M : Matrix (ι × Bool) (ι × Bool) ℂ) (P : Matrix Bool Bool ℂ) :
    liftAncOp i M * ((1 : Matrix ι ι ℂ) ⊗ₖ qubitOp n j P) =
      ((1 : Matrix ι ι ℂ) ⊗ₖ qubitOp n j P) * liftAncOp i M := by
  ext ⟨a, x⟩ ⟨b, y⟩
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
  have hL : ∑ r : ι, ∑ z : Fin n → Bool,
      liftAncOp i M (a, x) (r, z) * ((1 : Matrix ι ι ℂ) ⊗ₖ qubitOp n j P) (r, z) (b, y) =
      if (∀ k, k ≠ i → k ≠ j → x k = y k) then M (a, x i) (b, y i) * P (x j) (y j) else 0 := by
    rw [Finset.sum_eq_single b]
    · let z₀ : Fin n → Bool := Function.update x i (y i)
      rw [Finset.sum_eq_single z₀]
      · have h1 : ∀ k, k ≠ i → x k = z₀ k := fun k hk => (Function.update_of_ne hk _ _).symm
        have hz0i : z₀ i = y i := Function.update_self i (y i) x
        have hz0j : z₀ j = x j := Function.update_of_ne hij.symm _ _
        have hiff : (∀ k, k ≠ j → z₀ k = y k) ↔ (∀ k, k ≠ i → k ≠ j → x k = y k) :=
          ⟨fun h k hki hkj => (h1 k hki).trans (h k hkj),
           fun h k hkj => if hki : k = i then hki ▸ hz0i else (h1 k hki).symm.trans (h k hki hkj)⟩
        simp only [liftAncOp, kroneckerMap_apply, Matrix.one_apply_eq, one_mul, qubitOp_apply,
          hz0i, hz0j, hiff]
        split_ifs <;> simp
      · intro z _ hz
        by_cases h1 : ∀ k, k ≠ i → x k = z k
        · by_cases h2 : ∀ k, k ≠ j → z k = y k
          · refine absurd (funext fun k => ?_) hz
            by_cases hki : k = i
            · rw [hki]; exact (h2 i hij).trans (Function.update_self i (y i) x).symm
            · exact (h1 k hki).symm.trans (Function.update_of_ne hki (y i) x).symm
          · simp [kroneckerMap_apply, qubitOp_apply, h2]
        · simp [liftAncOp, h1]
      · intro hn; exact absurd (Finset.mem_univ z₀) hn
    · intro r _ hr
      exact Finset.sum_eq_zero fun z _ => by simp [kroneckerMap_apply, Matrix.one_apply_ne hr]
    · intro hn; exact absurd (Finset.mem_univ b) hn
  have hR : ∑ r : ι, ∑ z : Fin n → Bool,
      ((1 : Matrix ι ι ℂ) ⊗ₖ qubitOp n j P) (a, x) (r, z) * liftAncOp i M (r, z) (b, y) =
      if (∀ k, k ≠ i → k ≠ j → x k = y k) then P (x j) (y j) * M (a, x i) (b, y i) else 0 := by
    rw [Finset.sum_eq_single a]
    · let z₁ : Fin n → Bool := Function.update x j (y j)
      rw [Finset.sum_eq_single z₁]
      · have h1 : ∀ k, k ≠ j → x k = z₁ k := fun k hk => (Function.update_of_ne hk _ _).symm
        have hz1j : z₁ j = y j := Function.update_self j (y j) x
        have hz1i : z₁ i = x i := Function.update_of_ne hij _ _
        have hiff : (∀ k, k ≠ i → z₁ k = y k) ↔ (∀ k, k ≠ i → k ≠ j → x k = y k) :=
          ⟨fun h k hki hkj => (h1 k hkj).trans (h k hki),
           fun h k hki => if hkj : k = j then hkj ▸ hz1j else (h1 k hkj).symm.trans (h k hki hkj)⟩
        simp only [liftAncOp, kroneckerMap_apply, Matrix.one_apply_eq, one_mul, qubitOp_apply,
          hz1j, hz1i, hiff]
        split_ifs <;> simp
      · intro z _ hz
        by_cases h1 : ∀ k, k ≠ j → x k = z k
        · by_cases h2 : ∀ k, k ≠ i → z k = y k
          · refine absurd (funext fun k => ?_) hz
            by_cases hkj : k = j
            · rw [hkj]; exact (h2 j hij.symm).trans (Function.update_self j (y j) x).symm
            · exact (h1 k hkj).symm.trans (Function.update_of_ne hkj (y j) x).symm
          · simp [liftAncOp, h2]
        · simp [kroneckerMap_apply, qubitOp_apply, h1]
      · intro hn; exact absurd (Finset.mem_univ z₁) hn
    · intro r _ hr
      exact Finset.sum_eq_zero fun z _ => by
        simp [kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hr)]
    · intro hn; exact absurd (Finset.mem_univ a) hn
  rw [hL, hR]; split_ifs <;> simp [mul_comm]

/-- The `n`-qubit ancilla-extended state
`|ψ'⟩ = |ψ⟩_{AB} ⊗ |ψ_θ⟩^{⊗ n}_{A'} ⊗ |ψ_θ⟩^{⊗ n}_{B'} ⊗ |00⟩^{⊗ n}_{A''B''}`
from `main.tex:727`, on `((ιA × A'') × A') × ((ιB × B'') × B')`. -/
noncomputable def psiAncillaExtendedState (n : ℕ) (θ : ℝ) {ιA ιB : Type*}
    (ψ : EuclideanSpace ℂ (ιA × ιB)) :
    EuclideanSpace ℂ
      (((ιA × (Fin n → Bool)) × (Fin n → Bool × Bool)) ×
       ((ιB × (Fin n → Bool)) × (Fin n → Bool × Bool))) :=
  WithLp.toLp 2 fun p =>
    ψ.ofLp (p.1.1.1, p.2.1.1) * (ancillaState n θ).ofLp p.1.2 * (ancillaState n θ).ofLp p.2.2 *
      (if p.1.1.2 = (fun _ => false) ∧ p.2.1.2 = (fun _ => false) then 1 else 0)

/-- Coordinate evaluation of `psiAncillaExtendedState`. -/
theorem psiAncillaExtendedState_apply (n : ℕ) (θ : ℝ) {ιA ιB : Type*}
    (ψ : EuclideanSpace ℂ (ιA × ιB))
    (p : ((ιA × (Fin n → Bool)) × (Fin n → Bool × Bool)) ×
      ((ιB × (Fin n → Bool)) × (Fin n → Bool × Bool))) :
    (psiAncillaExtendedState n θ ψ).ofLp p =
      ψ.ofLp (p.1.1.1, p.2.1.1) * (ancillaState n θ).ofLp p.1.2 *
        (ancillaState n θ).ofLp p.2.2 *
        (if p.1.1.2 = (fun _ => false) ∧ p.2.1.2 = (fun _ => false) then 1 else 0) := by
  rfl

/-- SWAP reflection between Alice's `i`-th ancilla qubit `A''_i` and the first qubit of `A'_i`. -/
def psiSwapAnc1 (n : ℕ) (ιA : Type*) [DecidableEq ιA] (i : Fin n) :
    Matrix ((ιA × (Fin n → Bool)) × (Fin n → Bool × Bool))
      ((ιA × (Fin n → Bool)) × (Fin n → Bool × Bool)) ℂ :=
  fun p q =>
    if p.1.1 = q.1.1 ∧ (∀ k, k ≠ i → p.1.2 k = q.1.2 k) ∧
      (∀ k, k ≠ i → p.2 k = q.2 k) ∧
      p.1.2 i = (q.2 i).1 ∧ (p.2 i).1 = q.1.2 i ∧ (p.2 i).2 = (q.2 i).2
    then 1 else 0

/-- Matrix entry evaluation of `psiSwapAnc1`. -/
theorem psiSwapAnc1_apply (n : ℕ) (ιA : Type*) [DecidableEq ιA] (i : Fin n)
    (p q : (ιA × (Fin n → Bool)) × (Fin n → Bool × Bool)) :
    psiSwapAnc1 n ιA i p q =
      if p.1.1 = q.1.1 ∧ (∀ k, k ≠ i → p.1.2 k = q.1.2 k) ∧
        (∀ k, k ≠ i → p.2 k = q.2 k) ∧
        p.1.2 i = (q.2 i).1 ∧ (p.2 i).1 = q.1.2 i ∧ (p.2 i).2 = (q.2 i).2
      then 1 else 0 := by
  rfl

/-- SWAP reflection between Bob's `i`-th ancilla qubit `B''_i` and the second qubit of `A'_i`. -/
def psiSwapAnc2 (n : ℕ) (ιA ιB : Type*) [DecidableEq ιA] [DecidableEq ιB] (i : Fin n) :
    Matrix (((ιA × (Fin n → Bool)) × (Fin n → Bool × Bool)) ×
        ((ιB × (Fin n → Bool)) × (Fin n → Bool × Bool)))
      (((ιA × (Fin n → Bool)) × (Fin n → Bool × Bool)) ×
        ((ιB × (Fin n → Bool)) × (Fin n → Bool × Bool))) ℂ :=
  fun p q =>
    if p.1.1.1 = q.1.1.1 ∧ p.1.1.2 = q.1.1.2 ∧
      (∀ k, k ≠ i → p.1.2 k = q.1.2 k) ∧
      (p.1.2 i).1 = (q.1.2 i).1 ∧ (p.1.2 i).2 = q.2.1.2 i ∧
      p.2.1.1 = q.2.1.1 ∧ (∀ k, k ≠ i → p.2.1.2 k = q.2.1.2 k) ∧
      p.2.1.2 i = (q.1.2 i).2 ∧ p.2.2 = q.2.2
    then 1 else 0

/-- Matrix entry evaluation of `psiSwapAnc2`. -/
theorem psiSwapAnc2_apply (n : ℕ) (ιA ιB : Type*) [DecidableEq ιA] [DecidableEq ιB] (i : Fin n)
    (p q : ((ιA × (Fin n → Bool)) × (Fin n → Bool × Bool)) ×
      ((ιB × (Fin n → Bool)) × (Fin n → Bool × Bool))) :
    psiSwapAnc2 n ιA ιB i p q =
      if p.1.1.1 = q.1.1.1 ∧ p.1.1.2 = q.1.1.2 ∧
        (∀ k, k ≠ i → p.1.2 k = q.1.2 k) ∧
        (p.1.2 i).1 = (q.1.2 i).1 ∧ (p.1.2 i).2 = q.2.1.2 i ∧
        p.2.1.1 = q.2.1.1 ∧ (∀ k, k ≠ i → p.2.1.2 k = q.2.1.2 k) ∧
        p.2.1.2 i = (q.1.2 i).2 ∧ p.2.2 = q.2.2
      then 1 else 0 := by
  rfl

private def eSplit1 {n : ℕ} (ιA ιB : Type*) (j : Fin n) :
    (((ιA × (Fin n → Bool)) × (Fin n → Bool × Bool)) ×
      ((ιB × (Fin n → Bool)) × (Fin n → Bool × Bool))) ≃
    ((ιA × Bool) × (ιB × Bool)) ×
      (({k : Fin n // k ≠ j} → Bool) × ({k : Fin n // k ≠ j} → Bool) ×
        (Fin n → Bool × Bool) × (Fin n → Bool × Bool)) where
  toFun p := (((p.1.1.1, p.1.1.2 j), (p.2.1.1, p.2.1.2 j)),
    (fun k => p.1.1.2 k.1, fun k => p.2.1.2 k.1, p.1.2, p.2.2))
  invFun q := (((q.1.1.1, fun k => if h : k = j then q.1.1.2 else q.2.1 ⟨k, h⟩), q.2.2.2.1),
    ((q.1.2.1, fun k => if h : k = j then q.1.2.2 else q.2.2.1 ⟨k, h⟩), q.2.2.2.2))
  left_inv p := by
    refine Prod.ext (Prod.ext (Prod.ext rfl (funext fun k => ?_)) rfl)
      (Prod.ext (Prod.ext rfl (funext fun k => ?_)) rfl) <;> (by_cases h : k = j <;> simp [h])
  right_inv q := by
    refine Prod.ext (Prod.ext (Prod.ext rfl (by simp)) (Prod.ext rfl (by simp)))
      (Prod.ext (funext fun ⟨k, hk⟩ => by simp [hk])
        (Prod.ext (funext fun ⟨k, hk⟩ => by simp [hk]) rfl))

private def eSplit2 {n : ℕ} (ιA ιB : Type*) (i : Fin n) :
    (((ιA × (Fin n → Bool)) × (Fin n → Bool × Bool)) ×
      ((ιB × (Fin n → Bool)) × (Fin n → Bool × Bool))) ≃
    (((ιA × Bool) × (Bool × Bool)) × (ιB × Bool)) ×
      (({k : Fin n // k ≠ i} → Bool) × ({k : Fin n // k ≠ i} → Bool × Bool) ×
        ({k : Fin n // k ≠ i} → Bool) × (Fin n → Bool × Bool)) where
  toFun p := ((((p.1.1.1, p.1.1.2 i), p.1.2 i), (p.2.1.1, p.2.1.2 i)),
    (fun k => p.1.1.2 k.1, fun k => p.1.2 k.1, fun k => p.2.1.2 k.1, p.2.2))
  invFun q := (((q.1.1.1.1, fun k => if h : k = i then q.1.1.1.2 else q.2.1 ⟨k, h⟩),
      fun k => if h : k = i then q.1.1.2 else q.2.2.1 ⟨k, h⟩),
    ((q.1.2.1, fun k => if h : k = i then q.1.2.2 else q.2.2.2.1 ⟨k, h⟩), q.2.2.2.2))
  left_inv p := by
    refine Prod.ext (Prod.ext (Prod.ext rfl (funext fun k => ?_)) (funext fun k => ?_))
      (Prod.ext (Prod.ext rfl (funext fun k => ?_)) rfl) <;> (by_cases h : k = i <;> simp [h])
  right_inv q := by
    refine Prod.ext (Prod.ext (Prod.ext (Prod.ext rfl (by simp)) (by simp))
      (Prod.ext rfl (by simp)))
      (Prod.ext (funext fun ⟨k, hk⟩ => by simp [hk])
        (Prod.ext (funext fun ⟨k, hk⟩ => by simp [hk])
          (Prod.ext (funext fun ⟨k, hk⟩ => by simp [hk]) rfl)))

private theorem norm_reindex_kronecker_sub {α₁ α₂ β : Type*}
    [Fintype α₁] [Fintype α₂] [DecidableEq α₂] [Fintype β]
    (e : β ≃ α₁ × α₂) (M N : Matrix α₁ α₁ ℂ) (u : EuclideanSpace ℂ α₁)
    (spec : EuclideanSpace ℂ α₂) (hspec : ‖spec‖ = 1) :
    ‖applyOp (Matrix.reindex e.symm e.symm (M ⊗ₖ (1 : Matrix α₂ α₂ ℂ)))
        (reindexVec e.symm (tensorVec u spec)) -
      applyOp (Matrix.reindex e.symm e.symm (N ⊗ₖ (1 : Matrix α₂ α₂ ℂ)))
        (reindexVec e.symm (tensorVec u spec))‖ =
      ‖applyOp M u - applyOp N u‖ := by
  rw [applyOp_reindex, applyOp_reindex, ← reindexVec_sub, norm_reindexVec,
    applyOp_kronecker_tensorVec, applyOp_kronecker_tensorVec, applyOp_one,
    ← tensorVec_sub_left, norm_tensorVec, hspec, mul_one]

private theorem fun_eq_iff_at {n : ℕ} {α : Type*} (i : Fin n) (f g : Fin n → α) :
    f = g ↔ f i = g i ∧ (fun k : {k : Fin n // k ≠ i} => f k.1) = (fun k => g k.1) := by
  simp only [funext_iff, Subtype.forall]
  exact ⟨fun h => ⟨h i, fun k _ => h k⟩,
    fun ⟨hi, hne⟩ k => if hk : k = i then hk ▸ hi else hne k hk⟩

private theorem ite_mul_ite (P Q : Prop) [Decidable P] [Decidable Q] (a b : ℂ) :
    (if P then a else 0) * (if Q then b else 0) = if P ∧ Q then a * b else 0 := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]

private theorem mul_ite_one (Q : Prop) [Decidable Q] (a : ℂ) :
    a * (if Q then (1 : ℂ) else 0) = if Q then a else 0 := by
  by_cases hQ : Q <;> simp [hQ]

private theorem ite_one_mul (P : Prop) [Decidable P] (a : ℂ) :
    (if P then (1 : ℂ) else 0) * a = if P then a else 0 := by
  by_cases hP : P <;> simp [hP]

private theorem ite_iff_ite {P Q : Prop} {_ : Decidable P} {_ : Decidable Q} {a : ℂ}
    (h : P ↔ Q) : (if P then a else 0) = (if Q then a else 0) := by
  by_cases hp : P
  · simp [hp, h.mp hp]
  · simp [hp, mt h.mpr hp]

private theorem forall_fin_eq_iff {n : ℕ} {α : Type*} (i : Fin n) (f g : Fin n → α) :
    (∀ k, f k = g k) ↔ f i = g i ∧ ∀ k, k ≠ i → f k = g k :=
  ⟨fun h => ⟨h i, fun k _ => h k⟩, fun ⟨hi, hk⟩ k => if h : k = i then h ▸ hi else hk k h⟩

private def swapAnc1 (ιA : Type*) [DecidableEq ιA] :
    Matrix ((ιA × Bool) × (Bool × Bool)) ((ιA × Bool) × (Bool × Bool)) ℂ :=
  fun p q => if p.1.1 = q.1.1 ∧ p.1.2 = q.2.1 ∧ p.2.1 = q.1.2 ∧ p.2.2 = q.2.2 then 1 else 0

private def swapAnc2 (ιA ιB : Type*) [DecidableEq ιA] [DecidableEq ιB] :
    Matrix (((ιA × Bool) × (Bool × Bool)) × (ιB × Bool))
      (((ιA × Bool) × (Bool × Bool)) × (ιB × Bool)) ℂ :=
  fun p q => if p.1.1 = q.1.1 ∧ p.1.2.1 = q.1.2.1 ∧ p.1.2.2 = q.2.2 ∧
    p.2.1 = q.2.1 ∧ p.2.2 = q.1.2.2 then 1 else 0

/-- **Repaired Lemma A.4** (Appendix A.1, `main.tex:770–801`):
Using the reversed gate order `U_rev = (CTL-X) H (CTL-Z) H` (`psiSwapU`), on the `n`-qubit
ancilla-extended state `|ψ'⟩ = |ψ⟩ ⊗ |ψ_θ⟩^{⊗ n}_{A'} ⊗ |ψ_θ⟩^{⊗ n}_{B'} ⊗ |00⟩^{⊗ n}_{A''B''}`
satisfying Eqs. (6)–(10):
1. Eq. (12) (`main.tex:774–776`):
   `(U_j)_{AA''_j} ⊗ (U_j)_{BB''_j} |ψ'⟩` is within `ε` of
   `|ψ_θ⟩_{A''_j B''_j} ⊗ |junk⟩_{AB} ⊗ |00⟩_{A''_{-j}B''_{-j}} ⊗ |ψ_θ⟩^{⊗ n}_{A'} ⊗`
   `|ψ_θ⟩^{⊗ n}_{B'}` for every `j ∈ [n]`;
2. Eq. (13) (`main.tex:793`): `‖(S_i - S'_i) |ψ'⟩‖ ≤ 2 ε` for every `i ∈ [n]`;
3. Eq. (14) (`main.tex:798`): for all `i ≠ j` and `P ∈ {X, Z}`,
   `‖[S_i, (P'_j)_{AA''} ⊗ I_{A'}] |ψ'⟩‖ ≤ 10 ε`. -/
theorem psi_swap_lemma (θ : ℝ) {n : ℕ} {ιA ιB : Type*}
    [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
    {ψ : EuclideanSpace ℂ (ιA × ιB)} (hψ : ‖ψ‖ = 1)
    (X_A Z_A : Fin n → Matrix ιA ιA ℂ) (X_B Z_B : Fin n → Matrix ιB ιB ℂ)
    (hXA : ∀ j, IsReflection (X_A j)) (hZA : ∀ j, IsReflection (Z_A j))
    (hXB : ∀ j, IsReflection (X_B j)) (hZB : ∀ j, IsReflection (Z_B j))
    (hantiA : ∀ j, anticommutator (X_A j) (Z_A j) = 0)
    (hantiB : ∀ j, anticommutator (X_B j) (Z_B j) = 0)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hcommA_XX : ∀ i j, i ≠ j →
      ‖applyOp (commutator (X_A i) (X_A j) ⊗ₖ (1 : Matrix ιB ιB ℂ)) ψ‖ ≤ ε)
    (hcommA_XZ : ∀ i j, i ≠ j →
      ‖applyOp (commutator (X_A i) (Z_A j) ⊗ₖ (1 : Matrix ιB ιB ℂ)) ψ‖ ≤ ε)
    (hcommA_ZX : ∀ i j, i ≠ j →
      ‖applyOp (commutator (Z_A i) (X_A j) ⊗ₖ (1 : Matrix ιB ιB ℂ)) ψ‖ ≤ ε)
    (hcommA_ZZ : ∀ i j, i ≠ j →
      ‖applyOp (commutator (Z_A i) (Z_A j) ⊗ₖ (1 : Matrix ιB ιB ℂ)) ψ‖ ≤ ε)
    (hstabZ : ∀ j, ‖applyOp (Z_A j ⊗ₖ Z_B j) ψ - ψ‖ ≤ ε)
    (hstabX : ∀ j, ‖applyOp ((Real.sin θ : ℂ) • (X_A j ⊗ₖ (1 + Z_B j)) -
      (Real.cos θ : ℂ) • ((1 - Z_A j) ⊗ₖ X_B j)) ψ‖ ≤ ε) :
    let ψ' := psiAncillaExtendedState n θ ψ
    let U_A (j : Fin n) := liftAncOp j (psiSwapU (X_A j) (Z_A j))
    let U_B (j : Fin n) := liftAncOp j (psiSwapU (X_B j) (Z_B j))
    let S (i : Fin n) :=
      ((U_A i)ᴴ ⊗ₖ (1 : Matrix (Fin n → Bool × Bool) (Fin n → Bool × Bool) ℂ)) *
        psiSwapAnc1 n ιA i * (U_A i ⊗ₖ 1)
    let S' (i : Fin n) :=
      ((1 : Matrix ((ιA × (Fin n → Bool)) × (Fin n → Bool × Bool))
          ((ιA × (Fin n → Bool)) × (Fin n → Bool × Bool)) ℂ) ⊗ₖ
        ((U_B i)ᴴ ⊗ₖ (1 : Matrix (Fin n → Bool × Bool) (Fin n → Bool × Bool) ℂ))) *
        psiSwapAnc2 n ιA ιB i * (1 ⊗ₖ (U_B i ⊗ₖ 1))
    let X'_A (j : Fin n) :=
      (U_A j)ᴴ * ((1 : Matrix ιA ιA ℂ) ⊗ₖ qubitOp n j pauliX) * U_A j
    let Z'_A (j : Fin n) :=
      (U_A j)ᴴ * ((1 : Matrix ιA ιA ℂ) ⊗ₖ qubitOp n j pauliZ) * U_A j
    (∀ j : Fin n, ∃ junk : EuclideanSpace ℂ (ιA × ιB), ‖junk‖ = 1 ∧
      ‖applyOp ((U_A j ⊗ₖ (1 : Matrix (Fin n → Bool × Bool) (Fin n → Bool × Bool) ℂ)) ⊗ₖ
          (U_B j ⊗ₖ (1 : Matrix (Fin n → Bool × Bool) (Fin n → Bool × Bool) ℂ))) ψ' -
        WithLp.toLp 2 (fun p =>
          junk.ofLp (p.1.1.1, p.2.1.1) * (psiTheta θ).ofLp (p.1.1.2 j, p.2.1.2 j) *
            (ancillaState n θ).ofLp p.1.2 * (ancillaState n θ).ofLp p.2.2 *
            (if ∀ k, k ≠ j → p.1.1.2 k = false ∧ p.2.1.2 k = false then 1 else 0))‖ ≤ ε) ∧
    (∀ i : Fin n,
      ‖applyOp (S i ⊗ₖ (1 : Matrix ((ιB × (Fin n → Bool)) × (Fin n → Bool × Bool))
          ((ιB × (Fin n → Bool)) × (Fin n → Bool × Bool)) ℂ)) ψ' -
        applyOp (S' i) ψ'‖ ≤ 2 * ε) ∧
    (∀ i j : Fin n, i ≠ j →
      ‖applyOp (commutator (S i) (X'_A j ⊗ₖ
          (1 : Matrix (Fin n → Bool × Bool) (Fin n → Bool × Bool) ℂ)) ⊗ₖ
          (1 : Matrix ((ιB × (Fin n → Bool)) × (Fin n → Bool × Bool))
            ((ιB × (Fin n → Bool)) × (Fin n → Bool × Bool)) ℂ)) ψ'‖ ≤ 10 * ε ∧
      ‖applyOp (commutator (S i) (Z'_A j ⊗ₖ
          (1 : Matrix (Fin n → Bool × Bool) (Fin n → Bool × Bool) ℂ)) ⊗ₖ
          (1 : Matrix ((ιB × (Fin n → Bool)) × (Fin n → Bool × Bool))
            ((ιB × (Fin n → Bool)) × (Fin n → Bool × Bool)) ℂ)) ψ'‖ ≤ 10 * ε) := by
  classical
  dsimp only
  let ψ' := psiAncillaExtendedState n θ ψ
  let U_A (j : Fin n) := liftAncOp j (psiSwapU (X_A j) (Z_A j))
  let U_B (j : Fin n) := liftAncOp j (psiSwapU (X_B j) (Z_B j))
  let S (i : Fin n) :=
    ((U_A i)ᴴ ⊗ₖ (1 : Matrix (Fin n → Bool × Bool) (Fin n → Bool × Bool) ℂ)) *
      psiSwapAnc1 n ιA i * (U_A i ⊗ₖ 1)
  let S' (i : Fin n) :=
    ((1 : Matrix ((ιA × (Fin n → Bool)) × (Fin n → Bool × Bool))
        ((ιA × (Fin n → Bool)) × (Fin n → Bool × Bool)) ℂ) ⊗ₖ
      ((U_B i)ᴴ ⊗ₖ (1 : Matrix (Fin n → Bool × Bool) (Fin n → Bool × Bool) ℂ))) *
      psiSwapAnc2 n ιA ιB i * (1 ⊗ₖ (U_B i ⊗ₖ 1))
  let X'_A (j : Fin n) := (U_A j)ᴴ * ((1 : Matrix ιA ιA ℂ) ⊗ₖ qubitOp n j pauliX) * U_A j
  let Z'_A (j : Fin n) := (U_A j)ᴴ * ((1 : Matrix ιA ιA ℂ) ⊗ₖ qubitOp n j pauliZ) * U_A j
  let ψ_00 : EuclideanSpace ℂ ((ιA × Bool) × (ιB × Bool)) :=
    WithLp.toLp 2 fun p => if p.1.2 = false ∧ p.2.2 = false then ψ.ofLp (p.1.1, p.2.1) else 0
  let spec1 (j : Fin n) : EuclideanSpace ℂ
      (({k : Fin n // k ≠ j} → Bool) × ({k : Fin n // k ≠ j} → Bool) ×
        (Fin n → Bool × Bool) × (Fin n → Bool × Bool)) :=
    WithLp.toLp 2 fun r =>
      (if r.1 = (fun _ => false) ∧ r.2.1 = (fun _ => false) then 1 else 0) *
        (ancillaState n θ).ofLp r.2.2.1 * (ancillaState n θ).ofLp r.2.2.2
  have hspec1 (j : Fin n) : ‖spec1 j‖ = 1 := by
    have hsq : ‖spec1 j‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]; simp_rw [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single (fun _ => false)]
      · rw [Finset.sum_eq_single (fun _ => false)]
        · simp only [spec1, ↓reduceIte, and_self, one_mul, norm_mul, mul_pow,
            ← Finset.mul_sum, ← EuclideanSpace.norm_sq_eq, norm_ancillaState, one_pow, mul_one]
        · intro b _ hb; exact Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun d _ => by
            simp [spec1, hb]
        · intro hn; exact absurd (Finset.mem_univ _) hn
      · intro a _ ha; exact Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ =>
          Finset.sum_eq_zero fun d _ => by simp [spec1, ha]
      · intro hn; exact absurd (Finset.mem_univ _) hn
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hsq)
  have hψ'_split1 (j : Fin n) :
      ψ' = reindexVec (eSplit1 ιA ιB j).symm (tensorVec ψ_00 (spec1 j)) := by
    ext p
    have hiff : (p.1.1.2 = (fun _ => false) ∧ p.2.1.2 = (fun _ => false)) ↔
        (p.1.1.2 j = false ∧ p.2.1.2 j = false) ∧
        ((fun k : {k : Fin n // k ≠ j} => p.1.1.2 k.1) = (fun _ => false) ∧
         (fun k : {k : Fin n // k ≠ j} => p.2.1.2 k.1) = (fun _ => false)) := by
      rw [fun_eq_iff_at j p.1.1.2, fun_eq_iff_at j p.2.1.2]; tauto
    simp only [ψ', psiAncillaExtendedState, reindexVec_apply, tensorVec_apply, Equiv.symm_symm,
      eSplit1, Equiv.coe_fn_mk, ψ_00, spec1, hiff]
    by_cases hA : p.1.1.2 j = false ∧ p.2.1.2 j = false
    · by_cases hB : (fun k : {k : Fin n // k ≠ j} => p.1.1.2 k.1) = (fun _ => false) ∧
          (fun k : {k : Fin n // k ≠ j} => p.2.1.2 k.1) = (fun _ => false)
      · simp [hA, hB]; ring
      · simp [hA, hB]
    · simp [hA]
  have hcore (j : Fin n) := psi_swap_single_qubit_lemma θ hψ (X_A j) (Z_A j) (X_B j) (Z_B j)
    (hXA j) (hZA j) (hXB j) (hZB j) (hantiA j) (hantiB j) hε (hstabZ j) (hstabX j)
  have hpart1 : ∀ j : Fin n, ∃ junk : EuclideanSpace ℂ (ιA × ιB), ‖junk‖ = 1 ∧
      ‖applyOp ((U_A j ⊗ₖ (1 : Matrix (Fin n → Bool × Bool) (Fin n → Bool × Bool) ℂ)) ⊗ₖ
          (U_B j ⊗ₖ (1 : Matrix (Fin n → Bool × Bool) (Fin n → Bool × Bool) ℂ))) ψ' -
        WithLp.toLp 2 (fun p =>
          junk.ofLp (p.1.1.1, p.2.1.1) * (psiTheta θ).ofLp (p.1.1.2 j, p.2.1.2 j) *
            (ancillaState n θ).ofLp p.1.2 * (ancillaState n θ).ofLp p.2.2 *
            (if ∀ k, k ≠ j → p.1.1.2 k = false ∧ p.2.1.2 k = false then 1 else 0))‖ ≤ ε := by
    intro j
    obtain ⟨junk, hjunk_norm, hjunk_close⟩ := (hcore j).1
    refine ⟨junk, hjunk_norm, ?_⟩
    have hU_e : (U_A j ⊗ₖ (1 : Matrix (Fin n → Bool × Bool) (Fin n → Bool × Bool) ℂ)) ⊗ₖ
        (U_B j ⊗ₖ (1 : Matrix (Fin n → Bool × Bool) (Fin n → Bool × Bool) ℂ)) =
        Matrix.reindex (eSplit1 ιA ιB j).symm (eSplit1 ιA ιB j).symm
          ((psiSwapU (X_A j) (Z_A j) ⊗ₖ psiSwapU (X_B j) (Z_B j)) ⊗ₖ 1) := by
      ext p q
      simp only [U_A, U_B, liftAncOp, Matrix.reindex_apply, Matrix.submatrix_apply,
        Equiv.symm_symm, eSplit1, Equiv.coe_fn_mk, kroneckerMap_apply, Matrix.one_apply,
        ite_mul_ite, mul_one]
      rw [mul_ite_one]
      apply ite_iff_ite
      simp only [Prod.ext_iff, funext_iff, Subtype.forall]; tauto
    let w := reindexVec (Equiv.prodProdProdComm ιA ιB Bool Bool) (tensorVec junk (psiTheta θ))
    have htarg : WithLp.toLp 2 (fun p =>
        junk.ofLp (p.1.1.1, p.2.1.1) * (psiTheta θ).ofLp (p.1.1.2 j, p.2.1.2 j) *
          (ancillaState n θ).ofLp p.1.2 * (ancillaState n θ).ofLp p.2.2 *
          (if ∀ k, k ≠ j → p.1.1.2 k = false ∧ p.2.1.2 k = false then 1 else 0)) =
        applyOp (Matrix.reindex (eSplit1 ιA ιB j).symm (eSplit1 ιA ιB j).symm (1 ⊗ₖ 1))
          (reindexVec (eSplit1 ιA ιB j).symm (tensorVec w (spec1 j))) := by
      rw [one_kronecker_one, applyOp_reindex, applyOp_one]
      ext p
      simp only [reindexVec_apply, Equiv.symm_symm, eSplit1, Equiv.coe_fn_mk, tensorVec_apply,
        w, Equiv.prodProdProdComm_symm, Equiv.prodProdProdComm_apply, spec1, forall_and,
        funext_iff, Subtype.forall]
      ring
    rw [hψ'_split1 j, hU_e, htarg, applyOp_reindex, applyOp_reindex,
      applyOp_kronecker_tensorVec, applyOp_kronecker_tensorVec, applyOp_one, applyOp_one,
      ← reindexVec_sub, norm_reindexVec, ← tensorVec_sub_left, norm_tensorVec, hspec1 j, mul_one]
    exact hjunk_close
  let spec2 (i : Fin n) : EuclideanSpace ℂ
      (({k : Fin n // k ≠ i} → Bool) × ({k : Fin n // k ≠ i} → Bool × Bool) ×
        ({k : Fin n // k ≠ i} → Bool) × (Fin n → Bool × Bool)) :=
    WithLp.toLp 2 fun r =>
      (if r.1 = (fun _ => false) ∧ r.2.2.1 = (fun _ => false) then 1 else 0) *
        (∏ k : {k : Fin n // k ≠ i}, (psiTheta θ).ofLp (r.2.1 k)) *
        (ancillaState n θ).ofLp r.2.2.2
  have hspec2 (i : Fin n) : ‖spec2 i‖ = 1 := by
    have hsq : ‖spec2 i‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]; simp_rw [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single (fun _ => false)]
      · have hprod_sum : ∑ x : {k : Fin n // k ≠ i} → Bool × Bool,
            ‖∏ k : {k : Fin n // k ≠ i}, (psiTheta θ).ofLp (x k)‖ ^ 2 = 1 := by
          have hterm (x : {k : Fin n // k ≠ i} → Bool × Bool) :
              ‖∏ k : {k : Fin n // k ≠ i}, (psiTheta θ).ofLp (x k)‖ ^ 2 =
                ∏ k : {k : Fin n // k ≠ i}, ‖(psiTheta θ).ofLp (x k)‖ ^ 2 := by
            rw [norm_prod, Finset.prod_pow]
          simp_rw [hterm]
          rw [← Fintype.prod_sum (fun (_ : {k : Fin n // k ≠ i}) (b : Bool × Bool) =>
            ‖(psiTheta θ).ofLp b‖ ^ 2)]
          have h1 : ∑ b : Bool × Bool, ‖(psiTheta θ).ofLp b‖ ^ 2 = 1 := by
            have := norm_psiTheta θ
            rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.norm_sq_eq] at this
            exact this
          simp [h1]
        have hstep (x2 : {k : Fin n // k ≠ i} → Bool × Bool) :
            ∑ x3 : {k : Fin n // k ≠ i} → Bool, ∑ x4 : Fin n → Bool × Bool,
              ‖((spec2 i).ofLp (fun _ => false, x2, x3, x4))‖ ^ 2 =
            ‖∏ k : {k : Fin n // k ≠ i}, (psiTheta θ).ofLp (x2 k)‖ ^ 2 := by
          rw [Finset.sum_eq_single (fun _ => false)]
          · simp only [spec2, ↓reduceIte, and_self, one_mul, norm_mul, mul_pow,
              ← Finset.mul_sum, ← EuclideanSpace.norm_sq_eq, norm_ancillaState, one_pow, mul_one]
          · intro b _ hb; exact Finset.sum_eq_zero fun c _ => by simp [spec2, hb]
          · intro hn; exact absurd (Finset.mem_univ _) hn
        simp_rw [hstep]; exact hprod_sum
      · intro a _ ha; exact Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ =>
          Finset.sum_eq_zero fun d _ => by simp [spec2, ha]
      · intro hn; exact absurd (Finset.mem_univ _) hn
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hsq)
  let ψ_ext : EuclideanSpace ℂ (((ιA × Bool) × (Bool × Bool)) × (ιB × Bool)) :=
    WithLp.toLp 2 fun p => ψ.ofLp (p.1.1.1, p.2.1) * (psiTheta θ).ofLp p.1.2 *
      (if p.1.1.2 = false ∧ p.2.2 = false then 1 else 0)
  have hψ'_split2 (i : Fin n) :
      ψ' = reindexVec (eSplit2 ιA ιB i).symm (tensorVec ψ_ext (spec2 i)) := by
    ext p
    have hiff : (p.1.1.2 = (fun _ => false) ∧ p.2.1.2 = (fun _ => false)) ↔
        (p.1.1.2 i = false ∧ p.2.1.2 i = false) ∧
        ((fun k : {k : Fin n // k ≠ i} => p.1.1.2 k.1) = (fun _ => false) ∧
         (fun k : {k : Fin n // k ≠ i} => p.2.1.2 k.1) = (fun _ => false)) := by
      rw [fun_eq_iff_at i p.1.1.2, fun_eq_iff_at i p.2.1.2]; tauto
    have hanc : (ancillaState n θ).ofLp p.1.2 = (psiTheta θ).ofLp (p.1.2 i) *
        ∏ k : {k : Fin n // k ≠ i}, (psiTheta θ).ofLp (p.1.2 k.1) := by
      rw [ancillaState_apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      exact congrArg _ (Finset.prod_subtype (Finset.univ.erase i) (p := fun k => k ≠ i)
        (by simp [Finset.mem_erase]) (fun k => (psiTheta θ).ofLp (p.1.2 k)))
    simp only [ψ', psiAncillaExtendedState, reindexVec_apply, tensorVec_apply, Equiv.symm_symm,
      eSplit2, Equiv.coe_fn_mk, ψ_ext, spec2, hiff, hanc]
    by_cases hA : p.1.1.2 i = false ∧ p.2.1.2 i = false
    · by_cases hB : (fun k : {k : Fin n // k ≠ i} => p.1.1.2 k.1) = (fun _ => false) ∧
          (fun k : {k : Fin n // k ≠ i} => p.2.1.2 k.1) = (fun _ => false)
      · simp [hA, hB]; ring
      · simp [hA, hB]
    · simp [hA]
  have hS_split (i : Fin n) :
      let S_rev := (((psiSwapU (X_A i) (Z_A i))ᴴ ⊗ₖ (1 : Matrix (Bool × Bool) _ ℂ)) *
        swapAnc1 ιA * (psiSwapU (X_A i) (Z_A i) ⊗ₖ 1)) ⊗ₖ (1 : Matrix (ιB × Bool) _ ℂ)
      let S'_rev := ((1 : Matrix ((ιA × Bool) × (Bool × Bool)) _ ℂ) ⊗ₖ
          (psiSwapU (X_B i) (Z_B i))ᴴ) * swapAnc2 ιA ιB * (1 ⊗ₖ psiSwapU (X_B i) (Z_B i))
      S i ⊗ₖ (1 : Matrix ((ιB × (Fin n → Bool)) × (Fin n → Bool × Bool))
        ((ιB × (Fin n → Bool)) × (Fin n → Bool × Bool)) ℂ) =
          Matrix.reindex (eSplit2 ιA ιB i).symm (eSplit2 ιA ιB i).symm (S_rev ⊗ₖ 1) ∧
      S' i = Matrix.reindex (eSplit2 ιA ιB i).symm (eSplit2 ιA ιB i).symm (S'_rev ⊗ₖ 1) := by
    let uAi := psiSwapU (X_A i) (Z_A i)
    let uBi := psiSwapU (X_B i) (Z_B i)
    have hUA_e : (U_A i ⊗ₖ (1 : Matrix (Fin n → Bool × Bool) _ ℂ)) ⊗ₖ
        (1 : Matrix ((ιB × (Fin n → Bool)) × (Fin n → Bool × Bool)) _ ℂ) =
        Matrix.reindex (eSplit2 ιA ιB i).symm (eSplit2 ιA ιB i).symm
          (((uAi ⊗ₖ 1) ⊗ₖ 1) ⊗ₖ 1) := by
      ext p q
      simp only [U_A, liftAncOp, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
        eSplit2, Equiv.coe_fn_mk, kroneckerMap_apply, Matrix.one_apply, ite_mul_ite, mul_one,
        mul_assoc]
      rw [mul_ite_one]
      apply ite_iff_ite
      simp only [Prod.ext_iff, funext_iff, Subtype.forall, forall_and,
        forall_fin_eq_iff i]
      tauto
    have hUAh_e : ((U_A i)ᴴ ⊗ₖ (1 : Matrix (Fin n → Bool × Bool) _ ℂ)) ⊗ₖ
        (1 : Matrix ((ιB × (Fin n → Bool)) × (Fin n → Bool × Bool)) _ ℂ) =
        Matrix.reindex (eSplit2 ιA ιB i).symm (eSplit2 ιA ιB i).symm
          (((uAiᴴ ⊗ₖ 1) ⊗ₖ 1) ⊗ₖ 1) := by
      have h := congrArg Matrix.conjTranspose hUA_e
      simpa [reindex_conjTranspose_self, conjTranspose_kronecker, conjTranspose_one] using h
    have hSW1_e : psiSwapAnc1 n ιA i ⊗ₖ
        (1 : Matrix ((ιB × (Fin n → Bool)) × (Fin n → Bool × Bool)) _ ℂ) =
        Matrix.reindex (eSplit2 ιA ιB i).symm (eSplit2 ιA ιB i).symm
          ((swapAnc1 ιA ⊗ₖ 1) ⊗ₖ 1) := by
      ext p q
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, eSplit2,
        Equiv.coe_fn_mk, kroneckerMap_apply, Matrix.one_apply]
      simp only [psiSwapAnc1, swapAnc1, ite_mul_ite, mul_one]
      apply ite_iff_ite
      simp only [Prod.ext_iff, funext_iff, Subtype.forall, imp_and, forall_and,
        forall_fin_eq_iff i]
      tauto
    have hUB_e : (1 : Matrix ((ιA × (Fin n → Bool)) × (Fin n → Bool × Bool)) _ ℂ) ⊗ₖ
        (U_B i ⊗ₖ (1 : Matrix (Fin n → Bool × Bool) _ ℂ)) =
        Matrix.reindex (eSplit2 ιA ιB i).symm (eSplit2 ιA ιB i).symm ((1 ⊗ₖ uBi) ⊗ₖ 1) := by
      ext p q
      simp only [U_B, liftAncOp, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
        eSplit2, Equiv.coe_fn_mk, kroneckerMap_apply, Matrix.one_apply, ite_mul_ite, ite_one_mul,
        one_mul, mul_one]
      apply ite_iff_ite
      simp only [Prod.ext_iff, funext_iff, Subtype.forall, forall_and,
        forall_fin_eq_iff i]
      tauto
    have hUBh_e : (1 : Matrix ((ιA × (Fin n → Bool)) × (Fin n → Bool × Bool)) _ ℂ) ⊗ₖ
        ((U_B i)ᴴ ⊗ₖ (1 : Matrix (Fin n → Bool × Bool) _ ℂ)) =
        Matrix.reindex (eSplit2 ιA ιB i).symm (eSplit2 ιA ιB i).symm ((1 ⊗ₖ uBiᴴ) ⊗ₖ 1) := by
      have h := congrArg Matrix.conjTranspose hUB_e
      simpa [reindex_conjTranspose_self, conjTranspose_kronecker, conjTranspose_one] using h
    have hSW2_e : psiSwapAnc2 n ιA ιB i =
        Matrix.reindex (eSplit2 ιA ιB i).symm (eSplit2 ιA ιB i).symm (swapAnc2 ιA ιB ⊗ₖ 1) := by
      ext p q
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, eSplit2,
        Equiv.coe_fn_mk, kroneckerMap_apply, Matrix.one_apply]
      simp only [psiSwapAnc2, swapAnc2, ite_mul_ite, mul_one]
      apply ite_iff_ite
      simp only [Prod.ext_iff, funext_iff, Subtype.forall, imp_and, forall_and,
        forall_fin_eq_iff i]
      tauto
    refine ⟨?_, ?_⟩
    · have hS_kron : S i ⊗ₖ (1 : Matrix ((ιB × (Fin n → Bool)) × (Fin n → Bool × Bool))
          ((ιB × (Fin n → Bool)) × (Fin n → Bool × Bool)) ℂ) =
          (((U_A i)ᴴ ⊗ₖ (1 : Matrix (Fin n → Bool × Bool) (Fin n → Bool × Bool) ℂ)) ⊗ₖ
              (1 : Matrix ((ιB × (Fin n → Bool)) × (Fin n → Bool × Bool))
                ((ιB × (Fin n → Bool)) × (Fin n → Bool × Bool)) ℂ)) *
            (psiSwapAnc1 n ιA i ⊗ₖ
              (1 : Matrix ((ιB × (Fin n → Bool)) × (Fin n → Bool × Bool))
                ((ιB × (Fin n → Bool)) × (Fin n → Bool × Bool)) ℂ)) *
            ((U_A i ⊗ₖ (1 : Matrix (Fin n → Bool × Bool) (Fin n → Bool × Bool) ℂ)) ⊗ₖ
              (1 : Matrix ((ιB × (Fin n → Bool)) × (Fin n → Bool × Bool))
                ((ιB × (Fin n → Bool)) × (Fin n → Bool × Bool)) ℂ)) := by
        simp only [S, ← mul_kronecker_mul, Matrix.mul_one]
      rw [hS_kron, hUAh_e, hSW1_e, hUA_e, reindex_mul_self, reindex_mul_self]
      simp only [← mul_kronecker_mul, Matrix.mul_one]
      dsimp only [uAi]
    · dsimp only [S']
      rw [hUBh_e, hSW2_e, hUB_e, reindex_mul_self, reindex_mul_self]
      simp only [← mul_kronecker_mul, Matrix.mul_one]
      dsimp only [uBi]
  have hpart2 : ∀ i : Fin n,
      ‖applyOp (S i ⊗ₖ (1 : Matrix ((ιB × (Fin n → Bool)) × (Fin n → Bool × Bool))
          ((ιB × (Fin n → Bool)) × (Fin n → Bool × Bool)) ℂ)) ψ' -
        applyOp (S' i) ψ'‖ ≤ 2 * ε := by
    intro i
    obtain ⟨hS_e, hS'_e⟩ := hS_split i
    rw [hS_e, hS'_e, hψ'_split2 i, norm_reindex_kronecker_sub (eSplit2 ιA ιB i) _ _ ψ_ext
      (spec2 i) (hspec2 i)]
    exact (hcore i).2.1
  have hpart3 : ∀ i j : Fin n, i ≠ j →
      ‖applyOp (commutator (S i) (X'_A j ⊗ₖ
          (1 : Matrix (Fin n → Bool × Bool) (Fin n → Bool × Bool) ℂ)) ⊗ₖ
          (1 : Matrix ((ιB × (Fin n → Bool)) × (Fin n → Bool × Bool))
            ((ιB × (Fin n → Bool)) × (Fin n → Bool × Bool)) ℂ)) ψ'‖ ≤ 10 * ε ∧
      ‖applyOp (commutator (S i) (Z'_A j ⊗ₖ
          (1 : Matrix (Fin n → Bool × Bool) (Fin n → Bool × Bool) ℂ)) ⊗ₖ
          (1 : Matrix ((ιB × (Fin n → Bool)) × (Fin n → Bool × Bool))
            ((ιB × (Fin n → Bool)) × (Fin n → Bool × Bool)) ℂ)) ψ'‖ ≤ 10 * ε := by
    intro i j hij
    have hP_bound (P : Matrix ιA ιA ℂ) (hP : IsReflection P)
        (hPX : ‖applyOp (commutator P (X_A i) ⊗ₖ (1 : Matrix ιB ιB ℂ)) ψ‖ ≤ ε)
        (hPZ : ‖applyOp (commutator P (Z_A i) ⊗ₖ (1 : Matrix ιB ιB ℂ)) ψ‖ ≤ ε) :
        ‖applyOp (commutator (S i) (((P ⊗ₖ (1 : Matrix (Fin n → Bool) _ ℂ)) ⊗ₖ 1)) ⊗ₖ
          (1 : Matrix ((ιB × (Fin n → Bool)) × (Fin n → Bool × Bool))
            ((ιB × (Fin n → Bool)) × (Fin n → Bool × Bool)) ℂ)) ψ'‖ ≤ 10 * ε := by
      let P_A : Matrix ((ιA × (Fin n → Bool)) × (Fin n → Bool × Bool))
          ((ιA × (Fin n → Bool)) × (Fin n → Bool × Bool)) ℂ :=
        (P ⊗ₖ (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) ⊗ₖ
          (1 : Matrix (Fin n → Bool × Bool) (Fin n → Bool × Bool) ℂ)
      let P_full := P_A ⊗ₖ (1 : Matrix ((ιB × (Fin n → Bool)) × (Fin n → Bool × Bool))
        ((ιB × (Fin n → Bool)) × (Fin n → Bool × Bool)) ℂ)
      let U_full := (U_A i ⊗ₖ (1 : Matrix (Fin n → Bool × Bool) (Fin n → Bool × Bool) ℂ)) ⊗ₖ
        (1 : Matrix ((ιB × (Fin n → Bool)) × (Fin n → Bool × Bool))
          ((ιB × (Fin n → Bool)) × (Fin n → Bool × Bool)) ℂ)
      let SW_full := psiSwapAnc1 n ιA i ⊗ₖ
        (1 : Matrix ((ιB × (Fin n → Bool)) × (Fin n → Bool × Bool))
          ((ιB × (Fin n → Bool)) × (Fin n → Bool × Bool)) ℂ)
      let S_full := S i ⊗ₖ (1 : Matrix ((ιB × (Fin n → Bool)) × (Fin n → Bool × Bool))
        ((ιB × (Fin n → Bool)) × (Fin n → Bool × Bool)) ℂ)
      have hU1 : (U_A i)ᴴ * U_A i = 1 ∧ U_A i * (U_A i)ᴴ = 1 := by
        simp only [U_A, liftAncOp_conjTranspose, liftAncOp_mul,
          (psiSwapU_unitary (hXA i) (hZA i)).1, (psiSwapU_unitary (hXA i) (hZA i)).2,
          liftAncOp_one, and_self]
      have hU_full_unit : U_fullᴴ * U_full = 1 ∧ U_full * U_fullᴴ = 1 := by
        simp only [U_full, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul,
          Matrix.mul_one, hU1.1, hU1.2, one_kronecker_one, and_self]
        ext p q; simp [Matrix.one_apply]
      have hSW1_iso : (psiSwapAnc1 n ιA i)ᴴ * psiSwapAnc1 n ιA i = 1 := by
        ext ⟨⟨i1, x1⟩, y1⟩ ⟨⟨i2, x2⟩, y2⟩
        rw [Matrix.mul_apply, Matrix.one_apply]
        let q₀ : (ιA × (Fin n → Bool)) × (Fin n → Bool × Bool) :=
          ((i1, Function.update x1 i (y1 i).1), Function.update y1 i (x1 i, (y1 i).2))
        rw [Finset.sum_eq_single q₀]
        · have h1 : q₀.1.1 = i1 ∧ (∀ k ≠ i, q₀.1.2 k = x1 k) ∧ (∀ k ≠ i, q₀.2 k = y1 k) ∧
              q₀.1.2 i = (y1 i).1 ∧ (q₀.2 i).1 = x1 i ∧ (q₀.2 i).2 = (y1 i).2 :=
            ⟨rfl, fun k hk => by simp [q₀, hk], fun k hk => by simp [q₀, hk],
              by simp [q₀], by simp [q₀], by simp [q₀]⟩
          have h_left : psiSwapAnc1 n ιA i q₀ ((i1, x1), y1) = 1 := by
            dsimp only [psiSwapAnc1]; exact ite_eq_left_iff.mpr fun h => absurd h1 h
          rw [conjTranspose_apply, h_left, star_one, one_mul]
          dsimp only [psiSwapAnc1]; simp only [Prod.mk.injEq]
          by_cases hR : q₀.1.1 = i2 ∧ (∀ k ≠ i, q₀.1.2 k = x2 k) ∧ (∀ k ≠ i, q₀.2 k = y2 k) ∧
              q₀.1.2 i = (y2 i).1 ∧ (q₀.2 i).1 = x2 i ∧ (q₀.2 i).2 = (y2 i).2
          · by_cases hEq : ((i1 = i2 ∧ x1 = x2) ∧ y1 = y2)
            · split_ifs; rfl
            · exfalso; apply hEq
              rcases hR with ⟨hR1, hR2, hR3, hR4, hR5, hR6⟩
              refine ⟨⟨by simpa [q₀] using hR1, funext fun k => ?_⟩, funext fun k => ?_⟩
              · by_cases hk : k = i
                · subst hk; simpa [q₀] using hR5
                · simpa [q₀, hk] using hR2 k hk
              · by_cases hk : k = i
                · subst hk
                  exact Prod.ext (by simpa [q₀] using hR4) (by simpa [q₀] using hR6)
                · simpa [q₀, hk] using hR3 k hk
          · by_cases hEq : ((i1 = i2 ∧ x1 = x2) ∧ y1 = y2)
            · exfalso; apply hR
              rcases hEq with ⟨⟨rfl, rfl⟩, rfl⟩
              exact h1
            · split_ifs; rfl
        · intro q _ hq
          by_cases hcond : q.1.1 = i1 ∧ (∀ k ≠ i, q.1.2 k = x1 k) ∧ (∀ k ≠ i, q.2 k = y1 k) ∧
              q.1.2 i = (y1 i).1 ∧ (q.2 i).1 = x1 i ∧ (q.2 i).2 = (y1 i).2
          · exfalso; apply hq
            rcases hcond with ⟨h1, h2, h3, h4, h5, h6⟩
            refine Prod.ext (Prod.ext h1 (funext fun k => ?_)) (funext fun k => ?_)
            · by_cases hk : k = i
              · subst hk; simpa [q₀] using h4
              · simpa [q₀, hk] using h2 k hk
            · by_cases hk : k = i
              · subst hk
                exact Prod.ext (by simpa [q₀] using h5) (by simpa [q₀] using h6)
              · simpa [q₀, hk] using h3 k hk
          · simp [conjTranspose_apply, psiSwapAnc1, hcond]
        · intro hn; exact absurd (Finset.mem_univ q₀) hn
      have hSW_iso : SW_fullᴴ * SW_full = 1 := by
        simp only [SW_full, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul,
          Matrix.mul_one, hSW1_iso, one_kronecker_one]
        ext p q; simp [Matrix.one_apply]
      have hSW_P : SW_full * P_full = P_full * SW_full := by
        have hPA : psiSwapAnc1 n ιA i * P_A = P_A * psiSwapAnc1 n ιA i := by
          ext p q
          rw [Matrix.mul_apply, Matrix.mul_apply]
          let r₁ : (ιA × (Fin n → Bool)) × (Fin n → Bool × Bool) := ((p.1.1, q.1.2), q.2)
          let r₂ : (ιA × (Fin n → Bool)) × (Fin n → Bool × Bool) := ((q.1.1, p.1.2), p.2)
          have hL : ∑ r, psiSwapAnc1 n ιA i p r * P_A r q =
              psiSwapAnc1 n ιA i p r₁ * P_A r₁ q := by
            refine Finset.sum_eq_single r₁ ?_ (fun hn => absurd (Finset.mem_univ _) hn)
            intro r _ hr
            by_cases h1 : p.1.1 = r.1.1; swap; · simp [psiSwapAnc1, h1]
            by_cases h2 : r.1.2 = q.1.2
            · by_cases h3 : r.2 = q.2
              · exact absurd (show r = r₁ from Prod.ext (Prod.ext h1.symm h2) h3) hr
              · simp [P_A, kroneckerMap_apply, Matrix.one_apply, h3]
            · simp [P_A, kroneckerMap_apply, Matrix.one_apply, h2]
          have hR : ∑ r, P_A p r * psiSwapAnc1 n ιA i r q =
              P_A p r₂ * psiSwapAnc1 n ιA i r₂ q := by
            refine Finset.sum_eq_single r₂ ?_ (fun hn => absurd (Finset.mem_univ _) hn)
            intro r _ hr
            by_cases h1 : r.1.1 = q.1.1; swap; · simp [psiSwapAnc1, h1]
            by_cases h2 : p.1.2 = r.1.2
            · by_cases h3 : p.2 = r.2
              · exact absurd (show r = r₂ from Prod.ext (Prod.ext h1 h2.symm) h3.symm) hr
              · simp [P_A, kroneckerMap_apply, Matrix.one_apply, h3]
            · simp [P_A, kroneckerMap_apply, Matrix.one_apply, h2]
          rw [hL, hR]
          simp only [psiSwapAnc1, P_A, kroneckerMap_apply, Matrix.one_apply, r₁, r₂,
            ite_true, mul_one, true_and]
          by_cases hc : (∀ k ≠ i, p.1.2 k = q.1.2 k) ∧ (∀ k ≠ i, p.2 k = q.2 k) ∧
              p.1.2 i = (q.2 i).1 ∧ (p.2 i).1 = q.1.2 i ∧ (p.2 i).2 = (q.2 i).2
          · simp [hc]
          · simp [hc]
        simp only [SW_full, P_full, ← mul_kronecker_mul, Matrix.mul_one, hPA]
      have hcomm_S' (M : Matrix (ιA × (Fin n → Bool)) (ιA × (Fin n → Bool)) ℂ) :
          S' i * ((M ⊗ₖ (1 : Matrix (Fin n → Bool × Bool) _ ℂ)) ⊗ₖ
            (1 : Matrix ((ιB × (Fin n → Bool)) × (Fin n → Bool × Bool)) _ ℂ)) =
          ((M ⊗ₖ (1 : Matrix (Fin n → Bool × Bool) _ ℂ)) ⊗ₖ
            (1 : Matrix ((ιB × (Fin n → Bool)) × (Fin n → Bool × Bool)) _ ℂ)) * S' i := by
        let M_full :=
          (M ⊗ₖ (1 : Matrix (Fin n → Bool × Bool) (Fin n → Bool × Bool) ℂ)) ⊗ₖ
            (1 : Matrix ((ιB × (Fin n → Bool)) × (Fin n → Bool × Bool))
              ((ιB × (Fin n → Bool)) × (Fin n → Bool × Bool)) ℂ)
        have h1 : psiSwapAnc2 n ιA ιB i * M_full = M_full * psiSwapAnc2 n ιA ιB i := by
          ext p q
          rw [Matrix.mul_apply, Matrix.mul_apply]
          let r₁ : (((ιA × (Fin n → Bool)) × (Fin n → Bool × Bool)) ×
              ((ιB × (Fin n → Bool)) × (Fin n → Bool × Bool))) := ((p.1.1, q.1.2), q.2)
          let r₂ : (((ιA × (Fin n → Bool)) × (Fin n → Bool × Bool)) ×
              ((ιB × (Fin n → Bool)) × (Fin n → Bool × Bool))) := ((q.1.1, p.1.2), p.2)
          have hL : ∑ r, psiSwapAnc2 n ιA ιB i p r * M_full r q =
              psiSwapAnc2 n ιA ιB i p r₁ * M_full r₁ q := by
            refine Finset.sum_eq_single r₁ ?_ (fun hn => absurd (Finset.mem_univ _) hn)
            intro r _ hr
            by_cases h1a : p.1.1.1 = r.1.1.1; swap; · simp [psiSwapAnc2, h1a]
            by_cases h1b : p.1.1.2 = r.1.1.2; swap; · simp [psiSwapAnc2, h1b]
            by_cases h2 : r.1.2 = q.1.2
            · by_cases h3 : r.2 = q.2
              · exact absurd
                  (show r = r₁ from Prod.ext (Prod.ext (Prod.ext h1a.symm h1b.symm) h2) h3) hr
              · simp [M_full, kroneckerMap_apply, Matrix.one_apply, h3]
            · simp [M_full, kroneckerMap_apply, Matrix.one_apply, h2]
          have hR : ∑ r, M_full p r * psiSwapAnc2 n ιA ιB i r q =
              M_full p r₂ * psiSwapAnc2 n ιA ιB i r₂ q := by
            refine Finset.sum_eq_single r₂ ?_ (fun hn => absurd (Finset.mem_univ _) hn)
            intro r _ hr
            by_cases h1a : r.1.1.1 = q.1.1.1; swap; · simp [psiSwapAnc2, h1a]
            by_cases h1b : r.1.1.2 = q.1.1.2; swap; · simp [psiSwapAnc2, h1b]
            by_cases h2 : p.1.2 = r.1.2
            · by_cases h3 : p.2 = r.2
              · exact absurd
                  (show r = r₂ from Prod.ext (Prod.ext (Prod.ext h1a h1b) h2.symm) h3.symm) hr
              · simp [M_full, kroneckerMap_apply, Matrix.one_apply, h3]
            · simp [M_full, kroneckerMap_apply, Matrix.one_apply, h2]
          rw [hL, hR]
          simp only [psiSwapAnc2, M_full, kroneckerMap_apply, Matrix.one_apply, r₁, r₂,
            ↓reduceIte, true_and, mul_one]
          by_cases hc : (∀ k ≠ i, p.1.2 k = q.1.2 k) ∧ (p.1.2 i).1 = (q.1.2 i).1 ∧
              (p.1.2 i).2 = q.2.1.2 i ∧ p.2.1.1 = q.2.1.1 ∧
              (∀ k ≠ i, p.2.1.2 k = q.2.1.2 k) ∧ p.2.1.2 i = (q.1.2 i).2 ∧ p.2.2 = q.2.2
          · simp [hc]
          · simp [hc]
        have h2 (B : Matrix ((ιB × (Fin n → Bool)) × (Fin n → Bool × Bool)) _ ℂ) :
            ((1 : Matrix ((ιA × (Fin n → Bool)) × (Fin n → Bool × Bool)) _ ℂ) ⊗ₖ B) * M_full =
            M_full * (1 ⊗ₖ B) := by
          simp only [M_full, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
        have hB₁ :
            ((1 : Matrix ((ιA × (Fin n → Bool)) × (Fin n → Bool × Bool)) _ ℂ) ⊗ₖ
              ((U_B i)ᴴ ⊗ₖ (1 : Matrix (Fin n → Bool × Bool) _ ℂ))) * M_full =
            M_full * (1 ⊗ₖ ((U_B i)ᴴ ⊗ₖ 1)) := h2 _
        have hB₂ :
            ((1 : Matrix ((ιA × (Fin n → Bool)) × (Fin n → Bool × Bool)) _ ℂ) ⊗ₖ
              (U_B i ⊗ₖ (1 : Matrix (Fin n → Bool × Bool) _ ℂ))) * M_full =
            M_full * (1 ⊗ₖ (U_B i ⊗ₖ 1)) := h2 _
        change S' i * M_full = M_full * S' i
        dsimp only [S']
        rw [Matrix.mul_assoc, hB₂, ← Matrix.mul_assoc _ M_full,
          Matrix.mul_assoc _ (psiSwapAnc2 n ιA ιB i) M_full, h1,
          ← Matrix.mul_assoc _ M_full, hB₁]
        simp only [Matrix.mul_assoc]
      have hS'_P : S' i * P_full = P_full * S' i := hcomm_S' (P ⊗ₖ 1)
      have hS'_U : S' i * U_full = U_full * S' i := hcomm_S' (U_A i)
      have hS'_iso : (S' i)ᴴ * S' i = 1 := by
        have hSW2_iso : (psiSwapAnc2 n ιA ιB i)ᴴ * psiSwapAnc2 n ιA ιB i = 1 := by
          ext ⟨⟨p1, x⟩, ⟨b1, y⟩, z⟩ ⟨⟨p2, x'⟩, ⟨b2, y'⟩, z'⟩
          rw [Matrix.mul_apply, Matrix.one_apply]
          let q₀ := ((p1, Function.update x i ((x i).1, y i)),
            (b1, Function.update y i (x i).2), z)
          rw [Finset.sum_eq_single q₀]
          · have hq₀ : q₀.1.1.1 = p1.1 ∧ q₀.1.1.2 = p1.2 ∧ (∀ k ≠ i, q₀.1.2 k = x k) ∧
                (q₀.1.2 i).1 = (x i).1 ∧ (q₀.1.2 i).2 = y i ∧ q₀.2.1.1 = b1 ∧
                (∀ k ≠ i, q₀.2.1.2 k = y k) ∧ q₀.2.1.2 i = (x i).2 ∧ q₀.2.2 = z :=
              ⟨rfl, rfl, fun k hk => by simp [q₀, hk], by simp [q₀], by simp [q₀], rfl,
                fun k hk => by simp [q₀, hk], by simp [q₀], rfl⟩
            have h_left : psiSwapAnc2 n ιA ιB i q₀ ((p1, x), (b1, y), z) = 1 := by
              dsimp only [psiSwapAnc2]; exact ite_eq_left_iff.mpr fun h => absurd hq₀ h
            rw [conjTranspose_apply, h_left, star_one, one_mul]
            dsimp only [psiSwapAnc2]; simp only [Prod.mk.injEq]
            by_cases hR : q₀.1.1.1 = p2.1 ∧ q₀.1.1.2 = p2.2 ∧ (∀ k ≠ i, q₀.1.2 k = x' k) ∧
                (q₀.1.2 i).1 = (x' i).1 ∧ (q₀.1.2 i).2 = y' i ∧ q₀.2.1.1 = b2 ∧
                (∀ k ≠ i, q₀.2.1.2 k = y' k) ∧ q₀.2.1.2 i = (x' i).2 ∧ q₀.2.2 = z'
            · by_cases hEq : ((p1 = p2 ∧ x = x') ∧ (b1 = b2 ∧ y = y') ∧ z = z')
              · split_ifs; rfl
              · exfalso; apply hEq
                rcases hR with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
                refine ⟨⟨Prod.ext (by simpa [q₀] using h1) (by simpa [q₀] using h2),
                  funext fun k => ?_⟩,
                  ⟨by simpa [q₀] using h6, funext fun k => ?_⟩, by simpa [q₀] using h9⟩
                · by_cases hk : k = i
                  · subst hk; exact Prod.ext (by simpa [q₀] using h4) (by simpa [q₀] using h8)
                  · simpa [q₀, hk] using h3 k hk
                · by_cases hk : k = i
                  · subst hk; simpa [q₀] using h5
                  · simpa [q₀, hk] using h7 k hk
            · by_cases hEq : ((p1 = p2 ∧ x = x') ∧ (b1 = b2 ∧ y = y') ∧ z = z')
              · exfalso; apply hR
                rcases hEq with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl⟩
                exact hq₀
              · split_ifs; rfl
          · intro q _ hq
            by_cases hc : q.1.1.1 = p1.1 ∧ q.1.1.2 = p1.2 ∧ (∀ k ≠ i, q.1.2 k = x k) ∧
                (q.1.2 i).1 = (x i).1 ∧ (q.1.2 i).2 = y i ∧ q.2.1.1 = b1 ∧
                (∀ k ≠ i, q.2.1.2 k = y k) ∧ q.2.1.2 i = (x i).2 ∧ q.2.2 = z
            · exfalso; apply hq; rcases hc with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
              refine Prod.ext (Prod.ext (Prod.ext h1 h2) (funext fun k => ?_))
                (Prod.ext (Prod.ext h6 (funext fun k => ?_)) h9)
              · by_cases hk : k = i
                · subst hk; exact Prod.ext (by simpa [q₀] using h4) (by simpa [q₀] using h5)
                · simp [q₀, hk, h3 k hk]
              · by_cases hk : k = i
                · subst hk; simp [q₀, h8]
                · simp [q₀, hk, h7 k hk]
            · simp [conjTranspose_apply, psiSwapAnc2, hc]
          · intro hn; exact absurd (Finset.mem_univ q₀) hn
        let AA := (ιA × (Fin n → Bool)) × (Fin n → Bool × Bool)
        let F2 := Fin n → Bool × Bool
        have hUB_iso : ((1 : Matrix AA AA ℂ) ⊗ₖ (U_B i ⊗ₖ (1 : Matrix F2 F2 ℂ)))ᴴ *
            ((1 : Matrix AA AA ℂ) ⊗ₖ (U_B i ⊗ₖ (1 : Matrix F2 F2 ℂ))) = 1 := by
          have hB1 : (U_B i)ᴴ * U_B i = 1 := by
            simp only [U_B, liftAncOp_conjTranspose, liftAncOp_mul,
              (psiSwapU_unitary (hXB i) (hZB i)).1, liftAncOp_one]
          simp only [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul,
            Matrix.mul_one, hB1, one_kronecker_one]
          ext p q; simp [Matrix.one_apply]
        calc (S' i)ᴴ * S' i
            = ((1 ⊗ₖ (U_B i ⊗ₖ 1))ᴴ * (psiSwapAnc2 n ιA ιB i)ᴴ *
                ((1 ⊗ₖ ((U_B i)ᴴ ⊗ₖ 1))ᴴ * (1 ⊗ₖ ((U_B i)ᴴ ⊗ₖ 1))) *
                psiSwapAnc2 n ιA ιB i * (1 ⊗ₖ (U_B i ⊗ₖ 1))) := by
              simp only [S', conjTranspose_mul, Matrix.mul_assoc]
          _ = (1 ⊗ₖ (U_B i ⊗ₖ 1))ᴴ * ((psiSwapAnc2 n ιA ιB i)ᴴ * psiSwapAnc2 n ιA ιB i) *
                (1 ⊗ₖ (U_B i ⊗ₖ 1)) := by
              have hB2 : ((1 : Matrix AA AA ℂ) ⊗ₖ ((U_B i)ᴴ ⊗ₖ (1 : Matrix F2 F2 ℂ)))ᴴ *
                  ((1 : Matrix AA AA ℂ) ⊗ₖ ((U_B i)ᴴ ⊗ₖ (1 : Matrix F2 F2 ℂ))) = 1 := by
                have h := (psiSwapU_unitary (hXB i) (hZB i)).2
                simp only [conjTranspose_kronecker, conjTranspose_one, conjTranspose_conjTranspose,
                  ← mul_kronecker_mul, Matrix.mul_one, U_B, liftAncOp_conjTranspose, liftAncOp_mul,
                  h, liftAncOp_one, one_kronecker_one]
                ext p q; simp [Matrix.one_apply]
              rw [hB2, Matrix.mul_one]
              simp only [Matrix.mul_assoc]
          _ = 1 := by rw [hSW2_iso, Matrix.mul_one, hUB_iso]
      have hcommUP_norm : ‖applyOp (commutator U_full P_full) ψ'‖ ≤ 3 * ε := by
        let R := ({k : Fin n // k ≠ i} → Bool) × ({k : Fin n // k ≠ i} → Bool) ×
          (Fin n → Bool × Bool) × (Fin n → Bool × Bool)
        have hU_e1 : U_full = Matrix.reindex (eSplit1 ιA ιB i).symm (eSplit1 ιA ιB i).symm
            ((psiSwapU (X_A i) (Z_A i) ⊗ₖ (1 : Matrix (ιB × Bool) (ιB × Bool) ℂ)) ⊗ₖ
              (1 : Matrix R R ℂ)) := by
          ext p q
          simp only [U_full, U_A, liftAncOp, Matrix.reindex_apply, Matrix.submatrix_apply,
            Equiv.symm_symm, eSplit1, Equiv.coe_fn_mk, kroneckerMap_apply, Matrix.one_apply,
            ite_mul_ite, mul_one, mul_assoc]
          rw [mul_ite_one]
          apply ite_iff_ite
          simp only [Prod.ext_iff, funext_iff, Subtype.forall, forall_and, forall_fin_eq_iff i]
          tauto
        have hP_e1 : P_full = Matrix.reindex (eSplit1 ιA ιB i).symm (eSplit1 ιA ιB i).symm
            (((P ⊗ₖ (1 : Matrix Bool Bool ℂ)) ⊗ₖ (1 : Matrix (ιB × Bool) (ιB × Bool) ℂ)) ⊗ₖ
              (1 : Matrix R R ℂ)) := by
          ext p q
          simp only [P_full, P_A, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
            eSplit1, Equiv.coe_fn_mk, kroneckerMap_apply, Matrix.one_apply, ite_mul_ite, mul_one,
            mul_assoc]
          rw [mul_ite_one, mul_ite_one]
          apply ite_iff_ite
          simp only [Prod.ext_iff, funext_iff, Subtype.forall, forall_and, forall_fin_eq_iff i]
          tauto
        rw [commutator_eq, hU_e1, hP_e1, reindex_mul_self, reindex_mul_self, ← reindex_sub]
        have hsub : ((psiSwapU (X_A i) (Z_A i) ⊗ₖ (1 : Matrix (ιB × Bool) (ιB × Bool) ℂ)) ⊗ₖ
                (1 : Matrix R R ℂ)) *
              (((P ⊗ₖ (1 : Matrix Bool Bool ℂ)) ⊗ₖ (1 : Matrix (ιB × Bool) (ιB × Bool) ℂ)) ⊗ₖ
                (1 : Matrix R R ℂ)) -
            (((P ⊗ₖ (1 : Matrix Bool Bool ℂ)) ⊗ₖ (1 : Matrix (ιB × Bool) (ιB × Bool) ℂ)) ⊗ₖ
                (1 : Matrix R R ℂ)) *
              ((psiSwapU (X_A i) (Z_A i) ⊗ₖ (1 : Matrix (ιB × Bool) (ιB × Bool) ℂ)) ⊗ₖ
                (1 : Matrix R R ℂ)) =
            (commutator (psiSwapU (X_A i) (Z_A i)) (P ⊗ₖ 1) ⊗ₖ
              (1 : Matrix (ιB × Bool) (ιB × Bool) ℂ)) ⊗ₖ (1 : Matrix R R ℂ) := by
          simp only [← mul_kronecker_mul, Matrix.mul_one, ← sub_kronecker, commutator_eq]
        rw [hsub, hψ'_split1 i, applyOp_reindex, applyOp_kronecker_tensorVec, applyOp_one,
          norm_reindexVec, norm_tensorVec, hspec1 i, mul_one]
        exact (hcore i).2.2 P hP hPX hPZ
      have hcommUP_2 (w : EuclideanSpace ℂ (((ιA × (Fin n → Bool)) × (Fin n → Bool × Bool)) ×
          ((ιB × (Fin n → Bool)) × (Fin n → Bool × Bool)))) :
          ‖applyOp (commutator U_full P_full) w‖ ≤ 2 * ‖w‖ := by
        have hP_iso : P_fullᴴ * P_full = 1 := by
          simp only [P_full, P_A, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul,
            Matrix.mul_one, hP.conjTranspose_mul_self, one_kronecker_one]
          ext p q; simp [Matrix.one_apply]
        rw [commutator_eq, applyOp_sub, applyOp_mul, applyOp_mul]
        calc ‖applyOp U_full (applyOp P_full w) - applyOp P_full (applyOp U_full w)‖
            ≤ ‖applyOp U_full (applyOp P_full w)‖ + ‖applyOp P_full (applyOp U_full w)‖ :=
              norm_sub_le _ _
          _ = ‖w‖ + ‖w‖ := by
              rw [norm_applyOp_of_isometry hU_full_unit.1, norm_applyOp_of_isometry hP_iso,
                norm_applyOp_of_isometry hP_iso, norm_applyOp_of_isometry hU_full_unit.1]
          _ = 2 * ‖w‖ := by ring
      have hS_eq : S_full = U_fullᴴ * SW_full * U_full := by
        simp only [S_full, S, U_full, SW_full, ← mul_kronecker_mul, Matrix.mul_one,
          conjTranspose_kronecker, conjTranspose_one]
      have hid : U_full * commutator S_full P_full =
          SW_full * commutator U_full P_full -
            (commutator U_full P_full * (S_full - S' i) + S' i * commutator U_full P_full) := by
        have hUS : U_full * S_full = SW_full * U_full := by
          rw [hS_eq, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hU_full_unit.2, Matrix.one_mul]
        calc U_full * commutator S_full P_full
            = (U_full * S_full) * P_full - U_full * P_full * S_full := by
              simp only [commutator_eq, Matrix.mul_sub, Matrix.mul_assoc]
          _ = SW_full * U_full * P_full - U_full * P_full * S_full := by rw [hUS]
          _ = SW_full * commutator U_full P_full + SW_full * P_full * U_full -
                U_full * P_full * S_full := by
              simp only [commutator_eq, Matrix.mul_sub, Matrix.mul_assoc]; abel
          _ = SW_full * commutator U_full P_full + P_full * (SW_full * U_full) -
                U_full * P_full * S_full := by rw [hSW_P, Matrix.mul_assoc]
          _ = SW_full * commutator U_full P_full + P_full * U_full * S_full -
                U_full * P_full * S_full := by rw [← hUS, ← Matrix.mul_assoc]
          _ = SW_full * commutator U_full P_full - commutator U_full P_full * S_full := by
              simp only [commutator_eq, Matrix.sub_mul]; abel
          _ = SW_full * commutator U_full P_full -
                (commutator U_full P_full * (S_full - S' i) +
                  commutator U_full P_full * S' i) := by
              rw [Matrix.mul_sub]; abel
          _ = SW_full * commutator U_full P_full -
                (commutator U_full P_full * (S_full - S' i) + S' i * commutator U_full P_full) := by
              congr 2
              simp only [commutator_eq, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
              have htL : U_full * (P_full * S' i) = S' i * (U_full * P_full) := by
                rw [← hS'_P, ← Matrix.mul_assoc, ← hS'_U, Matrix.mul_assoc]
              have htR : P_full * (U_full * S' i) = S' i * (P_full * U_full) := by
                rw [← hS'_U, ← Matrix.mul_assoc, ← hS'_P, Matrix.mul_assoc]
              rw [htL, htR]
      have hcomm_kron : commutator (S i) P_A ⊗ₖ
          (1 : Matrix ((ιB × (Fin n → Bool)) × (Fin n → Bool × Bool)) _ ℂ) =
          commutator S_full P_full := by
        simp only [commutator_eq, sub_kronecker, ← mul_kronecker_mul, Matrix.mul_one,
          S_full, P_full]
      rw [hcomm_kron, ← norm_applyOp_of_isometry hU_full_unit.1, ← applyOp_mul, hid,
        applyOp_sub, applyOp_add, applyOp_mul, applyOp_mul, applyOp_mul]
      have ht1 : ‖applyOp SW_full (applyOp (commutator U_full P_full) ψ')‖ ≤ 3 * ε := by
        rw [norm_applyOp_of_isometry hSW_iso]; exact hcommUP_norm
      have ht2 : ‖applyOp (commutator U_full P_full) (applyOp (S_full - S' i) ψ')‖ ≤ 4 * ε := by
        have hpart2' : ‖applyOp (S_full - S' i) ψ'‖ ≤ 2 * ε := by
          rw [applyOp_sub]; exact hpart2 i
        linarith [hcommUP_2 (applyOp (S_full - S' i) ψ'), hpart2']
      have ht3 : ‖applyOp (S' i) (applyOp (commutator U_full P_full) ψ')‖ ≤ 3 * ε := by
        rw [norm_applyOp_of_isometry hS'_iso]; exact hcommUP_norm
      linarith [norm_sub_le (applyOp SW_full (applyOp (commutator U_full P_full) ψ'))
          (applyOp (commutator U_full P_full) (applyOp (S_full - S' i) ψ') +
            applyOp (S' i) (applyOp (commutator U_full P_full) ψ')),
        norm_add_le (applyOp (commutator U_full P_full) (applyOp (S_full - S' i) ψ'))
          (applyOp (S' i) (applyOp (commutator U_full P_full) ψ'))]
    have hPX_symm (P : Matrix ιA ιA ℂ) (Q : Matrix ιA ιA ℂ)
        (h : ‖applyOp (commutator Q P ⊗ₖ (1 : Matrix ιB ιB ℂ)) ψ‖ ≤ ε) :
        ‖applyOp (commutator P Q ⊗ₖ (1 : Matrix ιB ιB ℂ)) ψ‖ ≤ ε := by
      have hneg : commutator P Q = - commutator Q P := by simp [commutator_eq]
      simpa [hneg, neg_kronecker, applyOp_neg, norm_neg] using h
    refine ⟨?_, ?_⟩
    · have hX' : X'_A j = X_A j ⊗ₖ (1 : Matrix (Fin n → Bool) _ ℂ) := by
        dsimp only [X'_A, U_A]
        rw [liftAncOp_conjTranspose, ← liftAncOp_kronecker, liftAncOp_mul, liftAncOp_mul,
          psiSwapU_conj_pauliX (hXA j) (hZA j) (hantiA j), liftAncOp_kronecker, qubitOp_one]
      rw [hX']
      exact hP_bound (X_A j) (hXA j) (hPX_symm _ _ (hcommA_XX i j hij))
        (hPX_symm _ _ (hcommA_ZX i j hij))
    · let QZ : Matrix ((ιA × (Fin n → Bool)) × (Fin n → Bool × Bool))
          ((ιA × (Fin n → Bool)) × (Fin n → Bool × Bool)) ℂ :=
        ((1 : Matrix ιA ιA ℂ) ⊗ₖ qubitOp n j pauliZ) ⊗ₖ
          (1 : Matrix (Fin n → Bool × Bool) (Fin n → Bool × Bool) ℂ)
      have hZ' : Z'_A j ⊗ₖ (1 : Matrix (Fin n → Bool × Bool) _ ℂ) =
          ((Z_A j ⊗ₖ (1 : Matrix (Fin n → Bool) _ ℂ)) ⊗ₖ 1) * QZ := by
        dsimp only [Z'_A, U_A]
        rw [liftAncOp_conjTranspose, ← liftAncOp_kronecker, liftAncOp_mul, liftAncOp_mul,
          psiSwapU_conj_pauliZ (hXA j) (hZA j), liftAncOp_kronecker]
        simp only [QZ, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
      have hQZ_self (p : (ιA × (Fin n → Bool)) × (Fin n → Bool × Bool)) :
          QZ p p = if p.1.2 j = true then -1 else 1 := by
        cases hxj : p.1.2 j <;> simp [QZ, kroneckerMap_apply, qubitOp_apply, pauliZ_apply, hxj]
      have hQZ_ne {p q : (ιA × (Fin n → Bool)) × (Fin n → Bool × Bool)} (hpq : p ≠ q) :
          QZ p q = 0 := by
        simp only [QZ, kroneckerMap_apply, Matrix.one_apply, qubitOp_apply, pauliZ_apply]
        by_cases h1 : p.1.1 = q.1.1
        · by_cases h2 : ∀ k ≠ j, p.1.2 k = q.1.2 k
          · by_cases h3 : p.2 = q.2
            · have hxj : p.1.2 j ≠ q.1.2 j := fun h => hpq (Prod.ext (Prod.ext h1
                (funext fun k => if hk : k = j then hk ▸ h else h2 k hk)) h3)
              simp [hxj]
            · simp [h3]
          · simp [h2]
        · simp [h1]
      have hS_comm_QZ : S i * QZ = QZ * S i := by
        have hU_QZ : (U_A i ⊗ₖ (1 : Matrix (Fin n → Bool × Bool) _ ℂ)) * QZ =
            QZ * (U_A i ⊗ₖ 1) := by
          simp only [QZ, U_A, ← mul_kronecker_mul, Matrix.mul_one, liftAncOp_comm_ne hij]
        have hUh_QZ : ((U_A i)ᴴ ⊗ₖ (1 : Matrix (Fin n → Bool × Bool) _ ℂ)) * QZ =
            QZ * ((U_A i)ᴴ ⊗ₖ 1) := by
          simp only [QZ, U_A, liftAncOp_conjTranspose, ← mul_kronecker_mul, Matrix.mul_one,
            liftAncOp_comm_ne hij]
        have hSW_QZ : psiSwapAnc1 n ιA i * QZ = QZ * psiSwapAnc1 n ιA i := by
          ext ⟨⟨a1, x1⟩, y1⟩ ⟨⟨a2, x2⟩, y2⟩
          rw [Matrix.mul_apply, Matrix.mul_apply,
            Finset.sum_eq_single ((a2, x2), y2), Finset.sum_eq_single ((a1, x1), y1)]
          · rw [hQZ_self, hQZ_self]
            by_cases hc : a1 = a2 ∧ (∀ k ≠ i, x1 k = x2 k) ∧ (∀ k ≠ i, y1 k = y2 k) ∧
                x1 i = (y2 i).1 ∧ (y1 i).1 = x2 i ∧ (y1 i).2 = (y2 i).2
            · have hxj : x1 j = x2 j := hc.2.1 j hij.symm
              simp only [psiSwapAnc1, hc]
              by_cases hx : x2 j = true
              · have hx1 : x1 j = true := hxj.trans hx
                simp [hx, hx1, mul_comm]
              · have hx1 : x1 j ≠ true := fun h => hx (hxj.symm.trans h)
                simp [hx, hx1, mul_comm]
            · simp [psiSwapAnc1, hc]
          · intro r _ hr; simp [hQZ_ne hr.symm]
          · intro hn; exact absurd (Finset.mem_univ _) hn
          · intro r _ hr; simp [hQZ_ne hr]
          · intro hn; exact absurd (Finset.mem_univ _) hn
        dsimp only [S]
        simp only [Matrix.mul_assoc, hU_QZ]
        rw [← Matrix.mul_assoc (psiSwapAnc1 n ιA i) QZ, hSW_QZ, Matrix.mul_assoc,
          ← Matrix.mul_assoc _ QZ, hUh_QZ, Matrix.mul_assoc]
      have hQZ_fix : applyOp (QZ ⊗ₖ (1 : Matrix ((ιB × (Fin n → Bool)) × (Fin n → Bool × Bool))
          ((ιB × (Fin n → Bool)) × (Fin n → Bool × Bool)) ℂ)) ψ' = ψ' := by
        ext p
        rw [applyOp_apply, mulVec, dotProduct, Finset.sum_eq_single p]
        · rw [kroneckerMap_apply, hQZ_self, Matrix.one_apply_eq, mul_one]
          by_cases h0 : p.1.1.2 = (fun _ => false) ∧ p.2.1.2 = (fun _ => false)
          · simp [h0.1]
          · simp [ψ', psiAncillaExtendedState, h0]
        · intro q _ hq
          by_cases h1 : p.1 = q.1
          · have h2 : p.2 ≠ q.2 := fun h => hq (Prod.ext h1 h).symm
            simp [kroneckerMap_apply, h2]
          · simp [kroneckerMap_apply, hQZ_ne h1]
        · intro hn; exact absurd (Finset.mem_univ _) hn
      let BB := (ιB × (Fin n → Bool)) × (Fin n → Bool × Bool)
      have hcomm_Z' : commutator (S i) (Z'_A j ⊗ₖ
            (1 : Matrix (Fin n → Bool × Bool) (Fin n → Bool × Bool) ℂ)) ⊗ₖ
          (1 : Matrix BB BB ℂ) =
          (commutator (S i) ((Z_A j ⊗ₖ (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) ⊗ₖ
            (1 : Matrix (Fin n → Bool × Bool) (Fin n → Bool × Bool) ℂ)) ⊗ₖ
            (1 : Matrix BB BB ℂ)) * (QZ ⊗ₖ (1 : Matrix BB BB ℂ)) := by
        rw [hZ']
        have hinner : commutator (S i)
            (((Z_A j ⊗ₖ (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) ⊗ₖ
              (1 : Matrix (Fin n → Bool × Bool) (Fin n → Bool × Bool) ℂ)) * QZ) =
            commutator (S i) ((Z_A j ⊗ₖ (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) ⊗ₖ
              (1 : Matrix (Fin n → Bool × Bool) (Fin n → Bool × Bool) ℂ)) * QZ := by
          simp only [commutator_eq, Matrix.sub_mul, Matrix.mul_assoc, hS_comm_QZ]
        rw [hinner, ← mul_kronecker_mul, Matrix.mul_one]
      rw [hcomm_Z', applyOp_mul, hQZ_fix]
      exact hP_bound (Z_A j) (hZA j) (hPX_symm _ _ (hcommA_XZ i j hij))
        (hPX_symm _ _ (hcommA_ZZ i j hij))
  exact ⟨hpart1, hpart2, hpart3⟩

end Papers.arxiv_1610_00771
