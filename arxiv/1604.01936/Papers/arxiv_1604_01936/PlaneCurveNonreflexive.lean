module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thanh Hoai Hoang, "Degeneration of Fermat
   hypersurfaces in positive characteristic", arXiv:1604.01936v1,
   https://arxiv.org/abs/1604.01936. Original paper copyright (c) 2016 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1604_01936.PlaneCurveGeometry
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

import PaperLib.AlgebraicGeometry.ProjectiveSpace.SmoothHypersurface
import Mathlib.RingTheory.Nullstellensatz

/-!
# Geometric Nonreflexivity of Projective Plane Curves (`arXiv:1604.01936`)

This module formalizes the general geometric definition of nonreflexivity for projective plane
curves `C = V(F) ⊂ ℙ²` (`IsNonreflexivePlaneCurve`), connects it to the `p`-th-power derivative
form condition `IsNonreflexivePlaneCurveForm` (`PlaneCurveGeometry.lean`), establishes its
Nullstellensatz characterization via the tangential Gauss `2 × 2` minors `tangentialGaussMinor`,
and proves positive and negative witnesses (`X_1`, `X_I`, characteristic-`2` smooth conics,
characteristic `≠ 2` smooth conics, and lines) supporting §5 (`Thesis.tex:680`) of Thanh Hoai Hoang,
*"Degeneration of Fermat hypersurfaces in positive characteristic"* (`arXiv:1604.01936`) under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_1604_01936.IsNonreflexivePlaneCurve`,
  `Papers.arxiv_1604_01936.isNonreflexivePlaneCurve_iff`:
  geometric nonreflexivity of `V(F) ⊂ ℙ²`: `F` is homogeneous of degree `d ≥ 2`, geometrically
  irreducible, and the differential of the Gauss map vanishes on `ker(∇F(x))` at every smooth
  `k̄`-point.
- `Papers.arxiv_1604_01936.isNonreflexivePlaneCurve_of_forall_pderiv_pow`,
  `Papers.arxiv_1604_01936.isNonreflexivePlaneCurve_of_isNonreflexivePlaneCurveForm`,
  `Papers.arxiv_1604_01936.isNonreflexivePlaneCurve_normalFormMatrix_two_one`,
  `Papers.arxiv_1604_01936.isNonreflexivePlaneCurve_fermat`:
  sufficiency of `IsNonreflexivePlaneCurveForm` and geometric nonreflexivity of `X_1` and `X_I`.
- `Papers.arxiv_1604_01936.isNonreflexivePlaneCurve_iff_of_isAlgClosed`,
  `Papers.arxiv_1604_01936.tangentialGaussMinor`,
  `Papers.arxiv_1604_01936.isNonreflexivePlaneCurve_iff_dvd_tangentialGaussMinor`:
  Nullstellensatz characterization via divisibility of `tangentialGaussMinor a b r s F`.
- `Papers.arxiv_1604_01936.isNonreflexivePlaneCurve_conic_char_two`,
  `Papers.arxiv_1604_01936.not_isNonreflexivePlaneCurveForm_conic_char_two`,
  `Papers.arxiv_1604_01936.not_isNonreflexivePlaneCurve_conic_ne_two`,
  `Papers.arxiv_1604_01936.not_isNonreflexivePlaneCurve_line`,
  `Papers.arxiv_1604_01936.isNonreflexivePlaneCurveForm_line`:
  separation from `IsNonreflexivePlaneCurveForm` via smooth conics and lines.
-/

public section

namespace Papers.arxiv_1604_01936

open AlgebraicGeometry MvPolynomial
open scoped LinearAlgebra.Projectivization

section GeometricNonreflexivity

/-- A plane curve form `F : MvPolynomial (Fin 3) k` defines a *nonreflexive* projective plane
curve `C = V(F) ⊂ ℙ²` over `k̄ = AlgebraicClosure k` if `F` is homogeneous of degree `d ≥ 2`,
geometrically irreducible, and at every smooth point `x ∈ V(F)_sm(k̄)` the differential of the
Gauss map `x ↦ [∇F(x)]` vanishes on `ker(∇F(x))` (`Thesis.tex:680`). -/
def IsNonreflexivePlaneCurve {k : Type*} [Field k] (F : MvPolynomial (Fin 3) k) : Prop :=
  (∃ d : ℕ, 2 ≤ d ∧ F.IsHomogeneous d) ∧
    Irreducible (F.map (algebraMap k (AlgebraicClosure k))) ∧
    ∀ x : ℙ (AlgebraicClosure k) (Fin 3 → AlgebraicClosure k),
      let F' := F.map (algebraMap k (AlgebraicClosure k))
      x ∈ F'.hypersurfaceLocus → (∃ i : Fin 3, eval x.rep (pderiv i F') ≠ 0) →
      ∀ v : Fin 3 → AlgebraicClosure k, (∑ j : Fin 3, eval x.rep (pderiv j F') * v j = 0) →
      ∃ c : AlgebraicClosure k,
        (fun i ↦ ∑ j : Fin 3, eval x.rep (pderiv j (pderiv i F')) * v j) =
          c • (fun i ↦ eval x.rep (pderiv i F'))

/-- Characterization of `IsNonreflexivePlaneCurve`. -/
theorem isNonreflexivePlaneCurve_iff {k : Type*} [Field k] (F : MvPolynomial (Fin 3) k) :
    IsNonreflexivePlaneCurve F ↔
      (∃ d : ℕ, 2 ≤ d ∧ F.IsHomogeneous d) ∧
        Irreducible (F.map (algebraMap k (AlgebraicClosure k))) ∧
        ∀ x : ℙ (AlgebraicClosure k) (Fin 3 → AlgebraicClosure k),
          let F' := F.map (algebraMap k (AlgebraicClosure k))
          x ∈ F'.hypersurfaceLocus → (∃ i : Fin 3, eval x.rep (pderiv i F') ≠ 0) →
          ∀ v : Fin 3 → AlgebraicClosure k,
            (∑ j : Fin 3, eval x.rep (pderiv j F') * v j = 0) →
            ∃ c : AlgebraicClosure k,
              (fun i ↦ ∑ j : Fin 3, eval x.rep (pderiv j (pderiv i F')) * v j) =
                c • (fun i ↦ eval x.rep (pderiv i F')) := Iff.rfl

/-- Sufficient condition: a geometrically irreducible homogeneous plane curve form of degree `d ≥ 2`
in characteristic `p` whose partial derivatives are `p`-th powers is geometrically nonreflexive. -/
theorem isNonreflexivePlaneCurve_of_forall_pderiv_pow {k : Type*} [Field k] (p : ℕ) [CharP k p]
    {F : MvPolynomial (Fin 3) k} (hdeg : ∃ d : ℕ, 2 ≤ d ∧ F.IsHomogeneous d)
    (hirr : Irreducible (F.map (algebraMap k (AlgebraicClosure k))))
    (hpd : ∀ i : Fin 3, ∃ g : MvPolynomial (Fin 3) k, pderiv i F = g ^ p) :
    IsNonreflexivePlaneCurve F := by
  refine ⟨hdeg, hirr, fun _ _ _ _ _ ↦ ⟨0, funext fun i ↦ ?_⟩⟩
  obtain ⟨g, hg⟩ := hpd i
  simp [MvPolynomial.pderiv_map, hg]

/-- Any geometrically irreducible homogeneous plane curve form of degree `d ≥ 2` in characteristic
`p` satisfying `IsNonreflexivePlaneCurveForm p F` is geometrically nonreflexive
(`IsNonreflexivePlaneCurve F`). -/
theorem isNonreflexivePlaneCurve_of_isNonreflexivePlaneCurveForm {k : Type*} [Field k]
    (p : ℕ) [CharP k p] {F : MvPolynomial (Fin 3) k}
    (hdeg : ∃ d : ℕ, 2 ≤ d ∧ F.IsHomogeneous d)
    (hirr : Irreducible (F.map (algebraMap k (AlgebraicClosure k))))
    (hform : IsNonreflexivePlaneCurveForm p F) :
    IsNonreflexivePlaneCurve F :=
  isNonreflexivePlaneCurve_of_forall_pderiv_pow p hdeg hirr
    ((isNonreflexivePlaneCurveForm_iff p F).mp hform)

/-- `X_1` (`normalFormMatrix k 2 1`) is geometrically nonreflexive when `q = p ^ e` (`0 < e`) in
characteristic `p` (`Thesis.tex:680`). -/
theorem isNonreflexivePlaneCurve_normalFormMatrix_two_one {k : Type*} [Field k] (p : ℕ)
    [Fact p.Prime] [CharP k p] {e : ℕ} (he : 0 < e) :
    IsNonreflexivePlaneCurve (hermitianPoly (p ^ e) (normalFormMatrix k 2 1)) := by
  have hq : 0 < p ^ e := pow_pos (Fact.out : p.Prime).pos e
  have hq2 : 2 ≤ p ^ e + 1 := Nat.succ_le_succ (Nat.one_le_pow e p (Fact.out : p.Prime).pos)
  refine isNonreflexivePlaneCurve_of_isNonreflexivePlaneCurveForm p ⟨p ^ e + 1, hq2,
    isHomogeneous_hermitianPoly _ _⟩ ?_ (isNonreflexivePlaneCurveForm_normalFormMatrix_two_one p he)
  have hmat : (normalFormMatrix k 2 1).map (algebraMap k (AlgebraicClosure k)) =
      normalFormMatrix (AlgebraicClosure k) 2 1 := by
    ext a b; simp only [Matrix.map_apply, normalFormMatrix_apply]; split_ifs <;> simp
  rw [map_hermitianPoly, hmat]
  exact irreducible_hermitianPoly_normalFormMatrix hq (n := 2) (s := 1) le_rfl (by decide)
    (by decide)

private lemma algebraMap_algebraicClosure_bijective (k : Type*) [Field k] [IsAlgClosed k] :
    Function.Bijective (algebraMap k (AlgebraicClosure k)) := by
  refine ⟨RingHom.injective _, fun z ↦ ?_⟩
  have hz : IsIntegral k z := Algebra.IsIntegral.isIntegral z
  let P : Polynomial k := minpoly k z
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_root P (minpoly.degree_pos hz).ne'
  obtain ⟨Q, hQ⟩ := Polynomial.dvd_iff_isRoot.mpr ha
  have hdeg : Polynomial.degree (Polynomial.X - Polynomial.C a) ≠ 0 := by
    rw [Polynomial.degree_X_sub_C]; decide
  rcases (minpoly.irreducible hz).isUnit_or_isUnit hQ with hu | hu
  · exact (Polynomial.not_isUnit_of_degree_pos _
      (by rw [Polynomial.degree_X_sub_C]; exact zero_lt_one) hu).elim
  · have haeval := congrArg (Polynomial.aeval z) hQ
    rw [minpoly.aeval, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C] at haeval
    exact ⟨a, (sub_eq_zero.mp ((mul_eq_zero.mp haeval.symm).resolve_right
      (hu.map (Polynomial.aeval z).toRingHom).ne_zero)).symm⟩

private lemma isNonreflexivePlaneCurve_congr_dir {k K : Type*} [Field k] [Field K]
    (e : k ≃+* K) {d : ℕ} (hd : 2 ≤ d) {F : MvPolynomial (Fin 3) k} (hF : F.IsHomogeneous d)
    (hK : ∀ x : ℙ K (Fin 3 → K), x ∈ (F.map e.toRingHom).hypersurfaceLocus →
      (∃ i : Fin 3, eval x.rep (pderiv i (F.map e.toRingHom)) ≠ 0) →
      ∀ v : Fin 3 → K, (∑ j : Fin 3, eval x.rep (pderiv j (F.map e.toRingHom)) * v j = 0) →
      ∃ c : K, (fun i ↦ ∑ j : Fin 3, eval x.rep (pderiv j (pderiv i (F.map e.toRingHom))) * v j) =
        c • (fun i ↦ eval x.rep (pderiv i (F.map e.toRingHom)))) :
    ∀ x : ℙ k (Fin 3 → k), x ∈ F.hypersurfaceLocus →
      (∃ i : Fin 3, eval x.rep (pderiv i F) ≠ 0) →
      ∀ v : Fin 3 → k, (∑ j : Fin 3, eval x.rep (pderiv j F) * v j = 0) →
      ∃ c : k, (fun i ↦ ∑ j : Fin 3, eval x.rep (pderiv j (pderiv i F)) * v j) =
        c • (fun i ↦ eval x.rep (pderiv i F)) := by
  have heval (y : Fin 3 → k) (G : MvPolynomial (Fin 3) k) :
      eval (fun i ↦ e (y i)) (G.map e.toRingHom) = e (eval y G) := by
    rw [MvPolynomial.eval_map]
    change eval₂ e.toRingHom (e ∘ y) G = e.toRingHom (eval₂ (RingHom.id k) y G)
    rw [MvPolynomial.hom_eval₂]; rfl
  have heval_pd (y : Fin 3 → k) (i : Fin 3) :
      eval (fun j ↦ e (y j)) (pderiv i (F.map e.toRingHom)) = e (eval y (pderiv i F)) := by
    rw [MvPolynomial.pderiv_map, heval]
  have heval_ppd (y : Fin 3 → k) (i j : Fin 3) :
      eval (fun r ↦ e (y r)) (pderiv j (pderiv i (F.map e.toRingHom))) =
        e (eval y (pderiv j (pderiv i F))) := by
    rw [MvPolynomial.pderiv_map, MvPolynomial.pderiv_map, heval]
  intro x hx ⟨i₀, hi₀⟩ v hv
  let vx : Fin 3 → K := fun i ↦ e (x.rep i)
  have hvx : vx ≠ 0 :=
    fun h0 ↦ x.rep_ne_zero (funext fun i ↦ e.injective (by simpa [vx] using congrFun h0 i))
  let x' : ℙ K (Fin 3 → K) := Projectivization.mk K vx hvx
  obtain ⟨u, hu⟩ := rep_mk_eq_smul K hvx
  have hx'_mem : x' ∈ (F.map e.toRingHom).hypersurfaceLocus := by
    rw [mk_mem_hypersurfaceLocus_iff (hF.map e.toRingHom), heval,
      (mem_hypersurfaceLocus_iff_eval_rep hF x).mp hx, map_zero]
  have hpd_scale (i : Fin 3) :
      eval x'.rep (pderiv i (F.map e.toRingHom)) = u.1 ^ (d - 1) * e (eval x.rep (pderiv i F)) := by
    rw [hu, eval_pderiv_smul_of_isHomogeneous (hF.map e.toRingHom) u.1 u.ne_zero vx i, heval_pd]
  have hppd_scale (i j : Fin 3) :
      eval x'.rep (pderiv j (pderiv i (F.map e.toRingHom))) =
        u.1 ^ (d - 2) * e (eval x.rep (pderiv j (pderiv i F))) := by
    rw [hu, eval_pderiv_smul_of_isHomogeneous (hF.map e.toRingHom).pderiv u.1 u.ne_zero vx j,
      heval_ppd, Nat.sub_sub]
  have hx'_sm : ∃ i : Fin 3, eval x'.rep (pderiv i (F.map e.toRingHom)) ≠ 0 := by
    refine ⟨i₀, ?_⟩
    rw [hpd_scale]
    exact mul_ne_zero (pow_ne_zero _ u.ne_zero) (by simpa using e.injective.ne hi₀)
  let v' : Fin 3 → K := fun i ↦ e (v i)
  have hv' : ∑ j : Fin 3, eval x'.rep (pderiv j (F.map e.toRingHom)) * v' j = 0 := by
    simp_rw [hpd_scale, mul_assoc, ← Finset.mul_sum]
    have hsum : ∑ j : Fin 3, e (eval x.rep (pderiv j F)) * v' j = 0 := by
      change ∑ j : Fin 3, e (eval x.rep (pderiv j F)) * e (v j) = 0
      simp_rw [← map_mul, ← map_sum, hv, map_zero]
    rw [hsum, mul_zero]
  obtain ⟨c', hc'⟩ := hK x' hx'_mem hx'_sm v' hv'
  refine ⟨e.symm (c' * u.1), funext fun i ↦ e.injective ?_⟩
  have hi := congrFun hc' i
  simp only [hppd_scale, mul_assoc, ← Finset.mul_sum, Pi.smul_apply, smul_eq_mul, hpd_scale] at hi
  have hsum_e : ∑ j : Fin 3, e (eval x.rep (pderiv j (pderiv i F))) * v' j =
      e (∑ j : Fin 3, eval x.rep (pderiv j (pderiv i F)) * v j) := by
    change ∑ j : Fin 3, e (eval x.rep (pderiv j (pderiv i F))) * e (v j) = _
    simp_rw [← map_mul, ← map_sum]
  rw [hsum_e] at hi
  have hpow : u.1 ^ (d - 1) = u.1 ^ (d - 2) * u.1 := by
    conv_lhs => rw [show d - 1 = (d - 2) + 1 by omega, pow_succ]
  rw [hpow] at hi
  have hi' : u.1 ^ (d - 2) * e (∑ j : Fin 3, eval x.rep (pderiv j (pderiv i F)) * v j) =
      u.1 ^ (d - 2) * (c' * u.1 * e (eval x.rep (pderiv i F))) := by
    rw [hi]; ring
  have hcancel := mul_left_cancel₀ (pow_ne_zero _ u.ne_zero) hi'
  simpa [Pi.smul_apply, smul_eq_mul, map_mul] using hcancel

private lemma isNonreflexivePlaneCurve_congr_ringEquiv {k K : Type*} [Field k] [Field K]
    (e : k ≃+* K) {d : ℕ} (hd : 2 ≤ d) {F : MvPolynomial (Fin 3) k} (hF : F.IsHomogeneous d) :
    (∀ x : ℙ K (Fin 3 → K), x ∈ (F.map e.toRingHom).hypersurfaceLocus →
      (∃ i : Fin 3, eval x.rep (pderiv i (F.map e.toRingHom)) ≠ 0) →
      ∀ v : Fin 3 → K, (∑ j : Fin 3, eval x.rep (pderiv j (F.map e.toRingHom)) * v j = 0) →
      ∃ c : K, (fun i ↦ ∑ j : Fin 3, eval x.rep (pderiv j (pderiv i (F.map e.toRingHom))) * v j) =
        c • (fun i ↦ eval x.rep (pderiv i (F.map e.toRingHom)))) ↔
    (∀ x : ℙ k (Fin 3 → k), x ∈ F.hypersurfaceLocus →
      (∃ i : Fin 3, eval x.rep (pderiv i F) ≠ 0) →
      ∀ v : Fin 3 → k, (∑ j : Fin 3, eval x.rep (pderiv j F) * v j = 0) →
      ∃ c : k, (fun i ↦ ∑ j : Fin 3, eval x.rep (pderiv j (pderiv i F)) * v j) =
        c • (fun i ↦ eval x.rep (pderiv i F))) := by
  refine ⟨isNonreflexivePlaneCurve_congr_dir e hd hF, fun hk ↦ ?_⟩
  have hmap_back : ((F.map e.toRingHom).map e.symm.toRingHom) = F := by
    rw [MvPolynomial.map_map]; convert MvPolynomial.map_id F; ext x; simp
  have hback := isNonreflexivePlaneCurve_congr_dir e.symm hd (hF.map e.toRingHom)
  rw [hmap_back] at hback; exact hback hk

private lemma irreducible_map_ringEquiv {R S : Type*} [CommSemiring R] [CommSemiring S]
    (e : R ≃+* S) (x : R) : Irreducible (e x) ↔ Irreducible x := by
  constructor
  · intro h
    refine ⟨fun hu ↦ h.not_isUnit (hu.map e.toRingHom), fun a b hab ↦ ?_⟩
    have heab : e x = e a * e b := by rw [hab, map_mul]
    rcases h.isUnit_or_isUnit heab with ha | hb
    · exact Or.inl (by simpa using ha.map e.symm.toRingHom)
    · exact Or.inr (by simpa using hb.map e.symm.toRingHom)
  · intro h
    refine ⟨fun hu ↦ h.not_isUnit (by simpa using hu.map e.symm.toRingHom), fun a b hab ↦ ?_⟩
    have hxab : x = e.symm a * e.symm b := by
      have h1 := congrArg e.symm hab; simpa [map_mul] using h1
    rcases h.isUnit_or_isUnit hxab with ha | hb
    · exact Or.inl (by simpa using ha.map e.toRingHom)
    · exact Or.inr (by simpa using hb.map e.toRingHom)

/-- Over an algebraically closed field `k`, `IsNonreflexivePlaneCurve F` is equivalent to the
direct `k`-point condition without passing to `AlgebraicClosure k`. -/
theorem isNonreflexivePlaneCurve_iff_of_isAlgClosed {k : Type*} [Field k] [IsAlgClosed k]
    (F : MvPolynomial (Fin 3) k) :
    IsNonreflexivePlaneCurve F ↔
      (∃ d : ℕ, 2 ≤ d ∧ F.IsHomogeneous d) ∧ Irreducible F ∧
        ∀ x : ℙ k (Fin 3 → k),
          x ∈ F.hypersurfaceLocus → (∃ i : Fin 3, eval x.rep (pderiv i F) ≠ 0) →
          ∀ v : Fin 3 → k, (∑ j : Fin 3, eval x.rep (pderiv j F) * v j = 0) →
          ∃ c : k, (fun i ↦ ∑ j : Fin 3, eval x.rep (pderiv j (pderiv i F)) * v j) =
            c • (fun i ↦ eval x.rep (pderiv i F)) := by
  let e : k ≃+* AlgebraicClosure k :=
    RingEquiv.ofBijective (algebraMap k (AlgebraicClosure k))
      (algebraMap_algebraicClosure_bijective k)
  let eqv : MvPolynomial (Fin 3) k ≃+* MvPolynomial (Fin 3) (AlgebraicClosure k) :=
    MvPolynomial.mapEquiv (Fin 3) e
  have hmap : F.map (algebraMap k (AlgebraicClosure k)) = F.map e.toRingHom :=
    congrArg (fun φ ↦ F.map φ) (RingHom.ext fun _ ↦ rfl)
  have hirr : Irreducible (F.map (algebraMap k (AlgebraicClosure k))) ↔ Irreducible F := by
    rw [hmap]
    exact irreducible_map_ringEquiv eqv F
  rw [isNonreflexivePlaneCurve_iff, hirr, hmap]
  exact and_congr_right fun ⟨_, hd, hF⟩ ↦ and_congr_right fun _ ↦
    isNonreflexivePlaneCurve_congr_ringEquiv e hd hF

/-- The tangential Gauss `2 × 2` minor polynomial
`((∂_a ∂_r F)(∂_b F) - (∂_b ∂_r F)(∂_a F))(∂_s F) -`
`((∂_a ∂_s F)(∂_b F) - (∂_b ∂_s F)(∂_a F))(∂_r F)`,
whose divisibility by `F` characterizes geometric nonreflexivity in every characteristic. -/
noncomputable def tangentialGaussMinor {k : Type*} [CommRing k] (a b r s : Fin 3)
    (F : MvPolynomial (Fin 3) k) : MvPolynomial (Fin 3) k :=
  (pderiv a (pderiv r F) * pderiv b F - pderiv b (pderiv r F) * pderiv a F) * pderiv s F -
    (pderiv a (pderiv s F) * pderiv b F - pderiv b (pderiv s F) * pderiv a F) * pderiv r F

/-- Definitional unfolding of `tangentialGaussMinor`. -/
theorem tangentialGaussMinor_def {k : Type*} [CommRing k] (a b r s : Fin 3)
    (F : MvPolynomial (Fin 3) k) :
    tangentialGaussMinor a b r s F =
      (pderiv a (pderiv r F) * pderiv b F - pderiv b (pderiv r F) * pderiv a F) * pderiv s F -
        (pderiv a (pderiv s F) * pderiv b F - pderiv b (pderiv s F) * pderiv a F) * pderiv r F :=
  by rfl

/-- Nullstellensatz characterization: over an algebraically closed field `k`, `F` defines a
geometrically nonreflexive plane curve iff `F` is homogeneous of degree `d ≥ 2`, irreducible, and
divides `tangentialGaussMinor a b r s F` for all `a, b, r, s : Fin 3`. -/
theorem isNonreflexivePlaneCurve_iff_dvd_tangentialGaussMinor {k : Type*} [Field k]
    [IsAlgClosed k] (F : MvPolynomial (Fin 3) k) :
    IsNonreflexivePlaneCurve F ↔
      (∃ d : ℕ, 2 ≤ d ∧ F.IsHomogeneous d) ∧ Irreducible F ∧
        ∀ a b r s : Fin 3, F ∣ tangentialGaussMinor a b r s F := by
  rw [isNonreflexivePlaneCurve_iff_of_isAlgClosed]
  refine and_congr_right fun ⟨d, hd, hF⟩ ↦ and_congr_right fun hirr ↦ ⟨fun hNR a b r s ↦ ?_,
      fun hdvd x hx ⟨i₀, hi₀⟩ v hv ↦ ?_⟩
  · have hrad : (Ideal.span ({F} : Set (MvPolynomial (Fin 3) k))).IsRadical :=
      ((Ideal.span_singleton_prime hirr.ne_zero).mpr
        (UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr)).isRadical
    rw [← Ideal.mem_span_singleton, ← hrad.radical,
      ← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := k),
      MvPolynomial.mem_vanishingIdeal_iff]
    intro y hy
    have hyF : eval y F = 0 := MvPolynomial.mem_zeroLocus_iff.mp hy F (Ideal.subset_span rfl)
    by_cases hy0 : y = 0
    · subst hy0
      have hpd0 (i : Fin 3) : constantCoeff (pderiv i F) = 0 :=
        (hF.pderiv (i := i)).coeff_eq_zero (by simp; omega)
      simp [tangentialGaussMinor, hpd0]
    · by_cases hsm : ∃ i : Fin 3, eval y (pderiv i F) ≠ 0
      · let x : ℙ k (Fin 3 → k) := Projectivization.mk k y hy0
        obtain ⟨u, hu⟩ := rep_mk_eq_smul k hy0
        have hx_mem : x ∈ F.hypersurfaceLocus := (mk_mem_hypersurfaceLocus_iff hF y hy0).mpr hyF
        have hx_sm : ∃ i : Fin 3, eval x.rep (pderiv i F) ≠ 0 := by
          obtain ⟨i, hi⟩ := hsm; refine ⟨i, ?_⟩
          rw [hu, eval_pderiv_smul_of_isHomogeneous hF u.1 u.ne_zero y i]
          exact mul_ne_zero (pow_ne_zero _ u.ne_zero) hi
        let v : Fin 3 → k :=
          Pi.single a (eval x.rep (pderiv b F)) - Pi.single b (eval x.rep (pderiv a F))
        have hv : ∑ j : Fin 3, eval x.rep (pderiv j F) * v j = 0 := by
          simp only [v, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, Pi.single_apply, mul_ite,
            mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
        obtain ⟨c, hc⟩ := hNR x hx_mem hx_sm v hv
        have hcomp (i : Fin 3) : eval x.rep (pderiv a (pderiv i F)) * eval x.rep (pderiv b F) -
            eval x.rep (pderiv b (pderiv i F)) * eval x.rep (pderiv a F) =
            c * eval x.rep (pderiv i F) := by
          have hi := congrFun hc i
          simp only [v, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, Pi.single_apply, mul_ite,
            mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hi
          simpa [Pi.smul_apply, smul_eq_mul] using hi
        have hmx : eval x.rep (tangentialGaussMinor a b r s F) = 0 := by
          simp only [tangentialGaussMinor, map_sub, map_mul, hcomp r, hcomp s]; ring
        have hscale (i j : Fin 3) :
            eval x.rep (pderiv j (pderiv i F)) = u.1 ^ (d - 2) * eval y (pderiv j (pderiv i F)) :=
          by rw [hu, eval_pderiv_smul_of_isHomogeneous hF.pderiv u.1 u.ne_zero y j, Nat.sub_sub]
        have hgscale (i : Fin 3) :
            eval x.rep (pderiv i F) = u.1 ^ (d - 1) * eval y (pderiv i F) := by
          rw [hu, eval_pderiv_smul_of_isHomogeneous hF u.1 u.ne_zero y i]
        have hrel : eval x.rep (tangentialGaussMinor a b r s F) =
            (u.1 ^ (d - 2) * (u.1 ^ (d - 1)) ^ 2) *
              eval y (tangentialGaussMinor a b r s F) := by
          simp only [tangentialGaussMinor, map_sub, map_mul, hscale, hgscale]; ring
        rw [hmx] at hrel
        exact (mul_eq_zero.mp hrel.symm).resolve_left
          (mul_ne_zero (pow_ne_zero _ u.ne_zero) (pow_ne_zero _ (pow_ne_zero _ u.ne_zero)))
      · push Not at hsm
        simp [tangentialGaussMinor, hsm]
  · let g : Fin 3 → k := fun i ↦ eval x.rep (pderiv i F)
    let H : Fin 3 → Fin 3 → k := fun i j ↦ eval x.rep (pderiv j (pderiv i F))
    have hxF : eval x.rep F = 0 := (mem_hypersurfaceLocus_iff_eval_rep hF x).mp hx
    have hminor (a b r s : Fin 3) :
        (H r a * g b - H r b * g a) * g s = (H s a * g b - H s b * g a) * g r := by
      obtain ⟨q, hq⟩ := hdvd a b r s
      have hev := congrArg (eval x.rep) hq
      rw [map_mul, hxF, zero_mul] at hev
      simp only [tangentialGaussMinor, map_sub, map_mul] at hev
      exact sub_eq_zero.mp hev
    let c : k := (∑ a : Fin 3, v a * (H i₀ a * g i₀ - H i₀ i₀ * g a)) / (g i₀ ^ 2)
    refine ⟨c, funext fun r ↦ ?_⟩
    have hmul : g i₀ ^ 2 * ∑ a : Fin 3, H r a * v a = g i₀ ^ 2 * (c * g r) := by
      dsimp only [c]
      rw [← mul_assoc, mul_div_cancel₀ _ (pow_ne_zero 2 hi₀), Finset.mul_sum]
      have hsub0 : ∑ a : Fin 3, v a * (H r i₀ * g a * g i₀) = 0 := by
        have hrew : (∑ a : Fin 3, v a * (H r i₀ * g a * g i₀)) =
            (H r i₀ * g i₀) * ∑ a : Fin 3, g a * v a := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ ↦ by ring
        rw [hrew, hv, mul_zero]
      calc ∑ a : Fin 3, g i₀ ^ 2 * (H r a * v a)
          = ∑ a : Fin 3, v a * (H r a * g i₀ * g i₀) - ∑ a : Fin 3, v a * (H r i₀ * g a * g i₀) :=
            by rw [hsub0, sub_zero]; exact Finset.sum_congr rfl fun a _ ↦ by ring
        _ = ∑ a : Fin 3, v a * ((H r a * g i₀ - H r i₀ * g a) * g i₀) := by
            rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun a _ ↦ by ring
        _ = ∑ a : Fin 3, v a * ((H i₀ a * g i₀ - H i₀ i₀ * g a) * g r) := by
            exact Finset.sum_congr rfl fun a _ ↦ by rw [hminor a i₀ r i₀]
        _ = (∑ a : Fin 3, v a * (H i₀ a * g i₀ - H i₀ i₀ * g a)) * g r := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ ↦ (mul_assoc _ _ _).symm
    exact mul_left_cancel₀ (pow_ne_zero 2 hi₀) hmul

/-- A projective line (`X 0 = 0`) is NOT nonreflexive, because its degree is `1 < 2`. -/
theorem not_isNonreflexivePlaneCurve_line {k : Type*} [Field k] :
    ¬ IsNonreflexivePlaneCurve (X 0 : MvPolynomial (Fin 3) k) := by
  rw [isNonreflexivePlaneCurve_iff]
  rintro ⟨⟨d, hd, hhom⟩, -, -⟩
  have h1 := hhom.totalDegree (X_ne_zero 0)
  rw [totalDegree_X] at h1; omega

/-- Every partial derivative of the line `X 0` is a `p`-th power (`IsNonreflexivePlaneCurveForm p`),
even though `X 0` is not a nonreflexive plane curve (`¬ IsNonreflexivePlaneCurve`). -/
theorem isNonreflexivePlaneCurveForm_line {k : Type*} [CommSemiring k] {p : ℕ} (hp : p ≠ 0) :
    IsNonreflexivePlaneCurveForm p (X 0 : MvPolynomial (Fin 3) k) := by
  rw [isNonreflexivePlaneCurveForm_iff]
  intro i; fin_cases i
  · exact ⟨1, by simp [pderiv_X]⟩
  · exact ⟨0, by simp [pderiv_X, zero_pow hp]⟩
  · exact ⟨0, by simp [pderiv_X, zero_pow hp]⟩

private lemma irreducible_conic_form {K : Type*} [Field K] :
    Irreducible (X 0 * X 1 + X 2 ^ 2 : MvPolynomial (Fin 3) K) := by
  let e : MvPolynomial (Fin 3) K ≃+* Polynomial (MvPolynomial (Fin 2) K) :=
    MvPolynomial.finSuccEquiv K 2
  rw [← irreducible_map_ringEquiv e]
  have heq : e (X 0 * X 1 + X 2 ^ 2) =
      Polynomial.C (X (0 : Fin 2) : MvPolynomial (Fin 2) K) * Polynomial.X +
        Polynomial.C ((X (1 : Fin 2) : MvPolynomial (Fin 2) K) ^ 2) := by
    have hX0 : e (X (0 : Fin 3)) = Polynomial.X := MvPolynomial.finSuccEquiv_X_zero
    have hX1 : e (X (1 : Fin 3)) = Polynomial.C (X (0 : Fin 2)) :=
      MvPolynomial.finSuccEquiv_X_succ (R := K) (j := 0)
    have hX2 : e (X (2 : Fin 3)) = Polynomial.C (X (1 : Fin 2)) :=
      MvPolynomial.finSuccEquiv_X_succ (R := K) (j := 1)
    rw [map_add, map_mul, map_pow, hX0, hX1, hX2, mul_comm, ← map_pow]
  rw [heq]
  have hdeg : (Polynomial.C (X (0 : Fin 2) : MvPolynomial (Fin 2) K) * Polynomial.X +
      Polynomial.C ((X (1 : Fin 2) : MvPolynomial (Fin 2) K) ^ 2)).natDegree = 1 := by
    rw [Polynomial.natDegree_add_C, Polynomial.natDegree_C_mul_X _ (X_ne_zero 0)]
  have hne0 : (Polynomial.C (X (0 : Fin 2) : MvPolynomial (Fin 2) K) * Polynomial.X +
      Polynomial.C ((X (1 : Fin 2) : MvPolynomial (Fin 2) K) ^ 2)) ≠ 0 := fun h0 ↦ by
    have := congrArg (Polynomial.eval 1) h0
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      mul_one, Polynomial.eval_zero] at this
    have hev := congrArg (eval ![1, (0 : K)]) this
    simp at hev
  have hunit_of_deg0 (P Q : Polynomial (MvPolynomial (Fin 2) K))
      (hPQ : Polynomial.C (X (0 : Fin 2) : MvPolynomial (Fin 2) K) * Polynomial.X +
        Polynomial.C ((X (1 : Fin 2) : MvPolynomial (Fin 2) K) ^ 2) = P * Q)
      (hP0 : P.natDegree = 0) : IsUnit P := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero hP0] at hPQ ⊢
    have hcoeff1 : (X (0 : Fin 2) : MvPolynomial (Fin 2) K) = P.coeff 0 * Q.coeff 1 := by
      have h1 := congrArg (fun f ↦ f.coeff 1) hPQ
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one,
        Polynomial.coeff_C_succ, add_zero] at h1
      exact h1
    have hcoeff0 : (X (1 : Fin 2) : MvPolynomial (Fin 2) K) ^ 2 = P.coeff 0 * Q.coeff 0 := by
      have h0 := congrArg (fun f ↦ f.coeff 0) hPQ
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_zero, mul_zero,
        Polynomial.coeff_C_zero, zero_add] at h0
      exact h0
    have hdvd0 : P.coeff 0 ∣ (X (0 : Fin 2) : MvPolynomial (Fin 2) K) := ⟨Q.coeff 1, hcoeff1⟩
    obtain ⟨u, hu⟩ := hdvd0
    rcases (MvPolynomial.prime_X :
        Prime (X (0 : Fin 2) : MvPolynomial (Fin 2) K)).irreducible.isUnit_or_isUnit hu with
      hPr | hu_unit
    · exact hPr.map Polynomial.C
    · obtain ⟨w, hw⟩ := hu_unit.exists_right_inv
      have hX0_dvd : (X (0 : Fin 2) : MvPolynomial (Fin 2) K) ∣ P.coeff 0 :=
        ⟨w, by rw [hu, mul_assoc, hw, mul_one]⟩
      have hX0_dvd_sq :
          (X (0 : Fin 2) : MvPolynomial (Fin 2) K) ∣ (X 1 : MvPolynomial (Fin 2) K) ^ 2 :=
        hX0_dvd.trans ⟨Q.coeff 0, hcoeff0⟩
      obtain ⟨s, hs⟩ := (MvPolynomial.prime_X :
        Prime (X (0 : Fin 2) : MvPolynomial (Fin 2) K)).dvd_of_dvd_pow hX0_dvd_sq
      have hev := congrArg (eval ![(0 : K), 1]) hs
      simp at hev
  refine ⟨fun hu ↦ by have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega, fun P Q hPQ ↦ ?_⟩
  have hP0 : P ≠ 0 := fun h0 ↦ hne0 (by rw [hPQ, h0, zero_mul])
  have hQ0 : Q ≠ 0 := fun h0 ↦ hne0 (by rw [hPQ, h0, mul_zero])
  have hsum : P.natDegree + Q.natDegree = 1 := by
    rw [← Polynomial.natDegree_mul hP0 hQ0, ← hPQ, hdeg]
  have hcases : P.natDegree = 0 ∨ Q.natDegree = 0 := by omega
  rcases hcases with hP | hQ
  · exact Or.inl (hunit_of_deg0 P Q hPQ hP)
  · exact Or.inr (hunit_of_deg0 Q P (by rw [hPQ, mul_comm]) hQ)

/-- A smooth conic `x₀ x₁ + x₂² = 0` in characteristic `2` IS geometrically nonreflexive
(even though its partial derivatives are not all `2`-nd powers). -/
theorem isNonreflexivePlaneCurve_conic_char_two {k : Type*} [Field k] [CharP k 2] :
    IsNonreflexivePlaneCurve (X 0 * X 1 + X 2 ^ 2 : MvPolynomial (Fin 3) k) := by
  rw [isNonreflexivePlaneCurve_iff]
  refine ⟨⟨2, le_refl 2, (isHomogeneous_X k 0 |>.mul (isHomogeneous_X k 1)).add
    ((isHomogeneous_X k 2).pow 2)⟩, ?_, fun x _ ⟨i₀, hi₀⟩ v hv ↦ ?_⟩
  · simpa [map_add, map_mul, map_pow] using irreducible_conic_form (K := AlgebraicClosure k)
  · have hmap : (X 0 * X 1 + X 2 ^ 2 : MvPolynomial (Fin 3) k).map
        (algebraMap k (AlgebraicClosure k)) = X 0 * X 1 + X 2 ^ 2 := by simp
    rw [hmap] at hi₀ hv ⊢
    have h2 : (2 : AlgebraicClosure k) = 0 :=
      (CharP.cast_eq_zero_iff (AlgebraicClosure k) 2 2).mpr dvd_rfl
    have h2M : (2 : MvPolynomial (Fin 3) (AlgebraicClosure k)) = 0 := by
      rw [← map_ofNat (MvPolynomial.C : AlgebraicClosure k →+* _) 2, h2, map_zero]
    have hpd (j : Fin 3) : pderiv j
        (X 0 * X 1 + X 2 ^ 2 : MvPolynomial (Fin 3) (AlgebraicClosure k)) = ![X 1, X 0, 0] j := by
      fin_cases j
      · simp [pderiv_X]
      · simp [pderiv_X]
      · simp [pderiv_X, h2M]
    have hx_ne : x.rep 1 ≠ 0 ∨ x.rep 0 ≠ 0 := by
      fin_cases i₀
      · exact Or.inl (by simpa [hpd] using hi₀)
      · exact Or.inr (by simpa [hpd] using hi₀)
      · rw [hpd] at hi₀; simp at hi₀
    have hdot : x.rep 1 * v 0 + x.rep 0 * v 1 = 0 := by
      simpa [Fin.sum_univ_three, hpd] using hv
    have hneg : ∀ a : AlgebraicClosure k, -a = a := fun a ↦
      (eq_neg_iff_add_eq_zero.mpr (by rw [← two_mul, h2, zero_mul])).symm
    rcases hx_ne with hx1 | hx0
    · refine ⟨v 1 / x.rep 1, funext fun i ↦ ?_⟩
      match i with
      | 0 => rw [Fin.sum_univ_three, hpd 0]; simp [pderiv_X, div_mul_cancel₀ _ hx1]
      | 1 =>
        suffices h : v 0 = v 1 / x.rep 1 * x.rep 0 by
          simpa [Fin.sum_univ_three, hpd 1, pderiv_X] using h
        rw [div_mul_eq_mul_div, eq_div_iff hx1]
        have hrel : x.rep 0 * v 1 = x.rep 1 * v 0 :=
          (eq_neg_of_add_eq_zero_right hdot).trans (hneg _)
        linear_combination -hrel
      | 2 => dsimp only [Pi.smul_apply, smul_eq_mul]; rw [hpd 2]; simp
    · refine ⟨v 0 / x.rep 0, funext fun i ↦ ?_⟩
      match i with
      | 0 =>
        suffices h : v 1 = v 0 / x.rep 0 * x.rep 1 by
          simpa [Fin.sum_univ_three, hpd 0, pderiv_X] using h
        rw [div_mul_eq_mul_div, eq_div_iff hx0]
        have hrel : x.rep 1 * v 0 = x.rep 0 * v 1 :=
          (eq_neg_of_add_eq_zero_left hdot).trans (hneg _)
        linear_combination -hrel
      | 1 => rw [Fin.sum_univ_three, hpd 1]; simp [pderiv_X, div_mul_cancel₀ _ hx0]
      | 2 => dsimp only [Pi.smul_apply, smul_eq_mul]; rw [hpd 2]; simp

/-- The smooth conic `x₀ x₁ + x₂² = 0` in characteristic `2` does NOT satisfy
`IsNonreflexivePlaneCurveForm 2`, because `∂(x₀ x₁ + x₂²)/∂x₀ = x₁` is not a square. -/
theorem not_isNonreflexivePlaneCurveForm_conic_char_two {k : Type*} [Field k] :
    ¬ IsNonreflexivePlaneCurveForm 2 (X 0 * X 1 + X 2 ^ 2 : MvPolynomial (Fin 3) k) := by
  rw [isNonreflexivePlaneCurveForm_iff]
  intro h
  obtain ⟨g, hg⟩ := h 0
  have h0 : pderiv (0 : Fin 3) (X 0 * X 1 + X 2 ^ 2 : MvPolynomial (Fin 3) k) = X 1 := by
    simp [pderiv_X]
  rw [h0] at hg
  have hev := congrArg (aeval (![0, Polynomial.X, 0] : Fin 3 → Polynomial k)) hg
  simp only [map_pow, aeval_X, Matrix.cons_val_one, Matrix.cons_val_zero] at hev
  have hdeg := congrArg Polynomial.natDegree hev
  rw [Polynomial.natDegree_X, Polynomial.natDegree_pow] at hdeg
  omega

/-- In characteristic `≠ 2`, the smooth conic `x₀ x₁ + x₂² = 0` is reflexive
(`¬ IsNonreflexivePlaneCurve`). -/
theorem not_isNonreflexivePlaneCurve_conic_ne_two {k : Type*} [Field k] (h2 : (2 : k) ≠ 0) :
    ¬ IsNonreflexivePlaneCurve (X 0 * X 1 + X 2 ^ 2 : MvPolynomial (Fin 3) k) := by
  rw [isNonreflexivePlaneCurve_iff]
  rintro ⟨-, -, hNR⟩
  have hmap : (X 0 * X 1 + X 2 ^ 2 : MvPolynomial (Fin 3) k).map
      (algebraMap k (AlgebraicClosure k)) = X 0 * X 1 + X 2 ^ 2 := by simp
  let x : ℙ (AlgebraicClosure k) (Fin 3 → AlgebraicClosure k) :=
    Projectivization.mk (AlgebraicClosure k) ![1, 0, 0] (fun h ↦ one_ne_zero (congrFun h 0))
  obtain ⟨u, hu⟩ := rep_mk_eq_smul (AlgebraicClosure k) (v := ![(1 : AlgebraicClosure k), 0, 0])
    (fun h ↦ one_ne_zero (congrFun h 0))
  have hxrep : x.rep = u.1 • ![1, 0, 0] := hu
  have hx : x ∈ ((X 0 * X 1 + X 2 ^ 2 : MvPolynomial (Fin 3) k).map
      (algebraMap k (AlgebraicClosure k))).hypersurfaceLocus := by
    rw [hmap, mk_mem_hypersurfaceLocus_iff ((isHomogeneous_X _ 0 |>.mul (isHomogeneous_X _ 1)).add
      ((isHomogeneous_X _ 2).pow 2))]
    simp
  have hpd1 : eval x.rep (pderiv 1 ((X 0 * X 1 + X 2 ^ 2 : MvPolynomial (Fin 3) k).map
      (algebraMap k (AlgebraicClosure k)))) ≠ 0 := by
    rw [hmap, hxrep]; simp [pderiv_X, u.ne_zero]
  have hv : ∑ j : Fin 3, eval x.rep (pderiv j ((X 0 * X 1 + X 2 ^ 2 :
      MvPolynomial (Fin 3) k).map (algebraMap k (AlgebraicClosure k)))) *
      (![0, 0, 1] : Fin 3 → AlgebraicClosure k) j = 0 := by
    rw [hmap, hxrep]; simp [Fin.sum_univ_three, pderiv_X]
  obtain ⟨c, hc⟩ := hNR x hx ⟨1, hpd1⟩ ![0, 0, 1] hv
  have h2eq := congrFun hc 2
  have h2K : (2 : AlgebraicClosure k) = 0 := by
    rw [hmap, hxrep] at h2eq
    simpa [Fin.sum_univ_three, pderiv_X] using h2eq
  exact h2 ((algebraMap k (AlgebraicClosure k)).injective (by rw [map_ofNat, map_zero, h2K]))

/-- The smooth Fermat curve `X_I : x₀^{q+1} + x₁^{q+1} + x₂^{q+1} = 0` (`q = p^e`, `0 < e`)
in characteristic `p` is geometrically nonreflexive. -/
theorem isNonreflexivePlaneCurve_fermat {k : Type*} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
    {e : ℕ} (he : 0 < e) :
    IsNonreflexivePlaneCurve (hermitianPoly (p ^ e) (1 : Matrix (Fin 3) (Fin 3) k)) := by
  have hpq : p ∣ p ^ e := dvd_pow_self p he.ne'
  have hq2 : 2 ≤ p ^ e + 1 := Nat.succ_le_succ (Nat.one_le_pow e p (Fact.out : p.Prime).pos)
  refine isNonreflexivePlaneCurve_of_forall_pderiv_pow p ⟨p ^ e + 1, hq2,
    isHomogeneous_hermitianPoly _ _⟩ ?_ (fun i ↦ ?_)
  · have hmat : (1 : Matrix (Fin 3) (Fin 3) k).map (algebraMap k (AlgebraicClosure k)) = 1 := by
      ext a b; simp [Matrix.one_apply]
    rw [map_hermitianPoly, hmat]
    have hsm := (isSmoothHypersurfaceForm_hermitianPoly_iff_rank_eq (k := AlgebraicClosure k)
      p he 1).mpr (Matrix.rank_of_det_ne_zero (A := (1 : Matrix (Fin 3) (Fin 3) _)) (by simp))
    exact TauCeti.AlgebraicGeometry.projectiveHypersurface.irreducible_of_smoothHypersurface
      (n := 1) (K := AlgebraicClosure k) (isHomogeneous_hermitianPoly (p ^ e) 1)
      (fun b hb hbG ↦ hsm.exists_pderiv_ne_zero hb (by simpa [aeval_eq_eval] using hbG))
      le_rfl (Nat.succ_pos _)
  · have hpe : p ^ e = p ^ (e - 1) * p := by
      conv_lhs => rw [show e = (e - 1) + 1 by omega, pow_succ]
    rw [pderiv_hermitianPoly hpq]
    refine ⟨X i ^ (p ^ (e - 1)), ?_⟩
    simp [Matrix.one_apply, ← pow_mul, ← hpe]

end GeometricNonreflexivity

end Papers.arxiv_1604_01936
