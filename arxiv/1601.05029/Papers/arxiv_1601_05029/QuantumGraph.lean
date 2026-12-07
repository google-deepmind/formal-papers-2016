module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeremy Tillay, "Spectra of Half-Infinite
   Quantum Graph Tubes", arXiv:1601.05029 (v2), https://arxiv.org/abs/1601.05029. Original paper
   copyright (c) 2016 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.MetricGraph.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_1601_05029.Defs
public import TauCeti.Analysis.Sobolev.W1p.Interval.Representative
public import TauCeti.Analysis.Sobolev.Wkp.Basic

import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Sobolev.W1p.Interval.Trace
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.LinearAlgebra.Matrix.Determinant.FinFour

/-!
# Square-Lattice Quantum Graph, Kirchhoff Symmetry, and Floquet-Bloch System

Formalization of `squareLatticeGraph`, Kirchhoff symmetry of `d^2/dx^2`, the Floquet-Bloch
fundamental-domain system (with counterexamples and disproofs of three literal formula typos in
`thesis.tex` and their repairs), and the tube periodicity condition from Jeremy Tillay's
*Spectra of Half-Infinite Quantum Graph Tubes* (`arXiv:1601.05029v2`), under standard Lean axioms.
-/

public section

namespace Papers.arxiv_1601_05029

open Complex Filter Matrix MeasureTheory
open scoped Interval

/-! ### 1. 2D Square Lattice Metric Graph -/

/-- Source vertex `(m, n)` of horizontal (`false`) or vertical (`true`) edge `((m, n), dir)`. -/
@[expose] def squareLatticeSrc (e : (ℤ × ℤ) × Bool) : ℤ × ℤ := e.1
theorem squareLatticeSrc_def : squareLatticeSrc = fun e : (ℤ × ℤ) × Bool ↦ e.1 := rfl
@[simp] theorem squareLatticeSrc_apply (e : (ℤ × ℤ) × Bool) : squareLatticeSrc e = e.1 := rfl

/-- Target vertex of `((m, n), dir)`: `(m + 1, n)` (`false`) or `(m, n - 1)` (`true`). -/
@[expose] def squareLatticeTgt (e : (ℤ × ℤ) × Bool) : ℤ × ℤ :=
  if e.2 then (e.1.1, e.1.2 - 1) else (e.1.1 + 1, e.1.2)
theorem squareLatticeTgt_def : squareLatticeTgt = fun e : (ℤ × ℤ) × Bool ↦
    if e.2 then (e.1.1, e.1.2 - 1) else (e.1.1 + 1, e.1.2) := rfl
@[simp] theorem squareLatticeTgt_apply (e : (ℤ × ℤ) × Bool) :
    squareLatticeTgt e = if e.2 then (e.1.1, e.1.2 - 1) else (e.1.1 + 1, e.1.2) := rfl

/-- The two-dimensional infinite square lattice quantum graph `Q` with unit edge lengths. -/
@[expose] noncomputable def squareLatticeGraph : MetricGraph (ℤ × ℤ) ((ℤ × ℤ) × Bool) Empty :=
  MetricGraph.ofEdgeLen squareLatticeSrc squareLatticeTgt (fun _ ↦ 1) (fun _ ↦ zero_lt_one)
    Empty.elim
theorem squareLatticeGraph_def : squareLatticeGraph = MetricGraph.ofEdgeLen squareLatticeSrc
    squareLatticeTgt (fun _ ↦ 1) (fun _ ↦ zero_lt_one) Empty.elim := rfl
@[simp] theorem squareLatticeGraph_src (e : (ℤ × ℤ) × Bool) :
    squareLatticeGraph.src e = squareLatticeSrc e := rfl
@[simp] theorem squareLatticeGraph_tgt (e : (ℤ × ℤ) × Bool) :
    squareLatticeGraph.tgt e = squareLatticeTgt e := rfl
@[simp] theorem squareLatticeGraph_edgeLen (e : (ℤ × ℤ) × Bool) :
    squareLatticeGraph.edgeLen e = 1 := rfl

/-- Explicit bijection between the incident half-edges at `v : ℤ × ℤ` and `Fin 4`. -/
def squareLatticeIncidEquiv (v : ℤ × ℤ) : squareLatticeGraph.IncidHalfEdge v ≃ Fin 4 where
  toFun | .outEdge e _ => if e.2 then 1 else 0 | .inEdge e _ => if e.2 then 3 else 2
        | .ray r _ => r.elim
  invFun
    | ⟨0, _⟩ => .outEdge (v, false) rfl | ⟨1, _⟩ => .outEdge (v, true) rfl
    | ⟨2, _⟩ => .inEdge ((v.1 - 1, v.2), false) (by simp [sub_add_cancel])
    | ⟨3, _⟩ => .inEdge ((v.1, v.2 + 1), true) (by simp [add_sub_cancel_right])
  left_inv h := by
    cases h with
    | outEdge e he => rcases e with ⟨⟨m, n⟩, d⟩; obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp he
                      cases d <;> rfl
    | inEdge e he => rcases e with ⟨⟨m, n⟩, d⟩; cases d
                     · obtain ⟨hm, rfl⟩ := Prod.ext_iff.mp he
                       obtain rfl : m = v.1 - 1 := eq_sub_of_add_eq hm; rfl
                     · obtain ⟨rfl, hn⟩ := Prod.ext_iff.mp he
                       obtain rfl : n = v.2 + 1 := eq_add_of_sub_eq hn; rfl
    | ray r _ => exact r.elim
  right_inv i := by fin_cases i <;> rfl

/-- Every vertex of `squareLatticeGraph` has degree `4`. -/
theorem squareLatticeGraph_vertexDegree (v : ℤ × ℤ) : squareLatticeGraph.vertexDegree v = 4 := by
  rw [MetricGraph.vertexDegree_def, Nat.card_congr (squareLatticeIncidEquiv v), Nat.card_fin]

/-! ### 2. Schrödinger Edge Eigenfunctions and Integration-by-Parts Kirchhoff Symmetry -/

/-- Plane-wave linear combination `x ↦ a * exp (I * k * x) + b * exp (-I * k * x)` on `ℝ`. -/
@[expose] noncomputable def planeWave (k a b : ℂ) (x : ℝ) : ℂ :=
  a * exp (I * k * x) + b * exp (-I * k * x)
theorem planeWave_def :
    planeWave = fun (k a b : ℂ) (x : ℝ) ↦ a * exp (I * k * x) + b * exp (-I * k * x) := rfl
@[simp] theorem planeWave_apply (k a b : ℂ) (x : ℝ) :
    planeWave k a b x = a * exp (I * k * x) + b * exp (-I * k * x) := rfl

private lemma hasDerivAt_cexp_const_mul_ofReal (c : ℂ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ exp (c * t)) (c * exp (c * x)) x := by
  simpa [mul_comm] using ((Complex.hasDerivAt_exp (c * x)).comp (x : ℂ)
    (by simpa using (hasDerivAt_id (x : ℂ)).const_mul c)).comp_ofReal

/-- First derivative of `planeWave k a b` at `x : ℝ`. -/
theorem hasDerivAt_planeWave (k a b : ℂ) (x : ℝ) : HasDerivAt (planeWave k a b)
    (a * (I * k * exp (I * k * x)) + b * (-I * k * exp (-I * k * x))) x :=
  (hasDerivAt_cexp_const_mul_ofReal (I * k) x).const_mul a |>.add
    ((hasDerivAt_cexp_const_mul_ofReal (-I * k) x).const_mul b)

/-- Second derivative and Schrödinger eigenvalue identity `-u''(x) = k^2 * u(x)` for
`u = planeWave k a b`. -/
theorem planeWave_second_deriv (k a b : ℂ) (x : ℝ) :
    HasDerivAt (deriv (planeWave k a b)) (-k ^ 2 * planeWave k a b x) x ∧
      -deriv (deriv (planeWave k a b)) x = k ^ 2 * planeWave k a b x := by
  have hsecond : HasDerivAt (deriv (planeWave k a b)) (-k ^ 2 * planeWave k a b x) x := by
    rw [show deriv (planeWave k a b) = fun t : ℝ ↦
        a * (I * k) * exp (I * k * t) + b * (-I * k) * exp (-I * k * t) from
        funext fun t ↦ by rw [(hasDerivAt_planeWave k a b t).deriv]; ring]
    convert (hasDerivAt_cexp_const_mul_ofReal (I * k) x).const_mul (a * (I * k)) |>.add
      ((hasDerivAt_cexp_const_mul_ofReal (-I * k) x).const_mul (b * (-I * k))) using 1
    rw [planeWave_apply]
    linear_combination -(a * exp (I * k * x) + b * exp (-I * k * x)) * k ^ 2 * I_sq
  exact ⟨hsecond, by rw [hsecond.deriv]; ring⟩

/-- Trigonometric linear combination `x ↦ A * sin (k * x) + B * cos (k * x)` on `ℝ`. -/
@[expose] noncomputable def trigWave (k A B : ℂ) (x : ℝ) : ℂ := A * sin (k * x) + B * cos (k * x)
theorem trigWave_def :
    trigWave = fun (k A B : ℂ) (x : ℝ) ↦ A * sin (k * x) + B * cos (k * x) := rfl
@[simp] theorem trigWave_apply (k A B : ℂ) (x : ℝ) :
    trigWave k A B x = A * sin (k * x) + B * cos (k * x) := rfl

/-- Pointwise change-of-basis identity between `planeWave k a b` and `trigWave k A B`. -/
theorem planeWave_eq_trigWave (k a b : ℂ) (x : ℝ) :
    planeWave k a b x = trigWave k (I * (a - b)) (a + b) x := by
  rw [planeWave_apply, trigWave_apply, Complex.sin, Complex.cos,
    show (k * (x : ℂ)) * I = I * k * x by ring, show -(k * (x : ℂ)) * I = -I * k * x by ring]
  linear_combination -((a - b) * (exp (-I * k * x) - exp (I * k * x)) / 2) * I_sq

/-- Linear isomorphism `(ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ)` from `(a, b)` to `(A, B)`. -/
@[expose] noncomputable def planeWaveTrigEquiv : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ) where
  toFun p := (I * (p.1 - p.2), p.1 + p.2)
  invFun q := ((q.2 - I * q.1) / 2, (q.2 + I * q.1) / 2)
  map_add' _ _ := by ext <;> dsimp <;> ring
  map_smul' _ _ := by ext <;> dsimp <;> ring
  left_inv p := by ext <;> dsimp <;> [linear_combination -(p.1 - p.2) / 2 * I_sq;
    linear_combination (p.1 - p.2) / 2 * I_sq]
  right_inv q := by ext <;> dsimp <;> [linear_combination -q.1 * I_sq; ring]
@[simp] theorem planeWaveTrigEquiv_apply (p : ℂ × ℂ) :
    planeWaveTrigEquiv p = (I * (p.1 - p.2), p.1 + p.2) := rfl
@[simp] theorem planeWaveTrigEquiv_symm_apply (q : ℂ × ℂ) :
    planeWaveTrigEquiv.symm q = ((q.2 - I * q.1) / 2, (q.2 + I * q.1) / 2) := rfl
theorem planeWave_eq_trig_apply (p : ℂ × ℂ) :
    planeWaveTrigEquiv p = (I * (p.1 - p.2), p.1 + p.2) := rfl
theorem planeWave_eq_trig_symm_apply (q : ℂ × ℂ) :
    planeWaveTrigEquiv.symm q = ((q.2 - I * q.1) / 2, (q.2 + I * q.1) / 2) := rfl

private lemma contDiff_two_deriv_data {w : ℝ → ℂ} (hw : ContDiff ℝ 2 w) :
    Continuous (deriv (deriv w)) ∧
      (∀ x ∈ [[(0 : ℝ), 1]], HasDerivWithinAt w (deriv w x) [[(0 : ℝ), 1]] x) ∧
      (∀ x ∈ [[(0 : ℝ), 1]], HasDerivWithinAt (deriv w) (deriv (deriv w) x) [[(0 : ℝ), 1]] x) :=
  ⟨(hw.deriv' (n := 1)).continuous_deriv (by simp),
    fun x _ ↦ (hw.differentiable (by simp) x).hasDerivAt.hasDerivWithinAt,
    fun x _ ↦ (hw.differentiable_deriv_two x).hasDerivAt.hasDerivWithinAt⟩

/-- Integration by parts on `[0, 1]` for `u'' * v - u * v''`. -/
theorem kirchhoff_integration_by_parts_edge {u v : ℝ → ℂ}
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) :
    ∫ x in (0 : ℝ)..1, deriv (deriv u) x * v x - u x * deriv (deriv v) x =
      (deriv u 1 * v 1 - deriv u 0 * v 0) - (deriv v 1 * u 1 - deriv v 0 * u 0) := by
  obtain ⟨hu'', hdu, hdu'⟩ := contDiff_two_deriv_data hu
  obtain ⟨hv'', hdv, hdv'⟩ := contDiff_two_deriv_data hv
  rw [intervalIntegral.integral_sub (f := fun x ↦ deriv (deriv u) x * v x)
      (g := fun x ↦ u x * deriv (deriv v) x)
      (hu''.mul hv.continuous).continuousOn.intervalIntegrable
      (hu.continuous.mul hv'').continuousOn.intervalIntegrable,
    show (∫ x in (0 : ℝ)..1, deriv (deriv u) x * v x) =
      ∫ x in (0 : ℝ)..1, v x * deriv (deriv u) x from
      intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _,
    intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt
      hdv hdu' (hv.continuous_deriv (by simp)).continuousOn.intervalIntegrable
      hu''.continuousOn.intervalIntegrable,
    intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt
      hdu hdv' (hu.continuous_deriv (by simp)).continuousOn.intervalIntegrable
      hv''.continuousOn.intervalIntegrable,
    show (∫ x in (0 : ℝ)..1, deriv v x * deriv u x) =
      ∫ x in (0 : ℝ)..1, deriv u x * deriv v x from
      intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _]; ring

/-- Kirchhoff vertex condition at vertex `(m, n) : ℤ × ℤ`. -/
@[expose] def HasKirchhoffAt (u : ((ℤ × ℤ) × Bool) → ℝ → ℂ) (m n : ℤ) : Prop :=
  u ((m, n), false) 0 = u ((m, n), true) 0 ∧ u ((m - 1, n), false) 1 = u ((m, n), false) 0 ∧
  u ((m, n + 1), true) 1 = u ((m, n), false) 0 ∧
  deriv (u ((m, n), false)) 0 + deriv (u ((m, n), true)) 0 -
    deriv (u ((m - 1, n), false)) 1 - deriv (u ((m, n + 1), true)) 1 = 0
theorem HasKirchhoffAt_iff (u : ((ℤ × ℤ) × Bool) → ℝ → ℂ) (m n : ℤ) :
    HasKirchhoffAt u m n ↔ u ((m, n), false) 0 = u ((m, n), true) 0 ∧
      u ((m - 1, n), false) 1 = u ((m, n), false) 0 ∧
      u ((m, n + 1), true) 1 = u ((m, n), false) 0 ∧
      deriv (u ((m, n), false)) 0 + deriv (u ((m, n), true)) 0 -
        deriv (u ((m - 1, n), false)) 1 - deriv (u ((m, n + 1), true)) 1 = 0 := Iff.rfl

/-- Kirchhoff vertex conditions at every vertex `(m, n) : ℤ × ℤ` of `squareLatticeGraph`. -/
@[expose] def HasKirchhoffCond (u : ((ℤ × ℤ) × Bool) → ℝ → ℂ) : Prop :=
  ∀ m n : ℤ, HasKirchhoffAt u m n
theorem HasKirchhoffCond_def :
    HasKirchhoffCond = fun u : ((ℤ × ℤ) × Bool) → ℝ → ℂ ↦ ∀ m n : ℤ, HasKirchhoffAt u m n := rfl
theorem HasKirchhoffCond_iff (u : ((ℤ × ℤ) × Bool) → ℝ → ℂ) :
    HasKirchhoffCond u ↔ ∀ m n : ℤ, HasKirchhoffAt u m n := Iff.rfl

private lemma sum_shift_eq (f : (ℤ × ℤ) → ℂ) (e e' : (ℤ × ℤ) → (ℤ × ℤ))
    (hee : ∀ p, e' (e p) = p) (hee' : ∀ p, e (e' p) = p) (P V : Finset (ℤ × ℤ)) (hPV : P ⊆ V)
    (hPeV : ∀ p ∈ P, e' p ∈ V) (hf : ∀ p ∉ P, f p = 0) : ∑ p ∈ V, f (e p) = ∑ p ∈ V, f p := by
  rw [show ∑ p ∈ V, f (e p) = ∑ p ∈ V.map ⟨e, fun x y h ↦ by simpa [hee] using congrArg e' h⟩,
      f p from by rw [Finset.sum_map]; rfl,
    ← Finset.sum_subset (fun p hp ↦ Finset.mem_map.mpr ⟨e' p, hPeV p hp, hee' p⟩)
      fun p _ hpP ↦ hf p hpP]
  exact Finset.sum_subset hPV fun p _ hpP ↦ hf p hpP

/-- Symmetry (formal self-adjointness) of `u ↦ u''` on finitely supported `C^2` functions on
`squareLatticeGraph` satisfying Kirchhoff vertex conditions. -/
theorem kirchhoff_schrodinger_symmetric {u v : ((ℤ × ℤ) × Bool) → ℝ → ℂ}
    (hu : ∀ e, ContDiff ℝ 2 (u e)) (hv : ∀ e, ContDiff ℝ 2 (v e))
    (huK : HasKirchhoffCond u) (hvK : HasKirchhoffCond v) (S : Finset ((ℤ × ℤ) × Bool))
    (hsuppU : ∀ e ∉ S, u e = 0) (hsuppV : ∀ e ∉ S, v e = 0) :
    ∑ e ∈ S, ∫ x in (0 : ℝ)..1, deriv (deriv (u e)) x * v e x =
      ∑ e ∈ S, ∫ x in (0 : ℝ)..1, deriv (deriv (v e)) x * u e x := by
  classical
  let g : ((ℤ × ℤ) × Bool) → ℂ := fun e ↦ deriv (u e) 1 * v e 1 - deriv (v e) 1 * u e 1
  let h : ((ℤ × ℤ) × Bool) → ℂ := fun e ↦ deriv (u e) 0 * v e 0 - deriv (v e) 0 * u e 0
  let P := S.image Prod.fst
  let V := P ∪ P.image (fun p ↦ (p.1 + 1, p.2)) ∪ P.image (fun p ↦ (p.1, p.2 - 1))
  have hg0 : ∀ e ∉ S, g e = 0 := fun e he ↦ by simp [g, hsuppU e he, hsuppV e he]
  have hh0 : ∀ e ∉ S, h e = 0 := fun e he ↦ by simp [h, hsuppU e he, hsuppV e he]
  have hPV : P ⊆ V := fun _ hp ↦ Finset.mem_union_left _ (Finset.mem_union_left _ hp)
  have hgF := sum_shift_eq (fun p ↦ g (p, false)) (fun p ↦ (p.1 - 1, p.2))
    (fun p ↦ (p.1 + 1, p.2)) (fun ⟨_, _⟩ ↦ by simp) (fun ⟨_, _⟩ ↦ by simp) P V hPV
    (fun p hp ↦ Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p, hp, rfl⟩)))
    (fun p hp ↦ hg0 (p, false) fun hs ↦ hp (Finset.mem_image.mpr ⟨_, hs, rfl⟩))
  have hgT := sum_shift_eq (fun p ↦ g (p, true)) (fun p ↦ (p.1, p.2 + 1))
    (fun p ↦ (p.1, p.2 - 1)) (fun ⟨_, _⟩ ↦ by simp) (fun ⟨_, _⟩ ↦ by simp) P V hPV
    (fun p hp ↦ Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p, hp, rfl⟩))
    (fun p hp ↦ hg0 (p, true) fun hs ↦ hp (Finset.mem_image.mpr ⟨_, hs, rfl⟩))
  have hint : ∀ e, (∫ x in (0 : ℝ)..1, deriv (deriv (u e)) x * v e x) -
      (∫ x in (0 : ℝ)..1, deriv (deriv (v e)) x * u e x) = g e - h e := fun e ↦ by
    rw [show (∫ x in (0 : ℝ)..1, deriv (deriv (v e)) x * u e x) =
        ∫ x in (0 : ℝ)..1, u e x * deriv (deriv (v e)) x from
        intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _,
      ← intervalIntegral.integral_sub (f := fun x ↦ deriv (deriv (u e)) x * v e x)
        (g := fun x ↦ u e x * deriv (deriv (v e)) x)
        ((contDiff_two_deriv_data (hu e)).1.mul (hv e).continuous).continuousOn.intervalIntegrable
        ((hu e).continuous.mul (contDiff_two_deriv_data (hv e)).1).continuousOn.intervalIntegrable,
      kirchhoff_integration_by_parts_edge (hu e) (hv e)]
    dsimp [g, h]; ring
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib, Finset.sum_congr rfl fun e _ ↦ hint e,
    Finset.sum_subset (fun ⟨p, d⟩ hp ↦ Finset.mem_product.mpr
      ⟨hPV (Finset.mem_image.mpr ⟨(p, d), hp, rfl⟩), Finset.mem_univ d⟩)
      (fun e _ he ↦ by simp [hg0 e he, hh0 e he]), Finset.sum_product]
  simp only [Fintype.sum_bool, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [← hgT, ← hgF, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun ⟨m, n⟩ _ ↦ ?_
  rcases huK m n with ⟨hu1, hu2, hu3, huf⟩; rcases hvK m n with ⟨hv1, hv2, hv3, hvf⟩
  dsimp [g, h]; rw [← hv1, hv2, hv3, ← hu1, hu2, hu3]
  linear_combination -v ((m, n), false) 0 * huf + u ((m, n), false) 0 * hvf

/-! ### 3. Floquet-Bloch Fundamental Domain System and Formula Repairs -/

/-- Floquet-Bloch wave on `squareLatticeGraph` with multipliers `(z₁, z₂)` and wavenumber `k`. -/
@[expose] noncomputable def floquetWave (z₁ z₂ k a₁ b₁ a₂ b₂ : ℂ)
    (v : ℤ × ℤ) (dir : Bool) (x : ℝ) : ℂ := z₁ ^ v.1 * z₂ ^ v.2 *
  (if dir then a₂ * exp (I * k * x) + b₂ * exp (-I * k * x)
   else a₁ * exp (I * k * x) + b₁ * exp (-I * k * x))
theorem floquetWave_def : floquetWave = fun (z₁ z₂ k a₁ b₁ a₂ b₂ : ℂ) (v : ℤ × ℤ) (dir : Bool)
    (x : ℝ) ↦ z₁ ^ v.1 * z₂ ^ v.2 * (if dir then a₂ * exp (I * k * x) + b₂ * exp (-I * k * x)
      else a₁ * exp (I * k * x) + b₁ * exp (-I * k * x)) := rfl
@[simp] theorem floquetWave_apply (z₁ z₂ k a₁ b₁ a₂ b₂ : ℂ) (v : ℤ × ℤ) (dir : Bool) (x : ℝ) :
    floquetWave z₁ z₂ k a₁ b₁ a₂ b₂ v dir x = z₁ ^ v.1 * z₂ ^ v.2 *
      (if dir then a₂ * exp (I * k * x) + b₂ * exp (-I * k * x)
       else a₁ * exp (I * k * x) + b₁ * exp (-I * k * x)) := rfl

private lemma deriv_floquetWave (z₁ z₂ k a₁ b₁ a₂ b₂ : ℂ) (v : ℤ × ℤ) (d : Bool) (x : ℝ) :
    deriv (floquetWave z₁ z₂ k a₁ b₁ a₂ b₂ v d) x = z₁ ^ v.1 * z₂ ^ v.2 * (I * k) *
      (if d then a₂ * exp (I * k * x) - b₂ * exp (-I * k * x)
       else a₁ * exp (I * k * x) - b₁ * exp (-I * k * x)) := by
  have hfn : floquetWave z₁ z₂ k a₁ b₁ a₂ b₂ v d = fun t : ℝ ↦ (z₁ ^ v.1 * z₂ ^ v.2) *
      planeWave k (if d then a₂ else a₁) (if d then b₂ else b₁) t := by
    ext t; cases d <;> simp [planeWave]
  rw [hfn, ((hasDerivAt_planeWave k _ _ x).const_mul (z₁ ^ v.1 * z₂ ^ v.2)).deriv]
  cases d <;> simp <;> ring

/-- Repaired `4 × 4` Floquet-Bloch fundamental-domain linear system matrix. -/
@[expose] noncomputable def fundDomainMatrix (z₁ z₂ k : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j ↦ match i, j with
  | 0, 0 => 1 | 0, 1 => 1 | 0, 2 => -1 | 0, 3 => -1
  | 1, 0 => z₁ - exp (I * k) | 1, 1 => z₁ - exp (-I * k) | 1, 2 => 0 | 1, 3 => 0
  | 2, 0 => 0 | 2, 1 => 0 | 2, 2 => z₂⁻¹ - exp (I * k) | 2, 3 => z₂⁻¹ - exp (-I * k)
  | 3, 0 => 1 - exp (I * k) * z₁⁻¹ | 3, 1 => -1 + exp (-I * k) * z₁⁻¹
  | 3, 2 => 1 - exp (I * k) * z₂ | 3, 3 => -1 + exp (-I * k) * z₂
theorem fundDomainMatrix_def (z₁ z₂ k : ℂ) : fundDomainMatrix z₁ z₂ k =
    !![1, 1, -1, -1; z₁ - exp (I * k), z₁ - exp (-I * k), 0, 0;
       0, 0, z₂⁻¹ - exp (I * k), z₂⁻¹ - exp (-I * k);
       1 - exp (I * k) * z₁⁻¹, -1 + exp (-I * k) * z₁⁻¹,
         1 - exp (I * k) * z₂, -1 + exp (-I * k) * z₂] := by
           ext i j; fin_cases i <;> fin_cases j <;> rfl
@[simp] theorem fundDomainMatrix_entry (z₁ z₂ k : ℂ) (i j : Fin 4) :
    fundDomainMatrix z₁ z₂ k i j = match i, j with
      | 0, 0 => 1 | 0, 1 => 1 | 0, 2 => -1 | 0, 3 => -1
      | 1, 0 => z₁ - exp (I * k) | 1, 1 => z₁ - exp (-I * k) | 1, 2 => 0 | 1, 3 => 0
      | 2, 0 => 0 | 2, 1 => 0 | 2, 2 => z₂⁻¹ - exp (I * k) | 2, 3 => z₂⁻¹ - exp (-I * k)
      | 3, 0 => 1 - exp (I * k) * z₁⁻¹ | 3, 1 => -1 + exp (-I * k) * z₁⁻¹
      | 3, 2 => 1 - exp (I * k) * z₂ | 3, 3 => -1 + exp (-I * k) * z₂ := rfl

/-- Literal `4 × 4` matrix printed in `thesis.tex:275-282`. -/
@[expose] noncomputable def literalFundDomainMatrix (z₁ z₂ k : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j ↦ match i, j with
  | 0, 0 => 1 | 0, 1 => 1 | 0, 2 => -1 | 0, 3 => -1
  | 1, 0 => z₁ - exp (I * k) | 1, 1 => z₁ - exp (-I * k) | 1, 2 => 0 | 1, 3 => 0
  | 2, 0 => 0 | 2, 1 => 0 | 2, 2 => z₂⁻¹ - exp (I * k) | 2, 3 => z₁⁻¹ - exp (-I * k)
  | 3, 0 => 1 - exp (I * k) * z₁⁻¹ | 3, 1 => 0 | 3, 2 => 1 - exp (I * k) * z₂ | 3, 3 => 0
theorem literalFundDomainMatrix_def (z₁ z₂ k : ℂ) : literalFundDomainMatrix z₁ z₂ k =
    !![1, 1, -1, -1; z₁ - exp (I * k), z₁ - exp (-I * k), 0, 0;
       0, 0, z₂⁻¹ - exp (I * k), z₁⁻¹ - exp (-I * k);
       1 - exp (I * k) * z₁⁻¹, 0, 1 - exp (I * k) * z₂, 0] := by
         ext i j; fin_cases i <;> fin_cases j <;> rfl
@[simp] theorem literalFundDomainMatrix_entry (z₁ z₂ k : ℂ) (i j : Fin 4) :
    literalFundDomainMatrix z₁ z₂ k i j = match i, j with
      | 0, 0 => 1 | 0, 1 => 1 | 0, 2 => -1 | 0, 3 => -1
      | 1, 0 => z₁ - exp (I * k) | 1, 1 => z₁ - exp (-I * k) | 1, 2 => 0 | 1, 3 => 0
      | 2, 0 => 0 | 2, 1 => 0 | 2, 2 => z₂⁻¹ - exp (I * k) | 2, 3 => z₁⁻¹ - exp (-I * k)
      | 3, 0 => 1 - exp (I * k) * z₁⁻¹ | 3, 1 => 0 | 3, 2 => 1 - exp (I * k) * z₂ | 3, 3 => 0 :=
  rfl

/-- Candidate kernel vector `[z₁ - e^{-ik}, -z₁ + e^{ik}, z₂⁻¹ - e^{-ik}, -z₂⁻¹ + e^{ik}]^T`
(Equation (1.10), `thesis.tex:305-318`). -/
@[expose] noncomputable def fundDomainNullVec (z₁ z₂ k : ℂ) : Fin 4 → ℂ :=
  fun i ↦ match i with
  | 0 => z₁ - exp (-I * k) | 1 => -z₁ + exp (I * k)
  | 2 => z₂⁻¹ - exp (-I * k) | 3 => -z₂⁻¹ + exp (I * k)
theorem fundDomainNullVec_def (z₁ z₂ k : ℂ) : fundDomainNullVec z₁ z₂ k =
    ![z₁ - exp (-I * k), -z₁ + exp (I * k), z₂⁻¹ - exp (-I * k), -z₂⁻¹ + exp (I * k)] := by
  ext i; fin_cases i <;> rfl
@[simp] theorem fundDomainNullVec_apply (z₁ z₂ k : ℂ) (i : Fin 4) :
    fundDomainNullVec z₁ z₂ k i = match i with
      | 0 => z₁ - exp (-I * k) | 1 => -z₁ + exp (I * k)
      | 2 => z₂⁻¹ - exp (-I * k) | 3 => -z₂⁻¹ + exp (I * k) := rfl

private lemma fundDomainMatrix_mulVec_coords (z₁ z₂ k a₁ b₁ a₂ b₂ : ℂ) :
    (fundDomainMatrix z₁ z₂ k).mulVec ![a₁, b₁, a₂, b₂] 0 = (a₁ + b₁) - (a₂ + b₂) ∧
    (fundDomainMatrix z₁ z₂ k).mulVec ![a₁, b₁, a₂, b₂] 1 =
      (z₁ - exp (I * k)) * a₁ + (z₁ - exp (-I * k)) * b₁ ∧
    (fundDomainMatrix z₁ z₂ k).mulVec ![a₁, b₁, a₂, b₂] 2 =
      (z₂⁻¹ - exp (I * k)) * a₂ + (z₂⁻¹ - exp (-I * k)) * b₂ ∧
    (fundDomainMatrix z₁ z₂ k).mulVec ![a₁, b₁, a₂, b₂] 3 = (a₁ - b₁) + (a₂ - b₂) -
      z₁⁻¹ * (a₁ * exp (I * k) - b₁ * exp (-I * k)) -
      z₂ * (a₂ * exp (I * k) - b₂ * exp (-I * k)) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · rw [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_four]
    simp only [Fin.isValue, fundDomainMatrix_entry, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]; ring

/-- Local Kirchhoff equivalence (Equations (1.5)–(1.8), `thesis.tex:254-265`) at vertex `(m, n)`
for `z₁ ≠ 0`, `z₂ ≠ 0`, `k ≠ 0`. -/
theorem floquetWave_kirchhoffAt_iff {z₁ z₂ k : ℂ}
    (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) (hk : k ≠ 0) (a₁ b₁ a₂ b₂ : ℂ) (m n : ℤ) :
    HasKirchhoffAt (fun e ↦ floquetWave z₁ z₂ k a₁ b₁ a₂ b₂ e.1 e.2) m n ↔
      fundDomainMatrix z₁ z₂ k *ᵥ ![a₁, b₁, a₂, b₂] = 0 := by
  set w : Fin 4 → ℂ := (fundDomainMatrix z₁ z₂ k).mulVec ![a₁, b₁, a₂, b₂]
  obtain ⟨hw0, hw1, hw2, hw3⟩ := fundDomainMatrix_mulVec_coords z₁ z₂ k a₁ b₁ a₂ b₂
  set c : ℂ := z₁ ^ m * z₂ ^ n
  have hc : c ≠ 0 := mul_ne_zero (zpow_ne_zero m hz₁) (zpow_ne_zero n hz₂)
  have hd0 : floquetWave z₁ z₂ k a₁ b₁ a₂ b₂ (m, n) false 0 -
      floquetWave z₁ z₂ k a₁ b₁ a₂ b₂ (m, n) true 0 = c * w 0 :=
    by simp only [floquetWave_apply, ofReal_zero, mul_zero, exp_zero, mul_one,
      Bool.false_eq_true, ↓reduceIte, w, hw0, c]; ring
  have hd1 : floquetWave z₁ z₂ k a₁ b₁ a₂ b₂ (m - 1, n) false 1 -
      floquetWave z₁ z₂ k a₁ b₁ a₂ b₂ (m, n) false 0 = -(c * z₁⁻¹) * w 1 :=
    by simp only [floquetWave_apply, ofReal_one, mul_one, ofReal_zero, mul_zero, exp_zero,
      Bool.false_eq_true, ↓reduceIte, w, hw1, c]; rw [zpow_sub_one₀ hz₁ m]; field_simp; ring
  have hd2 : floquetWave z₁ z₂ k a₁ b₁ a₂ b₂ (m, n + 1) true 1 -
      floquetWave z₁ z₂ k a₁ b₁ a₂ b₂ (m, n) false 0 = -(c * z₂) * (w 2 + z₂⁻¹ * w 0) :=
    by simp only [floquetWave_apply, ofReal_one, mul_one, ofReal_zero, mul_zero, exp_zero,
      ↓reduceIte, Bool.false_eq_true, w, hw2, hw0, c]; rw [zpow_add_one₀ hz₂ n]; field_simp; ring
  have hd3 : deriv (floquetWave z₁ z₂ k a₁ b₁ a₂ b₂ (m, n) false) 0 +
      deriv (floquetWave z₁ z₂ k a₁ b₁ a₂ b₂ (m, n) true) 0 -
      deriv (floquetWave z₁ z₂ k a₁ b₁ a₂ b₂ (m - 1, n) false) 1 -
      deriv (floquetWave z₁ z₂ k a₁ b₁ a₂ b₂ (m, n + 1) true) 1 = c * (I * k) * w 3 :=
    by simp only [deriv_floquetWave, Bool.false_eq_true, ↓reduceIte, zpow_sub_one₀ hz₁ m,
      zpow_add_one₀ hz₂ n, ofReal_zero, mul_zero, exp_zero, mul_one, ofReal_one, w, hw3, c]; ring
  change HasKirchhoffAt (fun e ↦ floquetWave z₁ z₂ k a₁ b₁ a₂ b₂ e.1 e.2) m n ↔ w = 0
  rw [HasKirchhoffAt_iff, ← sub_eq_zero (a := floquetWave _ _ _ _ _ _ _ (m, n) false 0),
    ← sub_eq_zero (a := floquetWave _ _ _ _ _ _ _ (m - 1, n) false 1),
    ← sub_eq_zero (a := floquetWave _ _ _ _ _ _ _ (m, n + 1) true 1), hd0, hd1, hd2, hd3]
  simp only [mul_eq_zero, hc, false_or, neg_eq_zero, inv_eq_zero, hz₁, hz₂, I_ne_zero, hk,
    funext_iff, Fin.forall_fin_succ, Fin.isValue, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    IsEmpty.forall_iff, and_true, Pi.zero_apply]
  exact ⟨fun ⟨h0, h1, h2, h3⟩ ↦ ⟨h0, h1, by rwa [h0, mul_zero, add_zero] at h2, h3⟩,
    fun ⟨h0, h1, h2, h3⟩ ↦ ⟨h0, h1, by simp [h0, h2], h3⟩⟩

/-- Global Kirchhoff equivalence (Equations (1.5)–(1.8), `thesis.tex:254-265`) for `floquetWave`
when `z₁ ≠ 0`, `z₂ ≠ 0`, `k ≠ 0`. -/
theorem floquetWave_kirchhoff_iff_fundDomainMatrix {z₁ z₂ k : ℂ}
    (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) (hk : k ≠ 0) (a₁ b₁ a₂ b₂ : ℂ) :
    HasKirchhoffCond (fun e ↦ floquetWave z₁ z₂ k a₁ b₁ a₂ b₂ e.1 e.2) ↔
      fundDomainMatrix z₁ z₂ k *ᵥ ![a₁, b₁, a₂, b₂] = 0 := by
  simp only [HasKirchhoffCond, floquetWave_kirchhoffAt_iff hz₁ hz₂ hk a₁ b₁ a₂ b₂, forall_const]

private lemma witness_pi_div_two_data :
    exp (I * ((Real.pi : ℂ) / 2)) = I ∧ exp (-I * ((Real.pi : ℂ) / 2)) = -I ∧
    sin ((Real.pi : ℂ) / 2) = 1 ∧ cos ((Real.pi : ℂ) / 2) = 0 ∧
    (-2 : ℂ) + (-2 : ℂ)⁻¹ + 2 + (2 : ℂ)⁻¹ = 4 * cos ((Real.pi : ℂ) / 2) :=
  ⟨by rw [mul_comm]; exact exp_pi_div_two_mul_I,
   by rw [show -I * ((Real.pi : ℂ) / 2) = -(Real.pi : ℂ) / 2 * I by ring]
      exact exp_neg_pi_div_two_mul_I, by simp, by simp,
   by rw [show cos ((Real.pi : ℂ) / 2) = 0 by simp]; norm_num⟩

/-- Counterexample and disproof (Equation (1.7), `thesis.tex:260-262`):
`fundDomainNullVec` fails the literal printed Equation (1.7). -/
theorem not_literal_lineqn3 :
    ¬ (∀ z₁ z₂ k : ℂ, z₁ ≠ 0 → z₂ ≠ 0 → sin k ≠ 0 → z₁ + z₁⁻¹ + z₂ + z₂⁻¹ = 4 * cos k →
      let v := fundDomainNullVec z₁ z₂ k
      v 2 * exp (I * k) + v 3 * exp (-I * k) = z₂ * (v 2 + v 3)) := by
  intro h; obtain ⟨hexp1, hexp2, hsin, _, hcos⟩ := witness_pi_div_two_data
  have hs := h (-2) 2 (Real.pi / 2) (by norm_num) (by norm_num) (hsin ▸ one_ne_zero) hcos
  dsimp only at hs; simp only [fundDomainNullVec_apply, hexp1, hexp2] at hs
  exact absurd (congrArg Complex.im hs) (by norm_num)

/-- Counterexample and disproof (`thesis.tex:275-282`): `literalFundDomainMatrix` fails on
`fundDomainNullVec`. -/
theorem not_literalFundDomainMatrix :
    ¬ (∀ z₁ z₂ k : ℂ, z₁ ≠ 0 → z₂ ≠ 0 → sin k ≠ 0 → z₁ + z₁⁻¹ + z₂ + z₂⁻¹ = 4 * cos k →
      literalFundDomainMatrix z₁ z₂ k *ᵥ fundDomainNullVec z₁ z₂ k = 0) := by
  intro h; obtain ⟨hexp1, hexp2, hsin, _, hcos⟩ := witness_pi_div_two_data
  have hr :=
    congrFun (h (-2) 2 (Real.pi / 2) (by norm_num) (by norm_num) (hsin ▸ one_ne_zero) hcos) 2
  change ((literalFundDomainMatrix (-2) 2 (Real.pi / 2)).mulVec
    (fundDomainNullVec (-2) 2 (Real.pi / 2))) 2 = 0 at hr
  rw [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_four] at hr
  simp only [Fin.isValue, literalFundDomainMatrix_entry, fundDomainNullVec_apply, hexp1,
    hexp2] at hr
  exact absurd (congrArg Complex.im hr) (by norm_num)

/-- Exact determinant of `fundDomainMatrix z₁ z₂ k` for `z₁ ≠ 0` and `z₂ ≠ 0`. -/
theorem fundDomainMatrix_det {z₁ z₂ : ℂ} (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) (k : ℂ) :
    (fundDomainMatrix z₁ z₂ k).det = -4 * I * sin k * (z₁ + z₁⁻¹ + z₂ + z₂⁻¹ - 4 * cos k) := by
  set ζ : ℂ := exp (I * k)
  have hζ_inv : exp (-I * k) = ζ⁻¹ := by rw [← exp_neg]; congr 1; ring
  have hζ0 : ζ ≠ 0 := exp_ne_zero _
  have hsin : sin k = (ζ⁻¹ - ζ) * I / 2 :=
    by rw [Complex.sin, show -k * I = -I * k by ring, show k * I = I * k by ring, hζ_inv]
  have hcos : cos k = (ζ + ζ⁻¹) / 2 :=
    by rw [Complex.cos, show k * I = I * k by ring, show -k * I = -I * k by ring, hζ_inv]
  rw [Matrix.det_fin_four]; simp only [Fin.isValue, fundDomainMatrix_entry, hζ_inv, hsin, hcos]
  rw [show -4 * I * ((ζ⁻¹ - ζ) * I / 2) * (z₁ + z₁⁻¹ + z₂ + z₂⁻¹ - 4 * ((ζ + ζ⁻¹) / 2)) =
      2 * (ζ⁻¹ - ζ) * (z₁ + z₁⁻¹ + z₂ + z₂⁻¹ - 2 * (ζ + ζ⁻¹)) by
    linear_combination -2 * (ζ⁻¹ - ζ) * (z₁ + z₁⁻¹ + z₂ + z₂⁻¹ - 2 * (ζ + ζ⁻¹)) * I_sq]
  field_simp; ring

/-- Counterexample and disproof (`thesis.tex:299`): the literal determinant formula omits
`-4 * I`. -/
theorem not_literal_fundDomainDet :
    ¬ (∀ z₁ z₂ k : ℂ, z₁ ≠ 0 → z₂ ≠ 0 →
      (fundDomainMatrix z₁ z₂ k).det = sin k * (z₁ + z₁⁻¹ + z₂ + z₂⁻¹ - 4 * cos k)) := by
  intro h; obtain ⟨_, _, hsin, hcos, _⟩ := witness_pi_div_two_data
  have hs := (fundDomainMatrix_det one_ne_zero one_ne_zero (Real.pi / 2)).symm.trans
    (h 1 1 (Real.pi / 2) one_ne_zero one_ne_zero)
  simp only [inv_one, hsin, hcos] at hs
  exact absurd (congrArg Complex.im hs) (by norm_num)

/-- `fundDomainNullVec z₁ z₂ k` lies in the kernel of `fundDomainMatrix z₁ z₂ k`. -/
theorem fundDomainMatrix_mulVec_nullVec {z₁ z₂ k : ℂ} (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0)
    (hdisp : z₁ + z₁⁻¹ + z₂ + z₂⁻¹ = 4 * cos k) :
    fundDomainMatrix z₁ z₂ k *ᵥ fundDomainNullVec z₁ z₂ k = 0 := by
  set ζ : ℂ := exp (I * k)
  have hζ_inv : exp (-I * k) = ζ⁻¹ := by rw [← exp_neg]; congr 1; ring
  have hcos : 4 * cos k = 2 * (ζ + ζ⁻¹) := by
    rw [Complex.cos, show k * I = I * k by ring, show -k * I = -I * k by ring, hζ_inv]; ring
  obtain ⟨hw0, hw1, hw2, hw3⟩ := fundDomainMatrix_mulVec_coords z₁ z₂ k
    (z₁ - exp (-I * k)) (-z₁ + exp (I * k)) (z₂⁻¹ - exp (-I * k)) (-z₂⁻¹ + exp (I * k))
  change (fundDomainMatrix z₁ z₂ k).mulVec (fundDomainNullVec z₁ z₂ k) = 0
  rw [fundDomainNullVec_def z₁ z₂ k]; ext i; fin_cases i <;>
    simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Pi.zero_apply]
  · rw [hw0]; ring
  · rw [hw1, hζ_inv]; ring
  · rw [hw2, hζ_inv]; ring
  · rw [hw3, hζ_inv]
    linear_combination 2 * (hdisp.trans hcos) - (ζ + ζ⁻¹) * mul_inv_cancel₀ hz₁ -
      (ζ + ζ⁻¹) * mul_inv_cancel₀ hz₂ + 2 * (z₁⁻¹ + z₂) * mul_inv_cancel₀ (exp_ne_zero _)

/-- On `z₁ + z₁⁻¹ + z₂ + z₂⁻¹ = 4 * cos k` with `z₁ ≠ 0`, `z₂ ≠ 0`, `sin k ≠ 0`, `ker` is 1D. -/
theorem finrank_ker_fundDomainMatrix {z₁ z₂ k : ℂ}
    (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) (hsin : sin k ≠ 0) (hdisp : z₁ + z₁⁻¹ + z₂ + z₂⁻¹ = 4 * cos k) :
    LinearMap.ker (fundDomainMatrix z₁ z₂ k).mulVecLin =
      Submodule.span ℂ {fundDomainNullVec z₁ z₂ k} ∧
    Module.finrank ℂ (LinearMap.ker (fundDomainMatrix z₁ z₂ k).mulVecLin) = 1 := by
  set M := fundDomainMatrix z₁ z₂ k; set v₀ := fundDomainNullVec z₁ z₂ k; set ζ : ℂ := exp (I * k)
  have hζ_inv : exp (-I * k) = ζ⁻¹ := by rw [← exp_neg]; congr 1; ring
  have hζ_diff : ζ - ζ⁻¹ ≠ 0 := fun h0 ↦ hsin <| by
    rw [Complex.sin, show -k * I = -I * k by ring, show k * I = I * k by ring, hζ_inv]
    linear_combination -I / 2 * h0
  have hv₀_ker : v₀ ∈ LinearMap.ker M.mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    exact fundDomainMatrix_mulVec_nullVec hz₁ hz₂ hdisp
  have hv₀_ne : v₀ ≠ 0 := fun h0 ↦ hζ_diff <| by
    have h00 := congrFun h0 0; have h01 := congrFun h0 1
    simp only [Fin.isValue, v₀, fundDomainNullVec_apply, Pi.zero_apply, hζ_inv] at h00 h01
    linear_combination h00 + h01
  have hker_eq : LinearMap.ker M.mulVecLin = Submodule.span ℂ {v₀} := by
    refine le_antisymm ?_ (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv₀_ker))
    intro x hx; rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hx
    obtain ⟨hw0, hw1, hw2, _⟩ := fundDomainMatrix_mulVec_coords z₁ z₂ k (x 0) (x 1) (x 2) (x 3)
    rw [show ![x 0, x 1, x 2, x 3] = x from funext fun i ↦ by fin_cases i <;> rfl] at hw0 hw1 hw2
    have hrow0 : (x 0 + x 1) - (x 2 + x 3) = 0 := hw0.symm.trans (congrFun hx 0)
    have hrow1 : (z₁ - ζ) * x 0 + (z₁ - ζ⁻¹) * x 1 = 0 :=
      by have h1 := hw1.symm.trans (congrFun hx 1); rwa [hζ_inv] at h1
    have hrow2 : (z₂⁻¹ - ζ) * x 2 + (z₂⁻¹ - ζ⁻¹) * x 3 = 0 :=
      by have h2 := hw2.symm.trans (congrFun hx 2); rwa [hζ_inv] at h2
    rw [Submodule.mem_span_singleton]; refine ⟨(x 0 + x 1) / (ζ - ζ⁻¹), funext fun i ↦ ?_⟩
    fin_cases i <;>
      simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Pi.smul_apply,
        smul_eq_mul, v₀, fundDomainNullVec_apply, hζ_inv, div_mul_eq_mul_div] <;>
      rw [div_eq_iff hζ_diff] <;>
      [linear_combination hrow1; linear_combination -hrow1;
       linear_combination hrow2 + (z₂⁻¹ - ζ⁻¹) * hrow0;
       linear_combination -hrow2 + (-z₂⁻¹ + ζ) * hrow0]
  exact ⟨hker_eq, by rw [hker_eq]; exact finrank_span_singleton hv₀_ne⟩

/-! ### 4. Tube Gluing Periodicity Condition -/

/-- A `planeWave k a b` with `k ≠ 0` vanishes identically on `ℝ` iff `a = 0 ∧ b = 0`. -/
theorem planeWave_eq_zero_iff {k : ℂ} (hk : k ≠ 0) (a b : ℂ) :
    (∀ x : ℝ, planeWave k a b x = 0) ↔ a = 0 ∧ b = 0 := by
  refine ⟨fun h ↦ ?_, by rintro ⟨rfl, rfl⟩ x; simp⟩
  have hval : a + b = 0 := by simpa using h 0
  have hd0 : deriv (planeWave k a b) 0 = 0 := by rw [funext h]; simp
  rw [(hasDerivAt_planeWave k a b 0).deriv] at hd0
  simp only [ofReal_zero, mul_zero, exp_zero, mul_one] at hd0
  have hdiff : a - b = 0 := (mul_eq_zero.mp (show (I * k) * (a - b) = 0 by
    linear_combination hd0)).resolve_left (mul_ne_zero I_ne_zero hk)
  exact ⟨by linear_combination (hval + hdiff) / 2, by linear_combination (hval - hdiff) / 2⟩

/-- Tube periodicity (Equation (1.11), `thesis.tex:328-334`) for a
non-identically-zero `floquetWave`. -/
theorem floquetWave_tube_periodic_iff_of_ne_zero {z₁ z₂ k a₁ b₁ a₂ b₂ : ℂ}
    (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) (p q : ℤ)
    (hne : ∃ (m₀ n₀ : ℤ) (dir₀ : Bool) (x₀ : ℝ),
      floquetWave z₁ z₂ k a₁ b₁ a₂ b₂ (m₀, n₀) dir₀ x₀ ≠ 0) :
    (∀ (m n : ℤ) (dir : Bool) (x : ℝ),
      floquetWave z₁ z₂ k a₁ b₁ a₂ b₂ (m + p, n + q) dir x =
        floquetWave z₁ z₂ k a₁ b₁ a₂ b₂ (m, n) dir x) ↔ z₁ ^ p * z₂ ^ q = 1 := by
  have hshift : ∀ (m n : ℤ) (dir : Bool) (x : ℝ),
      floquetWave z₁ z₂ k a₁ b₁ a₂ b₂ (m + p, n + q) dir x =
        (z₁ ^ p * z₂ ^ q) * floquetWave z₁ z₂ k a₁ b₁ a₂ b₂ (m, n) dir x := fun m n dir x ↦ by
    simp only [floquetWave_apply, zpow_add₀ hz₁, zpow_add₀ hz₂]; ring
  refine ⟨fun h ↦ ?_, fun h1 m n dir x ↦ by rw [hshift, h1, one_mul]⟩
  rcases hne with ⟨m₀, n₀, dir₀, x₀, hne0⟩
  exact mul_right_cancel₀ hne0
    ((hshift m₀ n₀ dir₀ x₀).symm.trans ((h m₀ n₀ dir₀ x₀).trans (one_mul _).symm))

/-- Tube periodicity (Equation (1.11), `thesis.tex:328-334`) along
`(α * δ, β * δ)` for nontrivial amplitudes. -/
theorem floquetWave_tube_periodic_iff {z₁ z₂ k : ℂ} (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) (hk : k ≠ 0)
    {a₁ b₁ a₂ b₂ : ℂ} (hab : (a₁, b₁) ≠ (0, 0) ∨ (a₂, b₂) ≠ (0, 0)) (α β δ : ℕ) :
    (∀ (m n : ℤ) (dir : Bool) (x : ℝ),
      floquetWave z₁ z₂ k a₁ b₁ a₂ b₂ (m + (α * δ : ℕ), n + (β * δ : ℕ)) dir x =
        floquetWave z₁ z₂ k a₁ b₁ a₂ b₂ (m, n) dir x) ↔ z₁ ^ (α * δ) * z₂ ^ (β * δ) = 1 := by
  have hne : ∃ (m₀ n₀ : ℤ) (dir₀ : Bool) (x₀ : ℝ),
      floquetWave z₁ z₂ k a₁ b₁ a₂ b₂ (m₀, n₀) dir₀ x₀ ≠ 0 := by
    by_contra! h0
    rcases hab with h1 | h2
    · obtain ⟨rfl, rfl⟩ := (planeWave_eq_zero_iff hk a₁ b₁).mp fun x ↦ by
        simpa [floquetWave_apply, planeWave] using h0 0 0 false x
      exact h1 rfl
    · obtain ⟨rfl, rfl⟩ := (planeWave_eq_zero_iff hk a₂ b₂).mp fun x ↦ by
        simpa [floquetWave_apply, planeWave] using h0 0 0 true x
      exact h2 rfl
  simpa only [zpow_natCast] using
    floquetWave_tube_periodic_iff_of_ne_zero hz₁ hz₂ (α * δ : ℕ) (β * δ : ℕ) hne

/-- Unconditional non-degenerate witness for `kirchhoff_schrodinger_symmetric`: a nonzero `C^2`
wave supported on a `4`-edge square plaquette satisfying `HasKirchhoffCond`. -/
theorem kirchhoff_schrodinger_symmetric_nonvacuity :
    ∃ (u : ((ℤ × ℤ) × Bool) → ℝ → ℂ) (S : Finset ((ℤ × ℤ) × Bool)),
      (∀ e, ContDiff ℝ 2 (u e)) ∧ HasKirchhoffCond u ∧ (∀ e ∉ S, u e = 0) ∧
        u ((0, 1), false) (1 / 2) ≠ 0 := by
  classical
  let f : ℝ → ℂ := fun x ↦ (Real.sin (Real.pi * x) : ℂ)
  let e₁ : (ℤ × ℤ) × Bool := ((0, 1), false)
  let e₂ : (ℤ × ℤ) × Bool := ((1, 1), true)
  let e₃ : (ℤ × ℤ) × Bool := ((0, 0), false)
  let e₄ : (ℤ × ℤ) × Bool := ((0, 1), true)
  let u : ((ℤ × ℤ) × Bool) → ℝ → ℂ := fun e ↦
    if e = e₁ ∨ e = e₃ then f else if e = e₂ ∨ e = e₄ then -f else 0
  let S : Finset ((ℤ × ℤ) × Bool) := {e₁, e₂, e₃, e₄}
  have hf_cd : ContDiff ℝ 2 f :=
    Complex.ofRealCLM.contDiff.comp (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))
  have hf_deriv : ∀ x : ℝ, deriv f x = ((Real.pi * Real.cos (Real.pi * x) : ℝ) : ℂ) := by
    intro x
    have hsin : f = fun t : ℝ ↦ sin ((Real.pi : ℂ) * t) := by
      ext t; simp [f]
    rw [hsin]
    have hd : HasDerivAt (fun t : ℝ ↦ sin ((Real.pi : ℂ) * t))
        (cos ((Real.pi : ℂ) * x) * ((Real.pi : ℂ) * 1)) x := by
      simpa only [Function.comp_apply] using
        ((Complex.hasDerivAt_sin ((Real.pi : ℂ) * x)).comp (x : ℂ)
          (by simpa using (hasDerivAt_id (x : ℂ)).const_mul (Real.pi : ℂ))).comp_ofReal
    rw [hd.deriv]
    push_cast; ring
  have hnegf_deriv : ∀ x : ℝ, deriv (-f) x = -((Real.pi * Real.cos (Real.pi * x) : ℝ) : ℂ) := by
    intro x
    rw [deriv.neg, hf_deriv]
  have hu0 : ∀ e, u e 0 = 0 := fun e ↦ by dsimp [u]; split_ifs <;> simp [f]
  have hu1 : ∀ e, u e 1 = 0 := fun e ↦ by dsimp [u]; split_ifs <;> simp [f]
  have hd0 : ∀ e, deriv (u e) 0 =
      if e = e₁ ∨ e = e₃ then (Real.pi : ℂ)
      else if e = e₂ ∨ e = e₄ then -(Real.pi : ℂ) else 0 := fun e ↦ by
    dsimp [u]
    split_ifs with h1 h2
    · simp [hf_deriv]
    · simp [hnegf_deriv]
    · simp
  have hd1 : ∀ e, deriv (u e) 1 =
      if e = e₁ ∨ e = e₃ then -(Real.pi : ℂ)
      else if e = e₂ ∨ e = e₄ then (Real.pi : ℂ) else 0 := fun e ↦ by
    dsimp [u]
    split_ifs with h1 h2
    · simp [hf_deriv, Real.cos_pi]
    · simp [hnegf_deriv, Real.cos_pi]
    · simp
  refine ⟨u, S, fun e ↦ ?_, fun m n ↦ ?_, fun e he ↦ ?_, ?_⟩
  · dsimp [u]; split_ifs
    · exact hf_cd
    · exact hf_cd.neg
    · exact contDiff_const
  · rw [HasKirchhoffAt_iff, hu0, hu0, hu1, hu1]
    refine ⟨rfl, rfl, rfl, ?_⟩
    rw [hd0, hd0, hd1, hd1]
    simp only [e₁, e₂, e₃, e₄, Prod.mk.injEq, Bool.false_eq_true, Bool.true_eq_false, and_false,
      or_false, and_true]
    rcases eq_or_ne m 0 with rfl | hm0
    · rcases eq_or_ne n 0 with rfl | hn0
      · simp
      · rcases eq_or_ne n 1 with rfl | hn1
        · simp
        · have hn1' : n + 1 ≠ 1 := by omega
          simp [hn0, hn1, hn1']
    · rcases eq_or_ne m 1 with rfl | hm1
      · rcases eq_or_ne n 0 with rfl | hn0
        · simp
        · rcases eq_or_ne n 1 with rfl | hn1
          · simp
          · have hn1' : n + 1 ≠ 1 := by omega
            simp [hn0, hn1, hn1']
      · have hm_sub : m - 1 ≠ 0 := by omega
        simp [hm0, hm1, hm_sub]
  · dsimp [u, S] at he ⊢
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at he
    have hne13 : ¬(e = e₁ ∨ e = e₃) := by tauto
    have hne24 : ¬(e = e₂ ∨ e = e₄) := by tauto
    simp only [hne13, hne24, ↓reduceIte]
  · have hr : Real.sin (Real.pi * (1 / 2 : ℝ)) = 1 := by
      rw [show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]
    have hval : u e₁ (1 / 2) = 1 := by
      simp only [u, f, e₁, true_or, ↓reduceIte, hr, ofReal_one]
    rw [hval]
    exact one_ne_zero

/-- Unconditional non-degenerate witness linking `floquetWave`, `HasKirchhoffCond`, `dispCond1`,
`finrank_ker_fundDomainMatrix = 1`, and tube periodicity for `(α, β, δ) = (1, 2, 1)` at
`k = π / 2`, `z₁ = 1`, `z₂ = -1`. -/
theorem floquetWave_dispersion_nonvacuity :
    ∃ z₁ z₂ k : ℂ, ∃ v₀ : Fin 4 → ℂ,
      z₁ = 1 ∧ z₂ = -1 ∧ k = (Real.pi : ℂ) / 2 ∧ v₀ = fundDomainNullVec z₁ z₂ k ∧
        dispCond1 1 2 1 k z₁ z₂ ∧ sin k ≠ 0 ∧ v₀ ≠ 0 ∧
        HasKirchhoffCond (fun e ↦ floquetWave z₁ z₂ k (v₀ 0) (v₀ 1) (v₀ 2) (v₀ 3) e.1 e.2) ∧
        (∀ (m n : ℤ) (dir : Bool) (x : ℝ),
          floquetWave z₁ z₂ k (v₀ 0) (v₀ 1) (v₀ 2) (v₀ 3)
            (m + (1 * 1 : ℕ), n + (2 * 1 : ℕ)) dir x =
            floquetWave z₁ z₂ k (v₀ 0) (v₀ 1) (v₀ 2) (v₀ 3) (m, n) dir x) := by
  set z₁ : ℂ := 1
  set z₂ : ℂ := -1
  set k : ℂ := (Real.pi : ℂ) / 2
  set v₀ := fundDomainNullVec z₁ z₂ k
  have hk0 : k ≠ 0 := div_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero) (by norm_num)
  have hsin : sin k = 1 := by simp [k]
  have hcos : cos k = 0 := by simp [k]
  have hdisp : z₁ + z₁⁻¹ + z₂ + z₂⁻¹ = 4 * cos k := by
    rw [hcos]; norm_num [z₁, z₂]
  have hcond1 : dispCond1 1 2 1 k z₁ z₂ := by
    rw [dispCond1_iff]
    refine ⟨one_ne_zero, neg_ne_zero.mpr one_ne_zero, ?_, hdisp⟩
    norm_num [z₁, z₂]
  have hv0_0 : v₀ 0 ≠ 0 := by
    obtain ⟨_, hexp2, _, _, _⟩ := witness_pi_div_two_data
    simp only [v₀, fundDomainNullVec_apply, z₁, k, hexp2]
    intro h0
    have him := congrArg Complex.im h0
    norm_num at him
  have hv0_ne : v₀ ≠ 0 := fun h ↦ hv0_0 (by simp [h])
  have hkirch :
      HasKirchhoffCond (fun e ↦ floquetWave z₁ z₂ k (v₀ 0) (v₀ 1) (v₀ 2) (v₀ 3) e.1 e.2) := by
    rw [floquetWave_kirchhoff_iff_fundDomainMatrix one_ne_zero (neg_ne_zero.mpr one_ne_zero) hk0]
    have hmul := fundDomainMatrix_mulVec_nullVec one_ne_zero (neg_ne_zero.mpr one_ne_zero) hdisp
    simpa [v₀, fundDomainNullVec_def, z₁, z₂] using hmul
  have hper := (floquetWave_tube_periodic_iff one_ne_zero (neg_ne_zero.mpr one_ne_zero) hk0
    (a₁ := v₀ 0) (b₁ := v₀ 1) (a₂ := v₀ 2) (b₂ := v₀ 3)
    (Or.inl fun h ↦ hv0_0 (congrArg Prod.fst h)) 1 2 1).mpr (by norm_num [z₁, z₂])
  exact ⟨z₁, z₂, k, v₀, rfl, rfl, rfl, rfl, hcond1, hsin ▸ one_ne_zero, hv0_ne, hkirch, hper⟩

/-! ### 5. Infinite-Lattice `H²[0, 1]` Kirchhoff Symmetry -/

/-- Open unit interval `(0, 1)` as `TopologicalSpace.Opens ℝ`. -/
abbrev unitIntervalOpen : TopologicalSpace.Opens ℝ :=
  ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩

/-- Edgewise Sobolev space `H²(0, 1) = W^{2,2}(0, 1)` on a unit-length edge of
`squareLatticeGraph` (`thesis.tex:206`). -/
abbrev EdgeH2 : Type :=
  TauCeti.Wkp (volume : Measure ℝ) unitIntervalOpen 2 2

/-- Weak first derivative of `y : EdgeH2` as an element of `W^{1,2}(0, 1)`. -/
@[expose] noncomputable def edgeH2DerivW1p (y : EdgeH2) :
    TauCeti.W1p (volume : Measure ℝ) unitIntervalOpen 2 :=
  let g := TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 y)
  let h := (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).compLpL 2
    (volume.restrict (Set.Ioo (0 : ℝ) 1)) (TauCeti.Wkp.iteratedGradient 1 y)
  have hweak : TauCeti.HasWeakFDerivOn volume unitIntervalOpen g
      (fun x ↦ InnerProductSpace.toDual ℝ ℝ (h x)) := by
    have hH := TauCeti.Wkp.hasWeakFDerivOn_iteratedGradient 0 y
    rw [TauCeti.Wkp.iteratedGradient_zero, ← TauCeti.Wkp.firstOrder_one y] at hH
    refine hH.congr_ae_deriv ?_
    filter_upwards [(ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).coeFn_compLpL
      (μ := volume.restrict (Set.Ioo (0 : ℝ) 1)) (p := 2)
      (TauCeti.Wkp.iteratedGradient 1 y)] with x hx
    refine ContinuousLinearMap.ext fun v ↦ ?_
    rw [hx, ContinuousLinearMap.apply_apply, InnerProductSpace.toDual_apply_apply]
    simp only [RCLike.inner_apply, conj_trivial]
    have hv : TauCeti.Wkp.iteratedGradient 1 y x v = v * TauCeti.Wkp.iteratedGradient 1 y x 1 := by
      simpa only [smul_eq_mul, mul_one] using map_smul (TauCeti.Wkp.iteratedGradient 1 y x) v 1
    rw [hv, mul_comm]
  TauCeti.W1p.mk g h hweak

private lemma edgeH2DerivW1p_value (y : EdgeH2) :
    TauCeti.W1p.value (edgeH2DerivW1p y) = TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 y) :=
  TauCeti.W1p.value_mk _ _ _

private lemma edgeH2DerivW1p_gradient (y : EdgeH2) :
    TauCeti.W1p.gradient (edgeH2DerivW1p y) =
      (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).compLpL 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))
        (TauCeti.Wkp.iteratedGradient 1 y) :=
  TauCeti.W1p.gradient_mk _ _ _

private lemma edgeH2DerivW1p_zero : edgeH2DerivW1p 0 = 0 := by
  apply TauCeti.W1p.ext_value
  rw [edgeH2DerivW1p_value, ← TauCeti.Wkp.firstOrderL_apply 1 (0 : EdgeH2), map_zero,
    TauCeti.W1p.gradient_zero, TauCeti.W1p.value_zero]

private lemma edgeH2DerivW1p_neg (y : EdgeH2) : edgeH2DerivW1p (-y) = -edgeH2DerivW1p y := by
  apply TauCeti.W1p.ext_value
  rw [edgeH2DerivW1p_value, ← TauCeti.Wkp.firstOrderL_apply 1 (-y), map_neg,
    TauCeti.Wkp.firstOrderL_apply, TauCeti.W1p.gradient_neg, TauCeti.W1p.value_neg,
    edgeH2DerivW1p_value]

/-- Continuous value representative on `[0, 1]` of `y : EdgeH2`. -/
@[expose] noncomputable def edgeH2Val (y : EdgeH2) (x : ℝ) : ℝ :=
  TauCeti.W1p.intervalRepresentativeL zero_lt_one (TauCeti.Wkp.firstOrder 1 y)
    (Set.projIcc 0 1 zero_le_one x)

theorem edgeH2Val_def : edgeH2Val = fun (y : EdgeH2) (x : ℝ) ↦
    TauCeti.W1p.intervalRepresentativeL zero_lt_one (TauCeti.Wkp.firstOrder 1 y)
      (Set.projIcc 0 1 zero_le_one x) := rfl

private lemma edgeH2Val_zero (x : ℝ) : edgeH2Val 0 x = 0 := by
  rw [edgeH2Val, ← TauCeti.Wkp.firstOrderL_apply 1 (0 : EdgeH2), map_zero, map_zero]; rfl

private lemma edgeH2Val_neg (y : EdgeH2) (x : ℝ) : edgeH2Val (-y) x = -edgeH2Val y x := by
  rw [edgeH2Val, ← TauCeti.Wkp.firstOrderL_apply 1 (-y), map_neg, map_neg,
    TauCeti.Wkp.firstOrderL_apply]
  rfl

/-- Continuous first-derivative representative on `[0, 1]` of `y : EdgeH2`. -/
@[expose] noncomputable def edgeH2Deriv (y : EdgeH2) (x : ℝ) : ℝ :=
  TauCeti.W1p.intervalRepresentativeL zero_lt_one (edgeH2DerivW1p y)
    (Set.projIcc 0 1 zero_le_one x)

theorem edgeH2Deriv_def : edgeH2Deriv = fun (y : EdgeH2) (x : ℝ) ↦
    TauCeti.W1p.intervalRepresentativeL zero_lt_one (edgeH2DerivW1p y)
      (Set.projIcc 0 1 zero_le_one x) := rfl

private lemma edgeH2Deriv_zero (x : ℝ) : edgeH2Deriv 0 x = 0 := by
  rw [edgeH2Deriv, edgeH2DerivW1p_zero, map_zero]; rfl

private lemma edgeH2Deriv_neg (y : EdgeH2) (x : ℝ) : edgeH2Deriv (-y) x = -edgeH2Deriv y x := by
  rw [edgeH2Deriv, edgeH2DerivW1p_neg, map_neg]
  simp [edgeH2Deriv]

/-- Weak second derivative `y''` of `y : EdgeH2` on `(0, 1)`. -/
@[expose] noncomputable def edgeH2SecondDeriv (y : EdgeH2) (x : ℝ) : ℝ :=
  TauCeti.Wkp.iteratedGradient 1 y x 1

theorem edgeH2SecondDeriv_def : edgeH2SecondDeriv = fun (y : EdgeH2) (x : ℝ) ↦
    TauCeti.Wkp.iteratedGradient 1 y x 1 := rfl

/-- Kirchhoff continuity and outgoing flux condition at vertex `(m, n)` for `H²(0, 1)` edge
functions (`thesis.tex:227-230`). -/
@[expose] def HasKirchhoffAtH2 (u : ((ℤ × ℤ) × Bool) → EdgeH2) (m n : ℤ) : Prop :=
  edgeH2Val (u ((m, n), false)) 0 = edgeH2Val (u ((m, n), true)) 0 ∧
  edgeH2Val (u ((m - 1, n), false)) 1 = edgeH2Val (u ((m, n), false)) 0 ∧
  edgeH2Val (u ((m, n + 1), true)) 1 = edgeH2Val (u ((m, n), false)) 0 ∧
  edgeH2Deriv (u ((m, n), false)) 0 + edgeH2Deriv (u ((m, n), true)) 0 -
    edgeH2Deriv (u ((m - 1, n), false)) 1 - edgeH2Deriv (u ((m, n + 1), true)) 1 = 0

theorem HasKirchhoffAtH2_iff (u : ((ℤ × ℤ) × Bool) → EdgeH2) (m n : ℤ) :
    HasKirchhoffAtH2 u m n ↔
      edgeH2Val (u ((m, n), false)) 0 = edgeH2Val (u ((m, n), true)) 0 ∧
      edgeH2Val (u ((m - 1, n), false)) 1 = edgeH2Val (u ((m, n), false)) 0 ∧
      edgeH2Val (u ((m, n + 1), true)) 1 = edgeH2Val (u ((m, n), false)) 0 ∧
      edgeH2Deriv (u ((m, n), false)) 0 + edgeH2Deriv (u ((m, n), true)) 0 -
        edgeH2Deriv (u ((m - 1, n), false)) 1 - edgeH2Deriv (u ((m, n + 1), true)) 1 = 0 :=
  Iff.rfl

/-- Global Kirchhoff vertex conditions on `squareLatticeGraph` for `H²(0, 1)` edge functions. -/
@[expose] def HasKirchhoffCondH2 (u : ((ℤ × ℤ) × Bool) → EdgeH2) : Prop :=
  ∀ m n : ℤ, HasKirchhoffAtH2 u m n

theorem HasKirchhoffCondH2_def :
    HasKirchhoffCondH2 = fun u : ((ℤ × ℤ) × Bool) → EdgeH2 ↦ ∀ m n : ℤ, HasKirchhoffAtH2 u m n :=
  rfl

theorem HasKirchhoffCondH2_iff (u : ((ℤ × ℤ) × Bool) → EdgeH2) :
    HasKirchhoffCondH2 u ↔ ∀ m n : ℤ, HasKirchhoffAtH2 u m n :=
  Iff.rfl

private lemma norm_edgeH2DerivW1p_grad_le (y : EdgeH2) :
    ‖TauCeti.W1p.gradient (edgeH2DerivW1p y)‖ ≤ ‖y‖ := by
  rw [edgeH2DerivW1p_gradient]
  have hop : ‖ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun A ↦ by
      rw [one_mul]; simpa using A.le_opNorm (1 : ℝ)
  have hcomp :
      ‖(ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).compLpL 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))‖ ≤
        1 :=
    (ContinuousLinearMap.norm_compLpL_le (p := 2) (μ := volume.restrict (Set.Ioo (0 : ℝ) 1))
      (L := ContinuousLinearMap.apply ℝ ℝ (1 : ℝ))).trans hop
  calc
    ‖(ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).compLpL 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))
        (TauCeti.Wkp.iteratedGradient 1 y)‖
        ≤ ‖(ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).compLpL 2
              (volume.restrict (Set.Ioo (0 : ℝ) 1))‖ * ‖TauCeti.Wkp.iteratedGradient 1 y‖ :=
          ContinuousLinearMap.le_opNorm _ _
    _ ≤ 1 * ‖TauCeti.Wkp.iteratedGradient 1 y‖ := mul_le_mul_of_nonneg_right hcomp (norm_nonneg _)
    _ = ‖TauCeti.Wkp.iteratedGradient 1 y‖ := one_mul _
    _ ≤ ‖y‖ := TauCeti.Wkp.norm_iteratedGradient_le 1 y

private lemma norm_edgeH2DerivW1p_le (y : EdgeH2) : ‖edgeH2DerivW1p y‖ ≤ 2 * ‖y‖ := by
  have h1 : ‖TauCeti.W1p.value (edgeH2DerivW1p y)‖ ≤ ‖y‖ := by
    rw [edgeH2DerivW1p_value, TauCeti.Wkp.firstOrder_one]
    exact (TauCeti.W1p.norm_gradient_le (TauCeti.Wkp.lowerOrder 1 y)).trans
      (TauCeti.Wkp.norm_lowerOrder_le 1 y)
  linarith [norm_edgeH2DerivW1p_grad_le y,
    TauCeti.W1p.norm_le_norm_value_add_norm_gradient (edgeH2DerivW1p y)]

private lemma abs_edgeH2Val_endpoint_le (y : EdgeH2) {x : ℝ} (hx : x = 0 ∨ x = 1) :
    |edgeH2Val y x| ≤ 2 * ‖y‖ := by
  have htr := TauCeti.W1p.norm_intervalTraceL_le zero_lt_one (TauCeti.Wkp.firstOrder 1 y)
  have hconst :
      (((1 - 0 : ℝ)⁻¹ + 1) * (ENNReal.ofReal (1 - 0) ^ (1 - 1 / (2 : ENNReal).toReal)).toReal) =
        2 := by norm_num
  rw [hconst] at htr
  have hlo : ‖TauCeti.Wkp.firstOrder 1 y‖ ≤ ‖y‖ := by
    rw [TauCeti.Wkp.firstOrder_one]; exact TauCeti.Wkp.norm_lowerOrder_le 1 y
  have hle : ‖TauCeti.W1p.intervalTraceL zero_lt_one (TauCeti.Wkp.firstOrder 1 y)‖ ≤ 2 * ‖y‖ :=
    htr.trans (mul_le_mul_of_nonneg_left hlo (by norm_num))
  rw [TauCeti.W1p.intervalTraceL_apply] at hle
  rcases hx with rfl | rfl
  · have hv : edgeH2Val y 0 = (TauCeti.W1p.intervalRepresentativeL zero_lt_one
        (TauCeti.Wkp.firstOrder 1 y) ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩) := by
      simp [edgeH2Val, Set.projIcc_left]
    rw [hv]
    exact (le_max_left _ _).trans (by simpa [Prod.norm_def] using hle)
  · have hv : edgeH2Val y 1 = (TauCeti.W1p.intervalRepresentativeL zero_lt_one
        (TauCeti.Wkp.firstOrder 1 y) ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩) := by
      simp [edgeH2Val, Set.projIcc_right]
    rw [hv]
    exact (le_max_right _ _).trans (by simpa [Prod.norm_def] using hle)

private lemma abs_edgeH2Deriv_endpoint_le (y : EdgeH2) {x : ℝ} (hx : x = 0 ∨ x = 1) :
    |edgeH2Deriv y x| ≤ 4 * ‖y‖ := by
  have htr := TauCeti.W1p.norm_intervalTraceL_le zero_lt_one (edgeH2DerivW1p y)
  have hconst :
      (((1 - 0 : ℝ)⁻¹ + 1) * (ENNReal.ofReal (1 - 0) ^ (1 - 1 / (2 : ENNReal).toReal)).toReal) =
        2 := by norm_num
  rw [hconst] at htr
  have hle : ‖TauCeti.W1p.intervalTraceL zero_lt_one (edgeH2DerivW1p y)‖ ≤ 4 * ‖y‖ :=
    htr.trans (by linarith [norm_edgeH2DerivW1p_le y])
  rw [TauCeti.W1p.intervalTraceL_apply] at hle
  rcases hx with rfl | rfl
  · have hv : edgeH2Deriv y 0 = (TauCeti.W1p.intervalRepresentativeL zero_lt_one
        (edgeH2DerivW1p y) ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩) := by
      simp [edgeH2Deriv, Set.projIcc_left]
    rw [hv]
    exact (le_max_left _ _).trans (by simpa [Prod.norm_def] using hle)
  · have hv : edgeH2Deriv y 1 = (TauCeti.W1p.intervalRepresentativeL zero_lt_one
        (edgeH2DerivW1p y) ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩) := by
      simp [edgeH2Deriv, Set.projIcc_right]
    rw [hv]
    exact (le_max_right _ _).trans (by simpa [Prod.norm_def] using hle)

private lemma integral_secondDeriv_mul_value_eq (u v : EdgeH2) :
    ∫ x in Set.Ioo (0 : ℝ) 1, edgeH2SecondDeriv u x * (TauCeti.Wkp.value 2 v : ℝ → ℝ) x =
      @inner ℝ _ _ (TauCeti.W1p.gradient (edgeH2DerivW1p u)) (TauCeti.Wkp.value 2 v) := by
  rw [L2.inner_def]
  refine MeasureTheory.integral_congr_ae ?_
  have h1 : (TauCeti.W1p.gradient (edgeH2DerivW1p u) : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo 0 1)]
      edgeH2SecondDeriv u := by
    rw [edgeH2DerivW1p_gradient]
    filter_upwards [(ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).coeFn_compLpL
      (μ := volume.restrict (Set.Ioo (0 : ℝ) 1)) (p := 2)
      (TauCeti.Wkp.iteratedGradient 1 u)] with x hx
    exact hx
  filter_upwards [h1] with x hx
  simp only [RCLike.inner_apply, conj_trivial]
  rw [hx, mul_comm]

private lemma abs_integral_secondDeriv_mul_value_le (u v : EdgeH2) :
    |∫ x in Set.Ioo (0 : ℝ) 1, edgeH2SecondDeriv u x * (TauCeti.Wkp.value 2 v : ℝ → ℝ) x| ≤
      ‖u‖ * ‖v‖ := by
  rw [integral_secondDeriv_mul_value_eq u v]
  have hcs := abs_real_inner_le_norm (TauCeti.W1p.gradient (edgeH2DerivW1p u))
    (TauCeti.Wkp.value 2 v)
  have hu := norm_edgeH2DerivW1p_grad_le u
  have hv : ‖TauCeti.Wkp.value 2 v‖ ≤ ‖v‖ := by
    rw [← TauCeti.Wkp.value_lowerOrder_one v]
    exact (TauCeti.W1p.norm_value_le (TauCeti.Wkp.lowerOrder 1 v)).trans
      (TauCeti.Wkp.norm_lowerOrder_le 1 v)
  exact hcs.trans (mul_le_mul hu hv (norm_nonneg _) (norm_nonneg _))

/-- Edgewise integration by parts on `(0, 1)` for `H²(0, 1)` functions (Equations (1.3)–(1.4),
`thesis.tex:219-225`). -/
theorem kirchhoff_integration_by_parts_edge_H2 (u v : EdgeH2) :
    (∫ x in Set.Ioo (0 : ℝ) 1, edgeH2SecondDeriv u x * (TauCeti.Wkp.value 2 v : ℝ → ℝ) x) -
      (∫ x in Set.Ioo (0 : ℝ) 1, edgeH2SecondDeriv v x * (TauCeti.Wkp.value 2 u : ℝ → ℝ) x) =
      (edgeH2Deriv u 1 * edgeH2Val v 1 - edgeH2Deriv u 0 * edgeH2Val v 0) -
        (edgeH2Deriv v 1 * edgeH2Val u 1 - edgeH2Deriv v 0 * edgeH2Val u 0) := by
  have hibp (a b : EdgeH2) :
      ∫ x in Set.Ioo (0 : ℝ) 1, edgeH2Deriv a x * edgeH2Deriv b x =
        (edgeH2Deriv a 1 * edgeH2Val b 1 - edgeH2Deriv a 0 * edgeH2Val b 0) -
          ∫ x in Set.Ioo (0 : ℝ) 1, edgeH2SecondDeriv a x * (TauCeti.Wkp.value 2 b : ℝ → ℝ) x := by
    have h := TauCeti.W1p.integral_intervalRepresentativeL_mul_gradient_eq_sub zero_lt_one
      (edgeH2DerivW1p a) (TauCeti.Wkp.firstOrder 1 b)
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo] at h
    have hL : ∫ x in Set.Ioo (0 : ℝ) 1, edgeH2Deriv a x * edgeH2Deriv b x =
        ∫ t in Set.Ioo (0 : ℝ) 1, TauCeti.W1p.intervalRepresentativeL zero_lt_one
          (edgeH2DerivW1p a) (Set.projIcc 0 1 zero_le_one t) *
          (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 b) : ℝ → ℝ) t := by
      refine MeasureTheory.integral_congr_ae ?_
      have hgb : (TauCeti.W1p.value (edgeH2DerivW1p b) : ℝ → ℝ) =
          TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 b) := by rw [edgeH2DerivW1p_value]
      filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL zero_lt_one
        (edgeH2DerivW1p b)] with t ht
      rw [hgb] at ht; rw [ht, edgeH2Deriv_def]
    have hR : ∫ t in Set.Ioo (0 : ℝ) 1, (TauCeti.W1p.gradient (edgeH2DerivW1p a) : ℝ → ℝ) t *
          TauCeti.W1p.intervalRepresentativeL zero_lt_one (TauCeti.Wkp.firstOrder 1 b)
            (Set.projIcc 0 1 zero_le_one t) =
        ∫ x in Set.Ioo (0 : ℝ) 1, edgeH2SecondDeriv a x * (TauCeti.Wkp.value 2 b : ℝ → ℝ) x := by
      refine MeasureTheory.integral_congr_ae ?_
      have hga : (TauCeti.W1p.gradient (edgeH2DerivW1p a) : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo 0 1)]
          edgeH2SecondDeriv a := by
        rw [edgeH2DerivW1p_gradient]
        filter_upwards [(ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).coeFn_compLpL
          (μ := volume.restrict (Set.Ioo (0 : ℝ) 1)) (p := 2)
          (TauCeti.Wkp.iteratedGradient 1 a)] with x hx
        exact hx
      have hvb := TauCeti.W1p.value_ae_eq_intervalRepresentativeL zero_lt_one
        (TauCeti.Wkp.firstOrder 1 b)
      rw [TauCeti.Wkp.value_firstOrder 1 b] at hvb
      filter_upwards [hga, hvb] with t ht1 ht2
      rw [ht1, ht2]
    have ha0 : (TauCeti.W1p.intervalTraceL zero_lt_one (edgeH2DerivW1p a)).1 = edgeH2Deriv a 0 := by
      simp [edgeH2Deriv, Set.projIcc_left]
    have ha1 : (TauCeti.W1p.intervalTraceL zero_lt_one (edgeH2DerivW1p a)).2 = edgeH2Deriv a 1 := by
      simp [edgeH2Deriv, Set.projIcc_right]
    have hb0 : (TauCeti.W1p.intervalTraceL zero_lt_one (TauCeti.Wkp.firstOrder 1 b)).1 =
        edgeH2Val b 0 := by
      simp [edgeH2Val, Set.projIcc_left]
    have hb1 : (TauCeti.W1p.intervalTraceL zero_lt_one (TauCeti.Wkp.firstOrder 1 b)).2 =
        edgeH2Val b 1 := by
      simp [edgeH2Val, Set.projIcc_right]
    rw [hL, h, hR, ha0, ha1, hb0, hb1]
  have huv := hibp u v
  have hvu := hibp v u
  have hcomm : (∫ x in Set.Ioo (0 : ℝ) 1, edgeH2Deriv u x * edgeH2Deriv v x) =
      ∫ x in Set.Ioo (0 : ℝ) 1, edgeH2Deriv v x * edgeH2Deriv u x :=
    MeasureTheory.integral_congr_ae (Eventually.of_forall fun _ ↦ mul_comm _ _)
  linarith

private lemma summable_prod_of_sq {u v : ((ℤ × ℤ) × Bool) → EdgeH2}
    (hu : Summable fun e ↦ ‖u e‖ ^ 2) (hv : Summable fun e ↦ ‖v e‖ ^ 2)
    {C : ℝ} (hC : 0 ≤ C) {f : ((ℤ × ℤ) × Bool) → ℝ}
    (hf : ∀ e, |f e| ≤ C * (‖u e‖ * ‖v e‖)) : Summable f := by
  have hmaj : Summable fun e ↦ (C / 2) * (‖u e‖ ^ 2 + ‖v e‖ ^ 2) :=
    (hu.add hv).mul_left (C / 2)
  refine hmaj.of_norm_bounded fun e ↦ ?_
  rw [Real.norm_eq_abs]
  refine (hf e).trans ?_
  have hsq : 0 ≤ (‖u e‖ - ‖v e‖) ^ 2 := sq_nonneg _
  have h2ab : ‖u e‖ * ‖v e‖ ≤ (‖u e‖ ^ 2 + ‖v e‖ ^ 2) / 2 := by linarith
  calc
    C * (‖u e‖ * ‖v e‖) ≤ C * ((‖u e‖ ^ 2 + ‖v e‖ ^ 2) / 2) :=
        mul_le_mul_of_nonneg_left h2ab hC
    _ = C / 2 * (‖u e‖ ^ 2 + ‖v e‖ ^ 2) := by ring

/-- Symmetry of `u ↦ u''` as an infinite lattice sum over `squareLatticeGraph`
(Equations (1.1)–(1.4), `thesis.tex:206-233`) for `H²(0, 1)` edge functions with finite
`ℓ²`-`H²` energy satisfying Kirchhoff vertex conditions. -/
theorem kirchhoff_schrodinger_symmetric_H2 {u v : ((ℤ × ℤ) × Bool) → EdgeH2}
    (huL2 : Summable fun e ↦ ‖u e‖ ^ 2) (hvL2 : Summable fun e ↦ ‖v e‖ ^ 2)
    (huK : HasKirchhoffCondH2 u) (hvK : HasKirchhoffCondH2 v) :
    Summable (fun e ↦
        ∫ x in Set.Ioo (0 : ℝ) 1,
          edgeH2SecondDeriv (u e) x * (TauCeti.Wkp.value 2 (v e) : ℝ → ℝ) x) ∧
      Summable (fun e ↦
        ∫ x in Set.Ioo (0 : ℝ) 1,
          edgeH2SecondDeriv (v e) x * (TauCeti.Wkp.value 2 (u e) : ℝ → ℝ) x) ∧
      (∑' e : (ℤ × ℤ) × Bool,
        ∫ x in Set.Ioo (0 : ℝ) 1,
          edgeH2SecondDeriv (u e) x * (TauCeti.Wkp.value 2 (v e) : ℝ → ℝ) x) =
        ∑' e : (ℤ × ℤ) × Bool,
          ∫ x in Set.Ioo (0 : ℝ) 1,
            edgeH2SecondDeriv (v e) x * (TauCeti.Wkp.value 2 (u e) : ℝ → ℝ) x := by
  let Iuv : ((ℤ × ℤ) × Bool) → ℝ := fun e ↦
    ∫ x in Set.Ioo (0 : ℝ) 1, edgeH2SecondDeriv (u e) x * (TauCeti.Wkp.value 2 (v e) : ℝ → ℝ) x
  let Ivu : ((ℤ × ℤ) × Bool) → ℝ := fun e ↦
    ∫ x in Set.Ioo (0 : ℝ) 1, edgeH2SecondDeriv (v e) x * (TauCeti.Wkp.value 2 (u e) : ℝ → ℝ) x
  have hIuv : Summable Iuv := summable_prod_of_sq huL2 hvL2 zero_le_one fun e ↦ by
    simpa [one_mul] using abs_integral_secondDeriv_mul_value_le (u e) (v e)
  have hIvu : Summable Ivu := summable_prod_of_sq hvL2 huL2 zero_le_one fun e ↦ by
    simpa [one_mul] using abs_integral_secondDeriv_mul_value_le (v e) (u e)
  refine ⟨hIuv, hIvu, ?_⟩
  let g : ((ℤ × ℤ) × Bool) → ℝ := fun e ↦
    edgeH2Deriv (u e) 1 * edgeH2Val (v e) 1 - edgeH2Deriv (v e) 1 * edgeH2Val (u e) 1
  let h : ((ℤ × ℤ) × Bool) → ℝ := fun e ↦
    edgeH2Deriv (u e) 0 * edgeH2Val (v e) 0 - edgeH2Deriv (v e) 0 * edgeH2Val (u e) 0
  have hg : Summable g := summable_prod_of_sq huL2 hvL2 (by norm_num : (0 : ℝ) ≤ 16) fun e ↦ by
    have h1 := mul_le_mul (abs_edgeH2Deriv_endpoint_le (u e) (Or.inr rfl))
      (abs_edgeH2Val_endpoint_le (v e) (Or.inr rfl)) (abs_nonneg _) (by positivity)
    have h2 := mul_le_mul (abs_edgeH2Deriv_endpoint_le (v e) (Or.inr rfl))
      (abs_edgeH2Val_endpoint_le (u e) (Or.inr rfl)) (abs_nonneg _) (by positivity)
    calc
      |g e| ≤ |edgeH2Deriv (u e) 1 * edgeH2Val (v e) 1| +
          |edgeH2Deriv (v e) 1 * edgeH2Val (u e) 1| := abs_sub _ _
      _ = |edgeH2Deriv (u e) 1| * |edgeH2Val (v e) 1| +
          |edgeH2Deriv (v e) 1| * |edgeH2Val (u e) 1| := by simp only [abs_mul]
      _ ≤ (4 * ‖u e‖) * (2 * ‖v e‖) + (4 * ‖v e‖) * (2 * ‖u e‖) := add_le_add h1 h2
      _ = 16 * (‖u e‖ * ‖v e‖) := by ring
  have hh : Summable h := summable_prod_of_sq huL2 hvL2 (by norm_num : (0 : ℝ) ≤ 16) fun e ↦ by
    have h1 := mul_le_mul (abs_edgeH2Deriv_endpoint_le (u e) (Or.inl rfl))
      (abs_edgeH2Val_endpoint_le (v e) (Or.inl rfl)) (abs_nonneg _) (by positivity)
    have h2 := mul_le_mul (abs_edgeH2Deriv_endpoint_le (v e) (Or.inl rfl))
      (abs_edgeH2Val_endpoint_le (u e) (Or.inl rfl)) (abs_nonneg _) (by positivity)
    calc
      |h e| ≤ |edgeH2Deriv (u e) 0 * edgeH2Val (v e) 0| +
          |edgeH2Deriv (v e) 0 * edgeH2Val (u e) 0| := abs_sub _ _
      _ = |edgeH2Deriv (u e) 0| * |edgeH2Val (v e) 0| +
          |edgeH2Deriv (v e) 0| * |edgeH2Val (u e) 0| := by simp only [abs_mul]
      _ ≤ (4 * ‖u e‖) * (2 * ‖v e‖) + (4 * ‖v e‖) * (2 * ‖u e‖) := add_le_add h1 h2
      _ = 16 * (‖u e‖ * ‖v e‖) := by ring
  have hgF : Summable fun p : ℤ × ℤ ↦ g (p, false) :=
    hg.comp_injective fun p q hpq ↦ by simpa using hpq
  have hgT : Summable fun p : ℤ × ℤ ↦ g (p, true) :=
    hg.comp_injective fun p q hpq ↦ by simpa using hpq
  have hhF : Summable fun p : ℤ × ℤ ↦ h (p, false) :=
    hh.comp_injective fun p q hpq ↦ by simpa using hpq
  have hhT : Summable fun p : ℤ × ℤ ↦ h (p, true) :=
    hh.comp_injective fun p q hpq ↦ by simpa using hpq
  let eShiftX : (ℤ × ℤ) ≃ (ℤ × ℤ) :=
    ⟨fun p ↦ (p.1 - 1, p.2), fun p ↦ (p.1 + 1, p.2), fun ⟨_, _⟩ ↦ by simp, fun ⟨_, _⟩ ↦ by simp⟩
  let eShiftY : (ℤ × ℤ) ≃ (ℤ × ℤ) :=
    ⟨fun p ↦ (p.1, p.2 + 1), fun p ↦ (p.1, p.2 - 1), fun ⟨_, _⟩ ↦ by simp, fun ⟨_, _⟩ ↦ by simp⟩
  have hgF' : Summable fun p : ℤ × ℤ ↦ g (eShiftX p, false) :=
    hgF.comp_injective eShiftX.injective
  have hgT' : Summable fun p : ℤ × ℤ ↦ g (eShiftY p, true) :=
    hgT.comp_injective eShiftY.injective
  have hsum_split : ∀ {f : ((ℤ × ℤ) × Bool) → ℝ}, Summable f →
      (∑' e : (ℤ × ℤ) × Bool, f e) = (∑' p : ℤ × ℤ, f (p, false)) + ∑' p : ℤ × ℤ, f (p, true) := by
    intro f hf
    let eqv : (ℤ × ℤ) ⊕ (ℤ × ℤ) ≃ ((ℤ × ℤ) × Bool) :=
      { toFun := Sum.elim (fun p ↦ (p, false)) (fun p ↦ (p, true))
        invFun := fun ⟨p, b⟩ ↦ if b then Sum.inr p else Sum.inl p
        left_inv := by rintro (p | p) <;> rfl
        right_inv := by rintro ⟨p, b⟩; cases b <;> rfl }
    rw [← eqv.tsum_eq]
    have hL : Summable ((f ∘ eqv) ∘ Sum.inl) := (hf.comp_injective eqv.injective).comp_injective
      Sum.inl_injective
    have hR : Summable ((f ∘ eqv) ∘ Sum.inr) := (hf.comp_injective eqv.injective).comp_injective
      Sum.inr_injective
    exact hL.tsum_sum hR
  rw [← sub_eq_zero, ← hIuv.tsum_sub hIvu]
  have hibp_fun : (fun e ↦ Iuv e - Ivu e) = fun e ↦ g e - h e := by
    ext e; dsimp [Iuv, Ivu, g, h]
    rw [kirchhoff_integration_by_parts_edge_H2 (u e) (v e)]; ring
  rw [hibp_fun, hg.tsum_sub hh, hsum_split hg, hsum_split hh,
    ← eShiftX.tsum_eq (fun p ↦ g (p, false)), ← eShiftY.tsum_eq (fun p ↦ g (p, true))]
  have hcomb :
      ((∑' p : ℤ × ℤ, g (eShiftX p, false)) + ∑' p : ℤ × ℤ, g (eShiftY p, true)) -
        ((∑' p : ℤ × ℤ, h (p, false)) + ∑' p : ℤ × ℤ, h (p, true)) =
      ∑' p : ℤ × ℤ,
        ((g (eShiftX p, false) + g (eShiftY p, true)) - (h (p, false) + h (p, true))) := by
    rw [← hgF'.tsum_add hgT', ← hhF.tsum_add hhT, ← (hgF'.add hgT').tsum_sub (hhF.add hhT)]
  rw [hcomb]
  have hzero : ∀ p : ℤ × ℤ,
      (g (eShiftX p, false) + g (eShiftY p, true)) - (h (p, false) + h (p, true)) = 0 := by
    rintro ⟨m, n⟩
    rcases huK m n with ⟨hu1, hu2, hu3, huf⟩; rcases hvK m n with ⟨hv1, hv2, hv3, hvf⟩
    dsimp [g, h, eShiftX, eShiftY]
    rw [← hv1, hv2, hv3, ← hu1, hu2, hu3]
    linear_combination -edgeH2Val (v ((m, n), false)) 0 * huf +
      edgeH2Val (u ((m, n), false)) 0 * hvf
  simp_rw [hzero, tsum_zero]

private lemma integrable_secondDeriv_mul_value (a b : EdgeH2) :
    IntegrableOn (fun x ↦ edgeH2SecondDeriv a x * (TauCeti.Wkp.value 2 b : ℝ → ℝ) x)
      (Set.Ioo (0 : ℝ) 1) volume := by
  have ha : MemLp (edgeH2SecondDeriv a) 2 (volume.restrict (Set.Ioo 0 1)) := by
    change MemLp (fun x ↦ (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ))
      (TauCeti.Wkp.iteratedGradient 1 a x)) 2 (volume.restrict (Set.Ioo 0 1))
    exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).comp_memLp (TauCeti.Wkp.iteratedGradient 1 a)
  exact ha.integrable_mul (Lp.memLp _)

private lemma integral_complex_pair_split (a₁ a₂ b₁ b₂ : EdgeH2) (s₁ s₂ : ℝ) :
    (∫ x in Set.Ioo (0 : ℝ) 1,
      ((edgeH2SecondDeriv a₁ x : ℂ) + I * (s₁ : ℂ) * (edgeH2SecondDeriv a₂ x : ℂ)) *
        (((TauCeti.Wkp.value 2 b₁ : ℝ → ℝ) x : ℂ) +
          I * (s₂ : ℂ) * ((TauCeti.Wkp.value 2 b₂ : ℝ → ℝ) x : ℂ))) =
      ((∫ x in Set.Ioo (0 : ℝ) 1,
          edgeH2SecondDeriv a₁ x * (TauCeti.Wkp.value 2 b₁ : ℝ → ℝ) x : ℝ) : ℂ) -
        (s₁ : ℂ) * (s₂ : ℂ) * ((∫ x in Set.Ioo (0 : ℝ) 1,
          edgeH2SecondDeriv a₂ x * (TauCeti.Wkp.value 2 b₂ : ℝ → ℝ) x : ℝ) : ℂ) +
        I * ((s₂ : ℂ) * ((∫ x in Set.Ioo (0 : ℝ) 1,
            edgeH2SecondDeriv a₁ x * (TauCeti.Wkp.value 2 b₂ : ℝ → ℝ) x : ℝ) : ℂ) +
          (s₁ : ℂ) * ((∫ x in Set.Ioo (0 : ℝ) 1,
            edgeH2SecondDeriv a₂ x * (TauCeti.Wkp.value 2 b₁ : ℝ → ℝ) x : ℝ) : ℂ)) := by
  let f11 : ℝ → ℝ := fun x ↦ edgeH2SecondDeriv a₁ x * (TauCeti.Wkp.value 2 b₁ : ℝ → ℝ) x
  let f22 : ℝ → ℝ := fun x ↦ edgeH2SecondDeriv a₂ x * (TauCeti.Wkp.value 2 b₂ : ℝ → ℝ) x
  let f12 : ℝ → ℝ := fun x ↦ edgeH2SecondDeriv a₁ x * (TauCeti.Wkp.value 2 b₂ : ℝ → ℝ) x
  let f21 : ℝ → ℝ := fun x ↦ edgeH2SecondDeriv a₂ x * (TauCeti.Wkp.value 2 b₁ : ℝ → ℝ) x
  have hcongr :
      (fun x ↦ ((edgeH2SecondDeriv a₁ x : ℂ) + I * (s₁ : ℂ) * (edgeH2SecondDeriv a₂ x : ℂ)) *
        (((TauCeti.Wkp.value 2 b₁ : ℝ → ℝ) x : ℂ) +
          I * (s₂ : ℂ) * ((TauCeti.Wkp.value 2 b₂ : ℝ → ℝ) x : ℂ))) =
        fun x ↦ (((f11 x : ℂ) - (s₁ : ℂ) * (s₂ : ℂ) * (f22 x : ℂ)) +
          I * ((s₂ : ℂ) * (f12 x : ℂ) + (s₁ : ℂ) * (f21 x : ℂ))) := by
    ext x; dsimp [f11, f22, f12, f21]
    have hI2 : I * I = -1 := by simp
    calc
      ((edgeH2SecondDeriv a₁ x : ℂ) + I * (s₁ : ℂ) * (edgeH2SecondDeriv a₂ x : ℂ)) *
          (((TauCeti.Wkp.value 2 b₁ : ℝ → ℝ) x : ℂ) +
            I * (s₂ : ℂ) * ((TauCeti.Wkp.value 2 b₂ : ℝ → ℝ) x : ℂ))
          = ((edgeH2SecondDeriv a₁ x : ℂ) * ((TauCeti.Wkp.value 2 b₁ : ℝ → ℝ) x : ℂ)) +
              (I * I) * (s₁ : ℂ) * (s₂ : ℂ) *
                ((edgeH2SecondDeriv a₂ x : ℂ) * ((TauCeti.Wkp.value 2 b₂ : ℝ → ℝ) x : ℂ)) +
              I * ((s₂ : ℂ) * ((edgeH2SecondDeriv a₁ x : ℂ) *
                ((TauCeti.Wkp.value 2 b₂ : ℝ → ℝ) x : ℂ)) +
                (s₁ : ℂ) * ((edgeH2SecondDeriv a₂ x : ℂ) *
                ((TauCeti.Wkp.value 2 b₁ : ℝ → ℝ) x : ℂ))) := by ring
      _ = (((edgeH2SecondDeriv a₁ x * (TauCeti.Wkp.value 2 b₁ : ℝ → ℝ) x : ℝ) : ℂ) -
              (s₁ : ℂ) * (s₂ : ℂ) *
                ((edgeH2SecondDeriv a₂ x * (TauCeti.Wkp.value 2 b₂ : ℝ → ℝ) x : ℝ) : ℂ)) +
            I * ((s₂ : ℂ) *
                ((edgeH2SecondDeriv a₁ x * (TauCeti.Wkp.value 2 b₂ : ℝ → ℝ) x : ℝ) : ℂ) +
              (s₁ : ℂ) *
                ((edgeH2SecondDeriv a₂ x * (TauCeti.Wkp.value 2 b₁ : ℝ → ℝ) x : ℝ) : ℂ)) := by
          rw [hI2]; push_cast; ring
  have hi11 : Integrable (fun x ↦ (f11 x : ℂ)) (volume.restrict (Set.Ioo 0 1)) :=
    (integrable_secondDeriv_mul_value a₁ b₁).ofReal
  have hi22 : Integrable (fun x ↦ (s₁ : ℂ) * (s₂ : ℂ) * (f22 x : ℂ))
      (volume.restrict (Set.Ioo 0 1)) :=
    (integrable_secondDeriv_mul_value a₂ b₂).ofReal.const_mul _
  have hi12 : Integrable (fun x ↦ (s₂ : ℂ) * (f12 x : ℂ)) (volume.restrict (Set.Ioo 0 1)) :=
    (integrable_secondDeriv_mul_value a₁ b₂).ofReal.const_mul _
  have hi21 : Integrable (fun x ↦ (s₁ : ℂ) * (f21 x : ℂ)) (volume.restrict (Set.Ioo 0 1)) :=
    (integrable_secondDeriv_mul_value a₂ b₁).ofReal.const_mul _
  have hL : Integrable (fun x ↦ (f11 x : ℂ) - (s₁ : ℂ) * (s₂ : ℂ) * (f22 x : ℂ))
      (volume.restrict (Set.Ioo 0 1)) := hi11.sub hi22
  have hR12 : Integrable (fun x ↦ (s₂ : ℂ) * (f12 x : ℂ) + (s₁ : ℂ) * (f21 x : ℂ))
      (volume.restrict (Set.Ioo 0 1)) := hi12.add hi21
  have hR : Integrable (fun x ↦ I * ((s₂ : ℂ) * (f12 x : ℂ) + (s₁ : ℂ) * (f21 x : ℂ)))
      (volume.restrict (Set.Ioo 0 1)) := hR12.const_mul I
  have hio : ∀ a b : EdgeH2,
      (∫ x in Set.Ioo (0 : ℝ) 1,
        ((edgeH2SecondDeriv a x * (TauCeti.Wkp.value 2 b : ℝ → ℝ) x : ℝ) : ℂ)) =
      ((∫ x in Set.Ioo (0 : ℝ) 1,
        edgeH2SecondDeriv a x * (TauCeti.Wkp.value 2 b : ℝ → ℝ) x : ℝ) : ℂ) := fun a b ↦ by
    simpa [Complex.ofRealCLM_apply] using
      Complex.ofRealCLM.integral_comp_comm (integrable_secondDeriv_mul_value a b)
  rw [hcongr, integral_add hL hR, integral_sub hi11 hi22, integral_const_mul,
    integral_const_mul, integral_add hi12 hi21, integral_const_mul, integral_const_mul]
  dsimp only [f11, f22, f12, f21]
  rw [hio a₁ b₁, hio a₂ b₂, hio a₁ b₂, hio a₂ b₁]

/-- Complex-valued `H²(0, 1)` infinite-lattice Kirchhoff symmetry (Equations (1.1)–(1.4),
`thesis.tex:206-233`) for bilinear and sesquilinear pairings on `EdgeH2 × EdgeH2`. -/
theorem kirchhoff_schrodinger_symmetric_H2_complex
    {u v : ((ℤ × ℤ) × Bool) → EdgeH2 × EdgeH2}
    (huL2_re : Summable fun e ↦ ‖(u e).1‖ ^ 2) (huL2_im : Summable fun e ↦ ‖(u e).2‖ ^ 2)
    (hvL2_re : Summable fun e ↦ ‖(v e).1‖ ^ 2) (hvL2_im : Summable fun e ↦ ‖(v e).2‖ ^ 2)
    (huK_re : HasKirchhoffCondH2 (fun e ↦ (u e).1))
    (huK_im : HasKirchhoffCondH2 (fun e ↦ (u e).2))
    (hvK_re : HasKirchhoffCondH2 (fun e ↦ (v e).1))
    (hvK_im : HasKirchhoffCondH2 (fun e ↦ (v e).2)) :
    let uDD : ((ℤ × ℤ) × Bool) → ℝ → ℂ := fun e x ↦
      ((edgeH2SecondDeriv (u e).1 x : ℂ) + I * (edgeH2SecondDeriv (u e).2 x : ℂ))
    let vDD : ((ℤ × ℤ) × Bool) → ℝ → ℂ := fun e x ↦
      ((edgeH2SecondDeriv (v e).1 x : ℂ) + I * (edgeH2SecondDeriv (v e).2 x : ℂ))
    let uVal : ((ℤ × ℤ) × Bool) → ℝ → ℂ := fun e x ↦
      (((TauCeti.Wkp.value 2 (u e).1 : ℝ → ℝ) x : ℂ) +
        I * ((TauCeti.Wkp.value 2 (u e).2 : ℝ → ℝ) x : ℂ))
    let vVal : ((ℤ × ℤ) × Bool) → ℝ → ℂ := fun e x ↦
      (((TauCeti.Wkp.value 2 (v e).1 : ℝ → ℝ) x : ℂ) +
        I * ((TauCeti.Wkp.value 2 (v e).2 : ℝ → ℝ) x : ℂ))
    Summable (fun e : (ℤ × ℤ) × Bool ↦ ∫ x in Set.Ioo (0 : ℝ) 1, uDD e x * vVal e x) ∧
    Summable (fun e : (ℤ × ℤ) × Bool ↦ ∫ x in Set.Ioo (0 : ℝ) 1, vDD e x * uVal e x) ∧
    Summable (fun e : (ℤ × ℤ) × Bool ↦
      ∫ x in Set.Ioo (0 : ℝ) 1, uDD e x * starRingEnd ℂ (vVal e x)) ∧
    Summable (fun e : (ℤ × ℤ) × Bool ↦
      ∫ x in Set.Ioo (0 : ℝ) 1, uVal e x * starRingEnd ℂ (vDD e x)) ∧
    (∑' e : (ℤ × ℤ) × Bool, ∫ x in Set.Ioo (0 : ℝ) 1, uDD e x * vVal e x) =
      (∑' e : (ℤ × ℤ) × Bool, ∫ x in Set.Ioo (0 : ℝ) 1, vDD e x * uVal e x) ∧
    (∑' e : (ℤ × ℤ) × Bool, ∫ x in Set.Ioo (0 : ℝ) 1, uDD e x * starRingEnd ℂ (vVal e x)) =
      ∑' e : (ℤ × ℤ) × Bool, ∫ x in Set.Ioo (0 : ℝ) 1, uVal e x * starRingEnd ℂ (vDD e x) := by
  dsimp only
  have h11 := kirchhoff_schrodinger_symmetric_H2 huL2_re hvL2_re huK_re hvK_re
  have h12 := kirchhoff_schrodinger_symmetric_H2 huL2_re hvL2_im huK_re hvK_im
  have h21 := kirchhoff_schrodinger_symmetric_H2 huL2_im hvL2_re huK_im hvK_re
  have h22 := kirchhoff_schrodinger_symmetric_H2 huL2_im hvL2_im huK_im hvK_im
  have hsum_cast : ∀ {f : ((ℤ × ℤ) × Bool) → ℝ}, Summable f →
      (∑' e, (f e : ℂ)) = ((∑' e, f e : ℝ) : ℂ) := fun hf ↦
    (Complex.ofRealCLM.map_tsum hf).symm
  have hofR : ∀ {f : ((ℤ × ℤ) × Bool) → ℝ}, Summable f →
      Summable fun e ↦ (f e : ℂ) := fun hf ↦ Complex.ofRealCLM.summable hf
  have hL_bilin : (fun e ↦ ∫ x in Set.Ioo (0 : ℝ) 1,
      ((edgeH2SecondDeriv (u e).1 x : ℂ) + I * (edgeH2SecondDeriv (u e).2 x : ℂ)) *
        (((TauCeti.Wkp.value 2 (v e).1 : ℝ → ℝ) x : ℂ) +
          I * ((TauCeti.Wkp.value 2 (v e).2 : ℝ → ℝ) x : ℂ))) =
      fun e ↦
        (((∫ x in Set.Ioo (0 : ℝ) 1,
            edgeH2SecondDeriv (u e).1 x * (TauCeti.Wkp.value 2 (v e).1 : ℝ → ℝ) x : ℝ) : ℂ) -
          ((∫ x in Set.Ioo (0 : ℝ) 1,
            edgeH2SecondDeriv (u e).2 x * (TauCeti.Wkp.value 2 (v e).2 : ℝ → ℝ) x : ℝ) : ℂ)) +
        I * (((∫ x in Set.Ioo (0 : ℝ) 1,
            edgeH2SecondDeriv (u e).1 x * (TauCeti.Wkp.value 2 (v e).2 : ℝ → ℝ) x : ℝ) : ℂ) +
          ((∫ x in Set.Ioo (0 : ℝ) 1,
            edgeH2SecondDeriv (u e).2 x * (TauCeti.Wkp.value 2 (v e).1 : ℝ → ℝ) x : ℝ) : ℂ)) := by
    ext e
    have hs := integral_complex_pair_split (u e).1 (u e).2 (v e).1 (v e).2 1 1
    simp only [ofReal_one, one_mul, mul_one] at hs; exact hs
  have hR_bilin : (fun e ↦ ∫ x in Set.Ioo (0 : ℝ) 1,
      ((edgeH2SecondDeriv (v e).1 x : ℂ) + I * (edgeH2SecondDeriv (v e).2 x : ℂ)) *
        (((TauCeti.Wkp.value 2 (u e).1 : ℝ → ℝ) x : ℂ) +
          I * ((TauCeti.Wkp.value 2 (u e).2 : ℝ → ℝ) x : ℂ))) =
      fun e ↦
        (((∫ x in Set.Ioo (0 : ℝ) 1,
            edgeH2SecondDeriv (v e).1 x * (TauCeti.Wkp.value 2 (u e).1 : ℝ → ℝ) x : ℝ) : ℂ) -
          ((∫ x in Set.Ioo (0 : ℝ) 1,
            edgeH2SecondDeriv (v e).2 x * (TauCeti.Wkp.value 2 (u e).2 : ℝ → ℝ) x : ℝ) : ℂ)) +
        I * (((∫ x in Set.Ioo (0 : ℝ) 1,
            edgeH2SecondDeriv (v e).1 x * (TauCeti.Wkp.value 2 (u e).2 : ℝ → ℝ) x : ℝ) : ℂ) +
          ((∫ x in Set.Ioo (0 : ℝ) 1,
            edgeH2SecondDeriv (v e).2 x * (TauCeti.Wkp.value 2 (u e).1 : ℝ → ℝ) x : ℝ) : ℂ)) := by
    ext e
    have hs := integral_complex_pair_split (v e).1 (v e).2 (u e).1 (u e).2 1 1
    simp only [ofReal_one, one_mul, mul_one] at hs; exact hs
  have s11 := hofR h11.1; have s22 := hofR h22.1; have s12 := hofR h12.1; have s21 := hofR h21.1
  have t11 := hofR h11.2.1; have t22 := hofR h22.2.1
  have t21 := hofR h21.2.1; have t12 := hofR h12.2.1
  have hstar : ∀ x y : ℝ,
      starRingEnd ℂ ((x : ℂ) + I * (y : ℂ)) = (x : ℂ) + I * (-1 : ℂ) * (y : ℂ) := by
    intro x y; simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]; ring
  have hL_sesq : (fun e ↦ ∫ x in Set.Ioo (0 : ℝ) 1,
      ((edgeH2SecondDeriv (u e).1 x : ℂ) + I * (edgeH2SecondDeriv (u e).2 x : ℂ)) *
        starRingEnd ℂ (((TauCeti.Wkp.value 2 (v e).1 : ℝ → ℝ) x : ℂ) +
          I * ((TauCeti.Wkp.value 2 (v e).2 : ℝ → ℝ) x : ℂ))) =
      fun e ↦
        (((∫ x in Set.Ioo (0 : ℝ) 1,
            edgeH2SecondDeriv (u e).1 x * (TauCeti.Wkp.value 2 (v e).1 : ℝ → ℝ) x : ℝ) : ℂ) -
          (1 : ℂ) * (-1 : ℂ) * ((∫ x in Set.Ioo (0 : ℝ) 1,
            edgeH2SecondDeriv (u e).2 x * (TauCeti.Wkp.value 2 (v e).2 : ℝ → ℝ) x : ℝ) : ℂ)) +
        I * ((-1 : ℂ) * ((∫ x in Set.Ioo (0 : ℝ) 1,
            edgeH2SecondDeriv (u e).1 x * (TauCeti.Wkp.value 2 (v e).2 : ℝ → ℝ) x : ℝ) : ℂ) +
          (1 : ℂ) * ((∫ x in Set.Ioo (0 : ℝ) 1,
            edgeH2SecondDeriv (u e).2 x * (TauCeti.Wkp.value 2 (v e).1 : ℝ → ℝ) x : ℝ) : ℂ)) := by
    ext e; simp_rw [hstar]
    have hs := integral_complex_pair_split (u e).1 (u e).2 (v e).1 (v e).2 1 (-1)
    simp only [ofReal_one, ofReal_neg, mul_one] at hs; exact hs
  have hR_sesq : (fun e ↦ ∫ x in Set.Ioo (0 : ℝ) 1,
      (((TauCeti.Wkp.value 2 (u e).1 : ℝ → ℝ) x : ℂ) +
        I * ((TauCeti.Wkp.value 2 (u e).2 : ℝ → ℝ) x : ℂ)) *
        starRingEnd ℂ ((edgeH2SecondDeriv (v e).1 x : ℂ) +
          I * (edgeH2SecondDeriv (v e).2 x : ℂ))) =
      fun e ↦
        (((∫ x in Set.Ioo (0 : ℝ) 1,
            edgeH2SecondDeriv (v e).1 x * (TauCeti.Wkp.value 2 (u e).1 : ℝ → ℝ) x : ℝ) : ℂ) -
          (-1 : ℂ) * ((∫ x in Set.Ioo (0 : ℝ) 1,
            edgeH2SecondDeriv (v e).2 x * (TauCeti.Wkp.value 2 (u e).2 : ℝ → ℝ) x : ℝ) : ℂ)) +
        I * (((∫ x in Set.Ioo (0 : ℝ) 1,
            edgeH2SecondDeriv (v e).1 x * (TauCeti.Wkp.value 2 (u e).2 : ℝ → ℝ) x : ℝ) : ℂ) +
          (-1 : ℂ) * ((∫ x in Set.Ioo (0 : ℝ) 1,
            edgeH2SecondDeriv (v e).2 x * (TauCeti.Wkp.value 2 (u e).1 : ℝ → ℝ) x : ℝ) : ℂ)) := by
    ext e; simp_rw [hstar, mul_comm (((TauCeti.Wkp.value 2 (u e).1 : ℝ → ℝ) _ : ℂ) + _)]
    have hs := integral_complex_pair_split (v e).1 (v e).2 (u e).1 (u e).2 (-1) 1
    simp only [ofReal_one, ofReal_neg, mul_one, one_mul] at hs; exact hs
  have ss11 := hofR h11.1; have ss22 := (hofR h22.1).mul_left ((1 : ℂ) * (-1 : ℂ))
  have ss12 := (hofR h12.1).mul_left (-1 : ℂ); have ss21 := (hofR h21.1).mul_left (1 : ℂ)
  have st11 := hofR h11.2.1; have st22 := (hofR h22.2.1).mul_left (-1 : ℂ)
  have st21 := hofR h21.2.1; have st12 := (hofR h12.2.1).mul_left (-1 : ℂ)
  refine ⟨hL_bilin ▸ (s11.sub s22).add ((s12.add s21).mul_left I),
    hR_bilin ▸ (t11.sub t22).add ((t21.add t12).mul_left I),
    hL_sesq ▸ (ss11.sub ss22).add ((ss12.add ss21).mul_left I),
    hR_sesq ▸ (st11.sub st22).add ((st21.add st12).mul_left I), ?_, ?_⟩
  · rw [hL_bilin, hR_bilin, (s11.sub s22).tsum_add ((s12.add s21).mul_left I),
      s11.tsum_sub s22, tsum_mul_left, s12.tsum_add s21,
      (t11.sub t22).tsum_add ((t21.add t12).mul_left I), t11.tsum_sub t22, tsum_mul_left,
      t21.tsum_add t12, hsum_cast h11.1, hsum_cast h22.1, hsum_cast h12.1, hsum_cast h21.1,
      hsum_cast h11.2.1, hsum_cast h22.2.1, hsum_cast h21.2.1, hsum_cast h12.2.1,
      h11.2.2, h22.2.2, h12.2.2, h21.2.2]
    ring
  · rw [hL_sesq, hR_sesq, (ss11.sub ss22).tsum_add ((ss12.add ss21).mul_left I),
      ss11.tsum_sub ss22, tsum_mul_left, tsum_mul_left, ss12.tsum_add ss21, tsum_mul_left,
      tsum_mul_left, (st11.sub st22).tsum_add ((st21.add st12).mul_left I),
      st11.tsum_sub st22, tsum_mul_left, tsum_mul_left, st21.tsum_add st12, tsum_mul_left,
      hsum_cast h11.1, hsum_cast h22.1, hsum_cast h12.1, hsum_cast h21.1,
      hsum_cast h11.2.1, hsum_cast h22.2.1, hsum_cast h21.2.1, hsum_cast h12.2.1,
      h11.2.2, h22.2.2, h12.2.2, h21.2.2]
    ring

/-- Unconditional non-degenerate witness for `kirchhoff_schrodinger_symmetric_H2`: a nonzero
`H²(0, 1)` wave supported on a `4`-edge square plaquette with finite `ℓ²`-`H²` energy satisfying
`HasKirchhoffCondH2`. -/
theorem kirchhoff_schrodinger_symmetric_H2_nonvacuity :
    ∃ u : ((ℤ × ℤ) × Bool) → EdgeH2,
      Summable (fun e ↦ ‖u e‖ ^ 2) ∧ HasKirchhoffCondH2 u ∧
        edgeH2Val (u ((0, 1), false)) (1 / 2) ≠ 0 := by
  classical
  let f : ℝ → ℝ := fun x ↦ Real.sin (Real.pi * x)
  let f' : ℝ → ℝ := fun x ↦ Real.pi * Real.cos (Real.pi * x)
  have hf_cd : ContDiff ℝ 2 f := Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
  have hf'_cont : Continuous f' :=
    continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  have hf_deriv : ∀ x : ℝ, HasDerivAt f (f' x) x := fun x ↦ by
    have h := (Real.hasDerivAt_sin (Real.pi * x)).comp x ((hasDerivAt_id x).const_mul Real.pi)
    simpa [f, f', Function.comp_def, mul_comm] using h
  have hf_memLp : ∀ i ≤ 2, MemLp (iteratedFDeriv ℝ i f) 2
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) := fun i hi ↦ by
    have hcont : Continuous (iteratedFDeriv ℝ i f) :=
      hf_cd.continuous_iteratedFDeriv (by exact_mod_cast hi)
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont.continuousOn
    have : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) := ⟨by simp⟩
    refine MemLp.of_bound hcont.aestronglyMeasurable C ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact hC x (Set.Ioo_subset_Icc_self hx)
  obtain ⟨w, hw⟩ := TauCeti.Wkp.exists_value_ae_eq_of_contDiffOn (mu := volume)
    (Omega := unitIntervalOpen) (p := 2) 2 hf_cd.contDiffOn hf_memLp
  have hval_eq : ∀ x ∈ Set.Icc (0 : ℝ) 1, edgeH2Val w x = f x := by
    intro x hx
    have hrep : TauCeti.W1p.intervalRepresentativeL zero_lt_one (TauCeti.Wkp.firstOrder 1 w) =
        ⟨fun t : Set.Icc (0 : ℝ) 1 ↦ f t.1, hf_cd.continuous.continuousOn.domRestrict⟩ := by
      rw [TauCeti.W1p.intervalRepresentativeL_eq_iff, TauCeti.Wkp.value_firstOrder]
      filter_upwards [hw, ae_restrict_mem measurableSet_Ioo] with t ht ht_mem
      change (TauCeti.Wkp.value 2 w : ℝ → ℝ) t = f (Set.projIcc 0 1 zero_le_one t)
      rw [ht, Set.projIcc_of_mem zero_le_one (Set.Ioo_subset_Icc_self ht_mem)]
    rw [edgeH2Val, hrep]
    change f (Set.projIcc 0 1 zero_le_one x) = f x
    rw [Set.projIcc_of_mem zero_le_one hx]
  have hd_cont : Continuous fun x ↦ edgeH2Deriv w x - f' x :=
    ((TauCeti.W1p.continuous_intervalRepresentativeL_projIcc zero_lt_one
      (edgeH2DerivW1p w)).sub hf'_cont)
  have hint_zero : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      ∫ r in (0 : ℝ)..x, (edgeH2Deriv w r - f' r) = 0 := by
    intro x hx
    have hint1 : ∫ r in (0 : ℝ)..x, edgeH2Deriv w r = edgeH2Val w x - edgeH2Val w 0 := by
      have h0 : ∫ r in (0 : ℝ)..x,
          (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 w) : ℝ → ℝ) r =
          edgeH2Val w x - edgeH2Val w 0 := by
        have hg := TauCeti.W1p.integral_gradient_eq_intervalRepresentativeL_sub zero_lt_one
          (TauCeti.Wkp.firstOrder 1 w) ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ ⟨x, hx⟩
        simpa [edgeH2Val, Set.projIcc_of_mem zero_le_one hx, Set.projIcc_left] using hg
      rw [← h0, intervalIntegral.integral_of_le hx.1, intervalIntegral.integral_of_le hx.1,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      refine MeasureTheory.integral_congr_ae ?_
      have hga : (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 w) : ℝ → ℝ)
          =ᵐ[volume.restrict (Set.Ioo 0 1)] edgeH2Deriv w := by
        rw [← edgeH2DerivW1p_value]
        exact TauCeti.W1p.value_ae_eq_intervalRepresentativeL zero_lt_one (edgeH2DerivW1p w)
      exact ae_restrict_of_ae_restrict_of_subset (Set.Ioo_subset_Ioo_right hx.2) hga.symm
    have hint2 : ∫ r in (0 : ℝ)..x, f' r = f x - f 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hf_deriv r)
        (hf'_cont.intervalIntegrable 0 x)
    have hcont1 : IntervalIntegrable (edgeH2Deriv w) volume 0 x :=
      (TauCeti.W1p.continuous_intervalRepresentativeL_projIcc zero_lt_one
        (edgeH2DerivW1p w)).intervalIntegrable 0 x
    rw [intervalIntegral.integral_sub hcont1 (hf'_cont.intervalIntegrable 0 x), hint1, hint2,
      hval_eq x hx, hval_eq 0 (Set.left_mem_Icc.mpr zero_le_one)]
    ring
  have hderiv_Ioo : ∀ x ∈ Set.Ioo (0 : ℝ) 1, edgeH2Deriv w x - f' x = 0 := fun x hx ↦ by
    have hD := intervalIntegral.integral_hasDerivAt_right (hd_cont.intervalIntegrable 0 x)
      (hd_cont.stronglyMeasurableAtFilter volume (nhds x)) hd_cont.continuousAt
    have heq : (fun t ↦ ∫ r in (0 : ℝ)..t, (edgeH2Deriv w r - f' r)) =ᶠ[nhds x] fun _ ↦ 0 := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
      exact hint_zero t (Set.Ioo_subset_Icc_self ht)
    exact (hD.congr_of_eventuallyEq heq.symm).unique (hasDerivAt_const x 0)
  have hderiv_eq : ∀ x ∈ Set.Icc (0 : ℝ) 1, edgeH2Deriv w x = f' x := fun x hx ↦ by
    have hcl : Set.Icc (0 : ℝ) 1 ⊆ closure (Set.Ioo (0 : ℝ) 1) := by rw [closure_Ioo zero_ne_one]
    exact sub_eq_zero.mp (Set.EqOn.closure hderiv_Ioo hd_cont continuous_const (hcl hx))
  have hw0 : edgeH2Val w 0 = 0 := by simpa [f] using hval_eq 0 (Set.left_mem_Icc.mpr zero_le_one)
  have hw1 : edgeH2Val w 1 = 0 := by simpa [f] using hval_eq 1 (Set.right_mem_Icc.mpr zero_le_one)
  have hdw0 : edgeH2Deriv w 0 = Real.pi := by
    simpa [f'] using hderiv_eq 0 (Set.left_mem_Icc.mpr zero_le_one)
  have hdw1 : edgeH2Deriv w 1 = -Real.pi := by
    simpa [f', Real.cos_pi] using hderiv_eq 1 (Set.right_mem_Icc.mpr zero_le_one)
  let e₁ : (ℤ × ℤ) × Bool := ((0, 1), false)
  let e₂ : (ℤ × ℤ) × Bool := ((1, 1), true)
  let e₃ : (ℤ × ℤ) × Bool := ((0, 0), false)
  let e₄ : (ℤ × ℤ) × Bool := ((0, 1), true)
  let u : ((ℤ × ℤ) × Bool) → EdgeH2 := fun e ↦
    if e = e₁ ∨ e = e₃ then w else if e = e₂ ∨ e = e₄ then -w else 0
  let S : Finset ((ℤ × ℤ) × Bool) := {e₁, e₂, e₃, e₄}
  refine ⟨u, summable_of_ne_finset_zero (s := S) fun e he ↦ ?_, fun m n ↦ ?_, ?_⟩
  · simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at he
    have hne : ¬(e = e₁ ∨ e = e₃) ∧ ¬(e = e₂ ∨ e = e₄) := by tauto
    simp [u, hne.1, hne.2]
  · have hu0 : ∀ e, edgeH2Val (u e) 0 = 0 := fun e ↦ by
      by_cases h1 : e = e₁ ∨ e = e₃
      · simp [u, h1, hw0]
      · by_cases h2 : e = e₂ ∨ e = e₄
        · simp only [u, h1, h2, ↓reduceIte]; rw [edgeH2Val_neg, hw0, neg_zero]
        · simp only [u, h1, h2, ↓reduceIte]; rw [edgeH2Val_zero]
    have hu1 : ∀ e, edgeH2Val (u e) 1 = 0 := fun e ↦ by
      by_cases h1 : e = e₁ ∨ e = e₃
      · simp [u, h1, hw1]
      · by_cases h2 : e = e₂ ∨ e = e₄
        · simp only [u, h1, h2, ↓reduceIte]; rw [edgeH2Val_neg, hw1, neg_zero]
        · simp only [u, h1, h2, ↓reduceIte]; rw [edgeH2Val_zero]
    have hd0 : ∀ e, edgeH2Deriv (u e) 0 =
        if e = e₁ ∨ e = e₃ then Real.pi else if e = e₂ ∨ e = e₄ then -Real.pi else 0 :=
      fun e ↦ by
        by_cases h1 : e = e₁ ∨ e = e₃
        · simp [u, h1, hdw0]
        · by_cases h2 : e = e₂ ∨ e = e₄
          · simp only [u, h1, h2, ↓reduceIte]; rw [edgeH2Deriv_neg, hdw0]
          · simp only [u, h1, h2, ↓reduceIte]; rw [edgeH2Deriv_zero]
    have hd1 : ∀ e, edgeH2Deriv (u e) 1 =
        if e = e₁ ∨ e = e₃ then -Real.pi else if e = e₂ ∨ e = e₄ then Real.pi else 0 :=
      fun e ↦ by
        by_cases h1 : e = e₁ ∨ e = e₃
        · simp [u, h1, hdw1]
        · by_cases h2 : e = e₂ ∨ e = e₄
          · simp only [u, h1, h2, ↓reduceIte]; rw [edgeH2Deriv_neg, hdw1, neg_neg]
          · simp only [u, h1, h2, ↓reduceIte]; rw [edgeH2Deriv_zero]
    rw [HasKirchhoffAtH2_iff, hu0, hu0, hu1, hu1]
    refine ⟨rfl, rfl, rfl, ?_⟩
    rw [hd0, hd0, hd1, hd1]
    have hm1' : m - 1 = 0 ↔ m = 1 := by omega
    have hn1' : n + 1 = 1 ↔ n = 0 := by omega
    by_cases hm0 : m = 0 <;> by_cases hm1 : m = 1 <;>
      by_cases hn0 : n = 0 <;> by_cases hn1 : n = 1 <;>
      simp [e₁, e₂, e₃, e₄, hm0, hm1, hn0, hn1, hm1', hn1']
  · have hu_e1 : u e₁ = w := by simp [u]
    rw [hu_e1, hval_eq (1 / 2) (by norm_num)]
    dsimp [f]
    rw [show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]
    exact one_ne_zero

end Papers.arxiv_1601_05029
