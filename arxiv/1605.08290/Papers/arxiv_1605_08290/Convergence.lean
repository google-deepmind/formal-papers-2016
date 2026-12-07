module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tao Sun and Lizhi Cheng,
   "A note on alternating minimization algorithms: Bregman frame", arXiv:1605.08290v1
   (Bregman_frames_for_alternating_minimization_algorithm.tex, 2016-05-25),
   https://arxiv.org/abs/1605.08290. Original paper copyright (c) 2016 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import PaperLib.Optimization.Nonconvex.ProximalAlternating.Basic
public import Papers.arxiv_1605_08290.BregmanFrame

import PaperLib.Optimization.FirstOrder.BregmanProximal
import Papers.arxiv_1605_08290.PreliminaryTools
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Convergence Analysis of the Bregman Alternating Minimization Frame (Section 3.2)

Formalizes the convergence theory in Section 3.2 of `arXiv:1605.08290v1` for two-block Bregman
Alternating Minimization (`IsBregmanAMSeq`):

- **Theorem 1**: global monotone decrease
  `Φ(y_{k+1}, z_{k+1}) ≤ Φ(y_{k+1}, z_k) ≤ Φ(y_k, z_k)`.
- **Lemma 1**: fixed-iteration quadratic decrease under `min (ν₁ k) (ν₂ k) > 0`, and repaired
  uniform quadratic decrease `Φ(x_{k+1}) + ρ ‖x_k - x_{k+1}‖² ≤ Φ(x_k)` under
  `0 < ν_min ≤ min (ν₁ k) (ν₂ k)`.
- **Lemma 2 (repaired)**: vanishing step differences `‖x_{k+1} - x_k‖ → 0` and limiting
  criticality of every cluster point under bounded iterates, uniform strong convexity, and uniform
  Lipschitz gradient bounds on the Bregman kernels.
- **Lemma 3**: pointwise and uniform subgradient relative-error bounds
  `dist(0, ∂Φ(x_{k+1})) ≤ L ‖x_{k+1} - x_k‖`.
- **Theorem 2 (repaired)**: subdifferential residual convergence `dist(0, ∂Φ(x_k)) → 0` under
  bounded iterates and uniform kernel bounds (using compactness and uniform continuity of `∇_y H` on
  closed balls without requiring extra Lipschitzness of `∇_y H`).
- **Proposition 5 (repaired)**: finite-length global convergence `∑ ‖x_{k+1} - x_k‖ < ∞` and
  convergence to a critical point `x_*` under the Kurdyka–Łojasiewicz property (`IsSubdiffKLFun`).

## Main declarations

- `Papers.arxiv_1605_08290.bregmanAM_monotone_descent`: Theorem 1.
- `Papers.arxiv_1605_08290.bregmanAM_sufficient_decrease_pointwise`,
  `Papers.arxiv_1605_08290.bregmanAM_sufficient_decrease`,
  `Papers.arxiv_1605_08290.bregmanAM_sufficient_decrease_toReal`:
  pointwise and repaired uniform Lemma 1.
- `Papers.arxiv_1605_08290.bregmanAM_step_tendsto_zero`,
  `Papers.arxiv_1605_08290.bregmanAM_cluster_is_critical`:
  repaired Lemma 2.
- `Papers.arxiv_1605_08290.bregmanAM_relative_error_pointwise`,
  `Papers.arxiv_1605_08290.bregmanAM_relative_error_uniform`:
  Lemma 3.
- `Papers.arxiv_1605_08290.bregmanAM_subdiff_dist_tendsto_zero`: repaired Theorem 2.
- `Papers.arxiv_1605_08290.bregmanAM_kl_tendsto`: repaired Proposition 5.

## Source correspondence

- `Bregman_frames_for_alternating_minimization_algorithm.tex` (`arXiv:1605.08290v1`, Section 3.2):
  - Theorem 1 (lines 199–219): `bregmanAM_monotone_descent`.
  - Lemma 1 (lines 221–246): `bregmanAM_sufficient_decrease_pointwise`,
    `bregmanAM_sufficient_decrease`, `bregmanAM_sufficient_decrease_toReal`.
  - Lemma 2 (lines 249–277):
    `bregmanAM_step_tendsto_zero`, `bregmanAM_cluster_is_critical`.
  - Lemma 3 (lines 279–308):
    `bregmanAM_relative_error_pointwise`, `bregmanAM_relative_error_uniform`.
  - Theorem 2 (lines 309–314): `bregmanAM_subdiff_dist_tendsto_zero`.
  - Proposition 5 (lines 319–324): `bregmanAM_kl_tendsto`.

## Formalization notes

- Eq. (18), Eq. (23), Lemma 1, Lemma 2, Lemma 3, Theorem 2, and Proposition 5 require uniform-in-$k$
  kernel bounds (`inf_k min (ν₁ k) (ν₂ k) > 0` and `sup_k max (L₁_ker k) (L₂_ker k) < ∞`), a
  boundedness assumption on `{x_k}` in Theorem 2 and Proposition 5, and cross-block Lipschitzness of
  $\nabla_y H(y, \cdot)$ on bounded subsets of the domain for uniform relative error in Lemma 3 and
  Proposition 5. All theorems are stated over general convex sets `s₁, s₂` containing
  $\mathrm{dom}(f), \mathrm{dom}(g)$ (respectively $\overline{\mathrm{dom}(f)},
  \overline{\mathrm{dom}(g)}$) with $H$ continuously differentiable at points of `s₁ ×ˢ s₂`
  (i.e., on an open neighborhood). See `README.md` (`## Formalization Notes`) and
  `ErrataCounterexamples.lean`.
-/

public section

namespace Papers.arxiv_1605_08290

open Filter Set Optimization
open scoped InnerProductSpace Topology

section Auxiliary

private lemma norm_sq_withLp_prod {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [NormedAddCommGroup E₂] (a : E₁) (b : E₂) :
    ‖WithLp.toLp 2 (a, b)‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  rfl

private lemma step_ne_top_of_proper {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [InnerProductSpace ℝ E₁] [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    {H : E₁ × E₂ → ℝ} {f : E₁ → EReal} {g : E₂ → EReal}
    {φ : ℕ → E₁ → ℝ} {ψ : ℕ → E₂ → ℝ} {y : ℕ → E₁} {z : ℕ → E₂}
    (hseq : IsBregmanAMSeq H f g φ ψ y z)
    (hf_dom : ∃ u₀, f u₀ ≠ ⊤) (hg_dom : ∃ v₀, g v₀ ≠ ⊤) (k : ℕ) :
    f (y (k + 1)) ≠ ⊤ ∧ g (z (k + 1)) ≠ ⊤ := by
  obtain ⟨u₀, hu₀⟩ := hf_dom
  obtain ⟨v₀, hv₀⟩ := hg_dom
  have hy_min := (hseq k).1 (Set.mem_univ u₀)
  have hz_min := (hseq k).2 (Set.mem_univ v₀)
  have hfy : f (y (k + 1)) ≠ ⊤ := by
    intro htop
    have hrhs : (H (u₀, z k) : EReal) + f u₀ +
        (bregmanDivergence (φ k) u₀ (y k) : EReal) ≠ ⊤ :=
      EReal.add_ne_top (EReal.add_ne_top (EReal.coe_ne_top _) hu₀) (EReal.coe_ne_top _)
    change (H (y (k + 1), z k) : EReal) + f (y (k + 1)) +
        (bregmanDivergence (φ k) (y (k + 1)) (y k) : EReal) ≤ _ at hy_min
    rw [htop, EReal.coe_add_top, EReal.top_add_coe, top_le_iff] at hy_min
    exact hrhs hy_min
  have hgz : g (z (k + 1)) ≠ ⊤ := by
    intro htop
    have hrhs : (H (y (k + 1), v₀) : EReal) + g v₀ +
        (bregmanDivergence (ψ k) v₀ (z k) : EReal) ≠ ⊤ :=
      EReal.add_ne_top (EReal.add_ne_top (EReal.coe_ne_top _) hv₀) (EReal.coe_ne_top _)
    change (H (y (k + 1), z (k + 1)) : EReal) + g (z (k + 1)) +
        (bregmanDivergence (ψ k) (z (k + 1)) (z k) : EReal) ≤ _ at hz_min
    rw [htop, EReal.coe_add_top, EReal.top_add_coe, top_le_iff] at hz_min
    exact hrhs hz_min
  exact ⟨hfy, hgz⟩

private lemma norm_fst_snd_le_withLp {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [NormedAddCommGroup E₂] (a : E₁) (b : E₂) :
    ‖a‖ ≤ ‖WithLp.toLp 2 (a, b)‖ ∧ ‖b‖ ≤ ‖WithLp.toLp 2 (a, b)‖ := by
  have h1 : ‖a‖ ^ 2 ≤ ‖WithLp.toLp 2 (a, b)‖ ^ 2 := by
    rw [norm_sq_withLp_prod]; linarith [sq_nonneg ‖b‖]
  have h2 : ‖b‖ ^ 2 ≤ ‖WithLp.toLp 2 (a, b)‖ ^ 2 := by
    rw [norm_sq_withLp_prod]; linarith [sq_nonneg ‖a‖]
  exact ⟨(sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h1,
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h2⟩

private lemma single_block_step_subdiff_mem {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    {h : E → ℝ} {grad_h : E} {r : E → EReal} {φ : E → ℝ} {u_next u_cur : E}
    (hr_bot : ∀ u, r u ≠ ⊥) (hr_top : r u_next ≠ ⊤)
    (hmin : IsMinOn (fun u ↦ (h u : EReal) + r u + (bregmanDivergence φ u u_cur : EReal))
      Set.univ u_next)
    (hh_at : HasFDerivAt h (innerSL ℝ grad_h) u_next)
    (hφ_next : DifferentiableAt ℝ φ u_next) (hφ_cur : DifferentiableAt ℝ φ u_cur) :
    innerSL ℝ (-grad_h + (gradient φ u_cur - gradient φ u_next)) ∈
      VariationalAnalysis.frechetSubdiff r u_next := by
  let q : E → ℝ := fun u ↦ h u + bregmanDivergence φ u u_cur
  have hq_obj : (fun u ↦ r u + (q u : EReal)) =
      fun u ↦ (h u : EReal) + r u + (bregmanDivergence φ u u_cur : EReal) := by
    ext u; rw [EReal.coe_add]; ac_rfl
  have hmin_q : IsMinOn (fun u ↦ r u + (q u : EReal)) Set.univ u_next := by
    simpa only [hq_obj] using hmin
  have h0_q : (0 : E →L[ℝ] ℝ) ∈
      VariationalAnalysis.frechetSubdiff (fun u ↦ r u + (q u : EReal)) u_next :=
    VariationalAnalysis.zero_mem_frechetSubdiff_of_isLocalMin
      (EReal.add_ne_bot_iff.2 ⟨hr_bot _, EReal.coe_ne_bot _⟩)
      (EReal.add_ne_top hr_top (EReal.coe_ne_top _))
      (hmin_q.isLocalMin Filter.univ_mem)
  have hB_deriv : HasFDerivAt (fun u ↦ bregmanDivergence φ u u_cur)
      (innerSL ℝ (gradient φ u_next - gradient φ u_cur)) u_next := by
    have hB_eq : (fun u ↦ bregmanDivergence φ u u_cur) =
        fun u ↦ φ u + (-(φ u_cur) - (fderiv ℝ φ u_cur) (u - u_cur)) := by
      ext u; rw [bregmanDivergence_def]; ring
    have hlin : HasFDerivAt (fun u ↦ -(φ u_cur) - (fderiv ℝ φ u_cur) (u - u_cur))
        (-fderiv ℝ φ u_cur) u_next := by
      have h1 : HasFDerivAt (fun u ↦ (fderiv ℝ φ u_cur) u +
          -(fderiv ℝ φ u_cur) u_cur) (fderiv ℝ φ u_cur) u_next :=
        (fderiv ℝ φ u_cur).hasFDerivAt.add_const _
      have h2 : (fun u ↦ -(φ u_cur) - (fderiv ℝ φ u_cur) (u - u_cur)) =
          fun u ↦ -((fderiv ℝ φ u_cur) u + -(fderiv ℝ φ u_cur) u_cur) + -(φ u_cur) := by
        ext u; rw [map_sub]; ring
      rw [h2]
      exact h1.neg.add_const _
    have hadd := (hφ_next.hasFDerivAt).add hlin
    have hclm : fderiv ℝ φ u_next + (-fderiv ℝ φ u_cur) =
        innerSL ℝ (gradient φ u_next - gradient φ u_cur) := by
      ext v
      have hgrad1 := hφ_next.hasGradientAt.hasFDerivAt.fderiv
      have hgrad2 := hφ_cur.hasGradientAt.hasFDerivAt.fderiv
      rw [add_apply, neg_apply, hgrad1, hgrad2, innerSL_apply_apply, inner_sub_left,
        InnerProductSpace.toDual_apply_apply, InnerProductSpace.toDual_apply_apply]
      ring
    rw [hB_eq, ← hclm]
    exact hadd
  have hq_deriv : HasFDerivAt q
      (innerSL ℝ (grad_h + (gradient φ u_next - gradient φ u_cur))) u_next := by
    have hsum := hh_at.add hB_deriv
    have hclm : innerSL ℝ grad_h + innerSL ℝ (gradient φ u_next - gradient φ u_cur) =
        innerSL ℝ (grad_h + (gradient φ u_next - gradient φ u_cur)) := by
      ext v; simp
    rwa [hclm] at hsum
  have hsub := (VariationalAnalysis.mem_frechetSubdiff_add_coe_iff_of_hasFDerivAt hq_deriv).1 h0_q
  have heq : (0 : E →L[ℝ] ℝ) - innerSL ℝ (grad_h + (gradient φ u_next - gradient φ u_cur)) =
      innerSL ℝ (-grad_h + (gradient φ u_cur - gradient φ u_next)) := by
    ext v
    simp only [zero_sub, neg_apply, innerSL_apply_apply, inner_neg_left, inner_add_left,
      inner_sub_left]
    ring
  rwa [heq] at hsub

private lemma bregman_step_subdiff_mem {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [InnerProductSpace ℝ E₁] [CompleteSpace E₁] [NormedAddCommGroup E₂]
    [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
    {H : E₁ × E₂ → ℝ} {g₁ : E₁ × E₂ → E₁} {g₂ : E₁ × E₂ → E₂}
    {f : E₁ → EReal} {g : E₂ → EReal} {φ : ℕ → E₁ → ℝ} {ψ : ℕ → E₂ → ℝ}
    {y : ℕ → E₁} {z : ℕ → E₂}
    (hseq : IsBregmanAMSeq H f g φ ψ y z)
    (hf_bot : ∀ u, f u ≠ ⊥) (hg_bot : ∀ v, g v ≠ ⊥)
    (hf_dom : ∃ u₀, f u₀ ≠ ⊤) (hg_dom : ∃ v₀, g v₀ ≠ ⊤) {k : ℕ}
    (hH_grad₁ : HasFDerivAt H
      ((innerSL ℝ (g₁ (y (k + 1), z k))).comp (.fst ℝ E₁ E₂) +
        (innerSL ℝ (g₂ (y (k + 1), z k))).comp (.snd ℝ E₁ E₂)) (y (k + 1), z k))
    (hH_grad₂ : HasFDerivAt H
      ((innerSL ℝ (g₁ (y (k + 1), z (k + 1)))).comp (.fst ℝ E₁ E₂) +
        (innerSL ℝ (g₂ (y (k + 1), z (k + 1)))).comp (.snd ℝ E₁ E₂)) (y (k + 1), z (k + 1)))
    (hφ_next : DifferentiableAt ℝ (φ k) (y (k + 1)))
    (hφ_cur : DifferentiableAt ℝ (φ k) (y k))
    (hψ_next : DifferentiableAt ℝ (ψ k) (z (k + 1)))
    (hψ_cur : DifferentiableAt ℝ (ψ k) (z k)) :
    innerSL ℝ (-g₁ (y (k + 1), z k) + (gradient (φ k) (y k) - gradient (φ k) (y (k + 1)))) ∈
        VariationalAnalysis.frechetSubdiff f (y (k + 1)) ∧
      innerSL ℝ (-g₂ (y (k + 1), z (k + 1)) + (gradient (ψ k) (z k) - gradient (ψ k) (z (k + 1)))) ∈
        VariationalAnalysis.frechetSubdiff g (z (k + 1)) := by
  have ⟨hfy_top, hgz_top⟩ := step_ne_top_of_proper hseq hf_dom hg_dom k
  have hH₁_at : HasFDerivAt (fun x ↦ H (x, z k)) (innerSL ℝ (g₁ (y (k + 1), z k))) (y (k + 1)) := by
    have hcomp := hH_grad₁.comp (y (k + 1))
      ((hasFDerivAt_id (𝕜 := ℝ) (y (k + 1))).prodMk (hasFDerivAt_const (𝕜 := ℝ) (z k) (y (k + 1))))
    have heq : (((innerSL ℝ (g₁ (y (k + 1), z k))).comp (.fst ℝ E₁ E₂) +
        (innerSL ℝ (g₂ (y (k + 1), z k))).comp (.snd ℝ E₁ E₂)).comp
        ((ContinuousLinearMap.id ℝ E₁).prod (0 : E₁ →L[ℝ] E₂))) =
        innerSL ℝ (g₁ (y (k + 1), z k)) := by ext v; simp
    rwa [heq] at hcomp
  have hH₂_at : HasFDerivAt (fun x ↦ H (y (k + 1), x))
      (innerSL ℝ (g₂ (y (k + 1), z (k + 1)))) (z (k + 1)) := by
    have hcomp := hH_grad₂.comp (z (k + 1))
      ((hasFDerivAt_const (𝕜 := ℝ) (y (k + 1)) (z (k + 1))).prodMk
        (hasFDerivAt_id (𝕜 := ℝ) (z (k + 1))))
    have heq : (((innerSL ℝ (g₁ (y (k + 1), z (k + 1)))).comp (.fst ℝ E₁ E₂) +
        (innerSL ℝ (g₂ (y (k + 1), z (k + 1)))).comp (.snd ℝ E₁ E₂)).comp
        ((0 : E₂ →L[ℝ] E₁).prod (ContinuousLinearMap.id ℝ E₂))) =
        innerSL ℝ (g₂ (y (k + 1), z (k + 1))) := by ext v; simp
    rwa [heq] at hcomp
  exact ⟨single_block_step_subdiff_mem hf_bot hfy_top (hseq k).1 hH₁_at hφ_next hφ_cur,
    single_block_step_subdiff_mem hg_bot hgz_top (hseq k).2 hH₂_at hψ_next hψ_cur⟩

end Auxiliary

/-! ### Global Monotone Descent and Sufficient Decrease (Theorem 1 & Lemma 1) -/

section DescentAndSufficientDecrease

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]

private lemma bregmanAM_monotone_descent_step {H : E₁ × E₂ → ℝ} {f : E₁ → EReal} {g : E₂ → EReal}
    {s₁ : Set E₁} {s₂ : Set E₂}
    {φ : ℕ → E₁ → ℝ} {ψ : ℕ → E₂ → ℝ} {y : ℕ → E₁} {z : ℕ → E₂}
    (hseq : IsBregmanAMSeq H f g φ ψ y z) (k : ℕ)
    (hy_cur : y k ∈ s₁) (hy_next : y (k + 1) ∈ s₁)
    (hz_cur : z k ∈ s₂) (hz_next : z (k + 1) ∈ s₂)
    (hφ_conv : ConvexOn ℝ s₁ (φ k)) (hψ_conv : ConvexOn ℝ s₂ (ψ k))
    (hφ_diff : DifferentiableAt ℝ (φ k) (y k))
    (hψ_diff : DifferentiableAt ℝ (ψ k) (z k)) :
    twoBlockCompositeObj f H g (WithLp.toLp 2 (y (k + 1), z (k + 1))) ≤
        twoBlockCompositeObj f H g (WithLp.toLp 2 (y (k + 1), z k)) ∧
      twoBlockCompositeObj f H g (WithLp.toLp 2 (y (k + 1), z k)) ≤
        twoBlockCompositeObj f H g (WithLp.toLp 2 (y k, z k)) := by
  have hy_min : (H (y (k + 1), z k) : EReal) + f (y (k + 1)) +
      (bregmanDivergence (φ k) (y (k + 1)) (y k) : EReal) ≤
      (H (y k, z k) : EReal) + f (y k) := by
    simpa [bregmanDivergence_self] using (hseq k).1 (Set.mem_univ (y k))
  have hz_min : (H (y (k + 1), z (k + 1)) : EReal) + g (z (k + 1)) +
      (bregmanDivergence (ψ k) (z (k + 1)) (z k) : EReal) ≤
      (H (y (k + 1), z k) : EReal) + g (z k) := by
    simpa [bregmanDivergence_self] using (hseq k).2 (Set.mem_univ (z k))
  have hy_half : (H (y (k + 1), z k) : EReal) + f (y (k + 1)) ≤ (H (y k, z k) : EReal) + f (y k) :=
    (le_add_of_nonneg_right (EReal.coe_nonneg.2
      (bregmanDivergence_nonneg_of_convexOn hφ_conv hy_next hy_cur hφ_diff))).trans hy_min
  have hz_half : (H (y (k + 1), z (k + 1)) : EReal) + g (z (k + 1)) ≤
      (H (y (k + 1), z k) : EReal) + g (z k) :=
    (le_add_of_nonneg_right (EReal.coe_nonneg.2
      (bregmanDivergence_nonneg_of_convexOn hψ_conv hz_next hz_cur hψ_diff))).trans hz_min
  refine ⟨?_, ?_⟩
  · simpa only [twoBlockCompositeObj_apply, add_comm (f (y (k + 1))), add_assoc] using
      add_le_add_left hz_half (f (y (k + 1)))
  · have hadd := add_le_add_right hy_half (g (z k))
    simp only [twoBlockCompositeObj_apply]
    convert hadd using 1 <;> ac_rfl

/-- Theorem 1 (`Bregman_frames_for_alternating_minimization_algorithm.tex:199-204`):
Every sequence generated by the two-block Bregman alternating minimization scheme satisfies monotone
objective decrease across each block update:
$\Phi(y^{k+1}, z^{k+1}) \le \Phi(y^{k+1}, z^k) \le \Phi(y^k, z^k)$. -/
theorem bregmanAM_monotone_descent {H : E₁ × E₂ → ℝ} {f : E₁ → EReal} {g : E₂ → EReal}
    {s₁ : Set E₁} {s₂ : Set E₂}
    {φ : ℕ → E₁ → ℝ} {ψ : ℕ → E₂ → ℝ} {y : ℕ → E₁} {z : ℕ → E₂}
    (hseq : IsBregmanAMSeq H f g φ ψ y z)
    (hy_mem : ∀ k, y k ∈ s₁) (hz_mem : ∀ k, z k ∈ s₂)
    (hφ_conv : ∀ k, ConvexOn ℝ s₁ (φ k)) (hψ_conv : ∀ k, ConvexOn ℝ s₂ (ψ k))
    (hφ_diff : ∀ k, DifferentiableAt ℝ (φ k) (y k))
    (hψ_diff : ∀ k, DifferentiableAt ℝ (ψ k) (z k)) (k : ℕ) :
    twoBlockCompositeObj f H g (WithLp.toLp 2 (y (k + 1), z (k + 1))) ≤
        twoBlockCompositeObj f H g (WithLp.toLp 2 (y (k + 1), z k)) ∧
      twoBlockCompositeObj f H g (WithLp.toLp 2 (y (k + 1), z k)) ≤
        twoBlockCompositeObj f H g (WithLp.toLp 2 (y k, z k)) :=
  bregmanAM_monotone_descent_step hseq k (hy_mem k) (hy_mem (k + 1)) (hz_mem k) (hz_mem (k + 1))
    (hφ_conv k) (hψ_conv k) (hφ_diff k) (hψ_diff k)

private lemma bregmanAM_sufficient_decrease_step {H : E₁ × E₂ → ℝ}
    {f : E₁ → EReal} {g : E₂ → EReal} {s₁ : Set E₁} {s₂ : Set E₂}
    {φ : ℕ → E₁ → ℝ} {ψ : ℕ → E₂ → ℝ}
    {ν₁ ν₂ : ℕ → ℝ} {μ : ℝ} {y : ℕ → E₁} {z : ℕ → E₂}
    (hseq : IsBregmanAMSeq H f g φ ψ y z) (k : ℕ)
    (hy_cur : y k ∈ s₁) (hy_next : y (k + 1) ∈ s₁)
    (hz_cur : z k ∈ s₂) (hz_next : z (k + 1) ∈ s₂)
    (hφ_sc : StrongConvexOn s₁ (ν₁ k) (φ k)) (hψ_sc : StrongConvexOn s₂ (ν₂ k) (ψ k))
    (hφ_diff : DifferentiableAt ℝ (φ k) (y k)) (hψ_diff : DifferentiableAt ℝ (ψ k) (z k))
    (hμ : μ ≤ min (ν₁ k) (ν₂ k)) :
    twoBlockCompositeObj f H g (WithLp.toLp 2 (y (k + 1), z (k + 1))) +
      ((μ / 2 * ‖WithLp.toLp 2 (y k, z k) - WithLp.toLp 2 (y (k + 1), z (k + 1))‖ ^ 2 : ℝ) :
        EReal) ≤
      twoBlockCompositeObj f H g (WithLp.toLp 2 (y k, z k)) := by
  have hy_min : (H (y (k + 1), z k) : EReal) + f (y (k + 1)) +
      (bregmanDivergence (φ k) (y (k + 1)) (y k) : EReal) ≤
      (H (y k, z k) : EReal) + f (y k) := by
    simpa [bregmanDivergence_self] using (hseq k).1 (Set.mem_univ (y k))
  have hz_min : (H (y (k + 1), z (k + 1)) : EReal) + g (z (k + 1)) +
      (bregmanDivergence (ψ k) (z (k + 1)) (z k) : EReal) ≤
      (H (y (k + 1), z k) : EReal) + g (z k) := by
    simpa [bregmanDivergence_self] using (hseq k).2 (Set.mem_univ (z k))
  have hBφ' : ((μ / 2 * ‖y k - y (k + 1)‖ ^ 2 : ℝ) : EReal) ≤
      (bregmanDivergence (φ k) (y (k + 1)) (y k) : EReal) := by
    rw [EReal.coe_le_coe_iff, norm_sub_rev (y k) (y (k + 1))]
    exact (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (hμ.trans (min_le_left _ _)) zero_le_two) (sq_nonneg _)).trans
      (bregmanDivergence_ge_half_mul_norm_sq hφ_sc hy_next hy_cur hφ_diff)
  have hBψ' : ((μ / 2 * ‖z k - z (k + 1)‖ ^ 2 : ℝ) : EReal) ≤
      (bregmanDivergence (ψ k) (z (k + 1)) (z k) : EReal) := by
    rw [EReal.coe_le_coe_iff, norm_sub_rev (z k) (z (k + 1))]
    exact (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (hμ.trans (min_le_right _ _)) zero_le_two) (sq_nonneg _)).trans
      (bregmanDivergence_ge_half_mul_norm_sq hψ_sc hz_next hz_cur hψ_diff)
  have hy_step :=
    (add_le_add_right hBφ' ((H (y (k + 1), z k) : EReal) + f (y (k + 1)))).trans hy_min
  have hz_step :=
    (add_le_add_right hBψ' ((H (y (k + 1), z (k + 1)) : EReal) + g (z (k + 1)))).trans hz_min
  have hy_full : twoBlockCompositeObj f H g (WithLp.toLp 2 (y (k + 1), z k)) +
      ((μ / 2 * ‖y k - y (k + 1)‖ ^ 2 : ℝ) : EReal) ≤
      twoBlockCompositeObj f H g (WithLp.toLp 2 (y k, z k)) := by
    have hadd := add_le_add_right hy_step (g (z k))
    simp only [twoBlockCompositeObj_apply]
    convert hadd using 1 <;> ac_rfl
  have hz_full : twoBlockCompositeObj f H g (WithLp.toLp 2 (y (k + 1), z (k + 1))) +
      ((μ / 2 * ‖z k - z (k + 1)‖ ^ 2 : ℝ) : EReal) ≤
      twoBlockCompositeObj f H g (WithLp.toLp 2 (y (k + 1), z k)) := by
    have hadd := add_le_add_left hz_step (f (y (k + 1)))
    simp only [twoBlockCompositeObj_apply]
    convert hadd using 1 <;> ac_rfl
  have hnorm : ‖WithLp.toLp 2 (y k, z k) - WithLp.toLp 2 (y (k + 1), z (k + 1))‖ ^ 2 =
      ‖y k - y (k + 1)‖ ^ 2 + ‖z k - z (k + 1)‖ ^ 2 := by
    change ‖WithLp.toLp 2 (y k - y (k + 1), z k - z (k + 1))‖ ^ 2 = _
    rw [norm_sq_withLp_prod]
  rw [hnorm, mul_add, EReal.coe_add, ← add_assoc]
  have h1 := add_le_add_right hz_full ((μ / 2 * ‖y k - y (k + 1)‖ ^ 2 : ℝ) : EReal)
  have h1' : twoBlockCompositeObj f H g (WithLp.toLp 2 (y (k + 1), z (k + 1))) +
      ((μ / 2 * ‖y k - y (k + 1)‖ ^ 2 : ℝ) : EReal) +
      ((μ / 2 * ‖z k - z (k + 1)‖ ^ 2 : ℝ) : EReal) ≤
      twoBlockCompositeObj f H g (WithLp.toLp 2 (y (k + 1), z k)) +
        ((μ / 2 * ‖y k - y (k + 1)‖ ^ 2 : ℝ) : EReal) := by
    convert h1 using 1 <;> ac_rfl
  exact h1'.trans hy_full

/-- Lemma 1 and Eq. (18) (`Bregman_frames_for_alternating_minimization_algorithm.tex:221-230`,
pointwise form): Pointwise quadratic sufficient decrease at step `k`: if `0 < min (ν₁ k) (ν₂ k)`
for strongly convex differentiable kernels `φ k, ψ k`, there exists `ρ > 0` (namely
`min (ν₁ k) (ν₂ k) / 2`) such that $\Phi(x^{k+1}) + \rho \|x^k - x^{k+1}\|_2^2 \le \Phi(x^k)$. -/
theorem bregmanAM_sufficient_decrease_pointwise {H : E₁ × E₂ → ℝ}
    {f : E₁ → EReal} {g : E₂ → EReal} {s₁ : Set E₁} {s₂ : Set E₂}
    {φ : ℕ → E₁ → ℝ} {ψ : ℕ → E₂ → ℝ}
    {ν₁ ν₂ : ℕ → ℝ} {y : ℕ → E₁} {z : ℕ → E₂}
    (hseq : IsBregmanAMSeq H f g φ ψ y z) (k : ℕ)
    (hy_cur : y k ∈ s₁) (hy_next : y (k + 1) ∈ s₁)
    (hz_cur : z k ∈ s₂) (hz_next : z (k + 1) ∈ s₂)
    (hφ_sc : StrongConvexOn s₁ (ν₁ k) (φ k))
    (hψ_sc : StrongConvexOn s₂ (ν₂ k) (ψ k))
    (hφ_diff : DifferentiableAt ℝ (φ k) (y k))
    (hψ_diff : DifferentiableAt ℝ (ψ k) (z k))
    (hν_pos : 0 < min (ν₁ k) (ν₂ k)) :
    ∃ ρ > (0 : ℝ),
      twoBlockCompositeObj f H g (WithLp.toLp 2 (y (k + 1), z (k + 1))) +
        ((ρ * ‖WithLp.toLp 2 (y k, z k) - WithLp.toLp 2 (y (k + 1), z (k + 1))‖ ^ 2 : ℝ) :
          EReal) ≤
        twoBlockCompositeObj f H g (WithLp.toLp 2 (y k, z k)) :=
  ⟨min (ν₁ k) (ν₂ k) / 2, half_pos hν_pos,
    bregmanAM_sufficient_decrease_step hseq k hy_cur hy_next hz_cur hz_next hφ_sc hψ_sc
      hφ_diff hψ_diff le_rfl⟩

/-- Lemma 1 and Eq. (18) (`Bregman_frames_for_alternating_minimization_algorithm.tex:221-230`):
Uniform quadratic sufficient decrease: under a uniform positive strong-convexity bound
`0 < ν_min ≤ min (ν₁ k) (ν₂ k)` on the Bregman kernels `{φ k, ψ k}`, there exists `ρ > 0`
(specifically `ρ = ν_min / 2`) such that for all `k : ℕ`,
$\Phi(x^{k+1}) + \rho \|x^k - x^{k+1}\|_2^2 \le \Phi(x^k)$. -/
theorem bregmanAM_sufficient_decrease {H : E₁ × E₂ → ℝ} {f : E₁ → EReal} {g : E₂ → EReal}
    {s₁ : Set E₁} {s₂ : Set E₂}
    {φ : ℕ → E₁ → ℝ} {ψ : ℕ → E₂ → ℝ} {ν₁ ν₂ : ℕ → ℝ} {ν_min : ℝ} {y : ℕ → E₁} {z : ℕ → E₂}
    (hseq : IsBregmanAMSeq H f g φ ψ y z)
    (hy_mem : ∀ k, y k ∈ s₁) (hz_mem : ∀ k, z k ∈ s₂)
    (hφ_sc : ∀ k, StrongConvexOn s₁ (ν₁ k) (φ k))
    (hψ_sc : ∀ k, StrongConvexOn s₂ (ν₂ k) (ψ k))
    (hφ_diff : ∀ k, DifferentiableAt ℝ (φ k) (y k))
    (hψ_diff : ∀ k, DifferentiableAt ℝ (ψ k) (z k))
    (hν_pos : 0 < ν_min) (hν_bd : ∀ k, ν_min ≤ min (ν₁ k) (ν₂ k)) :
    ∃ ρ > (0 : ℝ), ∀ k,
      twoBlockCompositeObj f H g (WithLp.toLp 2 (y (k + 1), z (k + 1))) +
        ((ρ * ‖WithLp.toLp 2 (y k, z k) - WithLp.toLp 2 (y (k + 1), z (k + 1))‖ ^ 2 : ℝ) : EReal) ≤
        twoBlockCompositeObj f H g (WithLp.toLp 2 (y k, z k)) :=
  ⟨ν_min / 2, half_pos hν_pos, fun k ↦
    bregmanAM_sufficient_decrease_step hseq k (hy_mem k) (hy_mem (k + 1)) (hz_mem k)
      (hz_mem (k + 1)) (hφ_sc k) (hψ_sc k) (hφ_diff k) (hψ_diff k) (hν_bd k)⟩

/-- Lemma 1 and Eq. (18) (`Bregman_frames_for_alternating_minimization_algorithm.tex:221-230`,
real-valued form): Difference form of `bregmanAM_sufficient_decrease` in `ℝ` along finite iterates:
$\Phi(x^k) - \Phi(x^{k+1}) \ge \rho \|x^k - x^{k+1}\|_2^2$. -/
theorem bregmanAM_sufficient_decrease_toReal {H : E₁ × E₂ → ℝ} {f : E₁ → EReal} {g : E₂ → EReal}
    {s₁ : Set E₁} {s₂ : Set E₂}
    {φ : ℕ → E₁ → ℝ} {ψ : ℕ → E₂ → ℝ} {ν₁ ν₂ : ℕ → ℝ} {ν_min : ℝ} {y : ℕ → E₁} {z : ℕ → E₂}
    (hseq : IsBregmanAMSeq H f g φ ψ y z)
    (hf_bot : ∀ u, f u ≠ ⊥) (hg_bot : ∀ v, g v ≠ ⊥)
    (hf_dom : ∃ u₀, f u₀ ≠ ⊤) (hg_dom : ∃ v₀, g v₀ ≠ ⊤)
    (hf_sub : ∀ u, f u ≠ ⊤ → u ∈ s₁) (hg_sub : ∀ v, g v ≠ ⊤ → v ∈ s₂)
    (hφ_sc : ∀ k, StrongConvexOn s₁ (ν₁ k) (φ k))
    (hψ_sc : ∀ k, StrongConvexOn s₂ (ν₂ k) (ψ k))
    (hφ_diff : ∀ k, DifferentiableAt ℝ (φ (k + 1)) (y (k + 1)))
    (hψ_diff : ∀ k, DifferentiableAt ℝ (ψ (k + 1)) (z (k + 1)))
    (hν_pos : 0 < ν_min) (hν_bd : ∀ k, ν_min ≤ min (ν₁ k) (ν₂ k)) :
    ∃ ρ > (0 : ℝ), ∀ k ≥ 1,
      ρ * ‖WithLp.toLp 2 (y k, z k) - WithLp.toLp 2 (y (k + 1), z (k + 1))‖ ^ 2 ≤
        (twoBlockCompositeObj f H g (WithLp.toLp 2 (y k, z k))).toReal -
          (twoBlockCompositeObj f H g (WithLp.toLp 2 (y (k + 1), z (k + 1)))).toReal := by
  refine ⟨ν_min / 2, half_pos hν_pos, fun k hk ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have h1 := step_ne_top_of_proper hseq hf_dom hg_dom m
  have h2 := step_ne_top_of_proper hseq hf_dom hg_dom (m + 1)
  have ht1 : twoBlockCompositeObj f H g (WithLp.toLp 2 (y (m + 1), z (m + 1))) ≠ ⊤ :=
    (twoBlockCompositeObj_ne_top_iff hf_bot hg_bot _).2 h1
  have ht2 : twoBlockCompositeObj f H g (WithLp.toLp 2 (y (m + 1 + 1), z (m + 1 + 1))) ≠ ⊤ :=
    (twoBlockCompositeObj_ne_top_iff hf_bot hg_bot _).2 h2
  have hbot1 := twoBlockCompositeObj_ne_bot (H := H) hf_bot hg_bot
    (WithLp.toLp 2 (y (m + 1), z (m + 1)))
  have hbot2 := twoBlockCompositeObj_ne_bot (H := H) hf_bot hg_bot
    (WithLp.toLp 2 (y (m + 1 + 1), z (m + 1 + 1)))
  have hdk := bregmanAM_sufficient_decrease_step hseq (m + 1)
    (hf_sub _ h1.1) (hf_sub _ h2.1) (hg_sub _ h1.2) (hg_sub _ h2.2)
    (hφ_sc (m + 1)) (hψ_sc (m + 1)) (hφ_diff m) (hψ_diff m) (hν_bd (m + 1))
  rw [← EReal.coe_toReal ht2 hbot2, ← EReal.coe_toReal ht1 hbot1,
    ← EReal.coe_add, EReal.coe_le_coe_iff] at hdk
  linarith

end DescentAndSufficientDecrease

/-! ### Step Vanishing, Cluster Criticality, Relative Error, and KL Convergence -/

section AsymptoticsAndKL

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]

private lemma bregmanDivergence_le_of_lipOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {s : Set E} (hs : Convex ℝ s) {φ : E → ℝ}
    {L L_max : ℝ} (hdiff : ∀ u ∈ s, DifferentiableAt ℝ φ u)
    (hL : ∀ u₁ ∈ s, ∀ u₂ ∈ s, ‖gradient φ u₁ - gradient φ u₂‖ ≤ L * ‖u₁ - u₂‖)
    (hL_le : L ≤ L_max) {u v : E} (hu : u ∈ s) (hv : v ∈ s) :
    bregmanDivergence φ u v ≤ L_max / 2 * ‖u - v‖ ^ 2 := by
  have hfd : ∀ z ∈ s, HasFDerivWithinAt φ (InnerProductSpace.toDual ℝ E (gradient φ z)) s z :=
    fun z hz ↦ (hdiff z hz).hasGradientAt.hasFDerivAt.hasFDerivWithinAt
  have hLfd : ∀ a ∈ s, ∀ b ∈ s,
      ‖InnerProductSpace.toDual ℝ E (gradient φ a) -
        InnerProductSpace.toDual ℝ E (gradient φ b)‖ ≤ L * ‖a - b‖ := fun a ha b hb ↦ by
    rw [← map_sub, LinearIsometryEquiv.norm_map]; exact hL a ha b hb
  have h1 := (abs_le.1 (abs_sub_sub_fderiv_le_of_norm_sub_le hs hfd hLfd hu hv)).2
  rw [← (hdiff v hv).hasGradientAt.hasFDerivAt.fderiv] at h1
  change bregmanDivergence φ u v ≤ L / 2 * ‖u - v‖ ^ 2 at h1
  exact h1.trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right hL_le zero_le_two) (sq_nonneg _))

private lemma bregmanDivergence_tendsto_zero_of_lipOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {s : Set E} (hs : Convex ℝ s) {φ : ℕ → E → ℝ}
    {L_ker : ℕ → ℝ} {L_max : ℝ} {u : ℕ → E} {u_star : E} {σ : ℕ → ℕ}
    (hconv : ∀ k, ConvexOn ℝ s (φ k)) (hdiff : ∀ k, ∀ a ∈ s, DifferentiableAt ℝ (φ k) a)
    (hL : ∀ k, ∀ a ∈ s, ∀ b ∈ s,
      ‖gradient (φ k) a - gradient (φ k) b‖ ≤ L_ker k * ‖a - b‖)
    (hL_bd : ∀ k, L_ker k ≤ L_max) (hu_mem : ∀ j ≥ 1, u (σ j) ∈ s) (hstar_mem : u_star ∈ s)
    (hu_lim : Tendsto (fun j ↦ u (σ j)) atTop (𝓝 u_star)) :
    Tendsto (fun j ↦ bregmanDivergence (φ (σ j)) u_star (u (σ j))) atTop (𝓝 0) := by
  have hlim0 : Tendsto (fun j ↦ L_max / 2 * ‖u_star - u (σ j)‖ ^ 2) atTop (𝓝 0) := by
    have hnorm0 : Tendsto (fun j ↦ ‖u_star - u (σ j)‖ ^ 2) atTop (𝓝 0) := by
      have h0 : Tendsto (fun j ↦ u_star - u (σ j)) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := u_star)).sub hu_lim
      simpa using ((tendsto_zero_iff_norm_tendsto_zero.1 h0).pow 2)
    simpa using hnorm0.const_mul (L_max / 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim0 ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with j hj
    exact bregmanDivergence_nonneg_of_convexOn (hconv _) hstar_mem (hu_mem j hj)
      (hdiff _ _ (hu_mem j hj))
  · filter_upwards [eventually_ge_atTop 1] with j hj
    exact bregmanDivergence_le_of_lipOn hs (hdiff _) (hL _) (hL_bd _) hstar_mem (hu_mem j hj)

private lemma subseq_component_ne_top_and_tendsto {E : Type*} [NormedAddCommGroup E]
    {f : E → EReal} {y : ℕ → E} {y_star : E} {σ : ℕ → ℕ}
    {h1 h2 : ℕ → ℝ} {h_star : ℝ} {B g_seq : ℕ → ℝ} {mg C : ℝ}
    (hf_bot : ∀ u, f u ≠ ⊥) (hf_lsc : LowerSemicontinuous f)
    (hy_fin : ∀ k, f (y (k + 1)) ≠ ⊤)
    (hy_lim : Tendsto (fun j ↦ y (σ j + 1)) atTop (𝓝 y_star))
    (hg_lb : ∀ᶠ j in atTop, mg < g_seq j)
    (hbound : ∀ j, (f (y (σ j + 1))).toReal + g_seq j ≤ C)
    (hB0 : Tendsto B atTop (𝓝 0))
    (hh1 : Tendsto h1 atTop (𝓝 h_star)) (hh2 : Tendsto h2 atTop (𝓝 h_star))
    (hle : ∀ j ≥ 1, (h1 j : EReal) + f (y (σ j + 1)) ≤ (h2 j : EReal) + f y_star + (B j : EReal)) :
    f y_star ≠ ⊤ ∧ Tendsto (fun j ↦ (f (y (σ j + 1))).toReal) atTop (𝓝 (f y_star).toReal) := by
  have hfy_top : f y_star ≠ ⊤ := by
    intro htop
    have hlim_seq : Tendsto (fun j ↦ (f (y (σ j + 1))).toReal) atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro M
      have hlt : (M : EReal) < f y_star := by rw [htop]; exact EReal.coe_lt_top M
      obtain ⟨J, hJ⟩ := eventually_atTop.1 (hy_lim.eventually (hf_lsc y_star _ hlt))
      refine ⟨J, fun j hj ↦ ?_⟩
      have hn : (M : EReal) < f (y (σ j + 1)) := hJ j hj
      rw [← EReal.coe_toReal (hy_fin (σ j)) (hf_bot _), EReal.coe_lt_coe_iff] at hn
      exact hn.le
    have htop_rhs : ∀ᶠ j in atTop, (f (y (σ j + 1))).toReal ≤ C - mg := by
      filter_upwards [hg_lb] with j hgj
      linarith [hbound j]
    obtain ⟨j, hj1, hj2⟩ :=
      (htop_rhs.and (hlim_seq.eventually (eventually_gt_atTop (C - mg)))).exists
    linarith
  refine ⟨hfy_top, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hlsc_ev : ∀ᶠ j in atTop, (f y_star).toReal - ε < (f (y (σ j + 1))).toReal := by
    have hlt : (((f y_star).toReal - ε : ℝ) : EReal) < f y_star := by
      conv_rhs => rw [← EReal.coe_toReal hfy_top (hf_bot y_star)]
      exact EReal.coe_lt_coe_iff.2 (by linarith)
    filter_upwards [hy_lim.eventually (hf_lsc y_star _ hlt)] with j hj
    exact EReal.coe_lt_coe_iff.1 (by rwa [EReal.coe_toReal (hy_fin _) (hf_bot _)])
  have hH1_ev : ∀ᶠ j in atTop, |h1 j - h_star| < ε / 3 :=
    eventually_atTop.2 ((Metric.tendsto_atTop.1 hh1) (ε / 3) (by positivity))
  have hH2_ev : ∀ᶠ j in atTop, |h2 j - h_star| < ε / 3 :=
    eventually_atTop.2 ((Metric.tendsto_atTop.1 hh2) (ε / 3) (by positivity))
  have hB_ev : ∀ᶠ j in atTop, B j < ε / 3 := hB0.eventually (Iio_mem_nhds (by positivity))
  obtain ⟨J, hJ⟩ := eventually_atTop.1
    ((eventually_ge_atTop 1).and (hlsc_ev.and (hH1_ev.and (hH2_ev.and hB_ev))))
  refine ⟨J, fun j hj ↦ ?_⟩
  obtain ⟨hj1, hlow, h1j, h2j, hBj⟩ := hJ j hj
  have hle_j := hle j hj1
  rw [← EReal.coe_toReal (hy_fin _) (hf_bot _), ← EReal.coe_toReal hfy_top (hf_bot y_star),
    ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hle_j
  rw [abs_lt] at h1j h2j
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

private lemma bregmanAM_subseq_value_tendsto {H : E₁ × E₂ → ℝ}
    {f : E₁ → EReal} {g : E₂ → EReal} {s₁ : Set E₁} {s₂ : Set E₂}
    {φ : ℕ → E₁ → ℝ} {ψ : ℕ → E₂ → ℝ}
    {y : ℕ → E₁} {z : ℕ → E₂} {L₁_ker L₂_ker : ℕ → ℝ} {L_max : ℝ}
    (hseq : IsBregmanAMSeq H f g φ ψ y z)
    (hf_bot : ∀ u, f u ≠ ⊥) (hg_bot : ∀ v, g v ≠ ⊥)
    (hf_dom : ∃ u₀, f u₀ ≠ ⊤) (hg_dom : ∃ v₀, g v₀ ≠ ⊤)
    (hf_lsc : LowerSemicontinuous f) (hg_lsc : LowerSemicontinuous g)
    (hs₁_conv : Convex ℝ s₁) (hs₂_conv : Convex ℝ s₂)
    (hf_cl : closure {u | f u ≠ ⊤} ⊆ s₁) (hg_cl : closure {v | g v ≠ ⊤} ⊆ s₂)
    (hH_cont : ∀ p ∈ s₁ ×ˢ s₂, ContinuousAt H p)
    (hφ_conv : ∀ k, ConvexOn ℝ s₁ (φ k)) (hψ_conv : ∀ k, ConvexOn ℝ s₂ (ψ k))
    (hφ_diff : ∀ k, ∀ u ∈ s₁, DifferentiableAt ℝ (φ k) u)
    (hψ_diff : ∀ k, ∀ v ∈ s₂, DifferentiableAt ℝ (ψ k) v)
    (hL_φ : ∀ k, ∀ u₁ ∈ s₁, ∀ u₂ ∈ s₁,
      ‖gradient (φ k) u₁ - gradient (φ k) u₂‖ ≤ L₁_ker k * ‖u₁ - u₂‖)
    (hL_ψ : ∀ k, ∀ v₁ ∈ s₂, ∀ v₂ ∈ s₂,
      ‖gradient (ψ k) v₁ - gradient (ψ k) v₂‖ ≤ L₂_ker k * ‖v₁ - v₂‖)
    (hL_bd : ∀ k, L₁_ker k ≤ L_max ∧ L₂_ker k ≤ L_max)
    (hstep_zero : Tendsto (fun k ↦
      ‖WithLp.toLp 2 (y (k + 1), z (k + 1)) - WithLp.toLp 2 (y k, z k)‖) atTop (𝓝 0))
    {y_star : E₁} {z_star : E₂} {σ : ℕ → ℕ} (hσ : StrictMono σ)
    (hlim : Tendsto (fun j ↦ WithLp.toLp 2 (y (σ j + 1), z (σ j + 1))) atTop
      (𝓝 (WithLp.toLp 2 (y_star, z_star)))) :
    f y_star ≠ ⊤ ∧ g z_star ≠ ⊤ ∧
      Tendsto (fun j ↦ (f (y (σ j + 1))).toReal) atTop (𝓝 (f y_star).toReal) ∧
      Tendsto (fun j ↦ (g (z (σ j + 1))).toReal) atTop (𝓝 (g z_star).toReal) := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂
  have hlim_prod : Tendsto (fun j ↦ (y (σ j + 1), z (σ j + 1))) atTop (𝓝 (y_star, z_star)) := by
    simpa [e, Function.comp_def] using
      (e.continuous.tendsto (WithLp.toLp 2 (y_star, z_star))).comp hlim
  have hy_lim : Tendsto (fun j ↦ y (σ j + 1)) atTop (𝓝 y_star) :=
    (continuous_fst.tendsto (y_star, z_star)).comp hlim_prod
  have hz_lim : Tendsto (fun j ↦ z (σ j + 1)) atTop (𝓝 z_star) :=
    (continuous_snd.tendsto (y_star, z_star)).comp hlim_prod
  have hy_step0 : Tendsto (fun k ↦ y (k + 1) - y k) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ (norm_fst_snd_le_withLp (y (k + 1) - y k) (z (k + 1) - z k)).1) hstep_zero)
  have hz_step0 : Tendsto (fun k ↦ z (k + 1) - z k) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ (norm_fst_snd_le_withLp (y (k + 1) - y k) (z (k + 1) - z k)).2) hstep_zero)
  have hy_prev : Tendsto (fun j ↦ y (σ j)) atTop (𝓝 y_star) := by
    simpa only [Function.comp_apply, sub_sub_cancel, sub_zero] using
      hy_lim.sub (hy_step0.comp hσ.tendsto_atTop)
  have hz_prev : Tendsto (fun j ↦ z (σ j)) atTop (𝓝 z_star) := by
    simpa only [Function.comp_apply, sub_sub_cancel, sub_zero] using
      hz_lim.sub (hz_step0.comp hσ.tendsto_atTop)
  have hstep_finite := step_ne_top_of_proper hseq hf_dom hg_dom
  have hy_succ_mem : ∀ k, y (k + 1) ∈ s₁ := fun k ↦ hf_cl (subset_closure (hstep_finite k).1)
  have hz_succ_mem : ∀ k, z (k + 1) ∈ s₂ := fun k ↦ hg_cl (subset_closure (hstep_finite k).2)
  have hy_star_mem : y_star ∈ s₁ :=
    hf_cl (mem_closure_of_tendsto hy_lim (Eventually.of_forall fun j ↦ (hstep_finite (σ j)).1))
  have hz_star_mem : z_star ∈ s₂ :=
    hg_cl (mem_closure_of_tendsto hz_lim (Eventually.of_forall fun j ↦ (hstep_finite (σ j)).2))
  have hH_at_star : ContinuousAt H (y_star, z_star) :=
    hH_cont (y_star, z_star) ⟨hy_star_mem, hz_star_mem⟩
  have hσ_ge1 : ∀ j ≥ 1, 1 ≤ σ j := fun j hj ↦ lt_of_le_of_lt (Nat.zero_le _) (hσ hj)
  have hy_prev_mem : ∀ j ≥ 1, y (σ j) ∈ s₁ := fun j hj ↦ by
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' (hσ_ge1 j hj)
    rw [hm]; exact hy_succ_mem m
  have hz_prev_mem : ∀ j ≥ 1, z (σ j) ∈ s₂ := fun j hj ↦ by
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' (hσ_ge1 j hj)
    rw [hm]; exact hz_succ_mem m
  have hBφ_star0 := bregmanDivergence_tendsto_zero_of_lipOn hs₁_conv hφ_conv hφ_diff hL_φ
    (fun k ↦ (hL_bd k).1) hy_prev_mem hy_star_mem hy_prev
  have hBψ_star0 := bregmanDivergence_tendsto_zero_of_lipOn hs₂_conv hψ_conv hψ_diff hL_ψ
    (fun k ↦ (hL_bd k).2) hz_prev_mem hz_star_mem hz_prev
  have hdesc_mono : Antitone (fun k ↦ twoBlockCompositeObj f H g
      (WithLp.toLp 2 (y (k + 1), z (k + 1)))) :=
    antitone_nat_of_succ_le fun k ↦
      have hm := bregmanAM_monotone_descent_step hseq (k + 1) (hy_succ_mem k)
        (hy_succ_mem (k + 1)) (hz_succ_mem k) (hz_succ_mem (k + 1)) (hφ_conv (k + 1))
        (hψ_conv (k + 1)) (hφ_diff (k + 1) _ (hy_succ_mem k)) (hψ_diff (k + 1) _ (hz_succ_mem k))
      hm.1.trans hm.2
  have hobj_eq : ∀ k, (twoBlockCompositeObj f H g (WithLp.toLp 2 (y (k + 1), z (k + 1)))).toReal =
      (f (y (k + 1))).toReal + H (y (k + 1), z (k + 1)) + (g (z (k + 1))).toReal := fun k ↦ by
    conv_lhs =>
      rw [twoBlockCompositeObj_apply, ← EReal.coe_toReal (hstep_finite k).1 (hf_bot _),
        ← EReal.coe_toReal (hstep_finite k).2 (hg_bot _),
        ← EReal.coe_add, ← EReal.coe_add, EReal.toReal_coe]
  let C := (twoBlockCompositeObj f H g (WithLp.toLp 2 (y 1, z 1))).toReal
  have hbound_obj : ∀ j, (twoBlockCompositeObj f H g
      (WithLp.toLp 2 (y (σ j + 1), z (σ j + 1)))).toReal ≤ C := fun j ↦ by
    have hle := hdesc_mono (Nat.zero_le (σ j))
    have ht_1 : twoBlockCompositeObj f H g (WithLp.toLp 2 (y 1, z 1)) ≠ ⊤ :=
      (twoBlockCompositeObj_ne_top_iff hf_bot hg_bot _).2 (hstep_finite 0)
    have ht_j : twoBlockCompositeObj f H g (WithLp.toLp 2 (y (σ j + 1), z (σ j + 1))) ≠ ⊤ :=
      (twoBlockCompositeObj_ne_top_iff hf_bot hg_bot _).2 (hstep_finite _)
    dsimp only at hle
    rw [← EReal.coe_toReal ht_j (twoBlockCompositeObj_ne_bot hf_bot hg_bot _),
      ← EReal.coe_toReal ht_1 (twoBlockCompositeObj_ne_bot hf_bot hg_bot _),
      EReal.coe_le_coe_iff] at hle
    exact hle
  have hH_g1 : Tendsto (fun j ↦ H (y (σ j + 1), z (σ j + 1))) atTop (𝓝 (H (y_star, z_star))) :=
    hH_at_star.tendsto.comp (hy_lim.prodMk_nhds hz_lim)
  have hH_lb : ∀ᶠ j in atTop, H (y_star, z_star) - 1 < H (y (σ j + 1), z (σ j + 1)) :=
    hH_g1.eventually (Ioi_mem_nhds (by linarith))
  have hg_lb : ∃ mg : ℝ, ∀ᶠ j in atTop, mg < (g (z (σ j + 1))).toReal := by
    obtain ⟨mg, hmg⟩ : ∃ mg : ℝ, (mg : EReal) < g z_star := by
      rcases eq_or_ne (g z_star) ⊤ with hgt | hgt
      · exact ⟨0, by rw [hgt]; exact EReal.coe_lt_top 0⟩
      · exact ⟨(g z_star).toReal - 1, by
          conv_rhs => rw [← EReal.coe_toReal hgt (hg_bot z_star)]
          exact EReal.coe_lt_coe_iff.2 (by linarith)⟩
    refine ⟨mg, (hz_lim.eventually (hg_lsc z_star _ hmg)).mono fun j hj ↦ ?_⟩
    exact EReal.coe_lt_coe_iff.1 (by rwa [EReal.coe_toReal (hstep_finite _).2 (hg_bot _)])
  obtain ⟨mg, hmg⟩ := hg_lb
  have hf_res := subseq_component_ne_top_and_tendsto hf_bot hf_lsc (fun k ↦ (hstep_finite k).1)
    hy_lim (mg := H (y_star, z_star) - 1 + mg)
    (g_seq := fun j ↦ H (y (σ j + 1), z (σ j + 1)) + (g (z (σ j + 1))).toReal)
    (hH_lb.and hmg |>.mono fun j ⟨h1, h2⟩ ↦ by linarith)
    (fun j ↦ by linarith [hbound_obj j, hobj_eq (σ j)])
    hBφ_star0 (hH_at_star.tendsto.comp (hy_lim.prodMk_nhds hz_prev))
    (hH_at_star.tendsto.comp (tendsto_const_nhds.prodMk_nhds hz_prev)) fun j hj ↦ by
      have hmin := (hseq (σ j)).1 (Set.mem_univ y_star)
      have hB_nn : (0 : EReal) ≤ (bregmanDivergence (φ (σ j)) (y (σ j + 1)) (y (σ j)) : EReal) :=
        EReal.coe_nonneg.2 (bregmanDivergence_nonneg_of_convexOn (hφ_conv _) (hy_succ_mem _)
          (hy_prev_mem j hj) (hφ_diff _ _ (hy_prev_mem j hj)))
      exact (le_add_of_nonneg_right hB_nn).trans hmin
  have hmf_ev : ∀ᶠ j in atTop, (f y_star).toReal - 1 < (f (y (σ j + 1))).toReal :=
    (eventually_atTop.2 (Metric.tendsto_atTop.1 hf_res.2 1 zero_lt_one)).mono fun j hj ↦ by
      rw [Real.dist_eq, abs_lt] at hj; linarith
  have hg_res := subseq_component_ne_top_and_tendsto hg_bot hg_lsc (fun k ↦ (hstep_finite k).2)
    hz_lim (mg := H (y_star, z_star) - 1 + ((f y_star).toReal - 1))
    (g_seq := fun j ↦ H (y (σ j + 1), z (σ j + 1)) + (f (y (σ j + 1))).toReal)
    (hH_lb.and hmf_ev |>.mono fun j ⟨h1, h2⟩ ↦ by linarith)
    (fun j ↦ by linarith [hbound_obj j, hobj_eq (σ j)])
    hBψ_star0 hH_g1 (hH_at_star.tendsto.comp (hy_lim.prodMk_nhds tendsto_const_nhds))
    fun j hj ↦ by
      have hmin := (hseq (σ j)).2 (Set.mem_univ z_star)
      have hB_nn : (0 : EReal) ≤ (bregmanDivergence (ψ (σ j)) (z (σ j + 1)) (z (σ j)) : EReal) :=
        EReal.coe_nonneg.2 (bregmanDivergence_nonneg_of_convexOn (hψ_conv _) (hz_succ_mem _)
          (hz_prev_mem j hj) (hψ_diff _ _ (hz_prev_mem j hj)))
      exact (le_add_of_nonneg_right hB_nn).trans hmin
  exact ⟨hf_res.1, hg_res.1, hf_res.2, hg_res.2⟩

/-- Lemma 2 and Eq. (23) (`Bregman_frames_for_alternating_minimization_algorithm.tex:249-259`,
step vanishing): Vanishing step differences: if `{x_k = (y_k, z_k)}` is bounded and the uniform
strong-convexity bound `0 < ν_min ≤ min (ν₁ k) (ν₂ k)` holds along with properness and lower
semicontinuity of `f, g` and continuity of `H` on `s₁ ×ˢ s₂`, then
$\lim_k \|x^{k+1} - x^k\|_2 = 0$. -/
theorem bregmanAM_step_tendsto_zero {H : E₁ × E₂ → ℝ} {f : E₁ → EReal} {g : E₂ → EReal}
    {s₁ : Set E₁} {s₂ : Set E₂}
    {φ : ℕ → E₁ → ℝ} {ψ : ℕ → E₂ → ℝ} {ν₁ ν₂ : ℕ → ℝ} {ν_min : ℝ} {y : ℕ → E₁} {z : ℕ → E₂}
    (hseq : IsBregmanAMSeq H f g φ ψ y z)
    (hf_bot : ∀ u, f u ≠ ⊥) (hg_bot : ∀ v, g v ≠ ⊥)
    (hf_dom : ∃ u₀, f u₀ ≠ ⊤) (hg_dom : ∃ v₀, g v₀ ≠ ⊤)
    (hf_lsc : LowerSemicontinuous f) (hg_lsc : LowerSemicontinuous g)
    (hf_cl : closure {u | f u ≠ ⊤} ⊆ s₁) (hg_cl : closure {v | g v ≠ ⊤} ⊆ s₂)
    (hH_cont : ∀ p ∈ s₁ ×ˢ s₂, ContinuousAt H p)
    (hφ_sc : ∀ k, StrongConvexOn s₁ (ν₁ k) (φ k))
    (hψ_sc : ∀ k, StrongConvexOn s₂ (ν₂ k) (ψ k))
    (hφ_diff : ∀ k, DifferentiableAt ℝ (φ (k + 1)) (y (k + 1)))
    (hψ_diff : ∀ k, DifferentiableAt ℝ (ψ (k + 1)) (z (k + 1)))
    (hν_pos : 0 < ν_min) (hν_bd : ∀ k, ν_min ≤ min (ν₁ k) (ν₂ k))
    (hbdd : Bornology.IsBounded (Set.range fun k ↦ WithLp.toLp 2 (y k, z k))) :
    Tendsto (fun k ↦ ‖WithLp.toLp 2 (y (k + 1), z (k + 1)) - WithLp.toLp 2 (y k, z k)‖)
      atTop (𝓝 0) := by
  let x : ℕ → WithLp 2 (E₁ × E₂) := fun k ↦ WithLp.toLp 2 (y k, z k)
  let x' : ℕ → WithLp 2 (E₁ × E₂) := fun k ↦ x (k + 1)
  let Φ := twoBlockCompositeObj f H g
  obtain ⟨ρ, hρ_pos, hdesc⟩ := bregmanAM_sufficient_decrease_toReal hseq hf_bot hg_bot
    hf_dom hg_dom (fun _ h ↦ hf_cl (subset_closure h)) (fun _ h ↦ hg_cl (subset_closure h))
    hφ_sc hψ_sc hφ_diff hψ_diff hν_pos hν_bd
  let K : Set (WithLp 2 (E₁ × E₂)) := closure (Set.range x')
  have hK_sub : ∀ p ∈ K, (p.fst, p.snd) ∈ s₁ ×ˢ s₂ := by
    intro p hp
    have hstep := step_ne_top_of_proper hseq hf_dom hg_dom
    let eqv := WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂
    have hmem : eqv p ∈ closure (eqv '' Set.range x') :=
      image_closure_subset_closure_image eqv.continuous (Set.mem_image_of_mem eqv hp)
    have himg_sub : (eqv '' Set.range x') ⊆ closure {u | f u ≠ ⊤} ×ˢ closure {v | g v ≠ ⊤} := by
      rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
      exact ⟨subset_closure (hstep k).1, subset_closure (hstep k).2⟩
    have hp' := ((isClosed_closure.prod isClosed_closure).closure_subset_iff.2 himg_sub) hmem
    exact ⟨hf_cl hp'.1, hg_cl hp'.2⟩
  have hΦ_lscOn : LowerSemicontinuousOn Φ K := by
    let eqv := WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂
    intro p hp b hb
    have hH_at : ContinuousAt (fun q : WithLp 2 (E₁ × E₂) ↦ (H (q.fst, q.snd) : EReal)) p :=
      continuous_coe_real_ereal.continuousAt.comp
        (ContinuousAt.comp (f := fun q : WithLp 2 (E₁ × E₂) ↦ (q.fst, q.snd))
          (hH_cont (p.fst, p.snd) (hK_sub p hp)) eqv.continuous.continuousAt)
    have hf_at : LowerSemicontinuousAt (fun q : WithLp 2 (E₁ × E₂) ↦ f q.fst) p := fun c hc ↦
      (continuous_fst.continuousAt.comp eqv.continuous.continuousAt).eventually (hf_lsc p.fst c hc)
    have hg_at : LowerSemicontinuousAt (fun q : WithLp 2 (E₁ × E₂) ↦ g q.snd) p := fun c hc ↦
      (continuous_snd.continuousAt.comp eqv.continuous.continuousAt).eventually (hg_lsc p.snd c hc)
    have h1 : LowerSemicontinuousAt
        (fun q : WithLp 2 (E₁ × E₂) ↦ f q.fst + (H (q.fst, q.snd) : EReal)) p :=
      hf_at.add' hH_at.lowerSemicontinuousAt
        (EReal.continuousAt_add (.inr (EReal.coe_ne_bot _)) (.inl (hf_bot _)))
    have h2 : LowerSemicontinuousAt Φ p :=
      h1.add' hg_at (EReal.continuousAt_add (.inr (hg_bot _))
        (.inl (EReal.add_ne_bot_iff.2 ⟨hf_bot _, EReal.coe_ne_bot _⟩)))
    exact (h2 b hb).filter_mono nhdsWithin_le_nhds
  have hbdd' : Bornology.IsBounded (Set.range x') :=
    hbdd.subset (by rintro _ ⟨k, rfl⟩; exact Set.mem_range_self (k + 1))
  obtain ⟨x_lb, _, hx_lb_min⟩ :=
    hΦ_lscOn.exists_isMinOn ⟨x' 0, subset_closure (Set.mem_range_self 0)⟩ hbdd'.isCompact_closure
  have he_bdd : ∃ m : ℝ, ∀ k ≥ 1, m ≤ (Φ (x k)).toReal := by
    have hΦ_x1_top : Φ (x 1) ≠ ⊤ :=
      (twoBlockCompositeObj_ne_top_iff hf_bot hg_bot _).2
        (step_ne_top_of_proper hseq hf_dom hg_dom 0)
    rcases eq_or_ne (Φ x_lb) ⊤ with htop | htop
    · exact False.elim (hΦ_x1_top (top_le_iff.1
        (htop ▸ hx_lb_min (subset_closure (Set.mem_range_self 0)))))
    · have hbot_lb := twoBlockCompositeObj_ne_bot (H := H) hf_bot hg_bot x_lb
      refine ⟨(Φ x_lb).toReal, fun k hk ↦ ?_⟩
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hk
      subst hm
      have hle := hx_lb_min (subset_closure (Set.mem_range_self m))
      change Φ x_lb ≤ Φ (x (m + 1)) at hle
      have hkt : Φ (x (m + 1)) ≠ ⊤ :=
        (twoBlockCompositeObj_ne_top_iff hf_bot hg_bot _).2
          (step_ne_top_of_proper hseq hf_dom hg_dom m)
      rw [← EReal.coe_toReal htop hbot_lb,
        ← EReal.coe_toReal hkt (twoBlockCompositeObj_ne_bot (H := H) hf_bot hg_bot _),
        EReal.coe_le_coe_iff] at hle
      exact hle
  obtain ⟨m_lb, hm_lb⟩ := he_bdd
  let e : ℕ → ℝ := fun k ↦ (Φ (x (k + 1))).toReal
  have he_anti : Antitone e := antitone_nat_of_succ_le fun k ↦ by
    have hk := hdesc (k + 1) (Nat.le_add_left 1 k)
    linarith [mul_nonneg hρ_pos.le (sq_nonneg ‖x (k + 1) - x (k + 1 + 1)‖)]
  have hdiff_lim : Tendsto (fun k ↦ e k - e (k + 1)) atTop (𝓝 0) := by
    have hL := tendsto_atTop_ciInf he_anti ⟨m_lb, by
      rintro _ ⟨k, rfl⟩; exact hm_lb (k + 1) (Nat.le_add_left 1 k)⟩
    simpa [sub_self] using hL.sub (hL.comp (tendsto_add_atTop_nat 1))
  have hsq_lim : Tendsto (fun k ↦ ‖x (k + 1 + 1) - x (k + 1)‖ ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
      (by simpa [zero_div] using hdiff_lim.div_const ρ)
    rw [le_div_iff₀ hρ_pos, norm_sub_rev (x (k + 1 + 1)) (x (k + 1)), mul_comm]
    exact hdesc (k + 1) (Nat.le_add_left 1 k)
  have hnorm_shift : Tendsto (fun k ↦ ‖x (k + 1 + 1) - x (k + 1)‖) atTop (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_lim
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun k ↦ Real.sqrt_sq (norm_nonneg _)
  exact (tendsto_add_atTop_iff_nat 1).1 hnorm_shift

omit [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂] in
private lemma continuousOn_partial_grad_aux {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {H : E₁ × E₂ → ℝ} {g : E₁ × E₂ → E}
    {s : Set (E₁ × E₂)} (hH_c1 : ∀ p ∈ s, ContDiffAt ℝ 1 H p)
    (ι : E →L[ℝ] E₁ × E₂)
    (hfd_comp : ∀ q ∈ s, (fderiv ℝ H q).comp ι = InnerProductSpace.toDual ℝ E (g q)) :
    ContinuousOn g s := by
  intro p hp
  have hcont_fd : ContinuousAt (fderiv ℝ H) p := (hH_c1 p hp).continuousAt_fderiv one_ne_zero
  have hfd_eq : ∀ q ∈ s, g q = (InnerProductSpace.toDual ℝ E).symm ((fderiv ℝ H q).comp ι) :=
    fun q hq ↦ by rw [hfd_comp q hq, LinearIsometryEquiv.symm_apply_apply]
  have hc_comp : Continuous (fun ω : (E₁ × E₂) →L[ℝ] ℝ ↦ ω.comp ι) :=
    ((ContinuousLinearMap.compL ℝ E (E₁ × E₂) ℝ).flip ι).continuous
  have hcont_at := ((InnerProductSpace.toDual ℝ E).symm.continuous.continuousAt).comp
    ((hc_comp.continuousAt).comp hcont_fd)
  exact hcont_at.continuousWithinAt.congr (fun q hq ↦ hfd_eq q hq) (hfd_eq p hp)

private lemma continuousOn_partial_grad_of_hasFDerivAt {H : E₁ × E₂ → ℝ}
    {g₁ : E₁ × E₂ → E₁} {g₂ : E₁ × E₂ → E₂} {s : Set (E₁ × E₂)}
    (hH_c1 : ∀ p ∈ s, ContDiffAt ℝ 1 H p)
    (hH_grad : ∀ p ∈ s, HasFDerivAt H
      ((innerSL ℝ (g₁ p)).comp (.fst ℝ E₁ E₂) + (innerSL ℝ (g₂ p)).comp (.snd ℝ E₁ E₂)) p) :
    ContinuousOn g₁ s ∧ ContinuousOn g₂ s :=
  ⟨continuousOn_partial_grad_aux hH_c1 (ContinuousLinearMap.inl ℝ E₁ E₂) fun q hq ↦ by
      rw [(hH_grad q hq).fderiv]; ext v
      change ⟪g₁ q, v⟫_ℝ + ⟪g₂ q, (0 : E₂)⟫_ℝ = ⟪g₁ q, v⟫_ℝ; simp,
   continuousOn_partial_grad_aux hH_c1 (ContinuousLinearMap.inr ℝ E₁ E₂) fun q hq ↦ by
      rw [(hH_grad q hq).fderiv]; ext v
      change ⟪g₁ q, (0 : E₁)⟫_ℝ + ⟪g₂ q, v⟫_ℝ = ⟪g₂ q, v⟫_ℝ; simp⟩

private lemma bregmanAM_step_setup {H : E₁ × E₂ → ℝ} {f : E₁ → EReal} {g : E₂ → EReal}
    {s₁ : Set E₁} {s₂ : Set E₂}
    {φ : ℕ → E₁ → ℝ} {ψ : ℕ → E₂ → ℝ} {ν₁ ν₂ : ℕ → ℝ} {ν_min : ℝ} {y : ℕ → E₁} {z : ℕ → E₂}
    (hseq : IsBregmanAMSeq H f g φ ψ y z)
    (hf_bot : ∀ u, f u ≠ ⊥) (hg_bot : ∀ v, g v ≠ ⊥)
    (hf_dom : ∃ u₀, f u₀ ≠ ⊤) (hg_dom : ∃ v₀, g v₀ ≠ ⊤)
    (hf_lsc : LowerSemicontinuous f) (hg_lsc : LowerSemicontinuous g)
    (hf_cl : closure {u | f u ≠ ⊤} ⊆ s₁) (hg_cl : closure {v | g v ≠ ⊤} ⊆ s₂)
    (hH_c1 : ∀ p ∈ s₁ ×ˢ s₂, ContDiffAt ℝ 1 H p)
    (hφ_sc : ∀ k, StrongConvexOn s₁ (ν₁ k) (φ k))
    (hψ_sc : ∀ k, StrongConvexOn s₂ (ν₂ k) (ψ k))
    (hφ_diff : ∀ k, ∀ u ∈ s₁, DifferentiableAt ℝ (φ k) u)
    (hψ_diff : ∀ k, ∀ v ∈ s₂, DifferentiableAt ℝ (ψ k) v)
    (hν_pos : 0 < ν_min) (hν_bd : ∀ k, ν_min ≤ min (ν₁ k) (ν₂ k))
    (hbdd : Bornology.IsBounded (Set.range fun k ↦ WithLp.toLp 2 (y k, z k))) :
    (∀ k, f (y (k + 1)) ≠ ⊤ ∧ g (z (k + 1)) ≠ ⊤) ∧
      (∀ k, y (k + 1) ∈ s₁) ∧ (∀ k, z (k + 1) ∈ s₂) ∧
      Tendsto (fun k ↦ ‖WithLp.toLp 2 (y (k + 1), z (k + 1)) - WithLp.toLp 2 (y k, z k)‖)
        atTop (𝓝 0) := by
  have hstep_finite := step_ne_top_of_proper hseq hf_dom hg_dom
  have hy_succ_mem : ∀ k, y (k + 1) ∈ s₁ := fun k ↦ hf_cl (subset_closure (hstep_finite k).1)
  have hz_succ_mem : ∀ k, z (k + 1) ∈ s₂ := fun k ↦ hg_cl (subset_closure (hstep_finite k).2)
  exact ⟨hstep_finite, hy_succ_mem, hz_succ_mem, bregmanAM_step_tendsto_zero hseq hf_bot hg_bot
    hf_dom hg_dom hf_lsc hg_lsc hf_cl hg_cl (fun p hp ↦ (hH_c1 p hp).continuousAt) hφ_sc hψ_sc
    (fun k ↦ hφ_diff (k + 1) (y (k + 1)) (hy_succ_mem k))
    (fun k ↦ hψ_diff (k + 1) (z (k + 1)) (hz_succ_mem k)) hν_pos hν_bd hbdd⟩

/-- Lemma 2 and Eq. (23) (`Bregman_frames_for_alternating_minimization_algorithm.tex:249-259`,
cluster criticality): Cluster-point criticality: under boundedness, uniform strong convexity,
and uniform gradient Lipschitz bounds `L_max` on `{φ k, ψ k}`, every cluster point of `{x_k}` is
a critical point of $\Phi$. -/
theorem bregmanAM_cluster_is_critical {H : E₁ × E₂ → ℝ}
    {g₁ : E₁ × E₂ → E₁} {g₂ : E₁ × E₂ → E₂} {f : E₁ → EReal} {g : E₂ → EReal}
    {s₁ : Set E₁} {s₂ : Set E₂}
    {φ : ℕ → E₁ → ℝ} {ψ : ℕ → E₂ → ℝ} {ν₁ ν₂ L₁_ker L₂_ker : ℕ → ℝ} {ν_min L_max : ℝ}
    {y : ℕ → E₁} {z : ℕ → E₂}
    (hseq : IsBregmanAMSeq H f g φ ψ y z)
    (hf_bot : ∀ u, f u ≠ ⊥) (hg_bot : ∀ v, g v ≠ ⊥)
    (hf_dom : ∃ u₀, f u₀ ≠ ⊤) (hg_dom : ∃ v₀, g v₀ ≠ ⊤)
    (hf_lsc : LowerSemicontinuous f) (hg_lsc : LowerSemicontinuous g)
    (hs₁_conv : Convex ℝ s₁) (hs₂_conv : Convex ℝ s₂)
    (hf_cl : closure {u | f u ≠ ⊤} ⊆ s₁) (hg_cl : closure {v | g v ≠ ⊤} ⊆ s₂)
    (hH_c1 : ∀ p ∈ s₁ ×ˢ s₂, ContDiffAt ℝ 1 H p)
    (hH_grad : ∀ p ∈ s₁ ×ˢ s₂, HasFDerivAt H
      ((innerSL ℝ (g₁ p)).comp (.fst ℝ E₁ E₂) + (innerSL ℝ (g₂ p)).comp (.snd ℝ E₁ E₂)) p)
    (hφ_sc : ∀ k, StrongConvexOn s₁ (ν₁ k) (φ k))
    (hψ_sc : ∀ k, StrongConvexOn s₂ (ν₂ k) (ψ k))
    (hφ_diff : ∀ k, ∀ u ∈ s₁, DifferentiableAt ℝ (φ k) u)
    (hψ_diff : ∀ k, ∀ v ∈ s₂, DifferentiableAt ℝ (ψ k) v)
    (hν_pos : 0 < ν_min) (hν_bd : ∀ k, ν_min ≤ min (ν₁ k) (ν₂ k))
    (hL_φ : ∀ k, ∀ u₁ ∈ s₁, ∀ u₂ ∈ s₁,
      ‖gradient (φ k) u₁ - gradient (φ k) u₂‖ ≤ L₁_ker k * ‖u₁ - u₂‖)
    (hL_ψ : ∀ k, ∀ v₁ ∈ s₂, ∀ v₂ ∈ s₂,
      ‖gradient (ψ k) v₁ - gradient (ψ k) v₂‖ ≤ L₂_ker k * ‖v₁ - v₂‖)
    (hL_bd : ∀ k, L₁_ker k ≤ L_max ∧ L₂_ker k ≤ L_max)
    (hbdd : Bornology.IsBounded (Set.range fun k ↦ WithLp.toLp 2 (y k, z k)))
    {x_star : WithLp 2 (E₁ × E₂)}
    (hx_star : x_star ∈ TauCeti.omegaLimitSet (fun k ↦ WithLp.toLp 2 (y k, z k))) :
    (0 : WithLp 2 (E₁ × E₂) →L[ℝ] ℝ) ∈
      VariationalAnalysis.limitingSubdiff (twoBlockCompositeObj f H g) x_star := by
  obtain ⟨_, hy_succ_mem, hz_succ_mem, hstep_zero⟩ := bregmanAM_step_setup hseq hf_bot hg_bot
    hf_dom hg_dom hf_lsc hg_lsc hf_cl hg_cl hH_c1 hφ_sc hψ_sc hφ_diff hψ_diff hν_pos hν_bd hbdd
  have hH_cont : ∀ p ∈ s₁ ×ˢ s₂, ContinuousAt H p := fun p hp ↦ (hH_c1 p hp).continuousAt
  obtain ⟨σ, hσ, hσ_lim⟩ := TauCeti.mem_omegaLimitSet_iff_exists_subseq.1 hx_star
  let y_star := x_star.fst; let z_star := x_star.snd
  have hx_eq : x_star = WithLp.toLp 2 (y_star, z_star) := rfl
  have hlim_succ : Tendsto (fun j ↦ WithLp.toLp 2 (y (σ j + 1), z (σ j + 1))) atTop
      (𝓝 (WithLp.toLp 2 (y_star, z_star))) := by
    have hstep_sub : Tendsto (fun j ↦
        WithLp.toLp 2 (y (σ j + 1), z (σ j + 1)) - WithLp.toLp 2 (y (σ j), z (σ j)))
        atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.2 (hstep_zero.comp hσ.tendsto_atTop)
    rw [← hx_eq]; simpa [Function.comp_apply] using hσ_lim.add hstep_sub
  have ⟨hfy_top, hgz_top, hval_f, hval_g⟩ := bregmanAM_subseq_value_tendsto hseq hf_bot hg_bot
    hf_dom hg_dom hf_lsc hg_lsc hs₁_conv hs₂_conv hf_cl hg_cl hH_cont
    (fun k ↦ strongConvexOn_zero.mp ((hφ_sc k).mono
      (hν_pos.le.trans ((hν_bd k).trans (min_le_left _ _)))))
    (fun k ↦ strongConvexOn_zero.mp ((hψ_sc k).mono
      (hν_pos.le.trans ((hν_bd k).trans (min_le_right _ _)))))
    hφ_diff hψ_diff hL_φ hL_ψ hL_bd hstep_zero hσ hlim_succ
  have hy_star_mem : y_star ∈ s₁ := hf_cl (subset_closure hfy_top)
  have hz_star_mem : z_star ∈ s₂ := hg_cl (subset_closure hgz_top)
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂
  have hlim_prod : Tendsto (fun j ↦ (y (σ j + 1), z (σ j + 1))) atTop (𝓝 (y_star, z_star)) := by
    simpa [e, Function.comp_def] using
      (e.continuous.tendsto (WithLp.toLp 2 (y_star, z_star))).comp hlim_succ
  have hy_lim : Tendsto (fun j ↦ y (σ j + 1)) atTop (𝓝 y_star) :=
    (continuous_fst.tendsto (y_star, z_star)).comp hlim_prod
  have hz_lim : Tendsto (fun j ↦ z (σ j + 1)) atTop (𝓝 z_star) :=
    (continuous_snd.tendsto (y_star, z_star)).comp hlim_prod
  have hy_step0 : Tendsto (fun k ↦ y (k + 1) - y k) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ (norm_fst_snd_le_withLp (y (k + 1) - y k) (z (k + 1) - z k)).1) hstep_zero)
  have hz_step0 : Tendsto (fun k ↦ z (k + 1) - z k) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ (norm_fst_snd_le_withLp (y (k + 1) - y k) (z (k + 1) - z k)).2) hstep_zero)
  have hz_prev : Tendsto (fun j ↦ z (σ j)) atTop (𝓝 z_star) := by
    simpa only [Function.comp_apply, sub_sub_cancel, sub_zero] using
      hz_lim.sub (hz_step0.comp hσ.tendsto_atTop)
  obtain ⟨hg₁_cont, hg₂_cont⟩ := continuousOn_partial_grad_of_hasFDerivAt hH_c1 hH_grad
  let τ : ℕ → ℕ := fun j ↦ σ (j + 1)
  have hτ_ge1 : ∀ j, 1 ≤ τ j := fun j ↦ lt_of_le_of_lt (Nat.zero_le (σ 0)) (hσ (Nat.succ_pos j))
  have hy_τ_mem : ∀ j, y (τ j) ∈ s₁ := fun j ↦ by
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' (hτ_ge1 j)
    rw [hm]; exact hy_succ_mem m
  have hz_τ_mem : ∀ j, z (τ j) ∈ s₂ := fun j ↦ by
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' (hτ_ge1 j)
    rw [hm]; exact hz_succ_mem m
  have hsub_mem := fun j ↦ bregman_step_subdiff_mem hseq hf_bot hg_bot hf_dom hg_dom
    (hH_grad _ ⟨hy_succ_mem (τ j), hz_τ_mem j⟩)
    (hH_grad _ ⟨hy_succ_mem (τ j), hz_succ_mem (τ j)⟩)
    (hφ_diff _ _ (hy_succ_mem (τ j))) (hφ_diff _ _ (hy_τ_mem j))
    (hψ_diff _ _ (hz_succ_mem (τ j))) (hψ_diff _ _ (hz_τ_mem j))
  have hgradφ_zero : Tendsto (fun j ↦
      gradient (φ (τ j)) (y (τ j)) - gradient (φ (τ j)) (y (τ j + 1))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun j ↦ (hL_φ (τ j) _ (hy_τ_mem j) _ (hy_succ_mem (τ j))).trans
        (mul_le_mul_of_nonneg_right (hL_bd (τ j)).1 (norm_nonneg _))) ?_
    have hny0 : Tendsto (fun j ↦ ‖y (τ j) - y (τ j + 1)‖) atTop (𝓝 0) := by
      have h1 := tendsto_zero_iff_norm_tendsto_zero.1
        (hy_step0.comp (hσ.tendsto_atTop.comp (tendsto_add_atTop_nat 1)))
      simpa only [Function.comp_apply, norm_sub_rev] using h1
    simpa using hny0.const_mul L_max
  have hgradψ_zero : Tendsto (fun j ↦
      gradient (ψ (τ j)) (z (τ j)) - gradient (ψ (τ j)) (z (τ j + 1))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun j ↦ (hL_ψ (τ j) _ (hz_τ_mem j) _ (hz_succ_mem (τ j))).trans
        (mul_le_mul_of_nonneg_right (hL_bd (τ j)).2 (norm_nonneg _))) ?_
    have hnz0 : Tendsto (fun j ↦ ‖z (τ j) - z (τ j + 1)‖) atTop (𝓝 0) := by
      have h1 := tendsto_zero_iff_norm_tendsto_zero.1
        (hz_step0.comp (hσ.tendsto_atTop.comp (tendsto_add_atTop_nat 1)))
      simpa only [Function.comp_apply, norm_sub_rev] using h1
    simpa only [zero_mul, mul_zero] using hnz0.const_mul L_max
  have hy_τ_lim := hy_lim.comp (tendsto_add_atTop_nat 1)
  have hz_τ_lim := hz_lim.comp (tendsto_add_atTop_nat 1)
  have hz_τ_prev := hz_prev.comp (tendsto_add_atTop_nat 1)
  have hv₁_lim : Tendsto (fun j ↦ -g₁ (y (τ j + 1), z (τ j)) +
      (gradient (φ (τ j)) (y (τ j)) - gradient (φ (τ j)) (y (τ j + 1))))
      atTop (𝓝 (-g₁ (y_star, z_star))) := by
    have ht1 : Tendsto (fun j ↦ (y (τ j + 1), z (τ j))) atTop (𝓝[s₁ ×ˢ s₂] (y_star, z_star)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hy_τ_lim.prodMk_nhds hz_τ_prev)
        (Eventually.of_forall fun j ↦ ⟨hy_succ_mem (τ j), hz_τ_mem j⟩)
    simpa only [Function.comp_apply, add_zero] using
      ((hg₁_cont (y_star, z_star) ⟨hy_star_mem, hz_star_mem⟩).tendsto.comp ht1).neg.add hgradφ_zero
  have hv₂_lim : Tendsto (fun j ↦ -g₂ (y (τ j + 1), z (τ j + 1)) +
      (gradient (ψ (τ j)) (z (τ j)) - gradient (ψ (τ j)) (z (τ j + 1))))
      atTop (𝓝 (-g₂ (y_star, z_star))) := by
    have ht2 : Tendsto (fun j ↦ (y (τ j + 1), z (τ j + 1))) atTop (𝓝[s₁ ×ˢ s₂] (y_star, z_star)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hy_τ_lim.prodMk_nhds hz_τ_lim)
        (Eventually.of_forall fun j ↦ ⟨hy_succ_mem (τ j), hz_succ_mem (τ j)⟩)
    simpa only [Function.comp_apply, add_zero] using
      ((hg₂_cont (y_star, z_star) ⟨hy_star_mem, hz_star_mem⟩).tendsto.comp ht2).neg.add hgradψ_zero
  have hf_crit : innerSL ℝ (-g₁ (y_star, z_star)) ∈ VariationalAnalysis.limitingSubdiff f y_star :=
    limitingSubdiff_closed_of_tendsto_val (hf_bot y_star) hfy_top
      (fun j ↦ VariationalAnalysis.frechetSubdiff_subset_limitingSubdiff _ _ (hsub_mem j).1)
      hy_τ_lim (hval_f.comp (tendsto_add_atTop_nat 1)) hv₁_lim
  have hg_crit : innerSL ℝ (-g₂ (y_star, z_star)) ∈ VariationalAnalysis.limitingSubdiff g z_star :=
    limitingSubdiff_closed_of_tendsto_val (hg_bot z_star) hgz_top
      (fun j ↦ VariationalAnalysis.frechetSubdiff_subset_limitingSubdiff _ _ (hsub_mem j).2)
      hz_τ_lim (hval_g.comp (tendsto_add_atTop_nat 1)) hv₂_lim
  rw [hx_eq]
  exact (zero_mem_limitingSubdiff_twoBlock_iff hf_bot hg_bot hf_lsc hg_lsc
    (hH_c1 (y_star, z_star) ⟨hy_star_mem, hz_star_mem⟩)
    (hH_grad (y_star, z_star) ⟨hy_star_mem, hz_star_mem⟩)).2 ⟨hf_crit, hg_crit⟩

private lemma twoBlock_step_rel_subdiff_mem_and_norm {H : E₁ × E₂ → ℝ}
    {g₁ : E₁ × E₂ → E₁} {g₂ : E₁ × E₂ → E₂} {f : E₁ → EReal} {g : E₂ → EReal}
    {φ : ℕ → E₁ → ℝ} {ψ : ℕ → E₂ → ℝ} {y : ℕ → E₁} {z : ℕ → E₂}
    (hseq : IsBregmanAMSeq H f g φ ψ y z)
    (hf_bot : ∀ u, f u ≠ ⊥) (hg_bot : ∀ v, g v ≠ ⊥)
    (hf_dom : ∃ u₀, f u₀ ≠ ⊤) (hg_dom : ∃ v₀, g v₀ ≠ ⊤)
    (hf_lsc : LowerSemicontinuous f) (hg_lsc : LowerSemicontinuous g) {k : ℕ}
    (hH_c1₂ : ContDiffAt ℝ 1 H (y (k + 1), z (k + 1)))
    (hH_grad₁ : HasFDerivAt H
      ((innerSL ℝ (g₁ (y (k + 1), z k))).comp (.fst ℝ E₁ E₂) +
        (innerSL ℝ (g₂ (y (k + 1), z k))).comp (.snd ℝ E₁ E₂)) (y (k + 1), z k))
    (hH_grad₂ : HasFDerivAt H
      ((innerSL ℝ (g₁ (y (k + 1), z (k + 1)))).comp (.fst ℝ E₁ E₂) +
        (innerSL ℝ (g₂ (y (k + 1), z (k + 1)))).comp (.snd ℝ E₁ E₂)) (y (k + 1), z (k + 1)))
    (hφ_next : DifferentiableAt ℝ (φ k) (y (k + 1)))
    (hφ_cur : DifferentiableAt ℝ (φ k) (y k))
    (hψ_next : DifferentiableAt ℝ (ψ k) (z (k + 1)))
    (hψ_cur : DifferentiableAt ℝ (ψ k) (z k)) :
    ∃ w ∈ VariationalAnalysis.limitingSubdiff (twoBlockCompositeObj f H g)
      (WithLp.toLp 2 (y (k + 1), z (k + 1))),
      ‖w‖ ≤ ‖g₁ (y (k + 1), z (k + 1)) - g₁ (y (k + 1), z k) +
          (gradient (φ k) (y k) - gradient (φ k) (y (k + 1)))‖ +
        ‖gradient (ψ k) (z k) - gradient (ψ k) (z (k + 1))‖ := by
  have hsub := bregman_step_subdiff_mem hseq hf_bot hg_bot hf_dom hg_dom
    hH_grad₁ hH_grad₂ hφ_next hφ_cur hψ_next hψ_cur
  let v₁ : E₁ := g₁ (y (k + 1), z (k + 1)) - g₁ (y (k + 1), z k) +
    (gradient (φ k) (y k) - gradient (φ k) (y (k + 1)))
  let v₂ : E₂ := gradient (ψ k) (z k) - gradient (ψ k) (z (k + 1))
  let w : WithLp 2 (E₁ × E₂) →L[ℝ] ℝ :=
    ((innerSL ℝ v₁).comp (.fst ℝ E₁ E₂) + (innerSL ℝ v₂).comp (.snd ℝ E₁ E₂)).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂ : WithLp 2 (E₁ × E₂) →L[ℝ] E₁ × E₂)
  have hw_mem : w ∈ VariationalAnalysis.limitingSubdiff (twoBlockCompositeObj f H g)
      (WithLp.toLp 2 (y (k + 1), z (k + 1))) := by
    rw [mem_limitingSubdiff_twoBlock_iff hf_bot hg_bot hf_lsc hg_lsc hH_c1₂ hH_grad₂]
    refine ⟨?_, ?_⟩
    · have hv₁_eq : v₁ - g₁ (y (k + 1), z (k + 1)) =
          -g₁ (y (k + 1), z k) + (gradient (φ k) (y k) - gradient (φ k) (y (k + 1))) := by
        dsimp [v₁]; abel
      rw [hv₁_eq]
      exact VariationalAnalysis.frechetSubdiff_subset_limitingSubdiff _ _ hsub.1
    · have hv₂_eq : v₂ - g₂ (y (k + 1), z (k + 1)) =
          -g₂ (y (k + 1), z (k + 1)) + (gradient (ψ k) (z k) - gradient (ψ k) (z (k + 1))) := by
        dsimp [v₂]; abel
      rw [hv₂_eq]
      exact VariationalAnalysis.frechetSubdiff_subset_limitingSubdiff _ _ hsub.2
  refine ⟨w, hw_mem, ContinuousLinearMap.opNorm_le_bound w
    (add_nonneg (norm_nonneg _) (norm_nonneg _)) fun q ↦ ?_⟩
  have hq_val : w q = ⟪v₁, q.fst⟫_ℝ + ⟪v₂, q.snd⟫_ℝ := rfl
  have ⟨hfst, hsnd⟩ := norm_fst_snd_le_withLp q.fst q.snd
  rw [hq_val, Real.norm_eq_abs]
  calc |⟪v₁, q.fst⟫_ℝ + ⟪v₂, q.snd⟫_ℝ|
      ≤ |⟪v₁, q.fst⟫_ℝ| + |⟪v₂, q.snd⟫_ℝ| := abs_add_le _ _
    _ ≤ ‖v₁‖ * ‖q.fst‖ + ‖v₂‖ * ‖q.snd‖ :=
        add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
    _ ≤ ‖v₁‖ * ‖q‖ + ‖v₂‖ * ‖q‖ :=
        add_le_add (mul_le_mul_of_nonneg_left hfst (norm_nonneg _))
          (mul_le_mul_of_nonneg_left hsnd (norm_nonneg _))
    _ = (‖v₁‖ + ‖v₂‖) * ‖q‖ := by ring

/-- Lemma 3 (`Bregman_frames_for_alternating_minimization_algorithm.tex:279-284`, pointwise form):
Pointwise subgradient relative error: for every `k : ℕ`, there exists `L > 0` and a subgradient
`w ∈ ∂Φ(x^{k+1})` with `‖w‖ ≤ L ‖x^{k+1} - x^k‖`. -/
theorem bregmanAM_relative_error_pointwise {H : E₁ × E₂ → ℝ}
    {g₁ : E₁ × E₂ → E₁} {g₂ : E₁ × E₂ → E₂} {f : E₁ → EReal} {g : E₂ → EReal}
    {s₁ : Set E₁} {s₂ : Set E₂}
    {φ : ℕ → E₁ → ℝ} {ψ : ℕ → E₂ → ℝ} {L₁_ker L₂_ker : ℕ → ℝ} {y : ℕ → E₁} {z : ℕ → E₂}
    (hseq : IsBregmanAMSeq H f g φ ψ y z)
    (hf_bot : ∀ u, f u ≠ ⊥) (hg_bot : ∀ v, g v ≠ ⊥)
    (hf_dom : ∃ u₀, f u₀ ≠ ⊤) (hg_dom : ∃ v₀, g v₀ ≠ ⊤)
    (hf_lsc : LowerSemicontinuous f) (hg_lsc : LowerSemicontinuous g)
    (hf_sub : ∀ u, f u ≠ ⊤ → u ∈ s₁) (hg_sub : ∀ v, g v ≠ ⊤ → v ∈ s₂)
    (hy0 : y 0 ∈ s₁) (hz0 : z 0 ∈ s₂)
    (hH_c1 : ∀ p ∈ s₁ ×ˢ s₂, ContDiffAt ℝ 1 H p)
    (hH_grad : ∀ p ∈ s₁ ×ˢ s₂, HasFDerivAt H
      ((innerSL ℝ (g₁ p)).comp (.fst ℝ E₁ E₂) + (innerSL ℝ (g₂ p)).comp (.snd ℝ E₁ E₂)) p)
    (hφ_diff : ∀ k, ∀ u ∈ s₁, DifferentiableAt ℝ (φ k) u)
    (hψ_diff : ∀ k, ∀ v ∈ s₂, DifferentiableAt ℝ (ψ k) v)
    (hL_φ : ∀ k, ∀ u₁ ∈ s₁, ∀ u₂ ∈ s₁,
      ‖gradient (φ k) u₁ - gradient (φ k) u₂‖ ≤ L₁_ker k * ‖u₁ - u₂‖)
    (hL_ψ : ∀ k, ∀ v₁ ∈ s₂, ∀ v₂ ∈ s₂,
      ‖gradient (ψ k) v₁ - gradient (ψ k) v₂‖ ≤ L₂_ker k * ‖v₁ - v₂‖)
    (k : ℕ) :
    ∃ L > (0 : ℝ), ∃ w ∈ VariationalAnalysis.limitingSubdiff (twoBlockCompositeObj f H g)
      (WithLp.toLp 2 (y (k + 1), z (k + 1))),
      ‖w‖ ≤ L * ‖WithLp.toLp 2 (y (k + 1), z (k + 1)) - WithLp.toLp 2 (y k, z k)‖ := by
  have hstep := step_ne_top_of_proper hseq hf_dom hg_dom
  have hy_mem : ∀ j, y j ∈ s₁ := fun j ↦ match j with | 0 => hy0 | m + 1 => hf_sub _ (hstep m).1
  have hz_mem : ∀ j, z j ∈ s₂ := fun j ↦ match j with | 0 => hz0 | m + 1 => hg_sub _ (hstep m).2
  obtain ⟨w, hw_mem, hw_norm⟩ := twoBlock_step_rel_subdiff_mem_and_norm hseq hf_bot hg_bot
    hf_dom hg_dom hf_lsc hg_lsc (hH_c1 _ ⟨hy_mem (k + 1), hz_mem (k + 1)⟩)
    (hH_grad _ ⟨hy_mem (k + 1), hz_mem k⟩) (hH_grad _ ⟨hy_mem (k + 1), hz_mem (k + 1)⟩)
    (hφ_diff k _ (hy_mem (k + 1))) (hφ_diff k _ (hy_mem k))
    (hψ_diff k _ (hz_mem (k + 1))) (hψ_diff k _ (hz_mem k))
  let v₁ := g₁ (y (k + 1), z (k + 1)) - g₁ (y (k + 1), z k) +
    (gradient (φ k) (y k) - gradient (φ k) (y (k + 1)))
  let v₂ := gradient (ψ k) (z k) - gradient (ψ k) (z (k + 1))
  let d := WithLp.toLp 2 (y (k + 1), z (k + 1)) - WithLp.toLp 2 (y k, z k)
  have ⟨hdy_d, hdz_d⟩ := norm_fst_snd_le_withLp (y (k + 1) - y k) (z (k + 1) - z k)
  have hdy_le : ‖y k - y (k + 1)‖ ≤ ‖d‖ := by rwa [norm_sub_rev]
  have hdz_le : ‖z k - z (k + 1)‖ ≤ ‖d‖ := by rwa [norm_sub_rev]
  by_cases hdz : ‖z (k + 1) - z k‖ = 0
  · have hzeq : z (k + 1) = z k := sub_eq_zero.1 (norm_eq_zero.1 hdz)
    refine ⟨max (L₁_ker k) 0 + 1, by positivity, w, hw_mem, ?_⟩
    calc ‖w‖ ≤ ‖v₁‖ + ‖v₂‖ := hw_norm
      _ = ‖gradient (φ k) (y k) - gradient (φ k) (y (k + 1))‖ := by simp [v₁, v₂, hzeq]
      _ ≤ L₁_ker k * ‖y k - y (k + 1)‖ := hL_φ k _ (hy_mem k) _ (hy_mem (k + 1))
      _ ≤ max (L₁_ker k) 0 * ‖d‖ :=
          mul_le_mul (le_max_left _ _) hdy_le (norm_nonneg _) (le_max_right _ _)
      _ ≤ (max (L₁_ker k) 0 + 1) * ‖d‖ := by nlinarith [norm_nonneg d]
  · have hdz_pos : 0 < ‖z (k + 1) - z k‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hdz)
    let Ly_k := ‖g₁ (y (k + 1), z (k + 1)) - g₁ (y (k + 1), z k)‖ / ‖z (k + 1) - z k‖
    have hLy_eq : ‖g₁ (y (k + 1), z (k + 1)) - g₁ (y (k + 1), z k)‖ =
        Ly_k * ‖z (k + 1) - z k‖ := (div_mul_cancel₀ _ hdz_pos.ne').symm
    let L := Ly_k + max (L₁_ker k) 0 + max (L₂_ker k) 0 + 1
    refine ⟨L, by positivity, w, hw_mem, ?_⟩
    calc ‖w‖ ≤ ‖v₁‖ + ‖v₂‖ := hw_norm
      _ ≤ (‖g₁ (y (k + 1), z (k + 1)) - g₁ (y (k + 1), z k)‖ +
            ‖gradient (φ k) (y k) - gradient (φ k) (y (k + 1))‖) +
            ‖gradient (ψ k) (z k) - gradient (ψ k) (z (k + 1))‖ :=
          add_le_add (norm_add_le _ _) le_rfl
      _ ≤ (Ly_k * ‖z (k + 1) - z k‖ + max (L₁_ker k) 0 * ‖y k - y (k + 1)‖) +
            max (L₂_ker k) 0 * ‖z k - z (k + 1)‖ := by
          rw [hLy_eq]
          exact add_le_add (add_le_add le_rfl
              ((hL_φ k _ (hy_mem k) _ (hy_mem (k + 1))).trans
                (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))))
            ((hL_ψ k _ (hz_mem k) _ (hz_mem (k + 1))).trans
              (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
      _ ≤ (Ly_k * ‖d‖ + max (L₁_ker k) 0 * ‖d‖) + max (L₂_ker k) 0 * ‖d‖ :=
          add_le_add (add_le_add (mul_le_mul_of_nonneg_left hdz_d (by dsimp [Ly_k]; positivity))
            (mul_le_mul_of_nonneg_left hdy_le (le_max_right _ _)))
            (mul_le_mul_of_nonneg_left hdz_le (le_max_right _ _))
      _ ≤ L * ‖d‖ := by dsimp [L]; nlinarith [norm_nonneg d]

private lemma bregmanAM_relative_error_uniform_of_mem {H : E₁ × E₂ → ℝ}
    {g₁ : E₁ × E₂ → E₁} {g₂ : E₁ × E₂ → E₂} {f : E₁ → EReal} {g : E₂ → EReal}
    {s₁ : Set E₁} {s₂ : Set E₂}
    {φ : ℕ → E₁ → ℝ} {ψ : ℕ → E₂ → ℝ} {L₁_ker L₂_ker : ℕ → ℝ} {L_max : ℝ}
    {y : ℕ → E₁} {z : ℕ → E₂}
    (hseq : IsBregmanAMSeq H f g φ ψ y z)
    (hf_bot : ∀ u, f u ≠ ⊥) (hg_bot : ∀ v, g v ≠ ⊥)
    (hf_dom : ∃ u₀, f u₀ ≠ ⊤) (hg_dom : ∃ v₀, g v₀ ≠ ⊤)
    (hf_lsc : LowerSemicontinuous f) (hg_lsc : LowerSemicontinuous g)
    (hy_mem : ∀ k, y k ∈ s₁) (hz_mem : ∀ k, z k ∈ s₂)
    (hH_c1 : ∀ p ∈ s₁ ×ˢ s₂, ContDiffAt ℝ 1 H p)
    (hH_grad : ∀ p ∈ s₁ ×ˢ s₂, HasFDerivAt H
      ((innerSL ℝ (g₁ p)).comp (.fst ℝ E₁ E₂) + (innerSL ℝ (g₂ p)).comp (.snd ℝ E₁ E₂)) p)
    (hφ_diff : ∀ k, ∀ u ∈ s₁, DifferentiableAt ℝ (φ k) u)
    (hψ_diff : ∀ k, ∀ v ∈ s₂, DifferentiableAt ℝ (ψ k) v)
    (hL_φ : ∀ k, ∀ u₁ ∈ s₁, ∀ u₂ ∈ s₁,
      ‖gradient (φ k) u₁ - gradient (φ k) u₂‖ ≤ L₁_ker k * ‖u₁ - u₂‖)
    (hL_ψ : ∀ k, ∀ v₁ ∈ s₂, ∀ v₂ ∈ s₂,
      ‖gradient (ψ k) v₁ - gradient (ψ k) v₂‖ ≤ L₂_ker k * ‖v₁ - v₂‖)
    (hL_bd : ∀ k, L₁_ker k ≤ L_max ∧ L₂_ker k ≤ L_max)
    (hg₁_lip_bdd : ∀ s : Set (E₁ × E₂), s ⊆ s₁ ×ˢ s₂ → Bornology.IsBounded s →
      ∃ L_y ≥ (0 : ℝ), ∀ u ∈ s, ∀ v ∈ s, ‖g₁ u - g₁ v‖ ≤ L_y * ‖u - v‖)
    (hbdd : Bornology.IsBounded (Set.range fun k ↦ WithLp.toLp 2 (y k, z k))) :
    ∃ L > (0 : ℝ), ∀ k, ∃ w ∈ VariationalAnalysis.limitingSubdiff (twoBlockCompositeObj f H g)
      (WithLp.toLp 2 (y (k + 1), z (k + 1))),
      ‖w‖ ≤ L * ‖WithLp.toLp 2 (y (k + 1), z (k + 1)) - WithLp.toLp 2 (y k, z k)‖ := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂
  have hbdd_prod : Bornology.IsBounded (Set.range fun k ↦ (y k, z k)) := by
    have hr : (Set.range fun k ↦ (y k, z k)) =
        e '' Set.range (fun k ↦ WithLp.toLp 2 (y k, z k)) := by ext p; simp [e]
    rw [hr]; exact e.toContinuousLinearMap.lipschitzWith.isBounded_image hbdd
  obtain ⟨R, hR⟩ := hbdd_prod.subset_closedBall (0 : E₁ × E₂)
  have hR_norm : ∀ k, ‖(y k, z k)‖ ≤ max R 0 := fun k ↦ by
    have hk := Metric.mem_closedBall.1 (hR (Set.mem_range_self k))
    rw [dist_zero_right] at hk; exact hk.trans (le_max_left R 0)
  let s : Set (E₁ × E₂) := Metric.closedBall 0 (max R 0) ∩ (s₁ ×ˢ s₂)
  have hyz_mem : ∀ k, (y k, z k) ∈ s := fun k ↦
    ⟨by rw [Metric.mem_closedBall, dist_zero_right]; exact hR_norm k, ⟨hy_mem k, hz_mem k⟩⟩
  have hmix_mem : ∀ k, (y (k + 1), z k) ∈ s := fun k ↦
    ⟨by rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
        exact max_le ((norm_fst_le (y (k + 1), z (k + 1))).trans (hR_norm (k + 1)))
          ((norm_snd_le (y k, z k)).trans (hR_norm k)), ⟨hy_mem (k + 1), hz_mem k⟩⟩
  obtain ⟨L_y, hLy_nn, hLy⟩ := hg₁_lip_bdd s Set.inter_subset_right
    (Metric.isBounded_closedBall.subset Set.inter_subset_left)
  let L_max_nn := max L_max 0
  let L : ℝ := Real.sqrt 2 * (L_y + L_max_nn) + 1
  refine ⟨L, by positivity, fun k ↦ ?_⟩
  obtain ⟨w, hw_mem, hw_norm⟩ := twoBlock_step_rel_subdiff_mem_and_norm hseq hf_bot hg_bot
    hf_dom hg_dom hf_lsc hg_lsc (hH_c1 _ ⟨hy_mem (k + 1), hz_mem (k + 1)⟩)
    (hH_grad _ ⟨hy_mem (k + 1), hz_mem k⟩) (hH_grad _ ⟨hy_mem (k + 1), hz_mem (k + 1)⟩)
    (hφ_diff k _ (hy_mem (k + 1))) (hφ_diff k _ (hy_mem k))
    (hψ_diff k _ (hz_mem (k + 1))) (hψ_diff k _ (hz_mem k))
  have hnorm_yz : ‖(y (k + 1), z (k + 1)) - (y (k + 1), z k)‖ = ‖z (k + 1) - z k‖ := by
    have hdiff : (y (k + 1), z (k + 1)) - (y (k + 1), z k) = (0, z (k + 1) - z k) := by
      ext <;> simp
    rw [hdiff, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
  have hg₁_step : ‖g₁ (y (k + 1), z (k + 1)) - g₁ (y (k + 1), z k)‖ ≤
      L_y * ‖z (k + 1) - z k‖ := by
    simpa only [hnorm_yz] using hLy _ (hyz_mem (k + 1)) _ (hmix_mem k)
  let dy := ‖y (k + 1) - y k‖; let dz := ‖z (k + 1) - z k‖
  let d := WithLp.toLp 2 (y (k + 1), z (k + 1)) - WithLp.toLp 2 (y k, z k)
  have hsum_le_sqrt2 : dy + dz ≤ Real.sqrt 2 * ‖d‖ := by
    have hsq : (dy + dz) ^ 2 ≤ (Real.sqrt 2 * ‖d‖) ^ 2 := by
      change _ ≤ (Real.sqrt 2 * ‖WithLp.toLp 2 (y (k + 1) - y k, z (k + 1) - z k)‖) ^ 2
      rw [mul_pow, Real.sq_sqrt zero_le_two, norm_sq_withLp_prod]
      change (dy + dz) ^ 2 ≤ 2 * (dy ^ 2 + dz ^ 2)
      nlinarith [sq_nonneg (dy - dz)]
    exact (sq_le_sq₀ (add_nonneg (norm_nonneg _) (norm_nonneg _))
      (mul_nonneg (Real.sqrt_nonneg 2) (norm_nonneg _))).1 hsq
  have hφ_b : ‖gradient (φ k) (y k) - gradient (φ k) (y (k + 1))‖ ≤ L_max_nn * dy := by
    dsimp only [dy]; rw [norm_sub_rev (y (k + 1)) (y k)]
    exact (hL_φ k _ (hy_mem k) _ (hy_mem (k + 1))).trans
      (mul_le_mul_of_nonneg_right ((hL_bd k).1.trans (le_max_left L_max 0)) (norm_nonneg _))
  have hψ_b : ‖gradient (ψ k) (z k) - gradient (ψ k) (z (k + 1))‖ ≤ L_max_nn * dz := by
    dsimp only [dz]; rw [norm_sub_rev (z (k + 1)) (z k)]
    exact (hL_ψ k _ (hz_mem k) _ (hz_mem (k + 1))).trans
      (mul_le_mul_of_nonneg_right ((hL_bd k).2.trans (le_max_left L_max 0)) (norm_nonneg _))
  refine ⟨w, hw_mem, ?_⟩
  calc ‖w‖ ≤ (‖g₁ (y (k + 1), z (k + 1)) - g₁ (y (k + 1), z k)‖ +
          ‖gradient (φ k) (y k) - gradient (φ k) (y (k + 1))‖) +
          ‖gradient (ψ k) (z k) - gradient (ψ k) (z (k + 1))‖ :=
        hw_norm.trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ (L_y * dz + L_max_nn * dy) + L_max_nn * dz := add_le_add (add_le_add hg₁_step hφ_b) hψ_b
    _ ≤ (L_y + L_max_nn) * (dy + dz) := by
        linarith [mul_nonneg hLy_nn (norm_nonneg (y (k + 1) - y k))]
    _ ≤ (L_y + L_max_nn) * (Real.sqrt 2 * ‖d‖) :=
        mul_le_mul_of_nonneg_left hsum_le_sqrt2 (add_nonneg hLy_nn (le_max_right _ _))
    _ ≤ L * ‖d‖ := by dsimp [L]; nlinarith [norm_nonneg d]

/-- Lemma 3 (`Bregman_frames_for_alternating_minimization_algorithm.tex:279-284`):
Uniform subgradient relative error: when `L₁_ker k, L₂_ker k ≤ L_max` and `g₁` is locally
Lipschitz on bounded subsets of `s₁ ×ˢ s₂`, there exists a single constant `L > 0` independent of
`k` such that `∃ w ∈ ∂Φ(x^{k+1}), ‖w‖ ≤ L ‖x^{k+1} - x^k‖` for all `k`. -/
theorem bregmanAM_relative_error_uniform {H : E₁ × E₂ → ℝ}
    {g₁ : E₁ × E₂ → E₁} {g₂ : E₁ × E₂ → E₂} {f : E₁ → EReal} {g : E₂ → EReal}
    {s₁ : Set E₁} {s₂ : Set E₂}
    {φ : ℕ → E₁ → ℝ} {ψ : ℕ → E₂ → ℝ} {L₁_ker L₂_ker : ℕ → ℝ} {L_max : ℝ}
    {y : ℕ → E₁} {z : ℕ → E₂}
    (hseq : IsBregmanAMSeq H f g φ ψ y z)
    (hf_bot : ∀ u, f u ≠ ⊥) (hg_bot : ∀ v, g v ≠ ⊥)
    (hf_dom : ∃ u₀, f u₀ ≠ ⊤) (hg_dom : ∃ v₀, g v₀ ≠ ⊤)
    (hf_lsc : LowerSemicontinuous f) (hg_lsc : LowerSemicontinuous g)
    (hf_sub : ∀ u, f u ≠ ⊤ → u ∈ s₁) (hg_sub : ∀ v, g v ≠ ⊤ → v ∈ s₂)
    (hy0 : y 0 ∈ s₁) (hz0 : z 0 ∈ s₂)
    (hH_c1 : ∀ p ∈ s₁ ×ˢ s₂, ContDiffAt ℝ 1 H p)
    (hH_grad : ∀ p ∈ s₁ ×ˢ s₂, HasFDerivAt H
      ((innerSL ℝ (g₁ p)).comp (.fst ℝ E₁ E₂) + (innerSL ℝ (g₂ p)).comp (.snd ℝ E₁ E₂)) p)
    (hφ_diff : ∀ k, ∀ u ∈ s₁, DifferentiableAt ℝ (φ k) u)
    (hψ_diff : ∀ k, ∀ v ∈ s₂, DifferentiableAt ℝ (ψ k) v)
    (hL_φ : ∀ k, ∀ u₁ ∈ s₁, ∀ u₂ ∈ s₁,
      ‖gradient (φ k) u₁ - gradient (φ k) u₂‖ ≤ L₁_ker k * ‖u₁ - u₂‖)
    (hL_ψ : ∀ k, ∀ v₁ ∈ s₂, ∀ v₂ ∈ s₂,
      ‖gradient (ψ k) v₁ - gradient (ψ k) v₂‖ ≤ L₂_ker k * ‖v₁ - v₂‖)
    (hL_bd : ∀ k, L₁_ker k ≤ L_max ∧ L₂_ker k ≤ L_max)
    (hg₁_lip_bdd : ∀ s : Set (E₁ × E₂), s ⊆ s₁ ×ˢ s₂ → Bornology.IsBounded s →
      ∃ L_y ≥ (0 : ℝ), ∀ u ∈ s, ∀ v ∈ s, ‖g₁ u - g₁ v‖ ≤ L_y * ‖u - v‖)
    (hbdd : Bornology.IsBounded (Set.range fun k ↦ WithLp.toLp 2 (y k, z k))) :
    ∃ L > (0 : ℝ), ∀ k, ∃ w ∈ VariationalAnalysis.limitingSubdiff (twoBlockCompositeObj f H g)
      (WithLp.toLp 2 (y (k + 1), z (k + 1))),
      ‖w‖ ≤ L * ‖WithLp.toLp 2 (y (k + 1), z (k + 1)) - WithLp.toLp 2 (y k, z k)‖ := by
  have hstep := step_ne_top_of_proper hseq hf_dom hg_dom
  exact bregmanAM_relative_error_uniform_of_mem hseq hf_bot hg_bot hf_dom hg_dom hf_lsc hg_lsc
    (fun j ↦ match j with | 0 => hy0 | m + 1 => hf_sub _ (hstep m).1)
    (fun j ↦ match j with | 0 => hz0 | m + 1 => hg_sub _ (hstep m).2)
    hH_c1 hH_grad hφ_diff hψ_diff hL_φ hL_ψ hL_bd hg₁_lip_bdd hbdd

/-- Theorem 2 (`Bregman_frames_for_alternating_minimization_algorithm.tex:309-314`):
Subdifferential distance vanishing: under bounded iterates, `C¹` smoothness of `H` on `s₁ ×ˢ s₂`,
uniform strong convexity, and uniform kernel smoothness,
$\lim_k \mathrm{dist}(\mathbf{0}, \partial \Phi(x^k)) = 0$. -/
theorem bregmanAM_subdiff_dist_tendsto_zero {H : E₁ × E₂ → ℝ}
    {g₁ : E₁ × E₂ → E₁} {g₂ : E₁ × E₂ → E₂} {f : E₁ → EReal} {g : E₂ → EReal}
    {s₁ : Set E₁} {s₂ : Set E₂}
    {φ : ℕ → E₁ → ℝ} {ψ : ℕ → E₂ → ℝ} {ν₁ ν₂ L₁_ker L₂_ker : ℕ → ℝ} {ν_min L_max : ℝ}
    {y : ℕ → E₁} {z : ℕ → E₂}
    (hseq : IsBregmanAMSeq H f g φ ψ y z)
    (hf_bot : ∀ u, f u ≠ ⊥) (hg_bot : ∀ v, g v ≠ ⊥)
    (hf_dom : ∃ u₀, f u₀ ≠ ⊤) (hg_dom : ∃ v₀, g v₀ ≠ ⊤)
    (hf_lsc : LowerSemicontinuous f) (hg_lsc : LowerSemicontinuous g)
    (hf_cl : closure {u | f u ≠ ⊤} ⊆ s₁) (hg_cl : closure {v | g v ≠ ⊤} ⊆ s₂)
    (hH_c1 : ∀ p ∈ s₁ ×ˢ s₂, ContDiffAt ℝ 1 H p)
    (hH_grad : ∀ p ∈ s₁ ×ˢ s₂, HasFDerivAt H
      ((innerSL ℝ (g₁ p)).comp (.fst ℝ E₁ E₂) + (innerSL ℝ (g₂ p)).comp (.snd ℝ E₁ E₂)) p)
    (hφ_sc : ∀ k, StrongConvexOn s₁ (ν₁ k) (φ k))
    (hψ_sc : ∀ k, StrongConvexOn s₂ (ν₂ k) (ψ k))
    (hφ_diff : ∀ k, ∀ u ∈ s₁, DifferentiableAt ℝ (φ k) u)
    (hψ_diff : ∀ k, ∀ v ∈ s₂, DifferentiableAt ℝ (ψ k) v)
    (hν_pos : 0 < ν_min) (hν_bd : ∀ k, ν_min ≤ min (ν₁ k) (ν₂ k))
    (hL_φ : ∀ k, ∀ u₁ ∈ s₁, ∀ u₂ ∈ s₁,
      ‖gradient (φ k) u₁ - gradient (φ k) u₂‖ ≤ L₁_ker k * ‖u₁ - u₂‖)
    (hL_ψ : ∀ k, ∀ v₁ ∈ s₂, ∀ v₂ ∈ s₂,
      ‖gradient (ψ k) v₁ - gradient (ψ k) v₂‖ ≤ L₂_ker k * ‖v₁ - v₂‖)
    (hL_bd : ∀ k, L₁_ker k ≤ L_max ∧ L₂_ker k ≤ L_max)
    (hbdd : Bornology.IsBounded (Set.range fun k ↦ WithLp.toLp 2 (y k, z k))) :
    Tendsto (fun k ↦ Metric.infDist (0 : WithLp 2 (E₁ × E₂) →L[ℝ] ℝ)
      (VariationalAnalysis.limitingSubdiff (twoBlockCompositeObj f H g)
        (WithLp.toLp 2 (y k, z k)))) atTop (𝓝 0) := by
  obtain ⟨hstep_finite, hy_succ_mem, hz_succ_mem, hstep_zero⟩ := bregmanAM_step_setup hseq hf_bot
    hg_bot hf_dom hg_dom hf_lsc hg_lsc hf_cl hg_cl hH_c1 hφ_sc hψ_sc hφ_diff hψ_diff hν_pos
    hν_bd hbdd
  obtain ⟨hg₁_cont, _⟩ := continuousOn_partial_grad_of_hasFDerivAt hH_c1 hH_grad
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂
  have hbdd_prod : Bornology.IsBounded (Set.range fun k ↦ (y k, z k)) := by
    have hr : (Set.range fun k ↦ (y k, z k)) =
        e '' Set.range (fun k ↦ WithLp.toLp 2 (y k, z k)) := by ext p; simp [e]
    rw [hr]; exact e.toContinuousLinearMap.lipschitzWith.isBounded_image hbdd
  obtain ⟨R, hR⟩ := hbdd_prod.subset_closedBall (0 : E₁ × E₂)
  have hR_norm : ∀ k, ‖(y k, z k)‖ ≤ max R 0 := fun k ↦ by
    have hk := Metric.mem_closedBall.1 (hR (Set.mem_range_self k))
    rw [dist_zero_right] at hk; exact hk.trans (le_max_left R 0)
  let s : Set (E₁ × E₂) :=
    Metric.closedBall 0 (max R 0) ∩ (closure {u | f u ≠ ⊤} ×ˢ closure {v | g v ≠ ⊤})
  have hyz_mem : ∀ k, (y (k + 1), z (k + 1)) ∈ s := fun k ↦
    ⟨by rw [Metric.mem_closedBall, dist_zero_right]; exact hR_norm (k + 1),
      ⟨subset_closure (hstep_finite k).1, subset_closure (hstep_finite k).2⟩⟩
  have hmix_mem : ∀ k, (y (k + 2), z (k + 1)) ∈ s := fun k ↦
    ⟨by rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
        exact max_le ((norm_fst_le (y (k + 2), z (k + 2))).trans (hR_norm (k + 2)))
          ((norm_snd_le (y (k + 1), z (k + 1))).trans (hR_norm (k + 1))),
      ⟨subset_closure (hstep_finite (k + 1)).1, subset_closure (hstep_finite k).2⟩⟩
  have hucont : UniformContinuousOn g₁ s :=
    ((isCompact_closedBall (0 : E₁ × E₂) (max R 0)).inter_right
      (isClosed_closure.prod isClosed_closure)).uniformContinuousOn_of_continuous
      (hg₁_cont.mono (Set.inter_subset_right.trans (Set.prod_mono hf_cl hg_cl)))
  have hdy0 : Tendsto (fun k ↦ ‖y (k + 1) - y (k + 2)‖) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).2 <| squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ (norm_sub_rev (y k) (y (k + 1))).trans_le
        (norm_fst_snd_le_withLp (y (k + 1) - y k) (z (k + 1) - z k)).1) hstep_zero
  have hdz0 : Tendsto (fun k ↦ ‖z (k + 1) - z (k + 2)‖) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).2 <| squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ (norm_sub_rev (z k) (z (k + 1))).trans_le
        (norm_fst_snd_le_withLp (y (k + 1) - y k) (z (k + 1) - z k)).2) hstep_zero
  have hg₁_zero : Tendsto (fun k ↦ ‖g₁ (y (k + 2), z (k + 2)) - g₁ (y (k + 2), z (k + 1))‖)
      atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.1 hucont ε hε
    filter_upwards [hdz0.eventually (Iio_mem_nhds hδ_pos)] with k hk
    rw [Real.dist_eq, sub_zero, abs_norm, ← dist_eq_norm]
    have hdist_yz : dist (y (k + 2), z (k + 2)) (y (k + 2), z (k + 1)) =
        ‖z (k + 1) - z (k + 2)‖ := by
      have hdiff : (y (k + 2), z (k + 2)) - (y (k + 2), z (k + 1)) =
          (0, z (k + 2) - z (k + 1)) := by ext <;> simp
      rw [dist_eq_norm, hdiff, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _), norm_sub_rev]
    exact hδ _ (hyz_mem (k + 1)) _ (hmix_mem k) (hdist_yz ▸ hk)
  let L_max_nn := max L_max 0
  have hφ_zero : Tendsto (fun k ↦
      ‖gradient (φ (k + 1)) (y (k + 1)) - gradient (φ (k + 1)) (y (k + 2))‖) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ (hL_φ (k + 1) _ (hy_succ_mem k) _ (hy_succ_mem (k + 1))).trans
        (mul_le_mul_of_nonneg_right ((hL_bd (k + 1)).1.trans (le_max_left _ _)) (norm_nonneg _)))
      (by simpa using hdy0.const_mul L_max_nn)
  have hψ_zero : Tendsto (fun k ↦
      ‖gradient (ψ (k + 1)) (z (k + 1)) - gradient (ψ (k + 1)) (z (k + 2))‖) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ (hL_ψ (k + 1) _ (hz_succ_mem k) _ (hz_succ_mem (k + 1))).trans
        (mul_le_mul_of_nonneg_right ((hL_bd (k + 1)).2.trans (le_max_left _ _)) (norm_nonneg _)))
      (by simpa using hdz0.const_mul L_max_nn)
  rw [← tendsto_add_atTop_iff_nat 2]
  refine squeeze_zero (fun _ ↦ Metric.infDist_nonneg) (fun k ↦ ?_)
    (by simpa using (hg₁_zero.add hφ_zero).add hψ_zero)
  obtain ⟨w, hw_mem, hw_norm⟩ := twoBlock_step_rel_subdiff_mem_and_norm hseq hf_bot hg_bot
    hf_dom hg_dom hf_lsc hg_lsc (hH_c1 _ ⟨hy_succ_mem (k + 1), hz_succ_mem (k + 1)⟩)
    (hH_grad _ ⟨hy_succ_mem (k + 1), hz_succ_mem k⟩)
    (hH_grad _ ⟨hy_succ_mem (k + 1), hz_succ_mem (k + 1)⟩)
    (hφ_diff (k + 1) _ (hy_succ_mem (k + 1))) (hφ_diff (k + 1) _ (hy_succ_mem k))
    (hψ_diff (k + 1) _ (hz_succ_mem (k + 1))) (hψ_diff (k + 1) _ (hz_succ_mem k))
  exact (Metric.infDist_le_dist_of_mem hw_mem).trans
    ((dist_zero_left w).le.trans (hw_norm.trans (add_le_add (norm_add_le _ _) le_rfl)))

/-- Proposition 5 (`Bregman_frames_for_alternating_minimization_algorithm.tex:319-324`):
Finite-length global convergence under the Kurdyka–Łojasiewicz property: if $\Phi$ satisfies
`VariationalAnalysis.IsSubdiffKLFun`, then under bounded iterates, uniform strong convexity and
smoothness of the Bregman kernels on `s₁, s₂`, `C¹` smoothness of `H` on `s₁ ×ˢ s₂`, and local
Lipschitzness of `g₁` on bounded subsets of `s₁ ×ˢ s₂`, the sequence generated by the two-block
Bregman frame has finite length (`Summable`) and converges to a critical point `x_star` of
$\Phi$. -/
theorem bregmanAM_kl_tendsto {H : E₁ × E₂ → ℝ}
    {g₁ : E₁ × E₂ → E₁} {g₂ : E₁ × E₂ → E₂} {f : E₁ → EReal} {g : E₂ → EReal}
    {s₁ : Set E₁} {s₂ : Set E₂}
    {φ : ℕ → E₁ → ℝ} {ψ : ℕ → E₂ → ℝ} {ν₁ ν₂ L₁_ker L₂_ker : ℕ → ℝ} {ν_min L_max : ℝ}
    {y : ℕ → E₁} {z : ℕ → E₂}
    (hseq : IsBregmanAMSeq H f g φ ψ y z)
    (hf_bot : ∀ u, f u ≠ ⊥) (hg_bot : ∀ v, g v ≠ ⊥)
    (hf_dom : ∃ u₀, f u₀ ≠ ⊤) (hg_dom : ∃ v₀, g v₀ ≠ ⊤)
    (hf_lsc : LowerSemicontinuous f) (hg_lsc : LowerSemicontinuous g)
    (hs₁_conv : Convex ℝ s₁) (hs₂_conv : Convex ℝ s₂)
    (hf_cl : closure {u | f u ≠ ⊤} ⊆ s₁) (hg_cl : closure {v | g v ≠ ⊤} ⊆ s₂)
    (hH_c1 : ∀ p ∈ s₁ ×ˢ s₂, ContDiffAt ℝ 1 H p)
    (hH_grad : ∀ p ∈ s₁ ×ˢ s₂, HasFDerivAt H
      ((innerSL ℝ (g₁ p)).comp (.fst ℝ E₁ E₂) + (innerSL ℝ (g₂ p)).comp (.snd ℝ E₁ E₂)) p)
    (hφ_sc : ∀ k, StrongConvexOn s₁ (ν₁ k) (φ k))
    (hψ_sc : ∀ k, StrongConvexOn s₂ (ν₂ k) (ψ k))
    (hφ_diff : ∀ k, ∀ u ∈ s₁, DifferentiableAt ℝ (φ k) u)
    (hψ_diff : ∀ k, ∀ v ∈ s₂, DifferentiableAt ℝ (ψ k) v)
    (hν_pos : 0 < ν_min) (hν_bd : ∀ k, ν_min ≤ min (ν₁ k) (ν₂ k))
    (hL_φ : ∀ k, ∀ u₁ ∈ s₁, ∀ u₂ ∈ s₁,
      ‖gradient (φ k) u₁ - gradient (φ k) u₂‖ ≤ L₁_ker k * ‖u₁ - u₂‖)
    (hL_ψ : ∀ k, ∀ v₁ ∈ s₂, ∀ v₂ ∈ s₂,
      ‖gradient (ψ k) v₁ - gradient (ψ k) v₂‖ ≤ L₂_ker k * ‖v₁ - v₂‖)
    (hL_bd : ∀ k, L₁_ker k ≤ L_max ∧ L₂_ker k ≤ L_max)
    (hg₁_lip_bdd : ∀ s : Set (E₁ × E₂), s ⊆ s₁ ×ˢ s₂ → Bornology.IsBounded s →
      ∃ L_y ≥ (0 : ℝ), ∀ u ∈ s, ∀ v ∈ s, ‖g₁ u - g₁ v‖ ≤ L_y * ‖u - v‖)
    (hkl : VariationalAnalysis.IsSubdiffKLFun (twoBlockCompositeObj f H g))
    (hbdd : Bornology.IsBounded (Set.range fun k ↦ WithLp.toLp 2 (y k, z k))) :
    Summable (fun k ↦ ‖WithLp.toLp 2 (y (k + 1), z (k + 1)) - WithLp.toLp 2 (y k, z k)‖) ∧
      ∃ x_star : WithLp 2 (E₁ × E₂),
        Tendsto (fun k ↦ WithLp.toLp 2 (y k, z k)) atTop (𝓝 x_star) ∧
        (0 : WithLp 2 (E₁ × E₂) →L[ℝ] ℝ) ∈
          VariationalAnalysis.limitingSubdiff (twoBlockCompositeObj f H g) x_star := by
  obtain ⟨hstep_finite, hy_succ_mem, hz_succ_mem, hstep_zero⟩ := bregmanAM_step_setup hseq hf_bot
    hg_bot hf_dom hg_dom hf_lsc hg_lsc hf_cl hg_cl hH_c1 hφ_sc hψ_sc hφ_diff hψ_diff hν_pos
    hν_bd hbdd
  have hH_cont : ∀ p ∈ s₁ ×ˢ s₂, ContinuousAt H p := fun p hp ↦ (hH_c1 p hp).continuousAt
  let y' : ℕ → E₁ := fun k ↦ y (k + 1); let z' : ℕ → E₂ := fun k ↦ z (k + 1)
  let φ' : ℕ → E₁ → ℝ := fun k ↦ φ (k + 1); let ψ' : ℕ → E₂ → ℝ := fun k ↦ ψ (k + 1)
  have hseq' : IsBregmanAMSeq H f g φ' ψ' y' z' := fun k ↦ hseq (k + 1)
  let x : ℕ → WithLp 2 (E₁ × E₂) := fun k ↦ WithLp.toLp 2 (y k, z k)
  let x' : ℕ → WithLp 2 (E₁ × E₂) := fun k ↦ x (k + 1)
  have hbdd' : Bornology.IsBounded (Set.range x') :=
    hbdd.subset (by rintro _ ⟨k, rfl⟩; exact Set.mem_range_self (k + 1))
  obtain ⟨ρ, hρ_pos, hdesc'⟩ := bregmanAM_sufficient_decrease hseq' hy_succ_mem hz_succ_mem
    (fun k ↦ hφ_sc (k + 1)) (fun k ↦ hψ_sc (k + 1))
    (fun k ↦ hφ_diff (k + 1) (y' k) (hy_succ_mem k))
    (fun k ↦ hψ_diff (k + 1) (z' k) (hz_succ_mem k)) hν_pos (fun k ↦ hν_bd (k + 1))
  obtain ⟨L, hL_pos, hrel'⟩ := bregmanAM_relative_error_uniform_of_mem hseq' hf_bot hg_bot
    hf_dom hg_dom hf_lsc hg_lsc hy_succ_mem hz_succ_mem hH_c1 hH_grad
    (fun k ↦ hφ_diff (k + 1)) (fun k ↦ hψ_diff (k + 1))
    (fun k ↦ hL_φ (k + 1)) (fun k ↦ hL_ψ (k + 1)) (fun k ↦ hL_bd (k + 1)) hg₁_lip_bdd hbdd'
  have htop' : ∀ k, twoBlockCompositeObj f H g (x' k) ≠ ⊤ := fun k ↦
    (twoBlockCompositeObj_ne_top_iff hf_bot hg_bot _).2 (hstep_finite k)
  have hH1' : ∃ a > (0 : ℝ), ∀ k, twoBlockCompositeObj f H g (x' (k + 1)) +
      ((a * ‖x' (k + 1) - x' k‖ ^ 2 : ℝ) : EReal) ≤ twoBlockCompositeObj f H g (x' k) :=
    ⟨ρ, hρ_pos, fun k ↦ by dsimp only [x', x]; rw [norm_sub_rev]; exact hdesc' k⟩
  have hH2' : ∃ b > (0 : ℝ), ∀ k,
      ∃ w ∈ VariationalAnalysis.limitingSubdiff (twoBlockCompositeObj f H g) (x' (k + 1)),
        ‖w‖ ≤ b * ‖x' (k + 1) - x' k‖ := ⟨L, hL_pos, hrel'⟩
  have hH3' : ∀ (p : WithLp 2 (E₁ × E₂)) (σ : ℕ → ℕ), StrictMono σ → Tendsto (x' ∘ σ) atTop (𝓝 p) →
      twoBlockCompositeObj f H g p ≠ ⊤ ∧
        Tendsto (fun j ↦ (twoBlockCompositeObj f H g (x' (σ j))).toReal) atTop
          (𝓝 (twoBlockCompositeObj f H g p).toReal) := by
    intro p σ hσ hp_lim
    have hp_eq : p = WithLp.toLp 2 (p.fst, p.snd) := rfl
    have ⟨hfp, hgp, hval_f, hval_g⟩ := bregmanAM_subseq_value_tendsto hseq hf_bot hg_bot
      hf_dom hg_dom hf_lsc hg_lsc hs₁_conv hs₂_conv hf_cl hg_cl hH_cont
      (fun k ↦ strongConvexOn_zero.mp ((hφ_sc k).mono
        (hν_pos.le.trans ((hν_bd k).trans (min_le_left _ _)))))
      (fun k ↦ strongConvexOn_zero.mp ((hψ_sc k).mono
        (hν_pos.le.trans ((hν_bd k).trans (min_le_right _ _)))))
      hφ_diff hψ_diff hL_φ hL_ψ hL_bd hstep_zero hσ (hp_eq ▸ hp_lim)
    refine ⟨(twoBlockCompositeObj_ne_top_iff hf_bot hg_bot p).2 ⟨hfp, hgp⟩, ?_⟩
    have hH_p : ContinuousAt H (p.fst, p.snd) :=
      hH_cont (p.fst, p.snd) ⟨hf_cl (subset_closure hfp), hg_cl (subset_closure hgp)⟩
    have hH_sub : Tendsto (fun j ↦ H (y (σ j + 1), z (σ j + 1))) atTop (𝓝 (H (p.fst, p.snd))) :=
      hH_p.tendsto.comp
        (((WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂).continuous.tendsto p).comp hp_lim)
    have hsum_lim := (hval_f.add hH_sub).add hval_g
    have heq_p : (twoBlockCompositeObj f H g p).toReal =
        (f p.fst).toReal + H (p.fst, p.snd) + (g p.snd).toReal := by
      conv_lhs =>
        rw [twoBlockCompositeObj_def, ← EReal.coe_toReal hfp (hf_bot _),
          ← EReal.coe_toReal hgp (hg_bot _), ← EReal.coe_add, ← EReal.coe_add, EReal.toReal_coe]
    have heq_j : ∀ j, (twoBlockCompositeObj f H g (x' (σ j))).toReal =
        (f (y (σ j + 1))).toReal + H (y (σ j + 1), z (σ j + 1)) +
          (g (z (σ j + 1))).toReal := fun j ↦ by
      have hst := hstep_finite (σ j)
      change (twoBlockCompositeObj f H g (WithLp.toLp 2 (y (σ j + 1), z (σ j + 1)))).toReal = _
      conv_lhs =>
        rw [twoBlockCompositeObj_apply, ← EReal.coe_toReal hst.1 (hf_bot _),
          ← EReal.coe_toReal hst.2 (hg_bot _), ← EReal.coe_add, ← EReal.coe_add, EReal.toReal_coe]
    rw [heq_p]; exact hsum_lim.congr fun j ↦ (heq_j j).symm
  obtain ⟨_, _, hsumm', x_star, hx'_lim, hcrit⟩ :=
    TauCeti.summable_norm_sub_and_tendsto_of_kl_descent
      (twoBlockCompositeObj_ne_bot hf_bot hg_bot) hkl hbdd' htop' hH1' hH2' hH3'
  exact ⟨(summable_nat_add_iff 1).1 hsumm', x_star, (tendsto_add_atTop_iff_nat 1).1 hx'_lim, hcrit⟩

end AsymptoticsAndKL

end Papers.arxiv_1605_08290
