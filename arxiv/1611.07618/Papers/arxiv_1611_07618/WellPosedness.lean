module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guang-an Zou, Bo Wang, "On the study of
   stochastic fractional-order differential equation systems", arXiv:1611.07618 (v1),
   https://arxiv.org/abs/1611.07618. Original paper copyright (c) 2016 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1611_07618.PicardIteration
public import Papers.arxiv_1611_07618.ChaoticModels

/-!
# Section 3 (Part IV) & Section 4: Global Well-Posedness (Theorem 3.1) and Concrete Systems

Completes the well-posedness proof for Caputo stochastic fractional-order differential equation
systems of order $\alpha > 1/2$ in a real separable Hilbert space $H$ under non-Lipschitz Osgood
conditions `(A1)`–`(A2)` (`arXiv:1611.07618v1`, Section 3 Lemma 3.4 and Theorem 3.1) for
cylindrical Hilbert–Schmidt and scalar Brownian drivers, and instantiates Theorem 3.1 on `ell2Z`
($\theta < 2\alpha - 1$ for $\alpha < 1$) and on the radius-$R$ ball-clamped Newton–Leipnik and
Lorenz systems (Section 4) with $3$-component cylindrical Brownian motion, scalar corollaries, and
uniqueness of unclamped solutions remaining in $\|y(t)\| \le R$, all under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1611_07618.picardIterCyl_zero_ae`, `Papers.arxiv_1611_07618.picardIter_zero_ae`
- `Papers.arxiv_1611_07618.picardIterCyl_succ_diff_le`,
  `Papers.arxiv_1611_07618.picardIter_succ_diff_le`
- `Papers.arxiv_1611_07618.picardIterCyl_cauchySeq_L2`,
  `Papers.arxiv_1611_07618.picardIter_cauchySeq_L2` (`Lemma 3.4`, `SFOCS.tex`, lines 294–314)
- `Papers.arxiv_1611_07618.exists_unique_stochastic_fractional_volterra_cylindrical`,
  `Papers.arxiv_1611_07618.exists_unique_stochastic_fractional_volterra`
  (`Theorem 3.1`, `SFOCS.tex`, lines 316–331)
- `Papers.arxiv_1611_07618.exists_unique_nonlipschitz_ell2Z`
- `Papers.arxiv_1611_07618.newtonLeipnik_ballClamped_wellPosed`,
  `Papers.arxiv_1611_07618.newtonLeipnik_ballClamped_scalar_wellPosed`,
  `Papers.arxiv_1611_07618.newtonLeipnik_unclamped_unique_on_ball` (`Section 4.1`)
- `Papers.arxiv_1611_07618.lorenz_ballClamped_wellPosed`,
  `Papers.arxiv_1611_07618.lorenz_ballClamped_scalar_wellPosed`,
  `Papers.arxiv_1611_07618.lorenz_unclamped_unique_on_ball` (`Section 4.2`)
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology InnerProductSpace

namespace Papers.arxiv_1611_07618

section PicardConvergence

variable {Ω H : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
private theorem isL2ProgressiveOn_sub {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0}
    {x y : ℝ≥0 → Ω → H} (hx : IsL2ProgressiveOn ℱ P T x) (hy : IsL2ProgressiveOn ℱ P T y) :
    IsL2ProgressiveOn ℱ P T (fun t ω ↦ x t ω - y t ω) := by
  have hy' := isL2ProgressiveOn_iff.mp hy
  have hy_neg : IsL2ProgressiveOn ℱ P T (fun t ω ↦ -y t ω) := by
    rw [isL2ProgressiveOn_iff]
    refine ⟨fun t ht ↦ (hy'.1 t ht).neg, fun t ht ↦ (hy'.2.1 t ht).neg, fun ε hε ↦ ?_⟩
    obtain ⟨δ, hδ, h⟩ := hy'.2.2 ε hε
    refine ⟨δ, hδ, fun s hs t ht hst ↦ ?_⟩
    refine (integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)).trans_lt (h s hs t ht hst)
    rw [neg_sub_neg, norm_sub_rev]
  simpa only [sub_eq_add_neg] using hx.add hy_neg

omit [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] in
private lemma aestronglyMeasurable_integral_of_sp
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P] {T : ℝ≥0}
    {φ : ℝ≥0 → Ω → ℝ} (hφ : IsStronglyProgressiveOn ℱ T φ) :
    AEStronglyMeasurable (fun s : ℝ ↦ ∫ ω, φ s.toNNReal ω ∂P)
      (volume.restrict (Icc (0 : ℝ) T)) := by
  have h1 : StronglyMeasurable
      (fun s : ℝ ↦ ∫ ω, (Icc (0 : ℝ) T).indicator (fun r ↦ φ r.toNNReal ω) s ∂P) :=
    hφ.stronglyMeasurable_indicator_Icc.integral_prod_right' (ν := P)
  refine h1.aestronglyMeasurable.congr
    (ae_restrict_of_forall_mem measurableSet_Icc fun s hs ↦
      integral_congr_ae (Eventually.of_forall fun ω ↦ Set.indicator_of_mem hs _))

omit [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] in
private lemma integrableOn_singular_mul_of_admissible {α : ℝ} (hα : 1 / 2 < α) {T t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) T) {m ρ : ℝ → ℝ}
    (hadm : IsAdmissibleVolterraModulus α T.toNNReal m ρ) :
    IntegrableOn (fun s ↦ (t - s) ^ (2 * α - 2) * m s) (Ioo 0 t) := by
  have hT_nn : 0 ≤ T := ht.1.trans ht.2
  have hsub : Ioo (0 : ℝ) t ⊆ Icc (0 : ℝ) T :=
    Ioo_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
  obtain ⟨hm₀, hm_int, _, _, _, _, _, _, hsing⟩ := isAdmissibleVolterraModulus_iff.mp hadm
  rw [Real.coe_toNNReal T hT_nn] at hm₀ hm_int hsing
  rcases lt_or_ge α 1 with hα1 | hα1
  · obtain ⟨q, hq, _, _, hmq, _⟩ := hsing hα1
    exact (singular_volterra_rpow_le_of_lt ⟨hα, hα1⟩ hq ht
      (fun s hs ↦ hm₀ s (hsub hs)) (hmq.mono_set hsub)).1
  · refine ((hm_int.mono_set hsub).const_mul (T ^ (2 * α - 2))).mono'
      (((measurable_const.sub measurable_id).pow_const (2 * α - 2)).aestronglyMeasurable.mul
        (hm_int.mono_set hsub).aestronglyMeasurable)
      (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ ?_)
    have hs' := hsub hs
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (sub_pos.mpr hs.2).le _) (hm₀ s hs'))]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (z := 2 * α - 2) (sub_pos.mpr hs.2).le (by linarith [hs.1, ht.2])
        (by linarith))
      (hm₀ s hs')

omit [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] in
private lemma integrableOn_m_mul_rho {T t B : ℝ} (ht : t ∈ Icc (0 : ℝ) T) {m ρ φ : ℝ → ℝ}
    (hm₀ : ∀ s ∈ Icc (0 : ℝ) T, 0 ≤ m s) (hm_int : IntegrableOn m (Icc (0 : ℝ) T))
    (hρ_asm : AEStronglyMeasurable (fun s ↦ ρ (φ s)) (volume.restrict (Ioo (0 : ℝ) t)))
    (hρ_bd : ∀ s ∈ Icc (0 : ℝ) T, 0 ≤ ρ (φ s) ∧ ρ (φ s) ≤ B) :
    IntegrableOn (fun s ↦ m s * ρ (φ s)) (Ioo (0 : ℝ) t) := by
  have hsub : Ioo (0 : ℝ) t ⊆ Icc (0 : ℝ) T :=
    Ioo_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
  refine ((hm_int.mono_set hsub).const_mul B).mono'
    ((hm_int.aestronglyMeasurable.mono_set hsub).mul hρ_asm)
    (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ ?_)
  have hs' := hsub hs
  rw [Real.norm_of_nonneg (mul_nonneg (hm₀ s hs') (hρ_bd s hs').1), mul_comm B (m s)]
  exact mul_le_mul_of_nonneg_left (hρ_bd s hs').2 (hm₀ s hs')

omit [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] in
private lemma integrableOn_singular_m_mul_rho {T t B : ℝ} (α : ℝ) (ht : t ∈ Icc (0 : ℝ) T)
    {m ρ φ : ℝ → ℝ} (hm₀ : ∀ s ∈ Icc (0 : ℝ) T, 0 ≤ m s)
    (hk_m : IntegrableOn (fun s ↦ (t - s) ^ (2 * α - 2) * m s) (Ioo 0 t))
    (hmρ_int : IntegrableOn (fun s ↦ m s * ρ (φ s)) (Ioo 0 t))
    (hρ_bd : ∀ s ∈ Icc (0 : ℝ) T, 0 ≤ ρ (φ s) ∧ ρ (φ s) ≤ B) :
    IntegrableOn (fun s ↦ (t - s) ^ (2 * α - 2) * (m s * ρ (φ s))) (Ioo 0 t) := by
  have hsub : Ioo (0 : ℝ) t ⊆ Icc (0 : ℝ) T :=
    Ioo_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
  refine (hk_m.const_mul B).mono'
    (((measurable_const.sub measurable_id).pow_const (2 * α - 2)).aestronglyMeasurable.mul
      hmρ_int.aestronglyMeasurable)
    (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ ?_)
  have hs' := hsub hs
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (sub_pos.mpr hs.2).le _)
    (mul_nonneg (hm₀ s hs') (hρ_bd s hs').1))]
  calc (t - s) ^ (2 * α - 2) * (m s * ρ (φ s))
      ≤ (t - s) ^ (2 * α - 2) * (m s * B) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hρ_bd s hs').2 (hm₀ s hs'))
        (Real.rpow_nonneg (sub_pos.mpr hs.2).le _)
    _ = B * ((t - s) ^ (2 * α - 2) * m s) := by ring

omit [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] in
private lemma tendsto_rho_m_integrals {T t B α : ℝ} (ht : t ∈ Icc (0 : ℝ) T)
    {m ρ : ℝ → ℝ} {φ : ℕ → ℝ → ℝ} {ψ : ℝ → ℝ}
    (hm₀ : ∀ s ∈ Icc (0 : ℝ) T, 0 ≤ m s) (hm_int : IntegrableOn m (Icc (0 : ℝ) T))
    (hk_m : IntegrableOn (fun s ↦ (t - s) ^ (2 * α - 2) * m s) (Ioo 0 t))
    (hρ_int : ∀ n, IntegrableOn (fun s ↦ m s * ρ (φ n s)) (Ioo 0 t))
    (hρ_bd : ∀ n s, s ∈ Icc (0 : ℝ) T → 0 ≤ ρ (φ n s) ∧ ρ (φ n s) ≤ B)
    (hlim : ∀ s ∈ Icc (0 : ℝ) T, Tendsto (fun n ↦ ρ (φ n s)) atTop (𝓝 (ρ (ψ s)))) :
    Tendsto (fun n ↦ ∫ s in Ioo 0 t, m s * ρ (φ n s)) atTop
      (𝓝 (∫ s in Ioo 0 t, m s * ρ (ψ s))) ∧
    Tendsto (fun n ↦ ∫ s in Ioo 0 t, (t - s) ^ (2 * α - 2) * (m s * ρ (φ n s))) atTop
      (𝓝 (∫ s in Ioo 0 t, (t - s) ^ (2 * α - 2) * (m s * ρ (ψ s)))) := by
  have hsub : Ioo (0 : ℝ) t ⊆ Icc (0 : ℝ) T :=
    Ioo_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
  refine ⟨?_, ?_⟩
  · refine tendsto_integral_of_dominated_convergence (fun s ↦ B * m s)
      (fun n ↦ (hρ_int n).aestronglyMeasurable) ((hm_int.mono_set hsub).const_mul B)
      (fun n ↦ ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ ?_)
      (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ (hlim s (hsub hs)).const_mul _)
    have hs' := hsub hs
    rw [Real.norm_of_nonneg (mul_nonneg (hm₀ s hs') (hρ_bd n s hs').1), mul_comm B (m s)]
    exact mul_le_mul_of_nonneg_left (hρ_bd n s hs').2 (hm₀ s hs')
  · refine tendsto_integral_of_dominated_convergence (fun s ↦ B * ((t - s) ^ (2 * α - 2) * m s))
      (fun n ↦ ((measurable_const.sub measurable_id).pow_const
        (2 * α - 2)).aestronglyMeasurable.mul (hρ_int n).aestronglyMeasurable)
      (hk_m.const_mul B) (fun n ↦ ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ ?_)
      (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦
        ((hlim s (hsub hs)).const_mul (m s)).const_mul ((t - s) ^ (2 * α - 2)))
    have hs' := hsub hs
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (sub_pos.mpr hs.2).le _)
      (mul_nonneg (hm₀ s hs') (hρ_bd n s hs').1))]
    calc (t - s) ^ (2 * α - 2) * (m s * ρ (φ n s))
        ≤ (t - s) ^ (2 * α - 2) * (m s * B) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hρ_bd n s hs').2 (hm₀ s hs'))
          (Real.rpow_nonneg (sub_pos.mpr hs.2).le _)
      _ = B * ((t - s) ^ (2 * α - 2) * m s) := by ring

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
private lemma integrableOn_drift_diff
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {T t : ℝ≥0} (ht : t ≤ T) {f : ℝ → H → H} {y₁ y₂ : ℝ≥0 → Ω → H} {dom : ℝ → ℝ}
    (hf₁ : IsStronglyProgressiveOn ℱ T (fun s ω ↦ f (s : ℝ) (y₁ s ω)))
    (hf₂ : IsStronglyProgressiveOn ℱ T (fun s ω ↦ f (s : ℝ) (y₂ s ω)))
    (hdom : IntegrableOn dom (Ioo (0 : ℝ) t))
    (hle : ∀ s ∈ Ioo (0 : ℝ) t,
      ∫ ω, ‖f s (y₁ s.toNNReal ω) - f s (y₂ s.toNNReal ω)‖ ^ 2 ∂P ≤ dom s) :
    IntegrableOn (fun s ↦ ∫ ω, ‖f s (y₁ s.toNNReal ω) - f s (y₂ s.toNNReal ω)‖ ^ 2 ∂P)
      (Ioo (0 : ℝ) t) := by
  have hsub : Ioo (0 : ℝ) t ⊆ Icc (0 : ℝ) T :=
    Ioo_subset_Icc_self.trans (Icc_subset_Icc_right (NNReal.coe_le_coe.mpr ht))
  refine hdom.mono' ?_ (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ by
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]; exact hle s hs)
  have hsp : IsStronglyProgressiveOn ℱ T
      (fun r ω ↦ ‖f (r : ℝ) (y₁ r ω) - f (r : ℝ) (y₂ r ω)‖ ^ 2) :=
    fun r hr ↦ (((hf₁ r hr).sub (hf₂ r hr)).norm).pow 2
  exact ((aestronglyMeasurable_integral_of_sp hsp).mono_set hsub).congr
    (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ by
      dsimp only; rw [Real.coe_toNNReal s (hsub hs).1])

omit [CompleteSpace H] in
private lemma integrableOn_singular_hs_diff
    {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {α : ℝ} {T t : ℝ≥0} (ht : t ≤ T) {σ : ℝ → H → (U →L[ℝ] H)} {y₁ y₂ : ℝ≥0 → Ω → H}
    {dom : ℝ → ℝ}
    (hσ₁ : IsStronglyProgressiveOn ℱ T (fun s ω ↦ σ (s : ℝ) (y₁ s ω)))
    (hσ₂ : IsStronglyProgressiveOn ℱ T (fun s ω ↦ σ (s : ℝ) (y₂ s ω)))
    (hdom : IntegrableOn (fun s ↦ ((t : ℝ) - s) ^ (2 * α - 2) * dom s) (Ioo (0 : ℝ) t))
    (hle : ∀ s ∈ Ioo (0 : ℝ) t,
      ∫ ω, (σ s (y₁ s.toNNReal ω) - σ s (y₂ s.toNNReal ω)).hilbertSchmidtNorm ^ 2 ∂P ≤ dom s) :
    IntegrableOn (fun s ↦ ((t : ℝ) - s) ^ (2 * α - 2) *
      ∫ ω, (σ s (y₁ s.toNNReal ω) - σ s (y₂ s.toNNReal ω)).hilbertSchmidtNorm ^ 2 ∂P)
      (Ioo (0 : ℝ) t) := by
  have hsub : Ioo (0 : ℝ) t ⊆ Icc (0 : ℝ) T :=
    Ioo_subset_Icc_self.trans (Icc_subset_Icc_right (NNReal.coe_le_coe.mpr ht))
  refine hdom.mono' ?_ (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ by
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (sub_pos.mpr hs.2).le _)
      (integral_nonneg fun _ ↦ sq_nonneg _))]
    exact mul_le_mul_of_nonneg_left (hle s hs) (Real.rpow_nonneg (sub_pos.mpr hs.2).le _))
  have hsp := isStronglyProgressiveOn_hilbertSchmidtNorm_sq (hσ₁.sub hσ₂)
  exact ((measurable_const.sub measurable_id).pow_const (2 * α - 2)).aestronglyMeasurable.mul
    (((aestronglyMeasurable_integral_of_sp hsp).mono_set hsub).congr
      (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ by
        dsimp only; rw [Real.coe_toNNReal s (hsub hs).1]))

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
private lemma integral_norm_add_sq_le_two_mul {P : Measure Ω} {A B : Ω → H}
    (hA : Integrable (fun ω ↦ ‖A ω‖ ^ 2) P) (hB : Integrable (fun ω ↦ ‖B ω‖ ^ 2) P)
    (hAB : Integrable (fun ω ↦ ‖A ω + B ω‖ ^ 2) P) :
    ∫ ω, ‖A ω + B ω‖ ^ 2 ∂P ≤ 2 * ∫ ω, ‖A ω‖ ^ 2 ∂P + 2 * ∫ ω, ‖B ω‖ ^ 2 ∂P := by
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hA.const_mul 2) (hB.const_mul 2)]
  refine integral_mono hAB ((hA.const_mul 2).add (hB.const_mul 2)) fun ω ↦ ?_
  have h1 : ‖A ω + B ω‖ ^ 2 ≤ (‖A ω‖ + ‖B ω‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (A ω) (B ω)) 2
  dsimp only [Pi.add_apply]; nlinarith [sq_nonneg (‖A ω‖ - ‖B ω‖)]

omit [CompleteSpace H] in
private lemma moment_diff_split {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [CompleteSpace U] {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T t : ℝ≥0} (ht : t ≤ T)
    {f : ℝ → H → H} {σ : ℝ → H → (U →L[ℝ] H)} {m ρ : ℝ → ℝ}
    (hdiff : IsMomentDiffBoundOn P T f σ (fun s u ↦ m s * ρ u))
    {y₁ y₂ : ℝ≥0 → Ω → H} (hy₁ : IsL2ProgressiveOn ℱ P T y₁) (hy₂ : IsL2ProgressiveOn ℱ P T y₂)
    {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) t) :
    (∫ ω, ‖f s (y₁ s.toNNReal ω) - f s (y₂ s.toNNReal ω)‖ ^ 2 ∂P) ≤
      m s * ρ (∫ ω, ‖y₁ s.toNNReal ω - y₂ s.toNNReal ω‖ ^ 2 ∂P) ∧
    (∫ ω, (σ s (y₁ s.toNNReal ω) - σ s (y₂ s.toNNReal ω)).hilbertSchmidtNorm ^ 2 ∂P) ≤
      m s * ρ (∫ ω, ‖y₁ s.toNNReal ω - y₂ s.toNNReal ω‖ ^ 2 ∂P) := by
  have hs' := (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right (NNReal.coe_le_coe.mpr ht))) hs
  have hsn : s.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr hs'.2
  have hd_s := (isMomentDiffBoundOn_iff.mp hdiff s hs' (y₁ s.toNNReal) (y₂ s.toNNReal)
    ((isL2ProgressiveOn_iff.mp hy₁).2.1 s.toNNReal hsn)
    ((isL2ProgressiveOn_iff.mp hy₂).2.1 s.toNNReal hsn)).2.2
  exact ⟨(le_add_of_nonneg_right (integral_nonneg fun _ ↦ sq_nonneg _)).trans hd_s,
    (le_add_of_nonneg_left (integral_nonneg fun _ ↦ sq_nonneg _)).trans hd_s⟩

/-- Every cylindrical Picard iterate equals $y_0$ almost surely at $t = 0$. -/
theorem picardIterCyl_zero_ae
    {U κ : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [TopologicalSpace.SeparableSpace U]
    {ℱ : Filtration ℝ≥0 mΩ} {W : κ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsNormalCylindricalBrownian ℱ W P) (e : HilbertBasis κ ℝ U)
    {α : ℝ} (hα : 1 / 2 < α) {T : ℝ≥0} {a b : ℝ}
    {y₀ : Ω → H} (hy₀_meas : StronglyMeasurable[ℱ 0] y₀) (hy₀_mem : MemLp y₀ 2 P)
    {f : ℝ → H → H} {σ : ℝ → H → (U →L[ℝ] H)} {L : ℝ → ℝ → ℝ}
    (hcara : IsCaratheodoryPairOn T f σ)
    (hgrowth : IsMomentGrowthBoundOn P T f σ L)
    (hL_bd : ∀ t ∈ Icc (0 : ℝ) T, ∀ u ≥ 0, 0 ≤ L t u ∧ L t u ≤ a + b * u)
    (n : ℕ) :
    picardIterCyl hW e hα hy₀_meas hy₀_mem hcara hgrowth hL_bd n 0 =ᵐ[P] y₀ := by
  cases n with
  | zero => rw [picardIterCyl_zero]
  | succ n =>
    have hstep := picardStateSeqCyl_succ_ae hW e hα hy₀_meas hy₀_mem hcara hgrowth hL_bd n
      (t := 0) zero_le
    obtain ⟨hw_int, hw_eq⟩ :=
      (picardStateSeqCyl hW e hα hy₀_meas hy₀_mem hcara hgrowth hL_bd n).noiseModEnergy 0 zero_le
    simp only [NNReal.coe_zero, Ioo_self, setIntegral_empty, mul_zero] at hw_eq
    have hw0 :
        (picardStateSeqCyl hW e hα hy₀_meas hy₀_mem hcara hgrowth hL_bd n).wiener 0 0 =ᵐ[P] 0 := by
      filter_upwards [(integral_eq_zero_iff_of_nonneg_ae
        (Eventually.of_forall fun _ ↦ sq_nonneg _) hw_int).mp hw_eq] with ω hω
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hω)
    filter_upwards [hstep, hw0] with ω h1 h2
    rw [picardIterCyl_def, h1, h2, driftVolterra_zero]; simp

/-- Every Picard iterate equals $y_0$ almost surely at $t = 0$. -/
theorem picardIter_zero_ae
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsNormalScalarBrownian ℱ W P)
    {α : ℝ} (hα : 1 / 2 < α) {T : ℝ≥0} {a b : ℝ}
    {y₀ : Ω → H} (hy₀_meas : StronglyMeasurable[ℱ 0] y₀) (hy₀_mem : MemLp y₀ 2 P)
    {f σ : ℝ → H → H} {L : ℝ → ℝ → ℝ}
    (hcara : IsScalarCaratheodoryPairOn T f σ)
    (hgrowth : IsScalarMomentGrowthBoundOn P T f σ L)
    (hL_bd : ∀ t ∈ Icc (0 : ℝ) T, ∀ u ≥ 0, 0 ≤ L t u ∧ L t u ≤ a + b * u)
    (n : ℕ) :
    picardIter hW hα hy₀_meas hy₀_mem hcara hgrowth hL_bd n 0 =ᵐ[P] y₀ := by
  simpa only [picardIter_eq_cyl] using
    picardIterCyl_zero_ae (isNormalScalarBrownian_iff.mp hW) unitHilbertBasis hα
      hy₀_meas hy₀_mem (isCaratheodoryPairOn_scalarNoiseOp hcara)
      (isMomentGrowthBoundOn_scalarNoiseOp hgrowth) hL_bd n

/-- One-step $L^2(\Omega, H)$ difference bound between cylindrical Picard iterates $y_{n+1}(t)$
and $y_{k+1}(t)$ in terms of an admissible Osgood modulus $(m, \rho)$. -/
theorem picardIterCyl_succ_diff_le
    {U κ : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [TopologicalSpace.SeparableSpace U]
    {ℱ : Filtration ℝ≥0 mΩ} {W : κ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsNormalCylindricalBrownian ℱ W P) (e : HilbertBasis κ ℝ U)
    {α : ℝ} (hα : 1 / 2 < α) {T : ℝ≥0} {a b : ℝ}
    {y₀ : Ω → H} (hy₀_meas : StronglyMeasurable[ℱ 0] y₀) (hy₀_mem : MemLp y₀ 2 P)
    {f : ℝ → H → H} {σ : ℝ → H → (U →L[ℝ] H)} {L : ℝ → ℝ → ℝ}
    (hcara : IsCaratheodoryPairOn T f σ)
    (hgrowth : IsMomentGrowthBoundOn P T f σ L)
    (hL_bd : ∀ t ∈ Icc (0 : ℝ) T, ∀ u ≥ 0, 0 ≤ L t u ∧ L t u ≤ a + b * u)
    {m ρ : ℝ → ℝ}
    (hdiff : IsMomentDiffBoundOn P T f σ (fun s u ↦ m s * ρ u))
    (hadm : IsAdmissibleVolterraModulus α T m ρ)
    (n k : ℕ) {t : ℝ≥0} (ht : t ≤ T) :
    ∫ ω, ‖picardIterCyl hW e hα hy₀_meas hy₀_mem hcara hgrowth hL_bd (n + 1) t ω -
      picardIterCyl hW e hα hy₀_meas hy₀_mem hcara hgrowth hL_bd (k + 1) t ω‖ ^ 2 ∂P ≤
      (2 * volterraKernelConst α T) *
        (∫ s in Ioo (0 : ℝ) t, m s *
          ρ (∫ ω, ‖picardIterCyl hW e hα hy₀_meas hy₀_mem hcara hgrowth hL_bd n s.toNNReal ω -
            picardIterCyl hW e hα hy₀_meas hy₀_mem hcara hgrowth hL_bd k s.toNNReal ω‖ ^ 2 ∂P)) +
      (2 * (Real.Gamma α ^ 2)⁻¹) *
        (∫ s in Ioo (0 : ℝ) t, ((t : ℝ) - s) ^ (2 * α - 2) * (m s *
          ρ (∫ ω, ‖picardIterCyl hW e hα hy₀_meas hy₀_mem hcara hgrowth hL_bd n s.toNNReal ω -
            picardIterCyl hW e hα hy₀_meas hy₀_mem
              hcara hgrowth hL_bd k s.toNNReal ω‖ ^ 2 ∂P))) := by
  let _ : IsProbabilityMeasure P := hW.isProbabilityMeasure
  let st := picardStateSeqCyl hW e hα hy₀_meas hy₀_mem hcara hgrowth hL_bd
  obtain ⟨hm₀, hm_int, hρ_cont, hρ_mono, _, hρ0, _, _, _⟩ :=
    isAdmissibleVolterraModulus_iff.mp hadm
  have hstep_n := picardStateSeqCyl_succ_ae hW e hα hy₀_meas hy₀_mem hcara hgrowth hL_bd n ht
  have hstep_k := picardStateSeqCyl_succ_ae hW e hα hy₀_meas hy₀_mem hcara hgrowth hL_bd k ht
  obtain ⟨_, _, hf_n_prog, hσ_n_prog, _, _, _⟩ :=
    caratheodory_comp_moment_props_cylindrical hcara hgrowth hL_bd (st n).prog
  obtain ⟨_, _, hf_k_prog, hσ_k_prog, _, _, _⟩ :=
    caratheodory_comp_moment_props_cylindrical hcara hgrowth hL_bd (st k).prog
  obtain ⟨hd_int, hd_le⟩ :=
    driftVolterra_sub_norm_sq_le_cylindrical hα hcara hgrowth hL_bd (st n).prog (st k).prog t ht
  obtain ⟨hn_int, hn_eq⟩ := noiseVolterra_sub_norm_sq_le_cylindrical hW e hcara
    (st n).prog (st k).prog (st n).isWiener (st k).isWiener t ht
  have hae_diff : (fun ω ↦ ‖(st (n + 1)).proc t ω - (st (k + 1)).proc t ω‖ ^ 2) =ᵐ[P]
      fun ω ↦ ‖(driftVolterra α f (st n).proc t ω - driftVolterra α f (st k).proc t ω) +
        ((st n).wiener t t ω - (st k).wiener t t ω)‖ ^ 2 := by
    filter_upwards [hstep_n, hstep_k] with ω hn hk; rw [hn, hk]; congr 1; dsimp only [st]; abel_nf
  have h2_split : ∫ ω, ‖(st (n + 1)).proc t ω - (st (k + 1)).proc t ω‖ ^ 2 ∂P ≤
      2 * (∫ ω, ‖driftVolterra α f (st n).proc t ω - driftVolterra α f (st k).proc t ω‖ ^ 2 ∂P) +
      2 * (∫ ω, ‖(st n).wiener t t ω - (st k).wiener t t ω‖ ^ 2 ∂P) := by
    rw [integral_congr_ae hae_diff]
    exact integral_norm_add_sq_le_two_mul hd_int hn_int
      (((((isL2ProgressiveOn_iff.mp (st (n + 1)).prog).2.1 t ht).sub
        ((isL2ProgressiveOn_iff.mp (st (k + 1)).prog).2.1 t ht)).norm.integrable_sq).congr
          hae_diff)
  let d : ℝ → ℝ := fun s ↦
    ∫ ω, ‖(st n).proc s.toNNReal ω - (st k).proc s.toNNReal ω‖ ^ 2 ∂P
  have hd_cont : ContinuousOn d (Icc (0 : ℝ) T) :=
    (isL2ProgressiveOn_sub (st n).prog (st k).prog).continuousOn_integral_norm_sq
  have hd_nn (s : ℝ) : 0 ≤ d s := integral_nonneg fun _ ↦ sq_nonneg _
  have hρd_cont : ContinuousOn (fun s ↦ ρ (d s)) (Icc (0 : ℝ) T) :=
    hρ_cont.comp hd_cont fun s _ ↦ hd_nn s
  obtain ⟨B_ρ, hBρ⟩ := isCompact_Icc.exists_bound_of_continuousOn hρd_cont
  have hBρ_bd (s : ℝ) (hs : s ∈ Icc (0 : ℝ) T) : 0 ≤ ρ (d s) ∧ ρ (d s) ≤ B_ρ := by
    have h0 : 0 ≤ ρ (d s) := by rw [← hρ0]; exact hρ_mono le_rfl (hd_nn s) (hd_nn s)
    have hb := hBρ s hs; rw [Real.norm_of_nonneg h0] at hb; exact ⟨h0, hb⟩
  have hsub : Ioo (0 : ℝ) t ⊆ Icc (0 : ℝ) T :=
    Ioo_subset_Icc_self.trans (Icc_subset_Icc_right (NNReal.coe_le_coe.mpr ht))
  have ht_cc : (t : ℝ) ∈ Icc (0 : ℝ) T := ⟨t.coe_nonneg, NNReal.coe_le_coe.mpr ht⟩
  have hmρ_int : IntegrableOn (fun s ↦ m s * ρ (d s)) (Ioo (0 : ℝ) t) :=
    integrableOn_m_mul_rho ht_cc hm₀ hm_int
      ((hρd_cont.mono hsub).aestronglyMeasurable measurableSet_Ioo) hBρ_bd
  have hpt_diff (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) t) :=
    moment_diff_split ht hdiff (st n).prog (st k).prog hs
  have hf_diff_int :=
    integrableOn_drift_diff ht hf_n_prog hf_k_prog hmρ_int fun s hs ↦ (hpt_diff s hs).1
  have hadm' : IsAdmissibleVolterraModulus α (T : ℝ).toNNReal m ρ := by rwa [Real.toNNReal_coe]
  have hk_m := integrableOn_singular_mul_of_admissible hα ht_cc hadm'
  have hk_mρ_int := integrableOn_singular_m_mul_rho α ht_cc hm₀ hk_m hmρ_int hBρ_bd
  have hk_σ_int := integrableOn_singular_hs_diff (α := α) ht hσ_n_prog hσ_k_prog hk_mρ_int
    fun s hs ↦ (hpt_diff s hs).2
  have h1_le : ∫ ω, ‖driftVolterra α f (st n).proc t ω - driftVolterra α f (st k).proc t ω‖ ^ 2 ∂P ≤
      volterraKernelConst α T * ∫ s in Ioo (0 : ℝ) t, m s * ρ (d s) :=
    hd_le.trans (mul_le_mul_of_nonneg_left
      (setIntegral_mono_on hf_diff_int hmρ_int measurableSet_Ioo fun s hs ↦ (hpt_diff s hs).1)
      (volterraKernelConst_nonneg hα T.coe_nonneg))
  have h2_le : ∫ ω, ‖(st n).wiener t t ω - (st k).wiener t t ω‖ ^ 2 ∂P ≤
      (Real.Gamma α ^ 2)⁻¹ *
        ∫ s in Ioo (0 : ℝ) t, ((t : ℝ) - s) ^ (2 * α - 2) * (m s * ρ (d s)) := by
    rw [hn_eq]
    exact mul_le_mul_of_nonneg_left (setIntegral_mono_on hk_σ_int hk_mρ_int measurableSet_Ioo
      fun s hs ↦ mul_le_mul_of_nonneg_left (hpt_diff s hs).2
        (Real.rpow_nonneg (sub_pos.mpr hs.2).le _)) (by positivity)
  calc ∫ ω, ‖picardIterCyl hW e hα hy₀_meas hy₀_mem hcara hgrowth hL_bd (n + 1) t ω -
        picardIterCyl hW e hα hy₀_meas hy₀_mem hcara hgrowth hL_bd (k + 1) t ω‖ ^ 2 ∂P
      ≤ 2 * (∫ ω, ‖driftVolterra α f (st n).proc t ω - driftVolterra α f (st k).proc t ω‖ ^ 2 ∂P) +
          2 * (∫ ω, ‖(st n).wiener t t ω - (st k).wiener t t ω‖ ^ 2 ∂P) := by
            rw [picardIterCyl_def, picardIterCyl_def]; exact h2_split
    _ ≤ 2 * (volterraKernelConst α T * ∫ s in Ioo (0 : ℝ) t, m s * ρ (d s)) +
          2 * ((Real.Gamma α ^ 2)⁻¹ *
            ∫ s in Ioo (0 : ℝ) t, ((t : ℝ) - s) ^ (2 * α - 2) * (m s * ρ (d s))) := by gcongr
    _ = _ := by dsimp only [st, d]; simp only [picardIterCyl_def]; ring

/-- One-step $L^2(\Omega, H)$ difference bound between Picard iterates $y_{n+1}(t)$ and
$y_{k+1}(t)$ in terms of the admissible Osgood modulus $(m, \rho)$. -/
theorem picardIter_succ_diff_le
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsNormalScalarBrownian ℱ W P)
    {α : ℝ} (hα : 1 / 2 < α) {T : ℝ≥0} {a b : ℝ}
    {y₀ : Ω → H} (hy₀_meas : StronglyMeasurable[ℱ 0] y₀) (hy₀_mem : MemLp y₀ 2 P)
    {f σ : ℝ → H → H} {L : ℝ → ℝ → ℝ}
    (hcara : IsScalarCaratheodoryPairOn T f σ)
    (hgrowth : IsScalarMomentGrowthBoundOn P T f σ L)
    (hL_bd : ∀ t ∈ Icc (0 : ℝ) T, ∀ u ≥ 0, 0 ≤ L t u ∧ L t u ≤ a + b * u)
    {m ρ : ℝ → ℝ}
    (hdiff : IsScalarMomentDiffBoundOn P T f σ (fun s u ↦ m s * ρ u))
    (hadm : IsAdmissibleVolterraModulus α T m ρ)
    (n k : ℕ) {t : ℝ≥0} (ht : t ≤ T) :
    ∫ ω, ‖picardIter hW hα hy₀_meas hy₀_mem hcara hgrowth hL_bd (n + 1) t ω -
      picardIter hW hα hy₀_meas hy₀_mem hcara hgrowth hL_bd (k + 1) t ω‖ ^ 2 ∂P ≤
      (2 * volterraKernelConst α T) *
        (∫ s in Ioo (0 : ℝ) t, m s *
          ρ (∫ ω, ‖picardIter hW hα hy₀_meas hy₀_mem hcara hgrowth hL_bd n s.toNNReal ω -
            picardIter hW hα hy₀_meas hy₀_mem hcara hgrowth hL_bd k s.toNNReal ω‖ ^ 2 ∂P)) +
      (2 * (Real.Gamma α ^ 2)⁻¹) *
        (∫ s in Ioo (0 : ℝ) t, ((t : ℝ) - s) ^ (2 * α - 2) * (m s *
          ρ (∫ ω, ‖picardIter hW hα hy₀_meas hy₀_mem hcara hgrowth hL_bd n s.toNNReal ω -
            picardIter hW hα hy₀_meas hy₀_mem hcara hgrowth hL_bd k s.toNNReal ω‖ ^ 2 ∂P))) := by
  simpa only [picardIter_eq_cyl] using
    picardIterCyl_succ_diff_le (isNormalScalarBrownian_iff.mp hW) unitHilbertBasis hα
      hy₀_meas hy₀_mem (isCaratheodoryPairOn_scalarNoiseOp hcara)
      (isMomentGrowthBoundOn_scalarNoiseOp hgrowth) hL_bd
      (isMomentDiffBoundOn_scalarNoiseOp hdiff) hadm n k ht

/-- **Lemma 3.4 (`arXiv:1611.07618v1`, Section 3, cylindrical)**: the cylindrical Picard
successive approximations $\{y_n\}_{n \ge 0}$ form a uniform $L^2(\Omega, H)$-Cauchy sequence
on $[0, T]$. -/
theorem picardIterCyl_cauchySeq_L2
    {U κ : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [TopologicalSpace.SeparableSpace U]
    {ℱ : Filtration ℝ≥0 mΩ} {W : κ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsNormalCylindricalBrownian ℱ W P) (e : HilbertBasis κ ℝ U)
    {α : ℝ} (hα : 1 / 2 < α) {T : ℝ≥0} {a b : ℝ}
    {y₀ : Ω → H} (hy₀_meas : StronglyMeasurable[ℱ 0] y₀) (hy₀_mem : MemLp y₀ 2 P)
    {f : ℝ → H → H} {σ : ℝ → H → (U →L[ℝ] H)} {L : ℝ → ℝ → ℝ}
    (hcara : IsCaratheodoryPairOn T f σ)
    (hgrowth : IsMomentGrowthBoundOn P T f σ L)
    (hL_bd : ∀ t ∈ Icc (0 : ℝ) T, ∀ u ≥ 0, 0 ≤ L t u ∧ L t u ≤ a + b * u)
    {m ρ : ℝ → ℝ}
    (hdiff : IsMomentDiffBoundOn P T f σ (fun s u ↦ m s * ρ u))
    (hadm : IsAdmissibleVolterraModulus α T m ρ) :
    ∀ ε > 0, ∃ N : ℕ, ∀ m_idx ≥ N, ∀ n_idx ≥ N, ∀ t ≤ T,
      ∫ ω, ‖picardIterCyl hW e hα hy₀_meas hy₀_mem hcara hgrowth hL_bd m_idx t ω -
        picardIterCyl hW e hα hy₀_meas hy₀_mem hcara hgrowth hL_bd n_idx t ω‖ ^ 2 ∂P < ε := by
  let _ : IsProbabilityMeasure P := hW.isProbabilityMeasure
  let y := picardIterCyl hW e hα hy₀_meas hy₀_mem hcara hgrowth hL_bd
  have hy_prog := picardIterCyl_isL2ProgressiveOn hW e hα hy₀_meas hy₀_mem hcara hgrowth hL_bd
  have hy_prog' (j : ℕ) := isL2ProgressiveOn_iff.mp (hy_prog j)
  obtain ⟨C, hC_nn, hC_bd⟩ :=
    picardIterCyl_L2_bounded hW e hα hy₀_meas hy₀_mem hcara hgrowth hL_bd
  obtain ⟨K_eq, hK_pos, hK_eq⟩ :=
    picardIterCyl_l2_equicontinuous hW e hα hy₀_meas hy₀_mem hcara hgrowth hL_bd
  obtain ⟨hm₀, hm_int, hρ_cont, hρ_mono, _, hρ0, _, _, _⟩ :=
    isAdmissibleVolterraModulus_iff.mp hadm
  let d : ℕ → ℕ → ℝ → ℝ := fun n k t ↦ ∫ ω, ‖y n t.toNNReal ω - y k t.toNNReal ω‖ ^ 2 ∂P
  have hd_nn (n k : ℕ) (t : ℝ) : 0 ≤ d n k t := integral_nonneg fun _ ↦ sq_nonneg _
  have hd_le_4C (n k : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) : d n k t ≤ 4 * C := by
    have htn : t.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr ht.2
    have htri := integral_norm_sub_sq_tri_le ((hy_prog' n).2.1 t.toNNReal htn)
      (MemLp.zero (p := 2) (μ := P)) ((hy_prog' k).2.1 t.toNNReal htn)
    simp only [Pi.zero_apply, sub_zero, zero_sub, norm_neg] at htri
    linarith [hC_bd n t.toNNReal htn, hC_bd k t.toNNReal htn]
  let D_ker : ℝ → ℝ → ℝ := fun t₁ t₂ ↦
    ∫ s in Ioo (0 : ℝ) T, (volterraKernel α t₁ s - volterraKernel α t₂ s) ^ 2
  have hD_sym (t₁ t₂ : ℝ) : D_ker t₂ t₁ = D_ker t₁ t₂ :=
    setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by ring
  let ω_mod : ℝ → ℝ → ℝ := fun t₁ t₂ ↦
    Real.sqrt (4 * K_eq * D_ker t₁ t₂) * (Real.sqrt (4 * K_eq * D_ker t₁ t₂) + 4 * Real.sqrt C)
  have hω_sym (t₁ t₂ : ℝ) : ω_mod t₂ t₁ = ω_mod t₁ t₂ := by dsimp only [ω_mod]; rw [hD_sym t₁ t₂]
  have hd_equi (n k : ℕ) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc (0 : ℝ) T) (ht₂ : t₂ ∈ Icc (0 : ℝ) T) :
      |d (n + 1) (k + 1) t₁ - d (n + 1) (k + 1) t₂| ≤ ω_mod t₁ t₂ := by
    have ht₁_nn : t₁.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr ht₁.2
    have ht₂_nn : t₂.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr ht₂.2
    have hf : MemLp (fun ω ↦ y (n + 1) t₁.toNNReal ω - y (k + 1) t₁.toNNReal ω) 2 P :=
      ((hy_prog' (n + 1)).2.1 t₁.toNNReal ht₁_nn).sub ((hy_prog' (k + 1)).2.1 t₁.toNNReal ht₁_nn)
    have hg : MemLp (fun ω ↦ y (n + 1) t₂.toNNReal ω - y (k + 1) t₂.toNNReal ω) 2 P :=
      ((hy_prog' (n + 1)).2.1 t₂.toNNReal ht₂_nn).sub ((hy_prog' (k + 1)).2.1 t₂.toNNReal ht₂_nn)
    have hcs := integral_sq_sub_integral_sq_le hf hg
    have hfg_le : ∫ ω, ‖(y (n + 1) t₁.toNNReal ω - y (k + 1) t₁.toNNReal ω) -
        (y (n + 1) t₂.toNNReal ω - y (k + 1) t₂.toNNReal ω)‖ ^ 2 ∂P ≤
        4 * K_eq * D_ker t₁ t₂ := by
      have heq_fn : (fun ω ↦ ‖(y (n + 1) t₁.toNNReal ω - y (k + 1) t₁.toNNReal ω) -
          (y (n + 1) t₂.toNNReal ω - y (k + 1) t₂.toNNReal ω)‖ ^ 2) =
          fun ω ↦ ‖(y (n + 1) t₁.toNNReal ω - y (n + 1) t₂.toNNReal ω) -
            (y (k + 1) t₁.toNNReal ω - y (k + 1) t₂.toNNReal ω)‖ ^ 2 := by
        ext ω; congr 1; abel_nf
      rw [heq_fn]
      have htri := integral_norm_sub_sq_tri_le
        (((hy_prog' (n + 1)).2.1 t₁.toNNReal ht₁_nn).sub
          ((hy_prog' (n + 1)).2.1 t₂.toNNReal ht₂_nn))
        (MemLp.zero (p := 2) (μ := P))
        (((hy_prog' (k + 1)).2.1 t₁.toNNReal ht₁_nn).sub
          ((hy_prog' (k + 1)).2.1 t₂.toNNReal ht₂_nn))
      simp only [Pi.zero_apply, Pi.sub_apply, sub_zero, zero_sub, norm_neg] at htri
      have hn1 := hK_eq n t₁.toNNReal ht₁_nn t₂.toNNReal ht₂_nn
      have hk1 := hK_eq k t₁.toNNReal ht₁_nn t₂.toNNReal ht₂_nn
      rw [Real.coe_toNNReal t₁ ht₁.1, Real.coe_toNNReal t₂ ht₂.1] at hn1 hk1
      dsimp only [y, D_ker] at hn1 hk1 ⊢; simp only [mul_assoc] at hn1 hk1 ⊢; linarith
    have hsq1 := Real.sqrt_le_sqrt hfg_le
    have hsq2 : 2 * Real.sqrt (d (n + 1) (k + 1) t₂) ≤ 4 * Real.sqrt C := by
      have h4 : Real.sqrt (4 * C) = 2 * Real.sqrt C := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_mul (by positivity),
          Real.sqrt_sq (by norm_num)]
      linarith [Real.sqrt_le_sqrt (hd_le_4C (n + 1) (k + 1) ht₂)]
    exact hcs.trans (mul_le_mul hsq1 (by linarith) (by positivity) (Real.sqrt_nonneg _))
  have hω_unif : ∀ η > 0, ∃ δ > 0, ∀ t₁ ∈ Icc (0 : ℝ) T, ∀ t₂ ∈ Icc (0 : ℝ) T,
      |t₁ - t₂| < δ → ω_mod t₁ t₂ < η := by
    intro η hη
    let r : ℝ := min 1 (η / (2 * (4 * Real.sqrt C + 1)))
    have hr_pos : 0 < r := lt_min zero_lt_one (div_pos hη (by positivity))
    obtain ⟨δ, hδ, hker_δ⟩ := tendsto_kernel_diff_sq_integral hα T.coe_nonneg
      (r ^ 2 / (4 * K_eq)) (by positivity)
    refine ⟨δ, hδ, fun t₁ ht₁ t₂ ht₂ hdist ↦ ?_⟩
    have hD_lt : 4 * K_eq * D_ker t₁ t₂ < r ^ 2 := by
      have h := hker_δ t₁ ht₁ t₂ ht₂ hdist
      calc 4 * K_eq * D_ker t₁ t₂ < 4 * K_eq * (r ^ 2 / (4 * K_eq)) :=
            mul_lt_mul_of_pos_left h (by positivity)
        _ = r ^ 2 := by field_simp [hK_pos.ne']
    have hsqrt_le : Real.sqrt (4 * K_eq * D_ker t₁ t₂) ≤ r :=
      (Real.sqrt_le_sqrt hD_lt.le).trans_eq (Real.sqrt_sq hr_pos.le)
    calc ω_mod t₁ t₂ ≤ r * (r + 4 * Real.sqrt C) :=
          mul_le_mul hsqrt_le (add_le_add_left hsqrt_le _) (by positivity) hr_pos.le
      _ ≤ r * (4 * Real.sqrt C + 1) :=
          mul_le_mul_of_nonneg_left
            (by linarith [min_le_left (1 : ℝ) (η / (2 * (4 * Real.sqrt C + 1)))]) hr_pos.le
      _ ≤ (η / (2 * (4 * Real.sqrt C + 1))) * (4 * Real.sqrt C + 1) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = η / 2 := by field_simp [show (4 * Real.sqrt C + 1 : ℝ) ≠ 0 by positivity]
      _ < η := half_lt_self hη
  let ρ_seq : ℕ → ℝ → ℝ := fun n t ↦ ⨆ p : ℕ × ℕ, d (n + p.1) (n + p.2) t
  have hρ_bdd (n : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
      BddAbove (range fun p : ℕ × ℕ ↦ d (n + p.1) (n + p.2) t) :=
    ⟨4 * C, mem_upperBounds.mpr fun _ ⟨p, hp⟩ ↦ hp ▸ hd_le_4C _ _ ht⟩
  have hρ_nn (n : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) : 0 ≤ ρ_seq n t :=
    (hd_nn (n + 0) (n + 0) t).trans (le_ciSup (hρ_bdd n ht) (0, 0))
  have hρ_le_4C (n : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) : ρ_seq n t ≤ 4 * C :=
    ciSup_le fun p ↦ hd_le_4C _ _ ht
  have hρ_anti {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) : Antitone (fun n ↦ ρ_seq n t) :=
    antitone_nat_of_succ_le fun n ↦ ciSup_le fun p ↦ by
      have heq : d (n + 1 + p.1) (n + 1 + p.2) t = d (n + (p.1 + 1)) (n + (p.2 + 1)) t := by ring_nf
      rw [heq]; exact le_ciSup (hρ_bdd n ht) (p.1 + 1, p.2 + 1)
  let z : ℝ → ℝ := fun t ↦ ⨅ n : ℕ, ρ_seq n t
  have hz_tendsto {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
      Tendsto (fun n ↦ ρ_seq n t) atTop (𝓝 (z t)) :=
    tendsto_atTop_ciInf (hρ_anti ht)
      ⟨0, mem_lowerBounds.mpr fun _ ⟨n, hn⟩ ↦ hn ▸ hρ_nn n ht⟩
  have hz_nn {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) : 0 ≤ z t :=
    ge_of_tendsto' (hz_tendsto ht) fun n ↦ hρ_nn n ht
  have hρ_succ_equi (n : ℕ) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc (0 : ℝ) T) (ht₂ : t₂ ∈ Icc (0 : ℝ) T) :
      |ρ_seq (n + 1) t₁ - ρ_seq (n + 1) t₂| ≤ ω_mod t₁ t₂ := by
    have h12 : ρ_seq (n + 1) t₁ ≤ ρ_seq (n + 1) t₂ + ω_mod t₁ t₂ := ciSup_le fun p ↦ by
      have h1 : d (n + 1 + p.1) (n + 1 + p.2) t₁ ≤
          d (n + 1 + p.1) (n + 1 + p.2) t₂ + ω_mod t₁ t₂ := by
        rw [show n + 1 + p.1 = (n + p.1) + 1 by ring, show n + 1 + p.2 = (n + p.2) + 1 by ring]
        linarith [(abs_le.mp (hd_equi (n + p.1) (n + p.2) ht₁ ht₂)).2]
      exact h1.trans (add_le_add_left (le_ciSup (hρ_bdd (n + 1) ht₂) p) _)
    have h21 : ρ_seq (n + 1) t₂ ≤ ρ_seq (n + 1) t₁ + ω_mod t₁ t₂ := by
      rw [← hω_sym]
      exact ciSup_le fun p ↦ by
        have h1 : d (n + 1 + p.1) (n + 1 + p.2) t₂ ≤
            d (n + 1 + p.1) (n + 1 + p.2) t₁ + ω_mod t₂ t₁ := by
          rw [show n + 1 + p.1 = (n + p.1) + 1 by ring, show n + 1 + p.2 = (n + p.2) + 1 by ring]
          linarith [(abs_le.mp (hd_equi (n + p.1) (n + p.2) ht₂ ht₁)).2]
        exact h1.trans (add_le_add_left (le_ciSup (hρ_bdd (n + 1) ht₁) p) _)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hz_cont : ContinuousOn z (Icc (0 : ℝ) T) := by
    rw [Metric.continuousOn_iff]
    intro t₁ ht₁ η hη; obtain ⟨δ, hδ, hω_δ⟩ := hω_unif η hη
    refine ⟨δ, hδ, fun t₂ ht₂ hdist ↦ ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    have ht_diff :
        Tendsto (fun n ↦ |ρ_seq (n + 1) t₁ - ρ_seq (n + 1) t₂|) atTop (𝓝 |z t₁ - z t₂|) :=
      (((hz_tendsto ht₁).comp (tendsto_add_atTop_nat 1)).sub
        ((hz_tendsto ht₂).comp (tendsto_add_atTop_nat 1))).abs
    have hle : |z t₂ - z t₁| ≤ ω_mod t₁ t₂ := by
      rw [abs_sub_comm]; exact le_of_tendsto' ht_diff fun n ↦ hρ_succ_equi n ht₁ ht₂
    rw [abs_sub_comm] at hdist; exact hle.trans_lt (hω_δ t₁ ht₁ t₂ ht₂ hdist)
  let ρ_ext : ℝ → ℝ := fun u ↦ ρ (max u 0)
  have hρ_ext_cont : Continuous ρ_ext :=
    hρ_cont.comp_continuous (continuous_id.max continuous_const) fun _ ↦ le_max_right _ _
  have hρ_ext_eq {u : ℝ} (hu : 0 ≤ u) : ρ_ext u = ρ u := by dsimp only [ρ_ext]; rw [max_eq_left hu]
  have hρ_seq_asm (n : ℕ) : AEStronglyMeasurable (ρ_seq n) (volume.restrict (Icc (0 : ℝ) T)) :=
    (AEMeasurable.iSup fun p : ℕ × ℕ ↦
      ((isL2ProgressiveOn_sub (hy_prog (n + p.1))
        (hy_prog (n + p.2))).continuousOn_integral_norm_sq.aestronglyMeasurable
        measurableSet_Icc).aemeasurable).aestronglyMeasurable
  let C₁ : ℝ := 2 * volterraKernelConst α T
  let C₂ : ℝ := 2 * (Real.Gamma α ^ 2)⁻¹
  have hC₁_nn : 0 ≤ C₁ := mul_nonneg (by norm_num) (volterraKernelConst_nonneg hα T.coe_nonneg)
  have hC₂_nn : 0 ≤ C₂ := by dsimp only [C₂]; positivity
  have hz_volterra : ∀ t ∈ Icc (0 : ℝ) T,
      z t ≤ (C₁ * ∫ s in Ioo 0 t, m s * ρ (z s)) +
        (C₂ * ∫ s in Ioo 0 t, (t - s) ^ (2 * α - 2) * (m s * ρ (z s))) := by
    intro t ht
    have hsub : Ioo (0 : ℝ) t ⊆ Icc (0 : ℝ) T :=
      Ioo_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
    have htn : t.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr ht.2
    have htn_coe : (t.toNNReal : ℝ) = t := Real.coe_toNNReal t ht.1
    have hadm' : IsAdmissibleVolterraModulus α (T : ℝ).toNNReal m ρ := by rwa [Real.toNNReal_coe]
    have hk_m := integrableOn_singular_mul_of_admissible hα ht hadm'
    have h4C_nn : 0 ≤ 4 * C := by positivity
    have hρ_bd_seq (n : ℕ) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) T) :
        0 ≤ ρ (ρ_seq n s) ∧ ρ (ρ_seq n s) ≤ ρ (4 * C) :=
      ⟨by rw [← hρ0]; exact hρ_mono le_rfl (hρ_nn n hs) (hρ_nn n hs),
        hρ_mono (hρ_nn n hs) h4C_nn (hρ_le_4C n hs)⟩
    have hmρ_n_int (n : ℕ) : IntegrableOn (fun s ↦ m s * ρ (ρ_seq n s)) (Ioo 0 t) :=
      integrableOn_m_mul_rho ht hm₀ hm_int
        ((hρ_ext_cont.comp_aestronglyMeasurable (hρ_seq_asm n)).congr
          (ae_restrict_of_forall_mem measurableSet_Icc fun s hs ↦ hρ_ext_eq (hρ_nn n hs))
            |>.mono_set hsub) (hρ_bd_seq n)
    have hρ_seq_step (n : ℕ) :
        ρ_seq (n + 1) t ≤ (C₁ * ∫ s in Ioo 0 t, m s * ρ (ρ_seq n s)) +
          (C₂ * ∫ s in Ioo 0 t, (t - s) ^ (2 * α - 2) * (m s * ρ (ρ_seq n s))) := by
      refine ciSup_le fun p ↦ ?_
      dsimp only [d]; rw [show n + 1 + p.1 = (n + p.1) + 1 by ring,
        show n + 1 + p.2 = (n + p.2) + 1 by ring]
      have hstep := picardIterCyl_succ_diff_le hW e hα hy₀_meas hy₀_mem hcara hgrowth hL_bd
        hdiff hadm (n + p.1) (n + p.2) htn
      rw [htn_coe] at hstep
      have hmono_pt (s : ℝ) (hs : s ∈ Ioo 0 t) :
          m s * ρ (d (n + p.1) (n + p.2) s) ≤ m s * ρ (ρ_seq n s) :=
        mul_le_mul_of_nonneg_left
          (hρ_mono (hd_nn _ _ s) (hρ_nn n (hsub hs)) (le_ciSup (hρ_bdd n (hsub hs)) p))
          (hm₀ s (hsub hs))
      have h1_p : (∫ s in Ioo 0 t, m s * ρ (d (n + p.1) (n + p.2) s)) ≤
          ∫ s in Ioo 0 t, m s * ρ (ρ_seq n s) := setIntegral_mono_on
        ((hmρ_n_int n).mono'
          ((hm_int.aestronglyMeasurable.mono_set hsub).mul
            (((hρ_cont.comp (isL2ProgressiveOn_sub (hy_prog (n + p.1))
              (hy_prog (n + p.2))).continuousOn_integral_norm_sq
              fun s _ ↦ hd_nn _ _ s).mono hsub).aestronglyMeasurable measurableSet_Ioo))
          (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ by
            have h0 : 0 ≤ ρ (d (n + p.1) (n + p.2) s) := by
              rw [← hρ0]; exact hρ_mono le_rfl (hd_nn _ _ s) (hd_nn _ _ s)
            rw [Real.norm_of_nonneg (mul_nonneg (hm₀ s (hsub hs)) h0)]; exact hmono_pt s hs))
        (hmρ_n_int n) measurableSet_Ioo hmono_pt
      have hk_dom_n := integrableOn_singular_m_mul_rho α ht hm₀ hk_m (hmρ_n_int n) (hρ_bd_seq n)
      have hk_dom_p : IntegrableOn
          (fun s ↦ (t - s) ^ (2 * α - 2) * (m s * ρ (d (n + p.1) (n + p.2) s))) (Ioo 0 t) :=
        hk_dom_n.mono'
          (((measurable_const.sub measurable_id).pow_const (2 * α - 2)).aestronglyMeasurable.mul
            ((hm_int.aestronglyMeasurable.mono_set hsub).mul
              (((hρ_cont.comp (isL2ProgressiveOn_sub (hy_prog (n + p.1))
                (hy_prog (n + p.2))).continuousOn_integral_norm_sq
                fun s _ ↦ hd_nn _ _ s).mono hsub).aestronglyMeasurable measurableSet_Ioo)))
          (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ by
            have h0 : 0 ≤ ρ (d (n + p.1) (n + p.2) s) := by
              rw [← hρ0]; exact hρ_mono le_rfl (hd_nn _ _ s) (hd_nn _ _ s)
            rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (sub_pos.mpr hs.2).le _)
              (mul_nonneg (hm₀ s (hsub hs)) h0))]
            exact mul_le_mul_of_nonneg_left (hmono_pt s hs)
              (Real.rpow_nonneg (sub_pos.mpr hs.2).le _))
      have h2_p : (∫ s in Ioo 0 t, (t - s) ^ (2 * α - 2) * (m s * ρ (d (n + p.1) (n + p.2) s))) ≤
          ∫ s in Ioo 0 t, (t - s) ^ (2 * α - 2) * (m s * ρ (ρ_seq n s)) :=
        setIntegral_mono_on hk_dom_p hk_dom_n measurableSet_Ioo fun s hs ↦
          mul_le_mul_of_nonneg_left (hmono_pt s hs) (Real.rpow_nonneg (sub_pos.mpr hs.2).le _)
      calc ∫ ω, ‖y (n + p.1 + 1) t.toNNReal ω - y (n + p.2 + 1) t.toNNReal ω‖ ^ 2 ∂P
          ≤ C₁ * (∫ s in Ioo 0 t, m s * ρ (d (n + p.1) (n + p.2) s)) + C₂ * (∫ s in Ioo 0 t,
              (t - s) ^ (2 * α - 2) * (m s * ρ (d (n + p.1) (n + p.2) s))) := by
            dsimp only [y, d, C₁, C₂]; exact hstep
        _ ≤ C₁ * (∫ s in Ioo 0 t, m s * ρ (ρ_seq n s)) +
              C₂ * (∫ s in Ioo 0 t, (t - s) ^ (2 * α - 2) * (m s * ρ (ρ_seq n s))) := by gcongr
    have hlim_ρ_pt {s : ℝ} (hs' : s ∈ Icc (0 : ℝ) T) :
        Tendsto (fun n ↦ ρ (ρ_seq n s)) atTop (𝓝 (ρ (z s))) := by
      have h1 : Tendsto (fun n ↦ ρ_ext (ρ_seq n s)) atTop (𝓝 (ρ_ext (z s))) :=
        (hρ_ext_cont.tendsto (z s)).comp (hz_tendsto hs')
      have h2 : (fun n ↦ ρ_ext (ρ_seq n s)) = fun n ↦ ρ (ρ_seq n s) :=
        funext fun n ↦ hρ_ext_eq (hρ_nn n hs')
      rwa [h2, hρ_ext_eq (hz_nn hs')] at h1
    obtain ⟨hlim1, hlim2⟩ := tendsto_rho_m_integrals ht hm₀ hm_int hk_m hmρ_n_int hρ_bd_seq
      fun s hs ↦ hlim_ρ_pt hs
    exact le_of_tendsto_of_tendsto ((hz_tendsto ht).comp (tendsto_add_atTop_nat 1))
      ((hlim1.const_mul C₁).add (hlim2.const_mul C₂)) (Eventually.of_forall hρ_seq_step)
  have hadm' : IsAdmissibleVolterraModulus α (T : ℝ).toNNReal m ρ := by rwa [Real.toNNReal_coe]
  have hz_zero : ∀ t ∈ Icc (0 : ℝ) T, z t = 0 := volterra_osgood_comparison_zero hα T.coe_nonneg
    hC₁_nn hC₂_nn hadm' hz_cont (fun _ ht ↦ hz_nn ht) hz_volterra
  intro ε hε
  obtain ⟨δ, hδ, hω_δ⟩ := hω_unif (ε / 2) (half_pos hε)
  obtain ⟨S, hS_sub, hS_cov⟩ := isCompact_Icc.elim_nhds_subcover
    (fun x : ℝ ↦ Metric.ball x δ) (fun x _ ↦ Metric.ball_mem_nhds x hδ)
  classical
  let N_pt : ℝ → ℕ := fun x ↦
    if hx : x ∈ Icc (0 : ℝ) T then
      Nat.find (eventually_atTop.mp
        (((hz_tendsto hx).comp (tendsto_add_atTop_nat 1)).eventually
          (Iio_mem_nhds (by rw [hz_zero x hx]; exact half_pos hε))))
    else 0
  let N₀ : ℕ := S.sup N_pt
  refine ⟨N₀ + 1, fun m_idx hm n_idx hn t ht ↦ ?_⟩
  have ht_mem : (t : ℝ) ∈ Icc (0 : ℝ) T := ⟨t.coe_nonneg, NNReal.coe_le_coe.mpr ht⟩
  obtain ⟨x, hxS, htx⟩ := mem_iUnion₂.mp (hS_cov ht_mem)
  have hx_mem : x ∈ Icc (0 : ℝ) T := hS_sub x hxS
  have hx_lt : ρ_seq (N₀ + 1) x < ε / 2 := by
    have hle : N_pt x ≤ N₀ := Finset.le_sup hxS
    dsimp only [N_pt] at hle; simp only [hx_mem, ↓reduceDIte] at hle
    exact Nat.find_spec (eventually_atTop.mp
      (((hz_tendsto hx_mem).comp (tendsto_add_atTop_nat 1)).eventually
        (Iio_mem_nhds (by rw [hz_zero x hx_mem]; exact half_pos hε)))) N₀ hle
  have hdist : |(t : ℝ) - x| < δ := by rwa [Metric.mem_ball, Real.dist_eq] at htx
  have hρ_t_lt : ρ_seq (N₀ + 1) (t : ℝ) < ε := by
    linarith [(abs_le.mp (hρ_succ_equi N₀ ht_mem hx_mem)).2, hω_δ (t : ℝ) ht_mem x hx_mem hdist]
  obtain ⟨p₁, rfl⟩ := Nat.exists_eq_add_of_le hm; obtain ⟨p₂, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hd_le := le_ciSup (hρ_bdd (N₀ + 1) ht_mem) (p₁, p₂)
  simp only [y, d, ρ_seq, Real.toNNReal_coe] at hd_le hρ_t_lt ⊢; exact hd_le.trans_lt hρ_t_lt

/-- **Lemma 3.4 (`arXiv:1611.07618v1`, Section 3)**: the Picard successive approximations
$\{y_n\}_{n \ge 0}$ form a uniform $L^2(\Omega, H)$-Cauchy sequence on $[0, T]$. -/
theorem picardIter_cauchySeq_L2
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsNormalScalarBrownian ℱ W P)
    {α : ℝ} (hα : 1 / 2 < α) {T : ℝ≥0} {a b : ℝ}
    {y₀ : Ω → H} (hy₀_meas : StronglyMeasurable[ℱ 0] y₀) (hy₀_mem : MemLp y₀ 2 P)
    {f σ : ℝ → H → H} {L : ℝ → ℝ → ℝ}
    (hcara : IsScalarCaratheodoryPairOn T f σ)
    (hgrowth : IsScalarMomentGrowthBoundOn P T f σ L)
    (hL_bd : ∀ t ∈ Icc (0 : ℝ) T, ∀ u ≥ 0, 0 ≤ L t u ∧ L t u ≤ a + b * u)
    {m ρ : ℝ → ℝ}
    (hdiff : IsScalarMomentDiffBoundOn P T f σ (fun s u ↦ m s * ρ u))
    (hadm : IsAdmissibleVolterraModulus α T m ρ) :
    ∀ ε > 0, ∃ N : ℕ, ∀ m_idx ≥ N, ∀ n_idx ≥ N, ∀ t ≤ T,
      ∫ ω, ‖picardIter hW hα hy₀_meas hy₀_mem hcara hgrowth hL_bd m_idx t ω -
        picardIter hW hα hy₀_meas hy₀_mem hcara hgrowth hL_bd n_idx t ω‖ ^ 2 ∂P < ε := by
  simpa only [picardIter_eq_cyl] using
    picardIterCyl_cauchySeq_L2 (isNormalScalarBrownian_iff.mp hW) unitHilbertBasis hα
      hy₀_meas hy₀_mem (isCaratheodoryPairOn_scalarNoiseOp hcara)
      (isMomentGrowthBoundOn_scalarNoiseOp hgrowth) hL_bd
      (isMomentDiffBoundOn_scalarNoiseOp hdiff) hadm

end PicardConvergence

/-! ### Theorem 3.1: Global Existence and Pathwise Uniqueness -/

section WellPosednessTheorem

variable {Ω H : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Theorem 3.1 (`arXiv:1611.07618v1`, Section 3, cylindrical)**: under cylindrical
Hilbert–Schmidt Carathéodory regularity, affine mean-square growth `(A1)` ($L(t, u) \le a + b u$),
and an admissible non-Lipschitz Osgood difference modulus `(A2)` ($K(t, u) = m(t) \rho(u)$), the
Caputo stochastic fractional-order differential equation system of order $\alpha > 1/2$ admits a
unique $L^2$-continuous strongly progressive mild Volterra solution $y$ on $[0, T]$. -/
theorem exists_unique_stochastic_fractional_volterra_cylindrical
    {U κ : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [TopologicalSpace.SeparableSpace U]
    {ℱ : Filtration ℝ≥0 mΩ} {W : κ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsNormalCylindricalBrownian ℱ W P) (e : HilbertBasis κ ℝ U)
    {α : ℝ} (hα : 1 / 2 < α) {T : ℝ≥0} {a b : ℝ}
    {y₀ : Ω → H} (hy₀_meas : StronglyMeasurable[ℱ 0] y₀) (hy₀_mem : MemLp y₀ 2 P)
    {f : ℝ → H → H} {σ : ℝ → H → (U →L[ℝ] H)} {L : ℝ → ℝ → ℝ}
    (hcara : IsCaratheodoryPairOn T f σ)
    (hgrowth : IsMomentGrowthBoundOn P T f σ L)
    (hL_bd : ∀ t ∈ Icc (0 : ℝ) T, ∀ u ≥ 0, 0 ≤ L t u ∧ L t u ≤ a + b * u)
    {m ρ : ℝ → ℝ}
    (hdiff : IsMomentDiffBoundOn P T f σ (fun s u ↦ m s * ρ u))
    (hadm : IsAdmissibleVolterraModulus α T m ρ) :
    (∃ y : ℝ≥0 → Ω → H,
      IsStochasticFractionalVolterraCylindricalSolution ℱ W e P α T y₀ f σ y) ∧
    (∀ y₁ y₂ : ℝ≥0 → Ω → H,
      IsStochasticFractionalVolterraCylindricalSolution ℱ W e P α T y₀ f σ y₁ →
      IsStochasticFractionalVolterraCylindricalSolution ℱ W e P α T y₀ f σ y₂ →
      ∀ t ≤ T, y₁ t =ᵐ[P] y₂ t) := by
  let _ : IsProbabilityMeasure P := hW.isProbabilityMeasure
  let st := picardStateSeqCyl hW e hα hy₀_meas hy₀_mem hcara hgrowth hL_bd
  let y_seq := picardIterCyl hW e hα hy₀_meas hy₀_mem hcara hgrowth hL_bd
  have hy_prog := picardIterCyl_isL2ProgressiveOn hW e hα hy₀_meas hy₀_mem hcara hgrowth hL_bd
  have hy_prog' (j : ℕ) := isL2ProgressiveOn_iff.mp (hy_prog j)
  obtain ⟨C, hC_nn, hC_bd⟩ := picardIterCyl_L2_bounded hW e hα hy₀_meas hy₀_mem hcara hgrowth hL_bd
  have hcauchy :=
    picardIterCyl_cauchySeq_L2 hW e hα hy₀_meas hy₀_mem hcara hgrowth hL_bd hdiff hadm
  obtain ⟨hm₀, hm_int, hρ_cont, hρ_mono, _, hρ0, _, _, _⟩ :=
    isAdmissibleVolterraModulus_iff.mp hadm
  classical
  let N_step : ℕ → ℕ := fun j ↦ Nat.find (hcauchy ((1 / 4 : ℝ) ^ j) (by positivity))
  have hN_spec (j : ℕ) {m_idx n_idx : ℕ} (hm : N_step j ≤ m_idx) (hn : N_step j ≤ n_idx)
      {t : ℝ≥0} (ht : t ≤ T) : ∫ ω, ‖y_seq m_idx t ω - y_seq n_idx t ω‖ ^ 2 ∂P < (1 / 4) ^ j :=
    Nat.find_spec (hcauchy ((1 / 4 : ℝ) ^ j) (by positivity)) m_idx hm n_idx hn t ht
  let φ : ℕ → ℕ := Nat.rec (N_step 0) fun j prev ↦
    max (prev + 1) (max (N_step j) (N_step (j + 1)))
  have hφ_ge_N (j : ℕ) : N_step j ≤ φ j := by
    cases j with | zero => exact le_rfl | succ j =>
      exact (le_max_right _ _).trans (le_max_right _ _)
  have hφ_succ_ge_N (j : ℕ) : N_step j ≤ φ (j + 1) := (le_max_left _ _).trans (le_max_right _ _)
  have hφ_mono : StrictMono φ :=
    strictMono_nat_of_lt_succ fun j ↦ Nat.lt_of_succ_le (le_max_left _ _)
  let Y : ℕ → ℝ≥0 → Ω → H := fun j ↦ y_seq (φ j)
  have hY_step (j : ℕ) (t : ℝ≥0) (ht : t ≤ T) :
      ∫ ω, ‖Y (j + 1) t ω - Y j t ω‖ ^ 2 ∂P ≤ (1 / 4 : ℝ) ^ j :=
    (hN_spec j (hφ_succ_ge_N j) (hφ_ge_N j) ht).le
  obtain ⟨hlim_mem, hlim_L2, _⟩ :=
    limProcess_tendsto_L2 (fun j t ht ↦ (hy_prog' (φ j)).2.1 t ht) hY_step
  let y_sol : ℝ≥0 → Ω → H := limProcess Y
  have hy_unif : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ t ≤ T,
      ∫ ω, ‖y_seq n t ω - y_sol t ω‖ ^ 2 ∂P < ε := by
    intro ε hε; obtain ⟨N₁, hN₁⟩ := hcauchy (ε / 4) (by positivity)
    have h4pow : Tendsto (fun j : ℕ ↦ 4 * (1 / 4 : ℝ) ^ j) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num) (by norm_num : (1 / 4 : ℝ) < 1)).const_mul (4 : ℝ)
    obtain ⟨J, hJ⟩ := eventually_atTop.mp
      (h4pow.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < ε / 4)))
    let j₀ : ℕ := max J N₁
    refine ⟨N₁, fun n hn t ht ↦ ?_⟩
    have hφj₀ : N₁ ≤ φ j₀ := (le_max_right J N₁).trans (hφ_mono.id_le j₀)
    have htri := integral_norm_sub_sq_tri_le
      ((hy_prog' n).2.1 t ht) ((hy_prog' (φ j₀)).2.1 t ht) (hlim_mem t ht)
    have h1 : ∫ ω, ‖y_seq n t ω - Y j₀ t ω‖ ^ 2 ∂P < ε / 4 := hN₁ n hn (φ j₀) hφj₀ t ht
    have h2 : ∫ ω, ‖Y j₀ t ω - y_sol t ω‖ ^ 2 ∂P < ε / 4 :=
      (hlim_L2 t ht j₀).trans_lt (hJ j₀ (le_max_left J N₁))
    linarith
  have hy_sol_prog : IsL2ProgressiveOn ℱ P T y_sol := by
    rw [isL2ProgressiveOn_iff]
    refine ⟨limProcess_isStronglyProgressiveOn fun j ↦ (hy_prog' (φ j)).1, hlim_mem, fun ε hε ↦ ?_⟩
    obtain ⟨N, hN⟩ := hy_unif (ε / 12) (by positivity)
    obtain ⟨δ, hδ, hcont_N⟩ := (hy_prog' N).2.2 (ε / 12) (by positivity)
    refine ⟨δ, hδ, fun t₁ ht₁ t₂ ht₂ hdist ↦ ?_⟩
    have h1 := integral_norm_sub_sq_tri_le (hlim_mem t₁ ht₁) ((hy_prog' N).2.1 t₁ ht₁)
      (hlim_mem t₂ ht₂)
    have h2 := integral_norm_sub_sq_tri_le ((hy_prog' N).2.1 t₁ ht₁) ((hy_prog' N).2.1 t₂ ht₂)
      (hlim_mem t₂ ht₂)
    have hsym : ∫ ω, ‖y_sol t₁ ω - y_seq N t₁ ω‖ ^ 2 ∂P =
        ∫ ω, ‖y_seq N t₁ ω - y_sol t₁ ω‖ ^ 2 ∂P :=
      integral_congr_ae (Eventually.of_forall fun ω ↦ by dsimp only; rw [norm_sub_rev])
    rw [hsym] at h1; linarith [hN N le_rfl t₁ ht₁, hcont_N t₁ ht₁ t₂ ht₂ hdist, hN N le_rfl t₂ ht₂]
  have hy_sol_le_4C : ∀ t ≤ T, ∫ ω, ‖y_sol t ω‖ ^ 2 ∂P ≤ 4 * C := by
    intro t ht
    have hlim0 : Tendsto (fun n ↦ ∫ ω, ‖y_seq n t ω - y_sol t ω‖ ^ 2 ∂P) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]; intro ε hε; obtain ⟨N, hN⟩ := hy_unif ε hε
      refine ⟨N, fun n hn ↦ ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
      exact hN n hn t ht
    have hlim2C : Tendsto
        (fun n ↦ 2 * ∫ ω, ‖y_seq n t ω - y_sol t ω‖ ^ 2 ∂P + 2 * C) atTop (𝓝 (2 * C)) := by
      simpa using (hlim0.const_mul 2).add_const (2 * C)
    have h2C : ∫ ω, ‖y_sol t ω‖ ^ 2 ∂P ≤ 2 * C := by
      refine ge_of_tendsto' hlim2C fun n ↦ ?_
      have htr := integral_norm_sub_sq_tri_le (hlim_mem t ht) ((hy_prog' n).2.1 t ht)
        (MemLp.zero (p := 2) (μ := P))
      simp only [Pi.zero_apply, sub_zero] at htr
      have hsym : ∫ ω, ‖y_sol t ω - y_seq n t ω‖ ^ 2 ∂P =
          ∫ ω, ‖y_seq n t ω - y_sol t ω‖ ^ 2 ∂P :=
        integral_congr_ae (Eventually.of_forall fun ω ↦ by dsimp only; rw [norm_sub_rev])
      rw [hsym] at htr; linarith [hC_bd n t ht]
    exact h2C.trans (by linarith [hC_nn])
  obtain ⟨I, z_noise, hI_wiener, hz_noise_prog, hz_noise_ae, _⟩ :=
    exists_noiseVolterra_props_cylindrical hW e hα hcara hgrowth hL_bd hy_sol_prog
  obtain ⟨yd_sol, hyd_sol_prog, hyd_sol_ae, _⟩ :=
    driftVolterra_props_cylindrical hα hcara hgrowth hL_bd hy_sol_prog
  let ρ_ext : ℝ → ℝ := fun u ↦ ρ (max u 0)
  have hρ_ext_cont : Continuous ρ_ext :=
    hρ_cont.comp_continuous (continuous_id.max continuous_const) fun _ ↦ le_max_right _ _
  have hρ_ext_eq {u : ℝ} (hu : 0 ≤ u) : ρ_ext u = ρ u := by dsimp only [ρ_ext]; rw [max_eq_left hu]
  have hsol_eq : ∀ t ≤ T, y_sol t =ᵐ[P] fun ω ↦ y₀ ω + driftVolterra α f y_sol t ω + I t t ω := by
    intro t ht
    have hsub : Ioo (0 : ℝ) t ⊆ Icc (0 : ℝ) T :=
      Ioo_subset_Icc_self.trans (Icc_subset_Icc_right (NNReal.coe_le_coe.mpr ht))
    have ht_cc : (t : ℝ) ∈ Icc (0 : ℝ) T := ⟨t.coe_nonneg, NNReal.coe_le_coe.mpr ht⟩
    have hadm' : IsAdmissibleVolterraModulus α (T : ℝ).toNNReal m ρ := by rwa [Real.toNNReal_coe]
    have hk_m := integrableOn_singular_mul_of_admissible hα ht_cc hadm'
    let rhs_t : Ω → H := fun ω ↦ y₀ ω + driftVolterra α f y_sol t ω + I t t ω
    have hrhs_mem : MemLp rhs_t 2 P :=
      (hy₀_mem.add (((isL2ProgressiveOn_iff.mp hyd_sol_prog).2.1 t ht).ae_eq (hyd_sol_ae t ht))).add
        (((isL2ProgressiveOn_iff.mp hz_noise_prog).2.1 t ht).ae_eq (hz_noise_ae t ht))
    have h0 : ∫ ω, ‖y_sol t ω - rhs_t ω‖ ^ 2 ∂P = 0 := by
      refine le_antisymm ?_ (integral_nonneg fun _ ↦ sq_nonneg _)
      let dn (n : ℕ) (s : ℝ) : ℝ := ∫ ω, ‖y_seq n s.toNNReal ω - y_sol s.toNNReal ω‖ ^ 2 ∂P
      have hdn_nn (n : ℕ) (s : ℝ) : 0 ≤ dn n s := integral_nonneg fun _ ↦ sq_nonneg _
      have hdn_le (n : ℕ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) T) : dn n s ≤ 10 * C := by
        have hsn : s.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr hs.2
        have htr := integral_norm_sub_sq_tri_le ((hy_prog' n).2.1 s.toNNReal hsn)
          (MemLp.zero (p := 2) (μ := P)) (hlim_mem s.toNNReal hsn)
        simp only [Pi.zero_apply, sub_zero, zero_sub, norm_neg] at htr
        linarith [hC_bd n s.toNNReal hsn, hy_sol_le_4C s.toNNReal hsn]
      have hdn_cont (n : ℕ) : ContinuousOn (dn n) (Icc (0 : ℝ) T) :=
        (isL2ProgressiveOn_sub (hy_prog n) hy_sol_prog).continuousOn_integral_norm_sq
      have hdn_tendsto {s : ℝ} (hs : s ∈ Icc (0 : ℝ) T) : Tendsto (fun n ↦ dn n s) atTop (𝓝 0) := by
        rw [Metric.tendsto_atTop]; intro ε hε; obtain ⟨N, hN⟩ := hy_unif ε hε
        refine ⟨N, fun n hn ↦ ?_⟩
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (hdn_nn n s)]
        exact hN n hn s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hs.2)
      have h10C_nn : 0 ≤ 10 * C := by positivity
      have hdn_bd (n : ℕ) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) T) :
          0 ≤ ρ (dn n s) ∧ ρ (dn n s) ≤ ρ (10 * C) :=
        ⟨by rw [← hρ0]; exact hρ_mono le_rfl (hdn_nn n s) (hdn_nn n s),
          hρ_mono (hdn_nn n s) h10C_nn (hdn_le n hs)⟩
      have hmρ_dn_int (n : ℕ) : IntegrableOn (fun s ↦ m s * ρ (dn n s)) (Ioo (0 : ℝ) t) :=
        integrableOn_m_mul_rho ht_cc hm₀ hm_int
          (((hρ_cont.comp (hdn_cont n) fun s _ ↦ hdn_nn n s).mono hsub).aestronglyMeasurable
            measurableSet_Ioo) (hdn_bd n)
      have h_step_bound (n : ℕ) :
          ∫ ω, ‖y_sol t ω - rhs_t ω‖ ^ 2 ∂P ≤
            2 * (∫ ω, ‖y_sol t ω - y_seq (n + 1) t ω‖ ^ 2 ∂P) +
            (4 * volterraKernelConst α T) * (∫ s in Ioo (0 : ℝ) t, m s * ρ (dn n s)) +
            (4 * (Real.Gamma α ^ 2)⁻¹) *
              (∫ s in Ioo (0 : ℝ) t, ((t : ℝ) - s) ^ (2 * α - 2) * (m s * ρ (dn n s))) := by
        obtain ⟨hd_int, hd_le⟩ := driftVolterra_sub_norm_sq_le_cylindrical
          hα hcara hgrowth hL_bd (hy_prog n) hy_sol_prog t ht
        obtain ⟨hn_int, hn_eq⟩ := noiseVolterra_sub_norm_sq_le_cylindrical hW e hcara
          (hy_prog n) hy_sol_prog (by rw [picardIterCyl_def]; exact (st n).isWiener)
          hI_wiener t ht
        have h_1 : ∫ ω, ‖y_sol t ω - rhs_t ω‖ ^ 2 ∂P ≤
            2 * (∫ ω, ‖y_sol t ω - y_seq (n + 1) t ω‖ ^ 2 ∂P) +
            4 * (∫ ω, ‖driftVolterra α f (y_seq n) t ω - driftVolterra α f y_sol t ω‖ ^ 2 ∂P) +
            4 * (∫ ω, ‖(st n).wiener t t ω - I t t ω‖ ^ 2 ∂P) := by
          obtain ⟨yd_n, hyd_n_prog, hyd_n_ae, _⟩ :=
            driftVolterra_props_cylindrical hα hcara hgrowth hL_bd (hy_prog n)
          have hmem_d :=
            (((isL2ProgressiveOn_iff.mp hyd_n_prog).2.1 t ht).ae_eq (hyd_n_ae t ht)).sub
              (((isL2ProgressiveOn_iff.mp hyd_sol_prog).2.1 t ht).ae_eq (hyd_sol_ae t ht))
          have hmem_w := (((st n).isWiener t ht).2.2.2.2.1.memLp_eval ht).sub
            ((hI_wiener t ht).2.2.2.2.1.memLp_eval ht)
          have htr1 := integral_norm_sub_sq_tri_le
            (hlim_mem t ht) ((hy_prog' (n + 1)).2.1 t ht) hrhs_mem
          have hcongr_mid : ∫ ω, ‖y_seq (n + 1) t ω - rhs_t ω‖ ^ 2 ∂P =
              ∫ ω, ‖(driftVolterra α f (y_seq n) t ω - driftVolterra α f y_sol t ω) +
                ((st n).wiener t t ω - I t t ω)‖ ^ 2 ∂P := by
            refine integral_congr_ae ?_
            filter_upwards [picardStateSeqCyl_succ_ae
              hW e hα hy₀_meas hy₀_mem hcara hgrowth hL_bd n ht] with ω hrec
            dsimp only [rhs_t, y_seq, st]; simp only [picardIterCyl_def]
            rw [hrec]; congr 1; abel_nf
          have htr2 := integral_norm_sub_sq_tri_le hmem_d (MemLp.zero (p := 2) (μ := P)) hmem_w.neg
          simp only [Pi.zero_apply, Pi.neg_apply, Pi.sub_apply,
            sub_zero, zero_add, sub_neg_eq_add] at htr2
          rw [hcongr_mid] at htr1; linarith
        obtain ⟨_, _, hf_n_prog, hσ_n_prog, _, _, _⟩ :=
          caratheodory_comp_moment_props_cylindrical hcara hgrowth hL_bd (hy_prog n)
        obtain ⟨_, _, hf_s_prog, hσ_s_prog, _, _, _⟩ :=
          caratheodory_comp_moment_props_cylindrical hcara hgrowth hL_bd hy_sol_prog
        have hpt_diff (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) t) :=
          moment_diff_split ht hdiff (hy_prog n) hy_sol_prog hs
        have hf_diff_int := integrableOn_drift_diff ht hf_n_prog hf_s_prog (hmρ_dn_int n)
          fun s hs ↦ (hpt_diff s hs).1
        have hk_mρ_int := integrableOn_singular_m_mul_rho α ht_cc hm₀ hk_m (hmρ_dn_int n) (hdn_bd n)
        have hk_σ_int := integrableOn_singular_hs_diff (α := α) ht hσ_n_prog hσ_s_prog hk_mρ_int
          fun s hs ↦ (hpt_diff s hs).2
        have hd_bound :
            ∫ ω, ‖driftVolterra α f (y_seq n) t ω - driftVolterra α f y_sol t ω‖ ^ 2 ∂P ≤
              volterraKernelConst α T * ∫ s in Ioo (0 : ℝ) t, m s * ρ (dn n s) :=
          hd_le.trans (mul_le_mul_of_nonneg_left
            (setIntegral_mono_on hf_diff_int (hmρ_dn_int n) measurableSet_Ioo
              fun s hs ↦ (hpt_diff s hs).1)
            (volterraKernelConst_nonneg hα T.coe_nonneg))
        have hw_bound : ∫ ω, ‖(st n).wiener t t ω - I t t ω‖ ^ 2 ∂P ≤
            (Real.Gamma α ^ 2)⁻¹ *
              ∫ s in Ioo (0 : ℝ) t, ((t : ℝ) - s) ^ (2 * α - 2) * (m s * ρ (dn n s)) := by
          rw [hn_eq]
          exact mul_le_mul_of_nonneg_left (setIntegral_mono_on hk_σ_int hk_mρ_int measurableSet_Ioo
            fun s hs ↦ mul_le_mul_of_nonneg_left (hpt_diff s hs).2
              (Real.rpow_nonneg (sub_pos.mpr hs.2).le _)) (by positivity)
        calc ∫ ω, ‖y_sol t ω - rhs_t ω‖ ^ 2 ∂P ≤ 2 * (∫ ω, ‖y_sol t ω - y_seq (n + 1) t ω‖ ^ 2 ∂P) +
              4 * (∫ ω, ‖driftVolterra α f (y_seq n) t ω - driftVolterra α f y_sol t ω‖ ^ 2 ∂P) +
              4 * (∫ ω, ‖(st n).wiener t t ω - I t t ω‖ ^ 2 ∂P) := h_1
          _ ≤ 2 * (∫ ω, ‖y_sol t ω - y_seq (n + 1) t ω‖ ^ 2 ∂P) +
                4 * (volterraKernelConst α T * ∫ s in Ioo (0 : ℝ) t, m s * ρ (dn n s)) +
                4 * ((Real.Gamma α ^ 2)⁻¹ * ∫ s in Ioo (0 : ℝ) t,
                  ((t : ℝ) - s) ^ (2 * α - 2) * (m s * ρ (dn n s))) := by gcongr
          _ = _ := by ring
      have hlim_t1 : Tendsto (fun n ↦ ∫ ω, ‖y_sol t ω - y_seq (n + 1) t ω‖ ^ 2 ∂P) atTop (𝓝 0) := by
        rw [Metric.tendsto_atTop]; intro ε hε; obtain ⟨N, hN⟩ := hy_unif ε hε
        refine ⟨N, fun n hn ↦ ?_⟩
        have hsym : ∫ ω, ‖y_sol t ω - y_seq (n + 1) t ω‖ ^ 2 ∂P =
            ∫ ω, ‖y_seq (n + 1) t ω - y_sol t ω‖ ^ 2 ∂P :=
          integral_congr_ae (Eventually.of_forall fun ω ↦ by dsimp only; rw [norm_sub_rev])
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _), hsym]
        exact hN (n + 1) (by omega) t ht
      have hlim_ρ0 {s : ℝ} (hs' : s ∈ Icc (0 : ℝ) T) :
          Tendsto (fun n ↦ ρ (dn n s)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun n ↦ ρ_ext (dn n s)) atTop (𝓝 (ρ_ext 0)) :=
          (hρ_ext_cont.tendsto 0).comp (hdn_tendsto hs')
        have h2 : (fun n ↦ ρ_ext (dn n s)) = fun n ↦ ρ (dn n s) :=
          funext fun n ↦ hρ_ext_eq (hdn_nn n s)
        rwa [h2, hρ_ext_eq le_rfl, hρ0] at h1
      obtain ⟨hlim_t2, hlim_t3⟩ := tendsto_rho_m_integrals ht_cc hm₀ hm_int hk_m hmρ_dn_int
        hdn_bd (ψ := fun _ ↦ 0) (fun s hs ↦ by rw [hρ0]; exact hlim_ρ0 hs)
      simp only [hρ0, mul_zero, integral_zero] at hlim_t2 hlim_t3
      have h_rhs_zero : Tendsto (fun n ↦
          2 * (∫ ω, ‖y_sol t ω - y_seq (n + 1) t ω‖ ^ 2 ∂P) +
          (4 * volterraKernelConst α T) * (∫ s in Ioo (0 : ℝ) t, m s * ρ (dn n s)) +
          (4 * (Real.Gamma α ^ 2)⁻¹) *
            (∫ s in Ioo (0 : ℝ) t, ((t : ℝ) - s) ^ (2 * α - 2) * (m s * ρ (dn n s))))
          atTop (𝓝 0) := by
        simpa only [mul_zero, add_zero] using ((hlim_t1.const_mul 2).add
          (hlim_t2.const_mul (4 * volterraKernelConst α T))).add
          (hlim_t3.const_mul (4 * (Real.Gamma α ^ 2)⁻¹))
      exact ge_of_tendsto' h_rhs_zero h_step_bound
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
      ((hlim_mem t ht).sub hrhs_mem).norm.integrable_sq).mp h0] with ω hω
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hω))
  refine ⟨⟨y_sol, isStochasticFractionalVolterraCylindricalSolution_iff.mpr
    ⟨hy_sol_prog, I, hI_wiener, hsol_eq⟩⟩, fun y₁ y₂ hsol₁ hsol₂ t ht ↦ ?_⟩
  obtain ⟨hy₁_prog, I₁, hI₁_wiener, hy₁_eq⟩ :=
    isStochasticFractionalVolterraCylindricalSolution_iff.mp hsol₁
  obtain ⟨hy₂_prog, I₂, hI₂_wiener, hy₂_eq⟩ :=
    isStochasticFractionalVolterraCylindricalSolution_iff.mp hsol₂
  let z_diff : ℝ → ℝ := fun s ↦ ∫ ω, ‖y₁ s.toNNReal ω - y₂ s.toNNReal ω‖ ^ 2 ∂P
  have hz_cont : ContinuousOn z_diff (Icc (0 : ℝ) T) :=
    (isL2ProgressiveOn_sub hy₁_prog hy₂_prog).continuousOn_integral_norm_sq
  have hz_nn (s : ℝ) (_ : s ∈ Icc (0 : ℝ) T) : 0 ≤ z_diff s := integral_nonneg fun _ ↦ sq_nonneg _
  have hz_hle : ∀ s ∈ Icc (0 : ℝ) T,
      z_diff s ≤ ((2 * volterraKernelConst α T) * ∫ r in Ioo (0 : ℝ) s, m r * ρ (z_diff r)) +
        ((2 * (Real.Gamma α ^ 2)⁻¹) *
          ∫ r in Ioo (0 : ℝ) s, (s - r) ^ (2 * α - 2) * (m r * ρ (z_diff r))) := by
    intro s hs
    let sn : ℝ≥0 := s.toNNReal
    have hsn_coe : (sn : ℝ) = s := Real.coe_toNNReal s hs.1
    have hsn_le : sn ≤ T := Real.toNNReal_le_iff_le_coe.mpr hs.2
    obtain ⟨hd_int, hd_le⟩ :=
      driftVolterra_sub_norm_sq_le_cylindrical hα hcara hgrowth hL_bd hy₁_prog hy₂_prog sn hsn_le
    obtain ⟨hn_int, hn_eq⟩ := noiseVolterra_sub_norm_sq_le_cylindrical
      hW e hcara hy₁_prog hy₂_prog hI₁_wiener hI₂_wiener sn hsn_le
    have hae_diff : (fun ω ↦ ‖y₁ sn ω - y₂ sn ω‖ ^ 2) =ᵐ[P]
        fun ω ↦ ‖(driftVolterra α f y₁ sn ω - driftVolterra α f y₂ sn ω) +
          (I₁ sn sn ω - I₂ sn sn ω)‖ ^ 2 := by
      filter_upwards [hy₁_eq sn hsn_le, hy₂_eq sn hsn_le] with ω h1 h2
      rw [h1, h2]; congr 1; abel_nf
    have h2_split : z_diff s ≤
        2 * (∫ ω, ‖driftVolterra α f y₁ sn ω - driftVolterra α f y₂ sn ω‖ ^ 2 ∂P) +
        2 * (∫ ω, ‖I₁ sn sn ω - I₂ sn sn ω‖ ^ 2 ∂P) := by
      dsimp only [z_diff]; rw [integral_congr_ae hae_diff]
      exact integral_norm_add_sq_le_two_mul hd_int hn_int
        (((((isL2ProgressiveOn_iff.mp hy₁_prog).2.1 sn hsn_le).sub
          ((isL2ProgressiveOn_iff.mp hy₂_prog).2.1 sn hsn_le)).norm.integrable_sq).congr
            hae_diff)
    have hsub_s : Ioo (0 : ℝ) s ⊆ Icc (0 : ℝ) T :=
      Ioo_subset_Icc_self.trans (Icc_subset_Icc_right hs.2)
    have hρz_cont : ContinuousOn (fun r ↦ ρ (z_diff r)) (Icc (0 : ℝ) T) :=
      hρ_cont.comp hz_cont fun r hr ↦ hz_nn r hr
    obtain ⟨B_ρ, hBρ⟩ := isCompact_Icc.exists_bound_of_continuousOn hρz_cont
    have hBρ_bd (r : ℝ) (hr : r ∈ Icc (0 : ℝ) T) : 0 ≤ ρ (z_diff r) ∧ ρ (z_diff r) ≤ B_ρ := by
      have h0 : 0 ≤ ρ (z_diff r) := by rw [← hρ0]; exact hρ_mono le_rfl (hz_nn r hr) (hz_nn r hr)
      have hb := hBρ r hr; rw [Real.norm_of_nonneg h0] at hb; exact ⟨h0, hb⟩
    have hmρ_int : IntegrableOn (fun r ↦ m r * ρ (z_diff r)) (Ioo (0 : ℝ) s) :=
      integrableOn_m_mul_rho hs hm₀ hm_int
        ((hρz_cont.mono hsub_s).aestronglyMeasurable measurableSet_Ioo) hBρ_bd
    obtain ⟨_, _, hf₁_prog, hσ₁_prog, _, _, _⟩ :=
      caratheodory_comp_moment_props_cylindrical hcara hgrowth hL_bd hy₁_prog
    obtain ⟨_, _, hf₂_prog, hσ₂_prog, _, _, _⟩ :=
      caratheodory_comp_moment_props_cylindrical hcara hgrowth hL_bd hy₂_prog
    have hpt_diff (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) s) :=
      moment_diff_split hsn_le hdiff hy₁_prog hy₂_prog (by rwa [hsn_coe])
    have hf_diff_int := integrableOn_drift_diff hsn_le hf₁_prog hf₂_prog
      (by rwa [hsn_coe]) (by simpa only [hsn_coe] using fun r hr ↦ (hpt_diff r hr).1)
    have hadm' : IsAdmissibleVolterraModulus α (T : ℝ).toNNReal m ρ := by rwa [Real.toNNReal_coe]
    have hk_ms := integrableOn_singular_mul_of_admissible hα hs hadm'
    have hk_mρ_int := integrableOn_singular_m_mul_rho α hs hm₀ hk_ms hmρ_int hBρ_bd
    have hk_σ_int := integrableOn_singular_hs_diff (α := α) hsn_le hσ₁_prog hσ₂_prog
      (by rwa [hsn_coe]) (by simpa only [hsn_coe] using fun r hr ↦ (hpt_diff r hr).2)
    rw [hsn_coe] at hd_le hn_eq hf_diff_int hk_σ_int
    have hd1 := hd_le.trans (mul_le_mul_of_nonneg_left
      (setIntegral_mono_on hf_diff_int hmρ_int measurableSet_Ioo fun r hr ↦ (hpt_diff r hr).1)
      (volterraKernelConst_nonneg hα T.coe_nonneg))
    have hn1 : ∫ ω, ‖I₁ sn sn ω - I₂ sn sn ω‖ ^ 2 ∂P ≤
        (Real.Gamma α ^ 2)⁻¹ *
          ∫ r in Ioo (0 : ℝ) s, (s - r) ^ (2 * α - 2) * (m r * ρ (z_diff r)) := by
      rw [hn_eq]
      exact mul_le_mul_of_nonneg_left
        (setIntegral_mono_on hk_σ_int hk_mρ_int measurableSet_Ioo fun r hr ↦
          mul_le_mul_of_nonneg_left (hpt_diff r hr).2 (Real.rpow_nonneg (sub_pos.mpr hr.2).le _))
        (by positivity)
    calc z_diff s ≤ 2 * (∫ ω, ‖driftVolterra α f y₁ sn ω - driftVolterra α f y₂ sn ω‖ ^ 2 ∂P) +
          2 * (∫ ω, ‖I₁ sn sn ω - I₂ sn sn ω‖ ^ 2 ∂P) := h2_split
      _ ≤ 2 * (volterraKernelConst α T * ∫ r in Ioo (0 : ℝ) s, m r * ρ (z_diff r)) +
            2 * ((Real.Gamma α ^ 2)⁻¹ *
              ∫ r in Ioo (0 : ℝ) s, (s - r) ^ (2 * α - 2) * (m r * ρ (z_diff r))) := by gcongr
      _ = _ := by ring
  have hadm' : IsAdmissibleVolterraModulus α (T : ℝ).toNNReal m ρ := by rwa [Real.toNNReal_coe]
  have hz_zero : ∀ s ∈ Icc (0 : ℝ) T, z_diff s = 0 := volterra_osgood_comparison_zero
    (C₁ := 2 * volterraKernelConst α T) (C₂ := 2 * (Real.Gamma α ^ 2)⁻¹) hα T.coe_nonneg
    (mul_nonneg (by norm_num) (volterraKernelConst_nonneg hα T.coe_nonneg)) (by positivity)
    hadm' hz_cont hz_nn hz_hle
  have ht_mem : (t : ℝ) ∈ Icc (0 : ℝ) T := ⟨t.coe_nonneg, NNReal.coe_le_coe.mpr ht⟩
  have hzt0 := hz_zero (t : ℝ) ht_mem
  dsimp only [z_diff] at hzt0; rw [Real.toNNReal_coe] at hzt0
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
    (((isL2ProgressiveOn_iff.mp hy₁_prog).2.1 t ht).sub
      ((isL2ProgressiveOn_iff.mp hy₂_prog).2.1 t ht)).norm.integrable_sq).mp hzt0] with ω hω
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hω))

/-- **Theorem 3.1 (`arXiv:1611.07618v1`, Section 3)**: under Carathéodory regularity, affine
mean-square growth `(A1)` ($L(t, u) \le a + b u$), and an admissible non-Lipschitz Osgood
difference modulus `(A2)` ($K(t, u) = m(t) \rho(u)$), the Caputo stochastic fractional-order
differential equation system of order $\alpha > 1/2$ admits a unique $L^2$-continuous strongly
progressive mild Volterra solution $y$ on $[0, T]$ (unique in $L^2(\Omega, H)$ and almost surely
at every $t \in [0, T]$). -/
theorem exists_unique_stochastic_fractional_volterra
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsNormalScalarBrownian ℱ W P)
    {α : ℝ} (hα : 1 / 2 < α) {T : ℝ≥0} {a b : ℝ}
    {y₀ : Ω → H} (hy₀_meas : StronglyMeasurable[ℱ 0] y₀) (hy₀_mem : MemLp y₀ 2 P)
    {f σ : ℝ → H → H} {L : ℝ → ℝ → ℝ}
    (hcara : IsScalarCaratheodoryPairOn T f σ)
    (hgrowth : IsScalarMomentGrowthBoundOn P T f σ L)
    (hL_bd : ∀ t ∈ Icc (0 : ℝ) T, ∀ u ≥ 0, 0 ≤ L t u ∧ L t u ≤ a + b * u)
    {m ρ : ℝ → ℝ}
    (hdiff : IsScalarMomentDiffBoundOn P T f σ (fun s u ↦ m s * ρ u))
    (hadm : IsAdmissibleVolterraModulus α T m ρ) :
    (∃ y : ℝ≥0 → Ω → H, IsStochasticFractionalVolterraSolution ℱ W P α T y₀ f σ y) ∧
    (∀ y₁ y₂ : ℝ≥0 → Ω → H,
      IsStochasticFractionalVolterraSolution ℱ W P α T y₀ f σ y₁ →
      IsStochasticFractionalVolterraSolution ℱ W P α T y₀ f σ y₂ →
      ∀ t ≤ T, y₁ t =ᵐ[P] y₂ t) := by
  simpa only [isStochasticFractionalVolterraSolution_iff_cylindrical] using
    exists_unique_stochastic_fractional_volterra_cylindrical (isNormalScalarBrownian_iff.mp hW)
      unitHilbertBasis hα hy₀_meas hy₀_mem (isCaratheodoryPairOn_scalarNoiseOp hcara)
      (isMomentGrowthBoundOn_scalarNoiseOp hgrowth) hL_bd
      (isMomentDiffBoundOn_scalarNoiseOp hdiff) hadm

end WellPosednessTheorem

/-! ### Concrete Well-Posedness Instantiations (Section 3 Remark 3.1 & Section 4) -/

section ConcreteApplications

/-- **Infinite-dimensional non-Lipschitz well-posedness on $\ell^2(\mathbb{Z})$**: instantiates
Theorem 3.1 on `ell2Z` with the non-Lipschitz concave logarithmic-power modulus
$\rho_\theta(u) = u (-\log u)^\theta$ (`Remark 3.1(2)–(3)`), for every $0 < \theta \le 1$
with $m \ge 0$ integrable on $[0, T]$ and (when $\alpha < 1$) $\theta < 2\alpha - 1$ with
$m^{\theta^{-1}}$ integrable on $[0, T]$. -/
theorem exists_unique_nonlipschitz_ell2Z
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsNormalScalarBrownian ℱ W P)
    {α θ : ℝ} (hα : 1 / 2 < α) (hθ₀ : 0 < θ) (hθ₁ : θ ≤ 1)
    (hθq : α < 1 → θ < 2 * α - 1)
    {T : ℝ≥0} {a b : ℝ}
    {y₀ : Ω → ell2Z} (hy₀_meas : StronglyMeasurable[ℱ 0] y₀) (hy₀_mem : MemLp y₀ 2 P)
    {f σ : ℝ → ell2Z → ell2Z} {L : ℝ → ℝ → ℝ} {m : ℝ → ℝ}
    (hcara : IsScalarCaratheodoryPairOn T f σ)
    (hgrowth : IsScalarMomentGrowthBoundOn P T f σ L)
    (hL_bd : ∀ t ∈ Icc (0 : ℝ) T, ∀ u ≥ 0, 0 ≤ L t u ∧ L t u ≤ a + b * u)
    (hm₀ : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ m t)
    (hm_int : IntegrableOn m (Icc (0 : ℝ) T))
    (hmq_int : α < 1 → IntegrableOn (fun s ↦ m s ^ θ⁻¹) (Icc (0 : ℝ) T))
    (hpt_osg : ∀ t ∈ Icc (0 : ℝ) T, ∀ x y : ell2Z,
      ‖f t x - f t y‖ ^ 2 + ‖σ t x - σ t y‖ ^ 2 ≤ m t * logPowModulus θ (‖x - y‖ ^ 2)) :
    (∃ y : ℝ≥0 → Ω → ell2Z, IsStochasticFractionalVolterraSolution ℱ W P α T y₀ f σ y) ∧
    (∀ y₁ y₂ : ℝ≥0 → Ω → ell2Z,
      IsStochasticFractionalVolterraSolution ℱ W P α T y₀ f σ y₁ →
      IsStochasticFractionalVolterraSolution ℱ W P α T y₀ f σ y₂ →
      ∀ t ≤ T, y₁ t =ᵐ[P] y₂ t) := by
  let _ : IsProbabilityMeasure P := (isNormalScalarBrownian_iff.mp hW).isProbabilityMeasure
  have hdiff : IsScalarMomentDiffBoundOn P T f σ (fun s u ↦ m s * logPowModulus θ u) :=
    isScalarMomentDiffBoundOn_mul_of_concaveOn_osgood
      (isScalarCaratheodoryPairOn_iff.mp hcara).2.2.1
      (isScalarCaratheodoryPairOn_iff.mp hcara).2.2.2
      hm₀ (isOsgoodModulus_logPowModulus hθ₀ hθ₁) (concaveOn_logPowModulus hθ₀ hθ₁) hpt_osg
  have hadm := isAdmissibleVolterraModulus_of_logPowModulus hα T hθ₀ hθ₁ hθq hm₀ hm_int hmq_int
  exact exists_unique_stochastic_fractional_volterra hW hα hy₀_meas hy₀_mem
    hcara hgrowth hL_bd hdiff hadm

private theorem cylindrical_clampBall_wellPosed
    {Ω U κ : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [TopologicalSpace.SeparableSpace U]
    {ℱ : Filtration ℝ≥0 mΩ} {W : κ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsNormalCylindricalBrownian ℱ W P) (e : HilbertBasis κ ℝ U)
    {α : ℝ} (hα : 1 / 2 < α) (T : ℝ≥0) {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    {y₀ : Ω → H} (hy₀_meas : StronglyMeasurable[ℱ 0] y₀) (hy₀_mem : MemLp y₀ 2 P)
    {fR : ℝ → H → H} {σR : ℝ → H → (U →L[ℝ] H)} {L_c M_c : ℝ}
    (hL_nn : 0 ≤ L_c) (hM_nn : 0 ≤ M_c)
    (hadm_sys : IsCaratheodoryPairOn T fR σR ∧
      IsMomentGrowthBoundOn P T fR σR (fun _ _ ↦ L_c) ∧
      IsMomentDiffBoundOn P T fR σR (fun _ u ↦ M_c * u)) :
    (∃ y : ℝ≥0 → Ω → H,
      IsStochasticFractionalVolterraCylindricalSolution ℱ W e P α T y₀ fR σR y) ∧
    (∀ y₁ y₂ : ℝ≥0 → Ω → H,
      IsStochasticFractionalVolterraCylindricalSolution ℱ W e P α T y₀ fR σR y₁ →
      IsStochasticFractionalVolterraCylindricalSolution ℱ W e P α T y₀ fR σR y₂ →
      ∀ t ≤ T, y₁ t =ᵐ[P] y₂ t) := by
  let _ : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have hdiff' : IsMomentDiffBoundOn P T fR σR (fun _ u ↦ M_c * max u 0) := by
    rw [isMomentDiffBoundOn_iff]; intro t ht X Y hX hY
    have h0 := isMomentDiffBoundOn_iff.mp hadm_sys.2.2 t ht X Y hX hY
    rwa [max_eq_left (integral_nonneg fun _ ↦ sq_nonneg _)]
  have hadm := isAdmissibleVolterraModulus_of_lipschitz hα T (fun _ _ ↦ hM_nn)
    (integrableOn_const (hs := measure_Icc_lt_top.ne))
    (fun _ ↦ integrableOn_const (hs := measure_Icc_lt_top.ne))
  exact exists_unique_stochastic_fractional_volterra_cylindrical
    (a := L_c) (b := 0) hW e hα hy₀_meas hy₀_mem hadm_sys.1 hadm_sys.2.1
    (fun _ _ u _ ↦ ⟨hL_nn, by linarith⟩) hdiff' hadm

private theorem scalar_clampBall_wellPosed
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsNormalScalarBrownian ℱ W P)
    {α : ℝ} (hα : 1 / 2 < α) (T : ℝ≥0) {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    {y₀ : Ω → H} (hy₀_meas : StronglyMeasurable[ℱ 0] y₀) (hy₀_mem : MemLp y₀ 2 P)
    {fR σR : ℝ → H → H} {L_c M_c : ℝ}
    (hL_nn : 0 ≤ L_c) (hM_nn : 0 ≤ M_c)
    (hadm_sys : IsScalarCaratheodoryPairOn T fR σR ∧
      IsScalarMomentGrowthBoundOn P T fR σR (fun _ _ ↦ L_c) ∧
      IsScalarMomentDiffBoundOn P T fR σR (fun _ u ↦ M_c * u)) :
    (∃ y : ℝ≥0 → Ω → H, IsStochasticFractionalVolterraSolution ℱ W P α T y₀ fR σR y) ∧
    (∀ y₁ y₂ : ℝ≥0 → Ω → H,
      IsStochasticFractionalVolterraSolution ℱ W P α T y₀ fR σR y₁ →
      IsStochasticFractionalVolterraSolution ℱ W P α T y₀ fR σR y₂ →
      ∀ t ≤ T, y₁ t =ᵐ[P] y₂ t) := by
  simpa only [isStochasticFractionalVolterraSolution_iff_cylindrical] using
    cylindrical_clampBall_wellPosed (isNormalScalarBrownian_iff.mp hW)
      unitHilbertBasis hα T hy₀_meas hy₀_mem hL_nn hM_nn
      ⟨isCaratheodoryPairOn_scalarNoiseOp hadm_sys.1,
        isMomentGrowthBoundOn_scalarNoiseOp hadm_sys.2.1,
        isMomentDiffBoundOn_scalarNoiseOp hadm_sys.2.2⟩

/-- **Section 4.1 (Radius-$R$ ball-clamped $3$-component cylindrical stochastic fractional-order
Newton–Leipnik system, Eqs. (4.5)–(4.6))**: global existence and uniqueness on
`EuclideanSpace ℝ (Fin 3)` for every $\alpha > 1/2$, $T \ge 0$, $R > 0$, and parameters
$\beta, \rho, \mu \in \mathbb{R}$, driven by an independent $3$-component cylindrical Brownian
motion $W = (w_1, w_2, w_3)$ with diagonal diffusion operator `newtonLeipnikNoiseOp`. -/
theorem newtonLeipnik_ballClamped_wellPosed
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin 3 → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsNormalCylindricalBrownian ℱ W P)
    {α : ℝ} (hα : 1 / 2 < α) (T : ℝ≥0) (β ρ μ R : ℝ) (hR : 0 < R)
    {y₀ : Ω → EuclideanSpace ℝ (Fin 3)}
    (hy₀_meas : StronglyMeasurable[ℱ 0] y₀) (hy₀_mem : MemLp y₀ 2 P) :
    let b3 : HilbertBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) :=
      (EuclideanSpace.basisFun (Fin 3) ℝ).toHilbertBasis
    let fR : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
      fun _ x ↦ newtonLeipnikDrift β ρ (ProbabilityTheory.clampBall R x)
    let σR : ℝ → EuclideanSpace ℝ (Fin 3) →
        (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) :=
      fun _ x ↦ newtonLeipnikNoiseOp μ (ProbabilityTheory.clampBall R x)
    (∃ y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 3),
      IsStochasticFractionalVolterraCylindricalSolution ℱ W b3 P α T y₀ fR σR y) ∧
    (∀ y₁ y₂ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 3),
      IsStochasticFractionalVolterraCylindricalSolution ℱ W b3 P α T y₀ fR σR y₁ →
      IsStochasticFractionalVolterraCylindricalSolution ℱ W b3 P α T y₀ fR σR y₂ →
      ∀ t ≤ T, y₁ t =ᵐ[P] y₂ t) := by
  let _ : IsProbabilityMeasure P := hW.isProbabilityMeasure
  exact cylindrical_clampBall_wellPosed hW (EuclideanSpace.basisFun (Fin 3) ℝ).toHilbertBasis
    hα T hy₀_meas hy₀_mem (by rw [newtonLeipnikGrowthConst_def]; positivity)
    (by rw [newtonLeipnikDiffConst_def]; positivity)
    (newtonLeipnik_ballClamped_admissible P (T : ℝ) β ρ μ R hR)

/-- **Section 4.1 (Scalar-noise corollary)**: global existence and uniqueness for the radius-$R$
ball-clamped stochastic fractional-order Newton–Leipnik system driven by a single common scalar
Brownian motion $W$ ($w_1 = w_2 = w_3 = W$). -/
theorem newtonLeipnik_ballClamped_scalar_wellPosed
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsNormalScalarBrownian ℱ W P)
    {α : ℝ} (hα : 1 / 2 < α) (T : ℝ≥0) (β ρ μ R : ℝ) (hR : 0 < R)
    {y₀ : Ω → EuclideanSpace ℝ (Fin 3)}
    (hy₀_meas : StronglyMeasurable[ℱ 0] y₀) (hy₀_mem : MemLp y₀ 2 P) :
    let fR : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
      fun _ x ↦ newtonLeipnikDrift β ρ (ProbabilityTheory.clampBall R x)
    let σR : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
      fun _ x ↦ newtonLeipnikNoise μ (ProbabilityTheory.clampBall R x)
    (∃ y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 3),
      IsStochasticFractionalVolterraSolution ℱ W P α T y₀ fR σR y) ∧
    (∀ y₁ y₂ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 3),
      IsStochasticFractionalVolterraSolution ℱ W P α T y₀ fR σR y₁ →
      IsStochasticFractionalVolterraSolution ℱ W P α T y₀ fR σR y₂ →
      ∀ t ≤ T, y₁ t =ᵐ[P] y₂ t) := by
  let _ : IsProbabilityMeasure P := (isNormalScalarBrownian_iff.mp hW).isProbabilityMeasure
  exact scalar_clampBall_wellPosed hW hα T hy₀_meas hy₀_mem
    (by rw [newtonLeipnikGrowthConst_def]; positivity)
    (by rw [newtonLeipnikDiffConst_def]; positivity)
    (newtonLeipnik_ballClamped_scalar_admissible P (T : ℝ) β ρ μ R hR)

/-- **Section 4.2 (Radius-$R$ ball-clamped $3$-component cylindrical stochastic fractional-order
Lorenz system, Eqs. (4.8)–(4.9))**: global existence and uniqueness on
`EuclideanSpace ℝ (Fin 3)` for every $\alpha > 1/2$, $T \ge 0$, $R > 0$, and parameters
$a, b, c, \mu \in \mathbb{R}$, driven by an independent $3$-component cylindrical Brownian motion
$W = (w_1, w_2, w_3)$ with diagonal diffusion operator `lorenzNoiseOp`. -/
theorem lorenz_ballClamped_wellPosed
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin 3 → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsNormalCylindricalBrownian ℱ W P)
    {α : ℝ} (hα : 1 / 2 < α) (T : ℝ≥0) (a b c μ R : ℝ) (hR : 0 < R)
    {y₀ : Ω → EuclideanSpace ℝ (Fin 3)}
    (hy₀_meas : StronglyMeasurable[ℱ 0] y₀) (hy₀_mem : MemLp y₀ 2 P) :
    let b3 : HilbertBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) :=
      (EuclideanSpace.basisFun (Fin 3) ℝ).toHilbertBasis
    let fR : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
      fun _ x ↦ lorenzDrift a b c (ProbabilityTheory.clampBall R x)
    let σR : ℝ → EuclideanSpace ℝ (Fin 3) →
        (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) :=
      fun _ x ↦ lorenzNoiseOp μ (ProbabilityTheory.clampBall R x)
    (∃ y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 3),
      IsStochasticFractionalVolterraCylindricalSolution ℱ W b3 P α T y₀ fR σR y) ∧
    (∀ y₁ y₂ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 3),
      IsStochasticFractionalVolterraCylindricalSolution ℱ W b3 P α T y₀ fR σR y₁ →
      IsStochasticFractionalVolterraCylindricalSolution ℱ W b3 P α T y₀ fR σR y₂ →
      ∀ t ≤ T, y₁ t =ᵐ[P] y₂ t) := by
  let _ : IsProbabilityMeasure P := hW.isProbabilityMeasure
  exact cylindrical_clampBall_wellPosed hW (EuclideanSpace.basisFun (Fin 3) ℝ).toHilbertBasis
    hα T hy₀_meas hy₀_mem (by rw [lorenzGrowthConst_def]; positivity)
    (by rw [lorenzDiffConst_def]; positivity)
    (lorenz_ballClamped_admissible P (T : ℝ) a b c μ R hR)

/-- **Section 4.2 (Scalar-noise corollary)**: global existence and uniqueness for the radius-$R$
ball-clamped stochastic fractional-order Lorenz system driven by a single common scalar Brownian
motion $W$ ($w_1 = w_2 = w_3 = W$). -/
theorem lorenz_ballClamped_scalar_wellPosed
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsNormalScalarBrownian ℱ W P)
    {α : ℝ} (hα : 1 / 2 < α) (T : ℝ≥0) (a b c μ R : ℝ) (hR : 0 < R)
    {y₀ : Ω → EuclideanSpace ℝ (Fin 3)}
    (hy₀_meas : StronglyMeasurable[ℱ 0] y₀) (hy₀_mem : MemLp y₀ 2 P) :
    let fR : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
      fun _ x ↦ lorenzDrift a b c (ProbabilityTheory.clampBall R x)
    let σR : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
      fun _ x ↦ lorenzNoise μ (ProbabilityTheory.clampBall R x)
    (∃ y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 3),
      IsStochasticFractionalVolterraSolution ℱ W P α T y₀ fR σR y) ∧
    (∀ y₁ y₂ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 3),
      IsStochasticFractionalVolterraSolution ℱ W P α T y₀ fR σR y₁ →
      IsStochasticFractionalVolterraSolution ℱ W P α T y₀ fR σR y₂ →
      ∀ t ≤ T, y₁ t =ᵐ[P] y₂ t) := by
  let _ : IsProbabilityMeasure P := (isNormalScalarBrownian_iff.mp hW).isProbabilityMeasure
  exact scalar_clampBall_wellPosed hW hα T hy₀_meas hy₀_mem
    (by rw [lorenzGrowthConst_def]; positivity)
    (by rw [lorenzDiffConst_def]; positivity)
    (lorenz_ballClamped_scalar_admissible P (T : ℝ) a b c μ R hR)

private lemma isStochasticFractionalVolterraCylindricalSolution_clampBall_of_norm_le
    {Ω U κ H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ℱ : Filtration ℝ≥0 mΩ} {W : κ → ℝ≥0 → Ω → ℝ} {e : HilbertBasis κ ℝ U}
    {P : Measure Ω} [IsProbabilityMeasure P] {α : ℝ} {T : ℝ≥0} {y₀ : Ω → H}
    {F : H → H} {S : H → (U →L[ℝ] H)} {R : ℝ} {y : ℝ≥0 → Ω → H}
    (hcaraR : IsCaratheodoryPairOn T (fun _ x ↦ F (ProbabilityTheory.clampBall R x))
      (fun _ x ↦ S (ProbabilityTheory.clampBall R x)))
    (hsol : IsStochasticFractionalVolterraCylindricalSolution ℱ W e P α T y₀
      (fun _ x ↦ F x) (fun _ x ↦ S x) y)
    (hball : ∀ t ≤ T, ∀ᵐ ω ∂P, ‖y t ω‖ ≤ R) :
    IsStochasticFractionalVolterraCylindricalSolution ℱ W e P α T y₀
      (fun _ x ↦ F (ProbabilityTheory.clampBall R x))
      (fun _ x ↦ S (ProbabilityTheory.clampBall R x)) y := by
  obtain ⟨hy_prog, I, hI_wien, h_eq⟩ :=
    isStochasticFractionalVolterraCylindricalSolution_iff.mp hsol
  let φ : ℝ≥0 → Ω → ℝ := fun t ω ↦ if ‖y t ω‖ ≤ R then 0 else 1
  have hφ_prog : IsStronglyProgressiveOn ℱ T φ := fun t ht ↦ by
    have hnorm := ((isL2ProgressiveOn_iff.mp hy_prog).1 t ht).norm
    exact (Measurable.ite (hnorm.measurable measurableSet_Iic)
      measurable_const measurable_const).stronglyMeasurable
  have hφ_nn : ∀ s ω, 0 ≤ φ s ω := fun _ _ ↦ by dsimp only [φ]; split_ifs <;> norm_num
  have hφ_ae_zero : ∀ s ∈ Icc (0 : ℝ) T, (fun ω ↦ φ s.toNNReal ω) =ᵐ[P] 0 := fun s hs ↦
    (hball s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hs.2)).mono fun ω hω ↦ by simp [φ, hω]
  have hφ_s_zero : ∀ s ∈ Icc (0 : ℝ) T, ∫ ω, φ s.toNNReal ω ∂P = 0 := fun s hs ↦
    (integral_congr_ae (hφ_ae_zero s hs)).trans (integral_zero _ _)
  obtain ⟨hprod, hω_int, hswap_int⟩ := prod_integrable_of_stronglyProgressiveOn_nonneg hφ_prog
    hφ_nn (fun s hs ↦ (integrable_zero _ _ P).congr (hφ_ae_zero s hs).symm)
    (integrableOn_zero.congr_fun (fun s hs ↦ (hφ_s_zero s hs).symm) measurableSet_Icc)
  have houter_zero : ∫ ω, (∫ s in Icc (0 : ℝ) T, φ s.toNNReal ω) ∂P = 0 := by
    rw [← integral_integral_swap hprod]
    exact (setIntegral_congr_fun measurableSet_Icc hφ_s_zero).trans (integral_zero _ _)
  have hω_ae_zero : ∀ᵐ ω ∂P, ∫ s in Icc (0 : ℝ) T, φ s.toNNReal ω = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦
      setIntegral_nonneg measurableSet_Icc fun _ _ ↦ hφ_nn _ _) hswap_int).mp houter_zero
  have hball_ae : ∀ᵐ ω ∂P, ∀ᵐ s ∂(volume.restrict (Icc (0 : ℝ) T)), ‖y s.toNNReal ω‖ ≤ R := by
    filter_upwards [hω_int, hω_ae_zero] with ω h1 h2
    have h3 := (integral_eq_zero_iff_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Icc fun _ _ ↦ hφ_nn _ _) h1).mp h2
    refine h3.mono fun s hs ↦ ?_; by_contra hlt; simp [φ, hlt] at hs
  let fR : ℝ → H → H := fun _ x ↦ F (ProbabilityTheory.clampBall R x)
  let σR : ℝ → H → (U →L[ℝ] H) := fun _ x ↦ S (ProbabilityTheory.clampBall R x)
  have hcaraR' := isCaratheodoryPairOn_iff.mp hcaraR
  have hσR_prog := comp_caratheodory_isStronglyProgressiveOn_target
    hcaraR'.2.1 hcaraR'.2.2.2.1 (isL2ProgressiveOn_iff.mp hy_prog).1
  refine isStochasticFractionalVolterraCylindricalSolution_iff.mpr
    ⟨hy_prog, I, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have hΦ_prog : IsStronglyProgressiveOn ℱ T (volterraDiffusionOpIntegrand α σR y t) := by
      intro r hr
      let mP : MeasurableSpace (Iic r × Ω) := Subtype.instMeasurableSpace.prod (ℱ r)
      have hfst : @Measurable (Iic r × Ω) ℝ≥0 mP _ (fun p : Iic r × Ω ↦ p.1.val) :=
        measurable_subtype_coe.comp (@measurable_fst (Iic r) Ω _ (ℱ r))
      have hsc : @Measurable (Iic r × Ω) ℝ mP _ (fun p ↦ if (p.1.val : ℝ) < (t : ℝ) then
          ((t : ℝ) - (p.1.val : ℝ)) ^ (α - 1) / Real.Gamma α else 0) :=
        Measurable.ite (MeasurableSet.preimage measurableSet_Iio
            (NNReal.continuous_coe.measurable.comp hfst))
          (((measurable_const.sub (NNReal.continuous_coe.measurable.comp hfst)).pow_const
            (α - 1)).div_const _)
          measurable_const
      have heq : (fun p : Iic r × Ω ↦ volterraDiffusionOpIntegrand α σR y t p.1 p.2) =
          fun p : Iic r × Ω ↦ (if (p.1.val : ℝ) < (t : ℝ) then
            ((t : ℝ) - (p.1.val : ℝ)) ^ (α - 1) / Real.Gamma α else 0) •
            σR (p.1 : ℝ) (y p.1 p.2) := by
        ext p; simp [volterraDiffusionOpIntegrand_def]
      rw [heq]; exact hsc.stronglyMeasurable.smul (hσR_prog r hr)
    have hΦ_hs : ∀ s ≤ T, ∀ ω, (volterraDiffusionOpIntegrand α σR y t s ω).IsHilbertSchmidt := by
      intro s hs ω; rw [volterraDiffusionOpIntegrand_def]; split_ifs
      · exact (hcaraR'.2.2.2.2 (s : ℝ) ⟨s.coe_nonneg, NNReal.coe_le_coe.mpr hs⟩ (y s ω)).smul _
      · exact ContinuousLinearMap.isHilbertSchmidt_zero
    refine (hI_wien t ht).congr_integrand_ae hΦ_prog hΦ_hs (hball_ae.mono fun ω hω ↦ hω.mono ?_)
    intro s hs; simp only [volterraDiffusionOpIntegrand_def]
    split_ifs <;> simp [ProbabilityTheory.clampBall_def, hs]
  · have hsub : Ioo (0 : ℝ) t ⊆ Icc (0 : ℝ) T :=
      Ioo_subset_Icc_self.trans (Icc_subset_Icc_right (NNReal.coe_le_coe.mpr ht))
    have hdrift_ae : driftVolterra α (fun _ x ↦ F x) y t =ᵐ[P] driftVolterra α fR y t := by
      filter_upwards [hball_ae] with ω hω
      simp only [driftVolterra_def, riemannLiouvilleIntegral_zero_base_eq, fR]; congr 1
      refine integral_congr_ae ((ae_restrict_of_ae_restrict_of_subset hsub hω).mono fun s hs ↦ ?_)
      dsimp only; simp [ProbabilityTheory.clampBall_def, hs]
    filter_upwards [h_eq t ht, hdrift_ae] with ω h1 h2; rw [h1, h2]

/-- **Section 4.1 (Unclamped Newton–Leipnik uniqueness inside a radius-$R$ ball)**:
any two cylindrical solutions of the unclamped stochastic fractional-order Newton–Leipnik system
(Eqs. (4.5)–(4.6)) that remain inside the closed ball $\|y(t)\| \le R$ almost surely on $[0, T]$
agree almost surely at every $t \in [0, T]$. -/
theorem newtonLeipnik_unclamped_unique_on_ball
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin 3 → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsNormalCylindricalBrownian ℱ W P)
    {α : ℝ} (hα : 1 / 2 < α) (T : ℝ≥0) (β ρ μ R : ℝ) (hR : 0 < R)
    {y₀ : Ω → EuclideanSpace ℝ (Fin 3)}
    (hy₀_meas : StronglyMeasurable[ℱ 0] y₀) (hy₀_mem : MemLp y₀ 2 P)
    (y₁ y₂ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 3))
    (hsol₁ : IsStochasticFractionalVolterraCylindricalSolution ℱ W
      (EuclideanSpace.basisFun (Fin 3) ℝ).toHilbertBasis P α T y₀
      (fun _ x ↦ newtonLeipnikDrift β ρ x) (fun _ x ↦ newtonLeipnikNoiseOp μ x) y₁)
    (hsol₂ : IsStochasticFractionalVolterraCylindricalSolution ℱ W
      (EuclideanSpace.basisFun (Fin 3) ℝ).toHilbertBasis P α T y₀
      (fun _ x ↦ newtonLeipnikDrift β ρ x) (fun _ x ↦ newtonLeipnikNoiseOp μ x) y₂)
    (hball₁ : ∀ t ≤ T, ∀ᵐ ω ∂P, ‖y₁ t ω‖ ≤ R)
    (hball₂ : ∀ t ≤ T, ∀ᵐ ω ∂P, ‖y₂ t ω‖ ≤ R) :
    ∀ t ≤ T, y₁ t =ᵐ[P] y₂ t := by
  let _ : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have hcara := (newtonLeipnik_ballClamped_admissible P (T : ℝ) β ρ μ R hR).1
  exact (newtonLeipnik_ballClamped_wellPosed hW hα T β ρ μ R hR hy₀_meas hy₀_mem).2 y₁ y₂
    (isStochasticFractionalVolterraCylindricalSolution_clampBall_of_norm_le hcara hsol₁ hball₁)
    (isStochasticFractionalVolterraCylindricalSolution_clampBall_of_norm_le hcara hsol₂ hball₂)

/-- **Section 4.2 (Unclamped Lorenz uniqueness inside a radius-$R$ ball)**:
any two cylindrical solutions of the unclamped stochastic fractional-order Lorenz system
(Eqs. (4.8)–(4.9)) that remain inside the closed ball $\|y(t)\| \le R$ almost surely on $[0, T]$
agree almost surely at every $t \in [0, T]$. -/
theorem lorenz_unclamped_unique_on_ball
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin 3 → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsNormalCylindricalBrownian ℱ W P)
    {α : ℝ} (hα : 1 / 2 < α) (T : ℝ≥0) (a b c μ R : ℝ) (hR : 0 < R)
    {y₀ : Ω → EuclideanSpace ℝ (Fin 3)}
    (hy₀_meas : StronglyMeasurable[ℱ 0] y₀) (hy₀_mem : MemLp y₀ 2 P)
    (y₁ y₂ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 3))
    (hsol₁ : IsStochasticFractionalVolterraCylindricalSolution ℱ W
      (EuclideanSpace.basisFun (Fin 3) ℝ).toHilbertBasis P α T y₀
      (fun _ x ↦ lorenzDrift a b c x) (fun _ x ↦ lorenzNoiseOp μ x) y₁)
    (hsol₂ : IsStochasticFractionalVolterraCylindricalSolution ℱ W
      (EuclideanSpace.basisFun (Fin 3) ℝ).toHilbertBasis P α T y₀
      (fun _ x ↦ lorenzDrift a b c x) (fun _ x ↦ lorenzNoiseOp μ x) y₂)
    (hball₁ : ∀ t ≤ T, ∀ᵐ ω ∂P, ‖y₁ t ω‖ ≤ R)
    (hball₂ : ∀ t ≤ T, ∀ᵐ ω ∂P, ‖y₂ t ω‖ ≤ R) :
    ∀ t ≤ T, y₁ t =ᵐ[P] y₂ t := by
  let _ : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have hcara := (lorenz_ballClamped_admissible P (T : ℝ) a b c μ R hR).1
  exact (lorenz_ballClamped_wellPosed hW hα T a b c μ R hR hy₀_meas hy₀_mem).2 y₁ y₂
    (isStochasticFractionalVolterraCylindricalSolution_clampBall_of_norm_le hcara hsol₁ hball₁)
    (isStochasticFractionalVolterraCylindricalSolution_clampBall_of_norm_le hcara hsol₂ hball₂)

/-- **Counterexample for Section 4, Eq. (4.3) (`arXiv:1611.07618v1`)**:
With the printed minus sign before $(n - j)^{\alpha + 1}$ in the interior fractional Adams
corrector weight
$a_{j, n+1} = (n - j + 2)^{\alpha + 1} - (n - j)^{\alpha + 1} - 2(n - j + 1)^{\alpha + 1}$
($1 \le j \le n$), for $\alpha = 1$ and $n = 2$ the quadrature sum $1 + \sum_{j=0}^2 a_{j, 3}$
equals $4$ instead of the exact consistency identity $(\alpha + 1)(n + 1)^\alpha = 6$
(`one_add_sum_adamsCorrectorWeight`). -/
theorem errata_eq_4_3_adams_weight_counterexample :
    let α : ℝ := 1
    let n : ℕ := 2
    let aPrinted (j : ℕ) : ℝ :=
      if j = 0 then (n : ℝ) ^ (α + 1) - ((n : ℝ) - α) * ((n : ℝ) + 1) ^ α
      else if j ≤ n then
        ((n - j + 2 : ℕ) : ℝ) ^ (α + 1) - ((n - j : ℕ) : ℝ) ^ (α + 1) -
          2 * ((n - j + 1 : ℕ) : ℝ) ^ (α + 1)
      else if j = n + 1 then 1 else 0
    1 + (∑ j ∈ Finset.range (n + 1), aPrinted j) ≠ (α + 1) * ((n + 1 : ℕ) : ℝ) ^ α := by
  intro α n aPrinted; dsimp only [aPrinted, α, n]; rw [show (2 + 1 : ℕ) = 3 by rfl]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]; norm_num

end ConcreteApplications

end Papers.arxiv_1611_07618
