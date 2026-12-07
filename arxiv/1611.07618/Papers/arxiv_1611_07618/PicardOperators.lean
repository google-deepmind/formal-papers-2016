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

public import Papers.arxiv_1611_07618.ExistenceUniqueness
public import Papers.arxiv_1611_07618.ComparisonLemmas

import Mathlib.Analysis.MeanInequalities

/-!
# Section 3 (Part II): Volterra Difference Estimates and Osgood Comparison

Formalizes the difference estimates for the Volterra drift and stochastic diffusion operators,
the admissible Osgood Volterra modulus predicate `IsAdmissibleVolterraModulus` (covering both
Lipschitz moduli and concave log-power Osgood moduli `logPowModulus θ`), and the unified
singular/regular Osgood comparison zero lemma `volterra_osgood_comparison_zero` for Section 3
(Remark 3.1, Lemma 3.4, and Theorem 3.1) of Guang-an Zou and Bo Wang, *On the study of
stochastic fractional-order differential equation systems* (`arXiv:1611.07618v1`), in Lean with
standard axioms:

1. **Volterra operator difference bounds**: `driftVolterra_sub_norm_sq_le_cylindrical`,
   `driftVolterra_sub_norm_sq_le`, `noiseVolterra_sub_norm_sq_le_cylindrical`, and
   `noiseVolterra_sub_norm_sq_le`.
2. **Admissible Osgood Volterra moduli**: `IsAdmissibleVolterraModulus`,
   `isAdmissibleVolterraModulus_of_lipschitz`, and `isAdmissibleVolterraModulus_of_logPowModulus`.
3. **Unified singular/regular Volterra Osgood comparison (`volterra_osgood_comparison_zero`)**:
   proves that any non-negative continuous function $z$ on $[0, T]$ satisfying
   $$z(t) \le C_1 \int_0^t m(s)\rho(z(s))\,\mathrm{d}s
   + C_2 \int_0^t (t - s)^{2\alpha - 2} m(s)\rho(z(s))\,\mathrm{d}s$$
   vanishes identically on $[0, T]$ for all $\alpha > 1/2$, handling $\alpha \ge 1$ directly via
   `eq_zero_of_volterra_osgood_bound` and $\alpha \in (1/2, 1)$ via $L^q$ ($q > (2\alpha - 1)^{-1}$)
   Hölder transformation (`singular_volterra_rpow_le_of_lt`).

## Main declarations

- `Papers.arxiv_1611_07618.driftVolterra_sub_norm_sq_le_cylindrical`,
  `Papers.arxiv_1611_07618.driftVolterra_sub_norm_sq_le`,
  `Papers.arxiv_1611_07618.noiseVolterra_sub_norm_sq_le_cylindrical`,
  `Papers.arxiv_1611_07618.noiseVolterra_sub_norm_sq_le`
- `Papers.arxiv_1611_07618.IsAdmissibleVolterraModulus`,
  `Papers.arxiv_1611_07618.isAdmissibleVolterraModulus_of_lipschitz`,
  `Papers.arxiv_1611_07618.isAdmissibleVolterraModulus_of_logPowModulus`
- `Papers.arxiv_1611_07618.volterra_osgood_comparison_zero`

## Source correspondence

- Section 3, Remark 3.1 and Eqs. (3.1)–(3.3) (`SFOCS.tex`, lines 182–207):
  `IsAdmissibleVolterraModulus`, `isAdmissibleVolterraModulus_of_lipschitz`,
  `isAdmissibleVolterraModulus_of_logPowModulus`.
- Section 3, Eqs. (3.16)–(3.20) (`SFOCS.tex`, lines 296–331):
  `driftVolterra_sub_norm_sq_le_cylindrical`, `driftVolterra_sub_norm_sq_le`,
  `noiseVolterra_sub_norm_sq_le_cylindrical`, `noiseVolterra_sub_norm_sq_le`,
  `volterra_osgood_comparison_zero`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology InnerProductSpace

namespace Papers.arxiv_1611_07618

section OperatorDifferences

variable {Ω H : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Second-moment $L^2(\Omega, H)$ difference bound for the deterministic fractional Volterra
drift operator `driftVolterra α f` on $[0, T]$ under cylindrical Carathéodory hypotheses. -/
theorem driftVolterra_sub_norm_sq_le_cylindrical
    {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {α : ℝ} (hα : 1 / 2 < α) {T : ℝ≥0} {a b : ℝ}
    {f : ℝ → H → H} {σ : ℝ → H → (U →L[ℝ] H)} {L : ℝ → ℝ → ℝ}
    (hcara : IsCaratheodoryPairOn T f σ)
    (hgrowth : IsMomentGrowthBoundOn P T f σ L)
    (hL_bd : ∀ t ∈ Icc (0 : ℝ) T, ∀ u ≥ 0, 0 ≤ L t u ∧ L t u ≤ a + b * u)
    {y₁ y₂ : ℝ≥0 → Ω → H}
    (hy₁ : IsL2ProgressiveOn ℱ P T y₁) (hy₂ : IsL2ProgressiveOn ℱ P T y₂) :
    ∀ t ≤ T,
      Integrable (fun ω ↦ ‖driftVolterra α f y₁ t ω - driftVolterra α f y₂ t ω‖ ^ 2) P ∧
      ∫ ω, ‖driftVolterra α f y₁ t ω - driftVolterra α f y₂ t ω‖ ^ 2 ∂P ≤
        volterraKernelConst α T *
          ∫ s in Ioo (0 : ℝ) t, (∫ ω, ‖f s (y₁ s.toNNReal ω) - f s (y₂ s.toNNReal ω)‖ ^ 2 ∂P) := by
  have hG_pos : 0 < Real.Gamma α := Real.Gamma_pos_of_pos (by linarith)
  obtain ⟨_, _, hf₁_prog, _, hpt₁, hf₁_s_int, _⟩ :=
    caratheodory_comp_moment_props_cylindrical hcara hgrowth hL_bd hy₁
  obtain ⟨_, _, hf₂_prog, _, hpt₂, hf₂_s_int, _⟩ :=
    caratheodory_comp_moment_props_cylindrical hcara hgrowth hL_bd hy₂
  let g₁ : ℝ≥0 → Ω → H := fun s ω ↦ f (s : ℝ) (y₁ s ω)
  let g₂ : ℝ≥0 → Ω → H := fun s ω ↦ f (s : ℝ) (y₂ s ω)
  let dg : ℝ≥0 → Ω → H := fun s ω ↦ g₁ s ω - g₂ s ω
  have hdg_prog : IsStronglyProgressiveOn ℱ T dg := hf₁_prog.sub hf₂_prog
  obtain ⟨_, hg₁_ae, _⟩ :=
    prod_integrable_of_stronglyProgressiveOn hf₁_prog
      (fun s hs ↦ by simpa only [Real.coe_toNNReal s hs.1] using (hpt₁ s hs).1)
      (hf₁_s_int.congr_fun (fun s hs ↦ by dsimp only [g₁]; rw [Real.coe_toNNReal s hs.1])
        measurableSet_Icc)
  obtain ⟨_, hg₂_ae, _⟩ :=
    prod_integrable_of_stronglyProgressiveOn hf₂_prog
      (fun s hs ↦ by simpa only [Real.coe_toNNReal s hs.1] using (hpt₂ s hs).1)
      (hf₂_s_int.congr_fun (fun s hs ↦ by dsimp only [g₂]; rw [Real.coe_toNNReal s hs.1])
        measurableSet_Icc)
  have hdg_pt_int : ∀ s ∈ Icc (0 : ℝ) T, Integrable (fun ω ↦ ‖dg s.toNNReal ω‖ ^ 2) P := by
    intro s hs
    have hcoe : (s.toNNReal : ℝ) = s := Real.coe_toNNReal s hs.1
    have hs_le : s.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr hs.2
    have hsm : AEStronglyMeasurable (fun ω ↦ ‖dg s.toNNReal ω‖ ^ 2) P :=
      ((((hdg_prog s.toNNReal hs_le).comp_measurable
        ((measurable_const (a := (⟨s.toNNReal, le_rfl⟩ : Iic s.toNNReal))).prodMk
          measurable_id)).norm.pow 2).mono (ℱ.le s.toNNReal)).aestronglyMeasurable
    refine (((hpt₁ s hs).1.add (hpt₂ s hs).1).const_mul 2).mono' hsm
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    dsimp only [Pi.add_apply, dg, g₁, g₂]; rw [hcoe]
    have hsub := norm_sub_le (f s (y₁ s.toNNReal ω)) (f s (y₂ s.toNNReal ω))
    have h1 : ‖f s (y₁ s.toNNReal ω) - f s (y₂ s.toNNReal ω)‖ ^ 2 ≤
        (‖f s (y₁ s.toNNReal ω)‖ + ‖f s (y₂ s.toNNReal ω)‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hsub 2
    nlinarith [sq_nonneg (‖f s (y₁ s.toNNReal ω)‖ - ‖f s (y₂ s.toNNReal ω)‖)]
  have hdg_s_int :
      IntegrableOn (fun s : ℝ ↦ ∫ ω, ‖dg s.toNNReal ω‖ ^ 2 ∂P) (Icc (0 : ℝ) T) := by
    have hsq_prog : IsStronglyProgressiveOn ℱ T (fun s ω ↦ ‖dg s ω‖ ^ 2) :=
      fun r hr ↦ ((hdg_prog r hr).norm).pow 2
    have hsm : AEStronglyMeasurable (fun s : ℝ ↦ ∫ ω, ‖dg s.toNNReal ω‖ ^ 2 ∂P)
        (volume.restrict (Icc (0 : ℝ) T)) := by
      have h1 : AEStronglyMeasurable
          (fun s : ℝ ↦ ∫ ω, Set.indicator (Icc (0 : ℝ) T)
            (fun r ↦ ‖dg r.toNNReal ω‖ ^ 2) s ∂P)
          (volume.restrict (Icc (0 : ℝ) T)) :=
        ((hsq_prog.stronglyMeasurable_indicator_Icc.integral_prod_right'
          (ν := P)).aestronglyMeasurable).restrict
      exact h1.congr (ae_restrict_of_forall_mem measurableSet_Icc fun s hs ↦
        integral_congr_ae (Eventually.of_forall fun ω ↦ by
          dsimp only; rw [Set.indicator_of_mem hs]))
    refine ((hf₁_s_int.add hf₂_s_int).const_mul 2).mono' hsm
      (ae_restrict_of_forall_mem measurableSet_Icc fun s hs ↦ ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
    dsimp only [Pi.add_apply]
    rw [← integral_add (hpt₁ s hs).1 (hpt₂ s hs).1, ← integral_const_mul]
    refine integral_mono (hdg_pt_int s hs) (((hpt₁ s hs).1.add (hpt₂ s hs).1).const_mul 2)
      fun ω ↦ ?_
    dsimp only [Pi.add_apply, dg, g₁, g₂]; rw [Real.coe_toNNReal s hs.1]
    have hsub := norm_sub_le (f s (y₁ s.toNNReal ω)) (f s (y₂ s.toNNReal ω))
    nlinarith [sq_nonneg (‖f s (y₁ s.toNNReal ω)‖ - ‖f s (y₂ s.toNNReal ω)‖),
      norm_nonneg (f s (y₁ s.toNNReal ω) - f s (y₂ s.toNNReal ω)), hsub]
  obtain ⟨hdg_prod, hdg_ae, hdg_ω_int⟩ :=
    prod_integrable_of_stronglyProgressiveOn hdg_prog hdg_pt_int hdg_s_int
  have hdg_prod' : Integrable (fun p : ℝ × Ω ↦ ‖f p.1 (y₁ p.1.toNNReal p.2) -
      f p.1 (y₂ p.1.toNNReal p.2)‖ ^ 2) ((volume.restrict (Icc (0 : ℝ) T)).prod P) := by
    refine hdg_prod.congr ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)]
      with p hp
    dsimp only [dg, g₁, g₂]; rw [Real.coe_toNNReal p.1 hp.1]
  have hmeas_slice (h : ℝ≥0 → Ω → H) (hh_prog : IsStronglyProgressiveOn ℱ T h) (ω : Ω) :
      AEStronglyMeasurable (fun s : ℝ ↦ h s.toNNReal ω)
        (volume.restrict (Icc (0 : ℝ) T)) := by
    have hsm : StronglyMeasurable
        (fun s : ℝ ↦ (Icc (0 : ℝ) T).indicator (fun r ↦ h r.toNNReal ω) s) :=
      (hh_prog.stronglyMeasurable_indicator_Icc).comp_measurable measurable_prodMk_right
    exact hsm.aestronglyMeasurable.congr (ae_restrict_of_forall_mem measurableSet_Icc fun s hs ↦
      Set.indicator_of_mem hs _)
  obtain ⟨d₁, hd₁_prog, hd₁_eq, _⟩ :=
    driftVolterra_props_cylindrical hα hcara hgrowth hL_bd hy₁
  obtain ⟨d₂, hd₂_prog, hd₂_eq, _⟩ :=
    driftVolterra_props_cylindrical hα hcara hgrowth hL_bd hy₂
  intro t ht
  have hsub : Ioo (0 : ℝ) t ⊆ Icc (0 : ℝ) T :=
    Ioo_subset_Icc_self.trans (Icc_subset_Icc_right (NNReal.coe_le_coe.mpr ht))
  have hm₁ (ω : Ω) : AEStronglyMeasurable (fun s : ℝ ↦ f s (y₁ s.toNNReal ω))
      (volume.restrict (Ioo (0 : ℝ) t)) :=
    ((hmeas_slice g₁ hf₁_prog ω).mono_set hsub).congr
      (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ by
        dsimp only [g₁]; rw [Real.coe_toNNReal s hs.1.le])
  have hm₂ (ω : Ω) : AEStronglyMeasurable (fun s : ℝ ↦ f s (y₂ s.toNNReal ω))
      (volume.restrict (Ioo (0 : ℝ) t)) :=
    ((hmeas_slice g₂ hf₂_prog ω).mono_set hsub).congr
      (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ by
        dsimp only [g₂]; rw [Real.coe_toNNReal s hs.1.le])
  have hae_le : ∀ᵐ ω ∂P,
      ‖driftVolterra α f y₁ t ω - driftVolterra α f y₂ t ω‖ ^ 2 ≤
        volterraKernelConst α T *
          ∫ s in Ioo (0 : ℝ) t, ‖f s (y₁ s.toNNReal ω) - f s (y₂ s.toNNReal ω)‖ ^ 2 := by
    filter_upwards [hg₁_ae, hg₂_ae, hdg_ae] with ω h1 h2 h12
    have h1' : IntegrableOn (fun s : ℝ ↦ ‖f s (y₁ s.toNNReal ω)‖ ^ 2) (Ioo (0 : ℝ) t) :=
      (h1.congr_fun (fun s hs ↦ by rw [Real.coe_toNNReal s hs.1])
        measurableSet_Icc).mono_set hsub
    have h2' : IntegrableOn (fun s : ℝ ↦ ‖f s (y₂ s.toNNReal ω)‖ ^ 2) (Ioo (0 : ℝ) t) :=
      (h2.congr_fun (fun s hs ↦ by rw [Real.coe_toNNReal s hs.1])
        measurableSet_Icc).mono_set hsub
    have h12' : IntegrableOn
        (fun s : ℝ ↦ ‖f s (y₁ s.toNNReal ω) - f s (y₂ s.toNNReal ω)‖ ^ 2) (Ioo (0 : ℝ) t) :=
      (h12.congr_fun (fun s hs ↦ by dsimp only [dg, g₁, g₂]; rw [Real.coe_toNNReal s hs.1])
        measurableSet_Icc).mono_set hsub
    have hrl₁ := (norm_riemannLiouvilleIntegral_sq_le hα
      ⟨t.coe_nonneg, NNReal.coe_le_coe.mpr ht⟩ (hm₁ ω) h1').1
    have hrl₂ := (norm_riemannLiouvilleIntegral_sq_le hα
      ⟨t.coe_nonneg, NNReal.coe_le_coe.mpr ht⟩ (hm₂ ω) h2').1
    have hrl₁₂ := (norm_riemannLiouvilleIntegral_sq_le hα
      ⟨t.coe_nonneg, NNReal.coe_le_coe.mpr ht⟩ ((hm₁ ω).sub (hm₂ ω)) h12').2
    have hdiff_eq : driftVolterra α f y₁ t ω - driftVolterra α f y₂ t ω =
        riemannLiouvilleIntegral α 0
          (fun s ↦ f s (y₁ s.toNNReal ω) - f s (y₂ s.toNNReal ω)) t := by
      have hi1 : IntegrableOn (fun s ↦ ((t : ℝ) - s) ^ (α - 1) • f s (y₁ s.toNNReal ω))
          (Ioo (0 : ℝ) t) :=
        IntegrableOn.congr_fun ((riemannLiouvilleIntegrable_iff.mp hrl₁).smul (Real.Gamma α))
          (fun s _ ↦ by
            dsimp only [Pi.smul_apply]
            rw [smul_smul, mul_div_cancel₀ _ hG_pos.ne']) measurableSet_Ioo
      have hi2 : IntegrableOn (fun s ↦ ((t : ℝ) - s) ^ (α - 1) • f s (y₂ s.toNNReal ω))
          (Ioo (0 : ℝ) t) :=
        IntegrableOn.congr_fun ((riemannLiouvilleIntegrable_iff.mp hrl₂).smul (Real.Gamma α))
          (fun s _ ↦ by
            dsimp only [Pi.smul_apply]
            rw [smul_smul, mul_div_cancel₀ _ hG_pos.ne']) measurableSet_Ioo
      rw [driftVolterra_def, driftVolterra_def,
        riemannLiouvilleIntegral_zero_base_eq, riemannLiouvilleIntegral_zero_base_eq,
        ← smul_sub, ← integral_sub hi1 hi2, riemannLiouvilleIntegral_zero_base_eq]
      congr 1; exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ (smul_sub _ _ _).symm
    rw [hdiff_eq]; exact hrl₁₂
  have hdg_ω_int' : Integrable
      (fun ω ↦ ∫ s in Icc (0 : ℝ) T, ‖f s (y₁ s.toNNReal ω) - f s (y₂ s.toNNReal ω)‖ ^ 2) P :=
    hdg_ω_int.congr (Eventually.of_forall fun ω ↦ setIntegral_congr_fun measurableSet_Icc
      fun s hs ↦ by dsimp only [dg, g₁, g₂]; rw [Real.coe_toNNReal s hs.1])
  have hrhs_int : Integrable
      (fun ω ↦ volterraKernelConst α T *
        ∫ s in Ioo (0 : ℝ) t, ‖f s (y₁ s.toNNReal ω) - f s (y₂ s.toNNReal ω)‖ ^ 2) P := by
    have hsm_r : AEStronglyMeasurable
        (fun ω ↦ ∫ s in Ioo (0 : ℝ) t, ‖f s (y₁ s.toNNReal ω) - f s (y₂ s.toNNReal ω)‖ ^ 2) P := by
      have hsq_prog : IsStronglyProgressiveOn ℱ T (fun s ω ↦ ‖dg s ω‖ ^ 2) :=
        fun r hr ↦ ((hdg_prog r hr).norm).pow 2
      have h1 : StronglyMeasurable (fun p : Ω × ℝ ↦
          (Ioo (0 : ℝ) t).indicator (fun r ↦ ‖dg r.toNNReal p.1‖ ^ 2) p.2) := by
        have heq_fn : (fun p : Ω × ℝ ↦
            (Ioo (0 : ℝ) t).indicator (fun r ↦ ‖dg r.toNNReal p.1‖ ^ 2) p.2) =
            ((Prod.snd ⁻¹' Ioo (0 : ℝ) t).indicator
              (fun p : Ω × ℝ ↦ (Icc (0 : ℝ) T).indicator
                (fun s ↦ ‖dg s.toNNReal p.1‖ ^ 2) p.2)) := by
          ext p
          by_cases hp : p.2 ∈ Ioo (0 : ℝ) t
          · simp [hp, Set.indicator_of_mem (hsub hp)]
          · simp [hp]
        rw [heq_fn]
        exact (hsq_prog.stronglyMeasurable_indicator_Icc.comp_measurable
          measurable_swap).indicator (measurableSet_Ioo.preimage measurable_snd)
      refine (StronglyMeasurable.integral_prod_right (ν := volume)
        (f := fun ω s ↦ (Ioo (0 : ℝ) t).indicator (fun r ↦ ‖dg r.toNNReal ω‖ ^ 2) s)
        h1).aestronglyMeasurable.congr (Eventually.of_forall fun ω ↦ ?_)
      dsimp only; rw [integral_indicator measurableSet_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      dsimp only [dg, g₁, g₂]; rw [Real.coe_toNNReal s hs.1.le]
    refine (hdg_ω_int'.const_mul (volterraKernelConst α T)).mono'
      (hsm_r.const_mul (volterraKernelConst α T)) (hdg_ae.mono fun ω hω ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (volterraKernelConst_nonneg hα T.coe_nonneg)
      (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _))]
    have hω' : IntegrableOn
        (fun s : ℝ ↦ ‖f s (y₁ s.toNNReal ω) - f s (y₂ s.toNNReal ω)‖ ^ 2) (Icc (0 : ℝ) T) :=
      hω.congr_fun (fun s hs ↦ by dsimp only [dg, g₁, g₂]; rw [Real.coe_toNNReal s hs.1])
        measurableSet_Icc
    exact mul_le_mul_of_nonneg_left (setIntegral_mono_set hω'
      (Eventually.of_forall fun _ ↦ sq_nonneg _) (Eventually.of_forall hsub))
      (volterraKernelConst_nonneg hα T.coe_nonneg)
  have hlhs_asm : AEStronglyMeasurable
      (fun ω ↦ ‖driftVolterra α f y₁ t ω - driftVolterra α f y₂ t ω‖ ^ 2) P := by
    have h12_mem : MemLp (fun ω ↦ d₁ t ω - d₂ t ω) 2 P :=
      ((isL2ProgressiveOn_iff.mp hd₁_prog).2.1 t ht).sub
        ((isL2ProgressiveOn_iff.mp hd₂_prog).2.1 t ht)
    refine h12_mem.norm.integrable_sq.aestronglyMeasurable.congr ?_
    filter_upwards [hd₁_eq t ht, hd₂_eq t ht] with ω h1 h2; rw [h1, h2]
  have hlhs_int :
      Integrable (fun ω ↦ ‖driftVolterra α f y₁ t ω - driftVolterra α f y₂ t ω‖ ^ 2) P :=
    hrhs_int.mono' hlhs_asm (hae_le.mono fun ω hω ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hω)
  have hprod_sub : Integrable
      (fun p : ℝ × Ω ↦ ‖f p.1 (y₁ p.1.toNNReal p.2) - f p.1 (y₂ p.1.toNNReal p.2)‖ ^ 2)
      ((volume.restrict (Ioo (0 : ℝ) t)).prod P) :=
    hdg_prod'.mono_measure (Measure.prod_mono (Measure.restrict_mono hsub le_rfl) le_rfl)
  refine ⟨hlhs_int, (integral_mono_ae hlhs_int hrhs_int hae_le).trans_eq ?_⟩
  rw [integral_const_mul,
    (integral_integral_swap
      (f := fun s ω ↦ ‖f s (y₁ s.toNNReal ω) - f s (y₂ s.toNNReal ω)‖ ^ 2) hprod_sub).symm]

/-- Second-moment $L^2(\Omega, H)$ difference bound for the deterministic fractional Volterra
drift operator `driftVolterra α f` on $[0, T]$. -/
theorem driftVolterra_sub_norm_sq_le
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {α : ℝ} (hα : 1 / 2 < α) {T : ℝ≥0} {a b : ℝ}
    {f σ : ℝ → H → H} {L : ℝ → ℝ → ℝ}
    (hcara : IsScalarCaratheodoryPairOn T f σ)
    (hgrowth : IsScalarMomentGrowthBoundOn P T f σ L)
    (hL_bd : ∀ t ∈ Icc (0 : ℝ) T, ∀ u ≥ 0, 0 ≤ L t u ∧ L t u ≤ a + b * u)
    {y₁ y₂ : ℝ≥0 → Ω → H}
    (hy₁ : IsL2ProgressiveOn ℱ P T y₁) (hy₂ : IsL2ProgressiveOn ℱ P T y₂) :
    ∀ t ≤ T,
      Integrable (fun ω ↦ ‖driftVolterra α f y₁ t ω - driftVolterra α f y₂ t ω‖ ^ 2) P ∧
      ∫ ω, ‖driftVolterra α f y₁ t ω - driftVolterra α f y₂ t ω‖ ^ 2 ∂P ≤
        volterraKernelConst α T *
          ∫ s in Ioo (0 : ℝ) t, (∫ ω, ‖f s (y₁ s.toNNReal ω) - f s (y₂ s.toNNReal ω)‖ ^ 2 ∂P) :=
  driftVolterra_sub_norm_sq_le_cylindrical hα (isCaratheodoryPairOn_scalarNoiseOp hcara)
    (isMomentGrowthBoundOn_scalarNoiseOp hgrowth) hL_bd hy₁ hy₂

/-- Exact Itô-isometry $L^2(\Omega, H)$ difference identity for the cylindrical Hilbert–Schmidt
stochastic fractional Volterra diffusion operator on $[0, T]$. -/
theorem noiseVolterra_sub_norm_sq_le_cylindrical
    {U κ : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [TopologicalSpace.SeparableSpace U]
    {ℱ : Filtration ℝ≥0 mΩ} {W : κ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsNormalCylindricalBrownian ℱ W P) (e : HilbertBasis κ ℝ U)
    {α : ℝ} {T : ℝ≥0} {f : ℝ → H → H} {σ : ℝ → H → (U →L[ℝ] H)}
    (hcara : IsCaratheodoryPairOn T f σ)
    {y₁ y₂ : ℝ≥0 → Ω → H}
    (hy₁ : IsL2ProgressiveOn ℱ P T y₁) (hy₂ : IsL2ProgressiveOn ℱ P T y₂)
    {I₁ I₂ : ℝ≥0 → ℝ≥0 → Ω → H}
    (hI₁ : ∀ t ≤ T, IsCylindricalHSWienerIntegral ℱ P W e T
      (volterraDiffusionOpIntegrand α σ y₁ t) (I₁ t))
    (hI₂ : ∀ t ≤ T, IsCylindricalHSWienerIntegral ℱ P W e T
      (volterraDiffusionOpIntegrand α σ y₂ t) (I₂ t)) :
    ∀ t ≤ T,
      Integrable (fun ω ↦ ‖I₁ t t ω - I₂ t t ω‖ ^ 2) P ∧
      ∫ ω, ‖I₁ t t ω - I₂ t t ω‖ ^ 2 ∂P =
        (Real.Gamma α ^ 2)⁻¹ *
          ∫ s in Ioo (0 : ℝ) t,
            ((t : ℝ) - s) ^ (2 * α - 2) *
              (∫ ω, (σ s (y₁ s.toNNReal ω) - σ s (y₂ s.toNNReal ω)).hilbertSchmidtNorm ^ 2 ∂P) := by
  let _ : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have hcara' := isCaratheodoryPairOn_iff.mp hcara
  have hσ₁_prog := comp_caratheodory_isStronglyProgressiveOn_target hcara'.2.1 hcara'.2.2.2.1
    (isL2ProgressiveOn_iff.mp hy₁).1
  have hσ₂_prog := comp_caratheodory_isStronglyProgressiveOn_target hcara'.2.1 hcara'.2.2.2.1
    (isL2ProgressiveOn_iff.mp hy₂).1
  have hv_prog (y : ℝ≥0 → Ω → H)
      (hσ_prog : IsStronglyProgressiveOn ℱ T (fun s ω ↦ σ (s : ℝ) (y s ω)))
      (t : ℝ≥0) : IsStronglyProgressiveOn ℱ T (volterraDiffusionOpIntegrand α σ y t) := by
    intro r hr
    let mP : MeasurableSpace (Iic r × Ω) := Subtype.instMeasurableSpace.prod (ℱ r)
    have hfst : @Measurable (Iic r × Ω) ℝ≥0 mP _ (fun p : Iic r × Ω ↦ p.1.val) :=
      measurable_subtype_coe.comp (@measurable_fst (Iic r) Ω _ (ℱ r))
    have hsc : @Measurable (Iic r × Ω) ℝ mP _
        (fun p ↦ if (p.1.val : ℝ) < (t : ℝ) then ((t : ℝ) - (p.1.val : ℝ)) ^ (α - 1) / Real.Gamma α
          else 0) :=
      Measurable.ite (MeasurableSet.preimage measurableSet_Iio
        (NNReal.continuous_coe.measurable.comp hfst))
        (((measurable_const.sub (NNReal.continuous_coe.measurable.comp hfst)).pow_const
          (α - 1)).div_const _)
        measurable_const
    have heq : (fun p : Iic r × Ω ↦ volterraDiffusionOpIntegrand α σ y t p.1 p.2) =
        fun p : Iic r × Ω ↦
          (if (p.1.val : ℝ) < (t : ℝ) then ((t : ℝ) - (p.1.val : ℝ)) ^ (α - 1) / Real.Gamma α
            else 0) • σ (p.1 : ℝ) (y p.1 p.2) := by
      ext p; simp [volterraDiffusionOpIntegrand_def]
    rw [heq]; exact hsc.stronglyMeasurable.smul (hσ_prog r hr)
  have hv_hs (y : ℝ≥0 → Ω → H) (t s : ℝ≥0) (hs : s ≤ T) (ω : Ω) :
      (volterraDiffusionOpIntegrand α σ y t s ω).IsHilbertSchmidt := by
    rw [volterraDiffusionOpIntegrand_def]
    split_ifs
    · exact (hcara'.2.2.2.2 (s : ℝ) ⟨s.coe_nonneg, NNReal.coe_le_coe.mpr hs⟩ (y s ω)).smul _
    · exact ContinuousLinearMap.isHilbertSchmidt_zero
  intro t ht
  refine ⟨(((hI₁ t ht).2.2.2.2.1.memLp_eval ht).sub
    ((hI₂ t ht).2.2.2.2.1.memLp_eval ht)).norm.integrable_sq, ?_⟩
  rw [wienerIntegral_sub_isometry_cylindrical hW e (hv_prog y₁ hσ₁_prog t)
    (hv_prog y₂ hσ₂_prog t) (hv_hs y₁ t) (hv_hs y₂ t) (hI₁ t ht) (hI₂ t ht) t ht,
    integral_Icc_eq_integral_Ioo, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
  have hcoe : (s.toNNReal : ℝ) = s := Real.coe_toNNReal s hs.1.le
  have hst : s.toNNReal < t := by rw [← NNReal.coe_lt_coe, hcoe]; exact hs.2
  have hpt_eq : (fun ω ↦ (volterraDiffusionOpIntegrand α σ y₁ t s.toNNReal ω -
      volterraDiffusionOpIntegrand α σ y₂ t s.toNNReal ω).hilbertSchmidtNorm ^ 2) =
      fun ω ↦ ((Real.Gamma α ^ 2)⁻¹ * ((t : ℝ) - s) ^ (2 * α - 2)) *
        (σ s (y₁ s.toNNReal ω) - σ s (y₂ s.toNNReal ω)).hilbertSchmidtNorm ^ 2 := by
    ext ω
    simp only [volterraDiffusionOpIntegrand_def, hst, ↓reduceIte, hcoe, ← smul_sub,
      ContinuousLinearMap.hilbertSchmidtNorm_smul, Real.norm_eq_abs, mul_pow, div_pow, sq_abs]
    have hp : (((t : ℝ) - s) ^ (α - 1)) ^ 2 = ((t : ℝ) - s) ^ (2 * α - 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (sub_pos.mpr hs.2).le]; congr 1; ring
    rw [hp]; ring
  rw [hpt_eq, integral_const_mul]; ring

/-- Exact Itô-isometry $L^2(\Omega, H)$ difference identity for the stochastic fractional Volterra
diffusion operator on $[0, T]$. -/
theorem noiseVolterra_sub_norm_sq_le
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsNormalScalarBrownian ℱ W P)
    {α : ℝ} {T : ℝ≥0} {f σ : ℝ → H → H}
    (hcara : IsScalarCaratheodoryPairOn T f σ)
    {y₁ y₂ : ℝ≥0 → Ω → H}
    (hy₁ : IsL2ProgressiveOn ℱ P T y₁) (hy₂ : IsL2ProgressiveOn ℱ P T y₂)
    {I₁ I₂ : ℝ≥0 → ℝ≥0 → Ω → H}
    (hI₁ : ∀ t ≤ T, IsCylindricalHSWienerIntegral ℱ P (fun _ : Unit ↦ W) unitHilbertBasis T
      (fun s ω ↦ scalarNoiseOp (volterraDiffusionIntegrand α σ y₁ t s ω)) (I₁ t))
    (hI₂ : ∀ t ≤ T, IsCylindricalHSWienerIntegral ℱ P (fun _ : Unit ↦ W) unitHilbertBasis T
      (fun s ω ↦ scalarNoiseOp (volterraDiffusionIntegrand α σ y₂ t s ω)) (I₂ t)) :
    ∀ t ≤ T,
      Integrable (fun ω ↦ ‖I₁ t t ω - I₂ t t ω‖ ^ 2) P ∧
      ∫ ω, ‖I₁ t t ω - I₂ t t ω‖ ^ 2 ∂P =
        (Real.Gamma α ^ 2)⁻¹ *
          ∫ s in Ioo (0 : ℝ) t,
            ((t : ℝ) - s) ^ (2 * α - 2) *
              (∫ ω, ‖σ s (y₁ s.toNNReal ω) - σ s (y₂ s.toNNReal ω)‖ ^ 2 ∂P) := by
  have heq (y : ℝ≥0 → Ω → H) (t : ℝ≥0) :
      volterraDiffusionOpIntegrand α (fun r x ↦ scalarNoiseOp (σ r x)) y t =
        fun s ω ↦ scalarNoiseOp (volterraDiffusionIntegrand α σ y t s ω) := by
    funext s ω; exact (scalarNoiseOp_volterraDiffusionIntegrand α σ y t s ω).symm
  have h1 : ∀ t ≤ T, IsCylindricalHSWienerIntegral ℱ P (fun _ : Unit ↦ W) unitHilbertBasis T
      (volterraDiffusionOpIntegrand α (fun r x ↦ scalarNoiseOp (σ r x)) y₁ t) (I₁ t) := by
    intro t ht; rw [heq y₁ t]; exact hI₁ t ht
  have h2 : ∀ t ≤ T, IsCylindricalHSWienerIntegral ℱ P (fun _ : Unit ↦ W) unitHilbertBasis T
      (volterraDiffusionOpIntegrand α (fun r x ↦ scalarNoiseOp (σ r x)) y₂ t) (I₂ t) := by
    intro t ht; rw [heq y₂ t]; exact hI₂ t ht
  simpa only [← scalarNoiseOp_sub, hilbertSchmidtNorm_scalarNoiseOp] using
    noiseVolterra_sub_norm_sq_le_cylindrical (isNormalScalarBrownian_iff.mp hW) unitHilbertBasis
      (isCaratheodoryPairOn_scalarNoiseOp hcara) hy₁ hy₂ h1 h2

end OperatorDifferences

/-! ### Admissible Osgood Volterra Moduli and Singular/Regular Comparison -/

section AdmissibleModuli

/-- Admissible non-Lipschitz Osgood modulus pair `(m, ρ)` for `(A2)` on `[0, T]` at fractional
order `α > 1 / 2`: `K(t, u) = m(t) * ρ(u)` where `m ≥ 0` is integrable on `[0, T]`, `ρ` is
continuous, monotone non-decreasing, concave on `[0, ∞)` with `ρ(0) = 0`, `ρ(u) > 0` for
`u > 0`, and `ODE.IsOsgoodModulus ρ`, and in the singular regime `α < 1` there exists
`q > (2α - 1)⁻¹` such that `m ^ q` is integrable on `[0, T]` and `(ρ(w ^ (1 / q))) ^ q` is
dominated on `[0, ∞)` by `C_q * ρ_q w` for a concave Osgood modulus `ρ_q`. -/
def IsAdmissibleVolterraModulus (α : ℝ) (T : ℝ≥0) (m : ℝ → ℝ) (ρ : ℝ → ℝ) : Prop :=
  (∀ t ∈ Icc (0 : ℝ) T, 0 ≤ m t) ∧
  IntegrableOn m (Icc (0 : ℝ) T) ∧
  ContinuousOn ρ (Ici 0) ∧
  MonotoneOn ρ (Ici 0) ∧
  ConcaveOn ℝ (Ici 0) ρ ∧
  ρ 0 = 0 ∧
  (∀ u > 0, 0 < ρ u) ∧
  ODE.IsOsgoodModulus ρ ∧
  (α < 1 → ∃ (q : ℝ) (_ : (2 * α - 1)⁻¹ < q) (C_q : ℝ) (ρ_q : ℝ → ℝ),
    IntegrableOn (fun s ↦ m s ^ q) (Icc (0 : ℝ) T) ∧
    0 < C_q ∧
    ContinuousOn ρ_q (Ici 0) ∧
    MonotoneOn ρ_q (Ici 0) ∧
    ConcaveOn ℝ (Ici 0) ρ_q ∧
    ρ_q 0 = 0 ∧
    ODE.IsOsgoodModulus ρ_q ∧
    ∀ w ≥ 0, (ρ (w ^ (1 / q))) ^ q ≤ C_q * ρ_q w)

/-- Semantic unfolding of `IsAdmissibleVolterraModulus`. -/
theorem isAdmissibleVolterraModulus_iff {α : ℝ} {T : ℝ≥0} {m ρ : ℝ → ℝ} :
    IsAdmissibleVolterraModulus α T m ρ ↔
      (∀ t ∈ Icc (0 : ℝ) T, 0 ≤ m t) ∧
      IntegrableOn m (Icc (0 : ℝ) T) ∧
      ContinuousOn ρ (Ici 0) ∧
      MonotoneOn ρ (Ici 0) ∧
      ConcaveOn ℝ (Ici 0) ρ ∧
      ρ 0 = 0 ∧
      (∀ u > 0, 0 < ρ u) ∧
      ODE.IsOsgoodModulus ρ ∧
      (α < 1 → ∃ (q : ℝ) (_ : (2 * α - 1)⁻¹ < q) (C_q : ℝ) (ρ_q : ℝ → ℝ),
        IntegrableOn (fun s ↦ m s ^ q) (Icc (0 : ℝ) T) ∧
        0 < C_q ∧
        ContinuousOn ρ_q (Ici 0) ∧
        MonotoneOn ρ_q (Ici 0) ∧
        ConcaveOn ℝ (Ici 0) ρ_q ∧
        ρ_q 0 = 0 ∧
        ODE.IsOsgoodModulus ρ_q ∧
        ∀ w ≥ 0, (ρ (w ^ (1 / q))) ^ q ≤ C_q * ρ_q w) :=
  Iff.rfl

/-- Linear Lipschitz moduli `K(t, u) = m(t) * max u 0` (Remark 3.1(1)) satisfy
`IsAdmissibleVolterraModulus` for every `α > 1 / 2` when `m ≥ 0` is integrable on `[0, T]` (and in
$L^{q(\alpha)}$ when `α < 1`). -/
theorem isAdmissibleVolterraModulus_of_lipschitz {α : ℝ} (hα : 1 / 2 < α) (T : ℝ≥0)
    {m : ℝ → ℝ} (hm₀ : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ m t)
    (hm_int : IntegrableOn m (Icc (0 : ℝ) T))
    (hmq_int : α < 1 → IntegrableOn (fun s ↦ m s ^ singularHolderExpQ α) (Icc (0 : ℝ) T)) :
    IsAdmissibleVolterraModulus α T m (fun u ↦ max u 0) := by
  have hlin_osg : ODE.IsOsgoodModulus (fun u : ℝ ↦ max u 0) := by
    simpa only [one_mul] using ODE.isOsgoodModulus_mul_max_zero one_pos
  have hlin_conc : ConcaveOn ℝ (Ici 0) (fun u : ℝ ↦ max u 0) :=
    (concaveOn_id (convex_Ici 0)).congr fun u hu ↦ (max_eq_left hu).symm
  refine ⟨hm₀, hm_int, (continuous_id.max continuous_const).continuousOn,
    fun u _ v _ huv ↦ max_le_max_right 0 huv, hlin_conc, max_eq_left le_rfl,
    fun u hu ↦ lt_max_of_lt_left hu, hlin_osg, fun hα1 ↦ ?_⟩
  let q : ℝ := singularHolderExpQ α
  have h2α : 0 < 2 * α - 1 := by linarith
  have hq_gt : (2 * α - 1)⁻¹ < q := by
    dsimp only [q]; rw [singularHolderExpQ_def, inv_eq_one_div, div_lt_div_iff_of_pos_right h2α]
    norm_num
  have hq_pos : 0 < q := lt_trans (inv_pos.mpr h2α) hq_gt
  refine ⟨q, hq_gt, 1, fun w ↦ max w 0, hmq_int hα1, one_pos,
    (continuous_id.max continuous_const).continuousOn,
    fun u _ v _ huv ↦ max_le_max_right 0 huv, hlin_conc, max_eq_left le_rfl, hlin_osg,
    fun w hw ↦ ?_⟩
  dsimp only
  rw [one_mul, max_eq_left hw, max_eq_left (Real.rpow_nonneg hw _),
    ← Real.rpow_mul hw, one_div_mul_cancel hq_pos.ne', Real.rpow_one]

/-- Concave logarithmic-power Osgood moduli `logPowModulus θ` satisfy `IsAdmissibleVolterraModulus`
for every `α > 1 / 2` whenever `0 < θ ≤ 1`, `m ≥ 0` is integrable on `[0, T]`, and (when
`α < 1`) `θ < 2 * α - 1` with `m ^ θ⁻¹` integrable on `[0, T]`. -/
theorem isAdmissibleVolterraModulus_of_logPowModulus {α θ : ℝ} (_hα : 1 / 2 < α) (T : ℝ≥0)
    (hθ₀ : 0 < θ) (hθ₁ : θ ≤ 1)
    (hθq : α < 1 → θ < 2 * α - 1)
    {m : ℝ → ℝ} (hm₀ : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ m t)
    (hm_int : IntegrableOn m (Icc (0 : ℝ) T))
    (hmq_int : α < 1 → IntegrableOn (fun s ↦ m s ^ θ⁻¹) (Icc (0 : ℝ) T)) :
    IsAdmissibleVolterraModulus α T m (logPowModulus θ) := by
  refine ⟨hm₀, hm_int, (continuous_logPowModulus hθ₁).continuousOn,
    monotoneOn_logPowModulus hθ₀ hθ₁, concaveOn_logPowModulus hθ₀ hθ₁,
    logPowModulus_zero θ, fun _ hu ↦ logPowModulus_pos hu,
    isOsgoodModulus_logPowModulus hθ₀ hθ₁, fun hα1 ↦ ?_⟩
  let q : ℝ := θ⁻¹
  have hq_gt : (2 * α - 1)⁻¹ < q := inv_strictAnti₀ hθ₀ (hθq hα1)
  have hq_ge : 1 ≤ q := by dsimp only [q]; rw [inv_eq_one_div, one_le_div hθ₀]; exact hθ₁
  have hθq1 : θ * q ≤ 1 := (mul_inv_cancel₀ hθ₀.ne').le
  have hθq_pos : 0 < θ * q := by rw [mul_inv_cancel₀ hθ₀.ne']; exact zero_lt_one
  obtain ⟨C_q, hCq_pos, hCq⟩ := exists_osgood_bound_rpow_logPowModulus hθ₀ hq_ge hθq1
  exact ⟨q, hq_gt, C_q, logPowModulus (θ * q), hmq_int hα1, hCq_pos,
    (continuous_logPowModulus hθq1).continuousOn,
    monotoneOn_logPowModulus hθq_pos hθq1,
    concaveOn_logPowModulus hθq_pos hθq1,
    logPowModulus_zero (θ * q),
    isOsgoodModulus_logPowModulus hθq_pos hθq1, hCq⟩

private lemma setIntegral_Ioo_rpow_le {t q : ℝ} (ht : 0 ≤ t) (hq : 1 ≤ q)
    {g : ℝ → ℝ} (hg_nn : ∀ s ∈ Ioo 0 t, 0 ≤ g s)
    (hg_int : IntegrableOn g (Ioo 0 t))
    (hgq_int : IntegrableOn (fun s ↦ g s ^ q) (Ioo 0 t)) :
    (∫ s in Ioo 0 t, g s) ^ q ≤ t ^ (q - 1) * ∫ s in Ioo 0 t, g s ^ q := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp [Real.zero_rpow (zero_lt_one.trans_le hq).ne']
  · rcases hq.eq_or_lt with rfl | hq_gt
    · simp
    · have hq_pos : 0 < q := zero_lt_one.trans hq_gt
      have hqm1 : 0 < q - 1 := sub_pos.mpr hq_gt
      let p : ℝ := q / (q - 1)
      have hp_pos : 0 < p := div_pos hq_pos hqm1
      have hp_gt : 1 < p := by dsimp only [p]; rw [one_lt_div hqm1]; linarith
      have hpq : p.HolderConjugate q := by
        rw [Real.holderConjugate_iff]
        refine ⟨hp_gt, ?_⟩
        dsimp only [p]; field_simp [hq_pos.ne', hqm1.ne']; ring
      let B : ℝ := ∫ s in Ioo 0 t, g s ^ q
      have hB_nn : 0 ≤ B := setIntegral_nonneg measurableSet_Ioo fun s hs ↦
        Real.rpow_nonneg (hg_nn s hs) q
      rcases hB_nn.eq_or_lt with hB0 | hB_pos
      · have hae0 : ∀ᵐ s ∂volume.restrict (Ioo 0 t), g s = 0 := by
          have h := (integral_eq_zero_iff_of_nonneg_ae
            (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦
              Real.rpow_nonneg (hg_nn s hs) q) hgq_int).mp hB0.symm
          filter_upwards [h, ae_restrict_mem measurableSet_Ioo] with s hs_eq hs
          exact (Real.rpow_eq_zero (hg_nn s hs) hq_pos.ne').mp hs_eq
        have hI0 : (∫ s in Ioo 0 t, g s) = 0 := integral_eq_zero_of_ae hae0
        rw [hI0, Real.zero_rpow hq_pos.ne']
        change 0 ≤ t ^ (q - 1) * B; rw [← hB0, mul_zero]
      · let A : ℝ := (B / t) ^ (1 / q)
        have hA_pos : 0 < A := Real.rpow_pos_of_pos (div_pos hB_pos ht_pos) _
        have hA_q : A ^ q = B / t := by
          dsimp only [A]
          rw [← Real.rpow_mul (div_pos hB_pos ht_pos).le, one_div_mul_cancel hq_pos.ne',
            Real.rpow_one]
        have hpt (s : ℝ) (hs : s ∈ Ioo 0 t) :
            g s / A ≤ 1 / p + g s ^ q / (q * A ^ q) := by
          have hy := Real.young_inequality_of_nonneg zero_le_one
            (div_nonneg (hg_nn s hs) hA_pos.le) hpq
          rw [one_mul, Real.one_rpow, Real.div_rpow (hg_nn s hs) hA_pos.le,
            div_div, mul_comm (A ^ q) q] at hy
          exact hy
        have hint_le : (∫ s in Ioo 0 t, g s) / A ≤ t := by
          have h1 := setIntegral_mono_on (hg_int.div_const A)
            ((integrableOn_const (C := 1 / p) (hs := measure_Ioo_lt_top.ne)).add
              ((hgq_int.div_const (q * A ^ q)))) measurableSet_Ioo hpt
          simp only [Pi.add_apply] at h1
          rw [integral_add (integrableOn_const (hs := measure_Ioo_lt_top.ne))
            (hgq_int.div_const (q * A ^ q)),
            setIntegral_const, Measure.real, Real.volume_Ioo, sub_zero,
            ENNReal.toReal_ofReal ht_pos.le, smul_eq_mul] at h1
          simp only [integral_div] at h1
          have h_eval : t * (1 / p) + B / (q * A ^ q) = t := by
            rw [hA_q]
            have h1p : 1 / p + 1 / q = 1 := by
              rw [one_div, one_div]; exact hpq.inv_add_inv_eq_one
            have hterm2 : B / (q * (B / t)) = t * (1 / q) := by
              field_simp [hB_pos.ne', ht_pos.ne', hq_pos.ne']
            rw [hterm2, ← mul_add, h1p, mul_one]
          linarith
        have hI_le : ∫ s in Ioo 0 t, g s ≤ t * A := (div_le_iff₀ hA_pos).mp hint_le
        have hI_nn : 0 ≤ ∫ s in Ioo 0 t, g s := setIntegral_nonneg measurableSet_Ioo hg_nn
        calc (∫ s in Ioo 0 t, g s) ^ q
            ≤ (t * A) ^ q := Real.rpow_le_rpow hI_nn hI_le hq_pos.le
          _ = t ^ q * A ^ q := Real.mul_rpow ht_pos.le hA_pos.le
          _ = t ^ q * (B / t) := by rw [hA_q]
          _ = t ^ (q - 1) * B := by
              rw [Real.rpow_sub ht_pos, Real.rpow_one]; ring

/-- **Unified singular and regular Volterra Osgood comparison lemma**: if $z$ is non-negative and
continuous on $[0, T]$ with $z(0) = 0$ and satisfies
$$z(t) \le C_1 \int_0^t m(s)\rho(z(s))\,\mathrm{d}s
+ C_2 \int_0^t (t - s)^{2\alpha - 2} m(s)\rho(z(s))\,\mathrm{d}s$$
for an admissible Volterra modulus `(m, ρ)` at order `α > 1 / 2`, then $z(t) = 0$ for all
$t \in [0, T]$. -/
theorem volterra_osgood_comparison_zero {α T C₁ C₂ : ℝ} {m ρ z : ℝ → ℝ}
    (hα : 1 / 2 < α) (hT : 0 ≤ T) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hadm : IsAdmissibleVolterraModulus α T.toNNReal m ρ)
    (hz_cont : ContinuousOn z (Icc 0 T)) (hz_nn : ∀ t ∈ Icc 0 T, 0 ≤ z t)
    (hle : ∀ t ∈ Icc 0 T,
      z t ≤ (C₁ * ∫ s in Ioo 0 t, m s * ρ (z s)) +
        (C₂ * ∫ s in Ioo 0 t, (t - s) ^ (2 * α - 2) * (m s * ρ (z s)))) :
    ∀ t ∈ Icc 0 T, z t = 0 := by
  obtain ⟨hm₀, hm_int, hρ_cont, hρ_mono, _, hρ0, _, hρ_osg, hsing⟩ := hadm
  have hT_coe : (T.toNNReal : ℝ) = T := Real.coe_toNNReal T hT
  have hm₀' : ∀ s ∈ Icc 0 T, 0 ≤ m s := fun s hs ↦ hm₀ s (by rwa [hT_coe])
  have hm_int' : IntegrableOn m (Icc 0 T) := by rwa [hT_coe] at hm_int
  have hρz_cont : ContinuousOn (fun s ↦ ρ (z s)) (Icc 0 T) := hρ_cont.comp hz_cont hz_nn
  obtain ⟨B_ρ, hBρ⟩ := isCompact_Icc.exists_bound_of_continuousOn hρz_cont
  have hρz_bd : ∀ s ∈ Icc 0 T, 0 ≤ ρ (z s) ∧ ρ (z s) ≤ B_ρ := fun s hs ↦ by
    have h0 : 0 ≤ ρ (z s) := by
      rw [← hρ0]; exact hρ_mono le_rfl (hz_nn s hs) (hz_nn s hs)
    have hb := hBρ s hs; rw [Real.norm_of_nonneg h0] at hb; exact ⟨h0, hb⟩
  have hmρz_int : IntegrableOn (fun s ↦ m s * ρ (z s)) (Icc 0 T) :=
    ((hm_int'.const_mul B_ρ).mono'
      (hm_int'.aestronglyMeasurable.mul (hρz_cont.aestronglyMeasurable measurableSet_Icc))
      (ae_restrict_of_forall_mem measurableSet_Icc fun s hs ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (hm₀' s hs) (hρz_bd s hs).1), mul_comm B_ρ]
        exact mul_le_mul_of_nonneg_left (hρz_bd s hs).2 (hm₀' s hs)))
  rcases le_or_gt 1 α with hα1 | hα1
  · let γ : ℝ := C₁ + C₂ * T ^ (2 * α - 2) + 1
    have hγ_pos : 0 < γ := by
      have : 0 ≤ T ^ (2 * α - 2) := Real.rpow_nonneg hT _
      positivity
    refine eq_zero_of_volterra_osgood_bound hγ_pos hρ_osg hm_int' hm₀'
      (fun _ _ u _ ↦ le_rfl) hz_cont hz_nn
      (fun t ht ↦ (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        (hmρz_int.mono_set (Icc_subset_Icc_right ht.2)))
      fun t ht ↦ ?_
    have ht_mem := Set.mem_Icc.mp ht
    have hsub : Ioo 0 t ⊆ Icc 0 T := Ioo_subset_Icc_self.trans (Icc_subset_Icc_right ht_mem.2)
    have hterm2 : ∫ s in Ioo 0 t, (t - s) ^ (2 * α - 2) * (m s * ρ (z s)) ≤
        T ^ (2 * α - 2) * ∫ s in Ioo 0 t, m s * ρ (z s) := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on
        (((hmρz_int.mono_set hsub).const_mul (T ^ (2 * α - 2))).mono'
          ((ContinuousOn.aestronglyMeasurable
            ((continuousOn_const.sub continuousOn_id).rpow_const fun _ hs ↦
              Or.inl (sub_ne_zero.mpr (Set.mem_Ioo.mp hs).2.ne')) measurableSet_Ioo).mul
            (hmρz_int.mono_set hsub).aestronglyMeasurable)
          (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ ?_))
        ((hmρz_int.mono_set hsub).const_mul (T ^ (2 * α - 2))) measurableSet_Ioo
        fun s hs ↦ ?_
      · have hs_mem := Set.mem_Ioo.mp hs
        rw [Real.norm_of_nonneg (mul_nonneg
          (Real.rpow_nonneg (sub_pos.mpr hs_mem.2).le _)
          (mul_nonneg (hm₀' s (hsub hs_mem)) (hρz_bd s (hsub hs_mem)).1))]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (sub_pos.mpr hs_mem.2).le
            (by linarith [hs_mem.1, ht_mem.2]) (by linarith))
          (mul_nonneg (hm₀' s (hsub hs_mem)) (hρz_bd s (hsub hs_mem)).1)
      · have hs_mem := Set.mem_Ioo.mp hs
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (sub_pos.mpr hs_mem.2).le
            (by linarith [hs_mem.1, ht_mem.2]) (by linarith))
          (mul_nonneg (hm₀' s (hsub hs_mem)) (hρz_bd s (hsub hs_mem)).1)
    have hint_eq : (∫ s in (0 : ℝ)..t, m s * ρ (z s)) = ∫ s in Ioo 0 t, m s * ρ (z s) := by
      rw [intervalIntegral.integral_of_le ht_mem.1, integral_Ioc_eq_integral_Ioo]
    rw [hint_eq]
    have hint_nn : 0 ≤ ∫ s in Ioo 0 t, m s * ρ (z s) :=
      setIntegral_nonneg measurableSet_Ioo fun s hs ↦
        mul_nonneg (hm₀' s (hsub hs)) (hρz_bd s (hsub hs)).1
    calc z t ≤ (C₁ * ∫ s in Ioo 0 t, m s * ρ (z s)) +
            (C₂ * ∫ s in Ioo 0 t, (t - s) ^ (2 * α - 2) * (m s * ρ (z s))) := hle t ht
      _ ≤ (C₁ * ∫ s in Ioo 0 t, m s * ρ (z s)) +
            (C₂ * (T ^ (2 * α - 2) * ∫ s in Ioo 0 t, m s * ρ (z s))) :=
          add_le_add_right (mul_le_mul_of_nonneg_left hterm2 hC₂) _
      _ = (C₁ + C₂ * T ^ (2 * α - 2)) * ∫ s in Ioo 0 t, m s * ρ (z s) := by ring
      _ ≤ γ * ∫ s in Ioo 0 t, m s * ρ (z s) :=
          mul_le_mul_of_nonneg_right (by dsimp only [γ]; linarith) hint_nn
  · obtain ⟨q, hq, C_q, ρ_q, hmq_int, hCq_pos, hρq_cont, hρq_mono, _, hρq0, hρq_osg, hCq⟩ :=
      hsing hα1
    have h2α_pos : 0 < 2 * α - 1 := by linarith
    have h2α_lt : 2 * α - 1 < 1 := by linarith
    have hq_gt : 1 < q := lt_trans (one_lt_inv₀ h2α_pos |>.mpr h2α_lt) hq
    have hq_pos : 0 < q := zero_lt_one.trans hq_gt
    have hmq_int' : IntegrableOn (fun s ↦ m s ^ q) (Icc 0 T) := by
      rwa [hT_coe] at hmq_int
    have hsk_nn : 0 ≤ singularKernelConstOfExp α T q :=
      (singularKernelConstOfExp_pos ⟨hα, hα1⟩ hq T).le
    let w : ℝ → ℝ := fun t ↦ z t ^ q
    have hw_cont : ContinuousOn w (Icc 0 T) :=
      hz_cont.rpow_const fun _ _ ↦ Or.inr hq_pos.le
    have hw_nn : ∀ t ∈ Icc 0 T, 0 ≤ w t := fun t ht ↦ Real.rpow_nonneg (hz_nn t ht) q
    have hz_eq_w (s : ℝ) (hs : s ∈ Icc 0 T) : z s = w s ^ (1 / q) := by
      dsimp only [w]
      rw [← Real.rpow_mul (hz_nn s hs), mul_one_div_cancel hq_pos.ne', Real.rpow_one]
    have hρqw_cont : ContinuousOn (fun s ↦ ρ_q (w s)) (Icc 0 T) := hρq_cont.comp hw_cont hw_nn
    obtain ⟨B_q, hBq⟩ := isCompact_Icc.exists_bound_of_continuousOn hρqw_cont
    have hρqw_bd : ∀ s ∈ Icc 0 T, 0 ≤ ρ_q (w s) ∧ ρ_q (w s) ≤ B_q := fun s hs ↦ by
      have h0 : 0 ≤ ρ_q (w s) := by
        rw [← hρq0]; exact hρq_mono le_rfl (hw_nn s hs) (hw_nn s hs)
      have hb := hBq s hs; rw [Real.norm_of_nonneg h0] at hb; exact ⟨h0, hb⟩
    have hmqρqw_int : IntegrableOn (fun s ↦ m s ^ q * ρ_q (w s)) (Icc 0 T) :=
      ((hmq_int'.const_mul B_q).mono'
        (hmq_int'.aestronglyMeasurable.mul (hρqw_cont.aestronglyMeasurable measurableSet_Icc))
        (ae_restrict_of_forall_mem measurableSet_Icc fun s hs ↦ by
          have hm_q_nn : 0 ≤ m s ^ q := Real.rpow_nonneg (hm₀' s hs) q
          rw [Real.norm_of_nonneg (mul_nonneg hm_q_nn (hρqw_bd s hs).1), mul_comm B_q]
          exact mul_le_mul_of_nonneg_left (hρqw_bd s hs).2 hm_q_nn))
    have hmρzq_int_all : IntegrableOn (fun s ↦ (m s * ρ (z s)) ^ q) (Icc 0 T) := by
      have hBρ_nn : 0 ≤ B_ρ := (hρz_bd 0 ⟨le_rfl, hT⟩).1.trans (hρz_bd 0 ⟨le_rfl, hT⟩).2
      refine ((hmq_int'.const_mul (B_ρ ^ q)).mono'
        ((hmρz_int.aestronglyMeasurable.aemeasurable.pow_const q).aestronglyMeasurable)
        (ae_restrict_of_forall_mem measurableSet_Icc fun s hs ↦ ?_))
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (mul_nonneg (hm₀' s hs) (hρz_bd s hs).1) q),
        Real.mul_rpow (hm₀' s hs) (hρz_bd s hs).1, mul_comm (B_ρ ^ q)]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (hρz_bd s hs).1 (hρz_bd s hs).2 hq_pos.le)
        (Real.rpow_nonneg (hm₀' s hs) q)
    let γ : ℝ := (2 : ℝ) ^ (q - 1) *
      (C₁ ^ q * T ^ (q - 1) + C₂ ^ q * singularKernelConstOfExp α T q) * C_q + 1
    have hγ_pos : 0 < γ := by positivity
    have hw_zero : ∀ t ∈ Icc 0 T, w t = 0 := by
      refine eq_zero_of_volterra_osgood_bound hγ_pos hρq_osg hmq_int'
        (fun s hs ↦ Real.rpow_nonneg (hm₀' s hs) q)
        (fun _ _ u _ ↦ le_rfl) hw_cont hw_nn
        (fun t ht ↦ (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
          (hmqρqw_int.mono_set (Icc_subset_Icc_right ht.2)))
        fun t ht ↦ ?_
      have hsub : Ioo 0 t ⊆ Icc 0 T := Ioo_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
      let A₁ : ℝ := C₁ * ∫ s in Ioo 0 t, m s * ρ (z s)
      let A₂ : ℝ := C₂ * ∫ s in Ioo 0 t, (t - s) ^ (2 * α - 2) * (m s * ρ (z s))
      have hA₁_nn : 0 ≤ A₁ := mul_nonneg hC₁
        (setIntegral_nonneg measurableSet_Ioo fun s hs ↦
          mul_nonneg (hm₀' s (hsub hs)) (hρz_bd s (hsub hs)).1)
      have hA₂_nn : 0 ≤ A₂ := mul_nonneg hC₂
        (setIntegral_nonneg measurableSet_Ioo fun s hs ↦
          mul_nonneg (Real.rpow_nonneg (sub_pos.mpr hs.2).le _)
            (mul_nonneg (hm₀' s (hsub hs)) (hρz_bd s (hsub hs)).1))
      have hw_le_sum : w t ≤ (2 : ℝ) ^ (q - 1) * (A₁ ^ q + A₂ ^ q) := by
        have h1 : w t ≤ (A₁ + A₂) ^ q :=
          Real.rpow_le_rpow (hz_nn t ht) (hle t ht) hq_pos.le
        have hconv := (convexOn_rpow hq_gt.le).2
          (Set.mem_Ici.mpr hA₁_nn) (Set.mem_Ici.mpr hA₂_nn)
          (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
        simp only [smul_eq_mul] at hconv
        have hmul := mul_le_mul_of_nonneg_left hconv
          (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) q)
        have h_lhs : (2 : ℝ) ^ q * ((1 / 2) * A₁ + (1 / 2) * A₂) ^ q = (A₁ + A₂) ^ q := by
          rw [← Real.mul_rpow (by norm_num) (by positivity)]
          congr 1; ring
        have h_rhs : (2 : ℝ) ^ q * ((1 / 2) * A₁ ^ q + (1 / 2) * A₂ ^ q) =
            (2 : ℝ) ^ (q - 1) * (A₁ ^ q + A₂ ^ q) := by
          rw [Real.rpow_sub (by norm_num), Real.rpow_one]; ring
        linarith
      have hmρzq_int : IntegrableOn (fun s ↦ (m s * ρ (z s)) ^ q) (Ioo 0 t) :=
        hmρzq_int_all.mono_set hsub
      have hint_q_bound : ∫ s in Ioo 0 t, (m s * ρ (z s)) ^ q ≤
          C_q * ∫ s in Ioo 0 t, m s ^ q * ρ_q (w s) := by
        rw [← integral_const_mul]
        refine setIntegral_mono_on hmρzq_int
          ((hmqρqw_int.mono_set hsub).const_mul C_q) measurableSet_Ioo fun s hs ↦ ?_
        rw [Real.mul_rpow (hm₀' s (hsub hs)) (hρz_bd s (hsub hs)).1, hz_eq_w s (hsub hs)]
        calc m s ^ q * (ρ (w s ^ (1 / q))) ^ q
            ≤ m s ^ q * (C_q * ρ_q (w s)) :=
              mul_le_mul_of_nonneg_left (hCq (w s) (hw_nn s (hsub hs)))
                (Real.rpow_nonneg (hm₀' s (hsub hs)) q)
          _ = C_q * (m s ^ q * ρ_q (w s)) := by ring
      have hA₁_q : A₁ ^ q ≤ C₁ ^ q * (T ^ (q - 1) * C_q) *
          ∫ s in Ioo 0 t, m s ^ q * ρ_q (w s) := by
        dsimp only [A₁]
        rw [Real.mul_rpow hC₁ (setIntegral_nonneg measurableSet_Ioo fun s hs ↦
          mul_nonneg (hm₀' s (hsub hs)) (hρz_bd s (hsub hs)).1)]
        have hjen := setIntegral_Ioo_rpow_le ht.1 hq_gt.le
          (fun s hs ↦ mul_nonneg (hm₀' s (hsub hs)) (hρz_bd s (hsub hs)).1)
          (hmρz_int.mono_set hsub) hmρzq_int
        have ht_le_T : t ^ (q - 1) ≤ T ^ (q - 1) :=
          Real.rpow_le_rpow ht.1 ht.2 (sub_pos.mpr hq_gt).le
        calc C₁ ^ q * (∫ s in Ioo 0 t, m s * ρ (z s)) ^ q
            ≤ C₁ ^ q * (t ^ (q - 1) * ∫ s in Ioo 0 t, (m s * ρ (z s)) ^ q) :=
              mul_le_mul_of_nonneg_left hjen (Real.rpow_nonneg hC₁ q)
          _ ≤ C₁ ^ q * (T ^ (q - 1) * (C_q * ∫ s in Ioo 0 t, m s ^ q * ρ_q (w s))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul ht_le_T hint_q_bound
                  (setIntegral_nonneg measurableSet_Ioo fun s hs ↦
                    Real.rpow_nonneg (mul_nonneg (hm₀' s (hsub hs))
                      (hρz_bd s (hsub hs)).1) q)
                  (Real.rpow_nonneg hT _))
                (Real.rpow_nonneg hC₁ q)
          _ = C₁ ^ q * (T ^ (q - 1) * C_q) * ∫ s in Ioo 0 t, m s ^ q * ρ_q (w s) := by ring
      have hA₂_q : A₂ ^ q ≤ C₂ ^ q * (singularKernelConstOfExp α T q * C_q) *
          ∫ s in Ioo 0 t, m s ^ q * ρ_q (w s) := by
        dsimp only [A₂]
        rw [Real.mul_rpow hC₂ (setIntegral_nonneg measurableSet_Ioo fun s hs ↦
          mul_nonneg (Real.rpow_nonneg (sub_pos.mpr hs.2).le _)
            (mul_nonneg (hm₀' s (hsub hs)) (hρz_bd s (hsub hs)).1))]
        have hsing_le := (singular_volterra_rpow_le_of_lt ⟨hα, hα1⟩ hq ht
          (fun s hs ↦ mul_nonneg (hm₀' s (hsub hs)) (hρz_bd s (hsub hs)).1) hmρzq_int).2
        calc C₂ ^ q * (∫ s in Ioo 0 t, (t - s) ^ (2 * α - 2) * (m s * ρ (z s))) ^ q
            ≤ C₂ ^ q *
                (singularKernelConstOfExp α T q * ∫ s in Ioo 0 t, (m s * ρ (z s)) ^ q) :=
              mul_le_mul_of_nonneg_left hsing_le (Real.rpow_nonneg hC₂ q)
          _ ≤ C₂ ^ q *
                (singularKernelConstOfExp α T q *
                  (C_q * ∫ s in Ioo 0 t, m s ^ q * ρ_q (w s))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hint_q_bound hsk_nn) (Real.rpow_nonneg hC₂ q)
          _ = C₂ ^ q * (singularKernelConstOfExp α T q * C_q) *
                ∫ s in Ioo 0 t, m s ^ q * ρ_q (w s) := by ring
      have hint_eq : (∫ s in (0 : ℝ)..t, m s ^ q * ρ_q (w s)) =
          ∫ s in Ioo 0 t, m s ^ q * ρ_q (w s) := by
        rw [intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo]
      rw [hint_eq]
      have hint_nn : 0 ≤ ∫ s in Ioo 0 t, m s ^ q * ρ_q (w s) :=
        setIntegral_nonneg measurableSet_Ioo fun s hs ↦
          mul_nonneg (Real.rpow_nonneg (hm₀' s (hsub hs)) q) (hρqw_bd s (hsub hs)).1
      calc w t ≤ (2 : ℝ) ^ (q - 1) * (A₁ ^ q + A₂ ^ q) := hw_le_sum
        _ ≤ (2 : ℝ) ^ (q - 1) *
              ((C₁ ^ q * (T ^ (q - 1) * C_q) * ∫ s in Ioo 0 t, m s ^ q * ρ_q (w s)) +
               (C₂ ^ q * (singularKernelConstOfExp α T q * C_q) *
                 ∫ s in Ioo 0 t, m s ^ q * ρ_q (w s))) :=
            mul_le_mul_of_nonneg_left (add_le_add hA₁_q hA₂_q) (by positivity)
        _ = ((2 : ℝ) ^ (q - 1) *
              (C₁ ^ q * T ^ (q - 1) + C₂ ^ q * singularKernelConstOfExp α T q) * C_q) *
              ∫ s in Ioo 0 t, m s ^ q * ρ_q (w s) := by ring
        _ ≤ γ * ∫ s in Ioo 0 t, m s ^ q * ρ_q (w s) :=
            mul_le_mul_of_nonneg_right (by dsimp only [γ]; linarith) hint_nn
    intro t ht
    exact (Real.rpow_eq_zero (hz_nn t ht) hq_pos.ne').mp (hw_zero t ht)

end AdmissibleModuli

end Papers.arxiv_1611_07618
