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

public import Papers.arxiv_1611_07618.ComparisonModuli
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Comparison Integral Equations, Bihari–Osgood Uniqueness, and Singular Volterra Bounds

This module formalizes Lemmas 3.1–3.2 and the singular Volterra kernel bounds of Section 3 of
Guang-an Zou and Bo Wang, *On the study of stochastic fractional-order differential equation
systems* (`arXiv:1611.07618v1`), under standard Lean axioms:

* **Comparison Volterra existence and Bihari–Osgood uniqueness**: monotone Picard existence
  (`exists_global_comparison_solution`, `exists_global_comparison_solution_of_bounded`), Osgood
  Volterra uniqueness (`eq_zero_of_volterra_osgood_bound`), and a concrete non-Osgood
  counterexample (`errata_lemma_3_2_non_osgood_counterexample`).
* **Cubic-sum inequality and Hölder singular Volterra bridge**: `add_three_pow_le`, conjugate
  exponents `singularHolderExpP` and `singularHolderExpQ`, sharp $L^q$ estimates for
  $q > (2\alpha - 1)^{-1}$ (`singularKernelConstOfExp`, `singular_volterra_rpow_le_of_lt`,
  `singular_volterra_rpow_le`), and counterexamples
  (`errata_eq_3_11_singular_kernel_counterexample`,
  `errata_singular_osgood_volterra_counterexample`).

## Main declarations

* `Papers.arxiv_1611_07618.exists_global_comparison_solution`,
  `exists_global_comparison_solution_of_bounded`, `eq_zero_of_volterra_osgood_bound`,
  `errata_lemma_3_2_non_osgood_counterexample`
* `Papers.arxiv_1611_07618.add_three_pow_le`, `singularHolderExpP`, `singularHolderExpQ`,
  `singularKernelConst`, `singularKernelConstOfExp`, `singular_volterra_rpow_le_of_lt`,
  `singular_volterra_rpow_le`, `errata_eq_3_11_singular_kernel_counterexample`,
  `errata_singular_osgood_volterra_counterexample`

## Source correspondence

* Section 3, Lemmas 3.1–3.2 and Eqs. (3.4)–(3.5) (`SFOCS.tex`, lines 209–222):
  `exists_global_comparison_solution`, `exists_global_comparison_solution_of_bounded`,
  `eq_zero_of_volterra_osgood_bound`, `errata_lemma_3_2_non_osgood_counterexample`.
* Section 3, Eqs. (3.8), (3.11), and (3.16)–(3.20) (`SFOCS.tex`, lines 244–265, 298–329):
  `add_three_pow_le`, `singularHolderExpP`, `singularHolderExpQ`, `singularKernelConst`,
  `singularKernelConstOfExp`, `singular_volterra_rpow_le_of_lt`, `singular_volterra_rpow_le`,
  `errata_eq_3_11_singular_kernel_counterexample`, `errata_singular_osgood_volterra_counterexample`.

## Formalization notes

* **Section 3, Lemma 3.2 (`arXiv:1611.07618v1`, lines 215–222)**: omits the Osgood reciprocal
  divergence hypothesis $\int_{0^+} \rho(u)^{-1}\,\mathrm{d}u = \infty$; witnessed by
  `errata_lemma_3_2_non_osgood_counterexample` and repaired in `eq_zero_of_volterra_osgood_bound`.
* **Section 3, Eq. (3.11) and singular Volterra uniqueness (`arXiv:1611.07618v1`, lines 261–265,
  298–329)**: Cauchy–Schwarz does not extract $t^{2\alpha - 1} / (2\alpha - 1)$ from the singular
  Itô integral (`errata_eq_3_11_singular_kernel_counterexample`), nor does a first-order Osgood
  modulus force $z \equiv 0$ against $(t - s)^{-1 / 2}$
  (`errata_singular_osgood_volterra_counterexample`); repaired via `singular_volterra_rpow_le_of_lt`
  and `exists_osgood_bound_rpow_logPowModulus`.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology InnerProductSpace

namespace Papers.arxiv_1611_07618

/-! ### Monotone comparison Volterra integral equation -/

section ComparisonIntegralEquation

private lemma aestronglyMeasurable_caratheodory_comp {T : ℝ} {L : ℝ → ℝ → ℝ} {v : ℝ → ℝ}
    (hT : 0 ≤ T) (hL_int : ∀ u ≥ 0, IntegrableOn (fun s ↦ L s u) (Icc 0 T))
    (hL_cont : ∀ t ∈ Icc 0 T, ContinuousOn (L t) (Ici 0))
    (hv_cont : ContinuousOn v (Icc 0 T)) (hv_nn : ∀ t ∈ Icc 0 T, 0 ≤ v t) :
    AEStronglyMeasurable (fun s ↦ L s (v s)) (volume.restrict (Icc 0 T)) := by
  rcases hT.eq_or_lt with rfl | hT_pos
  · rw [show volume.restrict (Icc (0 : ℝ) 0) = 0 by
      rw [Measure.restrict_eq_zero, Icc_self, Real.volume_singleton]]
    exact aestronglyMeasurable_zero_measure _
  · let μ : Measure ℝ := volume.restrict (Icc 0 T)
    let sc (m : ℕ) (s : ℝ) : ℝ := (max s 0 / T) * ((2 : ℝ) ^ m)
    let gridVal (m k : ℕ) : ℝ := max (v (((k : ℝ) / ((2 : ℝ) ^ m)) * T)) 0
    have hsc_meas : ∀ m : ℕ, Measurable (sc m) := fun m ↦
      ((measurable_id.max measurable_const).div_const T).mul_const ((2 : ℝ) ^ m)
    have hmeas_m : ∀ m : ℕ,
        AEStronglyMeasurable (fun s ↦ L s (gridVal m (Nat.floor (sc m s)))) μ := fun m ↦ by
      refine (Finset.aestronglyMeasurable_fun_sum (Finset.range (2 ^ m + 1)) fun k _ ↦
        (hL_int (gridVal m k) (le_max_right _ _)).aestronglyMeasurable.indicator
          (hsc_meas m (measurableSet_Ico (a := (k : ℝ)) (b := (k : ℝ) + 1)))).congr
        (ae_restrict_of_forall_mem measurableSet_Icc fun s hs ↦ ?_)
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
      have hsc_nn : 0 ≤ sc m s := by dsimp only [sc]; positivity
      have hsc_le : sc m s ≤ ((2 ^ m : ℕ) : ℝ) := by
        dsimp only [sc]; rw [max_eq_left hs.1]; push_cast
        exact (mul_le_mul_of_nonneg_right ((div_le_one hT_pos).mpr hs.2) h2pos.le).trans_eq
          (one_mul _)
      let k₀ : ℕ := Nat.floor (sc m s)
      have hIco_iff : ∀ k : ℕ, s ∈ sc m ⁻¹' Ico (k : ℝ) ((k : ℝ) + 1) ↔ k₀ = k :=
        fun k ↦ (Nat.floor_eq_iff hsc_nn).symm
      dsimp only
      rw [Finset.sum_eq_single k₀
          (fun k _ hne ↦ indicator_of_notMem (fun h ↦ hne ((hIco_iff k).mp h).symm) _)
          (fun h ↦ (h (Finset.mem_range.mpr
            (Nat.lt_succ_of_le (Nat.floor_le_of_le hsc_le)))).elim),
        indicator_of_mem ((hIco_iff k₀).mpr rfl)]
    refine aestronglyMeasurable_of_tendsto_ae atTop hmeas_m
      (ae_restrict_of_forall_mem measurableSet_Icc fun s hs ↦ ?_)
    let ptSeq (m : ℕ) : ℝ := (((Nat.floor (sc m s) : ℕ) : ℝ) / ((2 : ℝ) ^ m)) * T
    have hpt_props : ∀ m : ℕ, ptSeq m ∈ Icc 0 T ∧ 0 ≤ s - ptSeq m ∧
        s - ptSeq m ≤ T / ((2 : ℝ) ^ m) := fun m ↦ by
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
      have hsc_eq : sc m s = (s / T) * ((2 : ℝ) ^ m) := by dsimp only [sc]; rw [max_eq_left hs.1]
      have hsc_nn : 0 ≤ sc m s := by dsimp only [sc]; positivity
      have hlo : ((Nat.floor (sc m s) : ℕ) : ℝ) ≤ (s / T) * ((2 : ℝ) ^ m) :=
        hsc_eq ▸ Nat.floor_le hsc_nn
      have hhi : (s / T) * ((2 : ℝ) ^ m) < ((Nat.floor (sc m s) : ℕ) : ℝ) + 1 :=
        hsc_eq ▸ Nat.lt_floor_add_one (sc m s)
      have heq : s / T * T = s := div_mul_cancel₀ s hT_pos.ne'
      have hpt_le_s : ptSeq m ≤ s := by
        dsimp only [ptSeq]
        linarith [mul_le_mul_of_nonneg_right ((div_le_iff₀ h2pos).mpr hlo) hT_pos.le]
      have hs_sub : s - ptSeq m ≤ T / ((2 : ℝ) ^ m) := by
        have hm2 := mul_lt_mul_of_pos_right ((lt_div_iff₀ h2pos).mpr hhi) hT_pos
        have hexp : (((Nat.floor (sc m s) : ℕ) : ℝ) + 1) / ((2 : ℝ) ^ m) * T =
            ptSeq m + T / ((2 : ℝ) ^ m) := by dsimp only [ptSeq]; ring
        linarith
      exact ⟨⟨by dsimp only [ptSeq]; positivity, hpt_le_s.trans hs.2⟩,
        sub_nonneg.mpr hpt_le_s, hs_sub⟩
    have hpt_lim : Tendsto ptSeq atTop (𝓝[Icc 0 T] s) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
        (Eventually.of_forall fun m ↦ (hpt_props m).1)
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hε hT_pos) (by norm_num : (1 / 2 : ℝ) < 1)
      refine ⟨N, fun m hm ↦ ?_⟩
      have h1 := (pow_le_pow_of_le_one (by positivity) (by norm_num) hm).trans_lt hN
      rw [one_div, inv_pow] at h1
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (hpt_props m).2.1]
      exact (hpt_props m).2.2.trans_lt
        (by rw [div_eq_mul_inv]; linarith [(lt_div_iff₀ hT_pos).mp h1])
    have hv_lim : Tendsto (fun m ↦ gridVal m (Nat.floor (sc m s))) atTop (𝓝 (v s)) :=
      ((hv_cont s hs).tendsto.comp hpt_lim).congr fun m ↦
        (max_eq_left (hv_nn (ptSeq m) (hpt_props m).1)).symm
    exact ((hL_cont s hs) (v s) (hv_nn s hs)).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hv_lim
        (Eventually.of_forall fun m ↦ le_max_right _ _))

private noncomputable def comparisonIter (u₀ lam : ℝ) (L : ℝ → ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0, _ => u₀
  | k + 1, t => u₀ + lam * ∫ s in (0 : ℝ)..t, L s (comparisonIter u₀ lam L k s)

/-- **Global existence for the monotone comparison Volterra integral equation** (linear-growth
Carathéodory form). -/
theorem exists_global_comparison_solution {T lam u₀ a b : ℝ} {L : ℝ → ℝ → ℝ}
    (hT : 0 ≤ T) (hlam : 0 < lam) (hu₀ : 0 ≤ u₀) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hL_int : ∀ u ≥ 0, IntegrableOn (fun s ↦ L s u) (Icc 0 T))
    (hL_cont : ∀ t ∈ Icc 0 T, ContinuousOn (L t) (Ici 0))
    (hL_mono : ∀ t ∈ Icc 0 T, MonotoneOn (L t) (Ici 0))
    (hL_bd : ∀ t ∈ Icc 0 T, ∀ u ≥ 0, 0 ≤ L t u ∧ L t u ≤ a + b * u) :
    ∃ u : ℝ → ℝ, ContinuousOn u (Icc 0 T) ∧ (∀ t ∈ Icc 0 T, 0 ≤ u t) ∧
      ∀ t ∈ Icc 0 T, u t = u₀ + lam * ∫ s in (0 : ℝ)..t, L s (u s) := by
  let C₀ : ℝ := u₀ + lam * a * T; let rate : ℝ := lam * b
  have hC₀_nn : 0 ≤ C₀ := by positivity
  have hrate_nn : 0 ≤ rate := by positivity
  let uIter : ℕ → ℝ → ℝ := comparisonIter u₀ lam L
  have hexp_int : ∀ t : ℝ, 0 ≤ t →
      (∫ s in (0 : ℝ)..t, rate * Real.exp (rate * s)) = Real.exp (rate * t) - 1 := fun t _ ↦ by
    have hd : ∀ s ∈ uIcc 0 t,
        HasDerivAt (fun r ↦ Real.exp (rate * r)) (rate * Real.exp (rate * s)) s :=
      fun s _ ↦ by simpa [mul_comm] using ((hasDerivAt_id s).const_mul rate).exp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)))
        |>.intervalIntegrable 0 t)]; simp
  have hIter_props : ∀ k : ℕ, ContinuousOn (uIter k) (Icc 0 T) ∧
      (∀ t ∈ Icc 0 T, 0 ≤ uIter k t) ∧ (∀ t ∈ Icc 0 T, uIter k t ≤ C₀ * Real.exp (rate * t)) ∧
      IntegrableOn (fun s ↦ L s (uIter k s)) (Icc 0 T) := fun k ↦ by
    induction k with
    | zero =>
      refine ⟨continuousOn_const, fun _ _ ↦ hu₀, fun t ht ↦ ?_, hL_int u₀ hu₀⟩
      have h1 : u₀ ≤ C₀ := by dsimp only [C₀]; linarith [mul_nonneg (mul_nonneg hlam.le ha) hT]
      exact h1.trans (le_mul_of_one_le_right hC₀_nn (Real.one_le_exp (mul_nonneg hrate_nn ht.1)))
    | succ k ih =>
      obtain ⟨_, hnnk, hubk, hintk⟩ := ih
      have hc_next : ContinuousOn (uIter (k + 1)) (Icc 0 T) :=
        continuousOn_const.add (continuousOn_const.mul (uIcc_of_le hT ▸
          intervalIntegral.continuousOn_primitive_interval (uIcc_of_le hT ▸ hintk)))
      have hnn_next : ∀ t ∈ Icc 0 T, 0 ≤ uIter (k + 1) t := fun t ht ↦ by
        have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..t, L s (uIter k s) :=
          intervalIntegral.integral_nonneg ht.1 fun s hs ↦
            (hL_bd s ⟨hs.1, hs.2.trans ht.2⟩ _ (hnnk s ⟨hs.1, hs.2.trans ht.2⟩)).1
        change 0 ≤ u₀ + lam * ∫ s in (0 : ℝ)..t, L s (uIter k s)
        linarith [mul_nonneg hlam.le hint_nn]
      have hub_next : ∀ t ∈ Icc 0 T, uIter (k + 1) t ≤ C₀ * Real.exp (rate * t) := fun t ht ↦ by
        have hsub : uIcc 0 t ⊆ Icc 0 T := by
          rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2
        have h2 : IntervalIntegrable (fun s ↦ b * C₀ * Real.exp (rate * s)) volume 0 t :=
          (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)))
            |>.intervalIntegrable 0 t
        have hmono := intervalIntegral.integral_mono_on ht.1
          ((hintk.mono_set hsub).intervalIntegrable) ((intervalIntegrable_const (c := a)).add h2)
          fun s hs ↦ by
            have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
            nlinarith [(hL_bd s hsT _ (hnnk s hsT)).2, hubk s hsT]
        have hrhs_eval : lam * (∫ s in (0 : ℝ)..t, (a + b * C₀ * Real.exp (rate * s))) =
            lam * a * t + C₀ * (Real.exp (rate * t) - 1) := by
          rw [intervalIntegral.integral_add (intervalIntegrable_const (c := a)) h2,
            intervalIntegral.integral_const, smul_eq_mul, sub_zero,
            show (fun s ↦ b * C₀ * Real.exp (rate * s)) =
              fun s ↦ (C₀ / lam) * (rate * Real.exp (rate * s)) by
              ext s; dsimp only [rate]; field_simp [hlam.ne'],
            intervalIntegral.integral_const_mul, hexp_int t ht.1]; field_simp [hlam.ne']
        have hmul := mul_le_mul_of_nonneg_left hmono hlam.le; rw [hrhs_eval] at hmul
        have hat_le : u₀ + lam * a * t ≤ C₀ := by
          dsimp only [C₀]; nlinarith [mul_nonneg hlam.le ha, ht.2]
        change u₀ + lam * (∫ s in (0 : ℝ)..t, L s (uIter k s)) ≤ C₀ * Real.exp (rate * t); linarith
      refine ⟨hc_next, hnn_next, hub_next, (integrableOn_const
        (C := a + b * (C₀ * Real.exp (rate * T))) (hs := measure_Icc_lt_top.ne)).mono'
        (aestronglyMeasurable_caratheodory_comp hT hL_int hL_cont hc_next hnn_next)
        (ae_restrict_of_forall_mem measurableSet_Icc fun s hs ↦ ?_)⟩
      obtain ⟨h0, hle⟩ := hL_bd s hs _ (hnn_next s hs); rw [Real.norm_of_nonneg h0]
      nlinarith [(hub_next s hs).trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 hrate_nn)) hC₀_nn)]
  have hIter_mono : ∀ k : ℕ, ∀ t ∈ Icc 0 T, uIter k t ≤ uIter (k + 1) t := fun k ↦ by
    induction k with
    | zero =>
      intro t ht
      have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..t, L s u₀ :=
        intervalIntegral.integral_nonneg ht.1 fun s hs ↦ (hL_bd s ⟨hs.1, hs.2.trans ht.2⟩ u₀ hu₀).1
      change u₀ ≤ u₀ + lam * ∫ s in (0 : ℝ)..t, L s u₀; linarith [mul_nonneg hlam.le hint_nn]
    | succ k ih =>
      intro t ht
      have hsub : uIcc 0 t ⊆ Icc 0 T := by
        rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2
      have hmono_int := intervalIntegral.integral_mono_on ht.1
        (((hIter_props k).2.2.2.mono_set hsub).intervalIntegrable)
        (((hIter_props (k + 1)).2.2.2.mono_set hsub).intervalIntegrable) fun s hs ↦
          hL_mono s ⟨hs.1, hs.2.trans ht.2⟩ ((hIter_props k).2.1 s ⟨hs.1, hs.2.trans ht.2⟩)
            ((hIter_props (k + 1)).2.1 s ⟨hs.1, hs.2.trans ht.2⟩) (ih s ⟨hs.1, hs.2.trans ht.2⟩)
      change u₀ + lam * (∫ s in (0 : ℝ)..t, L s (uIter k s)) ≤
        u₀ + lam * (∫ s in (0 : ℝ)..t, L s (uIter (k + 1) s))
      linarith [mul_le_mul_of_nonneg_left hmono_int hlam.le]
  let B_top : ℝ := C₀ * Real.exp (rate * T); let u : ℝ → ℝ := fun t ↦ ⨆ k : ℕ, uIter k t
  have hu_iter_le_B : ∀ k : ℕ, ∀ t ∈ Icc 0 T, uIter k t ≤ B_top := fun k t ht ↦
    ((hIter_props k).2.2.1 t ht).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hrate_nn)) hC₀_nn)
  have hu_bdd : ∀ t ∈ Icc 0 T, BddAbove (range fun k : ℕ ↦ uIter k t) :=
    fun t ht ↦ ⟨B_top, by rintro _ ⟨k, rfl⟩; exact hu_iter_le_B k t ht⟩
  have hu_nn : ∀ t ∈ Icc 0 T, 0 ≤ u t := fun t ht ↦ hu₀.trans (le_ciSup (hu_bdd t ht) 0)
  have hu_lim : ∀ t ∈ Icc 0 T, Tendsto (fun k ↦ uIter k t) atTop (𝓝 (u t)) := fun t ht ↦
    tendsto_atTop_ciSup (monotone_nat_of_le_succ fun k ↦ hIter_mono k t ht) (hu_bdd t ht)
  have hL_lim : ∀ s ∈ Icc 0 T, Tendsto (fun k ↦ L s (uIter k s)) atTop (𝓝 (L s (u s))) :=
    fun s hs ↦ ((hL_cont s hs) (u s) (hu_nn s hs)).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hu_lim s hs)
        (Eventually.of_forall fun k ↦ (hIter_props k).2.1 s hs))
  have hLu_int : IntegrableOn (fun s ↦ L s (u s)) (Icc 0 T) :=
    (integrableOn_const (C := a + b * B_top) (hs := measure_Icc_lt_top.ne)).mono'
      (aestronglyMeasurable_of_tendsto_ae atTop (fun k ↦ (hIter_props k).2.2.2.aestronglyMeasurable)
        (ae_restrict_of_forall_mem measurableSet_Icc hL_lim))
      (ae_restrict_of_forall_mem measurableSet_Icc fun s hs ↦ by
        obtain ⟨h0, hle⟩ := hL_bd s hs (u s) (hu_nn s hs)
        rw [Real.norm_of_nonneg h0]; nlinarith [ciSup_le fun k ↦ hu_iter_le_B k s hs])
  have hu_eq : ∀ t ∈ Icc 0 T, u t = u₀ + lam * ∫ s in (0 : ℝ)..t, L s (u s) := fun t ht ↦ by
    have hint_lim : Tendsto (fun k ↦ ∫ s in (0 : ℝ)..t, L s (uIter k s)) atTop
        (𝓝 (∫ s in (0 : ℝ)..t, L s (u s))) := by
      simp_rw [intervalIntegral.integral_of_le ht.1]
      exact tendsto_integral_of_dominated_convergence (fun _ ↦ a + b * B_top)
        (fun k ↦ ((hIter_props k).2.2.2.mono_set
          (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2))).aestronglyMeasurable)
        (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        (fun k ↦ ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ by
          have hsT : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.trans ht.2⟩
          obtain ⟨h0, hle⟩ := hL_bd s hsT _ ((hIter_props k).2.1 s hsT)
          rw [Real.norm_of_nonneg h0]; nlinarith [hu_iter_le_B k s hsT])
        (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ hL_lim s ⟨hs.1.le, hs.2.trans ht.2⟩)
    exact tendsto_nhds_unique ((tendsto_add_atTop_iff_nat 1).mpr (hu_lim t ht))
      (tendsto_const_nhds.add (hint_lim.const_mul lam))
  exact ⟨u, (continuousOn_const.add (continuousOn_const.mul (uIcc_of_le hT ▸
    intervalIntegral.continuousOn_primitive_interval (uIcc_of_le hT ▸ hLu_int)))).congr
    fun t ht ↦ hu_eq t ht, hu_nn, hu_eq⟩

/-- **Global existence for the monotone comparison Volterra integral equation** (bounded $L$). -/
theorem exists_global_comparison_solution_of_bounded {T lam u₀ M : ℝ} {L : ℝ → ℝ → ℝ}
    (hT : 0 ≤ T) (hlam : 0 < lam) (hu₀ : 0 ≤ u₀) (hM : 0 ≤ M)
    (hL_int : ∀ u ≥ 0, IntegrableOn (fun s ↦ L s u) (Icc 0 T))
    (hL_cont : ∀ t ∈ Icc 0 T, ContinuousOn (L t) (Ici 0))
    (hL_mono : ∀ t ∈ Icc 0 T, MonotoneOn (L t) (Ici 0))
    (hL_bd : ∀ t ∈ Icc 0 T, ∀ u ≥ 0, 0 ≤ L t u ∧ L t u ≤ M) :
    ∃ u : ℝ → ℝ, ContinuousOn u (Icc 0 T) ∧ (∀ t ∈ Icc 0 T, 0 ≤ u t) ∧
      ∀ t ∈ Icc 0 T, u t = u₀ + lam * ∫ s in (0 : ℝ)..t, L s (u s) :=
  exists_global_comparison_solution (a := M) (b := 0) hT hlam hu₀ hM le_rfl hL_int hL_cont hL_mono
    fun t ht u hu ↦ by simpa using hL_bd t ht u hu

end ComparisonIntegralEquation

/-! ### Bihari–Osgood Volterra zero-integral lemma and non-Osgood counterexample -/

section VolterraOsgoodAndErrata2

/-- **Bihari–Osgood zero-integral lemma for Volterra comparison inequalities** (with integrable
weight $m \in L^1([0, T])$). -/
theorem eq_zero_of_volterra_osgood_bound {T γ : ℝ} {K : ℝ → ℝ → ℝ} {m ρ z : ℝ → ℝ}
    (hγ : 0 < γ) (hρ : ODE.IsOsgoodModulus ρ)
    (hm : IntegrableOn m (Icc 0 T)) (hm₀ : ∀ s ∈ Icc 0 T, 0 ≤ m s)
    (hK : ∀ s ∈ Icc 0 T, ∀ u ≥ 0, K s u ≤ m s * ρ u)
    (hz : ContinuousOn z (Icc 0 T)) (hz₀ : ∀ t ∈ Icc 0 T, 0 ≤ z t)
    (hK_int : ∀ t ∈ Icc 0 T, IntervalIntegrable (fun s ↦ K s (z s)) volume 0 t)
    (hle : ∀ t ∈ Icc 0 T, z t ≤ γ * ∫ s in (0 : ℝ)..t, K s (z s)) :
    ∀ t ∈ Icc 0 T, z t = 0 := by
  intro t₁ ht₁
  by_contra hne
  have hzp : 0 < z t₁ := lt_of_le_of_ne (hz₀ t₁ ht₁) (Ne.symm hne)
  have hT_nn : 0 ≤ T := ht₁.1.trans ht₁.2
  have hρz_cont : ContinuousOn (fun s ↦ ρ (z s)) (Icc 0 T) := hρ.1.comp hz hz₀
  obtain ⟨B₀, hB₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hρz_cont
  let B : ℝ := max B₀ 1
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right B₀ 1)
  have hρz_bd : ∀ s ∈ Icc 0 T, 0 ≤ ρ (z s) ∧ ρ (z s) ≤ B := fun s hs ↦ by
    have h0 : 0 ≤ ρ (z s) := by
      rw [← hρ.2.2.1]; exact hρ.2.1 le_rfl (hz₀ s hs) (hz₀ s hs)
    have hb := hB₀ s hs; rw [Real.norm_of_nonneg h0] at hb
    exact ⟨h0, hb.trans (le_max_left B₀ 1)⟩
  let δ : ℝ := z t₁ + 1
  have hδ_pos : 0 < δ := by linarith
  let M_int : ℝ := ∫ s in Icc 0 T, γ * m s
  let R : ℝ := (∫ r in z t₁..δ, (ρ r)⁻¹) + M_int + 1
  obtain ⟨ε, hε_mem, hε_gt⟩ :=
    (Filter.Eventually.and (Ioo_mem_nhdsGT (lt_min hzp zero_lt_one))
      ((hρ.2.2.2.2 δ hδ_pos).eventually_gt_atTop R)).exists
  have hε_pos : 0 < ε := hε_mem.1
  have hε_lt_z : ε < z t₁ := hε_mem.2.trans_le (min_le_left _ _)
  have hε_lt_one : ε < 1 := hε_mem.2.trans_le (min_le_right _ _)
  let η : ℝ := ε / (2 * B + 2)
  have hη_pos : 0 < η := by positivity
  have hη_lt_one : η < 1 := by
    dsimp only [η]; rw [div_lt_one (by positivity)]; linarith
  have hm_γ : IntegrableOn (fun s ↦ γ * m s) (Icc 0 T) := hm.const_mul γ
  have : IsFiniteMeasure (volume.restrict (Icc 0 T)) := ⟨by simp [Real.volume_Icc]⟩
  obtain ⟨g, hg_err, hg_int⟩ := hm_γ.exists_boundedContinuous_integral_sub_le hη_pos
  let gPos : ℝ → ℝ := fun s ↦ max (g s) 0
  have hgPos_cont : Continuous gPos := (g.continuous.max continuous_const)
  have hgPos_nn : ∀ s, 0 ≤ gPos s := fun s ↦ le_max_right (g s) 0
  have hgPos_err : ∀ s ∈ Icc 0 T, |γ * m s - gPos s| ≤ ‖γ * m s - g s‖ := fun s hs ↦ by
    have hm_nn : 0 ≤ γ * m s := mul_nonneg hγ.le (hm₀ s hs)
    rw [Real.norm_eq_abs, abs_le]
    cases le_total (g s) 0 with
    | inl hle0 =>
      simp only [gPos, max_eq_right hle0, sub_zero]
      have hdiff_le : γ * m s ≤ |γ * m s - g s| := by
        have : γ * m s ≤ γ * m s - g s := by linarith
        exact this.trans (le_abs_self _)
      exact ⟨(neg_nonpos.mpr (abs_nonneg _)).trans hm_nn, hdiff_le⟩
    | inr hge0 =>
      simp only [gPos, max_eq_left hge0]
      exact ⟨neg_abs_le _, le_abs_self _⟩
  have hbihari_le : ∀ t ∈ Icc 0 t₁, z t ≤ ε + ∫ s in (0 : ℝ)..t, gPos s * ρ (z s) := by
    intro t ht
    have hsub_t : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right (ht.2.trans ht₁.2)
    have hsub_u : uIcc 0 t ⊆ Icc 0 T := by rwa [uIcc_of_le ht.1]
    have hmρ_int : IntegrableOn (fun s ↦ (γ * m s) * ρ (z s)) (Icc 0 t) := by
      refine ((hm_γ.mono_set hsub_t).const_mul B).mono'
        (((hm_γ.mono_set hsub_t).aestronglyMeasurable).mul
          ((hρz_cont.mono hsub_t).aestronglyMeasurable measurableSet_Icc))
        (ae_restrict_of_forall_mem measurableSet_Icc fun s hs ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hγ.le (hm₀ s (hsub_t hs)))
        (hρz_bd s (hsub_t hs)).1)]
      exact (mul_le_mul_of_nonneg_left (hρz_bd s (hsub_t hs)).2
        (mul_nonneg hγ.le (hm₀ s (hsub_t hs)))).trans_eq (mul_comm _ _)
    have hgρ_int : IntegrableOn (fun s ↦ gPos s * ρ (z s)) (Icc 0 t) :=
      ((hgPos_cont.continuousOn.mul (hρz_cont.mono hsub_t)).integrableOn_Icc)
    have herr_int : IntegrableOn (fun s ↦ ‖γ * m s - g s‖) (Icc 0 T) :=
      (hm_γ.sub hg_int).norm
    have hBerr_int : IntegrableOn (fun s ↦ B * ‖γ * m s - g s‖) (Icc 0 t) :=
      (herr_int.mono_set hsub_t).const_mul B
    have hmono1 : (∫ s in (0 : ℝ)..t, γ * K s (z s)) ≤
        ∫ s in (0 : ℝ)..t, (γ * m s) * ρ (z s) := by
      refine intervalIntegral.integral_mono_on ht.1
        ((hK_int t ⟨ht.1, ht.2.trans ht₁.2⟩).const_mul γ)
        ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr hmρ_int) fun s hs ↦ ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hK s (hsub_t hs) (z s) (hz₀ s (hsub_t hs))) hγ.le
    have hmono2 : (∫ s in (0 : ℝ)..t, (γ * m s) * ρ (z s)) ≤
        ∫ s in (0 : ℝ)..t, (gPos s * ρ (z s) + B * ‖γ * m s - g s‖) := by
      refine intervalIntegral.integral_mono_on ht.1
        ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr hmρ_int)
        ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr (hgρ_int.add hBerr_int))
        fun s hs ↦ ?_
      have h1 : γ * m s ≤ gPos s + ‖γ * m s - g s‖ := by
        linarith [le_abs_self (γ * m s - gPos s), hgPos_err s (hsub_t hs)]
      calc (γ * m s) * ρ (z s)
          ≤ (gPos s + ‖γ * m s - g s‖) * ρ (z s) :=
            mul_le_mul_of_nonneg_right h1 (hρz_bd s (hsub_t hs)).1
        _ = gPos s * ρ (z s) + ‖γ * m s - g s‖ * ρ (z s) := add_mul _ _ _
        _ ≤ gPos s * ρ (z s) + B * ‖γ * m s - g s‖ := by
            rw [mul_comm B _]; gcongr; exact (hρz_bd s (hsub_t hs)).2
    have hadd : (∫ s in (0 : ℝ)..t, (gPos s * ρ (z s) + B * ‖γ * m s - g s‖)) =
        (∫ s in (0 : ℝ)..t, gPos s * ρ (z s)) + B * ∫ s in (0 : ℝ)..t, ‖γ * m s - g s‖ := by
      rw [intervalIntegral.integral_add
        ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr hgρ_int)
        ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr hBerr_int),
        intervalIntegral.integral_const_mul]
    have herr_le : ∫ s in (0 : ℝ)..t, ‖γ * m s - g s‖ ≤ η := by
      rw [intervalIntegral.integral_of_le ht.1, ← integral_Icc_eq_integral_Ioc]
      exact (setIntegral_mono_set herr_int (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (Eventually.of_forall hsub_t)).trans hg_err
    have hBη_le : B * η ≤ ε := by
      dsimp only [η]; rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith [hB_pos, hε_pos]
    calc z t ≤ γ * ∫ s in (0 : ℝ)..t, K s (z s) := hle t ⟨ht.1, ht.2.trans ht₁.2⟩
      _ = ∫ s in (0 : ℝ)..t, γ * K s (z s) := (intervalIntegral.integral_const_mul γ _).symm
      _ ≤ ∫ s in (0 : ℝ)..t, (γ * m s) * ρ (z s) := hmono1
      _ ≤ ∫ s in (0 : ℝ)..t, (gPos s * ρ (z s) + B * ‖γ * m s - g s‖) := hmono2
      _ = (∫ s in (0 : ℝ)..t, gPos s * ρ (z s)) + B * ∫ s in (0 : ℝ)..t, ‖γ * m s - g s‖ := hadd
      _ ≤ (∫ s in (0 : ℝ)..t, gPos s * ρ (z s)) + B * η := by gcongr
      _ ≤ ε + ∫ s in (0 : ℝ)..t, gPos s * ρ (z s) := by linarith
  have hsub₁ : Icc 0 t₁ ⊆ Icc 0 T := Icc_subset_Icc_right ht₁.2
  have hbihari := ODE.bihari_lasalle (hz.mono hsub₁) (fun t ht ↦ hz₀ t (hsub₁ ht))
    hgPos_cont.continuousOn (fun t _ ↦ hgPos_nn t) hε_pos hδ_pos
    hρ.1 hρ.2.1 hρ.2.2.2.1 hbihari_le ⟨ht₁.1, le_rfl⟩ hzp
  simp only [ODE.bihariPrimitive_def] at hbihari
  have hgPos_int_le : ∫ s in (0 : ℝ)..t₁, gPos s ≤ M_int + η := by
    have herr_int : IntegrableOn (fun s ↦ ‖γ * m s - g s‖) (Icc 0 T) :=
      (hm_γ.sub hg_int).norm
    have h1 : ∫ s in (0 : ℝ)..t₁, gPos s ≤ ∫ s in (0 : ℝ)..t₁, (γ * m s + ‖γ * m s - g s‖) := by
      refine intervalIntegral.integral_mono_on ht₁.1
        (hgPos_cont.continuousOn.intervalIntegrable)
        ((intervalIntegrable_iff_integrableOn_Icc_of_le ht₁.1).mpr
          ((hm_γ.mono_set hsub₁).add (herr_int.mono_set hsub₁)))
        fun s hs ↦ ?_
      have h_err := hgPos_err s (hsub₁ hs)
      rw [Real.norm_eq_abs] at h_err ⊢
      linarith [neg_abs_le (γ * m s - gPos s)]
    have h2 : ∫ s in (0 : ℝ)..t₁, (γ * m s + ‖γ * m s - g s‖) =
        (∫ s in (0 : ℝ)..t₁, γ * m s) + ∫ s in (0 : ℝ)..t₁, ‖γ * m s - g s‖ :=
      intervalIntegral.integral_add
        ((intervalIntegrable_iff_integrableOn_Icc_of_le ht₁.1).mpr (hm_γ.mono_set hsub₁))
        ((intervalIntegrable_iff_integrableOn_Icc_of_le ht₁.1).mpr (herr_int.mono_set hsub₁))
    have h3 : ∫ s in (0 : ℝ)..t₁, γ * m s ≤ M_int := by
      rw [intervalIntegral.integral_of_le ht₁.1, ← integral_Icc_eq_integral_Ioc]
      exact setIntegral_mono_set hm_γ
        (ae_restrict_of_forall_mem measurableSet_Icc fun s hs ↦ mul_nonneg hγ.le (hm₀ s hs))
        (Eventually.of_forall hsub₁)
    have h4 : ∫ s in (0 : ℝ)..t₁, ‖γ * m s - g s‖ ≤ η := by
      rw [intervalIntegral.integral_of_le ht₁.1, ← integral_Icc_eq_integral_Ioc]
      exact (setIntegral_mono_set herr_int (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (Eventually.of_forall hsub₁)).trans hg_err
    linarith
  have h_symm₁ := intervalIntegral.integral_symm (μ := volume) (f := fun σ ↦ (ρ σ)⁻¹) (z t₁) δ
  have h_symm₂ := intervalIntegral.integral_symm (μ := volume) (f := fun σ ↦ (ρ σ)⁻¹) ε δ
  linarith

/-- **Non-Osgood counterexample when reciprocal divergence is omitted**. -/
theorem errata_lemma_3_2_non_osgood_counterexample {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] :
    IsScalarCaratheodoryPairOn 1 (fun _ x ↦ Real.sqrt (min (max x 0) 1)) (fun _ _ ↦ 0) ∧
      (∀ _ _ : ℝ, (0 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 1) ∧
      IsScalarMomentGrowthBoundOn P 1
        (fun _ x ↦ Real.sqrt (min (max x 0) 1)) (fun _ _ ↦ 0) (fun _ _ ↦ 1) ∧
      (∀ (_ : ℝ) u, 0 ≤ Real.sqrt (min (max u 0) 1) ∧ Real.sqrt (min (max u 0) 1) ≤ 1) ∧
      (∀ _ : ℝ, ConcaveOn ℝ (Ici 0) (fun u ↦ Real.sqrt (min (max u 0) 1))) ∧
      IsScalarMomentDiffBoundOn P 1 (fun _ x ↦ Real.sqrt (min (max x 0) 1)) (fun _ _ ↦ 0)
        (fun _ u ↦ Real.sqrt (min (max u 0) 1)) ∧
      (∀ u ≥ 0, LocallyIntegrable (fun _ : ℝ ↦ Real.sqrt (min (max u 0) 1)) volume) ∧
      (∀ _ ∈ Icc (0 : ℝ) 1, ContinuousOn (fun u ↦ Real.sqrt (min (max u 0) 1)) (Ici 0)) ∧
      (∀ _ ∈ Icc (0 : ℝ) 1, MonotoneOn (fun u ↦ Real.sqrt (min (max u 0) 1)) (Ici 0)) ∧
      (∀ _ : ℝ, Real.sqrt (min (max (0 : ℝ) 0) 1) = 0) ∧
      ContinuousOn (fun t : ℝ ↦ t ^ 2 / 4) (Icc 0 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ t ^ 2 / 4) ∧ (0 : ℝ) ^ 2 / 4 = 0 ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        t ^ 2 / 4 ≤ 1 * ∫ s in (0 : ℝ)..t, Real.sqrt (min (max (s ^ 2 / 4) 0) 1)) ∧
      (1 : ℝ) ^ 2 / 4 = 1 / 4 ∧ (1 : ℝ) ^ 2 / 4 ≠ 0 := by
  let φ : ℝ → ℝ := fun x ↦ Real.sqrt (min (max x 0) 1)
  have hφ_cont : Continuous φ :=
    Real.continuous_sqrt.comp ((continuous_id.max continuous_const).min continuous_const)
  have hφ_bd : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1 := fun x ↦
    ⟨Real.sqrt_nonneg _, (Real.sqrt_le_sqrt (min_le_right (max x 0) 1)).trans_eq Real.sqrt_one⟩
  have hφ_mono : Monotone φ := fun x y hxy ↦
    Real.sqrt_le_sqrt (min_le_min_right 1 (max_le_max_right 0 hxy))
  have hφ_conc : ConcaveOn ℝ (Ici 0) φ := by
    refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]
    have hsqrt_jen : a * Real.sqrt x + b * Real.sqrt y ≤ Real.sqrt (a * x + b * y) := by
      have hcs : a * x + b * y - (a * Real.sqrt x + b * Real.sqrt y) ^ 2 =
          a * b * (Real.sqrt x - Real.sqrt y) ^ 2 := by
        calc a * x + b * y - (a * Real.sqrt x + b * Real.sqrt y) ^ 2
            = (a + b) * (a * x + b * y) - (a * Real.sqrt x + b * Real.sqrt y) ^ 2 := by
              rw [hab, one_mul]
          _ = a * b * (Real.sqrt x - Real.sqrt y) ^ 2 +
              (a ^ 2 + a * b) * (x - Real.sqrt x ^ 2) +
              (b ^ 2 + a * b) * (y - Real.sqrt y ^ 2) := by ring
          _ = a * b * (Real.sqrt x - Real.sqrt y) ^ 2 := by
              rw [Real.sq_sqrt hx, Real.sq_sqrt hy]; ring
      exact (Real.le_sqrt (by positivity) (add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy))).mpr
        (by linarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (Real.sqrt x - Real.sqrt y))])
    have hφ_le : ∀ u ≥ 0, φ u ≤ Real.sqrt u := fun u hu ↦ by
      dsimp only [φ]; rw [max_eq_left hu]; exact Real.sqrt_le_sqrt (min_le_left u 1)
    dsimp only [φ]; rw [max_eq_left (add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy))]
    rcases le_total (a * x + b * y) 1 with hle1 | hge1
    · rw [min_eq_left hle1]
      exact (add_le_add (mul_le_mul_of_nonneg_left (hφ_le x hx) ha)
        (mul_le_mul_of_nonneg_left (hφ_le y hy) hb)).trans hsqrt_jen
    · rw [min_eq_right hge1, Real.sqrt_one]; nlinarith [(hφ_bd x).2, (hφ_bd y).2]
  have hφ_diff : ∀ x y : ℝ, ‖φ x - φ y‖ ^ 2 + ‖(0 : ℝ) - 0‖ ^ 2 ≤ φ (‖x - y‖ ^ 2) := fun x y ↦ by
    simp only [Real.norm_eq_abs, sq_abs, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, add_zero]
    let a : ℝ := min (max x 0) 1
    let b : ℝ := min (max y 0) 1
    have ha0 : 0 ≤ a := le_min (le_max_right x 0) zero_le_one
    have hb0 : 0 ≤ b := le_min (le_max_right y 0) zero_le_one
    have hsqrt_diff : (Real.sqrt a - Real.sqrt b) ^ 2 ≤ |a - b| := by
      have hsq_pos : ∀ u v : ℝ, 0 ≤ u → u ≤ v → (Real.sqrt v - Real.sqrt u) ^ 2 ≤ v - u :=
        fun u v hu huv ↦ by
          have h1 : Real.sqrt v - Real.sqrt u ≤ Real.sqrt v + Real.sqrt u := by
            linarith [Real.sqrt_nonneg u]
          rw [sq]
          calc (Real.sqrt v - Real.sqrt u) * (Real.sqrt v - Real.sqrt u)
              ≤ (Real.sqrt v - Real.sqrt u) * (Real.sqrt v + Real.sqrt u) :=
                mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr (Real.sqrt_le_sqrt huv))
            _ = v - u := by nlinarith [Real.sq_sqrt hu, Real.sq_sqrt (hu.trans huv)]
      rcases le_total b a with hba | hab
      · rw [abs_of_nonneg (sub_nonneg.mpr hba)]; exact hsq_pos b a hb0 hba
      · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hab),
          show (Real.sqrt a - Real.sqrt b) ^ 2 = (Real.sqrt b - Real.sqrt a) ^ 2 by ring]
        exact hsq_pos a b ha0 hab
    have hab_lip : |a - b| ≤ |x - y| := by
      simpa [Real.dist_eq, a, b] using
        ((LipschitzWith.id.max_const (0 : ℝ)).min_const 1).dist_le_mul x y
    have hab_le_one : |a - b| ≤ 1 := abs_sub_le_iff.mpr
      ⟨by linarith [min_le_right (max x 0) 1], by linarith [min_le_right (max y 0) 1]⟩
    have hrhs_eq : φ ((x - y) ^ 2) = min |x - y| 1 := by
      dsimp only [φ]; rw [max_eq_left (sq_nonneg _)]
      rcases le_total |x - y| 1 with hle1 | hge1
      · rw [min_eq_left (by nlinarith [sq_abs (x - y), abs_nonneg (x - y)]),
          min_eq_left hle1, Real.sqrt_sq_eq_abs]
      · rw [min_eq_right (by nlinarith [sq_abs (x - y)]), min_eq_right hge1, Real.sqrt_one]
    rw [hrhs_eq]; exact hsqrt_diff.trans (le_min hab_lip hab_le_one)
  have hcara : IsScalarCaratheodoryPairOn 1 (fun _ x ↦ φ x) (fun _ _ ↦ 0) :=
    isScalarCaratheodoryPairOn_iff.mpr
      ⟨fun _ ↦ stronglyMeasurable_const.indicator measurableSet_Icc,
        fun _ ↦ stronglyMeasurable_const.indicator measurableSet_Icc,
        fun _ _ ↦ hφ_cont, fun _ _ ↦ continuous_const⟩
  have hgrowth : IsScalarMomentGrowthBoundOn P 1 (fun _ x ↦ φ x) (fun _ _ ↦ 0) (fun _ _ ↦ 1) := by
    rw [isScalarMomentGrowthBoundOn_iff]
    intro _ _ X hX
    have hint : Integrable (fun ω ↦ ‖φ (X ω)‖ ^ 2) P :=
      (integrable_const (1 : ℝ)).mono'
        (((hφ_cont.comp_aestronglyMeasurable hX.aestronglyMeasurable).norm).pow 2)
        (Eventually.of_forall fun ω ↦ by
          obtain ⟨h0, h1⟩ := hφ_bd (X ω)
          rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg h0]; nlinarith)
    refine ⟨hint, by simp, ?_⟩
    have hle1 := integral_mono hint (integrable_const (1 : ℝ)) fun ω ↦ by
      obtain ⟨h0, h1⟩ := hφ_bd (X ω); rw [Real.norm_of_nonneg h0]; nlinarith
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      integral_zero, add_zero]
    simpa [integral_const, probReal_univ] using hle1
  have hvolterra : ∀ t ∈ Icc (0 : ℝ) 1,
      t ^ 2 / 4 ≤ 1 * ∫ s in (0 : ℝ)..t, φ (s ^ 2 / 4) := fun t ht ↦ by
    have hcongr : ∫ s in (0 : ℝ)..t, φ (s ^ 2 / 4) = ∫ s in (0 : ℝ)..t, s / 2 := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le ht.1] at hs; dsimp only [φ]
      rw [max_eq_left (by positivity), min_eq_left (by nlinarith [hs.1, hs.2.trans ht.2]),
        show s ^ 2 / 4 = (s / 2) ^ 2 by ring, Real.sqrt_sq (by linarith [hs.1])]
    have hint_eval : ∫ s in (0 : ℝ)..t, s / 2 = t ^ 2 / 4 := by
      have hd : ∀ s ∈ uIcc (0 : ℝ) t, HasDerivAt (fun r : ℝ ↦ r ^ 2 / 4) (s / 2) s :=
        fun s _ ↦ ((hasDerivAt_pow 2 s).div_const 4).congr_deriv (by simp; ring)
      simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((continuous_id.div_const 2).intervalIntegrable 0 t)
    rw [one_mul, hcongr, hint_eval]
  refine ⟨hcara, fun _ _ ↦ ⟨zero_le_one, le_rfl⟩, hgrowth, fun _ u ↦ hφ_bd u, fun _ ↦ hφ_conc,
    isScalarMomentDiffBoundOn_of_concaveOn (fun _ _ ↦ hφ_cont) (fun _ _ ↦ continuous_const)
      (fun _ _ ↦ hφ_conc) (fun _ _ ↦ hφ_cont.continuousOn) (fun _ _ ↦ hφ_mono.monotoneOn _)
      (fun _ _ ↦ hφ_diff),
    fun _ _ ↦ locallyIntegrable_const _, fun _ _ ↦ hφ_cont.continuousOn,
    fun _ _ ↦ hφ_mono.monotoneOn _, fun _ ↦ by simp, ((continuous_pow 2).div_const 4).continuousOn,
    fun _ _ ↦ by positivity, by norm_num, hvolterra, by norm_num, by norm_num⟩

end VolterraOsgoodAndErrata2

/-! ### Three-term power inequality and Hölder singular Volterra bridge -/

section SingularVolterraAndErrata3

/-- **Three-term power inequality**: for $a, b, c \ge 0$ and $n \ge 1$,
$(a + b + c)^n \le 3^{n - 1} (a^n + b^n + c^n)$. -/
theorem add_three_pow_le {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) {n : ℕ} (hn : 1 ≤ n) :
    (a + b + c) ^ n ≤ 3 ^ (n - 1) * (a ^ n + b ^ n + c ^ n) := by
  have hconv : ConvexOn ℝ (Ici (0 : ℝ)) (fun x : ℝ ↦ x ^ n) := convexOn_pow n
  have hbc : ((b + c) / 2) ^ n ≤ (1 / 2 : ℝ) * b ^ n + (1 / 2 : ℝ) * c ^ n := by
    have h := hconv.2 hb hc (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at h
    rwa [show (1 / 2 : ℝ) * b + (1 / 2 : ℝ) * c = (b + c) / 2 by ring] at h
  have habc : ((a + b + c) / 3) ^ n ≤ (1 / 3 : ℝ) * a ^ n + (2 / 3 : ℝ) * ((b + c) / 2) ^ n := by
    have h := hconv.2 ha (by positivity : 0 ≤ (b + c) / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num)
    simp only [smul_eq_mul] at h
    rwa [show (1 / 3 : ℝ) * a + (2 / 3 : ℝ) * ((b + c) / 2) = (a + b + c) / 3 by ring] at h
  have h3pow_pos : (0 : ℝ) < (3 : ℝ) ^ n := by positivity
  have hmul := mul_le_mul_of_nonneg_left
    (by linarith : ((a + b + c) / 3) ^ n ≤ (a ^ n + b ^ n + c ^ n) / 3) h3pow_pos.le
  have hlhs : (3 : ℝ) ^ n * ((a + b + c) / 3) ^ n = (a + b + c) ^ n := by
    rw [div_pow, mul_div_cancel₀ _ h3pow_pos.ne']
  have hrhs : (3 : ℝ) ^ n * ((a ^ n + b ^ n + c ^ n) / 3) =
      (3 : ℝ) ^ (n - 1) * (a ^ n + b ^ n + c ^ n) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; simp only [Nat.add_sub_cancel, pow_succ]; ring
  linarith

/-- Conjugate exponent $p(\alpha) = 2 / (3 - 2\alpha)$ for $\alpha \in (1/2, 1)$. -/
noncomputable def singularHolderExpP (α : ℝ) : ℝ := 2 / (3 - 2 * α)

/-- Definitional formula for `singularHolderExpP`. -/
theorem singularHolderExpP_def (α : ℝ) : singularHolderExpP α = 2 / (3 - 2 * α) := by rfl

/-- Conjugate exponent $q(\alpha) = 2 / (2\alpha - 1)$ for $\alpha \in (1/2, 1)$. -/
noncomputable def singularHolderExpQ (α : ℝ) : ℝ := 2 / (2 * α - 1)

/-- Definitional formula for `singularHolderExpQ`. -/
theorem singularHolderExpQ_def (α : ℝ) : singularHolderExpQ α = 2 / (2 * α - 1) := by rfl

/-- Explicit positive Hölder kernel constant on $[0, T]$ associated with $\alpha \in (1/2, 1)$. -/
noncomputable def singularKernelConst (α T : ℝ) : ℝ :=
  max T 1 * ((3 - 2 * α) / (2 * α - 1)) ^ ((3 - 2 * α) / (2 * α - 1))

/-- Definitional formula for `singularKernelConst`. -/
theorem singularKernelConst_def (α T : ℝ) :
    singularKernelConst α T = max T 1 * ((3 - 2 * α) / (2 * α - 1)) ^ ((3 - 2 * α) / (2 * α - 1)) :=
  by rfl

/-- For $\alpha \in (1/2, 1)$, `1 < singularHolderExpP α`. -/
theorem one_lt_singularHolderExpP {α : ℝ} (hα : α ∈ Ioo (1 / 2 : ℝ) 1) :
    1 < singularHolderExpP α := by
  rw [singularHolderExpP_def, one_lt_div (by linarith [hα.2])]; linarith [hα.1]

/-- For $\alpha \in (1/2, 1)$, `2 < singularHolderExpQ α`. -/
theorem two_lt_singularHolderExpQ {α : ℝ} (hα : α ∈ Ioo (1 / 2 : ℝ) 1) :
    2 < singularHolderExpQ α := by
  rw [singularHolderExpQ_def, lt_div_iff₀ (by linarith [hα.1])]; linarith [hα.2]

/-- `singularHolderExpP α` and `singularHolderExpQ α` are Hölder conjugate. -/
theorem holderConjugate_singularHolderExp {α : ℝ} (hα : α ∈ Ioo (1 / 2 : ℝ) 1) :
    (singularHolderExpP α).HolderConjugate (singularHolderExpQ α) := by
  rw [Real.holderConjugate_iff]; refine ⟨one_lt_singularHolderExpP hα, ?_⟩
  rw [singularHolderExpP_def, singularHolderExpQ_def, inv_div, inv_div]; ring

/-- Strict positivity of `singularKernelConst α T` for $\alpha \in (1/2, 1)$. -/
theorem singularKernelConst_pos {α : ℝ} (hα : α ∈ Ioo (1 / 2 : ℝ) 1) (T : ℝ) :
    0 < singularKernelConst α T := by
  rw [singularKernelConst_def]
  exact mul_pos (zero_lt_one.trans_le (le_max_right T 1))
    (Real.rpow_pos_of_pos (div_pos (by linarith [hα.2]) (by linarith [hα.1])) _)

private lemma integrableOn_and_integral_sub_rpow {a t r : ℝ} (hat : a < t) (hr : -1 < r) :
    IntegrableOn (fun s : ℝ ↦ (t - s) ^ r) (Ioo a t) ∧
      (∫ s in Ioo a t, (t - s) ^ r) = (t - a) ^ (r + 1) / (r + 1) := by
  have hr1_pos : 0 < r + 1 := by linarith
  have hcomp_int : IntervalIntegrable (fun s : ℝ ↦ (t - s) ^ r) volume a t := by
    simpa only [sub_sub_cancel, sub_zero] using
      (intervalIntegral.intervalIntegrable_rpow' (a := t - a) (b := 0) hr).comp_sub_left t
  refine ⟨((intervalIntegrable_iff_integrableOn_Ioc_of_le hat.le).mp hcomp_int).mono_set
    Ioo_subset_Ioc_self, ?_⟩
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hat.le,
    intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ r) t, sub_self,
    integral_rpow (Or.inl hr), Real.zero_rpow hr1_pos.ne', sub_zero]

/-- Explicit positive Hölder kernel constant on $[0, T]$ for $\alpha \in (1/2, 1)$ and exponent
$q > (2\alpha - 1)^{-1}$. -/
noncomputable def singularKernelConstOfExp (α T q : ℝ) : ℝ :=
  max T 1 ^ ((2 * α - 1) * q - 1) *
    ((q - 1) / ((2 * α - 1) * q - 1)) ^ (q - 1)

/-- Definitional formula for `singularKernelConstOfExp`. -/
theorem singularKernelConstOfExp_def (α T q : ℝ) :
    singularKernelConstOfExp α T q =
      max T 1 ^ ((2 * α - 1) * q - 1) *
        ((q - 1) / ((2 * α - 1) * q - 1)) ^ (q - 1) :=
  by rfl

/-- Strict positivity of `singularKernelConstOfExp α T q` for $\alpha \in (1/2, 1)$ and
$q > (2\alpha - 1)^{-1}$. -/
theorem singularKernelConstOfExp_pos {α q : ℝ} (hα : α ∈ Ioo (1 / 2 : ℝ) 1)
    (hq : (2 * α - 1)⁻¹ < q) (T : ℝ) :
    0 < singularKernelConstOfExp α T q := by
  have h2α_pos : 0 < 2 * α - 1 := by linarith [hα.1]
  have h2α_lt : 2 * α - 1 < 1 := by linarith [hα.2]
  have hq_gt_one : 1 < q :=
    lt_trans (one_lt_inv₀ h2α_pos |>.mpr h2α_lt) hq
  have hnum_pos : 0 < q - 1 := sub_pos.mpr hq_gt_one
  have hden_pos : 0 < (2 * α - 1) * q - 1 := by
    have := mul_lt_mul_of_pos_left hq h2α_pos
    rw [mul_inv_cancel₀ h2α_pos.ne'] at this
    linarith
  rw [singularKernelConstOfExp_def]
  exact mul_pos (Real.rpow_pos_of_pos (zero_lt_one.trans_le (le_max_right T 1)) _)
    (Real.rpow_pos_of_pos (div_pos hnum_pos hden_pos) _)

/-- **Sharp Hölder singular-to-$L^q$ Volterra kernel estimate** for any exponent
$q > (2\alpha - 1)^{-1}$. -/
theorem singular_volterra_rpow_le_of_lt {α T q t : ℝ} {g : ℝ → ℝ}
    (hα : α ∈ Ioo (1 / 2 : ℝ) 1) (hq : (2 * α - 1)⁻¹ < q) (ht : t ∈ Icc 0 T)
    (hg_nn : ∀ s ∈ Ioo 0 t, 0 ≤ g s)
    (hgq : IntegrableOn (fun s ↦ g s ^ q) (Ioo 0 t)) :
    IntegrableOn (fun s ↦ (t - s) ^ (2 * α - 2) * g s) (Ioo 0 t) ∧
      (∫ s in Ioo 0 t, (t - s) ^ (2 * α - 2) * g s) ^ q ≤
        singularKernelConstOfExp α T q * ∫ s in Ioo 0 t, g s ^ q := by
  have h2α : 0 < 2 * α - 1 := by linarith [hα.1]
  have h2α_lt : 2 * α - 1 < 1 := by linarith [hα.2]
  have hq_gt_one : 1 < q :=
    lt_trans (one_lt_inv₀ h2α |>.mpr h2α_lt) hq
  have hq_pos : 0 < q := zero_lt_one.trans hq_gt_one
  have hq1_pos : 0 < q - 1 := sub_pos.mpr hq_gt_one
  let p : ℝ := q / (q - 1)
  have hp_gt_one : 1 < p := by
    dsimp only [p]; rw [one_lt_div hq1_pos]; linarith
  have hp_pos : 0 < p := zero_lt_one.trans hp_gt_one
  have hpq : p.HolderConjugate q := by
    rw [Real.holderConjugate_iff]; refine ⟨hp_gt_one, ?_⟩
    dsimp only [p]; rw [inv_div]; field_simp [hq_pos.ne', hq1_pos.ne']; ring
  rcases ht.1.eq_or_lt with rfl | ht_pos
  · simp only [Ioo_self, IntegrableOn, Measure.restrict_empty, integrable_zero_measure,
      integral_zero_measure, mul_zero, true_and]; rw [Real.zero_rpow hq_pos.ne']
  · let μ : Measure ℝ := volume.restrict (Ioo 0 t)
    let r : ℝ := (2 * α - 2) * p
    let β : ℝ := ((2 * α - 1) * q - 1) / (q - 1)
    have hden_pos : 0 < (2 * α - 1) * q - 1 := by
      have := mul_lt_mul_of_pos_left hq h2α
      rw [mul_inv_cancel₀ h2α.ne'] at this
      linarith
    have hβ_pos : 0 < β := div_pos hden_pos hq1_pos
    have hr_add_one : r + 1 = β := by
      dsimp only [r, p, β]; field_simp [hq1_pos.ne']; ring
    have hg_meas : AEStronglyMeasurable g μ :=
      ((Real.continuous_rpow_const (by positivity : 0 ≤ 1 / q)).comp_aestronglyMeasurable
        hgq.aestronglyMeasurable).congr (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ by
          dsimp only [Function.comp_apply]
          rw [← Real.rpow_mul (hg_nn s hs), mul_one_div_cancel hq_pos.ne', Real.rpow_one])
    have hkern_meas : AEStronglyMeasurable (fun s ↦ (t - s) ^ (2 * α - 2)) μ :=
      ContinuousOn.aestronglyMeasurable (s := Ioo 0 t)
        ((continuousOn_const.sub continuousOn_id).rpow_const fun _ hs ↦
          Or.inl (sub_ne_zero.mpr hs.2.ne')) measurableSet_Ioo
    obtain ⟨hkern_p_int, hkern_p_val⟩ :=
      integrableOn_and_integral_sub_rpow ht_pos (by linarith : -1 < r)
    rw [sub_zero, hr_add_one] at hkern_p_val
    let f₁ : ℝ → ℝ≥0∞ := fun s ↦ ENNReal.ofReal ((t - s) ^ (2 * α - 2))
    let f₂ : ℝ → ℝ≥0∞ := fun s ↦ ENNReal.ofReal (g s)
    have hf₁_p : (∫⁻ s, f₁ s ^ p ∂μ) = ENNReal.ofReal (t ^ β / β) := by
      have hl := (ofReal_integral_eq_lintegral_ofReal hkern_p_int
        (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦
          Real.rpow_nonneg (sub_pos.mpr hs.2).le r)).symm
      rw [hkern_p_val] at hl
      refine (lintegral_congr_ae
        (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ ?_)).trans hl
      dsimp only [f₁, r]
      rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (sub_pos.mpr hs.2).le _) hp_pos.le,
        ← Real.rpow_mul (sub_pos.mpr hs.2).le]
    have hf₂_q : (∫⁻ s, f₂ s ^ q ∂μ) = ENNReal.ofReal (∫ s in Ioo 0 t, g s ^ q) :=
      (lintegral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ by
        dsimp only [f₂]; rw [ENNReal.ofReal_rpow_of_nonneg (hg_nn s hs) hq_pos.le])).trans
        (ofReal_integral_eq_lintegral_ofReal hgq (ae_restrict_of_forall_mem measurableSet_Ioo
          fun s hs ↦ Real.rpow_nonneg (hg_nn s hs) q)).symm
    have hprod_eq : (∫⁻ s, (f₁ * f₂) s ∂μ) =
        ∫⁻ s, ENNReal.ofReal ((t - s) ^ (2 * α - 2) * g s) ∂μ :=
      lintegral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ by
        dsimp only [Pi.mul_apply, f₁, f₂]
        rw [ENNReal.ofReal_mul (Real.rpow_nonneg (sub_pos.mpr hs.2).le _)])
    have hf₁_meas : AEMeasurable f₁ μ :=
      ENNReal.measurable_ofReal.comp_aemeasurable hkern_meas.aemeasurable
    have hf₂_meas : AEMeasurable f₂ μ :=
      ENNReal.measurable_ofReal.comp_aemeasurable hg_meas.aemeasurable
    have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq hf₁_meas hf₂_meas
    rw [hprod_eq, hf₁_p, hf₂_q] at hholder
    have hprod_int : IntegrableOn (fun s ↦ (t - s) ^ (2 * α - 2) * g s) (Ioo 0 t) := by
      refine ⟨hkern_meas.mul hg_meas, ?_⟩
      rw [HasFiniteIntegral, lintegral_congr_ae
        (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦
          Real.eNorm_eq_ofReal (mul_nonneg (Real.rpow_nonneg (sub_pos.mpr hs.2).le _)
            (hg_nn s hs)))]
      exact hholder.trans_lt (ENNReal.mul_lt_top
        (ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top)
        (ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top))
    refine ⟨hprod_int, ?_⟩
    have hint_g_nn : 0 ≤ ∫ s in Ioo 0 t, g s ^ q :=
      setIntegral_nonneg measurableSet_Ioo fun s hs ↦ Real.rpow_nonneg (hg_nn s hs) q
    have htβ_nn : 0 ≤ t ^ β / β := div_nonneg (Real.rpow_nonneg ht_pos.le β) hβ_pos.le
    have hreal_holder : (∫ s in Ioo 0 t, (t - s) ^ (2 * α - 2) * g s) ≤
        (t ^ β / β) ^ (1 / p) * (∫ s in Ioo 0 t, g s ^ q) ^ (1 / q) := by
      refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp ?_
      rw [ofReal_integral_eq_lintegral_ofReal hprod_int
        (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦
          mul_nonneg (Real.rpow_nonneg (sub_pos.mpr hs.2).le _) (hg_nn s hs)),
        ENNReal.ofReal_mul (Real.rpow_nonneg htβ_nn _),
        ← ENNReal.ofReal_rpow_of_nonneg htβ_nn (by positivity),
        ← ENNReal.ofReal_rpow_of_nonneg hint_g_nn (by positivity)]
      exact hholder
    have hpow_q := Real.rpow_le_rpow
      (setIntegral_nonneg measurableSet_Ioo fun s hs ↦
        mul_nonneg (Real.rpow_nonneg (sub_pos.mpr hs.2).le _) (hg_nn s hs)) hreal_holder hq_pos.le
    rw [Real.mul_rpow (Real.rpow_nonneg htβ_nn _) (Real.rpow_nonneg hint_g_nn _),
      ← Real.rpow_mul htβ_nn, ← Real.rpow_mul hint_g_nn,
      one_div_mul_cancel hq_pos.ne', Real.rpow_one] at hpow_q
    have hexp_qp : (1 / p) * q = q - 1 := by
      dsimp only [p]; field_simp [hq_pos.ne', hq1_pos.ne']
    have hβ_mul : β * (q - 1) = (2 * α - 1) * q - 1 := by
      dsimp only [β]; field_simp [hq1_pos.ne']
    rw [hexp_qp, div_eq_mul_inv (t ^ β) β,
      Real.mul_rpow (Real.rpow_nonneg ht_pos.le β) (inv_nonneg.mpr hβ_pos.le),
      ← Real.rpow_mul ht_pos.le, hβ_mul,
      show β⁻¹ = (q - 1) / ((2 * α - 1) * q - 1) by dsimp only [β]; rw [inv_div]] at hpow_q
    refine hpow_q.trans ?_; rw [singularKernelConstOfExp_def]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow ht_pos.le (ht.2.trans (le_max_left T 1)) hden_pos.le)
        (Real.rpow_nonneg (div_nonneg hq1_pos.le hden_pos.le) _)) hint_g_nn

/-- **Sharp Hölder singular-to-$L^q$ Volterra kernel estimate** at
$q = q(\alpha) = 2 / (2\alpha - 1)$. -/
theorem singular_volterra_rpow_le {α T t : ℝ} {g : ℝ → ℝ}
    (hα : α ∈ Ioo (1 / 2 : ℝ) 1) (ht : t ∈ Icc 0 T) (hg_nn : ∀ s ∈ Ioo 0 t, 0 ≤ g s)
    (hgq : IntegrableOn (fun s ↦ g s ^ singularHolderExpQ α) (Ioo 0 t)) :
    IntegrableOn (fun s ↦ (t - s) ^ (2 * α - 2) * g s) (Ioo 0 t) ∧
      (∫ s in Ioo 0 t, (t - s) ^ (2 * α - 2) * g s) ^ singularHolderExpQ α ≤
        singularKernelConst α T * ∫ s in Ioo 0 t, g s ^ singularHolderExpQ α := by
  have h2α : 0 < 2 * α - 1 := by linarith [hα.1]
  have hq : (2 * α - 1)⁻¹ < singularHolderExpQ α := by
    rw [singularHolderExpQ_def, inv_eq_one_div, div_lt_div_iff_of_pos_right h2α]; norm_num
  have hconst : singularKernelConstOfExp α T (singularHolderExpQ α) = singularKernelConst α T := by
    rw [singularKernelConstOfExp_def, singularKernelConst_def, singularHolderExpQ_def]
    have h1 : (2 * α - 1) * (2 / (2 * α - 1)) - 1 = 1 := by field_simp [h2α.ne']; ring
    have h2 : 2 / (2 * α - 1) - 1 = (3 - 2 * α) / (2 * α - 1) := by
      field_simp [h2α.ne']; ring
    rw [h1, h2, Real.rpow_one, div_one]
  simpa only [hconst] using singular_volterra_rpow_le_of_lt hα hq ht hg_nn hgq

/-- **Counterexample to Cauchy–Schwarz extraction on the singular Itô kernel**. -/
theorem errata_eq_3_11_singular_kernel_counterexample {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] :
    (3 / 4 : ℝ) ∈ Ioo (1 / 2 : ℝ) 1 ∧
      IsScalarCaratheodoryPairOn 1 (fun _ _ : ℝ ↦ (0 : ℝ))
        (fun s _ ↦ max 0 (16 * s - 15)) ∧
      (∀ _ _ : ℝ, (0 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 1) ∧
      IsScalarMomentGrowthBoundOn P 1 (fun _ _ : ℝ ↦ (0 : ℝ))
        (fun s _ ↦ max 0 (16 * s - 15)) (fun _ _ ↦ 1) ∧
      IsScalarMomentDiffBoundOn P 1 (fun _ _ : ℝ ↦ (0 : ℝ))
        (fun s _ ↦ max 0 (16 * s - 15)) (fun _ _ ↦ 0) ∧
      (1 ^ (2 * (3 / 4 : ℝ) - 1) / (Real.Gamma (3 / 4) ^ 2 * (2 * (3 / 4 : ℝ) - 1))) *
          (∫ s in Ioo 0 1, (max 0 (16 * s - 15)) ^ 2) <
        (1 / Real.Gamma (3 / 4) ^ 2) *
          ∫ s in Ioo 0 1, (1 - s) ^ (2 * (3 / 4 : ℝ) - 2) * (max 0 (16 * s - 15)) ^ 2 := by
  let α : ℝ := 3 / 4; let g : ℝ → ℝ := fun s ↦ (max 0 (16 * s - 15)) ^ 2
  have hα : α ∈ Ioo (1 / 2 : ℝ) 1 := ⟨by norm_num [α], by norm_num [α]⟩
  have hσ_s_cont : Continuous (fun s : ℝ ↦ max 0 (16 * s - 15)) :=
    continuous_const.max ((continuous_const.mul continuous_id).sub continuous_const)
  have hcara : IsScalarCaratheodoryPairOn 1 (fun _ _ : ℝ ↦ (0 : ℝ))
      (fun s _ ↦ max 0 (16 * s - 15)) :=
    isScalarCaratheodoryPairOn_iff.mpr
      ⟨fun _ ↦ stronglyMeasurable_const.indicator measurableSet_Icc,
        fun _ ↦ hσ_s_cont.stronglyMeasurable.indicator measurableSet_Icc,
        fun _ _ ↦ continuous_const, fun _ _ ↦ continuous_const⟩
  have hgrowth : IsScalarMomentGrowthBoundOn P 1 (fun _ _ : ℝ ↦ (0 : ℝ))
      (fun s _ ↦ max 0 (16 * s - 15)) (fun _ _ ↦ 1) :=
    isScalarMomentGrowthBoundOn_iff.mpr fun t ht _ _ ↦ by
    refine ⟨by simp, integrable_const _, ?_⟩
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, integral_zero,
      zero_add, integral_const, probReal_univ, one_smul,
      Real.norm_of_nonneg (le_max_left (0 : ℝ) (16 * t - 15))]
    nlinarith [max_le zero_le_one (by linarith [ht.2] : 16 * t - 15 ≤ 1),
      le_max_left (0 : ℝ) (16 * t - 15)]
  have hg_cont : Continuous g := hσ_s_cont.pow 2
  have hg_int : IntegrableOn g (Ioo 0 1) :=
    (hg_cont.continuousOn.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hgq_int : IntegrableOn (fun s ↦ g s ^ singularHolderExpQ α) (Ioo 0 1) :=
    ((hg_cont.rpow_const fun _ ↦ Or.inr (zero_le_two.trans (two_lt_singularHolderExpQ hα).le))
      |>.continuousOn.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hkern_int : IntegrableOn (fun s ↦ (1 - s) ^ (2 * α - 2) * g s) (Ioo 0 1) :=
    (singular_volterra_rpow_le (T := 1) hα ⟨zero_le_one, le_rfl⟩ (fun _ _ ↦ sq_nonneg _) hgq_int).1
  have hg_pos : 0 < ∫ s in Ioo 0 1, g s := by
    let J : Set ℝ := Icc (31 / 32) (63 / 64)
    have hJ_sub : J ⊆ Ioo 0 1 := fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hJ_le : (∫ _ in J, (1 / 4 : ℝ)) ≤ ∫ s in J, g s :=
      setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne))
        (hg_int.mono_set hJ_sub) measurableSet_Icc fun s hs ↦ by
          have hge := (by linarith [hs.1] : (1 / 2 : ℝ) ≤ 16 * s - 15).trans (le_max_right 0 _)
          dsimp only [g]; nlinarith
    have hJ_eval : (∫ _ in J, (1 / 4 : ℝ)) = 1 / 256 := by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by norm_num)]; norm_num
    linarith [setIntegral_mono_set hg_int (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (Eventually.of_forall hJ_sub)]
  have hint_four : 4 * (∫ s in Ioo 0 1, g s) ≤
      ∫ s in Ioo 0 1, (1 - s) ^ (2 * α - 2) * g s := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on (hg_int.const_mul 4) hkern_int measurableSet_Ioo fun s hs ↦ ?_
    rw [show 2 * α - 2 = -(1 / 2 : ℝ) by norm_num [α]]
    rcases le_or_gt s (15 / 16) with hs_le | hs_gt
    · have hg0 : g s = 0 := by
        dsimp only [g]; rw [max_eq_left (by linarith : 16 * s - 15 ≤ 0)]; ring
      simp [hg0]
    · have h1s_pos : 0 < 1 - s := by linarith [hs.2]
      have hsqrt_le : Real.sqrt (1 - s) ≤ 1 / 4 :=
        (Real.sqrt_le_sqrt (by linarith : 1 - s ≤ 1 / 16)).trans_eq
          (by rw [show (1 / 16 : ℝ) = (1 / 4 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)])
      have hrpow_ge : 4 ≤ (1 - s) ^ (-(1 / 2 : ℝ)) := by
        rw [Real.rpow_neg h1s_pos.le, ← Real.sqrt_eq_rpow]
        have hinv := inv_anti₀ (Real.sqrt_pos.mpr h1s_pos) hsqrt_le; norm_num at hinv; exact hinv
      exact mul_le_mul_of_nonneg_right hrpow_ge (sq_nonneg _)
  have hgamma_pos : 0 < Real.Gamma α := Real.Gamma_pos_of_pos (by norm_num [α])
  have hcoef : 1 ^ (2 * α - 1) / (Real.Gamma α ^ 2 * (2 * α - 1)) = (1 / Real.Gamma α ^ 2) * 2 := by
    rw [show 2 * α - 1 = 1 / 2 by norm_num [α], Real.one_rpow]; field_simp [hgamma_pos.ne']
  refine ⟨hα, hcara, fun _ _ ↦ ⟨zero_le_one, le_rfl⟩, hgrowth,
    isScalarMomentDiffBoundOn_iff.mpr fun _ _ _ _ _ _ ↦ by simp, ?_⟩
  change (1 ^ (2 * α - 1) / (Real.Gamma α ^ 2 * (2 * α - 1))) * (∫ s in Ioo 0 1, g s) <
    (1 / Real.Gamma α ^ 2) * ∫ s in Ioo 0 1, (1 - s) ^ (2 * α - 2) * g s
  rw [hcoef, mul_assoc]; exact mul_lt_mul_of_pos_left (by linarith) (by positivity)

/-- **Nonzero trajectory satisfying a singular Volterra inequality with `logPowModulus 1`**. -/
theorem errata_singular_osgood_volterra_counterexample :
    ODE.IsOsgoodModulus (logPowModulus 1) ∧
      ContinuousOn (fun t : ℝ ↦ if t ≤ 0 then (0 : ℝ) else Real.exp (-4 / t)) (Icc 0 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ if t ≤ 0 then (0 : ℝ) else Real.exp (-4 / t)) ∧
      (if (0 : ℝ) ≤ 0 then (0 : ℝ) else Real.exp (-4 / 0)) = 0 ∧
      0 < (if (1 : ℝ) ≤ 0 then (0 : ℝ) else Real.exp (-4 / 1)) ∧
      ∃ C > 0, ∀ t ∈ Icc (0 : ℝ) 1,
        (if t ≤ 0 then (0 : ℝ) else Real.exp (-4 / t)) ≤
          C * ∫ s in Ioo 0 t, (t - s) ^ (2 * (3 / 4 : ℝ) - 2) *
            logPowModulus 1 (if s ≤ 0 then (0 : ℝ) else Real.exp (-4 / s)) := by
  let α : ℝ := 3 / 4; let z : ℝ → ℝ := fun t ↦ if t ≤ 0 then 0 else Real.exp (-4 / t)
  have hα : α ∈ Ioo (1 / 2 : ℝ) 1 := ⟨by norm_num [α], by norm_num [α]⟩
  have hz_pos : ∀ t > 0, z t = Real.exp (-4 / t) := fun t ht ↦ by
    dsimp only [z]; split_ifs <;> linarith
  have hz_nonpos : ∀ t ≤ 0, z t = 0 := fun t ht ↦ by simp [z, ht]
  have hz_cont : Continuous z := by
    rw [continuous_iff_continuousAt]; intro t₀
    rcases lt_trichotomy t₀ 0 with ht₀ | rfl | ht₀
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [Iio_mem_nhds ht₀] with t ht; exact (hz_nonpos t ht.le).symm
    · rw [ContinuousAt, hz_nonpos 0 le_rfl, Metric.tendsto_nhds]; intro ε hε
      filter_upwards [Metric.ball_mem_nhds 0 (mul_pos (by norm_num : (0 : ℝ) < 4) hε)] with t ht
      rw [Real.dist_eq, sub_zero]
      rcases le_or_gt t 0 with ht_le | ht_pos
      · rw [hz_nonpos t ht_le, abs_zero]; exact hε
      · rw [hz_pos t ht_pos, abs_of_pos (Real.exp_pos _)]
        have ht_lt : t < 4 * ε := by
          rwa [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht_pos] at ht
        have hexp_inv : Real.exp (-4 / t) ≤ t / 4 := by
          rw [show -4 / t = -(4 / t) by ring, Real.exp_neg]
          have hinv := inv_anti₀ (div_pos (by norm_num) ht_pos)
            (by linarith [Real.add_one_le_exp (4 / t)] : 4 / t ≤ Real.exp (4 / t))
          rwa [inv_div] at hinv
        linarith
    · refine (ContinuousAt.comp (f := fun t : ℝ ↦ -4 / t) Real.continuous_exp.continuousAt
        (continuousAt_const.div continuousAt_id ht₀.ne')).congr ?_
      filter_upwards [Ioi_mem_nhds ht₀] with t ht; exact (hz_pos t ht).symm
  have hz_nn : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ z t := fun t _ ↦ by
    dsimp only [z]; split_ifs; exacts [le_rfl, (Real.exp_pos _).le]
  refine ⟨isOsgoodModulus_logPowModulus zero_lt_one le_rfl, hz_cont.continuousOn, hz_nn,
    by simp, by norm_num; positivity, Real.exp (4 / 3) / 4, by positivity, fun t ht ↦ ?_⟩
  rcases ht.1.eq_or_lt with rfl | ht_pos
  · simp
  · have hg_cont : Continuous (fun s ↦ logPowModulus 1 (z s)) :=
      (continuous_logPowModulus le_rfl).comp hz_cont
    have hgq_int : IntegrableOn
        (fun s ↦ (logPowModulus 1 (z s)) ^ singularHolderExpQ α) (Ioo 0 t) :=
      ((hg_cont.rpow_const fun _ ↦ Or.inr (zero_le_two.trans (two_lt_singularHolderExpQ hα).le))
        |>.continuousOn.integrableOn_Icc).mono_set Ioo_subset_Icc_self
    have hkern_int : IntegrableOn
        (fun s ↦ (t - s) ^ (2 * α - 2) * logPowModulus 1 (z s)) (Ioo 0 t) :=
      (singular_volterra_rpow_le (T := 1) hα ⟨ht_pos.le, ht.2⟩
        (fun s _ ↦ logPowModulus_nonneg 1 (z s)) hgq_int).1
    let a : ℝ := t - t ^ 2 / 4; let J : Set ℝ := Ioo a t
    have ha_pos : 0 < a := by dsimp only [a]; nlinarith [ht.2]
    have ha_lt_t : a < t := by dsimp only [a]; nlinarith
    have hJ_sub : J ⊆ Ioo 0 t := fun s hs ↦ ⟨ha_pos.trans hs.1, hs.2⟩
    let K_low : ℝ := (4 / t) * Real.exp (-4 / 3) * z t
    have hlow_on_J : ∀ s ∈ J, K_low ≤ logPowModulus 1 (z s) := fun s hs ↦ by
      have hs_pos : 0 < s := ha_pos.trans hs.1
      have hzs : z s = Real.exp (-4 / s) := hz_pos s hs_pos
      have hzs_lt_c : z s < Real.exp (-1) := by
        rw [hzs]
        exact Real.exp_lt_exp.mpr ((div_lt_iff₀ hs_pos).mpr (by linarith [hs.2.trans_le ht.2]))
      rw [logPowModulus_of_Ioo (by rw [hzs]; exact Real.exp_pos _) hzs_lt_c, Real.rpow_one, hzs,
        show -Real.log (Real.exp (-4 / s)) = 4 / s by rw [Real.log_exp]; ring]
      have hsa : t - t ^ 2 / 4 ≤ s := hs.1.le
      have h4s_upper : 4 / s ≤ 4 / t + 4 / 3 := by
        rw [show 4 / t + 4 / 3 = (12 + 4 * t) / (3 * t) by field_simp [ht_pos.ne']; ring,
          div_le_div_iff₀ hs_pos (by positivity)]
        nlinarith [mul_nonneg (sq_nonneg t) (sub_nonneg.mpr ht.2)]
      have hexp_ge : Real.exp (-4 / 3) * z t ≤ Real.exp (-4 / s) := by
        rw [hz_pos t ht_pos, ← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
        have h1 : -4 / s = -(4 / s) := by ring
        have h2 : -4 / t = -(4 / t) := by ring
        have h3 : (-4 : ℝ) / 3 = -(4 / 3) := by ring
        linarith
      dsimp only [K_low]
      calc (4 / t) * Real.exp (-4 / 3) * z t = (Real.exp (-4 / 3) * z t) * (4 / t) := by ring
        _ ≤ Real.exp (-4 / s) * (4 / s) := mul_le_mul hexp_ge
            (div_le_div_of_nonneg_left (by norm_num) hs_pos hs.2.le)
            (by positivity) (Real.exp_pos _).le
    obtain ⟨hJ_kern_int, hJ_kern_val⟩ :=
      integrableOn_and_integral_sub_rpow ha_lt_t (by norm_num : -1 < -(1 / 2 : ℝ))
    have hJ_kern_eval : (∫ s in J, (t - s) ^ (-(1 / 2 : ℝ))) = t := by
      dsimp only [J]
      rw [hJ_kern_val, show t - a = t ^ 2 / 4 by dsimp only [a]; ring,
        show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow,
        show t ^ 2 / 4 = (t / 2) ^ 2 by ring, Real.sqrt_sq (by linarith)]; ring
    have hexp_α : 2 * α - 2 = -(1 / 2 : ℝ) := by norm_num [α]
    have hkern_int' : IntegrableOn
        (fun s ↦ (t - s) ^ (-(1 / 2 : ℝ)) * logPowModulus 1 (z s)) (Ioo 0 t) := by
      rwa [hexp_α] at hkern_int
    have hint_ge_J : t * K_low ≤
        ∫ s in Ioo 0 t, (t - s) ^ (2 * α - 2) * logPowModulus 1 (z s) := by
      rw [hexp_α, show t * K_low = ∫ s in J, (t - s) ^ (-(1 / 2 : ℝ)) * K_low by
        rw [integral_mul_const, hJ_kern_eval]]
      exact (setIntegral_mono_on (hJ_kern_int.mul_const K_low) (hkern_int'.mono_set hJ_sub)
        measurableSet_Ioo fun s hs ↦ mul_le_mul_of_nonneg_left (hlow_on_J s hs)
          (Real.rpow_nonneg (sub_pos.mpr hs.2).le _)).trans
        (setIntegral_mono_set hkern_int' (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦
          mul_nonneg (Real.rpow_nonneg (sub_pos.mpr hs.2).le _) (logPowModulus_nonneg 1 (z s)))
          (Eventually.of_forall hJ_sub))
    rw [show t * K_low = 4 * Real.exp (-4 / 3) * z t by
      dsimp only [K_low]; field_simp [ht_pos.ne']] at hint_ge_J
    have hmul := mul_le_mul_of_nonneg_left hint_ge_J (by positivity : 0 ≤ Real.exp (4 / 3) / 4)
    have hcancel : (Real.exp (4 / 3) / 4) * (4 * Real.exp (-4 / 3) * z t) = z t := by
      have h1 : Real.exp (4 / 3) * Real.exp (-4 / 3) = 1 := by rw [← Real.exp_add]; norm_num
      calc (Real.exp (4 / 3) / 4) * (4 * Real.exp (-4 / 3) * z t)
          = (Real.exp (4 / 3) * Real.exp (-4 / 3)) * z t := by ring
        _ = z t := by rw [h1, one_mul]
    change z t ≤ (Real.exp (4 / 3) / 4) *
      ∫ s in Ioo 0 t, (t - s) ^ (2 * α - 2) * logPowModulus 1 (z s)
    rwa [hcancel] at hmul

end SingularVolterraAndErrata3

end Papers.arxiv_1611_07618
