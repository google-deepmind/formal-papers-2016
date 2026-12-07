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

public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Basic.Real.Basic

/-!
# Shared Dispersion Definitions for Half-Infinite Quantum Graph Tubes

This module defines the shared exponential characters, Floquet dispersion relations, branch
sets, and polynomial/Laurent representations for Jeremy Tillay's *Spectra of Half-Infinite
Quantum Graph Tubes* (`arXiv:1601.05029v2`), under standard Lean axioms.

## Main declarations

* `chi`, `etaParam`: normalized exponential character `t ↦ exp (2 * π * I * t)` and branch twist.
* `dispCond1`, `dispCond2`, `dispCond3`, `dispersionBranch`: the three equivalent forms of the
  Floquet dispersion system and the `ℓ`-th solution branch.
* `dispersionPoly`, `dispersionLaurent`: polynomial and Laurent polynomial dispersion forms.
-/

public section

namespace Papers.arxiv_1601_05029

/-- The normalized complex exponential character `t ↦ exp (2 * π * I * t)`. -/
noncomputable def chi (t : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * t)

/-- Unapplied definitional equation for `chi`. -/
theorem chi_def :
    chi = fun t : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * t) := by
  rfl

/-- Applied definitional equation for `chi`. -/
@[simp]
theorem chi_apply (t : ℝ) :
    chi t = Complex.exp (2 * Real.pi * Complex.I * t) := by
  rfl

/-- The branch phase parameter `η = χ(-ℓ / (β * δ))`. -/
noncomputable def etaParam (β δ ℓ : ℕ) : ℂ :=
  chi (-(ℓ : ℝ) / ((β : ℝ) * (δ : ℝ)))

/-- Unapplied definitional equation for `etaParam`. -/
theorem etaParam_def :
    etaParam = fun β δ ℓ : ℕ ↦ chi (-(ℓ : ℝ) / ((β : ℝ) * (δ : ℝ))) := by
  rfl

/-- Applied definitional equation for `etaParam`. -/
@[simp]
theorem etaParam_apply (β δ ℓ : ℕ) :
    etaParam β δ ℓ = chi (-(ℓ : ℝ) / ((β : ℝ) * (δ : ℝ))) := by
  rfl

/-- First form of the Floquet dispersion system (Equation (1.11), `thesis.tex:336-341`):
`z₁^(αδ) * z₂^(βδ) = 1` and `z₁ + z₁⁻¹ + z₂ + z₂⁻¹ = 4 cos μ` on `(ℂ*)²`. -/
def dispCond1 (α β δ : ℕ) (μ z₁ z₂ : ℂ) : Prop :=
  z₁ ≠ 0 ∧ z₂ ≠ 0 ∧ z₁ ^ (α * δ) * z₂ ^ (β * δ) = 1 ∧
    z₁ + z₁⁻¹ + z₂ + z₂⁻¹ = 4 * Complex.cos μ

/-- Unapplied definitional equation for `dispCond1`. -/
theorem dispCond1_def :
    dispCond1 = fun α β δ μ z₁ z₂ ↦
      z₁ ≠ 0 ∧ z₂ ≠ 0 ∧ z₁ ^ (α * δ) * z₂ ^ (β * δ) = 1 ∧
        z₁ + z₁⁻¹ + z₂ + z₂⁻¹ = 4 * Complex.cos μ := by
  rfl

/-- Applied equivalence for `dispCond1`. -/
theorem dispCond1_iff (α β δ : ℕ) (μ z₁ z₂ : ℂ) :
    dispCond1 α β δ μ z₁ z₂ ↔
      z₁ ≠ 0 ∧ z₂ ≠ 0 ∧ z₁ ^ (α * δ) * z₂ ^ (β * δ) = 1 ∧
        z₁ + z₁⁻¹ + z₂ + z₂⁻¹ = 4 * Complex.cos μ := by
  exact Iff.rfl

/-- Second form of the Floquet dispersion system indexed by `ℓ`
(Equation (1.13), `thesis.tex:357-365`). -/
def dispCond2 (α β δ ℓ : ℕ) (μ z₁ z₂ : ℂ) : Prop :=
  z₁ ≠ 0 ∧ z₂ ≠ 0 ∧ z₁ + z₁⁻¹ + z₂ + z₂⁻¹ = 4 * Complex.cos μ ∧
    z₁ ^ α * z₂ ^ β = chi ((ℓ : ℝ) / (δ : ℝ))

/-- Unapplied definitional equation for `dispCond2`. -/
theorem dispCond2_def :
    dispCond2 = fun (α β δ ℓ : ℕ) (μ z₁ z₂ : ℂ) ↦
      z₁ ≠ 0 ∧ z₂ ≠ 0 ∧ z₁ + z₁⁻¹ + z₂ + z₂⁻¹ = 4 * Complex.cos μ ∧
        z₁ ^ α * z₂ ^ β = chi ((ℓ : ℝ) / (δ : ℝ)) := by
  rfl

/-- Applied equivalence for `dispCond2`. -/
theorem dispCond2_iff (α β δ ℓ : ℕ) (μ z₁ z₂ : ℂ) :
    dispCond2 α β δ ℓ μ z₁ z₂ ↔
      z₁ ≠ 0 ∧ z₂ ≠ 0 ∧ z₁ + z₁⁻¹ + z₂ + z₂⁻¹ = 4 * Complex.cos μ ∧
        z₁ ^ α * z₂ ^ β = chi ((ℓ : ℝ) / (δ : ℝ)) := by
  exact Iff.rfl

/-- Third (single-variable) form of the Floquet dispersion system with auxiliary `z ∈ ℂ*`
(Equation (1.14), `thesis.tex:373-382`). -/
def dispCond3 (α β δ ℓ : ℕ) (μ z₁ z₂ z : ℂ) : Prop :=
  z ≠ 0 ∧
    (z ^ β + (z⁻¹) ^ β + etaParam β δ ℓ * z ^ α + (etaParam β δ ℓ)⁻¹ * (z⁻¹) ^ α =
      4 * Complex.cos μ) ∧
    z₁ = z ^ β ∧ z₂ = (etaParam β δ ℓ)⁻¹ * (z⁻¹) ^ α

/-- Unapplied definitional equation for `dispCond3`. -/
theorem dispCond3_def :
    dispCond3 = fun (α β δ ℓ : ℕ) (μ z₁ z₂ z : ℂ) ↦
      z ≠ 0 ∧
        (z ^ β + (z⁻¹) ^ β + etaParam β δ ℓ * z ^ α + (etaParam β δ ℓ)⁻¹ * (z⁻¹) ^ α =
          4 * Complex.cos μ) ∧
        z₁ = z ^ β ∧ z₂ = (etaParam β δ ℓ)⁻¹ * (z⁻¹) ^ α := by
  rfl

/-- Applied equivalence for `dispCond3`. -/
theorem dispCond3_iff (α β δ ℓ : ℕ) (μ z₁ z₂ z : ℂ) :
    dispCond3 α β δ ℓ μ z₁ z₂ z ↔
      z ≠ 0 ∧
        (z ^ β + (z⁻¹) ^ β + etaParam β δ ℓ * z ^ α + (etaParam β δ ℓ)⁻¹ * (z⁻¹) ^ α =
          4 * Complex.cos μ) ∧
        z₁ = z ^ β ∧ z₂ = (etaParam β δ ℓ)⁻¹ * (z⁻¹) ^ α := by
  exact Iff.rfl

/-- The `ℓ`-th Floquet branch `𝒵_ℓ ⊆ (ℂ × ℂ)` of solutions coming from `dispCond3`
(Equation (1.20), `thesis.tex:441-446`). -/
def dispersionBranch (α β δ : ℕ) (μ : ℂ) (ℓ : ℕ) : Set (ℂ × ℂ) :=
  {p | ∃ z : ℂ, dispCond3 α β δ ℓ μ p.1 p.2 z}

/-- Unapplied definitional equation for `dispersionBranch`. -/
theorem dispersionBranch_def :
    dispersionBranch = fun (α β δ : ℕ) (μ : ℂ) (ℓ : ℕ) ↦
      {p | ∃ z : ℂ, dispCond3 α β δ ℓ μ p.1 p.2 z} := by
  rfl

/-- Membership characterization for `dispersionBranch`. -/
theorem mem_dispersionBranch (α β δ : ℕ) (μ : ℂ) (ℓ : ℕ) (p : ℂ × ℂ) :
    p ∈ dispersionBranch α β δ μ ℓ ↔ ∃ z : ℂ, dispCond3 α β δ ℓ μ p.1 p.2 z := by
  exact Iff.rfl

/-- The polynomial obtained by clearing `z ^ β` in the single-variable dispersion equation. -/
noncomputable def dispersionPoly (α β : ℕ) (η μ : ℂ) : Polynomial ℂ :=
  Polynomial.X ^ (2 * β) + Polynomial.C η * Polynomial.X ^ (β + α) -
    Polynomial.C (4 * Complex.cos μ) * Polynomial.X ^ β +
    Polynomial.C η⁻¹ * Polynomial.X ^ (β - α) + 1

/-- Unapplied definitional equation for `dispersionPoly`. -/
theorem dispersionPoly_def :
    dispersionPoly = fun (α β : ℕ) (η μ : ℂ) ↦
      Polynomial.X ^ (2 * β) + Polynomial.C η * Polynomial.X ^ (β + α) -
        Polynomial.C (4 * Complex.cos μ) * Polynomial.X ^ β +
        Polynomial.C η⁻¹ * Polynomial.X ^ (β - α) + 1 := by
  rfl

/-- Laurent polynomial form of the single-variable dispersion equation. -/
noncomputable def dispersionLaurent (α β : ℕ) (η μ : ℂ) : LaurentPolynomial ℂ :=
  LaurentPolynomial.T (β : ℤ) + LaurentPolynomial.T (-(β : ℤ)) +
    LaurentPolynomial.C η * LaurentPolynomial.T (α : ℤ) +
    LaurentPolynomial.C η⁻¹ * LaurentPolynomial.T (-(α : ℤ)) -
    LaurentPolynomial.C (4 * Complex.cos μ)

/-- Unapplied definitional equation for `dispersionLaurent`. -/
theorem dispersionLaurent_def :
    dispersionLaurent = fun (α β : ℕ) (η μ : ℂ) ↦
      LaurentPolynomial.T (β : ℤ) + LaurentPolynomial.T (-(β : ℤ)) +
        LaurentPolynomial.C η * LaurentPolynomial.T (α : ℤ) +
        LaurentPolynomial.C η⁻¹ * LaurentPolynomial.T (-(α : ℤ)) -
        LaurentPolynomial.C (4 * Complex.cos μ) := by
  rfl

end Papers.arxiv_1601_05029
