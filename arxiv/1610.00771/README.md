# Test for a large amount of entanglement, using few measurements (`arXiv:1610.00771`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of all theorems, corollaries, lemmas, and claims in
`main.tex`, proved unconditionally under standard Lean axioms.

## Source & Attribution

- **Title**: *Test for a large amount of entanglement, using few measurements*
- **Author(s)**: Rui Chao, Ben W. Reichardt, Chris Sutherland, Thomas Vidick
- **Copyright**: Copyright © 2016 Rui Chao, Ben W. Reichardt, Chris Sutherland, Thomas Vidick (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1610.00771 (`arXiv:1610.00771`); DOI: https://doi.org/10.22331/q-2018-09-03-92
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Theorem Correspondence

All public declarations live under `namespace Papers.arxiv_1610_00771` across the standalone
modules in `Papers/arxiv_1610_00771/`.

| Paper item | Source location | Lean declaration(s) | Module |
| :--- | :--- | :--- | :--- |
| Theorem 2.1 | `main.tex:316–340` | `epr_stabilizers_from_math` | `EPRSeparation.lean` |
| Corollary 2.2 | `main.tex:348–356` | `epr_pairs_from_stabilizers` | `EPRSeparation.lean` |
| Claim 2.3 | `main.tex:361–367` | `epr_state_stabilized` | `EPRClaims.lean` |
| Claim 2.4 | `main.tex:375–381` | `many_epr_states_stabilized` | `EPRClaims.lean` |
| Lemma 2.5 | `main.tex:466–468` | `pull_swap_from_alice_to_bob` | `EPRSwaps.lean` |
| Lemma 2.6 | `main.tex:480–482` | `pauli_swap_commute_on_different_qubits` | `EPRSwaps.lean` |
| Lemma 3.1 | `main.tex:518–530` | `epr_lemma`, `chshWinProb_le_cos_sq_pi_div_eight`, `chshWinProb_optimal` | `CHSHRigidity.lean` |
| Sec. 3.2.1 Completeness (Eq. (2)) | `main.tex:565–583` | `acceptProb_le_omegaOpt`, `acceptProb_honestStrategy` | `Strategy.lean`, `Protocol.lean` |
| Theorem 3.2 | `main.tex:601–611` | `n_epr_soundness`, `protocol_robustness` | `Protocol.lean` |
| Lemma 3.3 (Sec. 3.3) | `main.tex:670–672` | `exists_overlapping_qubits`, `attack_low_dimension_strategy` | `Attack.lean` |
| Theorem A.1 (repaired) | `main.tex:704–735` | `psi_from_math`, `psi_from_math_literal_counterexample` | `AppendixPsiSeparation.lean`, `AppendixPsiClaims.lean` |
| Claim A.2 | `main.tex:739–749` | `psi_stabilized`, `psi_stabilized_eq_a3` | `AppendixPsiClaims.lean` |
| Corollary A.3 | `main.tex:753–761` | `psi_pairs_from_stabilizers` | `AppendixPsiSeparation.lean` |
| Lemma A.4 (repaired) | `main.tex:769–801` | `psi_swap_lemma`, `psi_swap_literal_gate_order_counterexample` | `AppendixPsiSwapsBase.lean`, `AppendixPsiSwaps.lean` |
| Theorem A.5 (repaired) | `main.tex:815–826` | `tiltedCHSH_le_bound`, `tiltedCHSH_achievable`, `psi_test`, `psi_test_literal_tan_theta_counterexample`, `psi_test_literal_swapped_XZ_counterexample` | `TiltedCHSHBase.lean`, `AppendixPsiTest.lean` |
| Appendix A.2 Eqs. (17)–(18) (repaired) | `main.tex:834–848` | `norm_applyOp_xHat_le`, `xHat_approx_swap_and_anticomm`, `xHat_literal_counterexample` | `TiltedCHSHBase.lean` |
| Non-vacuity witnesses | — | `witness_*` | `Witnesses.lean` |

## Upstream Reuse

The formalization builds directly on canonical `Mathlib`, `Cslib`, and `CslibFrontier` carriers
and theorems, including:

- `CslibFrontier.Foundations.Quantum.Pauli` (`pauliX`, `pauliZ`, `pauliXPow`, `pauliZPow`)
- `CslibFrontier.Foundations.Quantum.Bell` (`bell`, `ket`)
- `CslibFrontier.Foundations.Quantum.Clifford` and
  `CslibFrontier.Computability.Circuit.Quantum.Basic` (`Gate.hadamardMatrix`)
- `CslibFrontier.Foundations.Quantum.PauliStoneVonNeumann` and `PauliTwirl`
- `CslibFrontier.Foundations.Quantum.Algebra.{AlgState,CHSHRigidity,MaxEntangled}`
  (`maxEntangled`)
- `CslibFrontier.Foundations.LinearAlgebra.Matrix.Polar` (`Matrix.exists_unitary_extension`)
- `CslibFrontier.Foundations.Analysis.InnerProductSpace.PiL2`
- `CslibFrontier.Probability.JohnsonLindenstrauss` (Johnson–Lindenstrauss projection used in
  `exists_overlapping_qubits` and Lemma 3.3)
- `Mathlib.Analysis.Matrix.{Order,Spectrum}` (spectral theorem used for spectral-sign rounding in
  Theorem A.5) and `Mathlib.Analysis.SpecialFunctions.{Pow.Real,Trigonometric.*}`

## Formalization Notes

During formalization of `main.tex` (`arXiv:1610.00771`), five
localized typographical discrepancies were identified in Appendix A. In each case, the literal
printed expression fails even on ideal zero-error states (`ε = 0`), while the mathematically
intended statement holds unconditionally with explicit constants. Each discrepancy is documented
below together with a compiling public counterexample theorem (proved under standard Lean axioms)
and the corresponding repaired theorem.

1. **Theorem A.1 (`main.tex:732`, `arXiv:1610.00771`) — `X'_A ⊗ X'_B` stabilizer line.**
   The final displayed equation of Theorem A.1 writes `‖(X'_j)_A ⊗ (X'_j)_B |ψ'⟩ - |ψ'⟩‖ ≤ O(n ε)`,
   which is copied from the EPR case (`θ = π/4`) and does not hold for general `|ψ_θ⟩` when
   `cos θ ≠ sin θ` (even at `ε = 0`).
   - Counterexample: `Papers.arxiv_1610_00771.psi_from_math_literal_counterexample`
     (`AppendixPsiClaims.lean`) proves that for every `θ` with `cos θ ≠ sin θ`, `|ψ_θ⟩` (with
     `n = 1` and `X_A = X_B = σ^x, Z_A = Z_B = σ^z`) satisfies the exact hypotheses (6)–(10) with
     `ε = 0`, yet `0 < ‖(X'_A ⊗ X'_B) |ψ'⟩ - |ψ'⟩‖` for all reflections `X'_A, X'_B` agreeing
     with `σ^x ⊗ 1` on `|ψ'⟩ = extendedPsiState 1 θ |ψ_θ⟩` (established via
     `‖(σ^x ⊗ σ^x) |ψ_θ⟩ - |ψ_θ⟩‖² = 2 (cos θ - sin θ)² > 0`, i.e.,
     `‖(σ^x ⊗ σ^x) |ψ_θ⟩ - |ψ_θ⟩‖ = √2 |cos θ - sin θ| > 0`).
   - Repaired statement: `Papers.arxiv_1610_00771.psi_from_math` (`AppendixPsiSeparation.lean`)
     proves the true `|ψ_θ⟩`-stabilizer relations (6)–(10) for `(X'_j, Z'_j)` up to `15 n ε`
     and `43 n ε`, which feed directly into Corollary A.3 (`psi_pairs_from_stabilizers`).

2. **Lemma A.4 (Eq. (11), `main.tex:770, 793`, `arXiv:1610.00771`) — gate composition order in `U`.**
   Eq. (11) writes the swap unitary as `U = H (CTL-Z) H (CTL-X)` (applying
   `CTL-X` first to the ancilla `|0⟩`, which acts as the identity on `|0⟩` and therefore fails to
   create the off-diagonal swap term). Reversing the order to `U_rev = (CTL-X) H (CTL-Z) H`
   matches the circuit diagram and algebraic derivation.
   - Counterexample: `Papers.arxiv_1610_00771.psi_swap_literal_gate_order_counterexample`
     (`AppendixPsiSwapsBase.lean`) proves that whenever `sin(2θ) ≠ 0`, the literal unitary
     `psiSwapULiteral` satisfies `‖(S_lit - S'_lit) |ψ_ext⟩‖ > 0` on the exact state `|ψ_θ⟩`
     (`ε = 0`).
   - Repaired statement: `Papers.arxiv_1610_00771.psi_swap_lemma` (`AppendixPsiSwaps.lean`)
     proves all three conclusions of Lemma A.4 (Eq. (12) within `ε`, Eq. (13) within `2 ε`, and
     Eq. (14) within `10 ε` for `i ≠ j`) using `psiSwapU = (CTL-X) H (CTL-Z) H`.

3. **Theorem A.5 (`main.tex:816`, `arXiv:1610.00771`) — `tan θ` vs. `tan(2θ)`.**
   The statement of Theorem A.5 defines the state angle by `tan θ = √((4 - α²)/(2 α²))`, whereas
   the optimal tilted-CHSH state `|ψ_θ⟩ = cos θ |00⟩ + sin θ |11⟩` has `sin(2θ) = √((4 - α²)/(4 + α²))`
   and `cos(2θ) = √2 α / √(4 + α²)`, so `tan(2θ) = √((4 - α²)/(2 α²))` (equivalently
   `sin(2θ) = √((4 - α²)/(4 + α²))` as in Bamps–Pironio / Acín–Massar–Pironio).
   - Counterexample: `Papers.arxiv_1610_00771.psi_test_literal_tan_theta_counterexample`
     (`TiltedCHSHBase.lean`) proves at `α = 1` that for `θ = arctan(√(3/2))` no one-qubit
     reflection strategy `(A₀, A₁, B₀, B₁)` on `|ψ_θ⟩` achieves `b_1 = √10`.
   - Repaired statement: `Papers.arxiv_1610_00771.tiltedCHSH_achievable` (`TiltedCHSHBase.lean`)
     and `Papers.arxiv_1610_00771.psi_test` (`AppendixPsiTest.lean`) use
     `θ = tiltedAngle α = (1/2) arctan(√((4 - α²)/(2 α²)))`.

4. **Theorem A.5 (`main.tex:825`, `arXiv:1610.00771`) — role assignment of `A₀` and `A₁`.**
   In the tilted-CHSH operator `B_α = α A₀ ⊗ I + A₀ ⊗ (B₀ + B₁) + A₁ ⊗ (B₀ - B₁)`, the optimal
   measurement on `|ψ_θ⟩` takes `A₀ = Z` and `A₁ = X`, so `Z_A = A₀` and `X_A = A₁`. The prose at
   `main.tex:825` inadvertently swaps these to `X_A = A₀, Z_A = A₁`.
   - Counterexample: `Papers.arxiv_1610_00771.psi_test_literal_swapped_XZ_counterexample`
     (`TiltedCHSHBase.lean`) proves at `α = 1` and `θ = tiltedAngle 1` (where `sin(2θ) = √(3/5)`)
     that there exist one-qubit reflections `(B₀, B₁)` for which `(A₀ = σ^z, A₁ = σ^x, B₀, B₁)`
     achieves `tiltedCHSHBound 1` on `|ψ_θ⟩`, yet `0 < ‖(A₁ ⊗ 1 - 1 ⊗ Z_B) |ψ_θ⟩‖` for every
     one-qubit reflection `Z_B` (established via
     `‖(σ^x ⊗ 1 - 1 ⊗ Z_B) |ψ_θ⟩‖² = 2 - 2 sin(2θ) Re((Z_B)_{01}) ≥ 2 (1 - √(3/5))`, giving
     the sharp minimum `√(2 (1 - √(3/5))) > 0` attained at `Z_B = σ^x`).
   - Repaired statement: `Papers.arxiv_1610_00771.psi_test` (`AppendixPsiTest.lean`) establishes
     both Eq. (15) and Eq. (16) with `Z_A = A₀` and `X_A = A₁`.

5. **Appendix A.2 (`main.tex:836`, `arXiv:1610.00771`) — sign and projector in `X̂_D`.**
   Line 836 defines `X̂_D = (cos θ / (2 sin θ)) X_D (1 - Z_D) - (sin θ / (2 cos θ)) X_D (1 - Z_D)`
   (repeating `1 - Z_D` with a minus sign). On the ideal state `|ψ_θ⟩`, transferring `X` across the
   two parties requires `X̂_D = (cos θ / (2 sin θ)) X_D (1 - Z_D) + (sin θ / (2 cos θ)) X_D (1 + Z_D)`.
   - Counterexample: `Papers.arxiv_1610_00771.xHat_literal_counterexample`
     (`TiltedCHSHBase.lean`) proves that at `θ = π/4` (`|ψ_{π/4}⟩ = |Φ⁺⟩`), the literal operator
     `xHatLiteral (π/4) σ^x σ^z` is identically `0`, so
     `‖(σ^x ⊗ 1 - 1 ⊗ X̂_lit) |Φ⁺⟩‖ = 1 > 0` even at `δ = 0`.
   - Repaired statement: `Papers.arxiv_1610_00771.xHat_approx_swap_and_anticomm`
     (`TiltedCHSHBase.lean`) proves Eqs. (17) and (18) for the corrected `xHat`.

### Additional scope clarifications

- **Explicit finite-dimensional carriers and constants:** All finite-dimensional Hilbert spaces
  are formalized over `EuclideanSpace ℂ ι` (`[Fintype ι] [DecidableEq ι]`), and asymptotic
  `O(·)` error bounds in Theorems 2.1, 3.2, A.1, A.5, Corollaries 2.2, A.3, and Lemmas 2.5, 2.6,
  3.1, 3.3, A.4 are proved with explicit numerical constants matching the asymptotic scaling in the
  paper (e.g., `O(n ε)` in Theorem 2.1, `O(n^{3/2} ε)` in Corollary 2.2, `O(n √δ)` in Theorem 3.2,
  `O(n^{5/2} √δ)` in combined robustness, `k ≤ 5000 (log n / ε²)` in Lemma 3.3, and explicit
  `O((4 - α²)⁻² √ε)` bounds in Theorem A.5).
- **Balanced eigenspaces in Lemma 3.1 (`CHSHRigidity.lean`):** As noted in the paper's proof of
  Lemma 3.1 (doubling the Hilbert space via `σ^z ⊗ R` when `±1` eigenspaces have unequal
  dimension, as used explicitly in `Protocol.lean`), `epr_lemma` takes `HasBalancedEigenspaces` on
  `R₁₀` and `R₂₀` directly so that the local unitary `U_D : H_D → ℂ² ⊗ Ĥ_D` exists without
  modifying `H_D`. In `Protocol.lean`, `doubleEmbedState` performs the paper's `|00⟩` doubling
  step automatically so `n_epr_soundness` and `protocol_robustness` require no balance assumption
  on the input strategy `S`.
- **Ancilla-register simplification in Theorem A.1 and Corollary A.3**
  **(`AppendixPsiSeparation.lean`):**
  In `main.tex:727, 754`, `|ψ'⟩` includes an extra `|00⟩^{⊗ n}_{A''B''}` register and
  Corollary A.3 gives unitaries
  `U_D : H_D ⊗ (ℂ²)^{⊗ 2n}_{D'} ⊗ (ℂ²)^{⊗ n}_{D''} → (ℂ²)^{⊗ n}_D ⊗ Ĥ_D`.
  In Lean, `psi_from_math` and `psi_pairs_from_stabilizers` operate directly on
  `extendedPsiState n θ ψ` over `H_D ⊗ (ℂ²)^{⊗ 2n}_{D'}` without the `D''` register (matching
  `main.tex:730` in Theorem A.1 and strictly stronger than Corollary A.3, since `D''` can be
  tensored on trivially via `U_D ⊗ I_{D''}`), whereas `psi_swap_lemma` (`AppendixPsiSwaps.lean`)
  uses the full `D''`-extended state `psiAncillaExtendedState`.
