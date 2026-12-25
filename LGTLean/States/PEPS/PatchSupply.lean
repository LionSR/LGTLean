/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ProductTerms.PatchEnergy
import TNLean.PEPS.Approximation.NestedPatches.RangeNestedPatchApproximation

/-!
# Adaptive patches with an exponent that does not see the local dimension

TNLean's proof that a gapped ground state on the square is approximated by projected entangled pair
states of polynomial bond dimension uses its Hamiltonian in two places. One is the supply of
adaptive patches, `AdaptivePatchSupply`: near every point, and at every
scale up to `B₀ log L`, the state is in a sum of regional cylinders on nested squares of total
dimension at most `C L^c`, up to an error `L^(-p)`. In TNLean the exponent `c` depends on the number
`q` of states of a site, as a power of `q`, and on a bound of all terms of the Hamiltonian.

Here the terms across a cut are sums of at most `N²` products with a bound `J`
(`LGT.ProductTerms.HasProductTerms`). Then `c` depends on `R`, `N`, `J`, `Δ`, `B₀`, `p` and on the
constant of the area law for squares only
(`LGT.ProductTerms.adaptivePatchSupply`). **Neither `q` nor the on-site terms enter the exponent.**
The prefactor `C` is that of TNLean, `max (q^81) (1 + B₀/2)`.

**Hypotheses.** The gap and the area law for squares are hypotheses. This is one of the two
properties of the state that an approximation by projected entangled pair states needs, and no such
approximation is proved here; see `docs/conjectures/peps_without_cutoff.md`.

The statements mention no gauge theory and belong in TNLean.

## References

* OpenAI, *Polynomial PEPS approximation of gapped square-grid ground states*, September 24, 2026,
  Proposition 4.1, as formalized in TNLean. The manuscript was not consulted for this file; the
  number is that recorded in TNLean.
-/

open Matrix ManyBody TNLean.PEPS.Approximation TNLean.PEPS.EncodedFrame
open Real (regularizedPatchRadiusExponent)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

noncomputable section

namespace LGT

namespace ProductTerms

/-- The weight `κ = min {1/2, √(Δ / (1024 C))}` of the patch filters, with
`C = patchEnergyConstant R N J`. -/
def patchFilterExponent (R N : ℕ) (J Δ : ℝ) : ℝ :=
  min (1 / 2) (Real.sqrt (Δ / (1024 * patchEnergyConstant R N J)))

theorem patchFilterExponent_pos {R N : ℕ} {J Δ : ℝ} (hR : 1 ≤ R) (hN : 1 ≤ N) (hJ : 0 < J)
    (hΔ : 0 < Δ) : 0 < patchFilterExponent R N J Δ :=
  lt_min (by norm_num) (Real.sqrt_pos.mpr
    (div_pos hΔ (mul_pos (by norm_num) (patchEnergyConstant_pos hR hN hJ))))

theorem patchEnergyConstant_mul_sq_le {R N : ℕ} {J Δ : ℝ} (hR : 1 ≤ R) (hN : 1 ≤ N) (hJ : 0 < J)
    (hΔ : 0 < Δ) : patchEnergyConstant R N J * patchFilterExponent R N J Δ ^ 2 ≤ Δ / 1024 := by
  have hC := patchEnergyConstant_pos hR hN hJ
  have hsq : patchFilterExponent R N J Δ ^ 2 ≤ Δ / (1024 * patchEnergyConstant R N J) :=
    (pow_le_pow_left₀ (patchFilterExponent_pos hR hN hJ hΔ).le (min_le_right _ _) 2).trans_eq
      (Real.sq_sqrt (by positivity))
  rw [div_mul_eq_div_div, le_div_iff₀' hC] at hsq
  exact hsq

/-- The exponent of the patches. It depends on the range `R`, the number `N` of products, the bound
`J`, the gap `Δ`, the scale `B₀`, the accuracy `p` and the constant `C_A` of the area law for
squares. -/
def patchExponent (R N : ℕ) (J Δ B₀ p C_A : ℝ) : ℝ :=
  regularizedPatchRadiusExponent (16 * max 1 (16 * C_A) + Real.log 8) B₀ p
    (patchFilterExponent R N J Δ) + 1

theorem patchExponent_pos {R N : ℕ} {J Δ B₀ p : ℝ} (C_A : ℝ) (hR : 1 ≤ R) (hN : 1 ≤ N)
    (hJ : 0 < J) (hΔ : 0 < Δ) (hB₀ : 0 ≤ B₀) (hp : 0 ≤ p) : 1 < patchExponent R N J Δ B₀ p C_A := by
  have hκ := patchFilterExponent_pos hR hN hJ hΔ
  have hC : 0 ≤ 16 * max 1 (16 * C_A) + Real.log 8 :=
    add_nonneg (by positivity) (Real.log_nonneg (by norm_num))
  unfold patchExponent regularizedPatchRadiusExponent
  linarith [show 0 < 4 / 3 * ((16 * max 1 (16 * C_A) + Real.log 8) * (B₀ + 1 / Real.log 2) + 1 +
    2 * p / patchFilterExponent R N J Δ) by positivity]

open Classical in
/-- **The marginals of the filtered state are close to those of the ground state**, for the weight
`patchFilterExponent R N J Δ` of the filters on nested squares, whatever the number of states of a
site and the on-site terms. -/
theorem rangeNestedPatch_minimizer_marginal_closeness {Λ : Finset (ℤ × ℤ)} {q R N : ℕ}
    {J Δ E₀ : ℝ} (hR : 1 ≤ R) (hΔ : 0 < Δ) (H : PlaneInteraction Λ q R)
    (hh : HasProductTerms (n := fun _ : ↥Λ ↦ q) H.term (fun X ↦ X.val) J N)
    {Ψ : EuclideanSpace ℂ (↥Λ → Fin q)} (hΨ : ‖Ψ‖ = 1) (hgap : IsGapped H.hamiltonian E₀ Δ)
    (hspan : groundSpace H.hamiltonian E₀ = Submodule.span ℂ {Ψ}) (center : ℝ × ℝ) (u b : ℝ)
    (hu : 0 ≤ u) (hb : 0 < b) :
    letI : LinearOrder ↥Λ := (Fintype.equivFin ↥Λ).linearOrder
    let m := rangeNestedPatchCount R u
    let regions : Fin m → Finset ↥Λ := fun j ↦ rangeNestedPatch Λ center R u j
    let a : Fin m → ℝ := fun _ ↦ patchFilterExponent R N J Δ / (m : ℝ)
    let Ψᵤ := Ψ
    ∀ x : ∀ j, Matrix ((v : regions j) → Fin q) ((v : regions j) → Fin q) ℂ,
      x ∈ regularizedPatchDomain (Out := fun _ : ↥Λ ↦ Fin q) regions →
      IsMinOn (regularizedPatchObjective (Out := fun _ : ↥Λ ↦ Fin q) regions a b Ψᵤ)
        (regularizedPatchDomain (Out := fun _ : ↥Λ ↦ Fin q) regions) x →
      ∀ X : Finset ↥Λ,
        (CFC.abs
          (normalizedRegularizedPatchMarginal (Out := fun _ : ↥Λ ↦ Fin q) regions a b Ψᵤ x X -
            regionState (X := fun _ ↦ Fin q) Ψ X)).trace.re ≤ (1 / 16 : ℝ) := by
  intro m regions a Ψᵤ x hx hmin X
  let : LinearOrder ↥Λ := (Fintype.equivFin ↥Λ).linearOrder
  have hκ := patchFilterExponent_pos hR hh.one_le hh.pos hΔ
  exact normalizedRegularizedPatchMarginal_sub_regionState_le_one_sixteenth
    (Interaction.isHermitian_hamiltonian hh.isHermitian) hΔ hΨ hgap hspan regions a
    (fun _ ↦ div_nonneg hκ.le (Nat.cast_nonneg m)) hb x hx
    ((rangeNestedPatch_minimizer_energy_le H hh hR Ψ hΨ
      (mem_groundSpace_iff.mp (hspan ▸ Submodule.mem_span_singleton_self Ψ)) center u _ b hu hκ
      ((min_le_left _ _).trans (by norm_num)) hb x hx hmin).trans
        (patchEnergyConstant_mul_sq_le hR hh.one_le hh.pos hΔ)) X

/-- **The supply of adaptive patches with an exponent that does not see the local dimension.** Let
`Ω` be the unique ground state, with a gap `Δ`, of a Hamiltonian of range `R` on the `L × L` square
with `q` states at a site, whose terms across a cut are sums of at most `N²` products with the bound
`J`, the on-site terms being arbitrary. Let the squares of a family `G` of states, with `Ω` among
them, satisfy an area law with the constant `C_A`. Then `Ω` has adaptive patches at all scales up to
`B₀ log L` with the error `L^(-p)`, the prefactor `adaptivePatchPrefactor q B₀` and the exponent
`patchExponent R N J Δ B₀ p C_A`.

**The gap and the area law are hypotheses.** -/
theorem adaptivePatchSupply {q R N : ℕ} {J Δ C_A : ℝ}
    {G : ∀ L : ℕ, EuclideanSpace ℂ (Config (Qudits (SquareLatticeVertex L L) q)) → Prop}
    (hA : SquareEntropyAreaLawAt q G C_A) (hq : 0 < q) (hR : 1 ≤ R) (hΔ : 0 < Δ) {B₀ p : ℝ}
    (hB₀ : 0 < B₀) (hp : 0 < p) {L : ℕ} (hL : 2 ≤ L)
    {Ω : EuclideanSpace ℂ (Config (Qudits (SquareLatticeVertex L L) q))} (hG : G L Ω)
    (H : PlaneInteraction (rectangularDomain L L) q R)
    (hh : HasProductTerms (n := fun _ : ↥(rectangularDomain L L) ↦ q) H.term (fun X ↦ X.val) J N)
    {E₀ : ℝ} (hΩ : ‖rectangleAreaLawState Ω‖ = 1) (hgap : IsGapped H.hamiltonian E₀ Δ)
    (hspan : groundSpace H.hamiltonian E₀ = Submodule.span ℂ {rectangleAreaLawState Ω}) :
    AdaptivePatchSupply (latticePos L) Ω B₀ (adaptivePatchPrefactor q B₀)
      (patchExponent R N J Δ B₀ p C_A) p L := by
  classical
  have hN := hh.one_le
  have hJ := hh.pos
  have hκ := patchFilterExponent_pos hR hN hJ hΔ
  have hexp := patchExponent_pos C_A hR hN hJ hΔ hB₀.le hp.le
  refine adaptivePatchSupply_of_closedSquare_cylinders hq hB₀ (sub_nonneg.2 hexp.le |>.trans_eq
      (add_sub_cancel_right _ _)) hL Ω (rangeNestedPatchCount R)
    (fun u j ↦ rangeNestedPatchRadius R u j.val)
    (fun u _ _ hij ↦ rangeNestedPatchRadius_mono R u hij)
    (fun u j ↦ le_rangeNestedPatchRadius R u j.val)
    (fun u hu j ↦ rangeNestedPatchRadius_le_two_mul hu j.isLt)
    (fun u hu huL ↦ ?_) (fun z u hu4 huL ↦ ?_)
  · have hs : (2 : ℝ) ≤ rangePatchSpacing R := by exact_mod_cast two_le_rangePatchSpacing hR
    have hf : (⌊u / rangePatchSpacing R⌋₊ : ℝ) ≤ u / rangePatchSpacing R :=
      Nat.floor_le (div_nonneg hu (by linarith))
    have hdiv : u / rangePatchSpacing R ≤ u / 2 :=
      div_le_div_of_nonneg_left hu (by norm_num) hs
    simp only [rangeNestedPatchCount, Nat.cast_add, Nat.cast_one]
    linarith only [hf, hdiv, huL]
  · have hu : 0 ≤ u := by linarith
    exact exists_closedSquare_cylinders_of_marginal_closeness hL hB₀ hp hκ
      (lt_of_lt_of_le zero_lt_one (le_max_left 1 (16 * C_A))) (rectangleAreaLawState Ω) hΩ z hu huL
      (rangeNestedPatchCount_pos R u) (fun j ↦ rangeNestedPatchRadius R u j.val)
      (fun _ _ hij ↦ rangeNestedPatchRadius_mono R u hij)
      (fun j ↦ hA.rangeNestedPatch_entropy_le R L Ω hG z u hu j)
      fun b hb ↦ rangeNestedPatch_minimizer_marginal_closeness hR hΔ H hh hΩ hgap hspan z u b hu hb

end ProductTerms

end LGT

end
