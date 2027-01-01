/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.InvariantFilter.Optimum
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

**A symmetry.** The gap is needed on the vectors that are invariant under an on-site symmetry only,
if the state is invariant (`LGT.ProductTerms.adaptivePatchSupply_of_invariantGap`): the filters
minimize among the invariant ones (`LGTLean/Net/InvariantFilter/PatchMinimum.lean`). The Hamiltonian
enters through this gap and the eigenvalue equation.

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
`patchFilterExponent R N J Δ` of the filters on nested squares that minimize among the invariant
ones, whatever the number of states of a site and the on-site terms. The gap is one on the invariant
vectors. -/
theorem rangeNestedPatch_minimizer_marginal_closeness {Λ : Finset (ℤ × ℤ)} {q R N : ℕ}
    {J Δ E₀ : ℝ} (hR : 1 ≤ R) (hΔ : 0 < Δ) (H : PlaneInteraction Λ q R)
    (hh : HasProductTerms (n := fun _ : ↥Λ ↦ q) H.term (fun X ↦ X.val) J N)
    (G : OnsiteSymmetry fun _ : ↥Λ ↦ Fin q)
    {Ψ : EuclideanSpace ℂ (↥Λ → Fin q)} (hΨ : ‖Ψ‖ = 1) (hΨG : G.IsInvariantVector Ψ)
    (heig : toEuclideanLin H.hamiltonian Ψ = (E₀ : ℂ) • Ψ)
    (hgap : Entropy.HasInvariantGap G H.hamiltonian Ψ E₀ Δ) (center : ℝ × ℝ) (u b : ℝ)
    (hu : 0 ≤ u) (hb : 0 < b) :
    letI : LinearOrder ↥Λ := (Fintype.equivFin ↥Λ).linearOrder
    let m := rangeNestedPatchCount R u
    let regions : Fin m → Finset ↥Λ := fun j ↦ rangeNestedPatch Λ center R u j
    let a : Fin m → ℝ := fun _ ↦ patchFilterExponent R N J Δ / (m : ℝ)
    ∀ x : ∀ j, Matrix ((v : regions j) → Fin q) ((v : regions j) → Fin q) ℂ,
      x ∈ G.invariantPatchDomain regions →
      IsMinOn (regularizedPatchObjective (Out := fun _ : ↥Λ ↦ Fin q) regions a b Ψ)
        (G.invariantPatchDomain regions) x →
      ∀ X : Finset ↥Λ,
        (CFC.abs
          (normalizedRegularizedPatchMarginal (Out := fun _ : ↥Λ ↦ Fin q) regions a b Ψ x X -
            regionState (X := fun _ ↦ Fin q) Ψ X)).trace.re ≤ (1 / 16 : ℝ) := by
  intro m regions a x hx hmin X
  let : LinearOrder ↥Λ := (Fintype.equivFin ↥Λ).linearOrder
  have hκ := patchFilterExponent_pos hR hh.one_le hh.pos hΔ
  have ha : ∀ j, 0 ≤ a j := fun _ ↦ div_nonneg hκ.le (Nat.cast_nonneg m)
  have henergy := (rangeNestedPatch_minimizer_energy_le H hh hR Ψ hΨ heig center u _ b hu hκ
    ((min_le_left _ _).trans (by norm_num)) hb G hΨG x hx hmin).trans
      (patchEnergyConstant_mul_sq_le hR hh.one_le hh.pos hΔ)
  set φ := normalizedRegularizedPatchOutput (Out := fun _ : ↥Λ ↦ Fin q) regions a b Ψ x with hφdef
  have hφ : ‖φ‖ = 1 := norm_normalizedRegularizedPatchOutput
    (Out := fun _ : ↥Λ ↦ Fin q) regions a ha hb Ψ hΨ hx.1
  have hφG : G.IsInvariantVector φ := by
    rw [hφdef, normalizedRegularizedPatchOutput_eq_patchState (n := fun _ : ↥Λ ↦ q),
      Entropy.patchState]
    refine (OnsiteSymmetry.isInvariantVector_patchOutput hb.le hΨG fun f hf ↦ ?_).smul _
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp (List.mem_reverse.mp hf)
    exact ⟨hx.1 j, hx.2 j⟩
  have hoverlap := hgap.sq_norm_inner_ge hΔ hφG hφ henergy
  have h1 : (CFC.abs (regionState φ X - regionState Ψ X)).trace.re ≤ 1 / 16 := by
    have h2 : √(1 - ‖inner ℂ φ Ψ‖ ^ 2) ≤ 1 / 32 := by
      rw [Real.sqrt_le_iff]
      refine ⟨by norm_num, ?_⟩
      rw [norm_inner_symm]
      have h3 : Δ / 1024 / Δ = 1 / 1024 := by field_simp
      rw [h3] at hoverlap
      linarith
    have h4 := (traceDistance_regionState_le (fun _ : ↥Λ ↦ Fin q) φ Ψ hφ hΨ X).trans
      ((Matrix.traceDistance_vecMulVec_eq hφ hΨ).le.trans h2)
    rw [Matrix.traceDistance, Matrix.traceNorm_eq_re_trace_abs] at h4
    linarith
  have hρ := normalizedRegularizedPatchMarginal_eq_regionState_patchState
    (n := fun _ : ↥Λ ↦ q) regions a b Ψ x X
  rw [hρ, ← normalizedRegularizedPatchOutput_eq_patchState (n := fun _ : ↥Λ ↦ q)]
  exact h1

/-- **The supply of adaptive patches from a gap on the invariant vectors.** Let `Ω` be an
eigenvector of a Hamiltonian of range `R` on the `L × L` square with `q` states at a site, whose
terms across a cut are sums of at most `N²` products with the bound `J`, the on-site terms being
arbitrary. Let `Ω` be invariant under an on-site symmetry `G`, with a gap `Δ` **on the invariant
vectors**. Let the squares of a family of states, with `Ω` among them, satisfy an area law with the
constant `C_A`. Then `Ω` has adaptive patches at all scales up to `B₀ log L` with the error
`L^(-p)`, the prefactor `adaptivePatchPrefactor q B₀` and the exponent
`patchExponent R N J Δ B₀ p C_A`.

**The gap and the area law are hypotheses.** Nothing is assumed about the energy of vectors that are
not invariant. -/
theorem adaptivePatchSupply_of_invariantGap {q R N : ℕ} {J Δ C_A : ℝ}
    {𝒢 : ∀ L : ℕ, EuclideanSpace ℂ (Config (Qudits (SquareLatticeVertex L L) q)) → Prop}
    (hA : SquareEntropyAreaLawAt q 𝒢 C_A) (hq : 0 < q) (hR : 1 ≤ R) (hΔ : 0 < Δ) {B₀ p : ℝ}
    (hB₀ : 0 < B₀) (hp : 0 < p) {L : ℕ} (hL : 2 ≤ L)
    {Ω : EuclideanSpace ℂ (Config (Qudits (SquareLatticeVertex L L) q))} (hG : 𝒢 L Ω)
    (H : PlaneInteraction (rectangularDomain L L) q R)
    (hh : HasProductTerms (n := fun _ : ↥(rectangularDomain L L) ↦ q) H.term (fun X ↦ X.val) J N)
    (G : OnsiteSymmetry fun _ : ↥(rectangularDomain L L) ↦ Fin q)
    {E₀ : ℝ} (hΩ : ‖rectangleAreaLawState Ω‖ = 1)
    (hΩG : G.IsInvariantVector (rectangleAreaLawState Ω))
    (heig : toEuclideanLin H.hamiltonian (rectangleAreaLawState Ω) =
      (E₀ : ℂ) • rectangleAreaLawState Ω)
    (hgap : Entropy.HasInvariantGap G H.hamiltonian (rectangleAreaLawState Ω) E₀ Δ) :
    AdaptivePatchSupply (sitePosition L) Ω B₀ (adaptivePatchPrefactor q B₀)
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
    let : LinearOrder ↥(rectangularDomain L L) :=
      (Fintype.equivFin ↥(rectangularDomain L L)).linearOrder
    have hC : (0 : ℝ) < max 1 (16 * C_A) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hm : (0 : ℝ) < rangeNestedPatchCount R u := by
      exact_mod_cast rangeNestedPatchCount_pos R u
    have hL1 : (0 : ℝ) < L := by positivity
    obtain ⟨-, hR1, hR2⟩ := Real.regularizedPatchRadiusExponent_bounds
      (C₀ := 16 * max 1 (16 * C_A) + Real.log 8) (L := (L : ℝ))
      (add_nonneg (by positivity) (Real.log_nonneg (by norm_num))) hB₀.le hp.le hκ
      (by exact_mod_cast hL) huL
    set R₀ := regularizedPatchRadiusExponent (16 * max 1 (16 * C_A) + Real.log 8) B₀ p
      (patchFilterExponent R N J Δ)
    obtain ⟨S, v, hdim, hv, herr⟩ := OnsiteSymmetry.exists_cylinders_of_invariant_marginal_closeness
      (G := G) (n := fun _ : ↥(rectangularDomain L L) ↦ q)
      (regions := fun j : Fin (rangeNestedPatchCount R u) ↦
        rangeNestedPatch (rectangularDomain L L) z R u j)
      (fun i j hij ↦ rangeNestedPatch_mono (rectangularDomain L L) z R u hij)
      (a := fun _ ↦ patchFilterExponent R N J Δ / (rangeNestedPatchCount R u : ℝ))
      (fun _ ↦ div_pos hκ hm) hΩG hΩ hC hu hR1
      (fun j ↦ hA.rangeNestedPatch_entropy_le R L Ω hG z u hu j)
      fun r x hx hmin j ↦ rangeNestedPatch_minimizer_marginal_closeness hR hΔ H hh G hΩ hΩG heig
        hgap z u _ hu (Real.exp_pos (-r)) x hx hmin _
    refine ⟨S, v, fun j ↦ (hdim j).trans_eq ?_, hv, herr.trans ?_⟩
    · rw [Real.rpow_def_of_pos hL1, mul_comm]
    · have hsum : ∑ _j : Fin (rangeNestedPatchCount R u),
          patchFilterExponent R N J Δ / (rangeNestedPatchCount R u : ℝ) =
            patchFilterExponent R N J Δ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp
      rw [hsum, Real.rpow_def_of_pos (by positivity : (0 : ℝ) < 2 * Real.exp (-(R₀ * Real.log L))),
        ← Real.exp_add, Real.rpow_def_of_pos hL1, Real.exp_le_exp,
        Real.log_mul two_ne_zero (Real.exp_ne_zero _), Real.log_exp]
      nlinarith only [hR2]

/-- **The supply of adaptive patches with an exponent that does not see the local dimension**, from
a gap on all vectors. Let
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
    AdaptivePatchSupply (sitePosition L) Ω B₀ (adaptivePatchPrefactor q B₀)
      (patchExponent R N J Δ B₀ p C_A) p L := by
  exact adaptivePatchSupply_of_invariantGap hA hq hR hΔ hB₀ hp hL hG H hh (.trivial _) hΩ
    OnsiteSymmetry.isInvariantVector_trivial
    (mem_groundSpace_iff.mp (hspan ▸ Submodule.mem_span_singleton_self _))
    (.of_posSemidef (hgap.posSemidef_sub_smul_one
      (Interaction.isHermitian_hamiltonian hh.isHermitian) hΩ hspan))

end ProductTerms

end LGT

end
