/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.StrongCouplingUntruncated
import LGTLean.Examples.ZNLimitEvolution
import LGTLean.Net.MinMaxEigenvalues

/-!
# The spectrum of untruncated compact QED

`LGTLean/Examples/StrongCouplingUntruncated.lean` states the mass gap and the linear confinement of
compact QED for the min–max values `LGT.Compression.minMaxValue` of the Kogut–Susskind Hamiltonian
on the finitely supported wave functions of the integer fluxes. This file proves that these values
are eigenvalues. For `g ≠ 0`, a finite lattice and a set `S` of fluxes that the Hamiltonian
preserves, such as all fluxes or those with given divergence, the Hamiltonian is essentially
self-adjoint on the finitely supported wave functions of `S`
(`LGT.StrongCoupling.isSelfAdjoint_sectorOperator`), and its closure has an orthonormal basis of
eigenvectors, the `k`-th with the `k`-th min–max value as its eigenvalue
(`LGT.StrongCoupling.exists_hilbertBasis_minMaxValue`).

So on the hypercubic torus the mass gap and the linear confinement hold for the spectrum of the
self-adjoint Hamiltonian, with the same constants (`LGT.StrongCoupling.hypercubic_spectrum`).

They are instances of the theorems of `LGTLean/Net/MinMaxEigenvalues.lean` for a diagonal operator
plus bounded terms.

**Scope restriction (strong coupling, fixed lattice spacing):** as in
`LGTLean/Examples/StrongCouplingUntruncated.lean`; see
`docs/paper-gaps/zcr16_strong_coupling_string_tension.tex`.

Source of the Hamiltonian and of the strong-coupling picture: Zohar, Cirac and Reznik,
arXiv:1503.02312v2, lines 1075–1157. The theorems here are not statements of the source.
-/

open LGT.Compression LGT.ZNLimit LGT.AbelianFlux LGT.PureFlux ManyBody Real

noncomputable section

namespace LGT

namespace StrongCoupling

variable {V E P : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype P]
  {Λ : Lattice V E} {plaq : P → Σ x : V, Λ.Path x x} {g : ℝ} {S : Set (E → ℤ)}

variable (Λ plaq g S) in
/-- The Kogut–Susskind Hamiltonian preserves the set `S` of fluxes. -/
def PreservesFluxes : Prop :=
  ∀ l l', hamiltonianKS Λ plaq g (Finsupp.single l 1) l' ≠ 0 → l ∈ S → l' ∈ S

theorem preservesFluxes_univ : PreservesFluxes Λ plaq g Set.univ := fun _ _ _ _ ↦ Set.mem_univ _

theorem preservesFluxes_fluxSector (q : V → ℤ) : PreservesFluxes Λ plaq g (fluxSector Λ q) :=
  fun l l' h hl ↦ (divergence_eq_of_hamiltonianKS Λ plaq l l' h).trans hl

theorem hamiltonianKS_mem_supported (hS : PreservesFluxes Λ plaq g S) :
    ∀ x ∈ Finsupp.supported ℂ ℂ S, hamiltonianKS Λ plaq g x ∈ Finsupp.supported ℂ ℂ S := by
  intro x hx
  have h1 : hamiltonianKS Λ plaq g x =
      ∑ l ∈ x.support, hamiltonianKS Λ plaq g (Finsupp.single l (x l)) := by
    conv_lhs => rw [← x.sum_single, Finsupp.sum, map_sum]
  rw [h1]
  refine Submodule.sum_mem _ fun l hl ↦ ?_
  rw [← mul_one (x l), ← smul_eq_mul, ← Finsupp.smul_single, map_smul]
  refine Submodule.smul_mem _ _ ((Finsupp.mem_supported (M := ℂ) ℂ _).2 fun l' hl' ↦ ?_)
  exact hS l l' (Finsupp.mem_support_iff.1 hl') ((Finsupp.mem_supported (M := ℂ) ℂ _).1 hx hl)

/-- **The self-adjoint Kogut–Susskind Hamiltonian on the fluxes of `S`**: the closure of the
operator on the finitely supported wave functions of `S`, in their closure in `ℓ²(ℤ^E)`. -/
def sectorOperator (hS : PreservesFluxes Λ plaq g S) :
    L2Closure (fluxBasis ℤ E) (Finsupp.supported ℂ ℂ S) →ₗ.[ℂ]
      L2Closure (fluxBasis ℤ E) (Finsupp.supported ℂ ℂ S) :=
  (operatorOn (M := Finsupp.supported ℂ ℂ S) (toL2Closure (fluxBasis ℤ E) (Finsupp.supported ℂ ℂ S))
    ((hamiltonianKS Λ plaq g).restrict (hamiltonianKS_mem_supported hS))).closure

variable (Λ plaq g) in
/-- The Hamiltonian is a diagonal operator plus bounded symmetric terms. -/
theorem isDiagonalAddTerms_hamiltonianKS :
    IsDiagonalAddTerms (fluxBasis ℤ E) (hamiltonianKS Λ plaq g)
      (fun l ↦ ∑ e, g ^ 2 / 2 * (l e : ℝ) ^ 2)
      (loopTerm 1 Λ plaq fun _ ↦ ((-((g ^ 2)⁻¹ / 2) : ℝ) : ℂ))
      fun _ ↦ 2 * ‖((-((g ^ 2)⁻¹ / 2) : ℝ) : ℂ)‖ := by
  rw [hamiltonianKS_eq_hermitianHamiltonian]
  exact isDiagonalAddTerms (integerPairing Circle.toUnits) 1 (integerPairing_one Circle.toUnits) Λ
    plaq _ fun _ m ↦ g ^ 2 / 2 * (m : ℝ) ^ 2

omit [DecidableEq E] in
/-- Finitely many fluxes have electric energy below a given level. -/
theorem finite_electricEnergy_le (hg : g ≠ 0) (r : ℝ) :
    {l : E → ℤ | ∑ e, g ^ 2 / 2 * (l e : ℝ) ^ 2 ≤ r}.Finite := by
  have hg2 : 0 < g ^ 2 / 2 := by positivity
  have h1 : {m : ℤ | (m : ℝ) ^ 2 ≤ r / (g ^ 2 / 2)}.Finite := by
    refine (Set.finite_Icc (-⌈r / (g ^ 2 / 2)⌉) ⌈r / (g ^ 2 / 2)⌉).subset fun m hm ↦ ?_
    have h2 : (m ^ 2 : ℤ) ≤ ⌈r / (g ^ 2 / 2)⌉ := by
      have : ((m ^ 2 : ℤ) : ℝ) ≤ ⌈r / (g ^ 2 / 2)⌉ := by
        push_cast
        exact (show (m : ℝ) ^ 2 ≤ _ from hm).trans (Int.le_ceil _)
      exact_mod_cast this
    exact abs_le.1 (((Int.le_self_sq _).trans (sq_abs m).le).trans h2)
  refine (Set.Finite.pi' fun _ : E ↦ h1).subset fun l hl e ↦ ?_
  change (l e : ℝ) ^ 2 ≤ r / (g ^ 2 / 2)
  rw [le_div_iff₀ hg2, mul_comm]
  exact (Finset.single_le_sum (f := fun e ↦ g ^ 2 / 2 * (l e : ℝ) ^ 2)
    (fun e _ ↦ by positivity) (Finset.mem_univ e)).trans hl

/-- The magnetic term preserves the fluxes that the Hamiltonian preserves. -/
theorem sum_loopTerm_mem_supported (hS : PreservesFluxes Λ plaq g S) :
    ∀ x ∈ Finsupp.supported ℂ ℂ S,
      (∑ p, loopTerm 1 Λ plaq (fun _ ↦ ((-((g ^ 2)⁻¹ / 2) : ℝ) : ℂ)) p) x ∈
        Finsupp.supported ℂ ℂ S := by
  intro x hx
  have h1 := hamiltonianKS_eq_hermitianHamiltonian Λ plaq g
  rw [hermitianHamiltonian_eq] at h1
  have h2 := LinearMap.congr_fun h1 x
  rw [LinearMap.add_apply] at h2
  rw [eq_sub_of_add_eq' h2.symm]
  refine Submodule.sub_mem _ (hamiltonianKS_mem_supported hS x hx)
    ((Finsupp.mem_supported (M := ℂ) ℂ _).2 fun l hl ↦
      (Finsupp.mem_supported (M := ℂ) ℂ _).1 hx ?_)
  rw [Finset.mem_coe, Finsupp.mem_support_iff, diagEnd_apply] at hl
  exact Finsupp.mem_support_iff.2 (right_ne_zero_of_mul hl)

section Spectrum

variable (hg : g ≠ 0) (hS : PreservesFluxes Λ plaq g S)

include hg

/-- **The Kogut–Susskind Hamiltonian of compact QED is essentially self-adjoint** on the finitely
supported wave functions of the fluxes, and on those of every set of fluxes that it preserves. -/
theorem isSelfAdjoint_sectorOperator : IsSelfAdjoint (sectorOperator hS) :=
  (isDiagonalAddTerms_hamiltonianKS Λ plaq g).isSelfAdjoint_closure_restrict
    (finite_electricEnergy_le hg) _ (sum_loopTerm_mem_supported hS)

/-- **The min–max values of compact QED are the eigenvalues of the self-adjoint Hamiltonian**: there
is an orthonormal basis of eigenvectors, the `k`-th with the `k`-th min–max value on the finitely
supported wave functions as its eigenvalue, and finitely many of them lie below every level. -/
theorem exists_hilbertBasis_minMaxValue :
    ∃ v : HilbertBasis {k | (minMaxBounds (hamiltonianKS Λ plaq g) S k).Nonempty} ℂ
        (L2Closure (fluxBasis ℤ E) (Finsupp.supported ℂ ℂ S)),
      (∀ k, (v k, (minMaxValue (hamiltonianKS Λ plaq g) S k : ℂ) • v k) ∈
        (sectorOperator hS).graph) ∧
      ∀ e, {k : {k | (minMaxBounds (hamiltonianKS Λ plaq g) S k).Nonempty} |
        minMaxValue (hamiltonianKS Λ plaq g) S k ≤ e}.Finite := by
  have key := (isDiagonalAddTerms_hamiltonianKS Λ plaq g).exists_hilbertBasis_minMaxValueOn
    (finite_electricEnergy_le hg) (hamiltonianKS_mem_supported hS) (sum_loopTerm_mem_supported hS)
  simp only [minMaxValueOn] at key
  rw [← funext (minMaxBounds_eq_minMaxBoundsOn (hamiltonianKS Λ plaq g) S)] at key
  exact key

/-- The infimum of the energies of a nonempty set of fluxes is the least point of the spectrum. -/
theorem isGroundEnergy_sectorOperator (hne : S.Nonempty) :
    IsGroundEnergy (sectorOperator hS) (minMaxValue (hamiltonianKS Λ plaq g) S 0) := by
  obtain ⟨l, hl⟩ := hne
  have key := (isDiagonalAddTerms_hamiltonianKS Λ plaq g).isGroundEnergy_minMaxValueOn
    (finite_electricEnergy_le hg) (hamiltonianKS_mem_supported hS) (sum_loopTerm_mem_supported hS)
    ((Submodule.ne_bot_iff _).2 ⟨_, Finsupp.single_mem_supported ℂ (1 : ℂ) hl, by simp⟩)
  rwa [minMaxValueOn, ← minMaxBounds_eq_minMaxBoundsOn] at key

/-- A gap between the first two min–max values is a gap in the spectrum. -/
theorem isGappedOperator_sectorOperator (hne : S.Nonempty) {Δ : ℝ} (hΔ : 0 < Δ)
    (h : minMaxValue (hamiltonianKS Λ plaq g) S 0 + Δ ≤ minMaxValue (hamiltonianKS Λ plaq g) S 1) :
    IsGappedOperator (sectorOperator hS) (minMaxValue (hamiltonianKS Λ plaq g) S 0) Δ := by
  obtain ⟨l, hl⟩ := hne
  have key := (isDiagonalAddTerms_hamiltonianKS Λ plaq g).isGappedOperator_minMaxValueOn
    (finite_electricEnergy_le hg) (hamiltonianKS_mem_supported hS) (sum_loopTerm_mem_supported hS)
    ((Submodule.ne_bot_iff _).2 ⟨_, Finsupp.single_mem_supported ℂ (1 : ℂ) hl, by simp⟩) hΔ
  simp only [minMaxValueOn, ← minMaxBounds_eq_minMaxBoundsOn] at key
  exact key h

end Spectrum

/-- **The spectrum of untruncated compact QED on the hypercubic torus** `(ℤ_L)^D`, `L ≥ 4`, `D ≥ 1`,
for `g⁴ ≥ 40 e (D - 1)`. With `δ = g²/2 - 4 e (D - 1) / g² ≥ (4/5) g²/2`, the self-adjoint
Hamiltonian on the fluxes without charges has a simple lowest eigenvalue `E₀` and no other spectrum
below `E₀ + 4 δ`; with static charges `±q ≠ 0` at `x ≠ y` the least point of its spectrum is at
least `E₀ + δ n` if every path from `x` to `y` has at least `n` links. The constants do not depend
on `L`. The lattice spacing is fixed; this is not a statement about the continuum theory. -/
theorem hypercubic_spectrum {L D : ℕ} [NeZero L] (hL : 4 ≤ L) (hD : 1 ≤ D) {g : ℝ} (hg : g ≠ 0)
    (hstrong : 40 * exp 1 * (D - 1 : ℕ) ≤ g ^ 4) :
    let Λ := hypercubicTorus L D
    let plaq := hypercubicSquares L D
    let δ := g ^ 2 / 2 - 4 * exp 1 * (D - 1 : ℕ) / g ^ 2
    let E₀ := minMaxValue (hamiltonianKS Λ plaq g) (fluxSector Λ 0) 0
    4 / 5 * (g ^ 2 / 2) ≤ δ ∧
      IsGappedOperator (sectorOperator (preservesFluxes_fluxSector (Λ := Λ) (plaq := plaq) (g := g)
        0)) E₀ (4 * δ) ∧
      ∀ (x y : Fin D → ZMod L) (q : ℤ) (n : ℕ), x ≠ y → q ≠ 0 →
        (∀ p : Λ.Path x y, n ≤ p.length) →
        ∃ e, E₀ + δ * n ≤ e ∧ IsGroundEnergy (sectorOperator (preservesFluxes_fluxSector (Λ := Λ)
          (plaq := plaq) (g := g) (Lattice.pairCharge x y q))) e := by
  intro Λ plaq δ E₀
  obtain ⟨h1, -, h2, h3⟩ := hypercubic_untruncated hL hD hg hstrong
  have hδ : 0 < δ := (by positivity : (0 : ℝ) < 4 / 5 * (g ^ 2 / 2)).trans_le h1
  refine ⟨h1, isGappedOperator_sectorOperator hg _
    ⟨0, funext fun v ↦ by simp [Lattice.divergence]⟩ (by positivity) h2,
    fun x y q n hxy hq hn ↦ ⟨_, h3 x y q n hxy hq hn, isGroundEnergy_sectorOperator hg _ ?_⟩⟩
  have : Fact (1 < L) := ⟨by omega⟩
  obtain ⟨p⟩ := hypercubicTorus_connected x y
  refine ⟨q • p.flow, funext fun v ↦ ?_⟩
  rw [Lattice.divergence_zsmul, Lattice.Path.divergence_flow]
  simp only [Lattice.pairCharge, Pi.sub_apply, Pi.single_apply, eq_comm (a := v), smul_eq_mul]
  split_ifs <;> simp

end StrongCoupling

end LGT

end
