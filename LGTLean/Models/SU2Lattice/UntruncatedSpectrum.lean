/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU2Lattice.FluxTruncation
import LGTLean.Models.SU2Lattice.UntruncatedGap
import LGTLean.Net.MinMaxEigenvalues

/-!
# The spectrum of `SU(2)` lattice gauge theory in the spin basis, with all spins

`LGTLean/Models/SU2Lattice/UntruncatedGap.lean` states the mass gap and the linear confinement for
the min–max values `ManyBody.minMaxValueOn` of the Kogut–Susskind Hamiltonian on the finite linear
combinations of the states `|j m n⟩`. This file proves that these values are eigenvalues. For
`g² > 0`, a finite lattice, static charges or other matter that does not enter the Hamiltonian, with
finite-dimensional spaces, the Hamiltonian is essentially self-adjoint on the gauge-invariant states
(`LGT.SU2Lattice.Untruncated.isSelfAdjoint_physicalSpinOperator`), and its closure has an
orthonormal basis of eigenvectors, the `k`-th with the `k`-th min–max value as its eigenvalue
(`LGT.SU2Lattice.Untruncated.exists_hilbertBasis_minMaxValueOn_physical`).

So on the hypercubic torus the mass gap and the linear confinement hold for the spectrum of the
self-adjoint Hamiltonian, with the same constants
(`LGT.SU2Lattice.Untruncated.hypercubic_spectrum_kogutSusskind`).

They are instances of the theorems of `LGTLean/Net/MinMaxEigenvalues.lean` for a diagonal operator
plus bounded terms. The norm of a Wilson loop is at most `2`.

**Scope restriction (finite lattice):** the source works on the infinite lattice, at order zero in
the magnetic term. See `docs/paper-gaps/zcr16_su2_mass_gap_confinement.tex`.

Source of the Hamiltonian: arXiv:1503.02312v2, `eq:KS_Ham`; of the strong-coupling picture: lines
1075–1157. The bounds with the magnetic term are ours.
-/

open ManyBody
open scoped TensorProduct Matrix

noncomputable section

namespace LGT

namespace SU2Lattice

namespace Untruncated

open SU2Irreps

variable {G : Type*} [Group G] {D : G →* Matrix (Fin 2) (Fin 2) ℂ} (hD : ∀ g, (D g).det = 1)
  {V E P : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] [Fintype P]
  {Λ : Lattice V E} (plaq : P → Σ x : V, Λ.Path x x) (g2 β : ℝ)
  {MM : V → Type*} [∀ v, AddCommGroup (MM v)] [∀ v, Module ℂ (MM v)]
  (matter : ∀ v, Matter D (Module.End ℂ (MM v)))
  {κM : V → Type*} (bM : ∀ v, Module.Basis (κM v) ℂ (MM v))

variable (Λ) in
/-- The `SU(2)` theory with all spins on the links and matter in the spaces `MM v`. -/
abbrev spinSystem := GaugeSystem.tensor Λ (fun _ : E ↦ (normCoupling D hD).gaugeLink) matter

variable (Λ) in
/-- The gauge-invariant states of the `SU(2)` theory with all spins. -/
abbrev spinStates := (spinSystem hD Λ matter).physical

/-- A loop and its adjoint, as a term of the Hamiltonian. -/
def spinLoopTerm (p : P) :
    Module.End ℂ ((⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, RepBasis.Space fun k : ℕ ↦ Fin (k + 1))) :=
  (β : ℂ) • ((spinSystem hD Λ matter).wilsonLoop (plaq p).2 +
    (spinSystem hD Λ matter).wilsonLoop (plaq p).2.reverse)

omit [Fintype V] [Fintype E] [Fintype P] in
theorem isAdjoint_wilsonLoop_reverse [Finite V] [Finite E] {x : V} (p : Λ.Path x x) :
    IsAdjoint (productBasis bM fun _ : E ↦ linkBasis) ((spinSystem hD Λ matter).wilsonLoop p)
      ((spinSystem hD Λ matter).wilsonLoop p.reverse) :=
  GaugeSystem.isAdjoint_wilsonLoop (Λ := Λ) (bM := bM) (matter := matter)
    (bL := fun _ : E ↦ linkBasis) (link := fun _ : E ↦ (normCoupling D hD).gaugeLink)
    (fun _ i j ↦ isAdjoint_U hD i j) (fun _ i j ↦ (isAdjoint_U hD j i).symm) p

omit [Fintype V] [Fintype E] [Fintype P] in
/-- **A Wilson loop has norm at most `2`** in the spin basis. -/
theorem isL2Bounded_wilsonLoop [Finite V] [Finite E] {x : V} (p : Λ.Path x x) :
    IsL2Bounded (productBasis bM fun _ : E ↦ linkBasis)
      ((spinSystem hD Λ matter).wilsonLoop p) 2 := by
  have h1 := GaugeSystem.isAdjoint_wilsonLine (Λ := Λ) (bM := bM) (matter := matter)
    (bL := fun _ : E ↦ linkBasis) (link := fun _ : E ↦ (normCoupling D hD).gaugeLink)
    (fun _ i j ↦ isAdjoint_U hD i j) (fun _ i j ↦ (isAdjoint_U hD j i).symm) p
  have h2 := (spinSystem hD Λ matter).wilsonLine_reverse_mul
    (fun _ ↦ normCoupling_isInvertible hD) p
  have h := isL2Bounded_trace h1 h2
  rwa [Fintype.card_fin, Nat.cast_ofNat] at h

/-- **The Hamiltonian is a diagonal operator plus bounded symmetric terms.** -/
theorem isDiagonalAddTerms_gaugeHamiltonian :
    IsDiagonalAddTerms (productBasis bM fun _ : E ↦ linkBasis)
      (gaugeHamiltonian (normCoupling D hD) Λ plaq g2 β matter)
      (fun q ↦ ∑ e, spinEnergy g2 (q.2 e)) (spinLoopTerm hD plaq β matter)
      fun _ ↦ |β| * (2 + 2) where
  apply_basis q := by
    rw [gaugeHamiltonian_eq, LinearMap.add_apply, LinearMap.sum_apply]
    congr 1
    rw [GaugeSystem.electric, LinearMap.sum_apply, Complex.ofReal_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [productBasis_apply]
    exact GaugeSystem.tensor_linkEmb_tprod_of_eq_smul Λ _ _ e _ _ _
      (electric_casimir_linkBasis g2 (q.2 e))
  nonneg _ := by positivity
  bounded p := by
    have h := ((isL2Bounded_wilsonLoop hD matter bM (plaq p).2).add
      (isL2Bounded_wilsonLoop hD matter bM (plaq p).2.reverse)).smul (β : ℂ)
    rwa [Complex.norm_real, Real.norm_eq_abs] at h
  symm p x y := by
    have h := ((isAdjoint_wilsonLoop_reverse hD matter bM (plaq p).2).smul (β : ℂ)).add_self x y
    simpa [spinLoopTerm, smul_add] using h

variable {g2} in
omit [Fintype V] [DecidableEq V] [DecidableEq E] in
/-- Finitely many states of the basis have electric energy below a given level. -/
theorem finite_spinEnergy_le [Finite V] [∀ v, Finite (κM v)] (hg : 0 < g2) (r : ℝ) :
    {q : (∀ v, κM v) × (E → LinkLabel) | ∑ e, spinEnergy g2 (q.2 e) ≤ r}.Finite := by
  have hnn : ∀ k : LinkLabel, 0 ≤ spinEnergy g2 k := fun k ↦ by unfold spinEnergy; positivity
  have h1 : {k : LinkLabel | spinEnergy g2 k ≤ r}.Finite := by
    refine ((Finset.range (⌈4 * r / g2⌉₊ + 1)).sigma fun _ ↦ Finset.univ).finite_toSet.subset
      fun k hk ↦ ?_
    simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.coe_univ, Set.mem_univ, and_true,
      Finset.mem_coe, Finset.mem_range, Nat.lt_succ_iff]
    have h2 : (k.1 : ℝ) ≤ 4 * r / g2 := by
      rw [le_div_iff₀ hg]
      have h3 : g2 / 2 * ((k.1 : ℝ) / 2 * ((k.1 : ℝ) / 2 + 1)) ≤ r := hk
      nlinarith [mul_nonneg hg.le (sq_nonneg (k.1 : ℝ))]
    exact_mod_cast h2.trans (Nat.le_ceil _)
  refine (Set.finite_univ.prod (Set.Finite.pi' fun _ : E ↦ h1)).subset fun q hq ↦
    ⟨Set.mem_univ _, fun e ↦ ?_⟩
  exact (Finset.single_le_sum (f := fun e ↦ spinEnergy g2 (q.2 e)) (fun e _ ↦ hnn _)
    (Finset.mem_univ e)).trans hq

/-- The loop terms preserve the gauge-invariant states. -/
theorem sum_spinLoopTerm_mem_physical : ∀ x ∈ spinStates hD Λ matter,
    (∑ p, spinLoopTerm hD plaq β matter p) x ∈ spinStates hD Λ matter := by
  have h : ∀ {y : V} (p : Λ.Path y y), ∀ x ∈ spinStates hD Λ matter,
      (spinSystem hD Λ matter).wilsonLoop p x ∈ spinStates hD Λ matter := by
    intro y p x hx
    rw [GaugeSystem.mem_physical_iff] at hx ⊢
    intro g
    have h1 := (spinSystem hD Λ matter).conj_gauge_wilsonLoop g p
    rw [conjAlgEquiv_apply, Units.mul_inv_eq_iff_eq_mul] at h1
    have h2 := LinearMap.congr_fun h1 x
    rwa [mul_apply_eq_comp, mul_apply_eq_comp, hx] at h2
  intro x hx
  rw [LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun p _ ↦ ?_
  rw [spinLoopTerm, LinearMap.smul_apply, LinearMap.add_apply]
  exact Submodule.smul_mem _ _ (Submodule.add_mem _ (h _ x hx) (h _ x hx))

/-- The Hamiltonian preserves the gauge-invariant states. -/
theorem gaugeHamiltonian_mem_physical : ∀ x ∈ spinStates hD Λ matter,
    gaugeHamiltonian (normCoupling D hD) Λ plaq g2 β matter x ∈ spinStates hD Λ matter := by
  intro x hx
  rw [gaugeHamiltonian_eq, LinearMap.add_apply]
  refine Submodule.add_mem _ ?_ (sum_spinLoopTerm_mem_physical hD plaq β matter x hx)
  rw [GaugeSystem.electric, LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun e _ ↦ ?_
  rw [GaugeSystem.mem_physical_iff] at hx ⊢
  intro g
  have h1 := (spinSystem hD Λ matter).conj_gauge_linkEmb_of_mem_invariants g e
    (RepBasis.electric_mem_invariants (normCoupling D hD) (casimir (g2 : ℂ)))
  rw [conjAlgEquiv_apply, Units.mul_inv_eq_iff_eq_mul] at h1
  have h2 := LinearMap.congr_fun h1 x
  rwa [mul_apply_eq_comp, mul_apply_eq_comp, hx] at h2

/-- **The self-adjoint Kogut–Susskind Hamiltonian of `SU(2)` on the gauge-invariant states**, in the
spin basis: the closure of the operator on the finite linear combinations of the states `|j m n⟩`
that are gauge invariant, for the inner product in which these states and the bases `bM` of the
matter are orthonormal. -/
def physicalSpinOperator :
    L2Closure (productBasis bM fun _ : E ↦ linkBasis) (spinStates hD Λ matter) →ₗ.[ℂ]
      L2Closure (productBasis bM fun _ : E ↦ linkBasis) (spinStates hD Λ matter) :=
  (operatorOn (M := spinStates hD Λ matter)
    (toL2Closure (productBasis bM fun _ : E ↦ linkBasis) (spinStates hD Λ matter))
    ((gaugeHamiltonian (normCoupling D hD) Λ plaq g2 β matter).restrict
      (gaugeHamiltonian_mem_physical hD plaq g2 β matter))).closure

section Spectrum

variable [∀ v, Finite (κM v)] {g2} (hg : 0 < g2)

include hg

/-- **The Kogut–Susskind Hamiltonian of `SU(2)` with all spins is essentially self-adjoint** on the
gauge-invariant states, at every coupling. -/
theorem isSelfAdjoint_physicalSpinOperator :
    IsSelfAdjoint (physicalSpinOperator hD plaq g2 β matter bM) :=
  (isDiagonalAddTerms_gaugeHamiltonian hD plaq g2 β matter bM).isSelfAdjoint_closure_restrict
    (finite_spinEnergy_le hg) _ (sum_spinLoopTerm_mem_physical hD plaq β matter)

/-- **The min–max values in the spin basis are the eigenvalues of the self-adjoint Hamiltonian** on
the gauge-invariant states: there is an orthonormal basis of eigenvectors, the `k`-th with the
`k`-th min–max value as its eigenvalue, and finitely many of them lie below every level. -/
theorem exists_hilbertBasis_minMaxValueOn_physical :
    let H := gaugeHamiltonian (normCoupling D hD) Λ plaq g2 β matter
    let b := productBasis bM fun _ : E ↦ linkBasis
    ∃ v : HilbertBasis {k | (minMaxBoundsOn b H (spinStates hD Λ matter) k).Nonempty} ℂ
        (L2Closure b (spinStates hD Λ matter)),
      (∀ k, (v k, (minMaxValueOn b H (spinStates hD Λ matter) k : ℂ) • v k) ∈
        (physicalSpinOperator hD plaq g2 β matter bM).graph) ∧
      ∀ e, {k : {k | (minMaxBoundsOn b H (spinStates hD Λ matter) k).Nonempty} |
        minMaxValueOn b H (spinStates hD Λ matter) k ≤ e}.Finite :=
  (isDiagonalAddTerms_gaugeHamiltonian hD plaq g2 β matter bM).exists_hilbertBasis_minMaxValueOn
    (finite_spinEnergy_le hg) (gaugeHamiltonian_mem_physical hD plaq g2 β matter)
    (sum_spinLoopTerm_mem_physical hD plaq β matter)

/-- The infimum of the energies of the gauge-invariant states is the least point of the
spectrum. -/
theorem isGroundEnergy_physicalSpinOperator (hne : spinStates hD Λ matter ≠ ⊥) :
    IsGroundEnergy (physicalSpinOperator hD plaq g2 β matter bM)
      (minMaxValueOn (productBasis bM fun _ : E ↦ linkBasis)
        (gaugeHamiltonian (normCoupling D hD) Λ plaq g2 β matter) (spinStates hD Λ matter) 0) :=
  (isDiagonalAddTerms_gaugeHamiltonian hD plaq g2 β matter bM).isGroundEnergy_minMaxValueOn
    (finite_spinEnergy_le hg) (gaugeHamiltonian_mem_physical hD plaq g2 β matter)
    (sum_spinLoopTerm_mem_physical hD plaq β matter) hne

/-- A gap between the first two min–max values is a gap in the spectrum. -/
theorem isGappedOperator_physicalSpinOperator (hne : spinStates hD Λ matter ≠ ⊥) {Δ : ℝ}
    (hΔ : 0 < Δ)
    (h : minMaxValueOn (productBasis bM fun _ : E ↦ linkBasis)
        (gaugeHamiltonian (normCoupling D hD) Λ plaq g2 β matter) (spinStates hD Λ matter) 0 + Δ ≤
      minMaxValueOn (productBasis bM fun _ : E ↦ linkBasis)
        (gaugeHamiltonian (normCoupling D hD) Λ plaq g2 β matter) (spinStates hD Λ matter) 1) :
    IsGappedOperator (physicalSpinOperator hD plaq g2 β matter bM)
      (minMaxValueOn (productBasis bM fun _ : E ↦ linkBasis)
        (gaugeHamiltonian (normCoupling D hD) Λ plaq g2 β matter) (spinStates hD Λ matter) 0) Δ :=
  (isDiagonalAddTerms_gaugeHamiltonian hD plaq g2 β matter bM).isGappedOperator_minMaxValueOn
    (finite_spinEnergy_le hg) (gaugeHamiltonian_mem_physical hD plaq g2 β matter)
    (sum_spinLoopTerm_mem_physical hD plaq β matter) hne hΔ h

end Spectrum

/-- **The spectrum of `SU(2)` lattice gauge theory with all spins on the hypercubic torus**
`(ℤ_L)^n`, `L ≥ 4`, `n ≥ 2`, for `g⁴ ≥ (6250/3) e (n - 1)` and `β = -1/(2g²)`. With
`δ = (3/8) g² - (625/4) e (n - 1)/g² ≥ (4/5)(3/8) g²`, the self-adjoint Hamiltonian on the
gauge-invariant states of the pure theory has a simple lowest eigenvalue `E₀`, the infimum of
`⟨Ψ, H Ψ⟩` over the unit vectors of all states, and no other spectrum below `E₀ + 4 δ`;
with static charges of spin `½` at `x ≠ y` the least point of its spectrum is at least `E₀ + δ R`
if every path from `x` to `y` has at least `R` links. The lattice spacing is fixed; this is
not a statement about the continuum theory. -/
theorem hypercubic_spectrum_kogutSusskind {L n : ℕ} [NeZero L] (hL : 4 ≤ L) (hn : 2 ≤ n)
    (hSU : ∀ M ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ, ∃ g, D g = M) {g : ℝ} (hg : g ≠ 0)
    (hstrong : 6250 / 3 * Real.exp 1 * (n - 1 : ℕ) ≤ g ^ 4) :
    let Λ := hypercubicTorus L n
    let plaq := hypercubicSquares L n
    let β := -(1 / (2 * g ^ 2))
    let δ := 3 / 8 * g ^ 2 - 625 / 4 * Real.exp 1 * (n - 1 : ℕ) / g ^ 2
    let b := pureBasis (Fin n → ZMod L) ((Fin n → ZMod L) × Fin n)
    let H := pureHamiltonian (normCoupling D hD) Λ plaq (g ^ 2) β
    let E₀ := minMaxValueOn b H ⊤ 0
    4 / 5 * (3 / 8 * g ^ 2) ≤ δ ∧
      IsGappedOperator (physicalSpinOperator hD plaq (g ^ 2) β
        (fun _ ↦ Matter.trivial D (Module.End ℂ (Unit →₀ ℂ))) fun _ ↦ Finsupp.basisSingleOne)
        E₀ (4 * δ) ∧
      ∀ x y : Fin n → ZMod L, x ≠ y → ∀ R : ℕ, (∀ p : Λ.Path x y, R ≤ p.length) →
        ∀ bM : ∀ v, Module.Basis (Fin (pairCharge x y v + 1)) ℂ (Fin (pairCharge x y v + 1) → ℂ),
          ∃ e, E₀ + δ * R ≤ e ∧ IsGroundEnergy (physicalSpinOperator hD plaq (g ^ 2) β
            (fun v ↦ Matter.static D (irrep D (pairCharge x y v))) bM) e := by
  intro Λ plaq β δ b H E₀
  have : Fact (1 < L) := ⟨by omega⟩
  have hg2 : 0 < g ^ 2 := by positivity
  obtain ⟨h1, h0, h2, h3⟩ := hypercubic_untruncated_kogutSusskind hD hL hn hSU hg hstrong
  have hδ : 0 < δ := (by positivity : (0 : ℝ) < 4 / 5 * (3 / 8 * g ^ 2)).trans_le h1
  have key := isGappedOperator_physicalSpinOperator hD plaq β
    (fun _ ↦ Matter.trivial D (Module.End ℂ (Unit →₀ ℂ))) (fun _ ↦ Finsupp.basisSingleOne) hg2 ?_
    (by positivity : 0 < 4 * δ) (h0.symm ▸ h2)
  · refine ⟨h1, cast (congrArg (IsGappedOperator _ · _) h0) key,
      fun x y hxy R hR bM ↦ ⟨_, h3 x y hxy R hR bM,
      isGroundEnergy_physicalSpinOperator hD plaq β _ bM hg2
        (physical_staticSystem_pair_ne_bot D hD hxy (hypercubicTorus_connected x y))⟩⟩
  refine (Submodule.ne_bot_iff _).2 ⟨_, pureVacuum_mem_physical D hD Λ, fun h ↦ ?_⟩
  have h4 := pure_wilsonLoop_vacuum_ne_zero D hD Λ (.nil 0) rfl
  exact h4 (by rw [h, map_zero])

end Untruncated

end SU2Lattice

end LGT

end
