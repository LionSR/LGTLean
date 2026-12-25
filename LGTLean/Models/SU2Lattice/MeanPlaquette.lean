/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU2Lattice.InfiniteVolume
import LGTLean.Reduction.EnergyDerivative

/-!
# The mean plaquette of truncated `SU(2)` lattice gauge theory in infinite volume

Numerical work and quantum simulations of `SU(2)` lattice gauge theory compute expectation values in
ground states on finite lattices with finitely many representations on every link. This file shows
that the mean values per vertex of the terms of the Hamiltonian converge, when the volume and the
number of representations tend to infinity in any way.

On the hypercubic lattice `{0, …, L - 1}^d` with open boundary conditions let

`H = (g²/2) Σ_e j_e(j_e + 1) + m Σ_v n_v + Σ_p (β tr W_p + h.c.) + Σ_e (t ψ† U_e ψ + h.c.)`

and let `e(g², m, β, t)` be the ground state energy per vertex of the theory without truncation in
infinite volume (`LGT.SU2Lattice.Untruncated.energyDensity`). Let `y_i` be ground states, or states
whose energy per vertex exceeds that of the ground state by at most `δ_i → 0`, of the theories
with the spins `2 j_e ≤ M_i` on the lattices of side `L_i`, `L_i → ∞` and `M_i → ∞`. If the
derivative on the right exists,

* `L^{-d} ⟨Σ_e j_e(j_e + 1)/2⟩ → ∂e/∂(g²)` (`LGT.SU2Lattice.Untruncated.tendsto_electricDensity`),
* `L^{-d} ⟨Σ_v n_v⟩ → ∂e/∂m` (`LGT.SU2Lattice.Untruncated.tendsto_numberDensity`),
* `L^{-d} Re Σ_p ⟨tr W_p⟩/2 → (1/4) ∂e/∂β` for real `β`
  (`LGT.SU2Lattice.Untruncated.tendsto_plaquetteDensity`),
* `L^{-d} Re Σ_e ⟨ψ† U_e ψ⟩ → (1/2) ∂e/∂t` for real `t`
  (`LGT.SU2Lattice.Untruncated.tendsto_hoppingDensity`).

The energy density is concave in the couplings
(`LGT.SU2Lattice.Untruncated.concaveOn_energyDensity`), so that on every line of couplings the
derivative along the line exists at all points but countably many
(`LGT.SU2Lattice.Untruncated.countable_not_differentiableAt_energyDensity`).

For the pure gauge theory `(g²/2) Σ_e j_e(j_e + 1) - (c/g²) Σ_p (tr W_p + h.c.)` with the energy
density `e(g)`, at all `g > 0` but countably many the mean plaquette `L^{-d} Re Σ_p ⟨tr W_p⟩/2`
tends to `g² (g e'(g) - 2 e(g))/(16 c)`, and the mean electric energy in units of `g²` to
`(2 e(g) + g e'(g))/(4 g²)`
(`LGT.SU2Lattice.Untruncated.tendsto_electricDensity_plaquetteDensity`,
`LGT.SU2Lattice.Untruncated.countable_not_differentiableAt_pureEnergyDensity`). At strong coupling
`e ≈ -8 n c²/(3 g⁶)` with `n = d (d - 1)/2` squares per vertex, by perturbation theory of second
order, and the formula gives the mean plaquette `4 n c/(3 g⁴)`, as does the state of first order;
this check is not part of the formal statements.

No gap and no uniqueness of the ground state is assumed. At the excluded couplings, the possible
first order transitions, the mean values need not be unique. No Gauss law is imposed: the ground
states are those over all static charges. The argument, that of Griffiths for the magnetization
(`LGTLean/Reduction/EnergyDerivative.lean`), gives no rate of the convergence, and nothing is said
on a continuum limit. The states have finite support in the basis `|j, m, m'⟩`, which is no
restriction in the truncated theories, whose state spaces have finite dimension.

Source of the model: Zohar and Burrello, arXiv:1409.3085v2, lines 460–573. The statements are the
library's own; they extend those of `LGTLean/Examples/CompactQEDPlaquette.lean` to `SU(2)` and to
fermions.

## Main definitions

* `LGT.SU2Lattice.Untruncated.electricDensity`, `LGT.SU2Lattice.Untruncated.numberDensity`,
  `LGT.SU2Lattice.Untruncated.plaquetteDensity`, `LGT.SU2Lattice.Untruncated.hoppingDensity` — the
  mean values per vertex; `LGT.SU2Lattice.Untruncated.energyFunctional` — the energy per vertex as a
  function of the couplings.
* `LGT.SU2Lattice.Untruncated.IsApproxGroundState` — the states considered.
* `LGT.SU2Lattice.Untruncated.pureEnergyDensity` — the energy density of the pure gauge theory.

## Main results

* `LGT.SU2Lattice.Untruncated.concaveOn_energyDensity`,
  `LGT.SU2Lattice.Untruncated.countable_not_differentiableAt_energyDensity` — the excluded
  couplings.
* `LGT.SU2Lattice.Untruncated.tendsto_energyFunctional` — **the mean values are the derivatives of
  the energy density**.
* `LGT.SU2Lattice.Untruncated.tendsto_plaquetteDensity`,
  `LGT.SU2Lattice.Untruncated.tendsto_electricDensity_plaquetteDensity` — **the limit of the mean
  plaquette**.
-/

open ManyBody Matrix Filter Topology
open scoped TensorProduct

noncomputable section

namespace LGT

namespace SU2Lattice

namespace Untruncated

open SU2Irreps FluxTail

variable {G : Type*} [Group G] {D : G →* Matrix (Fin 2) (Fin 2) ℂ} {hD : ∀ g, (D g).det = 1}
  {d L : ℕ} {g2 m : ℝ} {β t : ℂ} {M : ℕ∞}

variable (d L) in
/-- The algebraic state space on the open hypercubic lattice of side `L`: the finite linear
combinations of the products of Fock states and of the states `|j, m, m'⟩` of the links. -/
abbrev CubeState : Type :=
  RepBasis.StateSpace (fun k : ℕ ↦ Fin (k + 1)) (Fin d → Fin L) (HypercubicOpenLink L d)

/-! ### Mean values per vertex -/

/-- **The mean electric energy per vertex** `L^{-d} ⟨Σ_e j_e(j_e + 1)/2⟩`, in units of `g²`. -/
def electricDensity (y : CubeState d L) : ℝ :=
  weightSum (orthoBasis _ _)
    (fun x ↦ ∑ e, ((x.2 e).1 : ℝ) / 2 * (((x.2 e).1 : ℝ) / 2 + 1) / 2) y / (L : ℝ) ^ d

/-- **The mean number of fermions per vertex** `L^{-d} ⟨Σ_v n_v⟩`. -/
def numberDensity (y : CubeState d L) : ℝ :=
  weightSum (orthoBasis _ _) (fun x ↦ ∑ v, (siteOccupation (x.1 v) : ℝ)) y / (L : ℝ) ^ d

variable (D hD) in
/-- **The mean plaquette per vertex** `L^{-d} Σ_p ⟨tr W_p⟩/2`, the sum over the squares. -/
def plaquetteDensity (y : CubeState d L) : ℂ :=
  (∑ p, basisInner (orthoBasis _ _) y ((RepBasis.system D (normCoupling D hD)
    (hypercubicOpen L d)).wilsonLoop (hypercubicOpenSquare p).2 y)) / 2 / (L : ℂ) ^ d

variable (D hD) in
/-- **The mean hopping per vertex** `L^{-d} Σ_e ⟨ψ†_{src e} U_e ψ_{dst e}⟩`. -/
def hoppingDensity [LinearOrder (Fin d → Fin L)] (y : CubeState d L) : ℂ :=
  (∑ e, basisInner (orthoBasis _ _) y ((RepBasis.system D (normCoupling D hD)
    (hypercubicOpen L d)).fermionHopping (fun _ ↦ SU2Fermion.parity)
      (.forward e (.nil ((hypercubicOpen L d).dst e)) :
        (hypercubicOpen L d).Path ((hypercubicOpen L d).src e) ((hypercubicOpen L d).dst e)) y)) /
    (L : ℂ) ^ d

variable (D hD) in
/-- **The energy per vertex of a state as a linear function of the couplings** `(g², m, β, t)`:
`g² D + m N + 4 Re(β P) + 2 Re(t K)` with the mean values `D`, `N`, `P`, `K` of the electric energy,
the number of fermions, the plaquette and the hopping
(`LGT.SU2Lattice.Untruncated.re_basisInner_hamiltonian_div`). -/
def energyFunctional [LinearOrder (Fin d → Fin L)] (y : CubeState d L) : ℝ × ℝ × ℂ × ℂ →ₗ[ℝ] ℝ where
  toFun p := p.1 * electricDensity y + p.2.1 * numberDensity y +
    4 * (p.2.2.1 * plaquetteDensity D hD y).re + 2 * (p.2.2.2 * hoppingDensity D hD y).re
  map_add' p q := by
    simp only [Prod.fst_add, Prod.snd_add, add_mul, Complex.add_re]
    ring
  map_smul' c p := by
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Complex.real_smul, mul_assoc,
      Complex.re_ofReal_mul, RingHom.id_apply]
    ring

/-- The mean value of `c A + c̄ A†`. -/
theorem re_basisInner_smul_add {X M : Type*} [AddCommGroup M] [Module ℂ M] {b : Module.Basis X ℂ M}
    {A A' : Module.End ℂ M} (h : IsAdjoint b A A') (c : ℂ) (y : M) :
    (basisInner b y ((c • A + star c • A') y)).re = 2 * (c * basisInner b y (A y)).re := by
  have h1 : basisInner b y (A' y) = star (basisInner b y (A y)) := by
    rw [← h y y, star_basisInner]
  rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, map_add, map_smul, map_smul,
    h1, smul_eq_mul, smul_eq_mul, ← star_mul', Complex.add_re, Complex.star_def, Complex.conj_re]
  ring

/-- **The energy per vertex of a state** `y` of finite support, for all couplings. -/
theorem re_basisInner_hamiltonian_div [LinearOrder (Fin d → Fin L)] (y : CubeState d L) :
    (basisInner (orthoBasis _ _) y (hermitianHamiltonian D hD (hypercubicOpen L d)
      hypercubicOpenSquare (fun _ ↦ β) g2 (fun _ ↦ m) (fun _ ↦ t) y)).re / (L : ℝ) ^ d =
        energyFunctional D hD y (g2, m, β, t) := by
  have h := isUniformTheory (D := D) (hD := hD) (hypercubicOpen L d)
  have h1 : (basisInner (orthoBasis _ _) y (diagOp (orthoBasis _ _) (diagEnergy (V := Fin d → Fin L)
      (E := HypercubicOpenLink L d) g2 fun _ ↦ m) y)).re =
        g2 * weightSum (orthoBasis _ _)
          (fun x ↦ ∑ e, ((x.2 e).1 : ℝ) / 2 * (((x.2 e).1 : ℝ) / 2 + 1) / 2) y +
        m * weightSum (orthoBasis _ _) (fun x ↦ ∑ v, (siteOccupation (x.1 v) : ℝ)) y := by
    rw [re_basisInner_diagOp, weightSum, weightSum, weightSum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [diagEnergy, ← mul_assoc, ← mul_assoc, ← add_mul, Finset.mul_sum, Finset.mul_sum]
    congr 2
    exact Finset.sum_congr rfl fun e _ ↦ by ring
  have h2 : hermitianHamiltonian D hD (hypercubicOpen L d) hypercubicOpenSquare (fun _ ↦ β) g2
      (fun _ ↦ m) (fun _ ↦ t) = diagOp (orthoBasis _ _) (diagEnergy g2 fun _ ↦ m) +
        ∑ k, (RepBasis.system D (normCoupling D hD) (hypercubicOpen L d)).interactionOp
          (fun _ ↦ SU2Fermion.parity) hypercubicOpenSquare (fun _ ↦ β) (fun _ ↦ t) k := by
    rw [hermitianHamiltonian_eq_add, interactionTerm, GaugeSystem.sum_interactionOp]
  have h3 : ∀ p : HypercubicOpenSquare L d, (basisInner (orthoBasis _ _) y
      ((RepBasis.system D (normCoupling D hD) (hypercubicOpen L d)).interactionOp
        (fun _ ↦ SU2Fermion.parity) hypercubicOpenSquare (fun _ ↦ β) (fun _ ↦ t) (.inl p) y)).re =
      2 * (β * basisInner (orthoBasis _ _) y ((RepBasis.system D (normCoupling D hD)
        (hypercubicOpen L d)).wilsonLoop (hypercubicOpenSquare p).2 y)).re := fun p ↦
    re_basisInner_smul_add (GaugeSystem.isAdjoint_wilsonLoop _ h.isAdjoint_Urev _) β y
  have h4 : ∀ e : HypercubicOpenLink L d, (basisInner (orthoBasis _ _) y
      ((RepBasis.system D (normCoupling D hD) (hypercubicOpen L d)).interactionOp
        (fun _ ↦ SU2Fermion.parity) hypercubicOpenSquare (fun _ ↦ β) (fun _ ↦ t) (.inr e) y)).re =
      2 * (t * basisInner (orthoBasis _ _) y ((RepBasis.system D (normCoupling D hD)
        (hypercubicOpen L d)).fermionHopping (fun _ ↦ SU2Fermion.parity)
          (.forward e (.nil ((hypercubicOpen L d).dst e)) :
            (hypercubicOpen L d).Path ((hypercubicOpen L d).src e)
              ((hypercubicOpen L d).dst e)) y)).re := fun e ↦
    re_basisInner_smul_add (GaugeSystem.isAdjoint_fermionHopping _ h.isAdjoint_string
      h.isAdjoint_creation h.isAdjoint_Urev _) t y
  rw [h2, LinearMap.add_apply, map_add, Complex.add_re, h1, LinearMap.sum_apply, map_sum,
    Complex.re_sum, Fintype.sum_sum_type, Finset.sum_congr rfl fun p _ ↦ h3 p,
    Finset.sum_congr rfl fun e _ ↦ h4 e, ← Finset.mul_sum, ← Finset.mul_sum, ← Complex.re_sum,
    ← Complex.re_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  change _ = g2 * _ + m * _ + 4 * (β * _).re + 2 * (t * _).re
  have h5 : ∀ (c z : ℂ) (r : ℝ), (c * (z / r)).re = (c * z).re / r := fun c z r ↦ by
    rw [← mul_div_assoc, Complex.div_ofReal_re]
  have h6 := h5 β (∑ p, basisInner (orthoBasis _ _) y ((RepBasis.system D (normCoupling D hD)
    (hypercubicOpen L d)).wilsonLoop (hypercubicOpenSquare p).2 y)) (2 * (L : ℝ) ^ d)
  rw [electricDensity, numberDensity, plaquetteDensity, hoppingDensity, div_div,
    show (2 : ℂ) * (L : ℂ) ^ d = ((2 * (L : ℝ) ^ d : ℝ) : ℂ) by push_cast; rfl, h6,
    show (L : ℂ) ^ d = (((L : ℝ) ^ d : ℝ) : ℂ) by push_cast; rfl, h5]
  field_simp
  ring

variable (D hD g2 m β t) in
/-- **The approximate ground states of the truncated theory**: the normalized states `y` of finite
support with the spins `2 j_e ≤ M`, whose energy exceeds the ground state energy of the theory with
these spins by at most `δ L^d`. For `δ = 0` and finite `M` these are the ground states. -/
structure IsApproxGroundState [LinearOrder (Fin d → Fin L)] (M : ℕ∞) (δ : ℝ) (y : CubeState d L) :
    Prop where
  repr_eq_zero : ∀ x ∉ spinCutoff _ _ M, (orthoBasis _ _).repr y x = 0
  basisInner_self : basisInner (orthoBasis _ _) y y = 1
  energy_le : (basisInner (orthoBasis _ _) y (hermitianHamiltonian D hD (hypercubicOpen L d)
    hypercubicOpenSquare (fun _ ↦ β) g2 (fun _ ↦ m) (fun _ ↦ t) y)).re ≤
      cubeEnergy D hD d g2 m β t L M + δ * (L : ℝ) ^ d

/-- **The ground state energy bounds the energy of a state for all couplings**: for a normalized
state `y` of finite support with the spins `2 j_e ≤ M`. -/
theorem cubeEnergy_div_le_energyFunctional [LinearOrder (Fin d → Fin L)] (hg : 0 ≤ g2)
    {y : CubeState d L} (hy : ∀ x ∉ spinCutoff _ _ M, (orthoBasis _ _).repr y x = 0)
    (hy1 : basisInner (orthoBasis _ _) y y = 1) :
    cubeEnergy D hD d g2 m β t L M / (L : ℝ) ^ d ≤ energyFunctional D hD y (g2, m, β, t) := by
  have h1 := groundEnergyOn_mul_le (T := spinCutoff _ _ M) (isEnergyBound_neg (D := D) (hD := hD)
    (Λ := hypercubicOpen L d) hg hypercubicOpenSquare (fun _ ↦ β) (fun _ ↦ m) fun _ ↦ t) hy
  rw [hy1, Complex.one_re, mul_one] at h1
  rw [← re_basisInner_hamiltonian_div]
  exact div_le_div_of_nonneg_right h1 (by positivity)

/-! ### The limits of the mean values -/

section Limit

variable [∀ L, LinearOrder (Fin d → Fin L)]

omit [∀ L, LinearOrder (Fin d → Fin L)] in
/-- There are approximate ground states for every accuracy `η > 0`. -/
theorem exists_isApproxGroundState [LinearOrder (Fin d → Fin L)] (hL : 0 < L) (g2 m : ℝ) (β t : ℂ)
    (M : ℕ∞) {η : ℝ} (hη : 0 < η) :
    ∃ y : CubeState d L, IsApproxGroundState D hD g2 m β t M η y := by
  have hL' : (0 : ℝ) < (L : ℝ) ^ d := pow_pos (Nat.cast_pos.2 hL) d
  obtain ⟨_, ⟨y, ⟨hy, hy1⟩, rfl⟩, h⟩ := exists_lt_of_csInf_lt
    (nonempty_groundEnergyOn (b := orthoBasis (Fin d → Fin L) (HypercubicOpenLink L d))
      (H := hermitianHamiltonian D hD (hypercubicOpen L d) hypercubicOpenSquare (fun _ ↦ β) g2
        (fun _ ↦ m) (fun _ ↦ t)) (T := spinCutoff _ _ M)
      ⟨(fun _ ↦ siteEmpty, fun _ ↦ ⟨0, 0, 0⟩), fun _ ↦ by simp⟩)
    (lt_add_of_pos_right (cubeEnergy D hD d g2 m β t L M) (mul_pos hη hL'))
  exact ⟨y, hy, hy1, h.le⟩

omit [∀ L, LinearOrder (Fin d → Fin L)] in
/-- The energy per vertex of an approximate ground state. -/
theorem IsApproxGroundState.energyFunctional_le [LinearOrder (Fin d → Fin L)] (hL : 0 < L) {δ : ℝ}
    {y : CubeState d L} (hy : IsApproxGroundState D hD g2 m β t M δ y) :
    energyFunctional D hD y (g2, m, β, t) ≤
      cubeEnergy D hD d g2 m β t L M / (L : ℝ) ^ d + δ := by
  have hL' : (0 : ℝ) < (L : ℝ) ^ d := pow_pos (Nat.cast_pos.2 hL) d
  rw [← re_basisInner_hamiltonian_div, div_le_iff₀ hL', add_mul, div_mul_cancel₀ _ hL'.ne']
  exact hy.energy_le

omit [∀ L, LinearOrder (Fin d → Fin L)] in
/-- **The energy density is a concave function of the couplings** `(g², m, β, t)`, `g² > 0`. -/
theorem concaveOn_energyDensity (d : ℕ) :
    ConcaveOn ℝ {p : ℝ × ℝ × ℂ × ℂ | 0 < p.1} fun p ↦
      energyDensity D hD d p.1 p.2.1 p.2.2.1 p.2.2.2 ⊤ := by
  let _ : ∀ L, LinearOrder (Fin d → Fin L) := fun L ↦
    LinearOrder.lift' (toLex : (Fin d → Fin L) → _) toLex.injective
  refine LGT.concaveOn_energyDensity (l := atTop)
    (ℰ := fun (L : ℕ) p ↦ cubeEnergy D hD d p.1 p.2.1 p.2.2.1 p.2.2.2 (L + 1) ⊤ /
      ((L + 1 : ℕ) : ℝ) ^ d)
    (fun p hp q hq a b ha hb hab ↦ convex_Ioi (0 : ℝ) hp hq ha hb hab)
    (fun p hp ↦ ?_) fun L p hp η hη ↦ ?_
  · have h := tendsto_cubeEnergy (D := D) (hD := hD) (d := d) (le_of_lt (show 0 < p.1 from hp))
      p.2.1 p.2.2.1 p.2.2.2 ⊤
    exact h.comp (tendsto_add_atTop_nat 1)
  obtain ⟨y, hy⟩ := exists_isApproxGroundState (D := D) (hD := hD) (d := d) L.succ_pos p.1
    p.2.1 p.2.2.1 p.2.2.2 ⊤ hη
  exact ⟨energyFunctional D hD y, fun q hq ↦ cubeEnergy_div_le_energyFunctional (le_of_lt hq)
    hy.repr_eq_zero hy.basisInner_self, hy.energyFunctional_le L.succ_pos⟩

omit [∀ L, LinearOrder (Fin d → Fin L)] in
/-- **On every line of couplings the energy density is differentiable at all points but countably
many.** -/
theorem countable_not_differentiableAt_energyDensity (d : ℕ) (p q : ℝ × ℝ × ℂ × ℂ) :
    {s : ℝ | 0 < p.1 + s * q.1 ∧ ¬DifferentiableAt ℝ (fun s : ℝ ↦ energyDensity D hD d
      (p.1 + s * q.1) (p.2.1 + s * q.2.1) (p.2.2.1 + s * q.2.2.1) (p.2.2.2 + s * q.2.2.2) ⊤)
        s}.Countable := by
  have h := countable_not_differentiableAt_line (concaveOn_energyDensity (D := D) (hD := hD) d) p q
    (isOpen_lt continuous_const (continuous_const.add (continuous_id.mul continuous_const)))
  simpa [Complex.real_smul] using h

/-- **The mean values in infinite volume are the derivatives of the energy density.** Let the
energy density `e` of the theory without truncation have the derivative `e'` at the couplings
`(g², m, β, t)`, `g² > 0`, in the direction `(a, b, u, w)`. Let `y_i` be approximate ground states
of the theories with the spins `2 j_e ≤ M_i` on the open hypercubic lattices of side `L_i`, with
energies per vertex up to `δ_i`. If `L_i → ∞`, `M_i → ∞`, in any way, and `δ_i → 0`, the
combination `a D_i + b N_i + 4 Re(u P_i) + 2 Re(w K_i)` of the mean electric energy, number of
fermions, plaquette and hopping per vertex tends to `e'`. -/
theorem tendsto_energyFunctional (hg : 0 < g2) {q : ℝ × ℝ × ℂ × ℂ} {e' : ℝ}
    (he : HasDerivAt (fun s : ℝ ↦ energyDensity D hD d (g2 + s * q.1) (m + s * q.2.1)
      (β + s * q.2.2.1) (t + s * q.2.2.2) ⊤) e' 0) {I : Type*} {l : Filter I} {L : I → ℕ}
    {M : I → ℕ∞} (hL : Tendsto L l atTop) (hM : Tendsto M l (𝓝 ⊤)) {δ : I → ℝ}
    (hδ : Tendsto δ l (𝓝 0)) {y : ∀ i, CubeState d (L i)}
    (hy : ∀ᶠ i in l, IsApproxGroundState D hD g2 m β t (M i) (δ i) (y i)) :
    Tendsto (fun i ↦ energyFunctional D hD (y i) q) l (𝓝 e') := by
  have hline : ∀ s : ℝ, ((g2, m, β, t) : ℝ × ℝ × ℂ × ℂ) + s • q =
      (g2 + s * q.1, m + s * q.2.1, β + s * q.2.2.1, t + s * q.2.2.2) := fun s ↦ by
    simp [Prod.ext_iff, Complex.real_smul]
  have hT : {s : ℝ | 0 < g2 + s * q.1} ∈ 𝓝 0 :=
    (isOpen_lt continuous_const (continuous_const.add
      (continuous_id.mul continuous_const))).mem_nhds (by simpa using hg)
  refine tendsto_of_energyDensity_line (p := (g2, m, β, t)) (T := {s : ℝ | 0 < g2 + s * q.1})
    (ℰ := fun i p ↦ cubeEnergy D hD d p.1 p.2.1 p.2.2.1 p.2.2.2 (L i) (M i) / (L i : ℝ) ^ d)
    (e := fun p ↦ energyDensity D hD d p.1 p.2.1 p.2.2.1 p.2.2.2 ⊤)
    (F := fun i ↦ energyFunctional D hD (y i)) hT (fun s hs ↦ ?_) (by simpa only [hline] using he)
    ?_ ?_ hδ
  · rw [hline]
    exact tendsto_cubeEnergy_joint hs _ _ _ hL hM
  · filter_upwards [hy] with i hi s hs
    rw [hline]
    exact cubeEnergy_div_le_energyFunctional (le_of_lt hs) hi.repr_eq_zero hi.basisInner_self
  · filter_upwards [hL.eventually_gt_atTop 0, hy] with i hi h
    exact h.energyFunctional_le hi

variable {I : Type*} {l : Filter I} {L : I → ℕ} {M : I → ℕ∞} (hL : Tendsto L l atTop)
  (hM : Tendsto M l (𝓝 ⊤)) {δ : I → ℝ} (hδ : Tendsto δ l (𝓝 0)) {y : ∀ i, CubeState d (L i)}

include hL hM hδ

/-- **The mean electric energy** `L^{-d} ⟨Σ_e j_e(j_e + 1)/2⟩` of approximate ground states of the
truncated theories tends to the derivative of the energy density of the theory without truncation in
`g²`. -/
theorem tendsto_electricDensity (hg : 0 < g2) {e' : ℝ}
    (he : HasDerivAt (fun s : ℝ ↦ energyDensity D hD d s m β t ⊤) e' g2)
    (hy : ∀ᶠ i in l, IsApproxGroundState D hD g2 m β t (M i) (δ i) (y i)) :
    Tendsto (fun i ↦ electricDensity (y i)) l (𝓝 e') := by
  have h := tendsto_energyFunctional (q := (1, 0, 0, 0)) hg
    (by simpa using HasDerivAt.comp_const_add g2 0 (by simpa using he)) hL hM hδ hy
  simpa [energyFunctional] using h

/-- **The mean number of fermions** per vertex of approximate ground states of the truncated
theories tends to the derivative of the energy density of the theory without truncation in the
mass. -/
theorem tendsto_numberDensity (hg : 0 < g2) {e' : ℝ}
    (he : HasDerivAt (fun s : ℝ ↦ energyDensity D hD d g2 s β t ⊤) e' m)
    (hy : ∀ᶠ i in l, IsApproxGroundState D hD g2 m β t (M i) (δ i) (y i)) :
    Tendsto (fun i ↦ numberDensity (y i)) l (𝓝 e') := by
  have h := tendsto_energyFunctional (q := (0, 1, 0, 0)) hg
    (by simpa using HasDerivAt.comp_const_add m 0 (by simpa using he)) hL hM hδ hy
  simpa [energyFunctional] using h

/-- **The mean plaquette of truncated `SU(2)` lattice gauge theory with fermions converges in
infinite volume**: `L^{-d} Re Σ_p ⟨tr W_p⟩/2` in approximate ground states of the truncated theories
tends to `e'/4`, `e'` the derivative of the energy density of the theory without truncation in the
real coupling `b` of the magnetic term `b Σ_p (tr W_p + h.c.)`. -/
theorem tendsto_plaquetteDensity (hg : 0 < g2) {b e' : ℝ}
    (he : HasDerivAt (fun s : ℝ ↦ energyDensity D hD d g2 m s t ⊤) e' b)
    (hy : ∀ᶠ i in l, IsApproxGroundState D hD g2 m b t (M i) (δ i) (y i)) :
    Tendsto (fun i ↦ (plaquetteDensity D hD (y i)).re) l (𝓝 (e' / 4)) := by
  have h0 : HasDerivAt (fun s : ℝ ↦ energyDensity D hD d g2 m ((b + s : ℝ) : ℂ) t ⊤) e' 0 :=
    HasDerivAt.comp_const_add b 0 (by rwa [add_zero])
  have h := (tendsto_energyFunctional (q := (0, 0, 1, 0)) hg (by simpa using h0) hL hM hδ
    hy).div_const 4
  simpa [energyFunctional] using h

/-- **The mean hopping** `L^{-d} Re Σ_e ⟨ψ†_{src e} U_e ψ_{dst e}⟩` of approximate ground states of
the truncated theories tends to `e'/2`, `e'` the derivative of the energy density of the theory
without truncation in the real amplitude `b` of the hopping terms. -/
theorem tendsto_hoppingDensity (hg : 0 < g2) {b e' : ℝ}
    (he : HasDerivAt (fun s : ℝ ↦ energyDensity D hD d g2 m β s ⊤) e' b)
    (hy : ∀ᶠ i in l, IsApproxGroundState D hD g2 m β b (M i) (δ i) (y i)) :
    Tendsto (fun i ↦ (hoppingDensity D hD (y i)).re) l (𝓝 (e' / 2)) := by
  have h0 : HasDerivAt (fun s : ℝ ↦ energyDensity D hD d g2 m β ((b + s : ℝ) : ℂ) ⊤) e' 0 :=
    HasDerivAt.comp_const_add b 0 (by rwa [add_zero])
  have h := (tendsto_energyFunctional (q := (0, 0, 0, 1)) hg (by simpa using h0) hL hM hδ
    hy).div_const 2
  simpa [energyFunctional] using h

omit hL hM hδ

/-! ### The pure gauge theory as a function of `g` -/

variable (D hD d) in
/-- **The ground state energy density of pure `SU(2)` lattice gauge theory**
`(g²/2) Σ_e j_e(j_e + 1) - (c/g²) Σ_p (tr W_p + h.c.)` in infinite volume, without truncation. The
fermions of the general theory decouple, with zero mass and zero hopping. -/
def pureEnergyDensity (c g : ℝ) : ℝ :=
  energyDensity D hD d (g ^ 2) 0 ((-(c / g ^ 2) : ℝ) : ℂ) 0 ⊤

omit [∀ L, LinearOrder (Fin d → Fin L)] in
/-- The energy per vertex of a state in the pure gauge theory. -/
theorem energyFunctional_pure {L : ℕ} [LinearOrder (Fin d → Fin L)] (y : CubeState d L) (c g : ℝ) :
    energyFunctional D hD y (g ^ 2, 0, ((-(c / g ^ 2) : ℝ) : ℂ), 0) =
      g ^ 2 * electricDensity y - 4 * c * (plaquetteDensity D hD y).re / g ^ 2 := by
  change g ^ 2 * _ + 0 * _ + 4 * (((-(c / g ^ 2) : ℝ) : ℂ) * _).re + 2 * (0 * _ : ℂ).re = _
  rw [Complex.re_ofReal_mul, zero_mul, zero_mul, Complex.zero_re]
  ring

omit [∀ L, LinearOrder (Fin d → Fin L)] in
/-- **The energy density of the pure gauge theory is differentiable at all couplings `g > 0` but
countably many.** -/
theorem countable_not_differentiableAt_pureEnergyDensity (d : ℕ) (c : ℝ) :
    {g : ℝ | 0 < g ∧ ¬DifferentiableAt ℝ (pureEnergyDensity D hD d c) g}.Countable := by
  let _ : ∀ L, LinearOrder (Fin d → Fin L) := fun L ↦
    LinearOrder.lift' (toLex : (Fin d → Fin L) → _) toLex.injective
  refine LGT.countable_not_differentiableAt_energyDensity (l := atTop)
    (ℰ := fun (L : ℕ) g ↦ cubeEnergy D hD d (g ^ 2) 0 ((-(c / g ^ 2) : ℝ) : ℂ) 0 (L + 1) ⊤ /
      ((L + 1 : ℕ) : ℝ) ^ d) (fun g _ ↦ ?_) fun L g _ η hη ↦ ?_
  · have h := tendsto_cubeEnergy (D := D) (hD := hD) (d := d) (sq_nonneg g) 0
      ((-(c / g ^ 2) : ℝ) : ℂ) 0 ⊤
    exact h.comp (tendsto_add_atTop_nat 1)
  · obtain ⟨y, hy⟩ := exists_isApproxGroundState (D := D) (hD := hD) (d := d) L.succ_pos (g ^ 2) 0
      ((-(c / g ^ 2) : ℝ) : ℂ) 0 ⊤ hη
    refine ⟨electricDensity y, 4 * c * (plaquetteDensity D hD y).re, fun s _ ↦ ?_, ?_⟩
    · rw [← energyFunctional_pure]
      exact cubeEnergy_div_le_energyFunctional (sq_nonneg s) hy.repr_eq_zero hy.basisInner_self
    · rw [← energyFunctional_pure]
      exact hy.energyFunctional_le L.succ_pos

include hL hM hδ

/-- **The mean plaquette and the mean electric energy of truncated pure `SU(2)` lattice gauge theory
in infinite volume.** Let the energy density `e` of the theory without truncation have the
derivative `e'` at `g > 0`, and let `y_i` be approximate ground states of
`(g²/2) Σ_e j_e(j_e + 1) - (c/g²) Σ_p (tr W_p + h.c.)` with the spins `2 j_e ≤ M_i` on the open
hypercubic lattices of side `L_i`, with energies per vertex up to `δ_i → 0`. If `L_i → ∞` and
`M_i → ∞`, in any way, the mean electric energy per vertex in units of `g²` tends to
`(2 e + g e')/(4 g²)`, and the mean plaquette per vertex to `g² (g e' - 2 e)/(16 c)`. -/
theorem tendsto_electricDensity_plaquetteDensity {g c : ℝ} (hg : 0 < g) (hc : c ≠ 0) {e' : ℝ}
    (he : HasDerivAt (pureEnergyDensity D hD d c) e' g)
    (hy : ∀ᶠ i in l, IsApproxGroundState D hD (g ^ 2) 0 ((-(c / g ^ 2) : ℝ) : ℂ) 0 (M i) (δ i)
      (y i)) :
    Tendsto (fun i ↦ electricDensity (y i)) l
        (𝓝 ((2 * pureEnergyDensity D hD d c g + g * e') / (4 * g ^ 2))) ∧
      Tendsto (fun i ↦ (plaquetteDensity D hD (y i)).re) l
        (𝓝 (g ^ 2 * (g * e' - 2 * pureEnergyDensity D hD d c g) / (16 * c))) := by
  have h := tendsto_of_energyDensity (l := l) (ℰ := fun i s ↦ cubeEnergy D hD d (s ^ 2) 0
    ((-(c / s ^ 2) : ℝ) : ℂ) 0 (L i) (M i) / (L i : ℝ) ^ d) (e := pureEnergyDensity D hD d c)
    (D := fun i ↦ electricDensity (y i))
    (Q := fun i ↦ 4 * c * (plaquetteDensity D hD (y i)).re) hg
    (fun s hs ↦ tendsto_cubeEnergy_joint (pow_pos hs 2) _ _ _ hL hM) he ?_ ?_ hδ
  · refine ⟨h.1, ?_⟩
    have h1 := h.2.div_const (4 * c)
    convert h1 using 2
    · field_simp
    · field_simp
      ring
  · filter_upwards [hy] with i hi s _
    rw [← energyFunctional_pure]
    exact cubeEnergy_div_le_energyFunctional (sq_nonneg s) hi.repr_eq_zero hi.basisInner_self
  · filter_upwards [hL.eventually_gt_atTop 0, hy] with i hi h
    rw [← energyFunctional_pure]
    exact h.energyFunctional_le hi

end Limit

end Untruncated

end SU2Lattice

end LGT
