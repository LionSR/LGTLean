/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU2Lattice.EnergyDensity
import LGTLean.Reduction.HypercubicGauge
import Mathlib.Topology.Instances.ENat

/-!
# `SU(2)` lattice gauge theory with fermions: the energy density in infinite volume

On the hypercubic lattice `{0, …, L - 1}^d` with open boundary conditions let

`H = (g²/2) Σ_e j_e(j_e + 1) + m Σ_v n_v + Σ_p (β tr W_p + h.c.) + Σ_e (t ψ† U_e ψ + h.c.)`

be the Kogut–Susskind Hamiltonian of `SU(2)` with two-colour fermions and uniform couplings, the
sum over the squares `p`, and let `E(L, M)` be its ground state energy on the states with the spins
`2 j_e ≤ M` on every link, `M = ∞` for the theory without truncation, which has an
infinite-dimensional space on every link. In any dimension `d` and for all real `m` and complex `β`
and `t`:

* `E(L, M)/L^d` converges for `L → ∞` to a number `e(M)`, and for every `L ≥ 1`

  `e(M) ≤ E(L, M)/L^d ≤ e(M) + (4 |β| d (d - 1) + 8 |t| d)/L`

  (`LGT.SU2Lattice.Untruncated.tendsto_cubeEnergy`,
  `LGT.SU2Lattice.Untruncated.energyDensity_le`, `LGT.SU2Lattice.Untruncated.cubeEnergy_div_le`),
  an error that depends neither on the truncation nor on `g²` and `m`;
* `E(L, M)/L^d ≤ e(∞) + (4 |β| d (d - 1) + 8 |t| d)/L + d ε` as soon as
  `M ≥ √(32 e v/g²) + log(1 + 4 v/ε)`, `v ≥ 16 (d - 1) |β| + 8 |t|`, `v > 0`: **a finite matrix
  gives the energy density of the theory without truncation in infinite volume**, with an explicit
  error (`LGT.SU2Lattice.Untruncated.register_le_energyDensity`), and `e(∞) ≤ e(M) ≤ e(∞) + d ε`
  (`LGT.SU2Lattice.Untruncated.energyDensity_anti`,
  `LGT.SU2Lattice.Untruncated.energyDensity_natCast_le`);
* `E(L_i, M_i)/L_i^d → e(∞)` if `L_i → ∞` and `M_i → ∞`, in any way
  (`LGT.SU2Lattice.Untruncated.tendsto_cubeEnergy_joint`).

For `t = 0` and `m = 0` the Hamiltonian acts on the links alone, the fermions decouple, and the
statements are those for the pure gauge theory; there is no separate formal statement on a state
space without fermions.

*The fermions.* The hopping terms contain Jordan–Wigner strings along a linear order of the
vertices. The energies do not depend on this order
(`LGT.SU2Lattice.Untruncated.groundEnergy_eq_of_order`), and all statements hold for an arbitrary
order for every `L`.

*The argument* is in `LGTLean/Reduction/BlockGauge.lean` and
`LGTLean/Reduction/HypercubicGauge.lean`: a product of ground states of blocks, with `j = 0` on the
links between them, is a trial state in which the terms that act on these links have expectation
value zero, since `U` has no matrix element from `j = 0` to `j = 0`.

The energies are the infima of `Re ⟨y, H y⟩` over all normalized states of finite support, with no
Gauss law imposed: the least energies over all static charges. Nothing is said on the
gauge-invariant sector alone or on a continuum limit.

Source of the model: Zohar and Burrello, arXiv:1409.3085v2, lines 460–573. That the energy density
has an infinite volume limit is a standard property of lattice systems with interactions of finite
range; the bounds are the library's own.

## Main definitions

* `LGT.SU2Lattice.Untruncated.cubeEnergy` — the ground state energy on the hypercubic lattice.
* `LGT.SU2Lattice.Untruncated.energyDensity` — that of infinite volume, per vertex.

## Main results

* `LGT.SU2Lattice.Untruncated.isUniformTheory` — the theory is the same at every link and vertex.
* `LGT.SU2Lattice.Untruncated.groundEnergy_eq_of_order` — the order of the vertices is immaterial.
* `LGT.SU2Lattice.Untruncated.tendsto_cubeEnergy`,
  `LGT.SU2Lattice.Untruncated.energyDensity_le`,
  `LGT.SU2Lattice.Untruncated.cubeEnergy_div_le` — **the energy density in infinite volume and the
  error of a finite lattice**.
* `LGT.SU2Lattice.Untruncated.register_le_energyDensity`,
  `LGT.SU2Lattice.Untruncated.tendsto_cubeEnergy_joint` — **the energy density from finite
  matrices**.
-/

open ManyBody Matrix Filter Topology
open scoped TensorProduct

noncomputable section

namespace LGT

namespace SU2Lattice

namespace Untruncated

open SU2Irreps FluxTail
open SU2Fermion (siteBasis siteOccupation)

variable {G : Type*} [Group G] {D : G →* Matrix (Fin 2) (Fin 2) ℂ} {hD : ∀ g, (D g).det = 1}

/-! ### The theory is the same at every link and vertex -/

/-- The parity `(-1)^n` of a basis state of a vertex. -/
def siteSign : Unit ⊕ Fin 2 ⊕ Unit → ℂ :=
  Sum.elim (fun _ ↦ 1) (Sum.elim (fun _ ↦ -1) fun _ ↦ 1)

/-- The link variable has no matrix element from the trivial representation to itself. -/
theorem repr_U_zero (i j : Fin 2) :
    linkBasis.repr ((normCoupling D hD).U i j (linkBasis ⟨0, 0, 0⟩)) ⟨0, 0, 0⟩ = 0 := by
  change (blockBasis 0).repr ((normCoupling D hD).U i j (linkBasis ⟨0, 0, 0⟩) 0) (0, 0) = 0
  rw [linkBasis_apply, RepBasis.Coupling.U, RepBasis.blockOp_single_apply, normCoupling_φ_zero_zero]
  simp

/-- **`SU(2)` lattice gauge theory with fermions is uniform**, on every finite lattice. -/
theorem isUniformTheory {V E : Type*} [DecidableEq V] [DecidableEq E] [Finite V] [Finite E]
    (Λ : Lattice V E) :
    (RepBasis.system D (normCoupling D hD) Λ).IsUniformTheory (configBasis V E)
      (normCoupling D hD).gaugeLink (FermionFock.matter D)
      (fun a z ↦ linkBasis.repr (a (linkBasis z))) (fun a y ↦ siteBasis.repr (a (siteBasis y)))
      FermionFock.parity siteSign ⟨0, 0, 0⟩ where
  toIsUniform := GaugeSystem.isUniform_tensor Λ _ _ siteBasis linkBasis
  string_basis y := by rw [SU2Fermion.parity_siteBasis, map_smul, siteBasis.repr_self,
    Finsupp.smul_single, smul_eq_mul, mul_one, siteSign]
  sign_mul_self y := by rcases y with _ | i | _ <;> simp [siteSign]
  isUnitary := isUnitary D hD Λ
  isJWString := FermionFock.isJWString_parity D
  exists_linkEmb := exists_linkEmb_eq_indexUnit
  indexUnit_mul_U e i j :=
    (GaugeSystem.isUniform_tensor Λ (normCoupling D hD).gaugeLink (FermionFock.matter D) siteBasis
      linkBasis).indexUnit_mul_linkEmb_mul
      (repr_U_zero (hD := hD) i j) e

/-- The Hamiltonian, with the sum over the magnetic and hopping terms. -/
theorem hermitianHamiltonian_eq_add_sum {V E P : Type*} [DecidableEq V] [DecidableEq E]
    [LinearOrder V] [Fintype V] [Fintype E] [Fintype P] {Λ : Lattice V E}
    {plaq : P → Σ x : V, Λ.Path x x} {β : P → ℂ} {g2 : ℝ} {m : V → ℝ} {t : E → ℂ} :
    hermitianHamiltonian D hD Λ plaq β g2 m t = diagOp (configBasis V E) (diagEnergy g2 m) +
      ∑ k, (RepBasis.system D (normCoupling D hD) Λ).interactionOp (fun _ ↦ FermionFock.parity)
        plaq β t k := by
  obtain rfl : ‹DecidableEq V› = LinearOrder.toDecidableEq := Subsingleton.elim _ _
  rw [hermitianHamiltonian_eq_add, interactionTerm, GaugeSystem.sum_interactionOp]

/-- The ground state energy, with the sum over the magnetic and hopping terms. -/
theorem groundEnergy_eq_groundEnergyOn {V E P : Type*} [DecidableEq V] [DecidableEq E]
    [LinearOrder V] [Fintype V] [Fintype E] [Fintype P] {Λ : Lattice V E}
    {plaq : P → Σ x : V, Λ.Path x x} {β : P → ℂ} {g2 : ℝ} {m : V → ℝ} {t : E → ℂ}
    (T : Set ((V → Unit ⊕ Fin 2 ⊕ Unit) × (E → Σ K : ℕ, Fin (K + 1) × Fin (K + 1)))) :
    groundEnergy D hD Λ plaq β g2 m t T =
      groundEnergyOn (configBasis V E) (diagOp (configBasis V E) (diagEnergy g2 m) +
        ∑ k, (RepBasis.system D (normCoupling D hD) Λ).interactionOp (fun _ ↦ FermionFock.parity)
          plaq β t k) T := by
  rw [groundEnergy, hermitianHamiltonian_eq_add_sum]

/-! ### The energies on the hypercubic lattices -/

variable {d L : ℕ} {g2 m : ℝ} {β t : ℂ} {M : ℕ∞}

/-- **The configurations with the spins `2 j_e ≤ M` on every link**; no restriction for `M = ∞`. -/
def spinCutoff (V E : Type*) (M : ℕ∞) :
    Set ((V → Unit ⊕ Fin 2 ⊕ Unit) × (E → Σ K : ℕ, Fin (K + 1) × Fin (K + 1))) :=
  {x | ∀ e, ((x.2 e).1 : ℕ∞) ≤ M}

theorem spinCutoff_top (V E : Type*) : spinCutoff V E ⊤ = Set.univ :=
  Set.eq_univ_of_forall fun _ _ ↦ le_top

theorem spinCutoff_natCast (V E : Type*) (M : ℕ) :
    spinCutoff V E M = {x | ∀ e, (x.2 e).1 ≤ M} := by
  simp [spinCutoff]

variable (D hD d g2 m β t) in
/-- **The ground state energy of `SU(2)` lattice gauge theory with fermions on the open hypercubic
lattice** of side `L`, with uniform couplings: of the Hamiltonian
`(g²/2) Σ_e j_e(j_e + 1) + m Σ_v n_v + Σ_p (β tr W_p + h.c.) + Σ_e (t ψ† U_e ψ + h.c.)`
on the states with the spins `2 j_e ≤ M`, over all static charges. It does not depend on the order
of the vertices (`LGT.SU2Lattice.Untruncated.cubeEnergy_eq_of_order`). -/
def cubeEnergy (L : ℕ) [LinearOrder (Fin d → Fin L)] (M : ℕ∞) : ℝ :=
  groundEnergy D hD (hypercubicOpen L d) hypercubicOpenSquare (fun _ ↦ β) g2 (fun _ ↦ m)
    (fun _ ↦ t) (spinCutoff _ _ M)

/-- **The energy does not depend on the order of the vertices** in the Jordan–Wigner strings, on
every finite lattice and for all couplings. -/
theorem groundEnergy_eq_of_order {V E P : Type*} [DecidableEq V] [DecidableEq E] [Fintype V]
    [Fintype E] [Fintype P] {Λ : Lattice V E} {plaq : P → Σ x : V, Λ.Path x x} {β : P → ℂ} {g2 : ℝ}
    {m : V → ℝ} {t : E → ℂ} (o o' : LinearOrder V)
    (T : Set ((V → Unit ⊕ Fin 2 ⊕ Unit) × (E → Σ K : ℕ, Fin (K + 1) × Fin (K + 1)))) :
    @groundEnergy _ _ D hD V E _ Λ o _ _ P _ plaq β g2 m t T =
      @groundEnergy _ _ D hD V E _ Λ o' _ _ P _ plaq β g2 m t T := by
  have h := isUniformTheory (D := D) (hD := hD) Λ
  have h1 := fun o : LinearOrder V ↦ groundEnergy_eq_groundEnergyOn (D := D) (hD := hD) (Λ := Λ)
    (plaq := plaq) (β := β) (g2 := g2) (m := m) (t := t) T
  exact (h1 o).trans ((GaugeSystem.groundEnergyOn_interactionOp_eq_of_order h.toIsUniform
    h.string_basis h.sign_mul_self h.isJWString o o' (diagEnergy g2 m) T).trans (h1 o').symm)

theorem cubeEnergy_eq_of_order (o o' : LinearOrder (Fin d → Fin L)) :
    @cubeEnergy _ _ D hD d g2 m β t L o M = @cubeEnergy _ _ D hD d g2 m β t L o' M :=
  groundEnergy_eq_of_order o o' _

variable (D hD d g2 m β t) in
/-- **The ground state energy density of `SU(2)` lattice gauge theory with fermions in infinite
volume**, the energy per vertex, with the spins `2 j_e ≤ M`; `M = ∞` is the theory without
truncation. The order of the vertices in the definition, the lexicographic one, is immaterial
(`LGT.SU2Lattice.Untruncated.tendsto_cubeEnergy`). -/
def energyDensity (M : ℕ∞) : ℝ :=
  limUnder atTop fun L : ℕ ↦ @cubeEnergy _ _ D hD d g2 m β t L
    (LinearOrder.lift' (toLex : (Fin d → Fin L) → _) toLex.injective) M / (L : ℝ) ^ d

section Order

variable [∀ L, LinearOrder (Fin d → Fin L)]

theorem exists_energyDensity (hg : 0 ≤ g2) (m : ℝ) (β t : ℂ) (M : ℕ∞) :
    ∃ e, Tendsto (fun L : ℕ ↦ cubeEnergy D hD d g2 m β t L M / (L : ℝ) ^ d) atTop (𝓝 e) ∧
      ∀ L : ℕ, 0 < L → e ≤ cubeEnergy D hD d g2 m β t L M / (L : ℝ) ^ d ∧
        cubeEnergy D hD d g2 m β t L M / (L : ℝ) ^ d ≤ e +
          (4 * ‖β‖ * (d * (d - 1)) + 8 * ‖t‖ * d) / L := by
  have hw : ∀ y : Unit ⊕ Fin 2 ⊕ Unit, -(2 * |m|) ≤ m * siteOccupation y := fun y ↦ by
    have h : ((siteOccupation y : ℕ) : ℝ) ≤ 2 := by
      rcases y with _ | _ | _ <;> simp [siteOccupation]
    have h' : (0 : ℝ) ≤ (siteOccupation y : ℕ) := Nat.cast_nonneg _
    nlinarith [neg_abs_le m, abs_nonneg m]
  have h := GaugeSystem.exists_tendsto_cubeEnergy (d := d) (β := β) (t := t)
    (S := fun L ↦ RepBasis.system D (normCoupling D hD) (hypercubicOpen L d))
    (b := fun L ↦ configBasis (Fin d → Fin L) (HypercubicOpenLink L d))
    (fun L ↦ isUniformTheory (hypercubicOpen L d))
    (φ := fun z ↦ g2 / 2 * ((z.1 : ℝ) / 2 * ((z.1 : ℝ) / 2 + 1)))
    (w := fun y ↦ m * siteOccupation y) (fun z ↦ by positivity) hw (y₀ := siteEmpty)
    (Z₀ := {z | (z.1 : ℕ∞) ≤ M}) (by simp) (by simp) (by simp [siteEmpty, siteOccupation])
  have h1 : ∀ L, cubeEnergy D hD d g2 m β t L M = GaugeSystem.cubeEnergy
      (fun L ↦ RepBasis.system D (normCoupling D hD) (hypercubicOpen L d))
      (fun L ↦ configBasis (Fin d → Fin L) (HypercubicOpenLink L d)) FermionFock.parity
      (fun z ↦ g2 / 2 * ((z.1 : ℝ) / 2 * ((z.1 : ℝ) / 2 + 1))) (fun y ↦ m * siteOccupation y) β t
      {z | (z.1 : ℕ∞) ≤ M} L := fun L ↦ by
    have h2 : diagEnergy g2 (fun _ ↦ m) = GaugeSystem.uniformDiag
        (V := Fin d → Fin L) (E := HypercubicOpenLink L d)
        (fun z : LinkLabel ↦ g2 / 2 * ((z.1 : ℝ) / 2 * ((z.1 : ℝ) / 2 + 1)))
        fun y ↦ m * siteOccupation y := funext fun x ↦ diagEnergy_eq g2 _ x
    rw [cubeEnergy, groundEnergy_eq_groundEnergyOn, h2]
    rfl
  simp only [h1]
  convert h using 8
  norm_num

/-- **The energy density converges in infinite volume**, for all couplings, in any dimension, with
or without a truncation of the spins and for any order of the vertices. -/
theorem tendsto_cubeEnergy (hg : 0 ≤ g2) (m : ℝ) (β t : ℂ) (M : ℕ∞) :
    Tendsto (fun L : ℕ ↦ cubeEnergy D hD d g2 m β t L M / (L : ℝ) ^ d) atTop
      (𝓝 (energyDensity D hD d g2 m β t M)) := by
  have h : ∀ L, cubeEnergy D hD d g2 m β t L M = @cubeEnergy _ _ D hD d g2 m β t L
      (LinearOrder.lift' (toLex : (Fin d → Fin L) → _) toLex.injective) M := fun L ↦
    cubeEnergy_eq_of_order _ _
  simp only [h]
  let _ : ∀ L, LinearOrder (Fin d → Fin L) := fun L ↦
    LinearOrder.lift' (toLex : (Fin d → Fin L) → _) toLex.injective
  exact tendsto_nhds_limUnder ((exists_energyDensity hg m β t M).imp fun _ h ↦ h.1)

/-- **A finite lattice gives an upper bound** of the energy density. -/
theorem energyDensity_le (hg : 0 ≤ g2) {L : ℕ} (hL : 0 < L) :
    energyDensity D hD d g2 m β t M ≤ cubeEnergy D hD d g2 m β t L M / (L : ℝ) ^ d := by
  obtain ⟨e, h1, h2⟩ := exists_energyDensity (D := D) (hD := hD) (d := d) hg m β t M
  rw [tendsto_nhds_unique (tendsto_cubeEnergy hg m β t M) h1]
  exact (h2 L hL).1

/-- **The error of a finite lattice** is at most `(4 |β| d (d - 1) + 8 |t| d)/L`, for every
truncation of the spins. -/
theorem cubeEnergy_div_le (hg : 0 ≤ g2) {L : ℕ} (hL : 0 < L) :
    cubeEnergy D hD d g2 m β t L M / (L : ℝ) ^ d ≤ energyDensity D hD d g2 m β t M +
      (4 * ‖β‖ * (d * (d - 1)) + 8 * ‖t‖ * d) / L := by
  obtain ⟨e, h1, h2⟩ := exists_energyDensity (D := D) (hD := hD) (d := d) hg m β t M
  rw [tendsto_nhds_unique (tendsto_cubeEnergy hg m β t M) h1]
  exact (h2 L hL).2

/-! ### The truncation of the spins -/

omit [∀ L, LinearOrder (Fin d → Fin L)] in
/-- A larger register lowers the energy. -/
theorem cubeEnergy_anti [LinearOrder (Fin d → Fin L)] (hg : 0 ≤ g2) {M M' : ℕ∞} (hM : M ≤ M') :
    cubeEnergy D hD d g2 m β t L M' ≤ cubeEnergy D hD d g2 m β t L M := by
  have hb := isL2Bounded_interactionTerm (D := D) (hD := hD) (Λ := hypercubicOpen L d)
    (hypercubicOpenSquare (L := L) (d := d)) (fun _ ↦ β) fun _ ↦ t
  rw [cubeEnergy, cubeEnergy, groundEnergy, groundEnergy, hermitianHamiltonian_eq_add,
    groundEnergyOn_eq hb, groundEnergyOn_eq hb]
  exact groundEnergy_anti (neg_le_diagEnergy hg) _
    ⟨(fun _ ↦ siteEmpty, fun _ ↦ ⟨0, 0, 0⟩), fun _ ↦ by simp⟩ fun x hx e ↦ (hx e).trans hM

omit [∀ L, LinearOrder (Fin d → Fin L)] in
/-- A larger register lowers the energy density. -/
theorem energyDensity_anti (hg : 0 ≤ g2) {M M' : ℕ∞} (hM : M ≤ M') :
    energyDensity D hD d g2 m β t M' ≤ energyDensity D hD d g2 m β t M := by
  let _ : ∀ L, LinearOrder (Fin d → Fin L) := fun L ↦
    LinearOrder.lift' (toLex : (Fin d → Fin L) → _) toLex.injective
  exact le_of_tendsto_of_tendsto' (tendsto_cubeEnergy hg m β t M') (tendsto_cubeEnergy hg m β t M)
    fun L ↦ div_le_div_of_nonneg_right (cubeEnergy_anti hg hM) (by positivity)

/-- **The energy density from a finite matrix.** The least energy of the theory with the spins
`2 j_e ≤ M` on the lattice of side `L`, divided by `L^d`, exceeds the energy density of the theory
without truncation in infinite volume by at most `(4 |β| d (d - 1) + 8 |t| d)/L + d ε`, for
`M ≥ √(32 e v/g²) + log(1 + 4 v/ε)`, `v ≥ 16 (d - 1) |β| + 8 |t|`. -/
theorem register_le_energyDensity (hg : 0 < g2) {L : ℕ} (hL : 0 < L) {v : ℝ} (hv0 : 0 < v)
    (hv : 16 * (d - 1) * ‖β‖ + 8 * ‖t‖ ≤ v) {ε : ℝ} (hε : 0 < ε) {M : ℕ}
    (hM : √(32 * Real.exp 1 * v / g2) + Real.log (1 + 4 * v / ε) ≤ M) :
    cubeEnergy D hD d g2 m β t L M / (L : ℝ) ^ d ≤ energyDensity D hD d g2 m β t ⊤ +
      (4 * ‖β‖ * (d * (d - 1)) + 8 * ‖t‖ * d) / L + d * ε := by
  have hL' : (0 : ℝ) < (L : ℝ) ^ d := pow_pos (Nat.cast_pos.2 hL) d
  have h1 := groundEnergy_le_of_register (D := D) (hD := hD) (Λ := hypercubicOpen L d)
    (plaq := hypercubicOpenSquare) (β := fun _ ↦ β) (m := fun _ ↦ m) (t := fun _ ↦ t)
    Lattice.card_links_hypercubicOpenSquare hg hv0 (fun e ↦ ?_) hε hM
  · have h2 := cubeEnergy_div_le (D := D) (hD := hD) (d := d) (m := m) (β := β) (t := t) (M := ⊤)
      hg.le hL
    have h3 : (Fintype.card (HypercubicOpenLink L d) : ℝ) * ε ≤ d * ε * (L : ℝ) ^ d := by
      calc _ ≤ d * (L : ℝ) ^ d * ε :=
            mul_le_mul_of_nonneg_right (card_hypercubicOpenLink_le L d) hε.le
        _ = _ := by ring
    rw [div_le_iff₀ hL'] at h2 ⊢
    rw [cubeEnergy, spinCutoff_top] at h2
    rw [cubeEnergy, spinCutoff_natCast]
    linarith
  · refine le_trans ?_ hv
    have hd : 1 ≤ d := (Nat.zero_le _).trans_lt e.1.2.2
    have h2 : (Finset.univ.filter fun p : HypercubicOpenSquare L d ↦
        e ∈ (hypercubicOpenSquare p).2.links).card ≤ 4 * (d - 1) :=
      le_trans (Finset.card_le_card_of_injOn Subtype.val (fun p hp ↦ Finset.mem_filter.2
        ⟨Finset.mem_univ _, (Finset.mem_filter.1 hp).2⟩) Subtype.val_injective.injOn)
        (card_filter_mem_links_hypercubicOpenPlaquette_le e)
    have h3 : ((Finset.univ.filter fun p : HypercubicOpenSquare L d ↦
        e ∈ (hypercubicOpenSquare p).2.links).card : ℝ) ≤ 4 * (d - 1) := by
      have h4 : (((4 * (d - 1) : ℕ)) : ℝ) = 4 * (d - 1) := by
        rw [Nat.cast_mul, Nat.cast_sub hd, Nat.cast_one, Nat.cast_ofNat]
      rw [← h4]
      exact_mod_cast h2
    rw [Finset.sum_const, nsmul_eq_mul]
    nlinarith [mul_le_mul_of_nonneg_right h3 (norm_nonneg β), norm_nonneg t]

omit [∀ L, LinearOrder (Fin d → Fin L)] in
/-- **The energy density of the truncated theory** in infinite volume exceeds that of the theory
without truncation by at most `d ε`, for `M ≥ √(32 e v/g²) + log(1 + 4 v/ε)`,
`v ≥ 16 (d - 1) |β| + 8 |t|`. -/
theorem energyDensity_natCast_le (hg : 0 < g2) {v : ℝ} (hv0 : 0 < v)
    (hv : 16 * (d - 1) * ‖β‖ + 8 * ‖t‖ ≤ v) {ε : ℝ} (hε : 0 < ε) {M : ℕ}
    (hM : √(32 * Real.exp 1 * v / g2) + Real.log (1 + 4 * v / ε) ≤ M) :
    energyDensity D hD d g2 m β t M ≤ energyDensity D hD d g2 m β t ⊤ + d * ε := by
  let _ : ∀ L, LinearOrder (Fin d → Fin L) := fun L ↦
    LinearOrder.lift' (toLex : (Fin d → Fin L) → _) toLex.injective
  have h1 : Tendsto (fun L : ℕ ↦ energyDensity D hD d g2 m β t ⊤ +
      (4 * ‖β‖ * (d * (d - 1)) + 8 * ‖t‖ * d) / L + d * ε) atTop
        (𝓝 (energyDensity D hD d g2 m β t ⊤ + 0 + d * ε)) :=
    ((tendsto_const_div_atTop_nhds_zero_nat _).const_add _).add_const _
  rw [add_zero] at h1
  refine le_of_tendsto_of_tendsto (tendsto_cubeEnergy hg.le m β t M) h1 ?_
  filter_upwards [eventually_gt_atTop 0] with L hL
  exact register_le_energyDensity hg hL hv0 hv hε hM

/-- **The joint limit of infinite volume and of no truncation.** If the sides `L_i` of the lattices
and the largest spins `2 j ≤ M_i` tend to infinity, in any way, the ground state energies per vertex
tend to the energy density of the theory without truncation. The case `M_i = ∞` is allowed. -/
theorem tendsto_cubeEnergy_joint (hg : 0 < g2) (m : ℝ) (β t : ℂ) {I : Type*} {l : Filter I}
    {L : I → ℕ} {M : I → ℕ∞} (hL : Tendsto L l atTop) (hM : Tendsto M l (𝓝 ⊤)) :
    Tendsto (fun i ↦ cubeEnergy D hD d g2 m β t (L i) (M i) / (L i : ℝ) ^ d) l
      (𝓝 (energyDensity D hD d g2 m β t ⊤)) := by
  set e := energyDensity D hD d g2 m β t ⊤ with he
  set C : ℝ := 4 * ‖β‖ * (d * (d - 1)) + 8 * ‖t‖ * d
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
  · filter_upwards [hL.eventually_gt_atTop 0] with i hi
    exact ha.trans_le ((energyDensity_le hg.le hi).trans (div_le_div_of_nonneg_right
      (cubeEnergy_anti hg.le le_top) (by positivity)))
  · set v : ℝ := |16 * (d - 1) * ‖β‖ + 8 * ‖t‖| + 1 with hv
    set ε : ℝ := (a - e) / (2 * (d + 1)) with hε
    have hε0 : 0 < ε := div_pos (sub_pos.2 ha) (by positivity)
    obtain ⟨N, hN⟩ := exists_nat_ge (√(32 * Real.exp 1 * v / g2) + Real.log (1 + 4 * v / ε))
    have h1 : Tendsto (fun i ↦ e + C / (L i : ℝ)) l (𝓝 (e + 0)) :=
      ((tendsto_const_div_atTop_nhds_zero_nat C).comp hL).const_add e
    have h2 : e + 0 < e + (a - e) / 2 := by linarith
    filter_upwards [hL.eventually_gt_atTop 0, (tendsto_order.1 h1).2 _ h2,
      (tendsto_order.1 hM).1 N (ENat.natCast_lt_top N)] with i hi h3 h4
    have h5 := register_le_energyDensity (D := D) (hD := hD) (d := d) (m := m) (β := β) (t := t) hg
      hi (v := v) (by positivity) ((le_abs_self _).trans (by linarith)) hε0 hN
    have h6 : cubeEnergy D hD d g2 m β t (L i) (M i) / (L i : ℝ) ^ d ≤
        cubeEnergy D hD d g2 m β t (L i) N / (L i : ℝ) ^ d :=
      div_le_div_of_nonneg_right (cubeEnergy_anti hg.le h4.le) (by positivity)
    have h7 : d * ε < (a - e) / 2 := by
      rw [hε, ← mul_div_assoc, div_lt_div_iff₀ (by positivity) two_pos]
      nlinarith [sub_pos.2 ha]
    linarith

end Order

end Untruncated

end SU2Lattice

end LGT
