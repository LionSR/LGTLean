/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.MagneticGroundSpace
import LGTLean.Models.PureGauge.QuantumDoubleTorus

/-!
# The spectrum of the magnetic Hamiltonian of a finite group: vortices

For a finite gauge group `G`, a representation `D` of dimension `n` and plaquettes `ℓ_p`, the
magnetic Hamiltonian `H_B = -β Σ_p (W_p + W_p†)` is diagonal in the group-element basis, with
eigenvalue `-2β Σ_p Re χ_D(C_p)` on a configuration whose plaquette holonomies lie in the
conjugacy classes `C_p`. Writing `E₀ = -2βn|P|`, the energy of a configuration is
`E₀ + Σ_p 2β (n - Re χ_D(C_p))`: every plaquette whose holonomy is not trivial carries a magnetic
vortex of energy `2β (n - Re χ_D(C))`, which is zero for `C = 1` and, for a unitary
representation, nonnegative. This is the vortex mass `∝ dim(j) - χ_j(C)` of the source.

The eigenvalues of `H_B` are exactly the energies of the configurations, and so are its
eigenvalues on the gauge-invariant subspace: the eigenvector of the energy of `g` is the sum of
the basis states of the gauge orbit of `g`, which is a multiple of the gauge average of `|g⟩`.
Hence the gap of `H_B` on the gauge-invariant subspace is a combinatorial question about which
configurations of plaquette classes occur. On any lattice, if `Re χ_D(h) ≤ m ≤ n` for every
`h ≠ 1`, every excited plaquette adds at least `2β (n - m)`, so every energy other than `E₀` is
at least `E₀ + 2β (n - m)`.

On the square torus a single vortex need not exist. For an abelian group every link lies on two
plaquettes, once in each direction, so the product of all plaquette holonomies is trivial and a
configuration never has exactly one excited plaquette. Vortices then come in pairs: a single
link carrying `a` excites the two plaquettes on either side of it, with holonomies `a` and
`a⁻¹`. For a unitary representation and an `a` maximizing `Re χ_D` on `G \ {1}`, the gap of
`H_B` on the gauge-invariant subspace of the torus with `L ≥ 2` is therefore exactly
`2 · 2β (n - Re χ_D(a))`, twice the vortex energy. For a nonabelian group a single vortex does
exist: the configuration of a pair `(a, b)` with `a` on the horizontal links of one column and `b`
on the vertical links of one row has exactly one excited plaquette, with holonomy the commutator
`a b a⁻¹ b⁻¹`.

Sources: Zohar and Burrello, arXiv:1409.3085v2, `HB` and `discmag` (lines 586–599) and line 601
(the plaquette in the class `C` has the energy `-χ_j(C)/(2g²)`, to which `H.c.` in `discmag` adds
the complex conjugate; the nontrivial classes are localized magnetic vortices over the ground
state, with mass proportional to `dim(j) - χ_j(C)`). The coupling `β` is `1/(2g²)`, and the vortex
energy `2β (n - Re χ_D(C)) = (dim(j) - Re χ_j(C))/g²`. The full spectrum, the description of the
gauge-invariant eigenvectors, the constraint on the torus and the gap are not stated in the
source; they are proved here. See `docs/paper-gaps/qd_torus_scope.tex`.

## Main definitions

* `LGT.GroupElement.classCharacter` — the character `χ_D(C)` of a conjugacy class.
* `LGT.GroupElement.vortexEnergy` — the energy `2β (n - Re χ_D(h))` of a vortex of holonomy `h`.
* `LGT.GroupElement.orbitState` — the sum of the basis states of a gauge orbit.
* `LGT.QuantumDouble.vortexPair` — the configuration of a single link carrying `a`.

## Main results

* `LGT.GroupElement.magneticEnergy_eq_add_sum_vortexEnergy` — the energy of a configuration is
  `E₀` plus the energies of its vortices.
* `LGT.GroupElement.magneticEnergy_eq_classCharacter` — the energy depends only on the classes
  of the plaquette holonomies, `-2β Σ_p Re χ_D(C_p)`.
* `LGT.GroupElement.hasEigenvalue_magneticHamiltonian_iff` — **the eigenvalues of `H_B` are
  exactly the energies of the configurations.**
* `LGT.GroupElement.physical_inf_eigenspace_magneticHamiltonian_ne_bot_iff` — **so are its
  eigenvalues on the gauge-invariant subspace.**
* `LGT.GroupElement.vortexEnergy_pos` — for a faithful unitary representation and `β > 0`, a
  nontrivial vortex has positive energy.
* `LGT.GroupElement.magneticEnergy_eq_of_single` — a single vortex costs its vortex energy.
* `LGT.GroupElement.card_mul_le_magneticEnergy_add` — every excited plaquette costs at least
  `2β (n - m)`.
* `LGT.GroupElement.le_re_of_physical_inf_eigenspace_ne_bot` — the lower bound
  `2β (n - m)` on the gap of `H_B` on the gauge-invariant subspace, on any lattice.
* `LGT.GroupElement.vortexEnergy_pos_of_map_ne_one`,
  `LGT.GroupElement.card_mul_le_magneticEnergy_add_of_map_ne_one`,
  `LGT.GroupElement.exists_map_ne_one_of_physical_inf_eigenspace_ne_bot` — for a representation
  that is not faithful, the vortices that cost energy are those with holonomy outside its kernel.
* `LGT.QuantumDouble.prod_holonomy_squarePlaquette` — on the torus, the product of the plaquette
  holonomies of an abelian configuration is trivial.
* `LGT.QuantumDouble.card_excited_ne_one` — for an abelian group a configuration on the torus
  never has exactly one excited plaquette.
* `LGT.QuantumDouble.magneticEnergy_vortexPair` — a pair of vortices `a`, `a⁻¹` on the torus.
* `LGT.QuantumDouble.magneticEnergy_windingConfig` — a single vortex in the class of a
  commutator on the torus.
* `LGT.QuantumDouble.physical_gap_of_comm` — **the gap of `H_B` on the gauge-invariant subspace
  of the torus is twice the vortex energy**, for an abelian group.
-/

open scoped TensorProduct
open ManyBody

noncomputable section

namespace LGT

namespace GroupElement

/-! ### Class characters and vortex energies -/

section Vortex

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] (D : G →* Matrix n n ℂ)

/-- The character is a class function. -/
theorem trace_conj (a h : G) : (D (a * h * a⁻¹)).trace = (D h).trace := by
  rw [map_mul, map_mul, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← map_mul, inv_mul_cancel,
    map_one, Matrix.one_mul]

theorem trace_eq_of_isConj {a b : G} (h : IsConj a b) : (D a).trace = (D b).trace := by
  obtain ⟨c, rfl⟩ := isConj_iff.1 h
  exact (trace_conj D c a).symm

/-- The character `χ_D(C)` of a conjugacy class `C`. Source: arXiv:1409.3085v2, `discmag`,
lines 593–599. -/
def classCharacter : ConjClasses G → ℂ :=
  Quotient.lift (fun h ↦ (D h).trace) fun _ _ h ↦ trace_eq_of_isConj D h

@[simp]
theorem classCharacter_mk (h : G) : classCharacter D (ConjClasses.mk h) = (D h).trace :=
  rfl

variable (β : ℝ)

/-- **The energy of a magnetic vortex** of holonomy `h`: `2β (n - Re χ_D(h))`, the energy above
the ground state of one plaquette whose holonomy is `h`. With `β = 1/(2g²)` this is
`(dim(j) - Re χ_j(C))/g²`, the vortex mass of arXiv:1409.3085v2, line 601. -/
def vortexEnergy (h : G) : ℝ :=
  2 * β * (Fintype.card n - (D h).trace.re)

@[simp]
theorem vortexEnergy_one : vortexEnergy D β 1 = 0 := by
  simp [vortexEnergy]

/-- The vortex energy depends only on the conjugacy class of the holonomy. -/
theorem vortexEnergy_conj (a h : G) : vortexEnergy D β (a * h * a⁻¹) = vortexEnergy D β h := by
  rw [vortexEnergy, vortexEnergy, trace_conj]

variable {D β}

/-- The vortex energy is nonnegative, for `β ≥ 0` and a representation whose character has real
part at most its dimension (`LGT.GroupElement.re_trace_le_card` for a unitary one). -/
theorem vortexEnergy_nonneg (hβ : 0 ≤ β) (hle : ∀ h, (D h).trace.re ≤ Fintype.card n) (h : G) :
    0 ≤ vortexEnergy D β h :=
  mul_nonneg (by positivity) (sub_nonneg.2 (hle h))

/-- For a unitary representation, a vortex and its inverse have the same energy. -/
theorem vortexEnergy_inv (hD : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ) (h : G) :
    vortexEnergy D β h⁻¹ = vortexEnergy D β h := by
  rw [vortexEnergy, vortexEnergy, ← star_trace_eq_trace_inv hD, Complex.star_def,
    Complex.conj_re]

/-- A vortex whose holonomy is not trivial costs at least `2β (n - m)`, if `Re χ_D ≤ m` off the
identity. -/
theorem le_vortexEnergy (hβ : 0 ≤ β) {m : ℝ} (hm : ∀ h, h ≠ 1 → (D h).trace.re ≤ m) {h : G}
    (hh : h ≠ 1) : 2 * β * (Fintype.card n - m) ≤ vortexEnergy D β h :=
  mul_le_mul_of_nonneg_left (by linarith [hm h hh]) (by positivity)

/-- For a faithful unitary representation and `β > 0`, a vortex whose holonomy is not trivial
has positive energy. -/
theorem vortexEnergy_pos (hD : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ) (hinj : Function.Injective D)
    (hβ : 0 < β) {h : G} (hh : h ≠ 1) : 0 < vortexEnergy D β h :=
  mul_pos (by positivity) (sub_pos.2 (lt_of_le_of_ne (re_trace_le_card hD h) fun he ↦
    hh (eq_one_of_re_trace_eq_card hD ((injective_iff_trace_eq_card hD).1 hinj) he)))

/-- A vortex whose holonomy lies in the kernel of the representation costs nothing. -/
theorem vortexEnergy_of_map_eq_one {h : G} (hh : D h = 1) : vortexEnergy D β h = 0 := by
  simp [vortexEnergy, hh]

/-- The vortex energy depends only on the image of the holonomy under the representation. -/
theorem vortexEnergy_eq_of_map_eq {h h' : G} (hh : D h = D h') :
    vortexEnergy D β h = vortexEnergy D β h' := by
  rw [vortexEnergy, vortexEnergy, hh]

/-- A vortex whose holonomy lies outside the kernel of the representation costs at least
`2β (n - m)`, if `Re χ_D ≤ m` outside the kernel. -/
theorem le_vortexEnergy_of_map_ne_one (hβ : 0 ≤ β) {m : ℝ}
    (hm : ∀ h, D h ≠ 1 → (D h).trace.re ≤ m) {h : G} (hh : D h ≠ 1) :
    2 * β * (Fintype.card n - m) ≤ vortexEnergy D β h :=
  mul_le_mul_of_nonneg_left (by linarith [hm h hh]) (by positivity)

/-- For a unitary representation and `β > 0`, a vortex has positive energy exactly when its
holonomy lies outside the kernel of the representation; no faithfulness is assumed. -/
theorem vortexEnergy_pos_of_map_ne_one (hD : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ) (hβ : 0 < β)
    {h : G} (hh : D h ≠ 1) : 0 < vortexEnergy D β h :=
  mul_pos (by positivity) (sub_pos.2 (lt_of_le_of_ne (re_trace_le_card hD h) fun he ↦
    hh ((Matrix.re_trace_eq_card_iff_of_mem_unitaryGroup (hD h)).1 he)))

end Vortex

/-! ### The energy of a configuration -/

section Energy

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {V E : Type*}
  {Λ : Lattice V E} {P : Type*} [Fintype P] (plaq : P → Σ x : V, Λ.Path x x)
  (D : G →* Matrix n n ℂ) (β : ℝ)

/-- **The energy of a configuration depends only on the conjugacy classes of its plaquette
holonomies**: it is `-2β Σ_p Re χ_D(C_p)`. Source: arXiv:1409.3085v2, `discmag`, lines
594–601. -/
theorem magneticEnergy_eq_classCharacter (g : E → G) :
    magneticEnergy plaq D β g =
      -(2 * β) * ∑ i, (classCharacter D (ConjClasses.mk ((plaq i).2.holonomy g))).re :=
  rfl

/-- Configurations whose plaquette holonomies are conjugate have the same energy. -/
theorem magneticEnergy_eq_of_isConj {g g' : E → G}
    (h : ∀ i, IsConj ((plaq i).2.holonomy g) ((plaq i).2.holonomy g')) :
    magneticEnergy plaq D β g = magneticEnergy plaq D β g' := by
  simp only [magneticEnergy, trace_eq_of_isConj D (h _)]

/-- **The energy of a configuration is gauge invariant.** -/
theorem magneticEnergy_gaugeAct (k : V → G) (g : E → G) :
    magneticEnergy plaq D β (gaugeAct (Λ := Λ) k g) = magneticEnergy plaq D β g :=
  magneticEnergy_eq_of_isConj plaq D β fun i ↦ by
    rw [holonomy_gaugeAct]
    exact (isConj_iff.2 ⟨_, rfl⟩).symm

/-- **The energy of a configuration is the ground energy `-2βn|P|` plus the energies of its
vortices**, `E(g) = -2βn|P| + Σ_p 2β (n - Re χ_D(hol_p g))`. Source: arXiv:1409.3085v2, line
601. -/
theorem magneticEnergy_eq_add_sum_vortexEnergy (g : E → G) :
    magneticEnergy plaq D β g = -(2 * β * Fintype.card n * Fintype.card P) +
      ∑ i, vortexEnergy D β ((plaq i).2.holonomy g) := by
  simp only [magneticEnergy, vortexEnergy, ← Finset.mul_sum, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-- A flat configuration has the energy `-2βn|P|`. -/
theorem magneticEnergy_of_isFlat {g : E → G} (hg : IsFlat plaq g) :
    magneticEnergy plaq D β g = -(2 * β * Fintype.card n * Fintype.card P) := by
  simp [magneticEnergy_eq_add_sum_vortexEnergy, hg _]

/-- **A single vortex**: a configuration whose plaquettes other than `i` are flat has the energy
`-2βn|P| + 2β (n - Re χ_D(C))` with `C` the class of the holonomy around `i`. Source:
arXiv:1409.3085v2, line 601. -/
theorem magneticEnergy_eq_of_single {g : E → G} (i : P)
    (h : ∀ j, j ≠ i → (plaq j).2.holonomy g = 1) :
    magneticEnergy plaq D β g = -(2 * β * Fintype.card n * Fintype.card P) +
      vortexEnergy D β ((plaq i).2.holonomy g) := by
  rw [magneticEnergy_eq_add_sum_vortexEnergy,
    Fintype.sum_eq_single i fun j hj ↦ by rw [h j hj, vortexEnergy_one]]

variable {plaq D β}

/-- **Every excited plaquette costs at least `2β (n - m)`**, if `Re χ_D ≤ m` off the identity
and `β ≥ 0`: the energy above `-2βn|P|` is at least `2β (n - m)` times the number of plaquettes
whose holonomy is not trivial. -/
theorem card_mul_le_magneticEnergy_add (hβ : 0 ≤ β) {m : ℝ}
    (hm : ∀ h, h ≠ 1 → (D h).trace.re ≤ m) (g : E → G) [DecidablePred fun i ↦
      (plaq i).2.holonomy g ≠ 1] :
    ((Finset.univ.filter fun i ↦ (plaq i).2.holonomy g ≠ 1).card : ℝ) *
        (2 * β * (Fintype.card n - m)) ≤
      magneticEnergy plaq D β g + 2 * β * Fintype.card n * Fintype.card P := by
  rw [magneticEnergy_eq_add_sum_vortexEnergy, neg_add_cancel_comm, Finset.card_filter,
    Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  split_ifs with hi
  · rw [Nat.cast_one, one_mul]
    exact le_vortexEnergy hβ hm hi
  · rw [not_not.1 hi, Nat.cast_zero, zero_mul, vortexEnergy_one]

/-- **Every plaquette whose holonomy lies outside the kernel of the representation costs at least
`2β (n - m)`**, if `Re χ_D ≤ m` outside the kernel and `β ≥ 0`. Plaquettes whose holonomy lies
in the kernel cost nothing. -/
theorem card_mul_le_magneticEnergy_add_of_map_ne_one (hβ : 0 ≤ β) {m : ℝ}
    (hm : ∀ h, D h ≠ 1 → (D h).trace.re ≤ m) (g : E → G) [DecidablePred fun i ↦
      D ((plaq i).2.holonomy g) ≠ 1] :
    ((Finset.univ.filter fun i ↦ D ((plaq i).2.holonomy g) ≠ 1).card : ℝ) *
        (2 * β * (Fintype.card n - m)) ≤
      magneticEnergy plaq D β g + 2 * β * Fintype.card n * Fintype.card P := by
  rw [magneticEnergy_eq_add_sum_vortexEnergy, neg_add_cancel_comm, Finset.card_filter,
    Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  split_ifs with hi
  · rw [Nat.cast_one, one_mul]
    exact le_vortexEnergy_of_map_ne_one hβ hm hi
  · rw [Nat.cast_zero, zero_mul, vortexEnergy_of_map_eq_one (not_not.1 hi)]

/-- A configuration all of whose plaquette holonomies lie in the kernel of the representation has
the energy `-2βn|P|`. -/
theorem magneticEnergy_of_forall_map_eq_one {g : E → G}
    (hg : ∀ i, D ((plaq i).2.holonomy g) = 1) :
    magneticEnergy plaq D β g = -(2 * β * Fintype.card n * Fintype.card P) := by
  simp [magneticEnergy_eq_add_sum_vortexEnergy, vortexEnergy_of_map_eq_one (hg _)]

/-- A configuration that is not flat has an energy at least `-2βn|P| + 2β (n - m)`, if
`Re χ_D ≤ m ≤ n` off the identity and `β ≥ 0`. -/
theorem add_le_magneticEnergy_of_not_isFlat (hβ : 0 ≤ β) {m : ℝ}
    (hm : ∀ h, h ≠ 1 → (D h).trace.re ≤ m) (hmn : m ≤ Fintype.card n) {g : E → G}
    (hg : ¬IsFlat plaq g) :
    -(2 * β * Fintype.card n * Fintype.card P) + 2 * β * (Fintype.card n - m) ≤
      magneticEnergy plaq D β g := by
  classical
  have h := card_mul_le_magneticEnergy_add (plaq := plaq) hβ hm g
  obtain ⟨i, hi⟩ := not_forall.1 hg
  have hc : (1 : ℝ) ≤ (Finset.univ.filter fun i ↦ (plaq i).2.holonomy g ≠ 1).card :=
    Nat.one_le_cast.2 (Finset.card_pos.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩⟩)
  have h0 : 0 ≤ 2 * β * (Fintype.card n - m) := mul_nonneg (by positivity) (sub_nonneg.2 hmn)
  nlinarith

end Energy

/-! ### The spectrum -/

section Spectrum

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {V E : Type*}
  {Λ : Lattice V E} {P : Type*} [Fintype P] (plaq : P → Σ x : V, Λ.Path x x)
  (D : G →* Matrix n n ℂ) (β : ℝ)

variable [DecidableEq V] [DecidableEq E] [Finite V] [Finite E] in
/-- **The eigenvalues of the magnetic Hamiltonian are exactly the energies
`-2β Σ_p Re χ_D(C_p)` of the configurations.** Source: arXiv:1409.3085v2, `HB` and `discmag`,
lines 586–601. -/
theorem hasEigenvalue_magneticHamiltonian_iff (μ : ℂ) :
    Module.End.HasEigenvalue (magneticHamiltonian plaq D β) μ ↔
      ∃ g : E → G, μ = magneticEnergy plaq D β g := by
  refine ⟨exists_eq_magneticEnergy_of_hasEigenvalue plaq D β, ?_⟩
  rintro ⟨g, rfl⟩
  exact Module.End.hasEigenvalue_of_hasEigenvector
    ⟨Module.End.mem_eigenspace_iff.2 (magneticHamiltonian_pureBasis plaq D β (fun _ ↦ (), g)),
      (pureBasis ℂ G V E).ne_zero _⟩

variable [Finite G] [Fintype V] [Fintype E]

variable (Λ) in
/-- **The state of a gauge orbit**: the sum of the basis states of the configurations gauge
equivalent to `g`. It is the gauge average `Σ_k |k · g⟩` divided by the order of the stabilizer
of `g`. -/
def orbitState (g : E → G) : PureState ℂ G V E :=
  (pureBasis ℂ G V E).equivFun.symm fun p ↦
    by classical exact if ∃ k : V → G, gaugeAct (Λ := Λ) k g = p.2 then 1 else 0

theorem repr_orbitState (g : E → G) (p : (V → Unit) × (E → G)) [Decidable
      (∃ k : V → G, gaugeAct (Λ := Λ) k g = p.2)] :
    (pureBasis ℂ G V E).repr (orbitState Λ g) p =
      if ∃ k : V → G, gaugeAct (Λ := Λ) k g = p.2 then 1 else 0 := by
  rw [orbitState, pureBasis_repr_equivFun_symm]
  congr 1

theorem orbitState_ne_zero (g : E → G) : orbitState Λ g ≠ 0 := by
  classical
  intro h
  have h1 := repr_orbitState (Λ := Λ) g (fun _ ↦ (), g)
  rw [h, map_zero, ite_eq_left ⟨1, gaugeAct_one g⟩] at h1
  exact zero_ne_one h1

variable [DecidableEq V] [DecidableEq E]

/-- **The state of a gauge orbit is gauge invariant.** -/
theorem orbitState_mem_physical (g : E → G) :
    orbitState Λ g ∈ (pureSystem (𝕜 := ℂ) D Λ).physical := by
  classical
  rw [GaugeSystem.mem_physical_iff, gauge_invariant_iff]
  intro k p
  have hiff : (∃ k', gaugeAct (Λ := Λ) k' g = gaugeAct (Λ := Λ) k p.2) ↔
      ∃ k', gaugeAct (Λ := Λ) k' g = p.2 := by
    constructor
    · rintro ⟨k', hk'⟩
      refine ⟨k⁻¹ * k', ?_⟩
      rw [← gaugeAct_gaugeAct, hk', gaugeAct_gaugeAct, inv_mul_cancel, gaugeAct_one]
    · rintro ⟨k', hk'⟩
      exact ⟨k * k', by rw [← gaugeAct_gaugeAct, hk']⟩
  rw [repr_orbitState, repr_orbitState]
  by_cases h : ∃ k', gaugeAct (Λ := Λ) k' g = p.2
  · rw [ite_eq_left h, ite_eq_left (hiff.2 h)]
  · rw [ite_eq_right h, ite_eq_right (mt hiff.1 h)]

/-- **The state of a gauge orbit is an eigenvector of the magnetic Hamiltonian**, with the energy
of the orbit as eigenvalue. -/
theorem orbitState_mem_eigenspace (g : E → G) :
    orbitState Λ g ∈
      Module.End.eigenspace (magneticHamiltonian plaq D β) (magneticEnergy plaq D β g : ℂ) := by
  classical
  rw [mem_eigenspace_magneticHamiltonian_iff]
  intro p hp
  rw [repr_orbitState] at hp
  by_cases h : ∃ k, gaugeAct (Λ := Λ) k g = p.2
  · obtain ⟨k, hk⟩ := h
    rw [← hk, magneticEnergy_gaugeAct]
  · exact absurd (ite_eq_right h) hp

/-- **The eigenvalues of the magnetic Hamiltonian on the gauge-invariant subspace are exactly the
energies of the configurations**: the eigenvector of the energy of `g` is the state of its gauge
orbit (`LGT.GroupElement.orbitState`). Source: arXiv:1409.3085v2, lines 594–601. -/
theorem physical_inf_eigenspace_magneticHamiltonian_ne_bot_iff (μ : ℂ) :
    (pureSystem (𝕜 := ℂ) D Λ).physical ⊓ Module.End.eigenspace (magneticHamiltonian plaq D β) μ ≠
        ⊥ ↔ ∃ g : E → G, μ = magneticEnergy plaq D β g := by
  constructor
  · intro h
    obtain ⟨ψ, hψ, hne⟩ := (Submodule.ne_bot_iff _).1 h
    exact exists_eq_magneticEnergy_of_hasEigenvalue plaq D β
      (Module.End.hasEigenvalue_of_hasEigenvector ⟨hψ.2, hne⟩)
  · rintro ⟨g, rfl⟩
    exact (Submodule.ne_bot_iff _).2 ⟨orbitState Λ g,
      ⟨orbitState_mem_physical D g, orbitState_mem_eigenspace plaq D β g⟩, orbitState_ne_zero g⟩

variable {plaq D β}

/-- **A lower bound on the gap of the magnetic Hamiltonian on the gauge-invariant subspace**: if
`Re χ_D ≤ m ≤ n` off the identity and `β ≥ 0`, every gauge-invariant eigenvalue other than
`-2βn|P|` is real and at least `-2βn|P| + 2β (n - m)`. The bound holds on any lattice; whether
it is attained depends on which configurations of plaquette classes the lattice allows. -/
theorem le_re_of_physical_inf_eigenspace_ne_bot (hβ : 0 ≤ β) {m : ℝ}
    (hm : ∀ h, h ≠ 1 → (D h).trace.re ≤ m) (hmn : m ≤ Fintype.card n) {μ : ℂ}
    (hμ : (pureSystem (𝕜 := ℂ) D Λ).physical ⊓
      Module.End.eigenspace (magneticHamiltonian plaq D β) μ ≠ ⊥)
    (hne : μ ≠ (-(2 * β * Fintype.card n * Fintype.card P) : ℝ)) :
    μ.im = 0 ∧ -(2 * β * Fintype.card n * Fintype.card P) + 2 * β * (Fintype.card n - m) ≤
      μ.re := by
  obtain ⟨g, rfl⟩ := (physical_inf_eigenspace_magneticHamiltonian_ne_bot_iff plaq D β μ).1 hμ
  refine ⟨Complex.ofReal_im _, ?_⟩
  rw [Complex.ofReal_re]
  refine add_le_magneticEnergy_of_not_isFlat hβ hm hmn fun hg ↦ hne ?_
  rw [magneticEnergy_of_isFlat plaq D β hg]

/-- **A gauge-invariant excitation has a vortex outside the kernel**: if `-2βn|P| + x` with
`x ≠ 0` is an eigenvalue of the magnetic Hamiltonian on the gauge-invariant subspace, it is the
energy of a configuration with a plaquette whose holonomy lies outside the kernel of the
representation. No faithfulness is assumed. -/
theorem exists_map_ne_one_of_physical_inf_eigenspace_ne_bot {x : ℝ} (hx : x ≠ 0)
    (hμ : (pureSystem (𝕜 := ℂ) D Λ).physical ⊓
      Module.End.eigenspace (magneticHamiltonian plaq D β)
        (-(2 * β * Fintype.card n * Fintype.card P) + x : ℝ) ≠ ⊥) :
    ∃ g : E → G, (∃ i, D ((plaq i).2.holonomy g) ≠ 1) ∧
      magneticEnergy plaq D β g = -(2 * β * Fintype.card n * Fintype.card P) + x := by
  obtain ⟨g, hg⟩ := (physical_inf_eigenspace_magneticHamiltonian_ne_bot_iff plaq D β _).1 hμ
  have hg' := (Complex.ofReal_injective hg).symm
  refine ⟨g, not_forall.1 fun h ↦ hx ?_, hg'⟩
  rw [magneticEnergy_of_forall_map_eq_one h] at hg'
  linarith

end Spectrum

end GroupElement

/-! ### Vortices on the torus -/

namespace QuantumDouble

open GroupElement

variable {L : ℕ}

section Abelian

variable [NeZero L] {A : Type*} [CommGroup A]

/-- **On the torus, the product of the plaquette holonomies of an abelian configuration is
trivial**: every link lies on two plaquettes, followed forwards around one and backwards around
the other. -/
theorem prod_holonomy_squarePlaquette (g : (ZMod L × ZMod L) × Bool → A) :
    ∏ v, (squarePlaquette v).holonomy g = 1 := by
  simp only [holonomy_squarePlaquette, Finset.prod_mul_distrib, Finset.prod_inv_distrib]
  have h1 : ∏ v : ZMod L × ZMod L, g ((v.1 + 1, v.2), true) = ∏ v, g (v, true) :=
    Fintype.prod_equiv ((Equiv.addRight (1 : ZMod L)).prodCongr (Equiv.refl _)) _ _
      fun _ ↦ rfl
  have h2 : ∏ v : ZMod L × ZMod L, g ((v.1, v.2 + 1), false) = ∏ v, g (v, false) :=
    Fintype.prod_equiv ((Equiv.refl _).prodCongr (Equiv.addRight (1 : ZMod L))) _ _
      fun _ ↦ rfl
  rw [h1, h2, mul_right_comm (∏ v, g (v, false)), mul_inv_cancel, one_mul, mul_inv_cancel]

/-- **For an abelian group there is no single vortex on the torus**: if every plaquette other
than `i` is flat, so is `i`. -/
theorem holonomy_eq_one_of_single {g : (ZMod L × ZMod L) × Bool → A} (i : ZMod L × ZMod L)
    (h : ∀ j, j ≠ i → (squarePlaquette j).holonomy g = 1) :
    (squarePlaquette i).holonomy g = 1 := by
  have := prod_holonomy_squarePlaquette g
  rwa [Fintype.prod_eq_single i h] at this

/-- For an abelian group a configuration on the torus never has exactly one excited
plaquette. -/
theorem card_excited_ne_one (g : (ZMod L × ZMod L) × Bool → A)
    [DecidablePred fun v : ZMod L × ZMod L ↦ (squarePlaquette v).holonomy g ≠ 1] :
    (Finset.univ.filter fun v ↦ (squarePlaquette v).holonomy g ≠ 1).card ≠ 1 := by
  intro h
  obtain ⟨i, hi⟩ := Finset.card_eq_one.1 h
  have hmem : ∀ j, (squarePlaquette j).holonomy g ≠ 1 ↔ j = i := fun j ↦ by
    simpa using Finset.ext_iff.1 hi j
  exact (hmem i).2 rfl (holonomy_eq_one_of_single i fun j hj ↦
    not_not.1 fun h' ↦ hj ((hmem j).1 h'))

variable {n : Type*} [Fintype n] [DecidableEq n] {D : A →* Matrix n n ℂ} {β : ℝ}

/-- **Vortices on the torus come in pairs**, for an abelian group: a configuration that is not
flat has an energy at least `-2βn L² + 2 · 2β (n - m)`, if `Re χ_D ≤ m ≤ n` off the identity
and `β ≥ 0`. -/
theorem add_two_mul_le_magneticEnergy (hβ : 0 ≤ β) {m : ℝ}
    (hm : ∀ h, h ≠ 1 → (D h).trace.re ≤ m) (hmn : m ≤ Fintype.card n)
    {g : (ZMod L × ZMod L) × Bool → A} (hg : ¬IsFlat (squareTorusPlaquettes L) g) :
    -(2 * β * Fintype.card n * Fintype.card (ZMod L × ZMod L)) +
        2 * (2 * β * (Fintype.card n - m)) ≤
      magneticEnergy (squareTorusPlaquettes L) D β g := by
  classical
  have h := card_mul_le_magneticEnergy_add (plaq := squareTorusPlaquettes L) hβ hm g
  obtain ⟨i, hi⟩ := not_forall.1 hg
  have hpos : 0 < (Finset.univ.filter fun v ↦ (squarePlaquette v).holonomy g ≠ 1).card :=
    Finset.card_pos.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩⟩
  have hc : (2 : ℝ) ≤ (Finset.univ.filter fun v ↦ (squarePlaquette v).holonomy g ≠ 1).card := by
    have := card_excited_ne_one g
    exact_mod_cast (by omega :
      2 ≤ (Finset.univ.filter fun v ↦ (squarePlaquette v).holonomy g ≠ 1).card)
  have h0 : 0 ≤ 2 * β * (Fintype.card n - m) := mul_nonneg (by positivity) (sub_nonneg.2 hmn)
  have h' : ((Finset.univ.filter fun v ↦ (squarePlaquette v).holonomy g ≠ 1).card : ℝ) *
      (2 * β * (Fintype.card n - m)) ≤ magneticEnergy (squareTorusPlaquettes L) D β g +
        2 * β * Fintype.card n * Fintype.card (ZMod L × ZMod L) := h
  nlinarith

end Abelian

section Pair

variable {G : Type*} [Group G]

/-- **A pair of vortices**: the configuration with `a` on the horizontal link at `v` and `1`
elsewhere. Its excited plaquettes are the two on either side of that link, at `v` and at
`v - (0, 1)`, with holonomies `a` and `a⁻¹`. -/
def vortexPair (v : ZMod L × ZMod L) (a : G) : (ZMod L × ZMod L) × Bool → G :=
  Pi.mulSingle (v, false) a

theorem holonomy_vortexPair (v w : ZMod L × ZMod L) (a : G) :
    (squarePlaquette w).holonomy (vortexPair v a) =
      (if w = v then a else 1) * (if (w.1, w.2 + 1) = v then a else 1)⁻¹ := by
  simp [holonomy_squarePlaquette, vortexPair, Pi.mulSingle_apply]

theorem holonomy_vortexPair_of_ne {v w : ZMod L × ZMod L} (a : G) (h1 : w ≠ v)
    (h2 : w ≠ (v.1, v.2 - 1)) : (squarePlaquette w).holonomy (vortexPair v a) = 1 := by
  rw [holonomy_vortexPair, ite_eq_right h1, ite_eq_right fun h ↦ h2 ?_, inv_one, mul_one]
  rw [← h]
  simp

variable (hL : 1 < L)
include hL

theorem one_ne_zero_of_one_lt : (1 : ZMod L) ≠ 0 := by
  have : Fact (1 < L) := ⟨hL⟩
  exact one_ne_zero

theorem holonomy_vortexPair_self (v : ZMod L × ZMod L) (a : G) :
    (squarePlaquette v).holonomy (vortexPair v a) = a := by
  have h1 := one_ne_zero_of_one_lt hL
  rw [holonomy_vortexPair, ite_eq_left rfl, ite_eq_right fun h ↦ h1 ?_, inv_one, mul_one]
  have h2 := congrArg Prod.snd h
  simpa using h2

theorem holonomy_vortexPair_below (v : ZMod L × ZMod L) (a : G) :
    (squarePlaquette (v.1, v.2 - 1)).holonomy (vortexPair v a) = a⁻¹ := by
  have h1 := one_ne_zero_of_one_lt hL
  rw [holonomy_vortexPair, ite_eq_right fun h ↦ h1 ?_, ite_eq_left (by simp), one_mul]
  have h2 := congrArg Prod.snd h
  simpa using h2

theorem ne_below (v : ZMod L × ZMod L) : v ≠ (v.1, v.2 - 1) := by
  have h1 := one_ne_zero_of_one_lt hL
  intro h
  have h2 := congrArg Prod.snd h
  exact h1 (sub_eq_self.1 h2.symm)

variable [NeZero L] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ} (β : ℝ)

/-- **The energy of a pair of vortices** on the torus with `L ≥ 2`: the configuration
`LGT.QuantumDouble.vortexPair v a` has the energy `-2βn L² + 2β (n - Re χ_D(a)) +
2β (n - Re χ_D(a⁻¹))`. -/
theorem magneticEnergy_vortexPair (v : ZMod L × ZMod L) (a : G) :
    magneticEnergy (squareTorusPlaquettes L) D β (vortexPair v a) =
      -(2 * β * Fintype.card n * Fintype.card (ZMod L × ZMod L)) +
        (vortexEnergy D β a + vortexEnergy D β a⁻¹) := by
  rw [magneticEnergy_eq_add_sum_vortexEnergy,
    Fintype.sum_eq_add v (v.1, v.2 - 1) (ne_below hL v) fun w hw ↦ ?_]
  · simp only [holonomy_vortexPair_self hL, holonomy_vortexPair_below hL]
  · simp only [holonomy_vortexPair_of_ne a hw.1 hw.2, vortexEnergy_one]

/-- **A pair of vortices is a gauge-invariant excitation** of the magnetic Hamiltonian on the
torus with `L ≥ 2`: for a unitary representation, `-2βn L² + 2 · 2β (n - Re χ_D(a))` is an
eigenvalue on the gauge-invariant subspace for every `a`. -/
theorem physical_inf_eigenspace_vortexPair_ne_bot [Finite G]
    (hD : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ) (a : G) :
    (pureSystem (𝕜 := ℂ) D (squareTorus L)).physical ⊓
      Module.End.eigenspace (magneticHamiltonian (squareTorusPlaquettes L) D β)
        (-(2 * β * Fintype.card n * Fintype.card (ZMod L × ZMod L)) +
          2 * vortexEnergy D β a : ℝ) ≠ ⊥ := by
  rw [physical_inf_eigenspace_magneticHamiltonian_ne_bot_iff]
  refine ⟨vortexPair (0, 0) a, ?_⟩
  rw [magneticEnergy_vortexPair hL β, vortexEnergy_inv hD]
  congr 1
  ring

end Pair

section Abelian

variable [NeZero L] {A : Type*} [CommGroup A] [Finite A] {n : Type*} [Fintype n]
  [DecidableEq n] {D : A →* Matrix n n ℂ} {β : ℝ}

/-- **The gap of the magnetic Hamiltonian on the gauge-invariant subspace of the torus**, for an
abelian group, a unitary representation, `β ≥ 0` and `L ≥ 2`: if `a` maximizes `Re χ_D` on the
nontrivial elements, then `-2βn L² + 2 · 2β (n - Re χ_D(a))` is a gauge-invariant eigenvalue,
attained by a pair of vortices `a`, `a⁻¹`, and every other gauge-invariant eigenvalue above
`-2βn L²` is real and at least as large. The gap is twice the energy of a single vortex, which
cannot exist on the torus (`LGT.QuantumDouble.card_excited_ne_one`). Not stated in
arXiv:1409.3085v2; see `docs/paper-gaps/qd_torus_scope.tex`. -/
theorem physical_gap_of_comm (hD : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ) (hL : 1 < L)
    (hβ : 0 ≤ β) {a : A} (ha : ∀ h, h ≠ 1 → (D h).trace.re ≤ (D a).trace.re) :
    (pureSystem (𝕜 := ℂ) D (squareTorus L)).physical ⊓
        Module.End.eigenspace (magneticHamiltonian (squareTorusPlaquettes L) D β)
          (-(2 * β * Fintype.card n * Fintype.card (ZMod L × ZMod L)) +
            2 * vortexEnergy D β a : ℝ) ≠ ⊥ ∧
      ∀ μ : ℂ, (pureSystem (𝕜 := ℂ) D (squareTorus L)).physical ⊓
          Module.End.eigenspace (magneticHamiltonian (squareTorusPlaquettes L) D β) μ ≠ ⊥ →
        μ ≠ (-(2 * β * Fintype.card n * Fintype.card (ZMod L × ZMod L)) : ℝ) →
        μ.im = 0 ∧ -(2 * β * Fintype.card n * Fintype.card (ZMod L × ZMod L)) +
          2 * vortexEnergy D β a ≤ μ.re := by
  refine ⟨physical_inf_eigenspace_vortexPair_ne_bot hL β hD a, fun μ hμ hne ↦ ?_⟩
  obtain ⟨g, rfl⟩ := (physical_inf_eigenspace_magneticHamiltonian_ne_bot_iff _ D β μ).1 hμ
  refine ⟨Complex.ofReal_im _, ?_⟩
  rw [Complex.ofReal_re]
  exact add_two_mul_le_magneticEnergy hβ ha (re_trace_le_card hD a) fun hg ↦
    hne (by rw [magneticEnergy_of_isFlat _ D β hg])

end Abelian

section Commutator

variable {G : Type*} [Group G]

/-- In the configuration of a pair `(a, b)` (`LGT.QuantumDouble.windingConfig`), the only
plaquette that may be excited is the one at `(-1, -1)`, with holonomy the commutator
`a b a⁻¹ b⁻¹`. -/
theorem holonomy_windingConfig (a b : G) (v : ZMod L × ZMod L) :
    (squarePlaquette v).holonomy (windingConfig a b) =
      if v.1 + 1 = 0 ∧ v.2 + 1 = 0 then a * b * a⁻¹ * b⁻¹ else 1 := by
  simp only [holonomy_squarePlaquette, windingConfig, ite_true, Bool.false_eq_true, ite_false]
  split_ifs <;> simp_all

variable [NeZero L] {n : Type*} [Fintype n] [DecidableEq n] (D : G →* Matrix n n ℂ) (β : ℝ)

/-- **A single vortex on the torus**, for a nonabelian group: the configuration of a pair
`(a, b)` has the energy `-2βn L² + 2β (n - Re χ_D(a b a⁻¹ b⁻¹))`, one vortex in the class of the
commutator, which is excited when `a` and `b` do not commute. -/
theorem magneticEnergy_windingConfig (a b : G) :
    magneticEnergy (squareTorusPlaquettes L) D β (windingConfig a b) =
      -(2 * β * Fintype.card n * Fintype.card (ZMod L × ZMod L)) +
        vortexEnergy D β (a * b * a⁻¹ * b⁻¹) := by
  rw [magneticEnergy_eq_of_single _ D β (-1, -1) fun j hj ↦ ?_]
  · simp [holonomy_windingConfig]
  · rw [holonomy_windingConfig, ite_eq_right]
    rintro ⟨h1, h2⟩
    exact hj (Prod.ext (eq_neg_of_add_eq_zero_left h1) (eq_neg_of_add_eq_zero_left h2))

end Commutator

end QuantumDouble

end LGT

end
