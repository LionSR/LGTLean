/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.Z2Square
import LGTLean.Gauge.FluxTube
import LGTLean.Rep.Basic

/-!
# Strong coupling of the `ℤ₂` gauge theory

The pure `ℤ₂` gauge theory with links in the group-element basis, on an arbitrary finite lattice
and on the `L × L` square torus. In the strong-coupling limit `β = 0` the Hamiltonian is the
electric term `κ Σ_e (1 - X_e)`, with `X` the flip of a link. It is diagonal in the electric-flux
basis `|±⟩` of every link, with energy `2κ` for every link carrying flux (`|−⟩`). A flux state is
gauge invariant exactly when the flux is closed: every vertex meets an even number of flux links,
the Gauss law `Π_{e ∋ v} X_e = 1`. So the gauge-invariant energies are `2κ |c|` for the closed
fluxes `c`, the unique ground state is the flux-free vacuum, and a Wilson loop applied to the
vacuum creates a closed flux line of energy `2κ` times its length, the flux tube.

On the torus with `L ≥ 4` every nonempty closed flux has at least four links: a flux line
running in both directions crosses a column cut twice and a row cut twice, and a flux line
running in one direction winds around the torus. The plaquette excitation attains four, so the
gap above the vacuum is `8κ`.

Source: Zohar, Cirac and Reznik, arXiv:1503.02312v2, file `progrep.tex`, lines 1075–1157: the
strong-coupling vacuum (lines 1093–1097, "no electric field at all"), exciting a link with `U`
raises the energy by a Casimir (lines 1103–1124), the flux tube between charges (lines
1131–1157); for `ℤ₂` the Casimir is the electric energy `1 - X` of a flipped link. The plaquette
operator is that of arXiv:1409.3085v2, `mag` (lines 387–390).

**Scope restriction (`ℤ₂`, finite lattices):** the source states the strong-coupling picture for
a general gauge group (`cQED`, `SU(2)`) on the infinite lattice. It is formalized here for the
group `ℤ₂` on finite lattices, and the gap for the `L × L` torus with `L ≥ 4` (for `L ≤ 3` a
closed flux winding around the torus is shorter than a plaquette). See
`docs/paper-gaps/z2_square_scope.tex`.

## Main definitions

* `LGT.Z2.latticeSystem` — the pure `ℤ₂` gauge theory on a lattice.
* `LGT.Z2.fluxBasis` — the electric-flux basis, `|±⟩` on every link.
* `LGT.Z2.electricHamiltonian`, `LGT.Z2.magneticHamiltonian` — `Σ_e (1 - X_e)` and `Σ_p W_p`.
* `LGT.Z2.IsClosedFlux` — every vertex meets an even number of links carrying flux.
* `LGT.Z2.vacuum` — the strong-coupling vacuum `|+⟩^{⊗E}`.

## Main results

* `LGT.Z2.mem_physical_iff` — the gauge-invariant subspace is spanned by the closed fluxes.
* `LGT.Z2.exists_physical_eigenvector_iff` — the gauge-invariant eigenvalues of `κ Σ_e (1 - X_e)`
  are `2κ |c|` for the closed fluxes `c`.
* `LGT.Z2.electricHamiltonian_eq_zero_iff` — for `κ ≠ 0` the vacuum is the unique ground state.
* `LGT.Z2.electricHamiltonian_wilsonLoop_vacuum` — a Wilson loop on the vacuum is gauge invariant
  with energy `2κ` times its length, for a loop that follows no link twice.
* `LGT.Z2.even_card_cut` — a closed flux crosses every cut an even number of times.
* `LGT.Z2.hamiltonian_eq` — the Hamiltonian of the torus is `κ Σ_e (1 - X_e) - β Σ_p W_p`.
* `LGT.Z2.strongCoupling_spectrum`, `LGT.Z2.strongCoupling_ground_iff`,
  `LGT.Z2.strongCoupling_plaquette` — on the torus: the spectrum, the ground state and a
  plaquette excitation of energy `8κ`.
* `LGT.Z2.four_le_card_of_isClosedFlux`, `LGT.Z2.strongCoupling_gap` — for `L ≥ 4` every excited
  gauge-invariant energy is `2κ n` with `n ≥ 4`: the gap is `8κ`.
-/

open scoped TensorProduct
open ManyBody Finset

noncomputable section

namespace LGT

namespace Z2

variable {V E : Type*} [DecidableEq V] [DecidableEq E] (Λ : Lattice V E)

/-- The pure `ℤ₂` gauge theory on a lattice `Λ`, links in the group-element basis. On the square
torus this is `LGT.Z2.system`. -/
abbrev latticeSystem := GroupElement.pureSystem (𝕜 := ℂ) sign Λ

variable (V E) in
/-- The states of the pure `ℤ₂` gauge theory: one state at every vertex and the span of the two
group elements on every link. -/
abbrev StateSpace := (⨂[ℂ] _ : V, (Unit →₀ ℂ)) ⊗[ℂ] (⨂[ℂ] _ : E, (ℤˣ →₀ ℂ))

/-- The flip `X |u⟩ = |-u⟩` of a link, the left translation by `-1`. -/
abbrev flip : Module.End ℂ (ℤˣ →₀ ℂ) :=
  GroupElement.leftHom ℂ ℤˣ (-1)

/-- The electric operator of a link is `1 - X`. -/
theorem electric_eq : GroupElement.electric ℂ electricFunction = 1 - flip := by
  rw [GroupElement.electric, show (Finset.univ : Finset ℤˣ) = {1, -1} by decide,
    Finset.sum_pair (by decide)]
  simp only [electricFunction, ite_true, map_one, one_smul, show ((-1 : ℤˣ) = 1) = False by decide,
    ite_false, sub_eq_add_neg]
  exact congrArg (1 + ·) (neg_one_smul ℂ (GroupElement.leftHom ℂ ℤˣ (-1)))

/-- The eigenvectors of the flip: `|+⟩ = |1⟩ + |-1⟩` for `false` and `|−⟩ = |1⟩ - |-1⟩` for
`true`. -/
def xVec (b : Bool) : ℤˣ →₀ ℂ :=
  Finsupp.single 1 1 + (if b then -1 else 1 : ℂ) • Finsupp.single (-1) 1

theorem leftHom_xVec (u : ℤˣ) (b : Bool) :
    GroupElement.leftHom ℂ ℤˣ u (xVec b) = (if b then ((u : ℤ) : ℂ) else 1) • xVec b := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp
  · cases b <;> simp [xVec, smul_add, add_comm]

theorem rightHom_xVec (u : ℤˣ) (b : Bool) :
    GroupElement.rightHom ℂ ℤˣ u (xVec b) = (if b then ((u : ℤ) : ℂ) else 1) • xVec b := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp
  · cases b <;> simp [xVec, smul_add, add_comm]

theorem electric_xVec (b : Bool) :
    GroupElement.electric ℂ electricFunction (xVec b) = (if b then 2 else 0 : ℂ) • xVec b := by
  rw [electric_eq, LinearMap.sub_apply, leftHom_xVec]
  cases b <;> simp [two_smul]

theorem linearIndependent_xVec : LinearIndependent ℂ xVec := by
  rw [Fintype.linearIndependent_iff]
  intro a h
  have h1 := congrArg (· 1) h
  have h2 := congrArg (· (-1)) h
  simp [xVec] at h1 h2
  intro b
  cases b
  · linear_combination (h1 + h2) / 2
  · linear_combination (h1 - h2) / 2

/-- The eigenbasis `|+⟩, |−⟩` of the flip on one link. -/
def xBasis : Module.Basis Bool ℂ (ℤˣ →₀ ℂ) :=
  basisOfLinearIndependentOfCardEqFinrank linearIndependent_xVec
    (by rw [Module.finrank_finsupp_self]; decide)

@[simp]
theorem xBasis_apply (b : Bool) : xBasis b = xVec b := by
  simp [xBasis]

/-- The diagonal entry `U = Z` of the link variable flips `|+⟩` and `|−⟩`. -/
theorem diagEnd_xVec (b : Bool) : diagEnd (fun h : ℤˣ ↦ ((h : ℤ) : ℂ)) (xVec b) = xVec (!b) := by
  cases b <;> simp [xVec, diagEnd_single]

theorem diagEnd_inv_xVec (b : Bool) :
    diagEnd (fun h : ℤˣ ↦ (((h⁻¹ : ℤˣ) : ℤ) : ℂ)) (xVec b) = xVec (!b) := by
  simp only [Int.units_inv_eq_self]
  exact diagEnd_xVec b

theorem leftRight_xVec (a a' : ℤˣ) (b : Bool) :
    (((GroupElement.gaugeLink (𝕜 := ℂ) sign).leftRight (a, a') : Module.End ℂ (ℤˣ →₀ ℂ)))
        (xVec b) = (if b then (((a * a' : ℤˣ) : ℤ) : ℂ) else 1) • xVec b := by
  rw [GaugeLink.leftRight_apply, Units.val_mul, Module.End.mul_apply]
  change GroupElement.leftHom ℂ ℤˣ a (GroupElement.rightHom ℂ ℤˣ a' (xVec b)) = _
  rw [rightHom_xVec, map_smul, leftHom_xVec, smul_smul]
  cases b <;> simp [mul_comm]

variable [Fintype V] [Fintype E]

variable (V E) in
/-- **The electric-flux basis**: the product states with `|+⟩` or `|−⟩` on every link, the
eigenbasis of the electric term. The configuration `c : E → Bool` marks the links carrying
electric flux, in the state `|−⟩`. -/
def fluxBasis : Module.Basis ((V → Unit) × (E → Bool)) ℂ (StateSpace V E) :=
  (basisVecBasis ℂ fun _ : V ↦ Unit).tensorProduct (Basis.piTensorProduct fun _ : E ↦ xBasis)

omit [DecidableEq V] [DecidableEq E] in
theorem fluxBasis_apply (p : (V → Unit) × (E → Bool)) :
    fluxBasis V E p = PiTensorProduct.tprod ℂ (fun v ↦ Finsupp.single (p.1 v) 1) ⊗ₜ[ℂ]
      PiTensorProduct.tprod ℂ (fun e ↦ xVec (p.2 e)) := by
  rw [fluxBasis, Module.Basis.tensorProduct_apply, basisVecBasis_apply,
    Basis.piTensorProduct_apply]
  simp [basisVec]

/-- The electric Hamiltonian `Σ_e (1 - X_e)` of the `ℤ₂` theory on a lattice. -/
def electricHamiltonian : Module.End ℂ (StateSpace V E) :=
  ∑ e, (latticeSystem Λ).linkEmb e (GroupElement.electric ℂ electricFunction)

/-- **The electric Hamiltonian is diagonal in the electric-flux basis**, with eigenvalue twice
the number of links carrying flux. -/
theorem electricHamiltonian_fluxBasis (p : (V → Unit) × (E → Bool)) :
    electricHamiltonian Λ (fluxBasis V E p) = (2 * #{e | p.2 e} : ℂ) • fluxBasis V E p := by
  have h : ∀ e, (latticeSystem Λ).linkEmb e (GroupElement.electric ℂ electricFunction)
      (fluxBasis V E p) = (if p.2 e then 2 else 0 : ℂ) • fluxBasis V E p := fun e ↦ by
    rw [fluxBasis_apply]
    exact GaugeSystem.tensor_linkEmb_tprod_of_eq_smul Λ _ _ e _ _ _ (electric_xVec _)
  rw [electricHamiltonian, LinearMap.sum_apply]
  simp_rw [h, ← Finset.sum_smul]
  congr 1
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- The character by which a gauge transformation `k` multiplies the electric-flux state of `c`:
the product of `k(src e) k(dst e)` over the links carrying flux. -/
def fluxChar (c : E → Bool) (k : V → ℤˣ) : ℂ :=
  ∏ e, if c e then (((k (Λ.src e) * k (Λ.dst e) : ℤˣ) : ℤ) : ℂ) else 1

/-- **A gauge transformation multiplies an electric-flux state by a sign**: the star operator
`Π_{e ∋ v} X_e` at every vertex where `k v = -1`. -/
theorem gauge_fluxBasis (k : V → ℤˣ) (p : (V → Unit) × (E → Bool)) :
    ((latticeSystem Λ).gauge k : Module.End ℂ (StateSpace V E)) (fluxBasis V E p) =
      fluxChar Λ p.2 k • fluxBasis V E p := by
  rw [fluxBasis_apply]
  erw [GaugeSystem.tensor_gauge_tprod]
  simp_rw [leftRight_xVec]
  rw [MultilinearMap.map_smul_univ, TensorProduct.tmul_smul]
  rfl

/-- The number of ends of links carrying flux at a vertex; a loop at the vertex counts twice. -/
def fluxDegree (c : E → Bool) (v : V) : ℕ :=
  #{e | c e ∧ Λ.src e = v} + #{e | c e ∧ Λ.dst e = v}

/-- **Closed electric flux**: every vertex meets an even number of ends of links carrying flux.
This is the Gauss law of the `ℤ₂` theory without static charges, `Π_{e ∋ v} X_e = 1`, in the
electric-flux basis: the flux lines form closed loops. -/
def IsClosedFlux (c : E → Bool) : Prop :=
  ∀ v, Even (fluxDegree Λ c v)

omit [DecidableEq E] in
theorem prod_ite_comp (c : E → Bool) (s : E → V) (f : V → ℂ) :
    ∏ e, (if c e then f (s e) else 1) = ∏ v, f v ^ #{e | c e ∧ s e = v} := by
  rw [← Finset.prod_fiberwise Finset.univ s]
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  rw [Finset.prod_congr rfl (g := fun e ↦ if c e then f v else 1) fun e he ↦ by
    rw [(Finset.mem_filter.mp he).2], Finset.prod_ite, Finset.prod_const_one, mul_one,
    Finset.prod_const, Finset.filter_filter]
  congr 2
  ext e
  simp [and_comm]

omit [DecidableEq E] in
theorem fluxChar_eq (c : E → Bool) (k : V → ℤˣ) :
    fluxChar Λ c k = ∏ v, ((k v : ℤ) : ℂ) ^ fluxDegree Λ c v := by
  have h : ∀ e, (if c e then (((k (Λ.src e) * k (Λ.dst e) : ℤˣ) : ℤ) : ℂ) else 1) =
      (if c e then ((k (Λ.src e) : ℤ) : ℂ) else 1) *
        (if c e then ((k (Λ.dst e) : ℤ) : ℂ) else 1) :=
    fun e ↦ by split_ifs <;> simp
  simp_rw [fluxChar, h, Finset.prod_mul_distrib]
  rw [prod_ite_comp c Λ.src fun v ↦ ((k v : ℤ) : ℂ), prod_ite_comp c Λ.dst fun v ↦ ((k v : ℤ) : ℂ),
    ← Finset.prod_mul_distrib]
  simp_rw [fluxDegree, pow_add]

omit [DecidableEq E] [Fintype V] in
/-- **The character of a flux configuration is trivial exactly when the flux is closed.** -/
theorem fluxChar_eq_one_iff [Finite V] (c : E → Bool) :
    (∀ k, fluxChar Λ c k = 1) ↔ IsClosedFlux Λ c := by
  have := Fintype.ofFinite V
  constructor
  · intro h v
    have hv := h (Pi.mulSingle v (-1))
    rw [fluxChar_eq, Finset.prod_eq_single v (fun w _ hw ↦ by simp [hw])
      (fun h ↦ absurd (Finset.mem_univ v) h)] at hv
    simp only [Pi.mulSingle_eq_same, Units.val_neg, Units.val_one, Int.cast_neg,
      Int.cast_one] at hv
    exact (neg_one_pow_eq_one_iff_even (by norm_num)).mp hv
  · intro h k
    rw [fluxChar_eq]
    refine Finset.prod_eq_one fun v _ ↦ ?_
    obtain ⟨m, hm⟩ := h v
    rw [hm, ← two_mul, pow_mul]
    rcases Int.units_eq_one_or (k v) with h1 | h1 <;> simp [h1]

omit [DecidableEq E] [Fintype V] in
/-- **A closed flux crosses every cut an even number of times**: for a set `A` of vertices, the
links carrying flux with exactly one end in `A` are even in number. -/
theorem even_card_cut [Finite V] {c : E → Bool} (hc : IsClosedFlux Λ c) (A : V → Prop)
    [DecidablePred A] :
    Even #{e | c e ∧ ¬ (A (Λ.src e) ↔ A (Λ.dst e))} := by
  have h := (fluxChar_eq_one_iff Λ c).mpr hc fun v ↦ if A v then -1 else 1
  have hf : ∀ e, (if c e then ((((if A (Λ.src e) then -1 else 1 : ℤˣ) *
      (if A (Λ.dst e) then -1 else 1 : ℤˣ) : ℤˣ) : ℤ) : ℂ) else 1) =
      if c e ∧ ¬ (A (Λ.src e) ↔ A (Λ.dst e)) then -1 else 1 := fun e ↦ by
    by_cases h1 : c e <;> by_cases h2 : A (Λ.src e) <;> by_cases h3 : A (Λ.dst e) <;> simp [*]
  rw [fluxChar, Finset.prod_congr rfl fun e _ ↦ hf e, Finset.prod_ite, Finset.prod_const,
    Finset.prod_const_one, mul_one] at h
  exact (neg_one_pow_eq_one_iff_even (by norm_num)).mp h

omit [DecidableEq E] [Fintype V] in
/-- **A flux line crossing a cut crosses it again**: if a link carrying a closed flux has exactly
one end in `A`, so does another link carrying the flux. -/
theorem exists_ne_cut [Finite V] {c : E → Bool} (hc : IsClosedFlux Λ c) (A : V → Prop)
    {e : E} (he : c e) (hA : ¬ (A (Λ.src e) ↔ A (Λ.dst e))) :
    ∃ e', e' ≠ e ∧ c e' ∧ ¬ (A (Λ.src e') ↔ A (Λ.dst e')) := by
  classical
  have hmem : e ∈ ({e | c e ∧ ¬ (A (Λ.src e) ↔ A (Λ.dst e))} : Finset E) := by simp [he, hA]
  obtain ⟨k, hk⟩ := even_card_cut Λ hc A
  have h1 : 1 < #{e | c e ∧ ¬ (A (Λ.src e) ↔ A (Λ.dst e))} := by
    have := Finset.card_pos.mpr ⟨e, hmem⟩
    omega
  obtain ⟨e', he', hne⟩ := Finset.exists_mem_ne h1 e
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he'
  exact ⟨e', hne, he'⟩

/-- **The physical subspace is spanned by the closed electric fluxes**: a state is gauge
invariant exactly when its coefficients on open flux configurations vanish. -/
theorem mem_physical_iff (ψ : StateSpace V E) :
    ψ ∈ (latticeSystem Λ).physical ↔
      ∀ p, ¬ IsClosedFlux Λ p.2 → (fluxBasis V E).repr ψ p = 0 := by
  have hrepr := fun k ↦ (fluxBasis V E).repr_apply_eq_mul_of_apply_eq_smul
    ((latticeSystem Λ).gauge k : Module.End ℂ (StateSpace V E)) (fun p ↦ fluxChar Λ p.2 k)
    (gauge_fluxBasis Λ k) ψ
  rw [GaugeSystem.mem_physical_iff]
  constructor
  · intro h p hp
    obtain ⟨k, hk⟩ := not_forall.mp ((fluxChar_eq_one_iff Λ p.2).not.mpr hp)
    have := hrepr k p
    rw [h k] at this
    have h0 : (fluxChar Λ p.2 k - 1) * (fluxBasis V E).repr ψ p = 0 := by
      linear_combination -this
    exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hk)
  · intro h k
    refine (fluxBasis V E).ext_elem fun p ↦ ?_
    rw [hrepr k p]
    by_cases hp : IsClosedFlux Λ p.2
    · rw [(fluxChar_eq_one_iff Λ p.2).mpr hp k, one_mul]
    · rw [h p hp, mul_zero]

theorem fluxBasis_mem_physical {p : (V → Unit) × (E → Bool)} (hp : IsClosedFlux Λ p.2) :
    fluxBasis V E p ∈ (latticeSystem Λ).physical := by
  rw [GaugeSystem.mem_physical_iff]
  intro k
  rw [gauge_fluxBasis, (fluxChar_eq_one_iff Λ p.2).mpr hp k, one_smul]

/-- **The spectrum of the electric Hamiltonian on the physical subspace**: `μ` is an eigenvalue
of `κ Σ_e (1 - X_e)` with a gauge-invariant eigenvector exactly when `μ = 2κ n` for the number
`n` of links of a closed flux configuration. -/
theorem exists_physical_eigenvector_iff (κ μ : ℂ) :
    (∃ ψ ∈ (latticeSystem Λ).physical, ψ ≠ 0 ∧ (κ • electricHamiltonian Λ) ψ = μ • ψ) ↔
      ∃ c, IsClosedFlux Λ c ∧ μ = 2 * κ * #{e | c e} := by
  constructor
  · rintro ⟨ψ, hψ, hne, h⟩
    obtain ⟨p, hp⟩ : ∃ p, (fluxBasis V E).repr ψ p ≠ 0 := by
      by_contra! h0
      exact hne ((fluxBasis V E).ext_elem fun p ↦ by simp [h0 p])
    have hc : IsClosedFlux Λ p.2 := by
      by_contra hc
      exact hp ((mem_physical_iff Λ ψ).mp hψ p hc)
    have h1 := (fluxBasis V E).repr_apply_eq_mul_of_apply_eq_smul (κ • electricHamiltonian Λ)
      (fun p ↦ κ * (2 * #{e | p.2 e})) (fun p ↦ by
        rw [LinearMap.smul_apply, electricHamiltonian_fluxBasis, smul_smul]) ψ p
    rw [h, map_smul, Finsupp.smul_apply, smul_eq_mul] at h1
    refine ⟨p.2, hc, mul_right_cancel₀ hp ?_⟩
    rw [h1]
    ring
  · rintro ⟨c, hc, rfl⟩
    refine ⟨fluxBasis V E (fun _ ↦ (), c), fluxBasis_mem_physical Λ hc,
      (fluxBasis V E).ne_zero _, ?_⟩
    rw [LinearMap.smul_apply, electricHamiltonian_fluxBasis, smul_smul]
    ring_nf

variable (V E) in
/-- **The strong-coupling vacuum** `|+⟩^{⊗E}`: no electric flux on any link. -/
def vacuum : StateSpace V E :=
  fluxBasis V E (fun _ ↦ (), fun _ ↦ false)

theorem vacuum_mem_physical : vacuum V E ∈ (latticeSystem Λ).physical :=
  fluxBasis_mem_physical Λ fun v ↦ by simp [fluxDegree]

theorem electricHamiltonian_vacuum : electricHamiltonian Λ (vacuum V E) = 0 := by
  rw [vacuum, electricHamiltonian_fluxBasis]
  simp

/-- **The strong-coupling vacuum is the unique ground state**: for `κ ≠ 0`, the kernel of
`κ Σ_e (1 - X_e)` is spanned by `|+⟩^{⊗E}`. Source: arXiv:1503.02312v2, lines 1093–1097. -/
theorem electricHamiltonian_eq_zero_iff {κ : ℂ} (hκ : κ ≠ 0) (ψ : StateSpace V E) :
    (κ • electricHamiltonian Λ) ψ = 0 ↔ ∃ a : ℂ, ψ = a • vacuum V E := by
  constructor
  · intro h
    refine ⟨(fluxBasis V E).repr ψ (fun _ ↦ (), fun _ ↦ false), (fluxBasis V E).ext_elem
      fun p ↦ ?_⟩
    have h1 := (fluxBasis V E).repr_apply_eq_mul_of_apply_eq_smul (κ • electricHamiltonian Λ)
      (fun p ↦ κ * (2 * #{e | p.2 e})) (fun p ↦ by
        rw [LinearMap.smul_apply, electricHamiltonian_fluxBasis, smul_smul]) ψ p
    rw [h, map_zero, Finsupp.coe_zero, Pi.zero_apply, eq_comm, mul_eq_zero] at h1
    rw [vacuum, map_smul, Module.Basis.repr_self, Finsupp.smul_apply, smul_eq_mul,
      Finsupp.single_apply]
    by_cases hp : p.2 = fun _ ↦ false
    · have : (fun _ ↦ (), fun _ ↦ false) = p := Prod.ext (funext fun _ ↦ rfl) hp.symm
      simp [this]
    · have hne : ((fun _ ↦ (), fun _ ↦ false) : (V → Unit) × (E → Bool)) ≠ p :=
        fun h ↦ hp (congrArg Prod.snd h).symm
      simp only [hne, ite_false, mul_zero]
      refine h1.resolve_left fun h0 ↦ hp (funext fun e ↦ ?_)
      have : #{e | p.2 e} = 0 := by
        have := (mul_eq_zero.mp h0).resolve_left hκ
        exact_mod_cast (mul_eq_zero.mp this).resolve_left two_ne_zero
      simpa using Finset.filter_eq_empty_iff.mp (Finset.card_eq_zero.mp this)
        (Finset.mem_univ e)
  · rintro ⟨a, rfl⟩
    rw [map_smul, LinearMap.smul_apply, electricHamiltonian_vacuum, smul_zero, smul_zero]

/-- The flux configuration of a path: the links it follows an odd number of times, counting a
backward step as `-1`. -/
def pathFlux {x y : V} (q : Λ.Path x y) (e : E) : Bool :=
  decide (Odd (q.flow e))

omit [DecidableEq V] [Fintype V] [Fintype E] in
theorem pathFlux_forward (e : E) {w : V} (q : Λ.Path (Λ.dst e) w) (e' : E) :
    pathFlux Λ (.forward e q) e' = xor (decide (e' = e)) (pathFlux Λ q e') := by
  by_cases h : e' = e
  · subst h
    simp [pathFlux, Lattice.Path.flow, parity_simps, ← Int.not_odd_iff_even]
  · simp [pathFlux, Lattice.Path.flow, h]

omit [DecidableEq V] [Fintype V] [Fintype E] in
theorem pathFlux_backward (e : E) {w : V} (q : Λ.Path (Λ.src e) w) (e' : E) :
    pathFlux Λ (.backward e q) e' = xor (decide (e' = e)) (pathFlux Λ q e') := by
  by_cases h : e' = e
  · subst h
    simp [pathFlux, Lattice.Path.flow, parity_simps, ← Int.not_odd_iff_even]
  · simp [pathFlux, Lattice.Path.flow, h]

/-- The link variable `Z` of one link flips the flux on that link. -/
theorem linkEmb_diagEnd_fluxBasis (e : E) (p : (V → Unit) × (E → Bool)) :
    (latticeSystem Λ).linkEmb e (diagEnd fun h : ℤˣ ↦ ((h : ℤ) : ℂ)) (fluxBasis V E p) =
      fluxBasis V E (p.1, fun e' ↦ xor (decide (e' = e)) (p.2 e')) := by
  rw [fluxBasis_apply, fluxBasis_apply]
  erw [GaugeSystem.tensor_linkEmb_tprod]
  rw [diagEnd_xVec]
  congr 2
  funext e'
  by_cases h : e' = e
  · subst h
    simp
  · simp [h]

/-- **A Wilson line moves the electric flux along its path**: in the `ℤ₂` theory the Wilson line
`W(q)` is the product of the link variables `Z_e` along `q`, and it changes the flux of every
link that `q` follows an odd number of times. Source: arXiv:1503.02312v2, lines 1103–1105
(exciting a link with `U`). -/
theorem wilsonLine_fluxBasis : ∀ {x y : V} (q : Λ.Path x y) (p : (V → Unit) × (E → Bool)),
    (latticeSystem Λ).wilsonLine q () () (fluxBasis V E p) =
      fluxBasis V E (p.1, fun e ↦ xor (p.2 e) (pathFlux Λ q e))
  | _, _, .nil _, p => by
    simp [pathFlux, Lattice.Path.flow]
  | _, _, .forward e q, p => by
    rw [GaugeSystem.wilsonLine_forward, Matrix.mul_apply, Finset.univ_unique,
      Finset.sum_singleton, Module.End.mul_apply, wilsonLine_fluxBasis q]
    change (latticeSystem Λ).linkEmb e (diagEnd fun h : ℤˣ ↦ ((h : ℤ) : ℂ)) _ = _
    rw [linkEmb_diagEnd_fluxBasis]
    congr 2
    funext e'
    rw [pathFlux_forward]
    exact Bool.xor_left_comm _ _ _
  | _, _, .backward e q, p => by
    rw [GaugeSystem.wilsonLine_backward, Matrix.mul_apply, Finset.univ_unique,
      Finset.sum_singleton, Module.End.mul_apply, wilsonLine_fluxBasis q]
    change (latticeSystem Λ).linkEmb e (diagEnd fun h : ℤˣ ↦ (((h⁻¹ : ℤˣ) : ℤ) : ℂ)) _ = _
    simp only [Int.units_inv_eq_self]
    rw [linkEmb_diagEnd_fluxBasis]
    congr 2
    funext e'
    rw [pathFlux_backward]
    exact Bool.xor_left_comm _ _ _

/-- **A Wilson loop on the strong-coupling vacuum** is the electric-flux state of the loop. -/
theorem wilsonLoop_vacuum {x : V} (q : Λ.Path x x) :
    (latticeSystem Λ).wilsonLoop q (vacuum V E) = fluxBasis V E (fun _ ↦ (), pathFlux Λ q) := by
  rw [GaugeSystem.wilsonLoop, Matrix.trace, Finset.univ_unique, Finset.sum_singleton,
    Matrix.diag_apply, vacuum, wilsonLine_fluxBasis]
  simp

omit [DecidableEq V] [Fintype V] in
theorem even_sum_sub_card_pathFlux {x y : V} (q : Λ.Path x y) (P : E → Prop) [DecidablePred P] :
    Even ((∑ e, if P e then q.flow e else 0) - (#{e | pathFlux Λ q e ∧ P e} : ℤ)) := by
  rw [Finset.card_filter, Nat.cast_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_induction _ Even (fun _ _ ↦ Even.add) ⟨0, by simp⟩ fun e _ ↦ ?_
  by_cases hP : P e <;> by_cases ho : Odd (q.flow e) <;>
    simp [pathFlux, hP, ho, Int.not_odd_iff_even.mp]

omit [Fintype V] in
/-- **The flux of a closed path is closed.** -/
theorem isClosedFlux_pathFlux {x : V} (q : Λ.Path x x) : IsClosedFlux Λ (pathFlux Λ q) := by
  intro v
  have h1 := even_sum_sub_card_pathFlux Λ q (Λ.src · = v)
  have h2 := even_sum_sub_card_pathFlux Λ q (Λ.dst · = v)
  have h0 := q.div_flow_loop v
  rw [fluxDegree, ← Int.even_coe_nat]
  push_cast
  have h : (#{e | pathFlux Λ q e ∧ Λ.src e = v} : ℤ) + #{e | pathFlux Λ q e ∧ Λ.dst e = v} =
      -(((∑ e, if Λ.src e = v then q.flow e else 0) - #{e | pathFlux Λ q e ∧ Λ.src e = v}) -
        ((∑ e, if Λ.dst e = v then q.flow e else 0) - #{e | pathFlux Λ q e ∧ Λ.dst e = v})) +
      2 * #{e | pathFlux Λ q e ∧ Λ.dst e = v} := by
    linarith
  rw [h]
  exact (h1.sub h2).neg.add (even_two_mul _)

omit [DecidableEq V] [Fintype V] in
/-- A path that follows no link twice changes the flux of exactly as many links as its length. -/
theorem card_pathFlux : ∀ {x y : V} (q : Λ.Path x y), q.links.card = q.length →
    #{e | pathFlux Λ q e} = q.length
  | _, _, .nil _, _ => by simp [pathFlux, Lattice.Path.flow, Lattice.Path.length]
  | _, _, .forward e q, h => by
    obtain ⟨he, hq⟩ := Lattice.Path.notMem_links_of_card q e h
    have h0 : pathFlux Λ q e = false := by
      simp [pathFlux, Lattice.Path.flow_eq_zero_of_notMem_links q he]
    have hs : Finset.univ.filter (fun e' ↦ pathFlux Λ (.forward e q) e') =
        insert e (Finset.univ.filter fun e' ↦ pathFlux Λ q e') := by
      ext e'
      by_cases h' : e' = e
      · subst h'
        simp [pathFlux_forward, h0]
      · simp [pathFlux_forward, h']
    rw [hs, Finset.card_insert_of_notMem (by simp [h0]), card_pathFlux q hq,
      Lattice.Path.length]
  | _, _, .backward e q, h => by
    obtain ⟨he, hq⟩ := Lattice.Path.notMem_links_of_card q e h
    have h0 : pathFlux Λ q e = false := by
      simp [pathFlux, Lattice.Path.flow_eq_zero_of_notMem_links q he]
    have hs : Finset.univ.filter (fun e' ↦ pathFlux Λ (.backward e q) e') =
        insert e (Finset.univ.filter fun e' ↦ pathFlux Λ q e') := by
      ext e'
      by_cases h' : e' = e
      · subst h'
        simp [pathFlux_backward, h0]
      · simp [pathFlux_backward, h']
    rw [hs, Finset.card_insert_of_notMem (by simp [h0]), card_pathFlux q hq,
      Lattice.Path.length]

/-- **The Wilson loop of a closed path on the strong-coupling vacuum is a gauge-invariant
eigenstate of the electric Hamiltonian**, with energy `2κ` times its length when the path follows
no link twice: the `ℤ₂` string tension is `2κ` per link. Source: arXiv:1503.02312v2,
lines 1117–1150. -/
theorem electricHamiltonian_wilsonLoop_vacuum (κ : ℂ) {x : V} (q : Λ.Path x x)
    (hq : q.links.card = q.length) :
    (latticeSystem Λ).wilsonLoop q (vacuum V E) ∈ (latticeSystem Λ).physical ∧
      (κ • electricHamiltonian Λ) ((latticeSystem Λ).wilsonLoop q (vacuum V E)) =
        (2 * κ * q.length) • (latticeSystem Λ).wilsonLoop q (vacuum V E) := by
  rw [wilsonLoop_vacuum]
  refine ⟨fluxBasis_mem_physical Λ (isClosedFlux_pathFlux Λ q), ?_⟩
  rw [LinearMap.smul_apply, electricHamiltonian_fluxBasis, smul_smul, card_pathFlux Λ q hq]
  ring_nf

/-- The magnetic Hamiltonian `Σ_p W(p)` of a family of plaquettes, the sum of their Wilson
loops. -/
def magneticHamiltonian {P : Type*} [Fintype P] (plaq : P → Σ x : V, Λ.Path x x) :
    Module.End ℂ (StateSpace V E) :=
  ∑ p, (latticeSystem Λ).wilsonLoop (plaq p).2

section Torus

variable {L : ℕ} [NeZero L]

/-- **The Hamiltonian of the `ℤ₂` theory on the square torus** is `κ Σ_e (1 - X_e) - β Σ_p W_p`.
-/
theorem hamiltonian_eq (κ β : ℂ) :
    (couplings (L := L) κ β).interaction.hamiltonian =
      κ • electricHamiltonian (squareTorus L) -
        β • magneticHamiltonian (squareTorus L) fun v ↦ ⟨v, squarePlaquette v⟩ := by
  simp only [LocalNet.Interaction.hamiltonian, GaugeSystem.KogutSusskind.interaction,
    Fintype.sum_sum_type, GaugeSystem.KogutSusskind.term, couplings, map_smul, map_zero,
    Finset.sum_const_zero, Finset.univ_eq_empty, Finset.sum_empty, add_zero,
    electricHamiltonian, magneticHamiltonian, Finset.smul_sum, neg_smul, Finset.sum_neg_distrib,
    zero_add]
  rfl

omit [NeZero L] in
/-- For `L ≥ 2` the four links of a plaquette are distinct. -/
theorem card_links_squarePlaquette (hL : 2 ≤ L) (v : ZMod L × ZMod L) :
    (squarePlaquette v).links.card = (squarePlaquette v).length := by
  have : Fact (1 < L) := ⟨hL⟩
  simp [squarePlaquette, Lattice.Path.links, Lattice.Path.length, Finset.card_insert_of_notMem,
    Prod.ext_iff]

omit [NeZero L] in
theorem length_squarePlaquette (v : ZMod L × ZMod L) : (squarePlaquette v).length = 4 :=
  rfl

theorem hamiltonian_zero (κ : ℂ) :
    (couplings (L := L) κ 0).interaction.hamiltonian = κ • electricHamiltonian (squareTorus L) := by
  rw [hamiltonian_eq, zero_smul]
  exact sub_zero _

/-- **The spectrum of the strong-coupling limit on the torus**: `μ` is an eigenvalue of the
Hamiltonian at `β = 0` with a gauge-invariant eigenvector exactly when `μ = 2κ n` for the number
`n` of links of a closed electric flux. Source: arXiv:1503.02312v2, lines 1093–1124. -/
theorem strongCoupling_spectrum (κ μ : ℂ) :
    (∃ ψ ∈ (system (L := L)).physical, ψ ≠ 0 ∧
        (couplings (L := L) κ 0).interaction.hamiltonian ψ = μ • ψ) ↔
      ∃ c, IsClosedFlux (squareTorus L) c ∧ μ = 2 * κ * #{e | c e} := by
  rw [hamiltonian_zero]
  exact exists_physical_eigenvector_iff _ κ μ

/-- **A flux line through a horizontal link crosses a second horizontal link**: cut the torus
along the column to the right of the link. -/
theorem exists_ne_horizontal (hL : 2 ≤ L) {c : (ZMod L × ZMod L) × Bool → Bool}
    (hc : IsClosedFlux (squareTorus L) c) {v : ZMod L × ZMod L} (hv : c (v, false)) :
    ∃ e, e ≠ (v, false) ∧ c e ∧ e.2 = false := by
  have : Fact (1 < L) := ⟨hL⟩
  obtain ⟨⟨w, b⟩, hne, he, hA⟩ :=
    exists_ne_cut (squareTorus L) hc (fun w ↦ w.1 = v.1 + 1) hv (by simp)
  refine ⟨(w, b), hne, he, ?_⟩
  cases b
  · rfl
  · exact absurd Iff.rfl hA

/-- **A flux line through a vertical link crosses a second vertical link**: cut the torus along
the row above the link. -/
theorem exists_ne_vertical (hL : 2 ≤ L) {c : (ZMod L × ZMod L) × Bool → Bool}
    (hc : IsClosedFlux (squareTorus L) c) {v : ZMod L × ZMod L} (hv : c (v, true)) :
    ∃ e, e ≠ (v, true) ∧ c e ∧ e.2 = true := by
  have : Fact (1 < L) := ⟨hL⟩
  obtain ⟨⟨w, b⟩, hne, he, hA⟩ :=
    exists_ne_cut (squareTorus L) hc (fun w ↦ w.2 = v.2 + 1) hv (by simp)
  refine ⟨(w, b), hne, he, ?_⟩
  cases b
  · exact absurd Iff.rfl hA
  · rfl

/-- A closed flux on horizontal links only runs along a whole row. -/
theorem horizontal_succ (hL : 2 ≤ L) {c : (ZMod L × ZMod L) × Bool → Bool}
    (hc : IsClosedFlux (squareTorus L) c) (hW : ∀ e, c e → e.2 = false)
    {v : ZMod L × ZMod L} (hv : c (v, false)) : c ((v.1 + 1, v.2), false) := by
  have : Fact (1 < L) := ⟨hL⟩
  obtain ⟨⟨w, b⟩, hne, he, hA⟩ :=
    exists_ne_cut (squareTorus L) hc (fun w ↦ w = (v.1 + 1, v.2)) hv (by simp [Prod.ext_iff])
  obtain rfl : b = false := hW _ he
  by_cases hw : w = (v.1 + 1, v.2)
  · rwa [hw] at he
  · refine absurd ?_ hne
    have h : (w.1 + 1, w.2) = (v.1 + 1, v.2) := by
      by_contra h
      exact hA ⟨fun h' ↦ absurd h' hw, fun h' ↦ absurd h' h⟩
    simp only [Prod.mk.injEq, add_left_inj] at h
    rw [Prod.ext h.1 h.2]

/-- A closed flux on vertical links only runs along a whole column. -/
theorem vertical_succ (hL : 2 ≤ L) {c : (ZMod L × ZMod L) × Bool → Bool}
    (hc : IsClosedFlux (squareTorus L) c) (hH : ∀ e, c e → e.2 = true)
    {v : ZMod L × ZMod L} (hv : c (v, true)) : c ((v.1, v.2 + 1), true) := by
  have : Fact (1 < L) := ⟨hL⟩
  obtain ⟨⟨w, b⟩, hne, he, hA⟩ :=
    exists_ne_cut (squareTorus L) hc (fun w ↦ w = (v.1, v.2 + 1)) hv (by simp [Prod.ext_iff])
  obtain rfl : b = true := hH _ he
  by_cases hw : w = (v.1, v.2 + 1)
  · rwa [hw] at he
  · refine absurd ?_ hne
    have h : (w.1, w.2 + 1) = (v.1, v.2 + 1) := by
      by_contra h
      exact hA ⟨fun h' ↦ absurd h' hw, fun h' ↦ absurd h' h⟩
    simp only [Prod.mk.injEq, add_left_inj] at h
    rw [Prod.ext h.1 h.2]

omit [NeZero L] in
theorem natCast_injOn_four (hL : 4 ≤ L) (x : ZMod L) :
    Set.InjOn (fun k : Fin 4 ↦ x + ((k : ℕ) : ZMod L)) Set.univ := by
  intro k _ k' _ h
  simp only [add_right_inj, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (k.2.trans_le hL),
    Nat.mod_eq_of_lt (k'.2.trans_le hL)] at h
  exact Fin.ext h

/-- **A nonempty closed flux on the torus has at least four links** for `L ≥ 4`: a flux line
running in both directions crosses a column cut twice and a row cut twice, and a flux line
running in one direction only winds around the torus. -/
theorem four_le_card_of_isClosedFlux (hL : 4 ≤ L) {c : (ZMod L × ZMod L) × Bool → Bool}
    (hc : IsClosedFlux (squareTorus L) c) (hne : ∃ e, c e) : 4 ≤ #{e | c e} := by
  by_cases hW : ∀ e, c e → e.2 = false
  · obtain ⟨⟨v, b⟩, hv⟩ := hne
    obtain rfl : b = false := hW _ hv
    have hall : ∀ k : ℕ, c ((v.1 + k, v.2), false) := fun k ↦ by
      induction k with
      | zero => simpa using hv
      | succ k ih =>
        simpa [add_assoc] using horizontal_succ (by omega) hc hW ih
    simpa using Finset.card_le_card_of_injOn (s := Finset.univ)
      (fun k : Fin 4 ↦ ((v.1 + ((k : ℕ) : ZMod L), v.2), false)) (fun k _ ↦ by simp [hall])
      fun k _ k' _ h ↦ natCast_injOn_four hL v.1 trivial trivial (by simpa using h)
  by_cases hH : ∀ e, c e → e.2 = true
  · obtain ⟨⟨v, b⟩, hv⟩ := hne
    obtain rfl : b = true := hH _ hv
    have hall : ∀ k : ℕ, c ((v.1, v.2 + k), true) := fun k ↦ by
      induction k with
      | zero => simpa using hv
      | succ k ih =>
        simpa [add_assoc] using vertical_succ (by omega) hc hH ih
    simpa using Finset.card_le_card_of_injOn (s := Finset.univ)
      (fun k : Fin 4 ↦ ((v.1, v.2 + ((k : ℕ) : ZMod L)), true)) (fun k _ ↦ by simp [hall])
      fun k _ k' _ h ↦ natCast_injOn_four hL v.2 trivial trivial (by simpa using h)
  push Not at hW hH
  obtain ⟨⟨v, b⟩, hv, hb⟩ := hW
  obtain ⟨⟨w, b'⟩, hw, hb'⟩ := hH
  simp only [ne_eq, Bool.not_eq_false] at hb
  simp only [ne_eq, Bool.not_eq_true] at hb'
  subst hb hb'
  obtain ⟨e₁, he₁, hc₁, h₁⟩ := exists_ne_vertical (by omega) hc hv
  obtain ⟨e₂, he₂, hc₂, h₂⟩ := exists_ne_horizontal (by omega) hc hw
  have hsplit := Finset.card_filter_add_card_filter_not (s := ({e | c e} : Finset _))
    fun e ↦ e.2 = true
  have hv2 : 1 < #{e ∈ ({e | c e} : Finset _) | e.2 = true} :=
    Finset.one_lt_card_iff.mpr ⟨_, _, by simp [hv], by simp [hc₁, h₁], he₁.symm⟩
  have hh2 : 1 < #{e ∈ ({e | c e} : Finset _) | ¬ e.2 = true} :=
    Finset.one_lt_card_iff.mpr ⟨_, _, by simp [hw], by simp [hc₂, h₂], he₂.symm⟩
  omega

/-- **The strong-coupling vacuum is the unique ground state on the torus** for `κ ≠ 0`. Source:
arXiv:1503.02312v2, lines 1093–1097. -/
theorem strongCoupling_ground_iff {κ : ℂ} (hκ : κ ≠ 0)
    (ψ : StateSpace (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool)) :
    (couplings (L := L) κ 0).interaction.hamiltonian ψ = 0 ↔ ∃ a : ℂ, ψ = a • vacuum _ _ := by
  rw [hamiltonian_zero]
  exact electricHamiltonian_eq_zero_iff _ hκ ψ

/-- **A plaquette excitation of the strong-coupling vacuum**: for `L ≥ 2` the Wilson loop of a
plaquette on the vacuum is a gauge-invariant eigenstate of energy `8κ`, four links of flux.
Source: arXiv:1503.02312v2, lines 1117–1124. -/
theorem strongCoupling_plaquette (hL : 2 ≤ L) (κ : ℂ) (v : ZMod L × ZMod L) :
    (system (L := L)).wilsonLoop (squarePlaquette v) (vacuum _ _) ∈ (system (L := L)).physical ∧
      (couplings (L := L) κ 0).interaction.hamiltonian
          ((system (L := L)).wilsonLoop (squarePlaquette v) (vacuum _ _)) =
        (8 * κ) • (system (L := L)).wilsonLoop (squarePlaquette v) (vacuum _ _) := by
  rw [hamiltonian_zero]
  obtain ⟨h1, h2⟩ := electricHamiltonian_wilsonLoop_vacuum (squareTorus L) κ (squarePlaquette v)
    (card_links_squarePlaquette hL v)
  refine ⟨h1, ?_⟩
  rw [h2, length_squarePlaquette]
  congr 1
  push_cast
  ring

/-- **The strong-coupling gap on the torus**: for `L ≥ 4` every gauge-invariant energy of
`κ Σ_e (1 - X_e)` other than the vacuum energy `0` is `2κ n` for some `n ≥ 4`. Together with
`strongCoupling_plaquette`, the first excited level is `8κ`, a single plaquette of flux. Source:
arXiv:1503.02312v2, lines 1103–1124. -/
theorem strongCoupling_gap (hL : 4 ≤ L) {κ μ : ℂ}
    (h : ∃ ψ ∈ (system (L := L)).physical, ψ ≠ 0 ∧
      (couplings (L := L) κ 0).interaction.hamiltonian ψ = μ • ψ) :
    μ = 0 ∨ ∃ n : ℕ, 4 ≤ n ∧ μ = 2 * κ * n := by
  obtain ⟨c, hc, rfl⟩ := (strongCoupling_spectrum κ μ).mp h
  by_cases hne : ∃ e, c e
  · exact Or.inr ⟨_, four_le_card_of_isClosedFlux hL hc hne, rfl⟩
  · left
    have : #{e | c e} = 0 := Finset.card_eq_zero.mpr
      (Finset.filter_false_of_mem fun e _ ↦ fun he ↦ hne ⟨e, he⟩)
    rw [this, Nat.cast_zero, mul_zero]

end Torus

end Z2

end LGT

end
