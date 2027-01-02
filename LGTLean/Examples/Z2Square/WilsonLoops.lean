/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.Z2Square.Duality
import LGTLean.Gauge.WilsonAdjoint
import LGTLean.Models.PureGauge.StrongCouplingGap
import LGTLean.Reduction.ProductVacuum.FlipModel
import LGTLean.Realization.SignExtension

/-!
# Wilson loops of the `ℤ₂` gauge theory: a gap with an area law and a gap with a perimeter law

The pure `ℤ₂` gauge theory `H = κ Σ_e (1 - X_e) - β Σ_p W_p` on the gauge-invariant states of an
open `m × n` rectangle of the square lattice. Every closed path `γ` bounds a set `A` of plaquettes
(`LGT.Z2.exists_bounds`), in the sense of `LGT.Z2.Bounds`: a link is on `γ` an odd number of times
exactly if it is a side of an odd number of plaquettes of `A`. There are closed paths of length
`2 (a + b)` that bound `a b` plaquettes (`LGT.Z2.exists_rectangular_loop`). In both regimes the
ground state is unique, with a gap at least a constant that does not depend on the size of the
rectangle, and

* **at strong coupling**, `κ > 0` and `10 e |β| ≤ ρ κ` with `0 < ρ < 1`, the Wilson loops obey an
  area law, `|⟨W_γ⟩| ≤ 2 e^{|γ|/4} ρ^{|A|}` (`LGT.Z2.exists_isVacuum_area_law`);
* **at weak coupling**, `β > 0` and `12 e⁵ |κ| ≤ ρ β` with `0 < ρ < 1`, they obey a perimeter law,
  `|⟨W_γ⟩| ≥ exp(-(1/2) ((1 + ρ)/(1 - ρ))² |γ|)` (`LGT.Z2.exists_isVacuum_perimeter_law`).

So a gap does not decide between the two (`LGT.Z2.gap_and_wilsonLoops`). The constants are not
optimal, and nothing is said about couplings of the same order or about the transition.

*Proof.* The finite Fourier transform turns the theory into signs on the links, with flips of the
sides of the plaquettes; the map to the fluxes turns its gauge-invariant part into signs on the
plaquettes, with flips of the plaquettes at a link (Wegner's duality). Both are the model of
`LGTLean.Reduction.ProductVacuum.FlipModel`, with `κ` and `β` exchanged. In the first a Wilson
loop is a flip, in the second it is a product of signs.

## Main definitions

* `LGT.Z2.IsVacuum`, `LGT.Z2.loopMean` — a ground state with a gap, and the expectation value of a
  Wilson loop.
* `LGT.Z2.Bounds` — a closed path bounds a set of plaquettes.
* `LGT.Z2.fourier` — the finite Fourier transform of functions of signs.

## Main results

* `LGT.Z2.exists_isVacuum_area`, `LGT.Z2.exists_isVacuum_perimeter` — the two laws on a lattice
  whose fluxes are independent.
* `LGT.Z2.exists_isVacuum_area_law`, `LGT.Z2.exists_isVacuum_perimeter_law`,
  `LGT.Z2.gap_and_wilsonLoops` — the rectangle.
-/

open ManyBody Finset LGT.ProductVacuum
open scoped TensorProduct

noncomputable section

open Matrix (signOn)

namespace LGT

namespace Z2

/-! ### Signs and the finite Fourier transform -/

section Fourier

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- The set where the sign is `-1`. -/
def negSet (g : E → ℤˣ) : Finset E := univ.filter fun e ↦ g e = -1

theorem flipSign_negSet (g : E → ℤˣ) : signOn (negSet g) = g := funext fun e ↦ by
  rcases Int.units_eq_one_or (g e) with h | h <;> simp [signOn, negSet, h]

/-- The characters `∏_{e : s_e = -1} g_e` of the group of signs. -/
def character (s g : E → ℤˣ) : ℤˣ := signs (negSet s) g

/-- The pairing `∏_{e : s_e = -1} g_e` is symmetric in `s` and `g`. -/
omit [DecidableEq E] in
theorem character_comm (s g : E → ℤˣ) : character s g = character g s := by
  classical
  have h : ∀ s g : E → ℤˣ, character s g = (-1) ^ (negSet s ∩ negSet g).card := fun s g ↦ by
    rw [character, ← signs_flipSign, flipSign_negSet]
  rw [h, h, inter_comm]

omit [DecidableEq E] in
theorem character_mul_right (s g g' : E → ℤˣ) :
    character s (g * g') = character s g * character s g' := signs_mul _ _ _

omit [DecidableEq E] in
theorem character_mul_left (s s' g : E → ℤˣ) :
    character (s * s') g = character s g * character s' g := by
  rw [character_comm, character_mul_right, character_comm g s, character_comm g s']

theorem character_flipSign (D : Finset E) (g : E → ℤˣ) : character (signOn D) g = signs D g := by
  have h : negSet (signOn D) = D := by
    ext e
    by_cases he : e ∈ D <;> simp [negSet, signOn, he]
  rw [character, h]

theorem character_flipSign_right (s : E → ℤˣ) (e : E) : character s (signOn {e}) = s e := by
  rw [character_comm, character_flipSign, signs, prod_singleton]

/-- The sum of a character that is not trivial vanishes. -/
theorem sum_character (s : E → ℤˣ) :
    ∑ g, ((character s g : ℤˣ) : ℤ) = if s = 1 then 2 ^ Fintype.card E else 0 := by
  split_ifs with h
  · have h1 : ∀ g, character s g = 1 := fun g ↦ by
      rw [character_comm, h, character, signs_one]
    simp [h1]
  · obtain ⟨e, he⟩ := Function.ne_iff.1 h
    have he' : s e = -1 := (Int.units_eq_one_or _).resolve_left he
    have h1 := Equiv.sum_comp (Equiv.mulRight (signOn {e} : E → ℤˣ))
      fun g ↦ ((character s g : ℤˣ) : ℤ)
    simp only [Equiv.coe_mulRight, character_mul_right, character_flipSign_right, he',
      mul_neg, mul_one, Units.val_neg, sum_neg_distrib] at h1
    omega

/-- **The finite Fourier transform** of a function of signs. -/
def fourier (φ : (E → ℤˣ) → ℂ) (g : E → ℤˣ) : ℂ := ∑ s, (((character s g : ℤˣ) : ℤ) : ℂ) * φ s

theorem fourier_smul (c : ℂ) (φ : (E → ℤˣ) → ℂ) : fourier (c • φ) = c • fourier φ := by
  funext g
  rw [fourier, Pi.smul_apply, fourier, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun s _ ↦ by rw [Pi.smul_apply, smul_eq_mul]; ring

private theorem orthogonality (s s' : E → ℤˣ) :
    ∑ g, (((character s g : ℤˣ) : ℤ) : ℂ) * (((character s' g : ℤˣ) : ℤ) : ℂ) =
      if s = s' then (2 : ℂ) ^ Fintype.card E else 0 := by
  have h1 : ∀ g, (((character s g : ℤˣ) : ℤ) : ℂ) * (((character s' g : ℤˣ) : ℤ) : ℂ) =
      (((character (s * s') g : ℤˣ) : ℤ) : ℂ) := fun g ↦ by
    rw [character_mul_left]
    push_cast
    rfl
  have h2 : s * s' = 1 ↔ s = s' := by
    rw [mul_eq_one_iff_eq_inv]
    have h3 : s'⁻¹ = s' := funext fun e ↦ Int.units_inv_eq_self _
    rw [h3]
  rw [sum_congr rfl fun g _ ↦ h1 g, ← Int.cast_sum, sum_character]
  simp only [h2]
  split_ifs <;> simp

/-- The Fourier transform is unitary up to the factor `2^{|E|}`. -/
theorem sum_star_fourier_mul_fourier (φ φ' : (E → ℤˣ) → ℂ) :
    ∑ g, star (fourier φ g) * fourier φ' g = 2 ^ Fintype.card E * ∑ s, star (φ s) * φ' s := by
  have h1 : ∀ g, star (fourier φ g) * fourier φ' g = ∑ s, ∑ s', star (φ s) * φ' s' *
      ((((character s g : ℤˣ) : ℤ) : ℂ) * (((character s' g : ℤˣ) : ℤ) : ℂ)) := fun g ↦ by
    rw [fourier, fourier, star_sum, sum_mul_sum]
    refine sum_congr rfl fun s _ ↦ sum_congr rfl fun s' _ ↦ ?_
    rw [star_mul', Complex.star_def, map_intCast]
    ring
  rw [sum_congr rfl fun g _ ↦ h1 g, sum_comm, mul_sum]
  refine sum_congr rfl fun s _ ↦ ?_
  rw [sum_comm]
  simp only [← mul_sum, orthogonality, mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true]
  ring

/-- The Fourier transform is its own inverse up to the factor `2^{|E|}`. -/
theorem fourier_fourier (φ : (E → ℤˣ) → ℂ) :
    fourier (fourier φ) = ((2 : ℂ) ^ Fintype.card E) • φ := by
  funext s
  have h1 : ∀ g, (((character g s : ℤˣ) : ℤ) : ℂ) * fourier φ g = ∑ s', φ s' *
      ((((character s g : ℤˣ) : ℤ) : ℂ) * (((character s' g : ℤˣ) : ℤ) : ℂ)) := fun g ↦ by
    rw [fourier, mul_sum, character_comm]
    exact sum_congr rfl fun s' _ ↦ by ring
  rw [fourier, sum_congr rfl fun g _ ↦ h1 g, sum_comm]
  simp only [← mul_sum, orthogonality, mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true]
  rw [Pi.smul_apply, smul_eq_mul, mul_comm]

/-- Multiplication by a product of signs is a flip in the Fourier picture. -/
theorem signs_mul_fourier (D : Finset E) (φ : (E → ℤˣ) → ℂ) (g : E → ℤˣ) :
    (((signs D g : ℤˣ) : ℤ) : ℂ) * fourier φ g = fourier (fun s ↦ φ (s * signOn D)) g := by
  rw [fourier, fourier, ← Equiv.sum_comp (Equiv.mulRight (signOn D)), mul_sum]
  refine sum_congr rfl fun s _ ↦ ?_
  simp only [Equiv.coe_mulRight]
  rw [character_mul_left, character_flipSign]
  push_cast
  linear_combination (((character s g : ℤˣ) : ℤ) : ℂ) * φ (s * signOn D) *
    unitSign_mul_self (signs D g)

/-- A flip is a multiplication by a sign in the Fourier picture. -/
theorem fourier_mul_flipSign (φ : (E → ℤˣ) → ℂ) (g : E → ℤˣ) (e : E) :
    fourier φ (g * signOn {e}) = fourier (fun s ↦ ((s e : ℤ) : ℂ) * φ s) g := by
  refine sum_congr rfl fun s _ ↦ ?_
  rw [character_mul_right, character_flipSign_right]
  push_cast
  ring

end Fourier

/-! ### The gauge theory in the two pictures -/

section Lattice

variable {V E P : Type*} [DecidableEq V] [DecidableEq E] [DecidableEq P] [Fintype V] [Fintype E]
  [Fintype P] (Λ : Lattice V E) (plaq : P → Σ x : V, Λ.Path x x)

/-- The links that a path follows an odd number of times. -/
def pathLinks {x y : V} (q : Λ.Path x y) : Finset E := univ.filter fun e ↦ pathFlux Λ q e

/-- The sides of a plaquette. -/
def plaqLinks (p : P) : Finset E := pathLinks Λ (plaq p).2

/-- The plaquettes at a link. -/
def linkPlaqs (e : E) : Finset P := univ.filter fun p ↦ pathFlux Λ (plaq p).2 e

/-- The holonomy of a path is the product of the signs on the links that it follows an odd number
of times. -/
omit [DecidableEq V] [Fintype V] in
theorem holonomy_eq_signs {x y : V} (q : Λ.Path x y) (g : E → ℤˣ) :
    q.holonomy g = signs (pathLinks Λ q) g := by
  have h1 : ∀ s : Finset E, q.holonomy (∏ e ∈ s, Pi.mulSingle e (g e)) =
      ∏ e ∈ s, if pathFlux Λ q e then g e else 1 := fun s ↦ by
    induction s using Finset.induction_on with
    | empty =>
      have h2 := holonomy_mul (Λ := Λ) 1 1 q
      rw [mul_one, left_eq_mul] at h2
      simpa using h2
    | insert e s he ih =>
      rw [prod_insert he, prod_insert he, holonomy_mul, ih]
      congr 1
      rcases Int.units_eq_one_or (g e) with h2 | h2
      · have h3 := holonomy_mul (Λ := Λ) 1 1 q
        rw [mul_one, left_eq_mul] at h3
        simp [h2, h3]
      · rw [h2, holonomy_mulSingle]
  rw [← Finset.univ_prod_mulSingle g, h1, Finset.univ_prod_mulSingle, signs, pathLinks,
    prod_filter]

omit [DecidableEq V] [Fintype V] in
theorem card_pathLinks_le {x y : V} (q : Λ.Path x y) : (pathLinks Λ q).card ≤ q.length := by
  have h1 : pathLinks Λ q ⊆ q.links := fun e he ↦ by
    by_contra h2
    have h3 := (mem_filter.1 he).2
    simp [pathFlux, Lattice.Path.flow_eq_zero_of_notMem_links q h2] at h3
  exact (card_le_card h1).trans q.card_links_le_length

/-- The wave function of a state in the basis of the signs of the links. -/
def linkFun (ψ : StateSpace V E) (g : E → ℤˣ) : ℂ := (configBasis V E).repr ψ (fun _ ↦ (), g)

omit [DecidableEq V] [DecidableEq E] in
theorem linkFun_injective : Function.Injective (linkFun (V := V) (E := E)) := fun _ _ h ↦
  (configBasis V E).ext_elem fun q ↦ congrFun h q.2

omit [DecidableEq V] [DecidableEq E] in
theorem linkFun_surjective (c : (E → ℤˣ) → ℂ) : ∃ ψ : StateSpace V E, linkFun ψ = c :=
  ⟨(configBasis V E).equivFun.symm fun q ↦ c q.2, funext fun g ↦ by
    have h := congrFun ((configBasis V E).equivFun.apply_symm_apply fun q ↦ c q.2) (fun _ ↦ (), g)
    exact h⟩

omit [DecidableEq V] [DecidableEq E] in
theorem linkFun_smul (z : ℂ) (ψ : StateSpace V E) : linkFun (z • ψ) = z • linkFun ψ := by
  funext g
  simp [linkFun]

/-- In the basis of the configurations the Wilson loop of `q` is multiplication by the product of
the signs on the links that `q` follows an odd number of times. -/
theorem linkFun_wilsonLoop {x : V} (q : Λ.Path x x) (ψ : StateSpace V E) (g : E → ℤˣ) :
    linkFun ((latticeSystem Λ).wilsonLoop q ψ) g =
      (((signs (pathLinks Λ q) g : ℤˣ) : ℤ) : ℂ) * linkFun ψ g := by
  have h1 := (configBasis V E).repr_apply_eq_mul_of_apply_eq_smul
    ((latticeSystem Λ).wilsonLoop q) (fun q' ↦ (((q.holonomy q'.2 : ℤˣ) : ℤ) : ℂ))
    (fun q' ↦ by
      rw [tensorBasisBasis_apply]
      exact wilsonLoop_tensorBasis' Λ q q'.2) ψ (fun _ ↦ (), g)
  rw [linkFun, h1, holonomy_eq_signs]
  rfl

/-- In the basis of the configurations the operator `X_e` reverses the sign of the link `e`. -/
theorem linkFun_flip (e : E) (ψ : StateSpace V E) (g : E → ℤˣ) :
    linkFun ((latticeSystem Λ).linkEmb e flip ψ) g = linkFun ψ (g * signOn {e}) := by
  let σ : (V → Unit) × (E → ℤˣ) ≃ (V → Unit) × (E → ℤˣ) :=
    (Equiv.refl _).prodCongr (Equiv.mulRight (Pi.mulSingle e (-1)))
  have h0 : (signOn {e} : E → ℤˣ) = Pi.mulSingle e (-1) := funext fun e' ↦ by
    by_cases h : e' = e
    · subst h
      simp [signOn]
    · simp [signOn, h]
  have h1 := (configBasis V E).repr_apply_eq_of_apply_eq_basis
    ((latticeSystem Λ).linkEmb e flip) σ (fun q ↦ by
      rw [tensorBasisBasis_apply, tensorBasisBasis_apply]
      exact linkEmb_flip_tensorBasis Λ e q.2) ψ (fun _ ↦ (), g * signOn {e})
  have h2 : σ (fun _ ↦ (), g * signOn {e}) = (fun _ ↦ (), g) :=
    Prod.ext rfl (by
      change g * signOn {e} * Pi.mulSingle e (-1) = g
      rw [← h0, mul_assoc, Matrix.signOn_mul_self, mul_one])
  rw [h2] at h1
  exact h1

/-- The Hamiltonian `κ Σ_e (1 - X_e) - β Σ_p W_p`. -/
abbrev gaugeHam (κ β : ℝ) : Module.End ℂ (StateSpace V E) :=
  (κ : ℂ) • electricHamiltonian Λ - (β : ℂ) • magneticHamiltonian Λ plaq

/-- The Hamiltonian as an operator on the wave functions of the signs on the links. -/
omit [DecidableEq P] in
theorem linkFun_gaugeHam (κ β : ℝ) (ψ : StateSpace V E) (g : E → ℤˣ) :
    linkFun (gaugeHam Λ plaq κ β ψ) g =
      κ * ∑ e, (linkFun ψ g - linkFun ψ (g * signOn {e})) -
        β * ∑ p, (((signs (plaqLinks Λ plaq p) g : ℤˣ) : ℤ) : ℂ) * linkFun ψ g := by
  have h1 : ∀ p, linkFun ((latticeSystem Λ).wilsonLoop (plaq p).2 ψ) g =
      (((signs (plaqLinks Λ plaq p) g : ℤˣ) : ℤ) : ℂ) * linkFun ψ g := fun p ↦
    linkFun_wilsonLoop Λ (plaq p).2 ψ g
  simp only [← h1, ← linkFun_flip Λ]
  simp only [gaugeHam, electricHamiltonian, magneticHamiltonian, electric_eq, map_sub, map_one,
    LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.sum_apply, one_apply_eq_self, linkFun,
    map_smul, map_sum, Finsupp.sub_apply, Finsupp.smul_apply, Finsupp.finsetSum_apply, smul_eq_mul]

/-- The gauge-invariant states are those whose wave function is gauge invariant. -/
theorem mem_physical_iff_linkFun {ψ : StateSpace V E} : ψ ∈ (latticeSystem Λ).physical ↔
    ∀ (k : V → ℤˣ) (g : E → ℤˣ), linkFun ψ (GroupElement.gaugeAct (Λ := Λ) k g) = linkFun ψ g := by
  rw [GaugeSystem.mem_physical_iff, GroupElement.gauge_invariant_iff]
  exact ⟨fun h k g ↦ h k (fun _ ↦ (), g), fun h k q ↦ h k q.2⟩

/-! ### The ground state and the expectation values -/

/-- **`Ω` is the vacuum**: the unique ground state of `H` among the states in `W`, up to a factor,
with the energy `E₀` and a gap at least `δ`. -/
structure IsVacuum {M : Type*} [AddCommGroup M] [Module ℂ M] (H : Module.End ℂ M)
    (W : Submodule ℂ M) (E₀ δ : ℝ) (Ω : M) : Prop where
  /-- The state is in the subspace `W`. -/
  mem : Ω ∈ W
  /-- The state is not zero. -/
  ne_zero : Ω ≠ 0
  /-- The state is an eigenvector with eigenvalue `E₀`. -/
  eq : H Ω = (E₀ : ℂ) • Ω
  /-- Every eigenvector in `W` is a multiple of `Ω` or has an eigenvalue at least `E₀ + δ`. -/
  gap : ∀ ψ ∈ W, ψ ≠ 0 → ∀ lam : ℂ, H ψ = lam • ψ →
    ((∃ c : ℂ, ψ = c • Ω) ∧ lam = E₀) ∨ ∃ r : ℝ, lam = r ∧ E₀ + δ ≤ r

omit [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] in
theorem IsVacuum.hasGroundStateGap {M : Type*} [AddCommGroup M] [Module ℂ M]
    {H : Module.End ℂ M} {W : Submodule ℂ M} {E₀ δ : ℝ} {Ω : M} (h : IsVacuum H W E₀ δ Ω) :
    HasGroundStateGap H W δ :=
  ⟨E₀, Ω, h.mem, h.ne_zero, h.eq, h.gap⟩

/-- **The expectation value of the Wilson loop** along `q` in the state `ψ`,
`⟨ψ, W_q ψ⟩/⟨ψ, ψ⟩`, for the inner product in which the configurations are orthonormal. -/
def loopMean {x : V} (q : Λ.Path x x) (ψ : StateSpace V E) : ℂ :=
  (∑ g, star (linkFun ψ g) * linkFun ((latticeSystem Λ).wilsonLoop q ψ) g) /
    ∑ g, star (linkFun ψ g) * linkFun ψ g

/-- **The closed path `q` bounds the set `A` of plaquettes**: a link is on `q` an odd number of
times exactly if it is a side of an odd number of plaquettes of `A`. -/
def Bounds {x : V} (q : Λ.Path x x) (A : Finset P) : Prop :=
  ∀ e, e ∈ pathLinks Λ q ↔ Odd (A ∩ linkPlaqs Λ plaq e).card

variable {Λ plaq}

omit [DecidableEq V] [Fintype V] in
/-- The Wilson loop of a path that bounds `A` is the product of the plaquettes in `A`. -/
theorem Bounds.signs_eq {x : V} {q : Λ.Path x x} {A : Finset P} (h : Bounds Λ plaq q A)
    (g : E → ℤˣ) : signs (pathLinks Λ q) g = signs A (fluxMap Λ plaq g) := by
  have h1 : ∀ p, fluxMap Λ plaq g p = ∏ e, if pathFlux Λ (plaq p).2 e then g e else 1 := fun p ↦ by
    rw [fluxMap, holonomy_eq_signs, signs, pathLinks, prod_filter]
  rw [signs, signs, prod_congr rfl fun p _ ↦ h1 p, prod_comm, ← prod_filter_mul_prod_filter_not
    univ (fun e ↦ e ∈ pathLinks Λ q)]
  have h2 : ∀ e, (∏ p ∈ A, if pathFlux Λ (plaq p).2 e then g e else 1) =
      g e ^ (A ∩ linkPlaqs Λ plaq e).card := fun e ↦ by
    have h3 : (A.filter fun p ↦ pathFlux Λ (plaq p).2 e) = A ∩ linkPlaqs Λ plaq e := by
      ext p
      simp [linkPlaqs]
    rw [← prod_filter, prod_const, h3]
  have h3 : ∀ u : ℤˣ, u ^ 2 = 1 := fun u ↦ by rw [sq, Int.units_mul_self]
  have h4 : ∀ e ∈ univ.filter fun e ↦ e ∈ pathLinks Λ q,
      (∏ p ∈ A, if pathFlux Λ (plaq p).2 e then g e else 1) = g e := fun e he ↦ by
    obtain ⟨j, hj⟩ := (h e).1 (mem_filter.1 he).2
    rw [h2, hj, pow_succ, pow_mul, h3, one_pow, one_mul]
  have h5 : ∀ e ∈ univ.filter fun e ↦ e ∉ pathLinks Λ q,
      (∏ p ∈ A, if pathFlux Λ (plaq p).2 e then g e else 1) = 1 := fun e he ↦ by
    obtain ⟨j, hj⟩ := Nat.not_odd_iff_even.1 fun h' ↦ (mem_filter.1 he).2 ((h e).2 h')
    rw [h2, hj, ← two_mul, pow_mul, h3, one_pow]
  rw [prod_congr rfl h4, prod_congr rfl h5, prod_const_one, mul_one, filter_mem_eq_inter,
    univ_inter]

omit [DecidableEq V] [Fintype V] in
/-- **Every closed path bounds a set of plaquettes**, if all fluxes occur and a configuration
without flux is a pure gauge. -/
theorem exists_bounds (hsurj : Function.Surjective (fluxMap Λ plaq))
    (hexact : ∀ g, fluxMap Λ plaq g = 1 → ∃ k, g = GroupElement.gaugeAct (Λ := Λ) k 1) {x : V}
    (q : Λ.Path x x) : ∃ A, Bounds Λ plaq q A := by
  have hone : q.holonomy (1 : E → ℤˣ) = 1 := by rw [holonomy_eq_signs, signs_one]
  let s := Function.surjInv hsurj
  have hs : ∀ μ, fluxMap Λ plaq (s μ) = μ := Function.surjInv_eq hsurj
  have hker : ∀ g g', fluxMap Λ plaq g = fluxMap Λ plaq g' → q.holonomy g = q.holonomy g' := by
    intro g g' h
    obtain ⟨k, hk⟩ := hexact (g * g') (by
      rw [fluxMap_mul, h]
      exact funext fun p ↦ Int.units_mul_self _)
    have h1 : q.holonomy (g * g') = 1 := by rw [hk, holonomy_gaugeAct_loop, hone]
    rw [holonomy_mul] at h1
    rw [eq_inv_of_mul_eq_one_left h1, Int.units_inv_eq_self]
  -- the plaquettes whose flux changes the holonomy
  let A : Finset P := univ.filter fun p ↦ q.holonomy (s (signOn {p})) = -1
  have hA : ∀ D : Finset P, q.holonomy (s (signOn D)) = (-1) ^ (A ∩ D).card := fun D ↦ by
    induction D using Finset.induction_on with
    | empty =>
      rw [inter_empty, card_empty, pow_zero, ← hone]
      refine hker _ _ ((hs _).trans (funext fun p ↦ ?_))
      rw [fluxMap, holonomy_eq_signs, signs_one]
      simp [signOn]
    | insert p D hp ih =>
      have h1 : (signOn (insert p D) : P → ℤˣ) = signOn {p} * signOn D := funext fun p' ↦ by
        by_cases h2 : p' = p
        · subst h2
          simp [signOn, hp]
        · simp [signOn, h2]
      have h2 : q.holonomy (s (signOn (insert p D))) =
          q.holonomy (s (signOn {p})) * q.holonomy (s (signOn D)) := by
        rw [← holonomy_mul]
        refine hker _ _ ?_
        rw [fluxMap_mul, hs, hs, hs, h1]
      rw [h2, ih]
      by_cases hpA : p ∈ A
      · rw [inter_insert_of_mem hpA, card_insert_of_notMem fun h ↦ hp (mem_inter.1 h).2,
          (mem_filter.1 hpA).2, pow_succ, mul_comm]
      · have h3 : q.holonomy (s (signOn {p})) = 1 := (Int.units_eq_one_or _).resolve_right
          fun h ↦ hpA (mem_filter.2 ⟨mem_univ p, h⟩)
        rw [inter_insert_of_notMem hpA, h3, one_mul]
  refine ⟨A, fun e ↦ ?_⟩
  have h1 : fluxMap Λ plaq (signOn {e}) = signOn (linkPlaqs Λ plaq e) := funext fun p ↦ by
    rw [fluxMap, holonomy_eq_signs, signs_flipSign, signOn]
    by_cases h2 : pathFlux Λ (plaq p).2 e <;>
      simp [linkPlaqs, pathLinks, h2, inter_singleton_of_notMem]
  have h2 := hA (linkPlaqs Λ plaq e)
  rw [← hker (signOn {e}) _ (h1.trans (hs _).symm), holonomy_eq_signs, signs_flipSign] at h2
  by_cases h3 : e ∈ pathLinks Λ q
  · rw [inter_singleton_of_mem h3, card_singleton, pow_one] at h2
    refine ⟨fun _ ↦ ?_, fun _ ↦ h3⟩
    by_contra h4
    rw [(Nat.not_odd_iff_even.1 h4).neg_one_pow] at h2
    exact absurd h2 (by decide)
  · rw [inter_singleton_of_notMem h3, card_empty, pow_zero] at h2
    refine ⟨fun h ↦ absurd h h3, fun h4 ↦ ?_⟩
    rw [h4.neg_one_pow] at h2
    exact absurd h2 (by decide)

/-! ### Strong coupling -/

omit [DecidableEq P] in
/-- The Fourier transform turns the gauge theory into the model with flips of the sides of the
plaquettes. -/
theorem linkFun_gaugeHam_of_fourier {κ β : ℝ} {ψ : StateSpace V E} {φ : (E → ℤˣ) → ℂ}
    (h : linkFun ψ = fourier φ) :
    linkFun (gaugeHam Λ plaq κ β ψ) = fourier (flipHam (plaqLinks Λ plaq) κ β φ) := by
  funext g
  rw [linkFun_gaugeHam, h]
  simp only [fourier_mul_flipSign, signs_mul_fourier]
  have h1 : κ * ∑ e, (fourier φ g - fourier (fun s ↦ ((s e : ℤ) : ℂ) * φ s) g) =
      ∑ s, (((character s g : ℤˣ) : ℤ) : ℂ) * ((κ * ∑ e, (1 - ((s e : ℤ) : ℂ))) * φ s) := by
    simp only [fourier, ← sum_sub_distrib]
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun s _ ↦ ?_
    simp only [mul_sum, sum_mul]
    exact sum_congr rfl fun e _ ↦ by ring
  have h2 : β * ∑ p, fourier (fun s ↦ φ (s * signOn (plaqLinks Λ plaq p))) g =
      ∑ s, (((character s g : ℤˣ) : ℤ) : ℂ) *
        (β * ∑ p, φ (s * signOn (plaqLinks Λ plaq p))) := by
    simp only [fourier]
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun s _ ↦ ?_
    simp only [mul_sum]
    exact sum_congr rfl fun p _ ↦ by ring
  rw [h1, h2, fourier, ← sum_sub_distrib]
  exact sum_congr rfl fun s _ ↦ (mul_sub _ _ _).symm

/-- **The area law at strong coupling** on a lattice where all fluxes occur. If a plaquette has at
most `k` sides, a link is on at most `d` plaquettes, and `e |β| d (k + 1) ≤ ρ κ`, `ρ < 1`, there is
a unique gauge-invariant ground state `Ω`, with a gap at least `κ`, and for every closed path `γ`
that bounds a set `A` of plaquettes

`|⟨W_γ⟩| ≤ 2 e^{|γ|/k} ρ^{|A|}`. -/
theorem exists_isVacuum_area (hsurj : Function.Surjective (fluxMap Λ plaq)) {κ β ρ : ℝ} {k d : ℕ}
    (hw : IsWeakFlip (plaqLinks Λ plaq) κ β ρ 0 k d) :
    ∃ E₀ Ω, IsVacuum (gaugeHam Λ plaq κ β) (latticeSystem Λ).physical E₀ κ Ω ∧
      ∀ (x : V) (q : Λ.Path x x) (A : Finset P), Bounds Λ plaq q A →
        ‖loopMean Λ q Ω‖ ≤ 2 * Real.exp (q.length / k) * ρ ^ A.card := by
  obtain ⟨E₀, hψ⟩ := isFlipGround hw
  set φ := flipGround (plaqLinks Λ plaq) κ β ρ
  obtain ⟨Ω, hΩ⟩ := linkFun_surjective (V := V) (fourier φ)
  have h2 : ((2 : ℂ) ^ Fintype.card E) ≠ 0 := pow_ne_zero _ two_ne_zero
  have hinj : ∀ φ₁ φ₂ : (E → ℤˣ) → ℂ, fourier φ₁ = fourier φ₂ → φ₁ = φ₂ := fun φ₁ φ₂ h ↦ by
    have h3 := congrArg fourier h
    rw [fourier_fourier, fourier_fourier] at h3
    exact smul_right_injective _ h2 h3
  have hφ0 : φ ≠ 0 := fun h ↦ by simpa [h] using hψ.apply_one
  have hΩ0 : Ω ≠ 0 := fun h ↦ hφ0 (hinj _ _ (by
    rw [← hΩ, h]
    funext g
    simp [linkFun, fourier]))
  refine ⟨E₀, Ω, ⟨?_, hΩ0, linkFun_injective ?_, fun ψ _ hψ0 lam hlam ↦ ?_⟩, fun x q A hA ↦ ?_⟩
  · -- gauge invariance
    refine (mem_physical_iff_linkFun Λ).2 fun k g ↦ ?_
    rw [hΩ, gaugeAct_eq_mul]
    refine sum_congr rfl fun s _ ↦ ?_
    set g₀ := GroupElement.gaugeAct (Λ := Λ) k 1
    by_cases hs : character s g₀ = 1
    · rw [character_mul_right, hs, one_mul]
    · have h3 : ∀ p, Even (negSet g₀ ∩ plaqLinks Λ plaq p).card := fun p ↦ by
        have h4 : (plaq p).2.holonomy g₀ = 1 := by
          rw [holonomy_gaugeAct_loop, holonomy_eq_signs, signs_one]
        rw [holonomy_eq_signs, ← flipSign_negSet g₀, signs_flipSign, inter_comm] at h4
        by_contra h5
        rw [Nat.not_even_iff_odd] at h5
        change (-1 : ℤˣ) ^ (negSet g₀ ∩ plaqLinks Λ plaq p).card = 1 at h4
        rw [h5.neg_one_pow] at h4
        exact absurd h4 (by decide)
      rw [hψ.eq_zero_of_signs_ne h3 (x := s) (by rwa [character_comm] at hs), mul_zero, mul_zero]
  · rw [linkFun_gaugeHam_of_fourier hΩ, hψ.eq, fourier_smul, linkFun_smul, hΩ]
  · set φ' := fourier (linkFun ψ)
    have h3 : linkFun (((2 : ℂ) ^ Fintype.card E) • ψ) = fourier φ' := by
      rw [linkFun_smul, fourier_fourier]
    have h4 : flipHam (plaqLinks Λ plaq) κ β φ' = lam • φ' := by
      refine hinj _ _ ?_
      rw [← linkFun_gaugeHam_of_fourier h3, map_smul, hlam, smul_comm, linkFun_smul, h3,
        fourier_smul]
    have h5 : φ' ≠ 0 := fun h ↦ hψ0 (by
      have h6 : ((2 : ℂ) ^ Fintype.card E) • ψ = 0 := linkFun_injective (by
        rw [h3, h]
        funext g
        simp [linkFun, fourier])
      exact (smul_eq_zero.1 h6).resolve_left h2)
    by_cases h6 : lam = E₀
    · refine .inl ⟨⟨((2 : ℂ) ^ Fintype.card E)⁻¹ * φ' 1, linkFun_injective ?_⟩, h6⟩
      have h7 := hψ.eq_smul φ' (h6 ▸ h4)
      rw [linkFun_smul, hΩ, mul_smul, ← fourier_smul, ← h7, ← h3, linkFun_smul, smul_smul,
        inv_mul_cancel₀ h2, one_smul]
    · exact .inr (hψ.gap lam φ' h5 h4 h6)
  · -- the Wilson loop is a flip
    have h3 : ∑ g, star (linkFun Ω g) * linkFun ((latticeSystem Λ).wilsonLoop q Ω) g =
        2 ^ Fintype.card E * ∑ s, star (φ s) * φ (s * signOn (pathLinks Λ q)) := by
      simp only [linkFun_wilsonLoop, hΩ, signs_mul_fourier]
      exact sum_star_fourier_mul_fourier φ _
    have h4 : ∑ g, star (linkFun Ω g) * linkFun Ω g =
        2 ^ Fintype.card E * ((∑ s, ‖φ s‖ ^ 2 : ℝ) : ℂ) := by
      rw [hΩ, sum_star_fourier_mul_fourier, Complex.ofReal_sum]
      congr 1
      refine sum_congr rfl fun s _ ↦ ?_
      rw [Complex.star_def, Complex.conj_mul']
      push_cast
      rfl
    have h5 : 0 < ∑ s, ‖φ s‖ ^ 2 := by
      refine sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨1, mem_univ _, ?_⟩
      rw [hψ.apply_one, norm_one, one_pow]
      exact one_pos
    have h6 := hw.norm_sum_flip_le (D := pathLinks Λ q) (𝒥 := A) fun p hp ↦ ?_
    · rw [loopMean, h3, h4, mul_div_mul_left _ _ h2, norm_div, Complex.norm_real,
        Real.norm_of_nonneg h5.le, div_le_iff₀ h5]
      refine h6.trans ?_
      have h7 : ((pathLinks Λ q).card : ℝ) ≤ q.length := by exact_mod_cast card_pathLinks_le Λ q
      have h8 := hw.pos
      gcongr
    · -- a configuration with the flux of one plaquette
      obtain ⟨g, hg⟩ := hsurj (signOn {p})
      have h7 : ∀ p', signs (plaqLinks Λ plaq p') g = signOn {p} p' := fun p' ↦ by
        rw [← hg, fluxMap, holonomy_eq_signs]
        rfl
      refine ⟨negSet g, ?_, fun p' hp' ↦ ?_⟩
      · have h8 := hA.signs_eq g
        rw [hg, signs_flipSign, inter_singleton_of_mem hp, card_singleton, pow_one,
          ← flipSign_negSet g, signs_flipSign, inter_comm] at h8
        by_contra h9
        rw [(Nat.not_odd_iff_even.1 h9).neg_one_pow] at h8
        exact absurd h8 (by decide)
      · have h8 := h7 p'
        rw [← flipSign_negSet g, signs_flipSign, inter_comm, signOn,
          ite_eq_right (by simpa using hp')] at h8
        by_contra h9
        rw [(Nat.not_even_iff_odd.1 h9).neg_one_pow] at h8
        exact absurd h8 (by decide)

/-! ### Weak coupling -/

/-- The map to the fluxes turns the gauge theory into the model with flips of the plaquettes at a
link. -/
theorem linkFun_gaugeHam_of_flux {κ β : ℝ} {ψ : StateSpace V E} {φ : (P → ℤˣ) → ℂ}
    (h : linkFun ψ = fun g ↦ φ (fluxMap Λ plaq g)) (g : E → ℤˣ) :
    linkFun (gaugeHam Λ plaq κ β ψ) g = flipHam (linkPlaqs Λ plaq) β κ φ (fluxMap Λ plaq g) +
      ((κ * Fintype.card E - β * Fintype.card P : ℝ) : ℂ) * φ (fluxMap Λ plaq g) := by
  have h1 : ∀ e, fluxMap Λ plaq (g * signOn {e}) =
      fluxMap Λ plaq g * signOn (linkPlaqs Λ plaq e) := fun e ↦ by
    rw [fluxMap_mul]
    congr 1
    funext p
    rw [fluxMap, holonomy_eq_signs, signs_flipSign, signOn]
    by_cases h2 : pathFlux Λ (plaq p).2 e <;>
      simp [linkPlaqs, pathLinks, h2, inter_singleton_of_notMem]
  have h2 : ∀ p, signs (plaqLinks Λ plaq p) g = fluxMap Λ plaq g p := fun p ↦
    (holonomy_eq_signs Λ (plaq p).2 g).symm
  rw [linkFun_gaugeHam, h]
  simp only [h1, h2, flipHam, sum_sub_distrib, ← sum_mul, sum_const, card_univ, nsmul_eq_mul,
    mul_one]
  push_cast
  ring

omit [DecidableEq V] [Fintype V] in
/-- Every configuration of fluxes occurs equally often. -/
theorem sum_comp_fluxMap (hsurj : Function.Surjective (fluxMap Λ plaq)) :
    ∃ N : ℕ, N ≠ 0 ∧ ∀ F : (P → ℤˣ) → ℂ, ∑ g, F (fluxMap Λ plaq g) = N * ∑ μ, F μ := by
  classical
  let f : (E → ℤˣ) →* (P → ℤˣ) := MonoidHom.mk' (fluxMap Λ plaq) (fluxMap_mul Λ plaq)
  refine ⟨(univ.filter fun g ↦ fluxMap Λ plaq g = 1).card, ?_, fun F ↦ ?_⟩
  · have h1 : (1 : E → ℤˣ) ∈ univ.filter fun g ↦ fluxMap Λ plaq g = 1 :=
      mem_filter.2 ⟨mem_univ _, f.map_one⟩
    exact (card_pos.2 ⟨1, h1⟩).ne'
  · rw [← sum_fiberwise univ (fluxMap Λ plaq) fun g ↦ F (fluxMap Λ plaq g), mul_sum]
    refine sum_congr rfl fun μ _ ↦ ?_
    rw [sum_congr rfl fun g hg ↦ by rw [(mem_filter.1 hg).2], sum_const, nsmul_eq_mul]
    congr 2
    exact MonoidHom.card_fiber_eq_of_mem_range f (hsurj μ) ⟨1, f.map_one⟩

/-- **The perimeter law at weak coupling** on a lattice where all fluxes occur and a configuration
without flux is a pure gauge. Let a link be on at most `k` plaquettes and a plaquette have at most
`d` sides, let `e · e^{2k} |κ| d (k + 1) ≤ ρ β`, `ρ < 1`, and let `lev p p'` be a distance of the
plaquettes that varies in `p'` by at most one between plaquettes with a common side, with
`Σ_p ρ^{lev p p'} ≤ K`. There is a unique gauge-invariant ground state `Ω`, with a gap at least `β`,
and for every closed path `γ` that bounds a set of plaquettes

`|⟨W_γ⟩| ≥ exp(-(K/k) |γ|)`. -/
theorem exists_isVacuum_perimeter (hsurj : Function.Surjective (fluxMap Λ plaq))
    (hexact : ∀ g, fluxMap Λ plaq g = 1 → ∃ k, g = GroupElement.gaugeAct (Λ := Λ) k 1)
    {κ β ρ : ℝ} {k d : ℕ} (hw : IsWeakFlip (linkPlaqs Λ plaq) β κ ρ 2 k d) {lev : P → P → ℕ}
    {K : ℝ} (hlev0 : ∀ p, lev p p = 0) (hlev : ∀ p, IsLevel (linkPlaqs Λ plaq) (lev p))
    (hK0 : 0 ≤ K) (hK : ∀ p', ∑ p, ρ ^ lev p p' ≤ K) :
    ∃ E₀ Ω, IsVacuum (gaugeHam Λ plaq κ β) (latticeSystem Λ).physical E₀ β Ω ∧
      ∀ (x : V) (q : Λ.Path x x) (A : Finset P), Bounds Λ plaq q A →
        Real.exp (-(K / k * q.length)) ≤ ‖loopMean Λ q Ω‖ := by
  obtain ⟨E₁, hψ⟩ := isFlipGround (hw.zero : IsWeakFlip (linkPlaqs Λ plaq) β κ ρ 0 k d)
  set φ := flipGround (linkPlaqs Λ plaq) β κ ρ
  set C : ℝ := κ * Fintype.card E - β * Fintype.card P
  obtain ⟨Ω, hΩ⟩ := linkFun_surjective (V := V) fun g : E → ℤˣ ↦ φ (fluxMap Λ plaq g)
  have hΩ' : ∀ g, linkFun Ω g = φ (fluxMap Λ plaq g) := congrFun hΩ
  obtain ⟨N, hN, hsum⟩ := sum_comp_fluxMap hsurj
  have hone : fluxMap Λ plaq 1 = 1 := funext fun p ↦ by
    rw [fluxMap, holonomy_eq_signs, signs_one, Pi.one_apply]
  have hΩ1 : linkFun Ω 1 = 1 := by rw [hΩ', hone, hψ.apply_one]
  refine ⟨E₁ + C, Ω, ⟨?_, ?_, linkFun_injective ?_, fun ψ hψp hψ0 lam hlam ↦ ?_⟩,
    fun x q A hA ↦ ?_⟩
  · refine (mem_physical_iff_linkFun Λ).2 fun k g ↦ ?_
    rw [hΩ', hΩ', fluxMap_gaugeAct]
  · intro h
    rw [h] at hΩ1
    simp [linkFun] at hΩ1
  · funext g
    rw [linkFun_gaugeHam_of_flux hΩ, hψ.eq, linkFun_smul, Pi.smul_apply, Pi.smul_apply, hΩ',
      smul_eq_mul, smul_eq_mul]
    simp only [C]
    push_cast
    ring
  · -- a gauge-invariant function depends on the fluxes only
    let s := Function.surjInv hsurj
    have hs : ∀ μ, fluxMap Λ plaq (s μ) = μ := Function.surjInv_eq hsurj
    let φ' : (P → ℤˣ) → ℂ := fun μ ↦ linkFun ψ (s μ)
    have h1 : linkFun ψ = fun g ↦ φ' (fluxMap Λ plaq g) := funext fun g ↦ by
      obtain ⟨k, hk⟩ := hexact (s (fluxMap Λ plaq g) * g) (by
        rw [fluxMap_mul, hs]
        exact funext fun p ↦ Int.units_mul_self _)
      have h2 : s (fluxMap Λ plaq g) = GroupElement.gaugeAct (Λ := Λ) k g := by
        rw [gaugeAct_eq_mul, ← hk, mul_assoc,
          show g * g = 1 from funext fun e ↦ Int.units_mul_self _, mul_one]
      change _ = linkFun ψ (s (fluxMap Λ plaq g))
      rw [h2, (mem_physical_iff_linkFun Λ).1 hψp]
    have h2 : flipHam (linkPlaqs Λ plaq) β κ φ' = (lam - C) • φ' := funext fun μ ↦ by
      have h3 := linkFun_gaugeHam_of_flux (κ := κ) (β := β) h1 (s μ)
      rw [hlam, linkFun_smul, hs] at h3
      have h4 : (lam • linkFun ψ) (s μ) = lam * φ' μ := rfl
      rw [h4] at h3
      rw [Pi.smul_apply, smul_eq_mul]
      linear_combination -h3
    have h3 : φ' ≠ 0 := fun h ↦ hψ0 (linkFun_injective (by
      rw [h1, h]
      funext g
      simp [linkFun]))
    by_cases h4 : lam - C = E₁
    · refine .inl ⟨⟨φ' 1, linkFun_injective ?_⟩, ?_⟩
      · have h5 := hψ.eq_smul φ' (h4 ▸ h2)
        rw [linkFun_smul, h1, hΩ]
        exact funext fun g ↦ congrFun h5 _
      · push_cast
        linear_combination h4
    · obtain ⟨r, hr, h5⟩ := hψ.gap _ φ' h3 h2 h4
      refine .inr ⟨r + C, ?_, by linarith⟩
      push_cast
      linear_combination hr
  · have h3 : ∑ g, star (linkFun Ω g) * linkFun ((latticeSystem Λ).wilsonLoop q Ω) g =
        N * ∑ μ, star (φ μ) * ((((signs A μ : ℤˣ) : ℤ) : ℂ) * φ μ) := by
      simp only [linkFun_wilsonLoop, hΩ', hA.signs_eq]
      exact hsum fun μ ↦ star (φ μ) * ((((signs A μ : ℤˣ) : ℤ) : ℂ) * φ μ)
    have h4 : ∑ g, star (linkFun Ω g) * linkFun Ω g = N * ((∑ μ, ‖φ μ‖ ^ 2 : ℝ) : ℂ) := by
      simp only [hΩ']
      rw [hsum fun μ ↦ star (φ μ) * φ μ, Complex.ofReal_sum]
      congr 1
      refine sum_congr rfl fun s _ ↦ ?_
      rw [Complex.star_def, Complex.conj_mul']
      push_cast
      rfl
    have h5 : 0 < ∑ μ, ‖φ μ‖ ^ 2 := by
      refine sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨1, mem_univ _, ?_⟩
      rw [hψ.apply_one, norm_one, one_pow]
      exact one_pos
    have h6 := hw.exp_le_norm_sum_signs hlev0 hlev hK0 hK A
    rw [loopMean, h3, h4, mul_div_mul_left _ _ (Nat.cast_ne_zero.2 hN), norm_div,
      Complex.norm_real, Real.norm_of_nonneg h5.le, le_div_iff₀ h5]
    refine le_trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (neg_le_neg ?_)) h5.le) h6
    have h7 : (univ.filter fun e ↦ Odd (A ∩ linkPlaqs Λ plaq e).card) = pathLinks Λ q := by
      ext e
      rw [mem_filter, hA e]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨mem_univ e, h⟩⟩
    rw [h7]
    have h8 : ((pathLinks Λ q).card : ℝ) ≤ q.length := by exact_mod_cast card_pathLinks_le Λ q
    gcongr

omit [DecidableEq V] [Fintype V] in
/-- A closed path bounds `A` if its Wilson loop is the product of the plaquettes in `A`. -/
theorem bounds_of_holonomy {x : V} {q : Λ.Path x x} {A : Finset P}
    (h : ∀ g, q.holonomy g = signs A (fluxMap Λ plaq g)) : Bounds Λ plaq q A := fun e ↦ by
  have h1 : fluxMap Λ plaq (signOn {e}) = signOn (linkPlaqs Λ plaq e) := funext fun p ↦ by
    rw [fluxMap, holonomy_eq_signs, signs_flipSign, signOn]
    by_cases h2 : pathFlux Λ (plaq p).2 e <;>
      simp [linkPlaqs, pathLinks, h2, inter_singleton_of_notMem]
  have h2 := h (signOn {e})
  rw [h1, holonomy_eq_signs, signs_flipSign, signs_flipSign] at h2
  by_cases h3 : e ∈ pathLinks Λ q
  · rw [inter_singleton_of_mem h3, card_singleton, pow_one] at h2
    refine ⟨fun _ ↦ ?_, fun _ ↦ h3⟩
    by_contra h4
    rw [(Nat.not_odd_iff_even.1 h4).neg_one_pow] at h2
    exact absurd h2 (by decide)
  · rw [inter_singleton_of_notMem h3, card_empty, pow_zero] at h2
    refine ⟨fun h ↦ absurd h h3, fun h4 ↦ ?_⟩
    rw [h4.neg_one_pow] at h2
    exact absurd h2 (by decide)

end Lattice

/-! ### The rectangle -/

section Rectangle

variable {m n : ℕ}

/-- The plaquettes at a link of the rectangle are those of which it is the lower, right, upper or
left side. -/
theorem mem_linkPlaqs_rectangle {e : (Fin m × Fin (n + 1)) ⊕ (Fin (m + 1) × Fin n)}
    {p : Fin m × Fin n} : p ∈ linkPlaqs (squareRectangle m n) (squareRectanglePlaquettes m n) e ↔
      e = Sum.inl (p.1, p.2.castSucc) ∨ e = Sum.inr (p.1.succ, p.2) ∨
        e = Sum.inl (p.1, p.2.succ) ∨ e = Sum.inr (p.1.castSucc, p.2) := by
  rw [linkPlaqs, mem_filter, pathFlux_rectanglePlaquette, decide_eq_true_eq]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨mem_univ p, h⟩⟩

theorem card_linkPlaqs_rectangle_le (e : (Fin m × Fin (n + 1)) ⊕ (Fin (m + 1) × Fin n)) :
    (linkPlaqs (squareRectangle m n) (squareRectanglePlaquettes m n) e).card ≤ 2 := by
  refine le_trans (card_le_card fun p hp ↦ ?_) (card_filter_mem_links_rectanglePlaquette_le e)
  refine mem_filter.2 ⟨mem_univ p, ?_⟩
  by_contra h
  have h1 := (mem_filter.1 hp).2
  simp [pathFlux, Lattice.Path.flow_eq_zero_of_notMem_links _ h] at h1

theorem card_plaqLinks_rectangle_le (p : Fin m × Fin n) :
    (plaqLinks (squareRectangle m n) (squareRectanglePlaquettes m n) p).card ≤ 4 :=
  card_pathLinks_le _ _

/-- The condition of strong coupling, `10 e |β| ≤ ρ κ`. -/
theorem isWeakFlip_strong {κ β ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < 1) (hκ : 0 < κ)
    (h : 10 * Real.exp 1 * |β| ≤ ρ * κ) :
    IsWeakFlip (plaqLinks (squareRectangle m n) (squareRectanglePlaquettes m n)) κ β ρ 0 4 2 where
  pos := hρ0
  lt_one := hρ
  field_pos := hκ
  tilt_nonneg := le_rfl
  one_le := by norm_num
  card_le := card_plaqLinks_rectangle_le
  degree_le e := by
    refine le_trans (card_le_card fun p hp ↦ ?_) (card_linkPlaqs_rectangle_le e)
    exact mem_filter.2 ⟨mem_univ p, (mem_filter.1 (mem_filter.1 hp).2).2⟩
  weak := by
    rw [zero_mul, Real.exp_zero, one_mul]
    push_cast
    linarith

/-- The condition of weak coupling, `12 e⁵ |κ| ≤ ρ β`. -/
theorem isWeakFlip_weak {κ β ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < 1) (hβ : 0 < β)
    (h : 12 * Real.exp 5 * |κ| ≤ ρ * β) :
    IsWeakFlip (linkPlaqs (squareRectangle m n) (squareRectanglePlaquettes m n)) β κ ρ 2 2 4 where
  pos := hρ0
  lt_one := hρ
  field_pos := hβ
  tilt_nonneg := zero_le_two
  one_le := by norm_num
  card_le := card_linkPlaqs_rectangle_le
  degree_le p := by
    refine le_trans (card_le_card fun e he ↦ ?_) (card_plaqLinks_rectangle_le p)
    exact mem_filter.2 ⟨mem_univ e, (mem_filter.1 (mem_filter.1 he).2).2⟩
  weak := by
    have h1 : Real.exp 5 = Real.exp 1 * Real.exp (2 * (2 : ℕ)) := by
      rw [← Real.exp_add]
      norm_num
    rw [h1] at h
    push_cast at h ⊢
    linarith

/-- The distance `|i - i'| + |j - j'|` of two plaquettes. -/
def plaqDist (p p' : Fin m × Fin n) : ℕ :=
  ((p.1 : ℤ) - p'.1).natAbs + ((p.2 : ℤ) - p'.2).natAbs

/-- The distance of plaquettes from a fixed one varies by at most one between plaquettes with a
common side. -/
theorem isLevel_plaqDist (p : Fin m × Fin n) :
    IsLevel (linkPlaqs (squareRectangle m n) (squareRectanglePlaquettes m n)) (plaqDist p) := by
  intro e a ha b hb
  rw [mem_linkPlaqs_rectangle] at ha hb
  obtain ⟨a₁, a₂⟩ := a
  obtain ⟨b₁, b₂⟩ := b
  rcases ha with rfl | rfl | rfl | rfl <;>
  · simp only [Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, Prod.mk.injEq, Fin.ext_iff,
      Fin.val_castSucc, Fin.val_succ, false_or, or_false] at hb
    simp only [plaqDist]
    omega

private theorem sum_line_le {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < 1) (c : Fin m) :
    ∑ i : Fin m, ρ ^ ((i : ℤ) - c).natAbs ≤ (1 + ρ) / (1 - ρ) := by
  have h1 : 0 < 1 - ρ := sub_pos.2 hρ
  have hgeom : ∀ N : ℕ, ∑ i ∈ range N, ρ ^ i ≤ 1 / (1 - ρ) := fun N ↦ by
    rw [le_div_iff₀ h1, geom_sum_mul_neg]
    linarith [pow_pos hρ0 N]
  have h2 : ∑ i : Fin m, ρ ^ ((i : ℤ) - c).natAbs ≤
      ∑ i ∈ range (c + m), ρ ^ ((i : ℤ) - c).natAbs := by
    rw [Fin.sum_univ_eq_sum_range fun i : ℕ ↦ ρ ^ ((i : ℤ) - c).natAbs]
    exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_add_left _ _))
      fun _ _ _ ↦ pow_nonneg hρ0.le _
  have h3 : ∑ i ∈ range c, ρ ^ ((i : ℤ) - c).natAbs = ρ * ∑ i ∈ range c, ρ ^ i := by
    rw [← sum_range_reflect, mul_sum]
    refine sum_congr rfl fun i hi ↦ ?_
    rw [← pow_succ']
    congr 1
    have := mem_range.1 hi
    omega
  have h4 : ∑ i ∈ range m, ρ ^ (((c + i : ℕ) : ℤ) - c).natAbs = ∑ i ∈ range m, ρ ^ i :=
    sum_congr rfl fun i _ ↦ by
      congr 1
      omega
  refine h2.trans ?_
  rw [sum_range_add, h3, h4, add_div, add_comm]
  refine add_le_add (hgeom m) ((mul_le_mul_of_nonneg_left (hgeom c) hρ0.le).trans_eq ?_)
  rw [mul_one_div]

/-- For `0 < ρ < 1`, `Σ_p ρ^{dist(p, p')} ≤ ((1 + ρ)/(1 - ρ))²` on every rectangle. -/
theorem sum_pow_plaqDist_le {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < 1) (p' : Fin m × Fin n) :
    ∑ p, ρ ^ plaqDist p p' ≤ ((1 + ρ) / (1 - ρ)) ^ 2 := by
  rw [Fintype.sum_prod_type]
  simp only [plaqDist, pow_add]
  rw [← sum_mul_sum, sq]
  have h1 : 0 < 1 - ρ := sub_pos.2 hρ
  exact mul_le_mul (sum_line_le hρ0 hρ p'.1) (sum_line_le hρ0 hρ p'.2)
    (sum_nonneg fun _ _ ↦ pow_nonneg hρ0.le _) (by positivity)

/-- **The area law of the `ℤ₂` gauge theory at strong coupling**: for `κ > 0` and
`10 e |β| ≤ ρ κ`, `ρ < 1`, on every open `m × n` rectangle, there is a unique gauge-invariant ground
state, with a gap at least `κ`, and for every closed path `γ` that bounds the set `A` of plaquettes

`|⟨W_γ⟩| ≤ 2 e^{|γ|/4} ρ^{|A|}`. -/
theorem exists_isVacuum_area_law (m n : ℕ) {κ β ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < 1) (hκ : 0 < κ)
    (h : 10 * Real.exp 1 * |β| ≤ ρ * κ) :
    ∃ E₀ Ω, IsVacuum (gaugeHam (squareRectangle m n) (squareRectanglePlaquettes m n) κ β)
        (latticeSystem (squareRectangle m n)).physical E₀ κ Ω ∧
      ∀ x (q : (squareRectangle m n).Path x x) (A : Finset (Fin m × Fin n)),
        Bounds (squareRectangle m n) (squareRectanglePlaquettes m n) q A →
          ‖loopMean (squareRectangle m n) q Ω‖ ≤ 2 * Real.exp (q.length / 4) * ρ ^ A.card := by
  have h1 := exists_isVacuum_area fluxMap_rectangle_surjective
    (isWeakFlip_strong (m := m) (n := n) hρ0 hρ hκ h)
  exact_mod_cast h1

/-- **The perimeter law of the `ℤ₂` gauge theory at weak coupling**: for `β > 0` and
`12 e⁵ |κ| ≤ ρ β`, `ρ < 1`, on every open `m × n` rectangle, there is a unique gauge-invariant
ground state, with a gap at least `β`, and for every closed path `γ`

`|⟨W_γ⟩| ≥ exp(-(1/2) ((1 + ρ)/(1 - ρ))² |γ|)`. -/
theorem exists_isVacuum_perimeter_law (m n : ℕ) {κ β ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < 1)
    (hβ : 0 < β) (h : 12 * Real.exp 5 * |κ| ≤ ρ * β) :
    ∃ E₀ Ω, IsVacuum (gaugeHam (squareRectangle m n) (squareRectanglePlaquettes m n) κ β)
        (latticeSystem (squareRectangle m n)).physical E₀ β Ω ∧
      ∀ x (q : (squareRectangle m n).Path x x),
        Real.exp (-(((1 + ρ) / (1 - ρ)) ^ 2 / 2 * q.length)) ≤
          ‖loopMean (squareRectangle m n) q Ω‖ := by
  obtain ⟨E₀, Ω, h1, h2⟩ := exists_isVacuum_perimeter fluxMap_rectangle_surjective
    exists_gaugeAct_of_fluxMap_rectangle_eq_one (isWeakFlip_weak (m := m) (n := n) hρ0 hρ hβ h)
    (lev := plaqDist) (fun p ↦ by simp [plaqDist]) isLevel_plaqDist (sq_nonneg _)
    (sum_pow_plaqDist_le hρ0 hρ)
  refine ⟨E₀, Ω, h1, fun x q ↦ ?_⟩
  obtain ⟨A, hA⟩ := exists_bounds fluxMap_rectangle_surjective
    exists_gaugeAct_of_fluxMap_rectangle_eq_one q
  exact_mod_cast h2 x q A hA

/-! ### Rectangular loops -/

private theorem exists_row (b : Fin (n + 1)) (a : Fin (m + 1)) :
    ∃ q : (squareRectangle m n).Path (0, b) (a, b), q.length = a ∧
      ∀ g : (Fin m × Fin (n + 1)) ⊕ (Fin (m + 1) × Fin n) → ℤˣ,
        q.holonomy g = prefixProd (fun i ↦ g (Sum.inl (i, b))) a := by
  induction a using Fin.induction with
  | zero => exact ⟨.nil _, rfl, fun g ↦ by simp [Lattice.Path.holonomy]⟩
  | succ i ih =>
    obtain ⟨q, h1, h2⟩ := ih
    let r : (squareRectangle m n).Path (i.castSucc, b) (i.succ, b) :=
      .forward (Sum.inl (i, b)) (.nil _)
    have h3 : r.length = 1 := rfl
    have h4 : ∀ g : _ → ℤˣ, r.holonomy g = g (Sum.inl (i, b)) := fun g ↦ mul_one _
    refine ⟨q.append r, ?_, fun g ↦ ?_⟩
    · rw [Lattice.Path.length_append, h1, h3, Fin.val_castSucc, Fin.val_succ]
    · rw [Lattice.Path.holonomy_append, h2, h4, Fin.val_succ, prefixProd_succ, Fin.val_castSucc]

private theorem exists_column (a : Fin (m + 1)) (b : Fin (n + 1)) :
    ∃ q : (squareRectangle m n).Path (a, 0) (a, b), q.length = b ∧
      ∀ g : (Fin m × Fin (n + 1)) ⊕ (Fin (m + 1) × Fin n) → ℤˣ,
        q.holonomy g = prefixProd (fun j ↦ g (Sum.inr (a, j))) b := by
  induction b using Fin.induction with
  | zero => exact ⟨.nil _, rfl, fun g ↦ by simp [Lattice.Path.holonomy]⟩
  | succ j ih =>
    obtain ⟨q, h1, h2⟩ := ih
    let r : (squareRectangle m n).Path (a, j.castSucc) (a, j.succ) :=
      .forward (Sum.inr (a, j)) (.nil _)
    have h3 : r.length = 1 := rfl
    have h4 : ∀ g : _ → ℤˣ, r.holonomy g = g (Sum.inr (a, j)) := fun g ↦ mul_one _
    refine ⟨q.append r, ?_, fun g ↦ ?_⟩
    · rw [Lattice.Path.length_append, h1, h3, Fin.val_castSucc, Fin.val_succ]
    · rw [Lattice.Path.holonomy_append, h2, h4, Fin.val_succ, prefixProd_succ, Fin.val_castSucc]

/-- The product of the fluxes of the plaquettes of an `a × b` rectangle is the product of the signs
of the links around it. -/
private theorem prefixProd_flux (g : (Fin m × Fin (n + 1)) ⊕ (Fin (m + 1) × Fin n) → ℤˣ)
    (a : Fin (m + 1)) (b : Fin (n + 1)) :
    prefixProd (fun i ↦ prefixProd (fun j ↦
        fluxMap (squareRectangle m n) (squareRectanglePlaquettes m n) g (i, j)) b) a =
      prefixProd (fun i ↦ g (Sum.inl (i, 0))) a * prefixProd (fun j ↦ g (Sum.inr (a, j))) b *
        prefixProd (fun i ↦ g (Sum.inl (i, b))) a * prefixProd (fun j ↦ g (Sum.inr (0, j))) b := by
  have h1 : ∀ i : Fin m, prefixProd (fun j ↦
      fluxMap (squareRectangle m n) (squareRectanglePlaquettes m n) g (i, j)) b =
      g (Sum.inl (i, 0)) * prefixProd (fun j ↦ g (Sum.inr (i.succ, j))) b * g (Sum.inl (i, b)) *
        prefixProd (fun j ↦ g (Sum.inr (i.castSucc, j))) b := fun i ↦ by
    induction b using Fin.induction with
    | zero => simp [Int.units_mul_self]
    | succ j ih =>
      rw [Fin.val_castSucc] at ih
      rw [Fin.val_succ, prefixProd_succ, ih, prefixProd_succ, prefixProd_succ, fluxMap_rectangle]
      exact (by decide : ∀ x y z w u v t : ℤˣ,
        x * y * z * w * (z * u * v * t) = x * (y * u) * v * (w * t)) _ _ _ _ _ _ _
  induction a using Fin.induction with
  | zero => simp [Int.units_mul_self]
  | succ i ih =>
    rw [Fin.val_castSucc] at ih
    rw [Fin.val_succ, prefixProd_succ, ih, h1, prefixProd_succ, prefixProd_succ]
    exact (by decide : ∀ x y z w u v t : ℤˣ,
      x * y * z * w * (u * v * t * y) = x * u * v * (z * t) * w) _ _ _ _ _ _ _

/-- **The rectangular loops**: for `a ≤ m` and `b ≤ n` there is a closed path of length `2 (a + b)`
that bounds a set of `a b` plaquettes. -/
theorem exists_rectangular_loop {a b : ℕ} (ha : a ≤ m) (hb : b ≤ n) :
    ∃ (q : (squareRectangle m n).Path (0, 0) (0, 0)) (A : Finset (Fin m × Fin n)),
      Bounds (squareRectangle m n) (squareRectanglePlaquettes m n) q A ∧ q.length = 2 * (a + b) ∧
        A.card = a * b := by
  obtain ⟨a, rfl⟩ : ∃ a' : Fin (m + 1), (a' : ℕ) = a := ⟨⟨a, by omega⟩, rfl⟩
  obtain ⟨b, rfl⟩ : ∃ b' : Fin (n + 1), (b' : ℕ) = b := ⟨⟨b, by omega⟩, rfl⟩
  obtain ⟨q₁, h1, h1'⟩ := exists_row (m := m) (0 : Fin (n + 1)) a
  obtain ⟨q₂, h2, h2'⟩ := exists_column a b
  obtain ⟨q₃, h3, h3'⟩ := exists_row (m := m) b a
  obtain ⟨q₄, h4, h4'⟩ := exists_column (n := n) (0 : Fin (m + 1)) b
  refine ⟨((q₁.append q₂).append q₃.reverse).append q₄.reverse,
    (univ.filter fun i : Fin m ↦ (i : ℕ) < a) ×ˢ univ.filter fun j : Fin n ↦ (j : ℕ) < b,
    bounds_of_holonomy fun g ↦ ?_, ?_, ?_⟩
  · rw [Lattice.Path.holonomy_append, Lattice.Path.holonomy_append, Lattice.Path.holonomy_append,
      Lattice.Path.holonomy_reverse, Lattice.Path.holonomy_reverse, h1', h2', h3', h4',
      Int.units_inv_eq_self, Int.units_inv_eq_self, ← prefixProd_flux, signs, prod_product]
    simp only [prod_filter, prefixProd]
  · rw [Lattice.Path.length_append, Lattice.Path.length_append, Lattice.Path.length_append,
      Lattice.Path.length_reverse, Lattice.Path.length_reverse, h1, h2, h3, h4]
    ring
  · rw [card_product, Fin.card_filter_val_lt, Fin.card_filter_val_lt, min_eq_right ha,
      min_eq_right hb]

/-- **A gap does not decide between the area law and the perimeter law.** For the `ℤ₂` gauge theory
on the open `m × n` rectangle, with constants that do not depend on `m` and `n`:

* for `κ > 0` and `3600 |β| ≤ κ` the gauge-invariant ground state is unique, with a gap at least
  `κ`, and `|⟨W_γ⟩| ≤ 2 e^{|γ|/4} 2^{-|A|}` for every closed path `γ` that bounds the set `A` of
  plaquettes;
* for `β > 0` and `3600 |κ| ≤ β` it is unique, with a gap at least `β`, and
  `|⟨W_γ⟩| ≥ e^{-(9/2) |γ|}` for every closed path `γ`.

For the rectangular loops of `LGT.Z2.exists_rectangular_loop`, `|γ| = 2 (a + b)` and `|A| = a b`. -/
theorem gap_and_wilsonLoops (m n : ℕ) (κ β : ℝ) :
    (0 < κ → 3600 * |β| ≤ κ →
      ∃ E₀ Ω, IsVacuum (gaugeHam (squareRectangle m n) (squareRectanglePlaquettes m n) κ β)
          (latticeSystem (squareRectangle m n)).physical E₀ κ Ω ∧
        ∀ x (q : (squareRectangle m n).Path x x) (A : Finset (Fin m × Fin n)),
          Bounds (squareRectangle m n) (squareRectanglePlaquettes m n) q A →
            ‖loopMean (squareRectangle m n) q Ω‖ ≤
              2 * Real.exp (q.length / 4) * (1 / 2) ^ A.card) ∧
    (0 < β → 3600 * |κ| ≤ β →
      ∃ E₀ Ω, IsVacuum (gaugeHam (squareRectangle m n) (squareRectanglePlaquettes m n) κ β)
          (latticeSystem (squareRectangle m n)).physical E₀ β Ω ∧
        ∀ x (q : (squareRectangle m n).Path x x),
          Real.exp (-(9 / 2 * q.length)) ≤ ‖loopMean (squareRectangle m n) q Ω‖) := by
  have he := Real.exp_one_lt_d9
  have h0 := Real.exp_pos 1
  constructor
  · intro hκ h
    exact exists_isVacuum_area_law m n (by norm_num) (by norm_num) hκ
      (by nlinarith [abs_nonneg β])
  · intro hβ h
    have h5 : Real.exp 5 ≤ 150 := by
      have h6 : Real.exp 5 = Real.exp 1 ^ 5 := by
        rw [← Real.exp_natCast_mul]
        norm_num
      rw [h6]
      exact (pow_le_pow_left₀ h0.le he.le 5).trans (by norm_num)
    obtain ⟨E₀, Ω, h1, h2⟩ := exists_isVacuum_perimeter_law m n (ρ := 1 / 2) (by norm_num)
      (by norm_num) hβ (κ := κ) (by nlinarith [abs_nonneg κ])
    refine ⟨E₀, Ω, h1, fun x q ↦ le_trans (le_of_eq ?_) (h2 x q)⟩
    norm_num

end Rectangle

end Z2

end LGT

end
