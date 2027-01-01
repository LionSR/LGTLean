/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.SquareTorus
import LGTLean.Models.PureGauge.MagneticGroundSpace

/-!
# Product states of the links and the Gauss law

On a lattice without loops, a product state `⊗_e φ_e` of the links that obeys the Gauss law, with
or without static charges, has a wave function without zeros: a gauge transformation at the source
of a link moves the group element of this link alone to any other, up to changes on other links,
which do not matter for a product. So such a state has a component with nontrivial holonomy around
every plaquette that can have one. It follows that for a nontrivial gauge group **no product state
of the links is a ground state of the magnetic Hamiltonian in the gauge-invariant sector**, the
limit of weak coupling.

Without the Gauss law there is one, the state in which every link is at the identity. The two
conditions together, trivial holonomies and the Gauss law, exclude product states.

**Corrected (false-source, weak-coupling ground state):** the source states for the `ℤ₃` theory
on the square lattice with the Gauss law imposed that the ground state for `g² → 0` "is again a
product state", as the ground state for `g² → ∞`, in which every link has zero electric flux. The
state fixed by all Gauss operators and all plaquette operators is a ground state of the quantum
double (`LGT.GroupElement.quantumDoubleGroundSpace`) and not a product over the links. See
`docs/paper-gaps/rbc20_weak_coupling_product_state.tex`.

The group is arbitrary, possibly infinite, and the lattice an arbitrary finite one without loops;
the scalars are a domain.

Source: arXiv:2007.11630, `Energy.tex` lines 1–5 and `appendix.tex` lines 38–39; the Gauss law and
the plaquette operators are in `theory.tex`.

## Main results

* `LGT.GroupElement.apply_ne_zero_of_gaugeAct` — the factors of a product that is covariant under
  gauge transformations have no zeros.
* `LGT.GroupElement.productState_eq_zero` — **no nonzero product state obeys the Gauss law and
  has trivial holonomy around a plaquette**.
* `LGT.GroupElement.productState_notMem_quantumDoubleGroundSpace`,
  `LGT.GroupElement.productState_notMem_magneticGroundSpace` — the ground states of the quantum
  double and of the magnetic Hamiltonian.
* `LGT.GroupElement.productState_notMem_squareTorus` — the square torus.
* `LGT.GroupElement.flatProjector_tensorBasis_one` — without the Gauss law there is a product
  state with trivial holonomies.
-/

open scoped TensorProduct
open ManyBody

noncomputable section

namespace LGT

namespace GroupElement

variable {G : Type*} [Group G] {V E : Type*} [DecidableEq V] [Fintype E] {Λ : Lattice V E}

omit [DecidableEq V] in
/-- **A product over the links that is covariant under gauge transformations has no zeros**, on a
lattice without loops: if `∏_e φ_e` vanishes at no gauge transform of some configuration `g`, then
`φ_e(x) ≠ 0` for all `e` and `x`. -/
theorem apply_ne_zero_of_gaugeAct {R : Type*} [CommMonoidWithZero R] [NoZeroDivisors R]
    [Nontrivial R] (hΛ : ∀ e, Λ.src e ≠ Λ.dst e) {φ : E → G → R} {g : E → G}
    (hφ : ∀ k : V → G, ∏ e, φ e (gaugeAct (Λ := Λ) k g e) ≠ 0) (e : E) (x : G) : φ e x ≠ 0 := by
  classical
  have h := Finset.prod_ne_zero_iff.1 (hφ (Pi.mulSingle (Λ.src e) (x * (g e)⁻¹))) e
    (Finset.mem_univ e)
  simpa [gaugeAct, Pi.mulSingle_eq_of_ne (hΛ e).symm] using h

variable {𝕜 : Type*} [CommRing 𝕜] [IsDomain 𝕜] [DecidableEq E] [Fintype V]

/-- A product state of the links, times states of the trivial matter. -/
def productState (a : V → Unit →₀ 𝕜) (φ : E → G →₀ 𝕜) : PureState 𝕜 G V E :=
  PiTensorProduct.tprod 𝕜 a ⊗ₜ PiTensorProduct.tprod 𝕜 φ

omit [Group G] [DecidableEq V] [DecidableEq E] [IsDomain 𝕜] in
theorem repr_productState (a : V → Unit →₀ 𝕜) (φ : E → G →₀ 𝕜) (p : (V → Unit) × (E → G)) :
    (pureBasis 𝕜 G V E).repr (productState a φ) p =
      (∏ v, a v (p.1 v)) * ∏ e, φ e (p.2 e) := by
  obtain ⟨m, g⟩ := p
  rw [productState, pureBasis, tensorBasisBasis, Module.Basis.tensorProduct_repr_tmul_apply,
    basisVecBasis, basisVecBasis, Basis.piTensorProduct_repr_tprod_apply,
    Basis.piTensorProduct_repr_tprod_apply, smul_eq_mul, mul_comm]
  rfl

variable [DecidableEq G]

/-- **No nonzero product state of the links obeys the Gauss law and has trivial holonomy around a
plaquette.** The gauge transformations may multiply the state by scalars, as in a sector with
static charges, and the plaquette is one that follows some link `e` a number `m` of times, counted
with signs, with `x ^ m ≠ 1` for some group element `x`; for a link followed once this says that
the group is not trivial. -/
theorem productState_eq_zero {n : Type*} [Fintype n] [DecidableEq n] (D : G →* Matrix n n 𝕜)
    (hΛ : ∀ e, Λ.src e ≠ Λ.dst e) {a : V → Unit →₀ 𝕜} {φ : E → G →₀ 𝕜}
    (hgauss : ∀ k : V → G, ∃ u : 𝕜, ((pureSystem (𝕜 := 𝕜) D Λ).gauge k : Module.End 𝕜 _)
      (productState a φ) = u • productState a φ)
    {y : V} {ℓ : Λ.Path y y} (hflat : flatProjector ℓ (productState a φ) = productState a φ)
    {e : E} {x : G} (hx : x ^ ℓ.flow e ≠ 1) : productState a φ = 0 := by
  by_contra hne
  obtain ⟨p, hp⟩ : ∃ p, (pureBasis 𝕜 G V E).repr (productState a φ) p ≠ 0 := by
    by_contra! h
    exact hne ((pureBasis 𝕜 G V E).repr.injective (Finsupp.ext fun p ↦ by simp [h p]))
  have ha : ∏ v, a v (p.1 v) ≠ 0 := by
    rw [repr_productState] at hp
    exact left_ne_zero_of_mul hp
  have hφ (e : E) (x : G) : φ e x ≠ 0 := by
    refine apply_ne_zero_of_gaugeAct hΛ (φ := fun e ↦ φ e) (g := p.2) (fun k ↦ ?_) e x
    obtain ⟨u, hu⟩ := hgauss k
    have h := repr_gauge_gaugeAct (Λ := Λ) D k (productState a φ) p
    rw [hu, map_smul, Finsupp.smul_apply] at h
    have h1 : (pureBasis 𝕜 G V E).repr (productState a φ) (p.1, gaugeAct (Λ := Λ) k p.2) ≠ 0 :=
      fun h0 ↦ hp (by rw [← h, h0, smul_zero])
    rw [repr_productState] at h1
    exact right_ne_zero_of_mul h1
  refine hx ?_
  rw [← Lattice.Path.holonomy_mulSingle]
  refine (flatProjector_apply_eq_self_iff ℓ _).1 hflat (p.1, Pi.mulSingle e x) ?_
  rw [repr_productState]
  exact mul_ne_zero ha (Finset.prod_ne_zero_iff.2 fun e _ ↦ hφ _ _)

variable {P : Type*} (plaq : P → Σ x : V, Λ.Path x x)

/-- **No nonzero product state of the links is a gauge-invariant ground state of the quantum
double**, for a nontrivial group, on a lattice without loops in which some plaquette follows some
link once. -/
theorem productState_notMem_quantumDoubleGroundSpace [Nontrivial G]
    (hΛ : ∀ e, Λ.src e ≠ Λ.dst e) {i : P} {e : E} (he : ((plaq i).2.flow e).natAbs = 1)
    {a : V → Unit →₀ 𝕜} {φ : E → G →₀ 𝕜} (hne : productState a φ ≠ 0) :
    productState a φ ∉ quantumDoubleGroundSpace 𝕜 G Λ plaq := by
  intro h
  rw [quantumDoubleGroundSpace, Submodule.mem_inf, GaugeSystem.mem_physical_iff,
    Submodule.mem_iInf] at h
  have h1 := h.2 i
  rw [LinearMap.mem_ker, LinearMap.sub_apply, one_apply_eq_self, sub_eq_zero] at h1
  obtain ⟨x, hx⟩ := exists_ne (1 : G)
  refine hne (productState_eq_zero _ hΛ (fun k ↦ ⟨1, by rw [one_smul, h.1 k]⟩) h1 (e := e)
    (x := x) ?_)
  rcases Int.natAbs_eq_iff.1 he with h2 | h2 <;> simpa [h2] using hx

omit [DecidableEq G] in
/-- **No nonzero product state of the links is a ground state of the magnetic Hamiltonian in the
gauge-invariant sector**, the limit of weak coupling, for a faithful unitary representation of a
nontrivial group. -/
theorem productState_notMem_magneticGroundSpace [Nontrivial G] [Fintype P] {n : Type*} [Fintype n]
    [DecidableEq n] (D : G →* Matrix n n ℂ) {β : ℝ} (hβ : 0 < β)
    (hD : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ) (hinj : Function.Injective D)
    (hΛ : ∀ e, Λ.src e ≠ Λ.dst e) {i : P} {e : E} (he : ((plaq i).2.flow e).natAbs = 1)
    {a : V → Unit →₀ ℂ} {φ : E → G →₀ ℂ} (hne : productState a φ ≠ 0) :
    productState a φ ∉ (pureSystem (𝕜 := ℂ) D Λ).physical ⊓
      Module.End.eigenspace (magneticHamiltonian plaq D β)
        (-(2 * β * Fintype.card n * Fintype.card P) : ℝ) := by
  classical
  rw [← quantumDoubleGroundSpace_eq_physical_inf_eigenspace_of_injective plaq D β hβ hD hinj]
  exact productState_notMem_quantumDoubleGroundSpace plaq hΛ he hne

/-- **The square torus**: for `L ≥ 2` and a nontrivial group, such as `ℤ₃`, no nonzero product
state of the links obeys the Gauss law and is fixed by the plaquette operators. Source:
arXiv:2007.11630, `Energy.tex` line 5, where the ground state at weak coupling is said to be a
product state. -/
theorem productState_notMem_squareTorus [Nontrivial G] {L : ℕ} [NeZero L] (hL : 2 ≤ L)
    {a : ZMod L × ZMod L → Unit →₀ 𝕜} {φ : (ZMod L × ZMod L) × Bool → G →₀ 𝕜}
    (hne : productState a φ ≠ 0) :
    productState a φ ∉ quantumDoubleGroundSpace 𝕜 G (squareTorus L) (squareTorusPlaquettes L) := by
  have : Fact (1 < L) := ⟨hL⟩
  refine productState_notMem_quantumDoubleGroundSpace _ ?_ (i := (0, 0)) (e := ((0, 0), false)) ?_
    hne
  · rintro ⟨⟨x, y⟩, _ | _⟩ <;> simp
  · simp [squareTorusPlaquettes, squarePlaquette, Lattice.Path.flow]

omit [DecidableEq V] [DecidableEq E] [IsDomain 𝕜] [Fintype V] [Fintype E] in
/-- Without the Gauss law there is a product state with trivial holonomies: every link at the
identity. -/
theorem flatProjector_tensorBasis_one [Finite V] [Finite E] {y : V} (ℓ : Λ.Path y y)
    (m : V → Unit) :
    flatProjector ℓ (tensorBasis 𝕜 m (1 : E → G)) = tensorBasis 𝕜 m 1 := by
  rw [flatProjector_tensorBasis, Lattice.Path.holonomy_one, ite_eq_left rfl, one_smul]

end GroupElement

end LGT

end
