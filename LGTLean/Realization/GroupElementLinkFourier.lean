/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.FiniteFourier
import LGTLean.Realization.GroupElementGauge
import LGTLean.Rep.Basic
import LGTLean.Rep.PiKroneckerRepresentation

/-!
# The Fourier transform on every link and the gauge action in the representation basis

Let `G` be a finite group with a complete family `D_J` of unitary irreducible representations
(the bijectivity of `LGT.FiniteFourier.groupAlgebraMap`), and let every link of a finite lattice
carry the group-element space `ℂ[G]`. Wave functions of the pure gauge theory are the functions
on configurations `g : E → G`. Taking the non-Abelian Fourier transform on every link, the
product states

`⟨g | j, a⟩ = Π_e √(dim j_e / |G|) D^{j_e}_{m_e n_e}(g_e)`,

one for every labelling `j : E → ι` of the links by irreducible representations and every choice
`a_e = (m_e, n_e)` of a pair of indices of `D^{j_e}` on each link, form an orthonormal basis of the
wave functions (`LGT.GroupElement.linkFourierEquiv`): the Fourier transform of all links is the
product of the single-link transforms of `LGT.FiniteFourier`, and is unitary.

A gauge transformation `k : V → G` acts on wave functions by `(Θ_k f)(g) = f(k⁻¹ · g)` with
`(k · g)_e = k_{s(e)} g_e k_{t(e)}⁻¹` (`LGT.GroupElement.gaugeAct`, `s` the source and `t` the
target of the link). In the representation basis it preserves the labelling `j`, and on the
indices of the link `e` it acts by

`Θ_k |j_e, m, n⟩ = Σ_{m' n'} D^{j_e}(k_{s(e)}⁻¹)_{m m'} D^{j_e}(k_{t(e)})_{n' n} |j_e, m', n'⟩`,

that is by the contragredient `D^∨(h) = D(h⁻¹)ᵀ` of `D^{j_e}` at the source on the row index and
by `D^{j_e}` at the target on the column index (`LGT.GroupElement.gaugeRep_linkFourier`, with the
matrix `LGT.GroupElement.sectorGauge`). For unitary `D` the contragredient is the complex
conjugate `D^*`. Accordingly, a wave function is gauge invariant exactly when, in every sector
`j`, its coefficient array is invariant under `⊗_e D^∨(k_{s(e)}) ⊗ D(k_{t(e)})`
(`LGT.GroupElement.linkFourier_mem_invariants_iff`).

## Conventions

The library's convention (`docs/plan.md`, section 2.4): the vertex transformation acts by the
left translation on outgoing links and by the right translation on incoming links, so that
`|g_e⟩ ↦ |k_{s(e)} g_e k_{t(e)}⁻¹⟩`. On one link these are the translations whose Fourier
transforms are `LGT.FiniteFourier.fourier_leftHom` and `LGT.FiniteFourier.fourier_rightHom`;
the row index of `D^J_{mn}(g)` belongs to the source and the column index to the target.

Sources: Zohar and Burrello, arXiv:1409.3085v2, the Fourier transform `Fourier` (lines 93–101),
the left and right actions on the link variable (lines 105–110), and the gauge transformation
`gaugetr` with physical states `Θ_{g,n} |phys⟩ = |phys⟩` (lines 356–370). The extension of the
transform to all links and the action of `Θ_k` in the representation basis are not displayed in
the source; they are the single-link statements taken on every link.

**Scope restriction (finite groups):** the source states `Fourier` for any finite or compact Lie
group; this file treats finite groups, as `LGT.FiniteFourier`. Recorded in
`docs/paper-gaps/zb14_finite_fourier_scope.tex`.

## Main definitions

* `LGT.GroupElement.fourierProd` — the wave function `g ↦ ⟨g | j, a⟩` of a representation state.
* `LGT.GroupElement.linkFourier` — the Fourier transform of all links, from coefficient arrays
  `x j a` to wave functions, and `LGT.GroupElement.linkFourierEquiv` the transform as a linear
  equivalence.
* `LGT.GroupElement.gaugeRep` — the gauge group acting on wave functions, `(Θ_k f)(g) = f(k⁻¹·g)`.
* `LGT.GroupElement.sectorGauge` — `k ↦ ⊗_e D^∨(k_{s(e)}) ⊗ D(k_{t(e)})`, the gauge action on the
  coefficient arrays of one sector.

## Main results

* `LGT.GroupElement.star_fourierProd_dotProduct` — the representation states are orthonormal.
* `LGT.GroupElement.star_fourierProd_dotProduct_linkFourier` — the coefficient of `|j, a⟩` is the
  inner product with it.
* `LGT.GroupElement.fourierProd_gaugeAct` — the representation states transform by
  `sectorGauge`.
* `LGT.GroupElement.gaugeRep_linkFourier` — `Θ_k` in the representation basis.
* `LGT.GroupElement.linkFourier_mem_invariants_iff` — gauge invariance in the representation
  basis, sector by sector.
* `LGT.GroupElement.finrank_physical_pureSystem` — the gauge-invariant subspace of the pure gauge
  theory (`LGT.GroupElement.pureSystem`) has the dimension of the invariant wave functions.
-/

open Matrix
open scoped Kronecker TensorProduct

noncomputable section

namespace LGT

namespace GroupElement

open FiniteFourier

variable {G : Type*} [Group G] {ι : Type*} {d : ι → Type*} {V E : Type*}

/-- Two families of single-link labels agree exactly when the labellings and the index choices
agree. -/
theorem forall_sigma_mk_eq_iff {j j' : E → ι} {a : ∀ e, d (j e) × d (j e)}
    {a' : ∀ e, d (j' e) × d (j' e)} :
    (∀ e, (⟨j e, a e⟩ : Σ J, d J × d J) = ⟨j' e, a' e⟩) ↔
      (⟨j, a⟩ : Σ j : E → ι, ∀ e, d (j e) × d (j e)) = ⟨j', a'⟩ := by
  constructor
  · intro h
    obtain rfl : j = j' := funext fun e ↦ congrArg Sigma.fst (h e)
    congr
    funext e
    exact eq_of_heq (Sigma.mk.inj_iff.mp (h e)).2
  · intro h e
    obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.mp h
    cases eq_of_heq h
    rfl

/-! ### The gauge group acting on wave functions -/

section GaugeRep

variable (Λ : Lattice V E)

/-- **The gauge group acting on wave functions** of the links: `(Θ_k f)(g) = f(k⁻¹ · g)`, so
that `Θ_k |g⟩ = |k · g⟩` on the group-element basis (arXiv:1409.3085v2, `gaugetr`,
lines 356–362; `LGT.GroupElement.gauge_tensorBasis`). -/
def gaugeRep : Representation ℂ (V → G) ((E → G) → ℂ) where
  toFun k := LinearMap.funLeft ℂ ℂ (gaugeAct (Λ := Λ) k⁻¹)
  map_one' := by
    ext f g
    simp [LinearMap.funLeft_apply, gaugeAct_one]
  map_mul' k k' := by
    ext f g
    simp [LinearMap.funLeft_apply, gaugeAct_gaugeAct]

theorem gaugeRep_apply (k : V → G) (f : (E → G) → ℂ) (g : E → G) :
    gaugeRep Λ k f g = f (gaugeAct (Λ := Λ) k⁻¹ g) :=
  rfl

/-- **A wave function is gauge invariant exactly when it is constant on gauge orbits.** -/
theorem mem_invariants_gaugeRep_iff (f : (E → G) → ℂ) :
    f ∈ (gaugeRep Λ).invariants ↔ ∀ (k : V → G) (g : E → G), f (gaugeAct (Λ := Λ) k g) = f g := by
  constructor
  · intro h k g
    simpa [gaugeRep_apply] using congrFun (h k⁻¹) g
  · intro h k
    funext g
    exact h k⁻¹ g

end GaugeRep

/-! ### The representation states of all links -/

section Sector

variable [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] (D : ∀ J, G →* Matrix (d J) (d J) ℂ)
  [Fintype E] [DecidableEq E] (Λ : Lattice V E)

/-- **The gauge action on the coefficient arrays of the sector `j`**:
`k ↦ ⊗_e D^∨_{j_e}(k_{s(e)}) ⊗ D_{j_e}(k_{t(e)})`, the contragredient `D^∨(h) = D(h⁻¹)ᵀ` at the
source of every link acting on the row index and `D` at the target on the column index. -/
def sectorGauge (j : E → ι) :
    (V → G) →* Matrix (∀ e, d (j e) × d (j e)) (∀ e, d (j e) × d (j e)) ℂ where
  toFun k := piKronecker fun e ↦ dualHom (D (j e)) (k (Λ.src e)) ⊗ₖ D (j e) (k (Λ.dst e))
  map_one' := by simp
  map_mul' k k' := by simp [piKronecker_mul, Matrix.mul_kronecker_mul]

theorem sectorGauge_apply (j : E → ι) (k : V → G) :
    sectorGauge D Λ j k =
      piKronecker fun e ↦ dualHom (D (j e)) (k (Λ.src e)) ⊗ₖ D (j e) (k (Λ.dst e)) :=
  rfl

end Sector

section Fourier

variable [Fintype G] [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)]
  (D : ∀ J, G →* Matrix (d J) (d J) ℂ) [Fintype E]

/-- **The representation state** `|j, a⟩ = ⊗_e |j_e, m_e, n_e⟩` of all links, as a wave function:
`⟨g | j, a⟩ = Π_e √(dim j_e / |G|) D^{j_e}_{m_e n_e}(g_e)`, the product of the single-link Fourier
coefficients of arXiv:1409.3085v2, `Fourier` (lines 93–96). -/
def fourierProd (j : E → ι) (a : ∀ e, d (j e) × d (j e)) : (E → G) → ℂ :=
  fun g ↦ ∏ e, fourierMatrix D (g e) ⟨j e, a e⟩

theorem fourierProd_apply (j : E → ι) (a : ∀ e, d (j e) × d (j e)) (g : E → G) :
    fourierProd D j a g = ∏ e, coeff G d (j e) * D (j e) (g e) (a e).1 (a e).2 :=
  rfl

/-- **The gauge action on one link in the representation basis**:
`⟨a⁻¹ g b | J, m, n⟩ = Σ_{m' n'} D^J(a⁻¹)_{m m'} D^J(b)_{n' n} ⟨g | J, m', n'⟩`. -/
theorem fourierMatrix_inv_mul_mul (J : ι) (a b g : G) (p : d J × d J) :
    fourierMatrix D (a⁻¹ * g * b) ⟨J, p⟩ =
      ((dualHom (D J) a ⊗ₖ D J b)ᵀ *ᵥ fun q ↦ fourierMatrix D g ⟨J, q⟩) p := by
  obtain ⟨m, n⟩ := p
  simp only [fourierMatrix_apply, map_mul, Matrix.mul_apply, mulVec, dotProduct, transpose_apply,
    kroneckerMap_apply, dualHom_apply, Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m' _ ↦ Finset.sum_congr rfl fun n' _ ↦ ?_
  ring

variable {D} [DecidableEq E]

/-- **The representation states are orthonormal**:
`Σ_g ⟨j, a | g⟩ ⟨g | j', a'⟩ = δ_{(j, a), (j', a')}`, by the orthonormality of the single-link
representation states (`LGT.FiniteFourier.fourierMatrix_conjTranspose_mul_self`). -/
theorem star_fourierProd_dotProduct [DecidableEq ι] (hU : ∀ J g, D J g ∈ unitaryGroup (d J) ℂ)
    (hD : Function.Surjective (groupAlgebraMap D)) (j j' : E → ι)
    (a : ∀ e, d (j e) × d (j e)) (a' : ∀ e, d (j' e) × d (j' e)) :
    star (fourierProd D j a) ⬝ᵥ fourierProd D j' a' =
      if (⟨j, a⟩ : Σ j : E → ι, ∀ e, d (j e) × d (j e)) = ⟨j', a'⟩ then 1 else 0 := by
  have h1 := fourierMatrix_conjTranspose_mul_self hU hD
  calc star (fourierProd D j a) ⬝ᵥ fourierProd D j' a'
      = ∑ g : E → G, ∏ e, star (fourierMatrix D (g e) ⟨j e, a e⟩) *
          fourierMatrix D (g e) ⟨j' e, a' e⟩ := by
        simp only [dotProduct, Pi.star_apply, fourierProd, star_prod, Finset.prod_mul_distrib]
    _ = ∏ e, ∑ h, star (fourierMatrix D h ⟨j e, a e⟩) * fourierMatrix D h ⟨j' e, a' e⟩ :=
        (Fintype.prod_sum fun e h ↦ star (fourierMatrix D h ⟨j e, a e⟩) *
          fourierMatrix D h ⟨j' e, a' e⟩).symm
    _ = ∏ e, ((fourierMatrix D)ᴴ * fourierMatrix D) ⟨j e, a e⟩ ⟨j' e, a' e⟩ := by
        simp [Matrix.mul_apply, conjTranspose_apply]
    _ = _ := by
        rw [h1]
        simp only [one_apply, Fintype.prod_boole, forall_sigma_mk_eq_iff]

variable (D) (Λ : Lattice V E)

/-- **The representation states transform by `sectorGauge`**: `Θ_k |j, a⟩ = Σ_{a'} S(k)_{a' a}
|j, a'⟩` with `S = sectorGauge`, as wave functions
`⟨k⁻¹ · g | j, a⟩ = Σ_{a'} S(k)_{a' a} ⟨g | j, a'⟩`. -/
theorem fourierProd_gaugeAct (j : E → ι) (k : V → G) (g : E → G) :
    (fun a ↦ fourierProd D j a (gaugeAct (Λ := Λ) k⁻¹ g)) =
      (sectorGauge D Λ j k)ᵀ *ᵥ fun a ↦ fourierProd D j a g := by
  rw [sectorGauge_apply, transpose_piKronecker]
  refine Eq.trans ?_ (piKronecker_mulVec_prod _ fun e q ↦ fourierMatrix D (g e) ⟨j e, q⟩).symm
  funext a
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  rw [← fourierMatrix_inv_mul_mul]
  simp [gaugeAct]

variable [Fintype ι]

/-- **The Fourier transform of all links**: the wave function `Σ_{j, a} x_j(a) ⟨g | j, a⟩` of a
family of coefficient arrays, one for every labelling `j` of the links. -/
def linkFourier : (∀ j : E → ι, (∀ e, d (j e) × d (j e)) → ℂ) →ₗ[ℂ] ((E → G) → ℂ) :=
  ∑ j, (Fintype.linearCombination ℂ (fourierProd D j)).comp (LinearMap.proj j)

theorem linkFourier_apply (x : ∀ j : E → ι, (∀ e, d (j e) × d (j e)) → ℂ) :
    linkFourier D x = ∑ j, ∑ a, x j a • fourierProd D j a := by
  simp [linkFourier, Fintype.linearCombination_apply]

variable {D} in
/-- **The representation states of all links are as many as the configurations**:
`Σ_j Π_e (dim j_e)² = |G|^{|E|}`, from `Σ_J (dim J)² = |G|` on every link. -/
theorem card_sigma_linkLabel_eq (hD : Function.Bijective (groupAlgebraMap D)) :
    Fintype.card (Σ j : E → ι, ∀ e, d (j e) × d (j e)) = Fintype.card (E → G) := by
  rw [Fintype.card_sigma, Fintype.card_fun]
  simp only [Fintype.card_pi]
  rw [← Fintype.prod_sum (fun _ J ↦ Fintype.card (d J × d J)), ← Finset.card_univ (α := E),
    ← Finset.prod_const]
  refine Finset.prod_congr rfl fun _ _ ↦ ?_
  rw [← Fintype.card_sigma, card_sigma_eq hD]

/-- **The gauge transformation in the representation basis**: `Θ_k` preserves the labelling of
the links by irreducible representations and acts on the coefficient array of the sector `j` by
`sectorGauge`, that is by `D^∨_{j_e}(k_{s(e)})` on the row index and `D_{j_e}(k_{t(e)})` on the
column index of every link. -/
theorem gaugeRep_linkFourier (k : V → G) (x : ∀ j : E → ι, (∀ e, d (j e) × d (j e)) → ℂ) :
    gaugeRep Λ k (linkFourier D x) = linkFourier D fun j ↦ sectorGauge D Λ j k *ᵥ x j := by
  funext g
  rw [gaugeRep_apply, linkFourier_apply, linkFourier_apply]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp_rw [fun a ↦ congrFun (fourierProd_gaugeAct D Λ j k g) a]
  simp only [mulVec, dotProduct, transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun a' _ ↦ ?_
  ring

variable {D}

/-- **The coefficient of a representation state is the inner product with it**:
`⟨j, a | F x⟩ = x_j(a)`. -/
theorem star_fourierProd_dotProduct_linkFourier (hU : ∀ J g, D J g ∈ unitaryGroup (d J) ℂ)
    (hD : Function.Surjective (groupAlgebraMap D)) (j : E → ι) (a : ∀ e, d (j e) × d (j e))
    (x : ∀ j : E → ι, (∀ e, d (j e) × d (j e)) → ℂ) :
    star (fourierProd D j a) ⬝ᵥ linkFourier D x = x j a := by
  classical
  simp only [linkFourier_apply, dotProduct_sum, dotProduct_smul,
    star_fourierProd_dotProduct hU hD, smul_eq_mul]
  rw [← Fintype.sum_sigma (fun p : Σ j : E → ι, ∀ e, d (j e) × d (j e) ↦
    x p.1 p.2 * if (⟨j, a⟩ : Σ j : E → ι, ∀ e, d (j e) × d (j e)) = p then 1 else 0)]
  simp

/-- The Fourier transform of all links is injective: the representation states are linearly
independent. -/
theorem linkFourier_injective (hU : ∀ J g, D J g ∈ unitaryGroup (d J) ℂ)
    (hD : Function.Surjective (groupAlgebraMap D)) :
    Function.Injective (linkFourier (E := E) D) := by
  intro x y h
  funext j a
  rw [← star_fourierProd_dotProduct_linkFourier hU hD j a x, h,
    star_fourierProd_dotProduct_linkFourier hU hD]

/-- **The Fourier transform of all links as a linear equivalence**: the representation states
`|j, a⟩` form a basis of the wave functions of the links, the product over the links of the
single-link bases of arXiv:1409.3085v2, `Fourier` (lines 93–101). -/
def linkFourierEquiv (hU : ∀ J g, D J g ∈ unitaryGroup (d J) ℂ)
    (hD : Function.Bijective (groupAlgebraMap D)) :
    (∀ j : E → ι, (∀ e, d (j e) × d (j e)) → ℂ) ≃ₗ[ℂ] ((E → G) → ℂ) :=
  LinearMap.linearEquivOfInjective (linkFourier D) (linkFourier_injective hU hD.2) (by
    rw [Module.finrank_pi_fintype, Module.finrank_fintype_fun_eq_card]
    simp only [Module.finrank_fintype_fun_eq_card]
    rw [← card_sigma_linkLabel_eq hD, Fintype.card_sigma])

@[simp]
theorem linkFourierEquiv_apply (hU : ∀ J g, D J g ∈ unitaryGroup (d J) ℂ)
    (hD : Function.Bijective (groupAlgebraMap D))
    (x : ∀ j : E → ι, (∀ e, d (j e) × d (j e)) → ℂ) :
    linkFourierEquiv hU hD x = linkFourier D x :=
  rfl

/-- **Gauge invariance in the representation basis**: a wave function is gauge invariant exactly
when, in every sector `j`, its coefficient array is invariant under `sectorGauge`. -/
theorem linkFourier_mem_invariants_iff (hU : ∀ J g, D J g ∈ unitaryGroup (d J) ℂ)
    (hD : Function.Surjective (groupAlgebraMap D))
    (x : ∀ j : E → ι, (∀ e, d (j e) × d (j e)) → ℂ) :
    linkFourier D x ∈ (gaugeRep Λ).invariants ↔
      ∀ j, x j ∈ (mulVecRepresentation (sectorGauge D Λ j)).invariants := by
  simp only [Representation.mem_invariants, gaugeRep_linkFourier,
    (linkFourier_injective hU hD).eq_iff, mulVecRepresentation_apply, funext_iff]
  exact ⟨fun h j k a ↦ h k j a, fun h k j a ↦ h j k a⟩

end Fourier

/-! ### The gauge-invariant subspace of the pure gauge theory -/

section Physical

variable [Fintype G] [Fintype V] [Fintype E]

/-- The coefficients `g ↦ ⟨g|ψ⟩` of a state of the pure gauge theory in the group-element
basis. -/
def waveFunction :
    ((PiTensorProduct ℂ fun _ : V ↦ (Unit →₀ ℂ)) ⊗[ℂ]
      (PiTensorProduct ℂ fun _ : E ↦ (G →₀ ℂ))) ≃ₗ[ℂ] ((E → G) → ℂ) :=
  (tensorBasisBasis ℂ (fun _ : V ↦ Unit) (fun _ : E ↦ G)).repr ≪≫ₗ
    Finsupp.linearEquivFunOnFinite ℂ ℂ _ ≪≫ₗ
    LinearEquiv.funCongrLeft ℂ ℂ (Equiv.uniqueProd (E → G) (V → Unit)).symm

omit [Group G] in
theorem waveFunction_apply (ψ) (g : E → G) :
    waveFunction ψ g =
      (tensorBasisBasis ℂ (fun _ : V ↦ Unit) (fun _ : E ↦ G)).repr ψ (default, g) :=
  rfl

variable [DecidableEq V] [DecidableEq E] (Λ : Lattice V E) {n : Type*} [Fintype n]
  [DecidableEq n]

/-- **The physical subspace of the pure gauge theory is the space of gauge-invariant wave
functions** (arXiv:1409.3085v2, lines 367–370): the coefficients in the group-element basis
identify `LGT.GaugeSystem.physical` of `LGT.GroupElement.pureSystem` with the invariants of
`gaugeRep`, for any link representation `D₀`. -/
theorem map_waveFunction_physical (D₀ : G →* Matrix n n ℂ) :
    (pureSystem (𝕜 := ℂ) D₀ Λ).physical.map
        (waveFunction (V := V) (E := E) (G := G) : _ →ₗ[ℂ] (E → G) → ℂ) =
      (gaugeRep (G := G) (E := E) Λ).invariants := by
  ext f
  rw [Submodule.mem_map_equiv, GaugeSystem.mem_physical_iff, gauge_invariant_iff,
    mem_invariants_gaugeRep_iff]
  have hrep : ∀ p : (V → Unit) × (E → G),
      (tensorBasisBasis ℂ (fun _ : V ↦ Unit) (fun _ : E ↦ G)).repr (waveFunction.symm f) p =
        f p.2 := by
    intro p
    obtain ⟨m, g⟩ := p
    rw [Subsingleton.elim m default, ← waveFunction_apply, LinearEquiv.apply_symm_apply]
  simp only [hrep]
  exact ⟨fun h k g ↦ h k (default, g), fun h k p ↦ h k p.2⟩

omit [Fintype G] in
/-- The dimension of the physical subspace of the pure gauge theory is that of the gauge-invariant
wave functions. -/
theorem finrank_physical_pureSystem [Finite G] (D₀ : G →* Matrix n n ℂ) :
    Module.finrank ℂ (pureSystem (𝕜 := ℂ) D₀ Λ).physical =
      Module.finrank ℂ (gaugeRep (G := G) (E := E) Λ).invariants := by
  have := Fintype.ofFinite G
  rw [← map_waveFunction_physical Λ D₀, LinearEquiv.finrank_map_eq]

end Physical

end GroupElement

end LGT
