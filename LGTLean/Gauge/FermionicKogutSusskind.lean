/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.KogutSusskind
import LGTLean.Gauge.StringEnergy

/-!
# The Kogut–Susskind Hamiltonian with fermionic matter on a lattice

On an arbitrary lattice, with matter on the vertices that is fermionic, the hopping terms of the
Kogut–Susskind Hamiltonian are built from the global fermions of the Jordan–Wigner
construction, `ψ_y = (Π_{l < y} τ_l) ψ^{loc}_y`, for an ordering of the vertices and string
elements `τ_v` (the parities of the sites):
`H = Σ_e E_e + Σ_v M_v + Σ_p β_p tr W(p) + Σ_h t_h ψ†_{x_h} W(p_h) ψ_{y_h}`.
The couplings are those of `LGT.GaugeSystem.KogutSusskind`: an invariant electric operator on
every link, an invariant mass operator on every vertex, closed paths with couplings for the
magnetic terms and paths with couplings for the hopping terms. Only the hopping terms change.

The Hamiltonian is gauge invariant for every lattice, every gauge group and every ordering of
the vertices, as soon as the string elements are gauge invariant. Unlike the bosonic hopping
terms, the fermionic ones are not localized on their paths: the strings reach every vertex
before the end points. Between neighbouring vertices of the ordering they are local
(`LGT.GaugeSystem.fermionHopping_of_covBy`).

Sources: Kogut and Susskind; Zohar and Burrello, arXiv:1409.3085v2, `Hint`, `mag`,
`electricp`; Zohar, Cirac and Reznik, arXiv:1503.02312v2, lines 450–530 (fermionic matter and
its hopping terms); Kühn, Zohar, Cirac and Bañuls, arXiv:1505.04441, lines 61–67 (the
one-dimensional case with Jordan–Wigner strings).

## Main definitions

* `LGT.GaugeSystem.KogutSusskind.fermionicTerm`,
  `LGT.GaugeSystem.KogutSusskind.fermionicHamiltonian`.

## Main results

* `LGT.GaugeSystem.KogutSusskind.fermionicHamiltonian_eq` — the Hamiltonian as a sum of its
  four kinds of terms.
* `LGT.GaugeSystem.KogutSusskind.commute_gauge_fermionicHamiltonian` — **gauge invariance**.
* `LGT.GaugeSystem.fermionHopping_of_covBy` — a hop between neighbouring vertices is local.
-/

open Matrix

namespace LGT

namespace GaugeSystem

variable {𝕜 : Type*} [CommRing 𝕜] {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n]
  {V E : Type*} {Λ : Lattice V E} {D : G →* Matrix n n 𝕜} {AL : E → Type*} {AM : V → Type*}
  {𝒜 : Type*} [∀ e, Ring (AL e)] [∀ e, Algebra 𝕜 (AL e)] [∀ v, Ring (AM v)]
  [∀ v, Algebra 𝕜 (AM v)] [Ring 𝒜] [Algebra 𝕜 𝒜] {S : GaugeSystem Λ D AL AM 𝒜}
  [LinearOrder V] [Fintype V] (τ : ∀ v, AM v)

namespace KogutSusskind

variable {P H : Type*} (K : S.KogutSusskind P H)

/-- The terms of the Kogut–Susskind Hamiltonian with fermionic matter: the electric, mass and
magnetic terms of `K`, and the fermionic hopping terms `t_h ψ†_x W(p_h) ψ_y`. -/
def fermionicTerm : E ⊕ V ⊕ P ⊕ H → 𝒜
  | .inl e => S.linkEmb e (K.electric e)
  | .inr (.inl v) => S.matterEmb v (K.mass v)
  | .inr (.inr (.inl p)) => K.plaquetteCoupling p • S.wilsonLoop (K.plaquette p).2
  | .inr (.inr (.inr h)) => K.hopCoupling h • S.fermionHopping τ (K.hop h).2.2

variable [Fintype E]

/-- Every term of the Hamiltonian is gauge invariant. -/
theorem conj_gauge_fermionicTerm (hτ : ∀ v, τ v ∈ (S.matter v).invariants) (g : V → G)
    (i : E ⊕ V ⊕ P ⊕ H) :
    conjAlgEquiv 𝕜 (S.gauge g) (K.fermionicTerm τ i) = K.fermionicTerm τ i := by
  rcases i with e | v | p | h
  · exact S.conj_gauge_linkEmb_of_mem_invariants g e (K.electric_mem e)
  · exact S.conj_gauge_matterEmb_of_mem_invariants g v (K.mass_mem v)
  · rw [fermionicTerm, map_smul, conj_gauge_wilsonLoop]
  · rw [fermionicTerm, map_smul, S.conj_gauge_fermionHopping hτ]

variable [Fintype P] [Fintype H]

/-- **The Kogut–Susskind Hamiltonian with fermionic matter.** -/
def fermionicHamiltonian : 𝒜 :=
  ∑ i, K.fermionicTerm τ i

/-- The Hamiltonian as the sum of its electric, mass, magnetic and hopping terms. -/
theorem fermionicHamiltonian_eq :
    K.fermionicHamiltonian τ =
      ∑ e, S.linkEmb e (K.electric e) + (∑ v, S.matterEmb v (K.mass v) +
        (∑ p, K.plaquetteCoupling p • S.wilsonLoop (K.plaquette p).2 +
          ∑ h, K.hopCoupling h • S.fermionHopping τ (K.hop h).2.2)) := by
  simp only [fermionicHamiltonian, Fintype.sum_sum_type, fermionicTerm]

/-- **Gauge invariance of the Kogut–Susskind Hamiltonian with fermionic matter**: every gauge
transformation commutes with the Hamiltonian, on every lattice, for every gauge group and every
ordering of the vertices. -/
theorem commute_gauge_fermionicHamiltonian (hτ : ∀ v, τ v ∈ (S.matter v).invariants)
    (g : V → G) : Commute (S.gauge g : 𝒜) (K.fermionicHamiltonian τ) := by
  refine commute_of_conjAlgEquiv_apply_eq (𝕜 := 𝕜) ?_
  rw [fermionicHamiltonian, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ K.conj_gauge_fermionicTerm τ hτ g i

end KogutSusskind

/-- **A hop between neighbouring vertices is local**: for `x ⋖ y` in the ordering of the
vertices, `ψ†_x W(p) ψ_y = Σ_{ab} (ψ†_a τ)_x W(p)_{ab} (ψ_b)_y`, with no string. -/
theorem fermionHopping_of_covBy (hτ : ∀ v, τ v * τ v = 1) {x y : V} (h : x ⋖ y)
    (p : Λ.Path x y) :
    S.fermionHopping τ p = ∑ a, ∑ b,
      S.matterEmb x ((S.matter x).ψdag a * τ x) * S.wilsonLine p a b *
        S.matterEmb y ((S.matter y).ψ b) := by
  unfold fermionHopping
  simp only [dotProduct, mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  have hc : Commute (S.wilsonLine p a b) (S.jwString τ x) := by
    unfold jwString jwStringOn
    exact Finset.noncommProd_commute _ _ _ _ fun l _ ↦
      (S.commute_matterEmb_wilsonLine l (τ l) p a b).symm
  have hW : Commute (S.wilsonLine p a b) (S.jwCreation τ x a) :=
    hc.mul_right (S.commute_matterEmb_wilsonLine x _ p a b).symm
  have hWx := (S.commute_matterEmb_wilsonLine x ((S.matter x).ψdag a * τ x) p a b).eq
  calc S.jwCreation τ x a * (S.wilsonLine p a b * S.jwAnnihilation τ y b)
      = S.wilsonLine p a b * (S.jwCreation τ x a * S.jwAnnihilation τ y b) := by
        rw [← mul_assoc, ← hW.eq, mul_assoc]
    _ = _ := by
        rw [S.jwCreation_mul_jwAnnihilation_of_covBy hτ h a b, ← mul_assoc, ← hWx]

end GaugeSystem

end LGT
