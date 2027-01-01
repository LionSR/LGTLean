/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.FluxMatter.FermionicInvariantOperators
import LGTLean.Models.FluxMatter.GaugeAction
import LGTLean.Net.BasisInner
import LGTLean.Reduction.ControlledPermutation
import LGTLean.Reduction.FermionElimination.SpinRepresentation
import LGTLean.Reduction.FermionElimination.Z2Phase

/-!
# The `ℤ₂` gauge theory with fermions as a theory of its links

For a `ℤ₂` gauge theory with fermionic matter on a finite lattice, the Gauss law determines the
occupations of the vertices from the fluxes of the links, `n(v) = div l (v) + s(v)` modulo two.
The gauge-invariant states are therefore the image of the space of the links under
`W |l⟩ = φ(l) |occ(l)⟩ ⊗ |l⟩`, for any phases `φ`. With the phases `LGT.FermionElimination.z2Phase`
of an order of the links at the vertices, the Hamiltonian with fermions becomes a local
Hamiltonian of the links, `H W = W H'`: a Wilson loop and a fermionic string become the flips of
their links with the sign factors `ξ` of Zohar and Cirac, arXiv:1805.05347 and arXiv:1905.00652.
This is the elimination of the fermions and of the matter in Irmejs, Bañuls and Cirac,
arXiv:2206.08909, lines 193–212, in one step, on any finite lattice, for any order of the vertices
and any background charge.

The two steps of the source are kept apart by `W = 𝒟 W₀`, where `𝒟` is the unitary with the
phases `φ(l)` (`LGT.FluxMatter.z2Embed_eq_tensorDiag_comp`), and `W₀` has no phases: the
Hamiltonian of the hard-core bosons with the sign factors `ξ` satisfies `H_hc W₀ = W₀ H'` with the
same `H'` (`LGT.FluxMatter.hardCoreHamiltonian_comp_z2Embed`).

## Main definitions

* `LGT.FluxMatter.z2Occ`, `LGT.FluxMatter.z2Embed` — the occupations given by the Gauss law and
  the map `W`.
* `LGT.FluxMatter.z2Line`, `LGT.FluxMatter.z2String`, `LGT.FluxMatter.z2Hamiltonian` — the
  transformed Wilson lines, strings and Hamiltonian on the links alone.

## Main results

* `LGT.FluxMatter.basisInner_z2Embed` — `W` preserves inner products.
* `LGT.FluxMatter.mem_range_z2Embed_iff` — its range is the gauge-invariant subspace.
* `LGT.FluxMatter.fermionicHamiltonian_comp_z2Embed` — **`H W = W H'`**.
* `LGT.FluxMatter.hardCoreHamiltonian_comp_z2Embed` — the same for the hard-core bosons.
-/

open scoped TensorProduct
open ManyBody

noncomputable section

namespace LGT

namespace FluxMatter

open AbelianFlux HardCoreBoson FermionElimination

variable {G : Type*} [Group G] (χ : Multiplicative (ZMod 2) →* G →* ℂˣ) {c : G →* ℂˣ}
  (hc : χ (Multiplicative.ofAdd (1 : ZMod 2)) = c) {V E : Type*} [DecidableEq V] [DecidableEq E]
  [Fintype E]

/-! ### The states that satisfy the Gauss law -/

section Embedding

variable (Λ : Lattice V E) (s : V → ℤ)

/-- The occupations that the Gauss law determines from the `ℤ₂` fluxes: a vertex is occupied
exactly when its Gauss charge modulo two is `1`. -/
def z2Occ (l : E → ZMod 2) (v : V) : Bool :=
  decide (z2Charge Λ s l v = 1)

omit [DecidableEq E] in
theorem ite_z2Occ {R : Type*} [CommRing R] (l : E → ZMod 2) (v : V) :
    (if z2Occ Λ s l v then 1 else 0 : R) = if z2Charge Λ s l v = 1 then 1 else 0 := by
  simp [z2Occ]

/-- **The Hilbert space of the links alone in the gauge theory**: a configuration of `ℤ₂` fluxes
goes to the product basis state with these fluxes and the occupations that the Gauss law
determines, with the prefactor `φ`. -/
def z2Embed (φ : (E → ZMod 2) → ℂ) : ((E → ZMod 2) →₀ ℂ) →ₗ[ℂ] StateSpace ℂ (ZMod 2) V E :=
  Finsupp.linearCombination ℂ fun l ↦ φ l • tensorBasis ℂ (z2Occ Λ s l) l

variable {Λ s}

omit [DecidableEq E] in
@[simp]
theorem z2Embed_single (φ : (E → ZMod 2) → ℂ) (l : E → ZMod 2) (a : ℂ) :
    z2Embed Λ s φ (Finsupp.single l a) = (a * φ l) • tensorBasis ℂ (z2Occ Λ s l) l := by
  rw [z2Embed, Finsupp.linearCombination_single, smul_smul]

omit [DecidableEq E] in
/-- **The phases of `W` are a unitary that is diagonal in the fluxes**: `W = 𝒟 W₀`, with
`𝒟 |occ, l⟩ = φ(l) |occ, l⟩` and `W₀ |l⟩ = |occ(l)⟩ ⊗ |l⟩`. This `𝒟` replaces the fermions by
hard-core bosons on the states that satisfy the Gauss law. -/
theorem z2Embed_eq_tensorDiag_comp [Finite V] (φ : (E → ZMod 2) → ℂ) :
    z2Embed Λ s φ = tensorDiag ℂ (XM := fun _ : V ↦ Bool) (XL := fun _ : E ↦ ZMod 2)
      (fun p ↦ φ p.2) ∘ₗ z2Embed Λ s 1 := by
  refine Finsupp.lhom_ext fun l a ↦ ?_
  rw [LinearMap.comp_apply, z2Embed_single, z2Embed_single, map_smul, tensorDiag_tensorBasis,
    smul_smul, Pi.one_apply, mul_one]

omit [DecidableEq E] in
/-- An operator identity on the states of the Gauss law is checked on the configurations. -/
theorem comp_z2Embed_ext {φ : (E → ZMod 2) → ℂ}
    {A : Module.End ℂ (StateSpace ℂ (ZMod 2) V E)} {B : Module.End ℂ ((E → ZMod 2) →₀ ℂ)}
    (h : ∀ l, φ l • A (tensorBasis ℂ (z2Occ Λ s l) l) = z2Embed Λ s φ (B (Finsupp.single l 1))) :
    A ∘ₗ z2Embed Λ s φ = z2Embed Λ s φ ∘ₗ B := by
  refine Finsupp.lhom_ext' fun l ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, z2Embed_single, one_mul, map_smul]
  exact h l

omit [DecidableEq E] in
/-- **`W` preserves inner products** when the prefactor has modulus one: the product basis
states of the links and of the gauge theory are orthonormal. -/
theorem basisInner_z2Embed [Finite V] {φ : (E → ZMod 2) → ℂ} (hφ : ∀ l, star (φ l) * φ l = 1)
    (ψ ψ' : (E → ZMod 2) →₀ ℂ) :
    basisInner (tensorBasisBasis ℂ (fun _ : V ↦ Bool) (fun _ : E ↦ ZMod 2))
        (z2Embed Λ s φ ψ) (z2Embed Λ s φ ψ') =
      basisInner Finsupp.basisSingleOne ψ ψ' := by
  classical
  refine basisInner_map_of_basis _ _ (z2Embed Λ s φ) (f := fun l ↦ (z2Occ Λ s l, l)) (φ := φ)
    (fun l k h ↦ (Prod.ext_iff.mp h).2) hφ (fun l ↦ ?_) ψ ψ'
  rw [Finsupp.coe_basisSingleOne, z2Embed_single, one_mul, tensorBasisBasis_apply]

/-- **The Gauss law of the `ℤ₂` theory holds exactly on the range of `W`**: for an injective
pairing of `ℤ₂` with the gauge group, a state is gauge invariant if and only if it is the image
of a state of the links alone. Every configuration of fluxes occurs, so the gauge-invariant
subspace has the dimension `2^{|E|}` of the space of the links. Source: arXiv:2206.08909,
lines 148–152 and 205–212. -/
theorem mem_range_z2Embed_iff [Fintype V] {φ : (E → ZMod 2) → ℂ} (hφ : ∀ l, φ l ≠ 0)
    (hχ : Function.Injective χ) (ψ : StateSpace ℂ (ZMod 2) V E) :
    ψ ∈ LinearMap.range (z2Embed Λ s φ) ↔
      ∀ k : V → G, ((system χ 1 hc Λ s).gauge k : Module.End ℂ _) ψ = ψ := by
  set b := tensorBasisBasis ℂ (fun _ : V ↦ Bool) (fun _ : E ↦ ZMod 2)
  have hdef : ∀ (occ : V → Bool) (l : E → ZMod 2) (v : V),
      gaussDefect (1 : ZMod 2) Λ s occ l v = 0 ↔ occ v = z2Occ Λ s l v := by
    intro occ l v
    have hval : gaussDefect (1 : ZMod 2) Λ s occ l v =
        (if occ v then 1 else 0) + z2Charge Λ s l v := by
      have h2 : (2 : ZMod 2) = 0 := rfl
      rw [gaussDefect, chargeOf, z2Charge, zsmul_eq_mul, mul_one]
      split_ifs <;> push_cast <;>
        linear_combination (-(s v : ZMod 2) - Λ.divergence l v) * h2
    rw [hval, z2Occ]
    generalize z2Charge Λ s l v = x
    cases occ v <;> revert x <;> decide
  constructor
  · rintro ⟨ξ, rfl⟩ k
    induction ξ using Finsupp.induction_linear with
    | zero => simp
    | add ψ₁ ψ₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | single l a =>
      rw [z2Embed_single, map_smul, gauge_tensorBasis]
      simp only [(hdef _ _ _).mpr rfl]
      simp
  · intro h
    have hsupp : ∀ p ∈ (b.repr ψ).support, p.1 = z2Occ Λ s p.2 := by
      intro p hp
      funext v
      rw [← hdef]
      refine Multiplicative.ofAdd.injective (hχ (MonoidHom.ext fun g ↦ ?_))
      have hG := b.repr_apply_eq_mul_of_apply_eq_smul
        ((system χ 1 hc Λ s).gauge (Pi.mulSingle v g) : Module.End ℂ (StateSpace ℂ (ZMod 2) V E))
        (fun q ↦ ((∏ w, χ (Multiplicative.ofAdd (gaussDefect (1 : ZMod 2) Λ s q.1 q.2 w))
          ((Pi.mulSingle v g : V → G) w) : ℂˣ) : ℂ))
        (fun q ↦ by
          rw [tensorBasisBasis_apply]
          exact gauge_tensorBasis χ 1 hc Λ s (Pi.mulSingle v g) q.1 q.2) ψ p
      rw [h, eq_comm] at hG
      have h1 := mul_right_cancel₀ (Finsupp.mem_support_iff.mp hp) (hG.trans (one_mul _).symm)
      rw [Units.val_eq_one, Finset.prod_eq_single v
        (fun w _ hw ↦ by simp [Pi.mulSingle_eq_of_ne hw]) (by simp), Pi.mulSingle_eq_same] at h1
      rw [h1, ofAdd_zero, map_one, MonoidHom.one_apply]
    rw [← b.linearCombination_repr ψ, Finsupp.linearCombination_apply]
    refine Submodule.finsuppSum_mem _ _ _ _ fun p hp ↦ Submodule.smul_mem _ _
      ⟨Finsupp.single p.2 (φ p.2)⁻¹, ?_⟩
    rw [z2Embed_single, inv_mul_cancel₀ (hφ _), one_smul, tensorBasisBasis_apply,
      ← hsupp p (Finsupp.mem_support_iff.mpr hp)]

end Embedding

/-! ### The Hamiltonian of the links alone -/

section Operators

variable {Λ : Lattice V E} (O : LinkOrder Λ) (s : V → ℤ)

omit [DecidableEq V] [Fintype E] in
/-- **The transformed Wilson line on the links alone**: the coefficient of the path, its sign
factor `ξ`, and the flip of the fluxes on its links. Source: arXiv:1805.05347, `Urtrans` and
`HBtr` (lines 244–302). -/
def z2Line {x y : V} (p : Λ.Path x y) : Module.End ℂ ((E → ZMod 2) →₀ ℂ) :=
  O.pathCoeff p • (diagEnd (linkSign (p.linkList.flatMap O.xiLinks)) *
    shiftEnd ℂ fun l ↦ l + fun e ↦ p.flow e • (1 : ZMod 2))

/-- **The transformed string on the links alone**: the transformed Wilson line on the
configurations of fluxes for which the end of the path is occupied and its start is empty. -/
def z2String {x y : V} (p : Λ.Path x y) : Module.End ℂ ((E → ZMod 2) →₀ ℂ) :=
  z2Line O p * diagEnd fun l ↦ hopAmp ℂ x y (z2Occ Λ s l)

omit [DecidableEq V] [Fintype E] in
theorem z2Line_single {x y : V} (p : Λ.Path x y) (l : E → ZMod 2) (a : ℂ) :
    z2Line O p (Finsupp.single l a) =
      Finsupp.single (l + fun e ↦ p.flow e • (1 : ZMod 2))
        (O.pathCoeff p * linkSign (p.linkList.flatMap O.xiLinks)
          (l + fun e ↦ p.flow e • (1 : ZMod 2)) * a) := by
  rw [z2Line, LinearMap.smul_apply, mul_apply_eq_comp, shiftEnd_single, diagEnd_single,
    Finsupp.smul_single, smul_eq_mul, mul_assoc]

theorem z2String_single {x y : V} (p : Λ.Path x y) (l : E → ZMod 2) (a : ℂ) :
    z2String O s p (Finsupp.single l a) =
      Finsupp.single (l + fun e ↦ p.flow e • (1 : ZMod 2))
        (O.pathCoeff p * linkSign (p.linkList.flatMap O.xiLinks)
          (l + fun e ↦ p.flow e • (1 : ZMod 2)) * (hopAmp ℂ x y (z2Occ Λ s l) * a)) := by
  rw [z2String, mul_apply_eq_comp, diagEnd_single, z2Line_single]

variable {s}

omit [DecidableEq V] [Fintype E] in
/-- Flipping the fluxes along a path twice leaves them unchanged. -/
theorem add_flow_add_flow {x y : V} (p : Λ.Path x y) (l : E → ZMod 2) :
    ((l + fun e ↦ p.flow e • (1 : ZMod 2)) + fun e ↦ p.flow e • (1 : ZMod 2)) = l := by
  rw [add_assoc]
  funext e
  simp only [Pi.add_apply, CharTwo.add_self_eq_zero, add_zero]

theorem z2Charge_add_flow {x y : V} (p : Λ.Path x y) (l : E → ZMod 2) (v : V) :
    z2Charge Λ s (l + fun e ↦ p.flow e • (1 : ZMod 2)) v =
      z2Charge Λ s l v + (if x = v then 1 else 0) + if y = v then 1 else 0 := by
  rw [z2Charge, Lattice.divergence_add, Lattice.divergence_zsmul_right,
    Lattice.Path.divergence_flow, z2Charge, sub_smul, CharTwo.sub_eq_add, zsmul_eq_mul,
    zsmul_eq_mul, mul_one, mul_one]
  push_cast
  ring

/-- Flipping the fluxes along a closed path leaves the occupations of the Gauss law unchanged. -/
theorem z2Occ_add_flow_loop {x : V} (p : Λ.Path x x) (l : E → ZMod 2) :
    z2Occ Λ s (l + fun e ↦ p.flow e • (1 : ZMod 2)) = z2Occ Λ s l := by
  funext v
  rw [z2Occ, z2Occ, z2Charge_add_flow, add_assoc, CharTwo.add_self_eq_zero, add_zero]

/-- When the end of a path is occupied and its start is empty, flipping the fluxes along it
moves the particle. -/
theorem z2Occ_add_flow {x y : V} (hxy : x ≠ y) (p : Λ.Path x y) (l : E → ZMod 2)
    (hx : z2Charge Λ s l x = 0) (hy : z2Charge Λ s l y = 1) :
    z2Occ Λ s (l + fun e ↦ p.flow e • (1 : ZMod 2)) = hopCfg x y (z2Occ Λ s l) := by
  have h2 : (1 : ZMod 2) + 1 = 0 := rfl
  funext v
  rw [z2Occ, z2Charge_add_flow]
  by_cases hvx : v = x
  · subst hvx
    simp [hopCfg, hx, hxy.symm]
  · by_cases hvy : v = y
    · subst hvy
      simp [hopCfg, hy, hxy, h2, hxy.symm]
    · simp [hopCfg, z2Occ, Function.update_of_ne hvx, Function.update_of_ne hvy, Ne.symm hvx,
        Ne.symm hvy]

variable [LinearOrder V] [Fintype V]

omit [DecidableEq E] in
theorem paritySign_z2Occ (l : E → ZMod 2) (x : V) :
    paritySign ℂ (Finset.univ.filter (· < x)) (z2Occ Λ s l) =
      LGT.paritySign (z2CumCharge Λ s l x + z2Charge Λ s l x) := by
  have h1 : z2CumCharge Λ s l x + z2Charge Λ s l x =
      ∑ w ∈ Finset.univ.filter (· < x), z2Charge Λ s l w := by
    have h2 : z2CumCharge Λ s l x =
        ∑ w ∈ Finset.univ.filter (· < x), z2Charge Λ s l w + z2Charge Λ s l x := by
      rw [z2CumCharge, ← Finset.sum_filter,
        show Finset.univ.filter (· ≤ x) = insert x (Finset.univ.filter (· < x)) by
          ext w; simp [le_iff_eq_or_lt],
        Finset.sum_insert (by simp), add_comm]
    rw [h2, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  rw [h1, paritySign]
  generalize Finset.univ.filter (· < x) = S
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, LGT.paritySign_add, ih]
    congr 1
    have h01 : z2Charge Λ s l a = 0 ∨ z2Charge Λ s l a = 1 := by
      generalize z2Charge Λ s l a = x
      revert x
      decide
    rcases h01 with h | h <;> simp [z2Occ, h]

omit [LinearOrder V] [Fintype V] in
theorem z2CumCharge_add_flow [LinearOrder V] [Fintype V] {x y : V} (p : Λ.Path x y)
    (l : E → ZMod 2) (v : V) :
    z2CumCharge Λ s (l + fun e ↦ p.flow e • (1 : ZMod 2)) v =
      z2CumCharge Λ s l v + (if x ≤ v then 1 else 0) + if y ≤ v then 1 else 0 := by
  have h : ∀ z : V, ∑ w, (if w ≤ v then (if z = w then 1 else 0 : ZMod 2) else 0) =
      if z ≤ v then 1 else 0 := fun z ↦ by
    rw [Finset.sum_eq_single z (fun w _ hw ↦ by simp [Ne.symm hw])
      (fun h ↦ absurd (Finset.mem_univ z) h)]
    simp
  rw [z2CumCharge, z2CumCharge, ← h x, ← h y, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [z2Charge_add_flow]
  split_ifs <;> simp

/-- **A Wilson loop acts on the states of the Gauss law as the transformed loop on the links
alone**, `U(p) W = W (c_p ξ_p X_p)`. -/
theorem wilsonLoop_comp_z2Embed {x : V} (p : Λ.Path x x) :
    (system χ 1 hc Λ s).wilsonLoop p ∘ₗ z2Embed Λ s (z2Phase s O) =
      z2Embed Λ s (z2Phase s O) ∘ₗ z2Line O p := by
  refine comp_z2Embed_ext fun l ↦ ?_
  have h := z2Phase_add_flow s O p (l + fun e ↦ p.flow e • (1 : ZMod 2))
  have h1 : ∀ a : ZMod 2, 1 + a + a + 1 = 0 := by decide
  rw [add_flow_add_flow, ite_eq_left le_rfl, h1, LGT.paritySign_zero, mul_one] at h
  rw [wilsonLoop_tensorBasis, z2Line_single, z2Embed_single, z2Occ_add_flow_loop, h, mul_one]
  rfl

/-- **A fermionic string acts on the states of the Gauss law as the transformed string on the
links alone.** -/
theorem fermionHopping_comp_z2Embed {x y : V} (hxy : x ≠ y) (p : Λ.Path x y) :
    (system χ 1 hc Λ s).fermionHopping τ p ∘ₗ z2Embed Λ s (z2Phase s O) =
      z2Embed Λ s (z2Phase s O) ∘ₗ z2String O s p := by
  refine comp_z2Embed_ext fun l ↦ ?_
  rw [fermionHopping_tensorBasis _ _ _ _ _ hxy, hopping_tensorBasis _ _ _ _ _ hxy,
    z2String_single, z2Embed_single]
  have h01 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  by_cases hh : z2Charge Λ s l x = 0 ∧ z2Charge Λ s l y = 1
  · obtain ⟨hx, hy⟩ := hh
    have h := z2Phase_add_flow s O p (l + fun e ↦ p.flow e • (1 : ZMod 2))
    rw [add_flow_add_flow] at h
    have hamp : hopAmp ℂ x y (z2Occ Λ s l) = 1 := by simp [hopAmp, z2Occ, hx, hy]
    rw [← z2Occ_add_flow hxy p l hx hy, paritySign_z2Occ, paritySign_z2Occ, hamp, one_smul,
      smul_smul, h]
    refine congrArg (fun a : ℂ ↦ a • _) ?_
    have hx' := z2Charge_add_flow (s := s) p l x
    have hcum := z2CumCharge_add_flow (s := s) p l y
    rw [ite_eq_left rfl, ite_eq_right hxy.symm, hx] at hx'
    rw [ite_eq_left le_rfl] at hcum
    have hexp : ∀ a b d : ZMod 2,
        a + (0 + 1 + 0) + (b + 1) + (1 + a + (b + d + 1) + d) = 0 := by decide
    have hs := congrArg LGT.paritySign (hexp (z2CumCharge Λ s (l + fun e ↦
        p.flow e • (1 : ZMod 2)) x)
      (z2CumCharge Λ s l y) (if x ≤ y then 1 else 0))
    rw [LGT.paritySign_add, LGT.paritySign_add, LGT.paritySign_zero] at hs
    rw [hx', hy, hcum]
    linear_combination (O.pathCoeff p * linkSign (p.linkList.flatMap O.xiLinks)
      (l + fun e ↦ p.flow e • (1 : ZMod 2)) *
        z2Phase s O (l + fun e ↦ p.flow e • (1 : ZMod 2))) * hs
  · have hamp : hopAmp ℂ x y (z2Occ Λ s l) = 0 := by
      rcases h01 (z2Charge Λ s l x) with hx | hx <;> rcases h01 (z2Charge Λ s l y) with hy | hy <;>
        simp_all [hopAmp, z2Occ]
    simp [hamp]

/-! ### The Hamiltonian -/

variable {P : Type*} [Fintype P]

omit [LinearOrder V] [Fintype V] [DecidableEq E] in
/-- Intertwining relations add up. -/
theorem sum_comp_z2Embed {ι : Type*} (S : Finset ι) (φ : (E → ZMod 2) → ℂ)
    {A : ι → Module.End ℂ (StateSpace ℂ (ZMod 2) V E)}
    {B : ι → Module.End ℂ ((E → ZMod 2) →₀ ℂ)} (a : ι → ℂ)
    (h : ∀ i, A i ∘ₗ z2Embed Λ s φ = z2Embed Λ s φ ∘ₗ B i) :
    (∑ i ∈ S, a i • A i) ∘ₗ z2Embed Λ s φ = z2Embed Λ s φ ∘ₗ ∑ i ∈ S, a i • B i := by
  refine LinearMap.ext fun ψ ↦ ?_
  simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
  exact Finset.sum_congr rfl fun i _ ↦ congrArg (a i • ·) (LinearMap.congr_fun (h i) ψ)

variable (s) in
/-- **The Hamiltonian of the links alone** for the `ℤ₂` theory with fermionic matter: the
electric energies, the masses as functions of the Gauss charges, the plaquettes with their sign
factors `ξ_p` and coefficients, and for every link the flip of its flux with the sign factor
`ξ_e`, the coefficient `∓ i`, and the projectors on the configurations between which a particle
can hop. Source: arXiv:2206.08909, lines 193–212 (the transformed Hamiltonian and the
elimination of the matter); arXiv:1905.00652, lines 406–434. -/
def z2Hamiltonian (plaq : P → Σ x : V, Λ.Path x x) (β : P → ℂ) (f : E → ZMod 2 → ℂ)
    (m : V → ℂ) (t t' : E → ℂ) : Module.End ℂ ((E → ZMod 2) →₀ ℂ) :=
  diagEnd (fun l ↦ ∑ e, f e (l e)) +
    (diagEnd (fun l ↦ ∑ v, m v * if z2Charge Λ s l v = 1 then 1 else 0) +
      (∑ p, β p • z2Line O (plaq p).2 +
        (∑ e, t e • z2String O s
            (.forward e (.nil (Λ.dst e)) : Λ.Path (Λ.src e) (Λ.dst e)) +
          ∑ e, t' e • z2String O s
            (.backward e (.nil (Λ.src e)) : Λ.Path (Λ.dst e) (Λ.src e)))))

omit [LinearOrder V] [Fintype V] in
theorem electric_comp_z2Embed (φ : (E → ZMod 2) → ℂ) (f : E → ZMod 2 → ℂ) :
    (∑ e, (system χ 1 hc Λ s).linkEmb e (fluxOperator (f e))) ∘ₗ z2Embed Λ s φ =
      z2Embed Λ s φ ∘ₗ diagEnd fun l ↦ ∑ e, f e (l e) := by
  refine comp_z2Embed_ext fun l ↦ ?_
  simp only [LinearMap.sum_apply, fluxOperator_tensorBasis, diagEnd_single, z2Embed_single,
    ← Finset.sum_smul, smul_smul, mul_one, mul_comm (φ l)]

omit [LinearOrder V] in
theorem mass_comp_z2Embed (φ : (E → ZMod 2) → ℂ) (m : V → ℂ) :
    (∑ v, (system χ 1 hc Λ s).matterEmb v (m v • number ℂ)) ∘ₗ z2Embed Λ s φ =
      z2Embed Λ s φ ∘ₗ diagEnd fun l ↦ ∑ v, m v * if z2Charge Λ s l v = 1 then 1 else 0 := by
  refine comp_z2Embed_ext fun l ↦ ?_
  simp only [LinearMap.sum_apply, map_smul, LinearMap.smul_apply, number_tensorBasis, ite_z2Occ,
    diagEnd_single, z2Embed_single, ← Finset.sum_smul, smul_smul, mul_one, mul_comm (φ l)]

/-- **The `ℤ₂` theory with fermions is a spin system of the links alone.** On any finite lattice
without loops, for every ordering of the vertices, every order of the links at the vertices and
every background, `H W = W H'`: `W` maps the space of the links isometrically
(`LGT.FluxMatter.basisInner_z2Embed`) onto the states satisfying the Gauss law
(`LGT.FluxMatter.mem_range_z2Embed_iff`), and there the Hamiltonian with fermionic matter is
`H'`. On the torus this holds in all sectors of the Wilson loops around it. Source:
arXiv:2206.08909, lines 191–212; arXiv:1805.05347 and arXiv:1905.00652, lines 406–434. -/
theorem fermionicHamiltonian_comp_z2Embed (plaq : P → Σ x : V, Λ.Path x x) (β : P → ℂ)
    (f : E → ZMod 2 → ℂ) (m : V → ℂ) (t t' : E → ℂ) :
    fermionicHamiltonian χ 1 hc Λ s plaq β f m t t' ∘ₗ z2Embed Λ s (z2Phase s O) =
      z2Embed Λ s (z2Phase s O) ∘ₗ z2Hamiltonian O s plaq β f m t t' := by
  rw [fermionicHamiltonian_eq, z2Hamiltonian]
  simp only [LinearMap.add_comp, LinearMap.comp_add]
  rw [electric_comp_z2Embed, mass_comp_z2Embed,
    sum_comp_z2Embed _ _ _ fun p ↦ wilsonLoop_comp_z2Embed χ hc O (plaq p).2,
    sum_comp_z2Embed _ _ _ fun e ↦ fermionHopping_comp_z2Embed χ hc O (O.src_ne_dst e) _,
    sum_comp_z2Embed _ _ _ fun e ↦ fermionHopping_comp_z2Embed χ hc O (O.src_ne_dst e).symm _]

/-! ### The hard-core bosons -/

variable (Λ s) in
omit [LinearOrder V] [Fintype V] [Fintype E] in
/-- The product of the operators `P_ℓ`, the gauge transformation by an element `z` with
`c(z) = -1`, over a list of links is the sign factor of the list. -/
theorem signOp_tensorBasis {z : G} (hz : c z = -1) (L : List E) (occ : V → Bool)
    (l : E → ZMod 2) :
    (system χ 1 hc Λ s).signOp z L (tensorBasis ℂ occ l) =
      linkSign L l • tensorBasis ℂ occ l := by
  have hP : ∀ x : ZMod 2, fluxChar χ z⁻¹ x = LGT.paritySign x := by
    have h0 : fluxChar χ z⁻¹ (0 : ZMod 2) = 1 := by simp [fluxChar]
    have h1 : fluxChar χ z⁻¹ (1 : ZMod 2) = -1 := by simp [fluxChar, hc, hz]
    intro x
    have hx : x = 0 ∨ x = 1 := by revert x; decide
    rcases hx with rfl | rfl
    · rw [h0, LGT.paritySign_zero]
    · rw [h1, LGT.paritySign_one]
  induction L with
  | nil => simp [GaugeSystem.signOp, linkSign]
  | cons a L ih =>
    rw [GaugeSystem.signOp, List.map_cons, List.prod_cons, ← GaugeSystem.signOp,
      mul_apply_eq_comp, ih, map_smul, linkEmb_tensorBasis χ 1 hc Λ s a _ occ l (l a)
        (LGT.paritySign (l a)) (by
          change diagEnd (fluxChar χ z⁻¹) _ = _
          rw [diagEnd_single, mul_one, hP]),
      Function.update_eq_self, smul_smul]
    congr 1
    simp [linkSign, mul_comm]

omit [LinearOrder V] in
/-- **The elimination of the hard-core bosons.** The Hamiltonian of the hard-core bosons with the
sign factors `ξ`, the output of the fermion elimination
(`LGT.FluxMatter.globalConj_fermionicHamiltonian_mul_etaRep`), acts on the states of the Gauss
law as the same Hamiltonian of the links alone, here without phases: `H'_hc W₀ = W₀ H'` with
`W₀ |l⟩ = |occ(l)⟩ ⊗ |l⟩`. Source: arXiv:2206.08909, lines 205–212. -/
theorem hardCoreHamiltonian_comp_z2Embed {z : G} (hz : c z = -1)
    (plaq : P → Σ x : V, Λ.Path x x) (β : P → ℂ) (f : E → ZMod 2 → ℂ) (m : V → ℂ)
    (t t' : E → ℂ) :
    (∑ e, (system χ 1 hc Λ s).linkEmb e (fluxOperator (f e)) +
        (∑ v, (system χ 1 hc Λ s).matterEmb v (m v • number ℂ) +
          (∑ p, (β p * O.pathCoeff (plaq p).2) •
              ((system χ 1 hc Λ s).signOp z ((plaq p).2.linkList.flatMap O.xiLinks) *
                (system χ 1 hc Λ s).wilsonLoop (plaq p).2) +
            (∑ e, (t e * -Complex.I) • ((system χ 1 hc Λ s).signOp z (O.xiLinks e) *
                (system χ 1 hc Λ s).hopping
                  (.forward e (.nil (Λ.dst e)) : Λ.Path (Λ.src e) (Λ.dst e))) +
              ∑ e, (t' e * Complex.I) • ((system χ 1 hc Λ s).signOp z (O.xiLinks e) *
                (system χ 1 hc Λ s).hopping
                  (.backward e (.nil (Λ.src e)) : Λ.Path (Λ.dst e) (Λ.src e))))))) ∘ₗ
        z2Embed Λ s 1 =
      z2Embed Λ s 1 ∘ₗ z2Hamiltonian O s plaq β f m t t' := by
  have hloop : ∀ {x : V} (p : Λ.Path x x),
      ((system χ 1 hc Λ s).signOp z (p.linkList.flatMap O.xiLinks) *
        (system χ 1 hc Λ s).wilsonLoop p) ∘ₗ z2Embed Λ s 1 =
      z2Embed Λ s 1 ∘ₗ (diagEnd (linkSign (p.linkList.flatMap O.xiLinks)) *
        shiftEnd ℂ fun l ↦ l + fun e ↦ p.flow e • (1 : ZMod 2)) := fun p ↦ by
    refine comp_z2Embed_ext fun l ↦ ?_
    rw [mul_apply_eq_comp, wilsonLoop_tensorBasis, signOp_tensorBasis χ hc Λ s hz,
      mul_apply_eq_comp, shiftEnd_single, diagEnd_single, z2Embed_single, z2Occ_add_flow_loop]
    simp only [Pi.one_apply, one_smul, mul_one]
    rfl
  have hstring : ∀ {x y : V} (_ : x ≠ y) (p : Λ.Path x y),
      ((system χ 1 hc Λ s).signOp z (p.linkList.flatMap O.xiLinks) *
        (system χ 1 hc Λ s).hopping p) ∘ₗ z2Embed Λ s 1 =
      z2Embed Λ s 1 ∘ₗ (diagEnd (linkSign (p.linkList.flatMap O.xiLinks)) *
        (shiftEnd ℂ fun l ↦ l + fun e ↦ p.flow e • (1 : ZMod 2)) *
          diagEnd fun l ↦ hopAmp ℂ x y (z2Occ Λ s l)) := fun {x y} hxy p ↦ by
    refine comp_z2Embed_ext fun l ↦ ?_
    rw [mul_apply_eq_comp, hopping_tensorBasis _ _ _ _ _ hxy, map_smul,
      signOp_tensorBasis χ hc Λ s hz, mul_apply_eq_comp, mul_apply_eq_comp, diagEnd_single,
      shiftEnd_single, diagEnd_single, z2Embed_single]
    simp only [Pi.one_apply, mul_one, smul_smul]
    have h01 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    by_cases hh : z2Charge Λ s l x = 0 ∧ z2Charge Λ s l y = 1
    · rw [z2Occ_add_flow hxy p l hh.1 hh.2, one_mul, mul_comm]
      rfl
    · have hamp : hopAmp ℂ x y (z2Occ Λ s l) = 0 := by
        rcases h01 (z2Charge Λ s l x) with hx | hx <;>
          rcases h01 (z2Charge Λ s l y) with hy | hy <;> simp_all [hopAmp, z2Occ]
      simp [hamp]
  have hF := fun e : E ↦ hstring (O.src_ne_dst e)
    (.forward e (.nil (Λ.dst e)) : Λ.Path (Λ.src e) (Λ.dst e))
  have hB := fun e : E ↦ hstring (O.src_ne_dst e).symm
    (.backward e (.nil (Λ.src e)) : Λ.Path (Λ.dst e) (Λ.src e))
  simp only [Lattice.Path.linkList_forward, Lattice.Path.linkList_backward,
    Lattice.Path.linkList_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hF hB
  rw [z2Hamiltonian]
  simp only [LinearMap.add_comp, LinearMap.comp_add, z2String, z2Line, smul_mul_assoc, smul_smul,
    LinkOrder.pathCoeff_forward, LinkOrder.pathCoeff_backward, Lattice.Path.linkList_forward,
    Lattice.Path.linkList_backward, Lattice.Path.linkList_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil]
  rw [electric_comp_z2Embed, mass_comp_z2Embed, sum_comp_z2Embed _ _ _ fun p ↦ hloop (plaq p).2,
    sum_comp_z2Embed _ _ _ hF, sum_comp_z2Embed _ _ _ hB]

end Operators

end FluxMatter

end LGT
