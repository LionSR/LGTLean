/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.SignedIsingGauge
import LGTLean.Examples.SignedIsingTorus
import LGTLean.Examples.Z2Square.ChargeSectors
import LGTLean.Examples.Z2Square.PlaneState

/-!
# Means in the lowest states with static charges

`H = κ Σ_e (1 - X_e) - b Σ_p W_p - J Σ_v A_v` on the `L × L` torus. Let `ψ` be a lowest state
among those with the static charges `A_v = s_v`, normalized, and let `b > 0`. For a set `S` of
plaquettes and a set `F` of links the mean of `Π_{p ∈ S} W_p Π_{e ∈ F} X_e` in `ψ` is a convex
combination of four numbers, one for each class of the 't Hooft loops around the torus. Each is the
mean of the product of the spin flips at the vertices `S` of the dual lattice and of the couplings
of neighbouring spins on `Q` in the ground state of the transverse-field Ising model on the dual
lattice, `Q` the dual links of `F`, with couplings `κ j_e` whose signs have the products `s_v`
around the dual plaquettes, times `Π_{e ∈ F} j_e` (`LGT.Z2.IsLowestChargeEnergy.exists_weights`).

## Main definitions

* `LGT.Z2.chargeMap` — the map from the dual model to the states with static charges.
* `LGT.Z2.dualVertices`, `LGT.Z2.dualLinks`.

## Main results

* `LGT.Z2.exists_dual_eq_groundVector`, `LGT.Z2.IsLowestChargeEnergy.exists_weights`.
-/

open LGT.GroupElement (sgn)
open Finset ManyBody Matrix

open scoped InnerProductSpace

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.Z2

open GroupElement Ising

local notation "ℤ₂" => Multiplicative (ZMod 2)

variable {L : ℕ} [NeZero L]

local notation "𝓗" => StateSpace (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool)
local notation "𝒞" => ((ZMod L × ZMod L) × Bool → ℤˣ)

/-! ### The dual operators -/

/-- The operator `S_j` on the wave functions is multiplication by the character of `j`. -/
theorem linkFun_signOp (j : 𝒞) (φ : 𝓗) (g : 𝒞) :
    linkFun (signOp j φ) g = ((linkCharacter j g : ℤ) : ℂ) * linkFun φ g :=
  (configBasis _ _).repr_apply_eq_mul_of_apply_eq_smul (signOp j)
    (fun q ↦ ((linkCharacter j q.2 : ℤ) : ℂ)) (signOp_configBasis j) φ (fun _ ↦ (), g)

/-- The operator `S_j` preserves the inner product. -/
theorem stateInner_signOp (j : 𝒞) (φ φ' : 𝓗) :
    stateInner L (signOp j φ) (signOp j φ') = stateInner L φ φ' := by
  rw [stateInner_eq_sum, stateInner_eq_sum]
  refine sum_congr rfl fun g _ ↦ ?_
  rw [linkFun_signOp, linkFun_signOp, star_mul', star_intCast]
  linear_combination star (linkFun φ g) * linkFun φ' g * unitSign_mul_self
    (linkCharacter j g)

/-- The state with static charges of a state of the dual model. -/
def chargeMap (j : 𝒞) : DualSpace (ZMod L × ZMod L) →ₗ[ℂ] 𝓗 := signOp j ∘ₗ torusDualityMap 1

/-- The map from the dual model intertwines `X_e` with `j_e` times the coupling of the two dual
spins at the dual link. -/
theorem linkX_comp_chargeMap (j : 𝒞) (e : (ZMod L × ZMod L) × Bool) :
    linkX L e ∘ₗ chargeMap j = chargeMap j ∘ₗ (((j e : ℤ) : ℂ) •
      dualBond (squareTorus L) (squareTorusPlaquettes L) e) := LinearMap.ext fun x ↦ by
  have h1 := LinearMap.congr_fun (linkEmb_flip_comp_torusDualityMap (L := L) 1 e) x
  simp only [LinearMap.comp_apply, twistSign, sectorSign_one_left,
    Units.val_one, Int.cast_one, one_smul] at h1
  rw [LinearMap.comp_apply, LinearMap.comp_apply, chargeMap, LinearMap.comp_apply,
    LinearMap.comp_apply, linkX, linkEmb_flip_signOp, h1, LinearMap.smul_apply, map_smul, map_smul]

/-- The map from the dual model intertwines the plaquette operator `W_p` with the dual field at
`p`. -/
theorem wilsonLoop_comp_chargeMap (j : 𝒞) (p : ZMod L × ZMod L) :
    (system (L := L)).wilsonLoop (squarePlaquette p) ∘ₗ chargeMap j = chargeMap j ∘ₗ dualZ p :=
  LinearMap.ext fun x ↦ by
    have h2 := LinearMap.congr_fun (wilsonLoop_comp_torusDualityMap (L := L) 1 p) x
    exact (wilsonLoop_signOp j _ _).trans (congrArg _ h2)

/-- A product of plaquette operators on the wave functions. -/
theorem linkFun_wilsonLoop_prod (l : List (ZMod L × ZMod L)) (φ : 𝓗) (g : 𝒞) :
    linkFun ((l.map fun p ↦ (system (L := L)).wilsonLoop (squarePlaquette p)).prod φ) g =
      (l.map fun p ↦ ((plaquetteSign g p : ℤ) : ℂ)).prod * linkFun φ g := by
  have h1 : ∀ p (φ : 𝓗), linkFun ((system (L := L)).wilsonLoop (squarePlaquette p) φ) g =
      ((plaquetteSign g p : ℤ) : ℂ) * linkFun φ g := fun p φ ↦ by
    refine (configBasis _ _).repr_apply_eq_mul_of_apply_eq_smul
      ((system (L := L)).wilsonLoop (squarePlaquette p))
      (fun q ↦ ((plaquetteSign q.2 p : ℤ) : ℂ)) (fun q ↦ ?_) φ (fun _ ↦ (), g)
    obtain ⟨m, g⟩ := q
    obtain rfl : m = fun _ ↦ () := Subsingleton.elim _ _
    rw [tensorBasisBasis_apply]
    refine (wilsonLoop_tensorBasis' _ _ g).trans ?_
    rw [← fluxMap_torus]
    rfl
  induction l with
  | nil => simp
  | cons p l ih =>
    rw [List.map_cons, List.prod_cons, mul_apply_eq_comp, h1, ih, List.map_cons, List.prod_cons,
      mul_assoc]

/-- The plaquettes as vertices of the dual lattice. -/
def dualVertices (S : Finset (ZMod L × ZMod L)) : Finset (Fin 2 → ZMod L) :=
  S.map (vertexEquiv L).toEmbedding

/-- The dual links. -/
def dualLinks (F : Finset ((ZMod L × ZMod L) × Bool)) : Finset ((Fin 2 → ZMod L) × Fin 2) :=
  F.map dualLinkEquiv.toEmbedding

/-- A product of couplings with signs in the basis of the couplings of the dual model. -/
theorem dualFourier_signedBond_list (j : 𝒞) (l : List ((ZMod L × ZMod L) × Bool)) (hl : l.Nodup)
    (x : DualSpace (ZMod L × ZMod L)) (U : (Fin 2 → ZMod L) → ℤ₂) :
    dualFourier ((l.map fun e ↦ ((j e : ℤ) : ℂ) •
      dualBond (squareTorus L) (squareTorusPlaquettes L) e).prod x) U =
      ((∏ e ∈ dualLinks l.toFinset, sgnR (dualSigns j e) : ℝ) : ℂ) *
        ((pairProduct torusSrc torusDst (dualLinks l.toFinset) U : ℝ) : ℂ) * dualFourier x U := by
  induction l with
  | nil => simp [dualLinks, pairProduct]
  | cons e l ih =>
    obtain ⟨he, hl⟩ := List.nodup_cons.1 hl
    have h1 : dualLinks (e :: l).toFinset = insert (dualLinkEquiv e) (dualLinks l.toFinset) := by
      simp [dualLinks]
    have h2 : dualLinkEquiv e ∉ dualLinks l.toFinset := by simpa [dualLinks] using he
    rw [List.map_cons, List.prod_cons, mul_apply_eq_comp, LinearMap.smul_apply, map_smul,
      Pi.smul_apply, dualFourier_dualBond, ih hl, h1, prod_insert h2, pairProduct, pairProduct,
      prod_insert h2, dualSigns, Equiv.symm_apply_apply]
    change _ • (((sgn (U (torusSrc (dualLinkEquiv e))) *
      sgn (U (torusDst (dualLinkEquiv e))) : ℝ) : ℂ) * _) = _
    rw [smul_eq_mul, sgnR]
    push_cast
    ring

/-- **The product of plaquettes and flips in the dual model.** -/
theorem exists_localProduct_chargeMap (j : 𝒞) {G F : Finset ((ZMod L × ZMod L) × Bool)}
    {S : Finset (ZMod L × ZMod L)} (hG : ∀ g : 𝒞, ∏ e ∈ G, g e = ∏ p ∈ S, plaquetteSign g p)
    (x : DualSpace (ZMod L × ZMod L)) : ∃ y, localProduct G F (chargeMap j x) = chargeMap j y ∧
      dualFourier y = ((∏ e ∈ dualLinks F, sgnR (dualSigns j e) : ℝ) : ℂ) •
        (Ising.loopMatrix torusSrc torusDst (dualVertices S) (dualLinks F) *ᵥ dualFourier x) := by
  refine ⟨(S.toList.map fun p ↦ dualZ p).prod ((F.toList.map fun e ↦ ((j e : ℤ) : ℂ) •
      dualBond (squareTorus L) (squareTorusPlaquettes L) e).prod x), ?_, funext fun U ↦ ?_⟩
  · have h1 : (G.toList.map (linkZ L)).prod = (S.toList.map fun p ↦
        (system (L := L)).wilsonLoop (squarePlaquette p)).prod := LinearMap.ext fun φ ↦ by
      refine linkFun_injective (funext fun g ↦ ?_)
      rw [linkFun_linkZ_prod, linkFun_wilsonLoop_prod, prod_map_toList, prod_map_toList]
      have h2 := congrArg (fun u : ℤˣ ↦ ((u : ℤ) : ℂ)) (hG g)
      push_cast at h2
      rw [h2]
    rw [localProduct, h1, mul_apply_eq_comp,
      list_prod_comp (chargeMap j) _ _ (linkX_comp_chargeMap j),
      list_prod_comp (chargeMap j) _ _ (wilsonLoop_comp_chargeMap j)]
  · have h1 : LGT.Z2.flipSet (S.image (vertexEquiv L)) U = Ising.flipSet (dualVertices S) U := by
      rw [dualVertices, map_eq_image]; rfl
    rw [dualFourier_dualZ_prod (nodup_toList _), dualFourier_signedBond_list _ _ (nodup_toList _),
      toList_toFinset, toList_toFinset, h1, Pi.smul_apply, loopMatrix_mulVec, smul_eq_mul,
      mul_assoc]

/-! ### The lowest state in one class -/

/-- The constant `2 κ L² - b L²` by which the dual model differs from the Ising model in a
transverse field. -/
def dualConstant (L : ℕ) [NeZero L] (κ b : ℝ) : ℝ :=
  κ * Fintype.card ((Fin 2 → ZMod L) × Fin 2) - b * L ^ 2

/-- The dual model with the signs `j`, in the basis of the couplings, is an Ising model in a
transverse field with the couplings `κ j_e`, up to a constant. -/
theorem dualFourier_signedDualHamiltonian_eq (j : 𝒞) (κ b : ℝ) (x : DualSpace (ZMod L × ZMod L)) :
    dualFourier (signedDualHamiltonian j κ b x) =
      isingEnergy torusSrc torusDst (fun e ↦ κ * sgnR (dualSigns j e)) b *ᵥ dualFourier x +
        ((dualConstant L κ b : ℝ) : ℂ) • dualFourier x := by
  rw [dualFourier_signedDualHamiltonian]
  funext U
  rw [Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, twistedMatrix_mulVec, Pi.add_apply,
    isingEnergy_mulVec, isingPotential, Pi.smul_apply, dualConstant, ← sum_mul]
  have h1 : ∑ e : (Fin 2 → ZMod L) × Fin 2, ((-(κ * sgnR (dualSigns j e)) : ℝ) : ℂ) *
      ((sgn (U (torusSrc e)) * sgn (U (torusDst e)) : ℝ) : ℂ) =
        ((-(κ * ∑ e : (Fin 2 → ZMod L) × Fin 2, sgnR (dualSigns j e) *
          (sgn (U e.1) * sgn (U (e.1 + Pi.single e.2 1)))) : ℝ) : ℂ) := by
    rw [mul_sum, ← sum_neg_distrib]
    push_cast
    exact sum_congr rfl fun e _ ↦ by ring
  have h2 : ∑ p : Fin 2 → ZMod L, (b : ℂ) * (dualFourier x U - dualFourier x (flipVertex p U)) =
      b * ∑ p, (dualFourier x U - dualFourier x (flipSpin p U)) := by rw [mul_sum]; rfl
  have h3 : ∑ e : (Fin 2 → ZMod L) × Fin 2, (1 - sgnR (dualSigns j e) *
      (sgn (U e.1) * sgn (U (e.1 + Pi.single e.2 1)))) =
        Fintype.card ((Fin 2 → ZMod L) × Fin 2) - ∑ e : (Fin 2 → ZMod L) × Fin 2,
          sgnR (dualSigns j e) * (sgn (U e.1) * sgn (U (e.1 + Pi.single e.2 1))) := by
    rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one]
  rw [h1, h2, h3]
  push_cast
  simp only [smul_eq_mul]
  ring

/-- The map from the dual model for signs `j` has its image in the class of the static charges and
loops given by `j`. -/
theorem chargeMap_mem {j : 𝒞} {s : ZMod L × ZMod L → ℤˣ} {w : ℤˣ × ℤˣ}
    (h1 : ∀ v, linkCharacter j (starConfig v) = s v)
    (h2 : ∀ u, linkCharacter j (windingConfig u) = sectorSign w u)
    (x : DualSpace (ZMod L × ZMod L)) : chargeMap j x ∈ chargeClass L s w := by
  have h3 := signOp_mem_chargeClass h1 h2 (torusDualityMap_one_mem x)
  rwa [mul_one, mul_one] at h3

/-- Every state in the class given by the signs `j` is the image of a state of the dual model that
satisfies the constraint. -/
theorem exists_chargeMap_eq {j : 𝒞} {s : ZMod L × ZMod L → ℤˣ} {w : ℤˣ × ℤˣ}
    (h1 : ∀ v, linkCharacter j (starConfig v) = s v)
    (h2 : ∀ u, linkCharacter j (windingConfig u) = sectorSign w u) {φ : 𝓗}
    (hφ : φ ∈ chargeClass L s w) : ∃ x ∈ dualConstraint L, chargeMap j x = φ := by
  have h3 := signOp_mem_chargeClass h1 h2 hφ
  rw [show s * s = 1 from funext fun v ↦ Int.units_mul_self _,
    show w * w = 1 from Prod.ext (Int.units_mul_self _) (Int.units_mul_self _)] at h3
  obtain ⟨x, hx, hxφ⟩ := exists_dual_of_mem_chargeClass_one h3
  exact ⟨x, hx, by rw [chargeMap, LinearMap.comp_apply, hxφ, signOp_signOp]⟩

/-- The energy in the dual model. -/
theorem twoFieldHamiltonian_chargeMap {j : 𝒞} {s : ZMod L × ZMod L → ℤˣ} {w : ℤˣ × ℤˣ}
    (h1 : ∀ v, linkCharacter j (starConfig v) = s v)
    (h2 : ∀ u, linkCharacter j (windingConfig u) = sectorSign w u) (κ b J : ℝ)
    (x : DualSpace (ZMod L × ZMod L)) :
    twoFieldHamiltonian L κ b J (0 : ℝ) (chargeMap j x) =
      chargeMap j (signedDualHamiltonian j κ b x -
        ((J * ∑ v, ((s v : ℤ) : ℝ) : ℝ) : ℂ) • x) := by
  have h3 := toricCodeFieldHamiltonian_of_mem κ b J
    (Submodule.mem_inf.1 (chargeMap_mem h1 h2 x)).1
  rw [twoFieldHamiltonian, Complex.ofReal_zero, zero_smul, LinearMap.sub_apply,
    LinearMap.zero_apply, sub_zero, h3, map_sub, map_smul]
  congr 1
  · exact hamiltonian_signOp_torusDualityMap j κ b x
  · push_cast
    rfl

variable (L) in
/-- `E` is at most every energy in the class `w` of the states with the charges `s`. -/
def IsClassLowerBound (κ b J : ℝ) (s : ZMod L × ZMod L → ℤˣ) (w : ℤˣ × ℤˣ) (E : ℝ) : Prop :=
  ∀ φ ∈ chargeClass L s w, φ ≠ 0 → ∀ E' : ℝ,
    twoFieldHamiltonian L κ b J (0 : ℝ) φ = (E' : ℂ) • φ → E ≤ E'

/-- The lowest energy with the charges `s` is a lower bound in each of the four classes. -/
theorem IsLowestChargeEnergy.isClassLowerBound {κ b J E : ℝ} {s : ZMod L × ZMod L → ℤˣ}
    (hE : IsLowestChargeEnergy L κ b J s E) (w : ℤˣ × ℤˣ) : IsClassLowerBound L κ b J s w E :=
  fun φ hφ h0 _ h ↦ hE.2 ⟨φ, (Submodule.mem_inf.1 hφ).1, h0, h⟩

/-- **The lowest state in a class is the ground state of the dual model.** -/
theorem exists_dual_eq_groundVector {κ b J E : ℝ} (hb : 0 < b) {j : 𝒞}
    {s : ZMod L × ZMod L → ℤˣ} {w : ℤˣ × ℤˣ} (h1 : ∀ v, linkCharacter j (starConfig v) = s v)
    (h2 : ∀ u, linkCharacter j (windingConfig u) = sectorSign w u)
    (hE : IsClassLowerBound L κ b J s w E) {φ : 𝓗} (hφ : φ ∈ chargeClass L s w)
    (hφE : twoFieldHamiltonian L κ b J (0 : ℝ) φ = (E : ℂ) • φ) :
    ∃ x ∈ dualConstraint L, chargeMap j x = φ ∧ ∃ c : ℂ, dualFourier x = c • WithLp.ofLp
      (groundVector torusSrc torusDst (fun e ↦ κ * sgnR (dualSigns j e)) b) := by
  obtain ⟨x, hx, rfl⟩ := exists_chargeMap_eq h1 h2 hφ
  refine ⟨x, hx, rfl, ?_⟩
  by_cases hx0 : x = 0
  · exact ⟨0, by rw [hx0, map_zero, zero_smul]⟩
  set y : (Fin 2 → ZMod L) × Fin 2 → ℝ := fun e ↦ κ * sgnR (dualSigns j e) with hy
  set S : ℝ := J * ∑ v, ((s v : ℤ) : ℝ) with hS
  have hinj : ∀ z ∈ dualConstraint L, chargeMap j z = 0 → z = 0 := fun z hz h ↦ by
    refine torusDualityMap_injective 1 hz ?_
    rw [← signOp_signOp j (torusDualityMap 1 z)]
    exact (congrArg _ h).trans (map_zero _)
  obtain ⟨g, hg, hgap, hline, -⟩ :=
    exists_isGapped_isingEnergy (src := torusSrc (L := L)) (dst := torusDst) y hb
  -- the ground state of the dual model occurs
  obtain ⟨w₀, r, hr, hw₀, hwv⟩ :=
    exists_groundVector_eq (src := torusSrc (L := L)) (dst := torusDst) y hb
  set f : ((Fin 2 → ZMod L) → ℤ₂) → ℂ := fun U ↦ (w₀ U : ℂ) + w₀ (flipAll U) with hf
  have hfE : isingEnergy torusSrc torusDst y b *ᵥ f =
      (groundLevel torusSrc torusDst y b : ℂ) • f := funext fun U ↦ by
    have h3 := fun U ↦ congrFun (isingEnergy_mulVec_groundVector (src := torusSrc (L := L))
      (dst := torusDst) y b) U
    simp only [hwv] at h3
    have h4 := h3 U
    have h5 := h3 (flipAll U)
    rw [isingEnergy_mulVec, Pi.smul_apply] at h4 h5
    have h6 : ∀ p, flipVertex p (flipAll U) = flipAll (flipVertex p U) := fun p ↦ funext fun v ↦ by
      by_cases h : v = p
      · subst h; simp [flipVertex, flipAll]
      · simp [flipVertex, flipAll, h]
    have h7 : ∀ v, sgn (flipAll U v) = -sgn (U v) := fun v ↦ by
      have : ∀ g : ℤ₂, signEquiv (Multiplicative.ofAdd 1 * g) = -signEquiv g := by decide
      change sgn ((Multiplicative.ofAdd 1 : ℤ₂) * U v) = _
      rw [sgn, sgn, this]
      push_cast
      rfl
    simp only [h6, h7, neg_mul_neg] at h5
    rw [isingEnergy_mulVec, Pi.smul_apply, hf]
    simp only [smul_add, mul_add, sum_add_distrib, add_sub_add_comm] at h4 h5 ⊢
    linear_combination h4 + h5
  have hf0 : f ≠ 0 := fun h ↦ by
    have h3 := congrFun h 1
    have h4 : w₀ 1 + w₀ (flipAll 1) = 0 := by
      have h6 : (w₀ 1 : ℂ) + w₀ (flipAll 1) = 0 := h3
      exact_mod_cast h6
    have h5 := add_pos (hw₀ 1) (hw₀ (flipAll 1))
    rw [← mul_add, h4, mul_zero] at h5
    exact h5.false
  set y₀ : DualSpace (ZMod L × ZMod L) := dualFourierEquiv.symm f with hy₀
  have hy₀F : dualFourier y₀ = f := dualFourierEquiv.apply_symm_apply _
  have hy₀c : y₀ ∈ dualConstraint L := mem_dualConstraint_of_even fun U ↦ by
    have h3 : flipAll (flipAll U) = U := funext fun v ↦ by
      have : ∀ g : ℤ₂, Multiplicative.ofAdd 1 * (Multiplicative.ofAdd 1 * g) = g := by decide
      exact this _
    rw [hy₀F, hf]
    simp only [h3]
    exact add_comm _ _
  have hle : E ≤ groundLevel torusSrc torusDst y b + dualConstant L κ b - S := by
    refine hE (chargeMap j y₀) (chargeMap_mem h1 h2 _) (fun h ↦ hf0 ?_) _ ?_
    · rw [← hy₀F, hinj _ hy₀c h, map_zero]
    · rw [twoFieldHamiltonian_chargeMap h1 h2]
      refine Eq.trans (congrArg (chargeMap j) (dualFourier_injective ?_)) (map_smul _ _ y₀)
      rw [map_sub, dualFourier_signedDualHamiltonian_eq, map_smul, map_smul, hy₀F, hfE, ← add_smul,
        ← sub_smul, ← hS]
      push_cast
      rfl
  -- the given state
  have hxE : isingEnergy torusSrc torusDst y b *ᵥ dualFourier x =
      ((E + S - dualConstant L κ b : ℝ) : ℂ) • dualFourier x := by
    rw [twoFieldHamiltonian_chargeMap h1 h2, ← map_smul] at hφE
    have h3 : signedDualHamiltonian j κ b x - (S : ℂ) • x = (E : ℂ) • x := by
      refine sub_eq_zero.1 (hinj _ (Submodule.sub_mem _ (Submodule.sub_mem _
        (signedDualHamiltonian_mem j _ _ hx) (Submodule.smul_mem _ _ hx))
          (Submodule.smul_mem _ _ hx)) ?_)
      rw [map_sub, hφE, sub_self]
    have h4 := congrArg dualFourier h3
    rw [map_sub, dualFourier_signedDualHamiltonian_eq, map_smul, map_smul] at h4
    push_cast
    rw [sub_smul, add_smul, ← h4]
    abel
  set v : EuclideanSpace ℂ (Config fun _ : Fin 2 → ZMod L ↦ ℤ₂) := WithLp.toLp 2 (dualFourier x)
    with hv
  have hv0 : v ≠ 0 := fun h ↦ hx0 (dualFourier_injective (by
    rw [map_zero]; exact congrArg WithLp.ofLp h))
  have hvE : toEuclideanLin (isingEnergy torusSrc torusDst y b) v =
      ((E + S - dualConstant L κ b : ℝ) : ℂ) • v := WithLp.ofLp_injective 2 hxE
  have h3 := hgap.2 _ (Module.End.hasEigenvalue_of_hasEigenvector
    ⟨Module.End.mem_eigenspace_iff.2 hvE, hv0⟩)
  have h4 : ((E + S - dualConstant L κ b : ℝ) : ℂ) = groundLevel torusSrc torusDst y b := by
    refine h3.resolve_right fun h ↦ ?_
    have h5 := Complex.real_le_real.1 h
    linarith
  rw [h4] at hvE
  have h5 : v ∈ groundSpace (isingEnergy torusSrc torusDst y b)
      (groundLevel torusSrc torusDst y b) := mem_groundSpace_iff.2 hvE
  rw [hline] at h5
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 h5
  exact ⟨c, congrArg WithLp.ofLp hc.symm⟩

/-! ### The means -/

/-- The inner product of two images under the map from the dual model does not depend on the signs
`j`. -/
theorem stateInner_chargeMap (j : 𝒞) (x y : DualSpace (ZMod L × ZMod L)) :
    stateInner L (chargeMap j x) (chargeMap j y) =
      stateInner L (torusDualityMap 1 x) (torusDualityMap 1 y) :=
  stateInner_signOp j _ _

/-- The means of a state of the dual model that is a multiple of the ground state. -/
theorem sum_star_mul_eq_signedLoopMean {κ b : ℝ} (hb : 0 < b) (J : (Fin 2 → ZMod L) × Fin 2 → ℤˣ)
    (S : Finset (Fin 2 → ZMod L)) (Q : Finset ((Fin 2 → ZMod L) × Fin 2))
    {f : ((Fin 2 → ZMod L) → ℤ₂) → ℂ} {c : ℂ} (hc : f = c • WithLp.ofLp
      (groundVector torusSrc torusDst (fun e ↦ κ * sgnR (J e)) b)) :
    ∑ U, star (f U) * (((∏ e ∈ Q, sgnR (J e) : ℝ) : ℂ) •
      (Ising.loopMatrix torusSrc torusDst S Q *ᵥ f)) U =
        signedLoopMean torusSrc torusDst J κ b S Q * ∑ U, star (f U) * f U := by
  have h3 := groundMean_mul_sum hc hb (Ising.loopMatrix torusSrc torusDst S Q)
  simp only [starRingEnd_apply] at h3
  rw [signedLoopMean, mul_assoc, ← h3, mul_sum]
  refine sum_congr rfl fun U _ ↦ ?_
  rw [Pi.smul_apply, smul_eq_mul]
  ring

/-- **The mean in the lowest state of one class.** -/
theorem stateInner_localProduct_of_mem_chargeClass {κ b J E : ℝ} (hb : 0 < b) {j : 𝒞}
    {s : ZMod L × ZMod L → ℤˣ} {w : ℤˣ × ℤˣ} (h1 : ∀ v, linkCharacter j (starConfig v) = s v)
    (h2 : ∀ u, linkCharacter j (windingConfig u) = sectorSign w u)
    (hE : IsClassLowerBound L κ b J s w E) {φ : 𝓗} (hφ : φ ∈ chargeClass L s w)
    (hφE : twoFieldHamiltonian L κ b J (0 : ℝ) φ = (E : ℂ) • φ)
    {G F : Finset ((ZMod L × ZMod L) × Bool)} {S : Finset (ZMod L × ZMod L)}
    (hG : ∀ g : 𝒞, ∏ e ∈ G, g e = ∏ p ∈ S, plaquetteSign g p) :
    localProduct G F φ ∈ chargeClass L s w ∧ stateInner L φ (localProduct G F φ) =
      signedLoopMean torusSrc torusDst (dualSigns j) κ b (dualVertices S) (dualLinks F) *
        stateInner L φ φ := by
  obtain ⟨x, hx, hxφ, c, hc⟩ := exists_dual_eq_groundVector hb h1 h2 hE hφ hφE
  obtain ⟨y, hy, hyF⟩ := exists_localProduct_chargeMap (F := F) j hG x
  rw [hxφ] at hy
  refine ⟨hy ▸ chargeMap_mem h1 h2 y, ?_⟩
  obtain ⟨N, -, hN⟩ := exists_stateInner_eq L
  have h3 := hN 1 1 x y hx
  have h4 := hN 1 1 x x hx
  rw [ite_eq_left rfl] at h3 h4
  rw [hyF, sum_star_mul_eq_signedLoopMean hb _ _ _ hc] at h3
  rw [hy, ← hxφ, stateInner_chargeMap, stateInner_chargeMap, h3, h4]
  ring

/-- **Different classes are orthogonal.** -/
theorem stateInner_eq_zero_of_mem_chargeClass {s s' : ZMod L × ZMod L → ℤˣ} {w w' : ℤˣ × ℤˣ}
    (hw : w ≠ w') {φ φ' : 𝓗} (hφ : φ ∈ chargeClass L s w) (hφ' : φ' ∈ chargeClass L s' w') :
    stateInner L φ φ' = 0 := by
  have h1 : ∀ u, stateInner L φ φ' =
      ((sectorSign w u : ℤ) : ℂ) * ((sectorSign w' u : ℤ) : ℂ) * stateInner L φ φ' := fun u ↦ by
    have h2 : stateInner L (tHooftLoop L u φ) (tHooftLoop L u φ') = stateInner L φ φ' := by
      rw [stateInner_eq_sum, stateInner_eq_sum]
      have h3 : ∀ (φ : 𝓗) (g : 𝒞), linkFun (tHooftLoop L u φ) g =
          linkFun φ (g * windingConfig u) := fun φ g ↦ by
        have h5 := (configBasis (ZMod L × ZMod L)
          ((ZMod L × ZMod L) × Bool)).repr_apply_eq_of_apply_eq_basis (tHooftLoop L u)
          ((Equiv.refl _).prodCongr (Equiv.mulRight (windingConfig u)))
          (fun q ↦ flipOp_configBasis _ q) φ (fun _ ↦ (), g * windingConfig u)
        rw [linkFun, linkFun, ← h5]
        congr 2
        change g = g * windingConfig u * windingConfig u
        rw [mul_assoc, show windingConfig u * windingConfig (L := L) u = 1 from
          funext fun e ↦ Int.units_mul_self _, mul_one]
      simp only [h3]
      exact Equiv.sum_comp (Equiv.mulRight (windingConfig u))
        fun g : 𝒞 ↦ star (linkFun φ g) * linkFun φ' g
    rw [(mem_chargeClass.1 hφ).2, (mem_chargeClass.1 hφ').2] at h2
    simp only [map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, map_intCast] at h2
    linear_combination -h2
  have h3 : ∑ u : ℤˣ × ℤˣ, stateInner L φ φ' = 0 := by
    rw [sum_congr rfl fun u _ ↦ h1 u, ← sum_mul, sum_sectorSign_mul, ite_eq_right hw, zero_mul]
  rw [sum_const, card_univ, nsmul_eq_mul] at h3
  exact (mul_eq_zero.1 h3).resolve_left (Nat.cast_ne_zero.2 Fintype.card_ne_zero)

/-- **The mean in a lowest state with static charges** is a convex combination of four means in
Ising models with signs. -/
theorem IsLowestChargeEnergy.exists_weights {κ b J E : ℝ} (hb : 0 < b)
    {s : ZMod L × ZMod L → ℤˣ} (hs : ∏ v, s v = 1) (hE : IsLowestChargeEnergy L κ b J s E) {ψ : 𝓗}
    (hψ : ψ ∈ chargeSpace L s) (hψE : twoFieldHamiltonian L κ b J (0 : ℝ) ψ = (E : ℂ) • ψ) :
    ∃ (j : ℤˣ × ℤˣ → 𝒞) (p : ℤˣ × ℤˣ → ℝ), (∀ w v, linkCharacter (j w) (starConfig v) = s v) ∧
      (∀ w, 0 ≤ p w) ∧ ((∑ w, p w : ℝ) : ℂ) = stateInner L ψ ψ ∧
      ∀ (G F : Finset ((ZMod L × ZMod L) × Bool)) (S : Finset (ZMod L × ZMod L)),
        (∀ g : 𝒞, ∏ e ∈ G, g e = ∏ p ∈ S, plaquetteSign g p) →
          stateInner L ψ (localProduct G F ψ) = ∑ w, (p w : ℂ) *
            signedLoopMean torusSrc torusDst (dualSigns (j w)) κ b (dualVertices S)
              (dualLinks F) := by
  classical
  choose j hj1 hj2 using fun w ↦ exists_linkSigns hs w
  rw [← iSup_chargeClass, Submodule.mem_iSup_iff_exists_finsupp] at hψ
  obtain ⟨f, hf, rfl⟩ := hψ
  rw [Finsupp.sum_fintype _ _ fun _ ↦ rfl] at hψE ⊢
  have hort : ∀ (φ φ' : ℤˣ × ℤˣ → 𝓗), (∀ w, φ w ∈ chargeClass L s w) →
      (∀ w, φ' w ∈ chargeClass L s w) →
      stateInner L (∑ w, φ w) (∑ w, φ' w) = ∑ w, stateInner L (φ w) (φ' w) := fun φ φ' h h' ↦ by
    simp only [map_sum, LinearMap.sum_apply]
    refine sum_congr rfl fun w _ ↦ ?_
    exact sum_eq_single w (fun w' _ hw ↦ stateInner_eq_zero_of_mem_chargeClass hw (h w') (h' w))
      fun h ↦ (h (mem_univ _)).elim
  have hself : ∀ φ : 𝓗, stateInner L φ φ = ((∑ g, ‖linkFun φ g‖ ^ 2 : ℝ) : ℂ) := fun φ ↦ by
    rw [stateInner_eq_sum]
    simp only [← starRingEnd_apply, Complex.conj_mul']
    push_cast
    rfl
  -- every part is an eigenvector
  have hfE : ∀ w, twoFieldHamiltonian L κ b J (0 : ℝ) (f w) = (E : ℂ) • f w := fun w ↦ by
    set d : ℤˣ × ℤˣ → 𝓗 := fun w ↦
      twoFieldHamiltonian L κ b J (0 : ℝ) (f w) - (E : ℂ) • f w with hd
    have hdm : ∀ w, d w ∈ chargeClass L s w := fun w ↦ by
      obtain ⟨x, -, hx⟩ := exists_chargeMap_eq (hj1 w) (hj2 w) (hf w)
      refine Submodule.sub_mem _ ?_ (Submodule.smul_mem _ _ (hf w))
      rw [← hx, twoFieldHamiltonian_chargeMap (hj1 w) (hj2 w)]
      exact chargeMap_mem (hj1 w) (hj2 w) _
    have h1 : ∑ w, d w = 0 := by
      rw [hd, sum_sub_distrib, ← map_sum, ← smul_sum, hψE, sub_self]
    have h2 := hort d d hdm hdm
    rw [h1, map_zero] at h2
    simp only [hself] at h2
    have h3 : ∑ w, ∑ g, ‖linkFun (d w) g‖ ^ 2 = 0 := by exact_mod_cast h2.symm
    have h4 := (sum_eq_zero_iff_of_nonneg fun w _ ↦ sum_nonneg fun g _ ↦ sq_nonneg _).1 h3 w
      (mem_univ _)
    have h5 : d w = 0 := linkFun_injective (funext fun g ↦ by
      have h6 := (sum_eq_zero_iff_of_nonneg fun g _ ↦ sq_nonneg _).1 h4 g (mem_univ _)
      rw [norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h6)]
      exact (congrFun (map_zero linkFunHom) g).symm)
    exact sub_eq_zero.1 h5
  refine ⟨j, fun w ↦ ∑ g, ‖linkFun (f w) g‖ ^ 2, hj1, fun w ↦ sum_nonneg fun g _ ↦ sq_nonneg _,
    ?_, fun G F S hG ↦ ?_⟩
  · rw [hort _ _ hf hf]
    push_cast [hself]
    rfl
  · have h1 := fun w ↦ stateInner_localProduct_of_mem_chargeClass (F := F) hb (hj1 w) (hj2 w)
      (hE.isClassLowerBound w) (hf w) (hfE w) hG
    rw [map_sum (localProduct G F), hort _ _ hf fun w ↦ (h1 w).1]
    refine sum_congr rfl fun w _ ↦ ?_
    rw [(h1 w).2, hself, mul_comm]

end LGT.Z2
