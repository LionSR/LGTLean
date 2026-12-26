/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.Screening
import LGTLean.Models.YangMills.StaticQuarks
import LGTLean.Reduction.ExternalCharge

/-!
# Trial states with a static quark and a static antiquark

A gauge-invariant state with a static quark at `x` and a static antiquark at `y ≠ x`, in the
presence of dynamical matter, is a family `Φ_{ij}` of states without the static charges that
transforms with `D(g_x⁻¹)ᵀ ⊗ D(g_y)`, in the sense of `LGT.GaugeSystem.IsCovariant`: the state

`Σ_{ij} |i⟩_x |j⟩_y Φ_{ij}`

is gauge invariant (`LGT.YangMills.pairTrial_mem_physical`). Its norm squared is `Σ_{ij} ‖Φ_{ij}‖²`
and its energy `Σ_{ij} ⟨Φ_{ij}, H Φ_{ij}⟩`, so that

`E(x, y) Σ_{ij} ‖Φ_{ij}‖² ≤ Σ_{ij} ⟨Φ_{ij}, H Φ_{ij}⟩`

(`LGT.YangMills.minMaxValue_pair_mul_le`). Examples of such families are `W(p)_{ij} Ψ` for a
gauge-invariant `Ψ` and a path `p` from `x` to `y`, and the products of a hole and a fermion joined
to the static charges by strings, see `LGTLean/Models/YangMills/StringBreaking.lean`.
-/

open Finset ManyBody Matrix MeasureTheory
open scoped TensorProduct Kronecker

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance high] LinearOrder.toDecidableEq

namespace LGT

namespace GaugeSystem

section Insert

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {V E : Type*} [LinearOrder V] [DecidableEq E] {Λ : Lattice V E}
  {ML : E → Type*} {MM W : V → Type*} [∀ e, AddCommGroup (ML e)] [∀ e, Module ℂ (ML e)]
  [∀ v, AddCommGroup (MM v)] [∀ v, Module ℂ (MM v)] [∀ v, AddCommGroup (W v)]
  [∀ v, Module ℂ (W v)] {link : ∀ e, GaugeLink D (Module.End ℂ (ML e))}
  {matter : ∀ v, Matter D (Module.End ℂ (MM v))} {R : ∀ v, G →* Module.End ℂ (W v)}
  {P H : Type*}

variable (ML MM) in
/-- The insertion of a state of the static charges. -/
def insertStatic : (⨂[ℂ] v, W v) →ₗ[ℂ] (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] e, ML e) →ₗ[ℂ]
    (⨂[ℂ] v, (MM v ⊗[ℂ] W v)) ⊗[ℂ] (⨂[ℂ] e, ML e) :=
  LinearMap.rTensorHom _ ∘ₗ
    (PiTensorProduct.map₂ fun v ↦ TensorProduct.mk ℂ (MM v) (W v)).flip

theorem insertStatic_tprod (u : ∀ v, W v) : insertStatic ML MM (PiTensorProduct.tprod ℂ u) =
    siteMap ML fun v ↦ (TensorProduct.mk ℂ (MM v) (W v)).flip (u v) :=
  ext_tprod fun m l ↦ by
    rw [siteMap_tprod]
    change (PiTensorProduct.map₂ (fun v ↦ TensorProduct.mk ℂ (MM v) (W v))
      (PiTensorProduct.tprod ℂ m) (PiTensorProduct.tprod ℂ u)) ⊗ₜ[ℂ] PiTensorProduct.tprod ℂ l = _
    rw [PiTensorProduct.map₂_tprod_tprod]
    rfl

variable [Fintype V] {τ : ∀ v, Module.End ℂ (MM v)}

/-- The terms of the Hamiltonian commute with the insertion of static charges. -/
theorem fermionicTerm_comp_insertStatic (K : (tensor Λ link matter).KogutSusskind P H)
    (hτ : ∀ v, (matter v).IsJWString (τ v)) (u : ∀ v, W v) (t : E ⊕ V ⊕ P ⊕ H) :
    (K.withStatic R).fermionicTerm (fun v ↦ (τ v).rTensor (W v)) t ∘ₗ
        insertStatic ML MM (PiTensorProduct.tprod ℂ u) =
      insertStatic ML MM (PiTensorProduct.tprod ℂ u) ∘ₗ K.fermionicTerm τ t := by
  have hs : ∀ v (A : Module.End ℂ (MM v)),
      A.rTensor (W v) ∘ₗ (TensorProduct.mk ℂ (MM v) (W v)).flip (u v) =
        (TensorProduct.mk ℂ (MM v) (W v)).flip (u v) ∘ₗ A := fun v A ↦ rfl
  rw [insertStatic_tprod]
  rcases t with e | v | p | h
  · exact linkEmb_comp_siteMap Λ link _ _ _ e _
  · have h1 := matterEmb_comp_siteMap Λ link matter (fun v ↦ (matter v).withStatic (R v))
      (c := 1) (s := fun v ↦ (TensorProduct.mk ℂ (MM v) (W v)).flip (u v)) (A := K.mass v)
      (A' := (K.mass v).rTensor (W v)) (v := v) (by rw [one_smul]; exact hs _ _)
    rwa [one_smul] at h1
  · change (K.plaquetteCoupling p • _) ∘ₗ _ = _ ∘ₗ (K.plaquetteCoupling p • _)
    rw [LinearMap.smul_comp, LinearMap.comp_smul]
    exact congrArg _ (wilsonLoop_comp_siteMap Λ link _ _ _ _)
  · change (K.hopCoupling h • _) ∘ₗ _ = _ ∘ₗ (K.hopCoupling h • _)
    rw [LinearMap.smul_comp, LinearMap.comp_smul]
    have h1 := fermionHopping_comp_dressedSiteMap Λ link
      (matter := matter) (matter' := fun v ↦ (matter v).withStatic (R v))
      (τ := τ) (τ' := fun v ↦ (τ v).rTensor (W v)) (σ := fun _ ↦ 1)
      (s := fun v ↦ (TensorProduct.mk ℂ (MM v) (W v)).flip (u v))
      (fun v ↦ by
        rw [hs]
        simp [signScalar]) (x := (K.hop h).1) (y := (K.hop h).2.1) rfl rfl
      ((hτ _).anticomm_ψdag) ((hτ _).anticomm_ψ) (fun a ↦ hs _ _)
      (fun a ↦ hs _ _) (K.hop h).2.2
    have h2 : dressedSite τ (fun _ ↦ 1) (fun v ↦ (TensorProduct.mk ℂ (MM v) (W v)).flip (u v)) =
        fun v ↦ (TensorProduct.mk ℂ (MM v) (W v)).flip (u v) := funext fun v ↦ by
      rw [dressedSite, Finset.prod_const_one]
      exact LinearMap.comp_id _
    rw [h2] at h1
    exact congrArg _ h1

/-- The Hamiltonian commutes with the insertion of static charges. -/
theorem fermionicHamiltonian_insertStatic [Fintype E] [Fintype P] [Fintype H]
    (K : (tensor Λ link matter).KogutSusskind P H) (hτ : ∀ v, (matter v).IsJWString (τ v))
    (u : ∀ v, W v) (Ψ : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] e, ML e)) :
    (K.withStatic R).fermionicHamiltonian (fun v ↦ (τ v).rTensor (W v))
        (insertStatic ML MM (PiTensorProduct.tprod ℂ u) Ψ) =
      insertStatic ML MM (PiTensorProduct.tprod ℂ u) (K.fermionicHamiltonian τ Ψ) := by
  rw [KogutSusskind.fermionicHamiltonian, KogutSusskind.fermionicHamiltonian,
    LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
  exact Finset.sum_congr rfl fun t _ ↦
    LinearMap.congr_fun (fermionicTerm_comp_insertStatic K hτ u t) Ψ

/-- The gauge transformations act on the static charges and on the state. -/
theorem gauge_insertStatic [Fintype E] (g : V → G) (u : ∀ v, W v)
    (Ψ : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] e, ML e)) :
    ((tensor Λ link fun v ↦ (matter v).withStatic (R v)).gauge g : Module.End ℂ _)
        (insertStatic ML MM (PiTensorProduct.tprod ℂ u) Ψ) =
      insertStatic ML MM (PiTensorProduct.tprod ℂ fun v ↦ R v (g v) (u v))
        (((tensor Λ link matter).gauge g : Module.End ℂ _) Ψ) := by
  have h : ((tensor Λ link fun v ↦ (matter v).withStatic (R v)).gauge g : Module.End ℂ _) ∘ₗ
      insertStatic ML MM (PiTensorProduct.tprod ℂ u) =
        insertStatic ML MM (PiTensorProduct.tprod ℂ fun v ↦ R v (g v) (u v)) ∘ₗ
          ((tensor Λ link matter).gauge g : Module.End ℂ _) := by
    rw [insertStatic_tprod, insertStatic_tprod]
    refine ext_tprod fun m l ↦ ?_
    simp only [LinearMap.comp_apply, siteMap_tprod, tensor_gauge_tprod]
    rfl
  exact LinearMap.congr_fun h Ψ

end Insert

end GaugeSystem

namespace YangMills

open RepFunctions GaugeSystem StaticColour

section Pair

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {V E : Type*} [LinearOrder V] [Fintype V] [DecidableEq E] [Fintype E] {MM : V → Type*}
  [∀ v, AddCommGroup (MM v)] [∀ v, Module ℂ (MM v)] {κM : V → Type*} {Λ : Lattice V E}
  {matter : ∀ v, Matter D (Module.End ℂ (MM v))} {x y : V}

omit [DecidableEq n] in
private theorem sum_sum_comm {M : Type*} [AddCommMonoid M] (f : n → n → n → n → M) :
    ∑ i, ∑ j, ∑ a, ∑ b, f i j a b = ∑ a, ∑ b, ∑ i, ∑ j, f i j a b := by
  rw [← Fintype.sum_prod_type' (f := fun i j ↦ ∑ a, ∑ b, f i j a b), Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ ↦ Fintype.sum_prod_type _

variable (D) in
/-- The representation of a static quark at `x` and a static antiquark at `y`. -/
abbrev pairRep (x y v : V) : G →* Module.End ℂ ((pairColour x y v).Index n → ℂ) :=
  Matter.matrixHom ((pairColour x y v).hom D)

/-- **The state of a quark at `x`, an antiquark at `y` and the dynamical matter** given by a family
of states of the latter: `Σ_{ij} |i⟩_x |j⟩_y Φ_{ij}`. -/
def pairTrial (x y : V) (Φ : n × n → (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) :
    (⨂[ℂ] v, (MM v ⊗[ℂ] ((pairColour x y v).Index n → ℂ))) ⊗[ℂ] (⨂[ℂ] _ : E, Space D) :=
  ∑ q, insertStatic (fun _ ↦ Space D) MM (pairVec x y (Pi.single q.1 1) (Pi.single q.2 1)) (Φ q)

/-- The action of a gauge transformation on an inserted pair. -/
theorem gauge_insertStatic_pairVec (hxy : x ≠ y) (g : V → G) (i j : n)
    (u : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) :
    ((system Λ fun v ↦ (matter v).withStatic (pairRep D x y v)).gauge g).val
      (insertStatic (fun _ : E ↦ Space D) MM (pairVec x y (Pi.single i 1) (Pi.single j 1)) u) =
        ∑ a, ∑ b, (D (g x) a i * D (g y)⁻¹ j b) • insertStatic (fun _ : E ↦ Space D) MM
          (pairVec x y (Pi.single a 1) (Pi.single b 1)) (((system Λ matter).gauge g).val u) := by
  have h2 : (PiTensorProduct.tprod ℂ fun v ↦ pairRep D x y v (g v)
        (vec (Pi.single i 1) (Pi.single j 1) (pairColour x y v))) =
      pairVec x y (D (g x) *ᵥ Pi.single i 1) ((D (g y)⁻¹)ᵀ *ᵥ Pi.single j 1) := by
    rw [pairVec]
    congr 1
    funext v
    refine (hom_mulVec_vec D (g v) _ _ (pairColour x y v)).trans ?_
    by_cases hvx : v = x
    · subst hvx
      rw [pairColour_left]
      rfl
    · by_cases hvy : v = y
      · subst hvy
        rw [pairColour_right hxy]
        rfl
      · rw [pairColour_of_ne hvx hvy]
        rfl
  refine (gauge_insertStatic (Λ := Λ) (link := fun _ ↦ gaugeLink D) (matter := matter)
    (R := pairRep D x y) g _ u).trans ?_
  rw [h2, pairVec_eq_sum hxy]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  refine congrArg₂ (· • ·) ?_ rfl
  rw [Matrix.mulVec_single_one, Matrix.mulVec_single_one]
  rfl

/-- **Covariant families give gauge-invariant states.** -/
theorem pairTrial_mem_physical (hxy : x ≠ y)
    {Φ : n × n → (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)}
    (hΦ : (system Λ matter).IsCovariant (fun g ↦ (D (g x)⁻¹)ᵀ ⊗ₖ D (g y)) Φ) :
    pairTrial x y Φ ∈ (system Λ fun v ↦ (matter v).withStatic (pairRep D x y v)).physical := by
  refine (GaugeSystem.mem_physical_iff _ _).2 fun g ↦ ?_
  set F : n → n → _ := fun a b ↦ insertStatic (W := fun v ↦ (pairColour x y v).Index n → ℂ)
    (fun _ : E ↦ Space D) MM (pairVec x y (Pi.single a 1) (Pi.single b 1)) with hF
  have h1 : ∀ i j u, ((system Λ fun v ↦ (matter v).withStatic (pairRep D x y v)).gauge g).val
      (F i j u) = ∑ a, ∑ b, (D (g x) a i * D (g y)⁻¹ j b) •
        F a b (((system Λ matter).gauge g).val u) := fun i j u ↦ by
    exact gauge_insertStatic_pairVec hxy g i j u
  have h3 : ∀ a c, ∑ i, D (g x) a i * D (g x)⁻¹ i c = if a = c then 1 else 0 := fun a c ↦ by
    rw [← Matrix.mul_apply, ← map_mul, mul_inv_cancel, map_one, Matrix.one_apply]
  have h4 : ∀ b d, ∑ j, D (g y) d j * D (g y)⁻¹ j b = if d = b then 1 else 0 := fun b d ↦ by
    rw [← Matrix.mul_apply, ← map_mul, mul_inv_cancel, map_one, Matrix.one_apply]
  have h5 : ∀ i j, ((system Λ fun v ↦ (matter v).withStatic (pairRep D x y v)).gauge g).val
      (F i j (Φ (i, j))) =
      ∑ a, ∑ b, ∑ c, ∑ d, ((D (g x) a i * D (g x)⁻¹ i c) * (D (g y) d j * D (g y)⁻¹ j b)) •
        F a b (Φ (c, d)) := fun i j ↦ by
    have h6 : ((system Λ matter).gauge g).val (Φ (i, j)) = _ := hΦ g (i, j)
    rw [h1, h6]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Fintype.sum_prod_type]
    simp only [map_sum, map_smul, Finset.smul_sum, smul_smul]
    refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
    congr 1
    rw [Matrix.kroneckerMap_apply, Matrix.transpose_apply]
    ring
  have h7 : pairTrial x y Φ = ∑ i, ∑ j, F i j (Φ (i, j)) := Fintype.sum_prod_type _
  rw [h7]
  simp only [map_sum, h5]
  calc _ = ∑ a, ∑ b, ∑ c, ∑ d, ((∑ i, D (g x) a i * D (g x)⁻¹ i c) *
        ∑ j, D (g y) d j * D (g y)⁻¹ j b) • F a b (Φ (c, d)) := by
        simp only [Finset.sum_mul_sum, Finset.sum_smul]
        rw [sum_sum_comm]
        exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ sum_sum_comm _
    _ = _ := by simp [h3, h4, ite_smul]

variable {bM : ∀ v, Module.Basis (κM v) ℂ (MM v)} {κ : Type*} {b : Module.Basis κ ℂ (Space D)}

omit [Fintype E] in
/-- The insertions of the colours are orthonormal. -/
theorem basisInner_insertStatic_pairVec [Finite E] (hxy : x ≠ y) (i j i' j' : n)
    (Ψ Ψ' : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) :
    basisInner (productBasis (fun v ↦ (bM v).tensorProduct
        (Pi.basisFun ℂ ((pairColour x y v).Index n))) fun _ : E ↦ b)
      (insertStatic (fun _ ↦ Space D) MM (pairVec x y (Pi.single i 1) (Pi.single j 1)) Ψ)
      (insertStatic (fun _ ↦ Space D) MM (pairVec x y (Pi.single i' 1) (Pi.single j' 1)) Ψ') =
      if i = i' ∧ j = j' then basisInner (productBasis bM fun _ : E ↦ b) Ψ Ψ' else 0 := by
  have : Fintype E := Fintype.ofFinite E
  set c : ℂ := if i = i' ∧ j = j' then 1 else 0 with hc
  have h : ((basisInner (productBasis (fun v ↦ (bM v).tensorProduct
      (Pi.basisFun ℂ ((pairColour x y v).Index n))) fun _ : E ↦ b)).comp
        (insertStatic (fun _ ↦ Space D) MM (pairVec x y (Pi.single i 1) (Pi.single j 1)))).compl₂
      (insertStatic (fun _ ↦ Space D) MM (pairVec x y (Pi.single i' 1) (Pi.single j' 1))) =
        c • basisInner (productBasis bM fun _ : E ↦ b) := by
    refine LinearMap.ext_basis (productBasis bM fun _ ↦ b) (productBasis bM fun _ ↦ b) fun p q ↦ ?_
    rw [pairVec, pairVec, insertStatic_tprod, insertStatic_tprod]
    simp only [LinearMap.compl₂_apply, LinearMap.comp_apply, LinearMap.smul_apply,
      productBasis_apply, siteMap_tprod]
    simp only [LinearMap.flip_apply, TensorProduct.mk_apply, productBasis,
      basisInner_tensorProduct_tmul, basisInner_piTensorProduct_tprod]
    rw [Finset.prod_mul_distrib, smul_eq_mul, ← mul_assoc]
    refine congrArg (· * _) ?_
    rw [mul_comm c]
    refine congrArg (_ * ·) ?_
    rw [hc, ← sum_prod_star_vec_mul_vec hxy]
    simp only [star_prod, ← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum fun v k ↦ star (vec (Pi.single i 1) (Pi.single j 1)
      (pairColour x y v) k) * vec (Pi.single i' 1) (Pi.single j' 1) (pairColour x y v) k]
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    rw [basisInner_eq_sum _ (Finset.subset_univ _)]
    simp [Pi.basisFun_repr]
  have h1 := LinearMap.congr_fun (LinearMap.congr_fun h Ψ) Ψ'
  refine h1.trans ?_
  rw [LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, hc, ite_mul, one_mul, zero_mul]

omit [Fintype E] in
/-- The scalar product of two trial states is the sum over the colours. -/
theorem basisInner_pairTrial [Finite E] (hxy : x ≠ y)
    (Φ Φ' : n × n → (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) :
    basisInner (productBasis (fun v ↦ (bM v).tensorProduct
        (Pi.basisFun ℂ ((pairColour x y v).Index n))) fun _ : E ↦ b)
      (pairTrial x y Φ) (pairTrial x y Φ') =
      ∑ q, basisInner (productBasis bM fun _ : E ↦ b) (Φ q) (Φ' q) := by
  rw [pairTrial, pairTrial, map_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [map_sum, LinearMap.sum_apply, Finset.sum_eq_single q]
  · rw [basisInner_insertStatic_pairVec hxy, ite_eq_left ⟨rfl, rfl⟩]
  · intro q' _ hq
    rw [basisInner_insertStatic_pairVec hxy, ite_eq_right fun h ↦ hq (Prod.ext h.1 h.2)]
  · exact fun h ↦ absurd (Finset.mem_univ q) h

/-- The Hamiltonian acts on the members of the family. -/
theorem fermionicHamiltonian_pairTrial {P H : Type*} [Fintype P] [Fintype H]
    {τ : ∀ v, Module.End ℂ (MM v)} (K : (system Λ matter).KogutSusskind P H)
    (hτ : ∀ v, (matter v).IsJWString (τ v))
    (Φ : n × n → (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) :
    (K.withStatic (pairRep D x y)).fermionicHamiltonian (fun v ↦ (τ v).rTensor _)
      (pairTrial x y Φ) = pairTrial x y fun q ↦ K.fermionicHamiltonian τ (Φ q) := by
  rw [pairTrial, pairTrial, map_sum]
  exact Finset.sum_congr rfl fun q _ ↦ fermionicHamiltonian_insertStatic K hτ _ _

end Pair

end YangMills

end LGT

end
