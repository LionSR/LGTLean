/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.FluxCondition
import LGTLean.Models.YangMills.SignStates
import LGTLean.Reduction.InvolutionFamily

/-!
# The flux of the auxiliary field without the strings of the fermions

In the theory of `G × ℤ₂` with fermions the condition that the auxiliary field has no flux is
`Z(p) = 1` for the plaquettes `p`, with `Z(p)` the product of the operators `Z` of the qubits of the
links (`LGT.YangMills.MatterSites.signProduct`). The sign `W` that removes the Jordan–Wigner strings
of the fermions maps it to `W Z(p) W` (`LGT.YangMills.MatterSites.dressedFlux`). This operator is

* **a product of unitary operators of single links near `p`** that change only the qubits
  (`LGT.YangMills.MatterSites.hasUnitaryFactors_dressedFlux`), and an involution;
* gauge invariant (`LGT.YangMills.MatterSites.commute_dressedFlux_gauge`), and commutes with the
  dressed fluxes of the other plaquettes, although the factors at a common link need not commute;
* commutes with the Wilson loops and the hopping terms, dressed in the same way
  (`LGT.YangMills.MatterSites.commute_dressedFlux`).
-/

open ManyBody LGT.FluxTail LGT.LocalCutoff
open scoped TensorProduct lp InnerProductSpace

noncomputable section

namespace LGT

namespace YangMills

namespace MatterSites

open RepFunctions GaugeSystem

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {κ m : Type*} {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm] {V E : Type*} [LinearOrder V]
  [DecidableEq E] [Fintype V] [Fintype E] {h : HasSign D} {b : Module.Basis κ ℂ (Space D)}
  {bm : Module.Basis m ℂ Mm} {Λ : Lattice V E}
  {matter' : V → Matter (z2Rep D) (Module.End ℂ Mm)} {τ : V → Module.End ℂ Mm} {σ : V → ℂ}

local notation "𝐒'" => siteSystem (signBasis h b) bm Λ matter'

local notation "𝐙" => Algebra.lmul ℂ (Space (z2Rep D)) (signFun h)

/-- The operators `Z` of the qubits are sign variables of the links. -/
theorem isSignVariable_signFun :
    (𝐒').IsSignVariable (z2Char.comp (MonoidHom.snd G ℤˣ)) fun _ ↦ 𝐙 where
  inv_eq x := by
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, MonoidHom.coe_snd, Prod.snd_inv,
      Int.units_inv_eq_self]
  left e x := by
    refine conjAlgEquiv_eq_of_mul_eq (LinearMap.ext fun f ↦ RepFunctions.ext fun y ↦ ?_)
    change (signFun h * f).val (x⁻¹ * y) =
      ((x.2 : ℤ) : ℂ) * (signFun h * leftHom (z2Rep D) x f).val y
    rw [RepFunctions.mul_apply, RepFunctions.mul_apply, signFun_apply, signFun_apply,
      ← mul_assoc]
    congr 1
    rw [Prod.snd_mul, Prod.snd_inv, Units.val_mul, Int.cast_mul, sign_inv]
  right e x := by
    refine conjAlgEquiv_eq_of_mul_eq (LinearMap.ext fun f ↦ RepFunctions.ext fun y ↦ ?_)
    change (signFun h * f).val (y * x) =
      ((x.2 : ℤ) : ℂ) * (signFun h * rightHom (z2Rep D) x f).val y
    rw [RepFunctions.mul_apply, RepFunctions.mul_apply, signFun_apply, signFun_apply,
      ← mul_assoc]
    congr 1
    rw [Prod.snd_mul, Units.val_mul, Int.cast_mul, mul_comm]

theorem signFlux_eq_signProduct {x : V} (p : Λ.Path x x) :
    signFlux (isSignVariable_signFun (h := h) (b := b) (bm := bm) (Λ := Λ) (matter' := matter')) p =
      signProduct h b bm p :=
  signFlux_eq _ p

omit [DecidableEq E] [Fintype V] [Fintype E] [LinearOrder V] in
theorem mem_links_of_mem_steps [DecidableEq E] {x y : V} (p : Λ.Path x y) {s : E × Bool}
    (hs : s ∈ p.steps) : s.1 ∈ p.links := by
  induction p with
  | nil v => exact absurd hs List.not_mem_nil
  | forward e p ih =>
    rcases List.mem_cons.1 hs with rfl | hs
    exacts [Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (ih hs)]
  | backward e p ih =>
    rcases List.mem_cons.1 hs with rfl | hs
    exacts [Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (ih hs)]

variable (h b bm matter') in
/-- **The dressed flux** `W Z(p) W`. -/
def dressedFlux {x : V} (p : Λ.Path x x) : Module.End ℂ ((E ⊕ V → (κ × Bool) × m) →₀ ℂ) :=
  (𝐒').interlacingSign (1, -1) * signProduct h b bm p * (𝐒').interlacingSign (1, -1)

omit [Fintype V] [Fintype E] in
theorem commute_signProduct {x y x' y' : V} (p : Λ.Path x y) (p' : Λ.Path x' y') :
    Commute (signProduct h b bm p) (signProduct h b bm p') := by
  have h1 : ∀ e e' : E, Commute (linkAlg V (signBasis h b) bm e 𝐙)
      (linkAlg V (signBasis h b) bm e' 𝐙) := fun e e' ↦ by
    by_cases he : e = e'
    · rw [he]
    · exact commute_linkAlg _ _ he _ _
  refine Commute.list_prod_left _ _ fun X hX ↦ Commute.list_prod_right _ _ fun X' hX' ↦ ?_
  obtain ⟨s, -, rfl⟩ := List.mem_map.1 hX
  obtain ⟨s', -, rfl⟩ := List.mem_map.1 hX'
  exact h1 _ _

section Fermions

variable (hF : IsFermionic bm matter' τ (1, -1) σ)

include hF

theorem interlacingSign_mul_self :
    (𝐒').interlacingSign (1, -1) * (𝐒').interlacingSign (1, -1) = 1 :=
  (hF.isParityElement (b := signBasis h b) (Λ := Λ)).interlacingSign_mul_self

theorem dressedFlux_mul_self {x : V} (p : Λ.Path x x) :
    dressedFlux h b bm matter' p * dressedFlux h b bm matter' p = 1 := by
  have h1 := interlacingSign_mul_self (h := h) (b := b) (Λ := Λ) hF
  have h2 := (signProduct_involution (h := h) (b := b) (bm := bm) p).2
  rw [dressedFlux]
  set W := (𝐒').interlacingSign (1, -1)
  set Z := signProduct h b bm p
  calc W * Z * W * (W * Z * W) = W * (Z * (W * W) * Z) * W := by simp only [mul_assoc]
    _ = 1 := by rw [h1, mul_one, h2, mul_one, h1]

theorem dressedFlux_mul_interlacingSign {x : V} (p : Λ.Path x x) :
    dressedFlux h b bm matter' p * (𝐒').interlacingSign (1, -1) =
      (𝐒').interlacingSign (1, -1) * signProduct h b bm p := by
  rw [dressedFlux, mul_assoc, interlacingSign_mul_self hF, mul_one]

theorem commute_dressedFlux_dressedFlux {x x' : V} (p : Λ.Path x x) (p' : Λ.Path x' x') :
    Commute (dressedFlux h b bm matter' p) (dressedFlux h b bm matter' p') := by
  have h1 := interlacingSign_mul_self (h := h) (b := b) (Λ := Λ) hF
  have h2 := commute_signProduct (h := h) (b := b) (bm := bm) p p'
  rw [dressedFlux, dressedFlux]
  set W := (𝐒').interlacingSign (1, -1)
  set Z := signProduct h b bm p
  set Z' := signProduct h b bm p'
  have h3 : ∀ A A', W * A * W * (W * A' * W) = W * (A * A') * W := fun A A' ↦ by
    calc W * A * W * (W * A' * W) = W * (A * (W * W) * A') * W := by simp only [mul_assoc]
      _ = _ := by rw [h1, mul_one]
  change _ * _ = _ * _
  rw [h3, h3, h2.eq]

omit hF in
theorem commute_signProduct_gauge (g : V → G × ℤˣ) {x : V} (p : Λ.Path x x) :
    Commute (signProduct h b bm p) ((𝐒').gauge g).val := by
  have h1 := conj_gauge_signFlux (isSignVariable_signFun (h := h) (b := b) (bm := bm) (Λ := Λ)
    (matter' := matter')) g p
  rw [signFlux_eq_signProduct, conjAlgEquiv_apply, Units.mul_inv_eq_iff_eq_mul] at h1
  exact h1.symm

theorem commute_dressedFlux_gauge (g : V → G × ℤˣ) {x : V} (p : Λ.Path x x) :
    Commute (dressedFlux h b bm matter' p) ((𝐒').gauge g).val := by
  have h1 := (hF.isParityElement (b := signBasis h b) (Λ := Λ)).commute_interlacingSign_gauge g
  exact ((h1.mul_left (commute_signProduct_gauge g p)).mul_left h1)

/-- **The dressed flux commutes with the dressed operators** `W F W 𝒢` if the flux commutes with
`F`. -/
theorem commute_dressedFlux {x : V} (p : Λ.Path x x)
    {F : Module.End ℂ ((E ⊕ V → (κ × Bool) × m) →₀ ℂ)} (hp : Commute (signProduct h b bm p) F)
    (g : V → G × ℤˣ) :
    Commute (dressedFlux h b bm matter' p) ((𝐒').interlacingSign (1, -1) * F *
      (𝐒').interlacingSign (1, -1) * ((𝐒').gauge g).val) := by
  refine Commute.mul_right ?_ (commute_dressedFlux_gauge hF g p)
  have h1 := interlacingSign_mul_self (h := h) (b := b) (Λ := Λ) hF
  rw [dressedFlux]
  set W := (𝐒').interlacingSign (1, -1)
  set Z := signProduct h b bm p
  have h3 : ∀ A A', W * A * W * (W * A' * W) = W * (A * A') * W := fun A A' ↦ by
    calc W * A * W * (W * A' * W) = W * (A * (W * W) * A') * W := by simp only [mul_assoc]
      _ = _ := by rw [h1, mul_one]
  change _ * _ = _ * _
  rw [h3, h3, hp.eq]

/-- **The dressed flux is a product of unitary operators of single links** that touch the path. They
do not change the state `k` of the gauge field of `G`. -/
theorem hasUnitaryFactors_dressedFlux {x : V} (p : Λ.Path x x) (hp : p.links.Nonempty) :
    HasUnitaryFactors ((signBasis h b).tensorProduct bm) (fun y ↦ y.1.1)
      ((Λ.touching p.links).map Function.Embedding.inl) (dressedFlux h b bm matter' p) := by
  classical
  set S := (Λ.touching p.links).map (Function.Embedding.inl (β := V)) with hS
  have hkeep : ∀ {A : Module.End ℂ (Space (z2Rep D))},
      (∀ k l : κ × Bool, (signBasis h b).repr (A (signBasis h b l)) k ≠ 0 → k.1 = l.1) →
      ∀ y y' : (κ × Bool) × m, ((signBasis h b).tensorProduct bm).repr
        (A.rTensor Mm ((signBasis h b).tensorProduct bm y')) y ≠ 0 → y.1.1 = y'.1.1 :=
    fun hA y y' h0 ↦ by
      rw [Module.Basis.tensorProduct_apply, LinearMap.rTensor_tmul,
        Module.Basis.tensorProduct_repr_tmul_apply] at h0
      refine hA _ _ fun h1 ↦ h0 ?_
      rw [h1]
      simp
  have hlink : ∀ {A : Module.End ℂ (Space (z2Rep D))} (e : E), e ∈ Λ.touching p.links →
      IsAdjoint (signBasis h b) A A → A * A = 1 →
      (∀ k l : κ × Bool, (signBasis h b).repr (A (signBasis h b l)) k ≠ 0 → k.1 = l.1) →
      HasUnitaryFactors ((signBasis h b).tensorProduct bm) (fun y ↦ y.1.1) S
        (linkAlg V (signBasis h b) bm e A) := fun {A} e he hA hA2 hA3 ↦ by
    rw [linkAlg_eq_siteAction]
    refine HasUnitaryFactors.siteAction (Finset.mem_map_of_mem _ he)
      (.of_involution (hA.rTensor bm) ?_) (hkeep hA3)
    rw [← LinearMap.rTensor_mul, hA2]
    exact LinearMap.rTensor_id _ _
  obtain ⟨ε, hε, h1⟩ := exists_interlacingSign_mul_signFlux
    (isSignVariable_signFun (h := h) (b := b) (bm := bm) (Λ := Λ) (matter' := matter'))
    (hF.isParityElement (b := signBasis h b) (Λ := Λ)) (by
      ext i j
      simp [Matrix.neg_apply]) p
  rw [signFlux_eq_signProduct] at h1
  rw [dressedFlux, h1]
  refine HasUnitaryFactors.smul_sign (.mul ?_ ?_) ?_ hε
  · refine HasUnitaryFactors.list_prod fun X hX ↦ ?_
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hX
    refine hlink s.1 (Lattice.subset_touching _ (mem_links_of_mem_steps p hs))
      isAdjoint_lmul_signFun lmul_signFun_mul_self fun ⟨k, η⟩ ⟨l, η'⟩ h0 ↦ ?_
    rw [(isSignCover_signFun h).repr] at h0
    exact repr_one_ne_zero (ite_ne_right_iff.1 h0).2
  · rw [centralParityOn, involutionProd]
    refine HasUnitaryFactors.noncommProd _ _ _ fun e he ↦ ?_
    refine hlink (A := leftHom (z2Rep D) (1, -1)) e (Lattice.mem_touching.2
      (Lattice.Path.exists_touches_of_mem_interlaced p he))
      (isAdjoint_leftHom_neg_one h b) ?_ fun ⟨k, η⟩ ⟨l, η'⟩ h0 ↦ ?_
    · rw [← map_mul, one_neg_one_mul_self, map_one]
    · rw [leftHom_signBasis, map_smul, Finsupp.smul_apply, Module.Basis.repr_self,
        Finsupp.single_apply] at h0
      exact (Prod.mk.inj (ite_ne_right_iff.1 (right_ne_zero_of_smul h0)).1).1.symm
  · obtain ⟨e, he⟩ := hp
    exact ⟨_, Finset.mem_map_of_mem _ (Lattice.subset_touching _ he)⟩

section Bounded

variable (hl : ∀ g, IsAdjoint b (leftHom D g) (leftHom D g⁻¹))

include hl

local notation "𝐁" => configBasisL2 (E ⊕ V) ((κ × Bool) × m)

theorem isL2Bounded_dressedFlux {x : V} (p : Λ.Path x x) :
    IsL2Bounded 𝐁 (dressedFlux h b bm matter' p) 1 := by
  have h1 := isL2Bounded_interlacingSign (bm := bm) (Λ := Λ) (matter := matter')
    hF.mul_self (isAdjoint_leftHom_signBasis h hl)
  have h2 := (h1.mul zero_le_one (isL2Bounded_signProduct (h := h) (b := b) (bm := bm) p)).mul
    (by norm_num) h1
  rw [one_mul, one_mul] at h2
  exact h2

/-- The sign `W` maps the functions without flux to those that the dressed flux fixes. -/
theorem extendL2_dressedFlux_signL2 {x : V} (p : Λ.Path x x)
    {φ : ConfigL2 (E ⊕ V) ((κ × Bool) × m)} (hφ : extendL2 𝐁 (signProduct h b bm p) φ = φ) :
    extendL2 𝐁 (dressedFlux h b bm matter' p) (signL2 (signBasis h b) bm Λ matter' (1, -1) φ) =
      signL2 (signBasis h b) bm Λ matter' (1, -1) φ := by
  have h1 := isL2Bounded_interlacingSign (bm := bm) (Λ := Λ) (matter := matter')
    hF.mul_self (isAdjoint_leftHom_signBasis h hl)
  have h2 := isL2Bounded_signProduct (h := h) (b := b) (bm := bm) p
  have h3 := isL2Bounded_dressedFlux (h := h) hF hl p
  rw [signL2, ← mul_apply_eq_comp, ← extendL2_mul zero_le_one h3 h1,
    dressedFlux_mul_interlacingSign hF, extendL2_mul zero_le_one h1 h2, mul_apply_eq_comp, hφ]

/-- The sign `W` maps the functions that the dressed flux fixes to those without flux. -/
theorem extendL2_signProduct_signL2 {x : V} (p : Λ.Path x x)
    {φ : ConfigL2 (E ⊕ V) ((κ × Bool) × m)}
    (hφ : extendL2 𝐁 (dressedFlux h b bm matter' p) φ = φ) :
    extendL2 𝐁 (signProduct h b bm p) (signL2 (signBasis h b) bm Λ matter' (1, -1) φ) =
      signL2 (signBasis h b) bm Λ matter' (1, -1) φ := by
  have h1 := isL2Bounded_interlacingSign (bm := bm) (Λ := Λ) (matter := matter')
    hF.mul_self (isAdjoint_leftHom_signBasis h hl)
  have h2 := isL2Bounded_signProduct (h := h) (b := b) (bm := bm) p
  have h3 := isL2Bounded_dressedFlux (h := h) hF hl p
  have h4 : signProduct h b bm p * (𝐒').interlacingSign (1, -1) =
      (𝐒').interlacingSign (1, -1) * dressedFlux h b bm matter' p := by
    rw [dressedFlux, ← mul_assoc, ← mul_assoc, interlacingSign_mul_self hF, one_mul]
  rw [signL2, ← mul_apply_eq_comp, ← extendL2_mul zero_le_one h2 h1, h4,
    extendL2_mul zero_le_one h1 h3, mul_apply_eq_comp, hφ]

end Bounded

end Fermions

/-! ### The operators that commute with the flux -/

omit [Fintype V] [Fintype E] in
theorem commute_signProduct_linkAlg {x y : V} (p : Λ.Path x y) (e : E)
    (f : Space (z2Rep D)) : Commute (signProduct h b bm p)
      (linkAlg V (signBasis h b) bm e (Algebra.lmul ℂ (Space (z2Rep D)) f)) := by
  refine Commute.list_prod_left _ _ fun X hX ↦ ?_
  obtain ⟨s, -, rfl⟩ := List.mem_map.1 hX
  by_cases he : s.1 = e
  · rw [he]
    have h1 : Commute 𝐙 (Algebra.lmul ℂ (Space (z2Rep D)) f) := by
      change _ * _ = _ * _
      rw [← map_mul, ← map_mul, mul_comm]
    exact h1.map _
  · exact commute_linkAlg _ _ he _ _

omit [Fintype V] [Fintype E] in
theorem commute_signProduct_matterAlg {x y : V} (p : Λ.Path x y) (v : V) (B : Module.End ℂ Mm) :
    Commute (signProduct h b bm p) (matterAlg E (signBasis h b) bm v B) := by
  refine Commute.list_prod_left _ _ fun X hX ↦ ?_
  obtain ⟨s, -, rfl⟩ := List.mem_map.1 hX
  exact commute_linkAlg_matterAlg _ _ _ _ _ _

theorem commute_signProduct_wilsonLine {x y x' y' : V} (p : Λ.Path x y) (p' : Λ.Path x' y') :
    ∀ i j, Commute (signProduct h b bm p) ((𝐒').wilsonLine p' i j) := by
  induction p' with
  | nil v =>
    intro i j
    change Commute _ ((1 : Matrix n n _) i j)
    by_cases hij : i = j
    · subst hij
      rw [Matrix.one_apply_eq]
      exact Commute.one_right _
    · rw [Matrix.one_apply_ne hij]
      exact Commute.zero_right _
  | forward e p' ih =>
    intro i j
    rw [GaugeSystem.wilsonLine_forward, Matrix.mul_apply]
    exact Commute.sum_right _ _ _ fun k _ ↦
      (commute_signProduct_linkAlg p e (coeff (z2Rep D) i k)).mul_right (ih k j)
  | backward e p' ih =>
    intro i j
    rw [GaugeSystem.wilsonLine_backward, Matrix.mul_apply]
    exact Commute.sum_right _ _ _ fun k _ ↦
      (commute_signProduct_linkAlg p e (coeffInv (z2Rep D) i k)).mul_right (ih k j)

theorem commute_signProduct_wilsonLoop {x y x' : V} (p : Λ.Path x y) (p' : Λ.Path x' x') :
    Commute (signProduct h b bm p) ((𝐒').wilsonLoop p') :=
  Commute.sum_right _ _ _ fun i _ ↦ commute_signProduct_wilsonLine p p' i i

theorem commute_signProduct_fermionHopping {x y x' y' : V} (p : Λ.Path x y) (p' : Λ.Path x' y') :
    Commute (signProduct h b bm p) ((𝐒').fermionHopping τ p') := by
  have h1 : ∀ v, Commute (signProduct h b bm p) ((𝐒').jwString τ v) := fun v ↦ by
    rw [jwString, jwStringOn]
    exact Finset.noncommProd_commute _ _ _ _ fun w _ ↦ commute_signProduct_matterAlg p w _
  refine Commute.sum_right _ _ _ fun a _ ↦ Commute.mul_right
    ((h1 _).mul_right (commute_signProduct_matterAlg p _ _))
    (Commute.sum_right _ _ _ fun c _ ↦ (commute_signProduct_wilsonLine p p' a c).mul_right
      ((h1 _).mul_right (commute_signProduct_matterAlg p _ _)))

/-- The dressed flux commutes with the operators of the matter. -/
theorem commute_dressedFlux_matterAlg {x : V} (p : Λ.Path x x) (v : V) (B : Module.End ℂ Mm) :
    Commute (dressedFlux h b bm matter' p) (matterAlg E (signBasis h b) bm v B) := by
  have h1 : Commute (matterAlg E (signBasis h b) bm v B) ((𝐒').interlacingSign (1, -1)) :=
    commute_pairSign ℂ _ fun _ _ e _ ↦
      (commute_linkAlg_matterAlg (signBasis h b) bm e v _ B).symm
  exact ((h1.mul_right (commute_signProduct_matterAlg p v B).symm).mul_right h1).symm

end MatterSites

end YangMills

end LGT

end
