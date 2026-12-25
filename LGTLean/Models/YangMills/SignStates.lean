/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.FermionSign
import LGTLean.Models.YangMills.SignIsometry
import LGTLean.Reduction.GroundStateIsometry

/-!
# The gap of a theory with fermions and of its enlargement by a `ℤ₂` gauge field

The isometry `J` of `LGTLean/Models/YangMills/SignIsometry.lean` maps the physical states of a gauge
theory of `G` with fermions, in one parity sector, **onto** the physical states of the theory of
`G × ℤ₂` in which the flux of the auxiliary field through every plaquette is one
(`LGT.YangMills.MatterSites.signIsometry_mem_flatSubspace`,
`LGT.YangMills.MatterSites.signCoisometry_mem_physicalSubspace`). This needs that every closed set
of links is a sum of plaquettes (`LGT.YangMills.MatterSites.IsFilledBy`). So a ground state with a
gap on the former is mapped to one with the same gap on the latter
(`LGT.YangMills.MatterSites.isGappedGroundStateOn_signIsometry`).
-/

open ManyBody LGT.FluxTail LGT.LocalCutoff
open scoped TensorProduct lp InnerProductSpace

noncomputable section

namespace LGT

namespace YangMills

namespace MatterSites

open RepFunctions GaugeSystem

/-- A product over the sites of operators with the eigenvectors `b_{k_s}`. -/
theorem _root_.LGT.LocalCutoff.IsSiteProduct.apply_of_eigen {𝔼 κ M : Type*} [Fintype 𝔼]
    [AddCommGroup M] [Module ℂ M] {B : Module.Basis κ ℂ M} {X : Module.End ℂ ((𝔼 → κ) →₀ ℂ)}
    {A : 𝔼 → Module.End ℂ M} (h : IsSiteProduct B X A) {k : 𝔼 → κ} {r : 𝔼 → ℂ}
    (hr : ∀ s, A s (B (k s)) = r s • B (k s)) :
    X (configBasisL2 𝔼 κ k) = (∏ s, r s) • configBasisL2 𝔼 κ k := by
  classical
  refine (configBasisL2 𝔼 κ).repr.injective (Finsupp.ext fun j ↦ ?_)
  rw [h j k, map_smul, Finsupp.smul_apply, Module.Basis.repr_self, smul_eq_mul,
    Finsupp.single_apply]
  simp only [hr, map_smul, Finsupp.smul_apply, Module.Basis.repr_self, smul_eq_mul,
    Finsupp.single_apply, Finset.prod_mul_distrib]
  congr 1
  split_ifs with hj
  · subst hj
    simp
  · obtain ⟨s, hs⟩ := Function.ne_iff.1 hj
    exact Finset.prod_eq_zero (Finset.mem_univ s) (ite_eq_right hs)

/-- A product of commuting self-adjoint involutions is a self-adjoint involution. -/
theorem _root_.ManyBody.isAdjoint_list_prod {κ M ι : Type*} [AddCommGroup M] [Module ℂ M]
    {b : Module.Basis κ ℂ M} {A : ι → Module.End ℂ M} (hc : ∀ i j, Commute (A i) (A j))
    (ha : ∀ i, IsAdjoint b (A i) (A i)) (h2 : ∀ i, A i * A i = 1) (l : List ι) :
    IsAdjoint b (l.map A).prod (l.map A).prod ∧ (l.map A).prod * (l.map A).prod = 1 := by
  induction l with
  | nil => exact ⟨.one, one_mul 1⟩
  | cons i l ih =>
    have h3 : Commute (A i) (l.map A).prod := Commute.list_prod_right _ _ fun x hx ↦ by
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
      exact hc i j
    rw [List.map_cons, List.prod_cons]
    constructor
    · have h4 := (ha i).mul ih.1
      rwa [← h3.eq] at h4
    · rw [mul_assoc, ← mul_assoc _ (A i), ← h3.eq, mul_assoc, ih.2, mul_one, h2]

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {κ m : Type*} {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm] {V E P : Type*} [DecidableEq V]
  [DecidableEq E] [Fintype V] [Fintype E] (h : HasSign D) (b : Module.Basis κ ℂ (Space D))
  (bm : Module.Basis m ℂ Mm) {Λ : Lattice V E} {matter : V → Matter D (Module.End ℂ Mm)}
  {τ : V → Module.End ℂ Mm} (hτ : ∀ v, (matter v).IsJWString (τ v)) {σ : V → ℂ}
  (hσ : ∀ v, σ v * σ v = 1) {q : V → m → ℂ}

/-! ### The fluxes -/

/-- **The flux of the auxiliary field through a path**, the product of the operators `Z` of its
links. -/
def signProduct {x y : V} (p : Λ.Path x y) :
    Module.End ℂ ((E ⊕ V → (κ × Bool) × m) →₀ ℂ) :=
  (p.steps.map fun s ↦ linkAlg V (signBasis h b) bm s.1
    (Algebra.lmul ℂ (Space (z2Rep D)) (signFun h))).prod

variable {h b bm}

theorem isAdjoint_lmul_signFun : IsAdjoint (signBasis h b)
    (Algebra.lmul ℂ (Space (z2Rep D)) (signFun h))
    (Algebra.lmul ℂ (Space (z2Rep D)) (signFun h)) :=
  (isSignCover_signFun h).isAdjoint (isSignCover_signFun h) .one

theorem lmul_signFun_mul_self : Algebra.lmul ℂ (Space (z2Rep D)) (signFun h) *
    Algebra.lmul ℂ (Space (z2Rep D)) (signFun h) = 1 := by
  rw [← map_mul]
  have h1 : signFun h * signFun h = 1 := RepFunctions.ext fun x ↦ by
    rw [RepFunctions.mul_apply, signFun_apply, sign_mul_self]
    rfl
  rw [h1, map_one]

theorem signProduct_involution {x y : V} (p : Λ.Path x y) :
    IsAdjoint (configBasisL2 (E ⊕ V) ((κ × Bool) × m)) (signProduct h b bm p)
        (signProduct h b bm p) ∧
      signProduct h b bm p * signProduct h b bm p = 1 := by
  refine isAdjoint_list_prod (A := fun s : E × Bool ↦ linkAlg V (signBasis h b) bm s.1
    (Algebra.lmul ℂ (Space (z2Rep D)) (signFun h))) (fun s s' ↦ ?_)
    (fun s ↦ isAdjoint_linkAlg s.1 isAdjoint_lmul_signFun) (fun s ↦ ?_) p.steps
  · by_cases hs : s.1 = s'.1
    · simp only [hs]
      exact Commute.refl _
    · exact commute_linkAlg _ _ hs _ _
  · rw [← map_mul, lmul_signFun_mul_self, map_one]

theorem isL2Bounded_signProduct {x y : V} (p : Λ.Path x y) :
    IsL2Bounded (configBasisL2 (E ⊕ V) ((κ × Bool) × m)) (signProduct h b bm p) 1 :=
  (HasDefect.of_involution (signProduct_involution p).1 (signProduct_involution p).2).isL2Bounded

variable (h b bm) in
/-- **The functions without flux** of the auxiliary field through the closed paths `plaq p`. -/
def flatSubspace (plaq : P → Σ x : V, Λ.Path x x) :
    Submodule ℂ (ConfigL2 (E ⊕ V) ((κ × Bool) × m)) where
  carrier := {φ | ∀ p, extendL2 (configBasisL2 (E ⊕ V) ((κ × Bool) × m))
    (signProduct h b bm (plaq p).2) φ = φ}
  zero_mem' p := map_zero _
  add_mem' h h' p := by rw [map_add, h p, h' p]
  smul_mem' c ψ h p := by rw [map_smul, h p]

variable {plaq : P → Σ x : V, Λ.Path x x}

include hτ in
/-- A function without flux does not change if the links of a plaquette are added to `ε`. -/
theorem apply_addBits_of_mem_flatSubspace {φ : ConfigL2 (E ⊕ V) ((κ × Bool) × m)}
    (hφ : φ ∈ flatSubspace h b bm plaq) (p : P) (ε : E → Bool) (k : E ⊕ V → κ × m) :
    φ (addSign (addBits ε (pathBits (plaq p).2)) k) = φ (addSign ε k) := by
  have hb := isL2Bounded_signProduct (h := h) (b := b) (bm := bm) (plaq p).2
  have ha := (signProduct_involution (h := h) (b := b) (bm := bm) (plaq p).2).1
  have hcov := covers_signProduct (h := h) (b := b) (bm := bm) (τ := τ) (plaq p).2
  have h1 : extendL2 (configBasisL2 (E ⊕ V) ((κ × Bool) × m)) (signProduct h b bm (plaq p).2)
      (ketL2 (addSign ε k)) = ketL2 (addSign (addBits ε (pathBits (plaq p).2)) k) := by
    rw [← toL2_configBasisL2, extendL2_toL2 hb, ← addSignEnd_basis, ← toL2_configBasisL2,
      ← addSignEnd_basis]
    exact congrArg _ (hcov.map ε _)
  rw [← inner_ketL2, ← h1, ← ContinuousLinearMap.adjoint_inner_right,
    adjoint_extendL2 zero_le_one hb ha, hφ p, inner_ketL2]

variable (Λ) in
/-- **Every closed set of links is a sum of plaquettes**: a function of the sets of links that does
not change if a plaquette is added does not change if a closed set is added. -/
def IsFilledBy (plaq : P → Σ x : V, Λ.Path x x) : Prop :=
  ∀ φ : (E → Bool) → ℂ, (∀ p ε, φ (addBits ε (pathBits (plaq p).2)) = φ ε) →
    ∀ ε ζ, (∀ v, vertexSign Λ ζ v = 1) → φ (addBits ε ζ) = φ ε

/-! ### The Gauss law -/

/-- **The `ℤ₂` gauge transformation at a vertex** multiplies by the sign of the links at the vertex
and by `σ_v` times the parity of the fermions. -/
theorem gauge_neg_one_basis (hq : ∀ v ν, τ v (bm ν) = q v ν • bm ν) (v : V)
    (K : E ⊕ V → (κ × Bool) × m) :
    ((siteSystem (signBasis h b) bm Λ (signMatter hτ hσ)).gauge (Pi.mulSingle v (1, -1))).val
        (configBasisL2 (E ⊕ V) ((κ × Bool) × m) K) =
      (vertexSign Λ (fun e ↦ (K (.inl e)).1.2) v * (σ v * q v (K (.inr v)).2)) •
        configBasisL2 (E ⊕ V) ((κ × Bool) × m) K := by
  have h1 := (isSiteProduct_gauge (b := signBasis h b) (bm := bm) (Λ := Λ)
    (matter := signMatter hτ hσ) (Pi.mulSingle v (1, -1))).apply_of_eigen (k := K)
    (r := Sum.elim (fun e ↦ (if Λ.src e = v then bitSign (K (.inl e)).1.2 else 1) *
      if Λ.dst e = v then bitSign (K (.inl e)).1.2 else 1)
      fun w ↦ if w = v then σ v * q v (K (.inr v)).2 else 1) fun s ↦ by
    rcases s with e | w
    · have h2 : ∀ (w : V), leftHom (z2Rep D) ((Pi.mulSingle v (1, -1) : V → G × ℤˣ) w)
          (signBasis h b (K (.inl e)).1) =
          (if w = v then bitSign (K (.inl e)).1.2 else 1) • signBasis h b (K (.inl e)).1 := by
        intro w
        by_cases hw : w = v
        · subst hw
          rw [Pi.mulSingle_eq_same, ite_eq_left rfl]
          exact leftHom_signBasis h b _ _
        · rw [Pi.mulSingle_eq_of_ne hw, map_one, ite_eq_right hw, one_smul]
          rfl
      have h3 : ∀ (w : V), rightHom (z2Rep D) ((Pi.mulSingle v (1, -1) : V → G × ℤˣ) w) =
          leftHom (z2Rep D) ((Pi.mulSingle v (1, -1) : V → G × ℤˣ) w) := by
        intro w
        by_cases hw : w = v
        · subst hw
          rw [Pi.mulSingle_eq_same, rightHom_neg_one]
        · rw [Pi.mulSingle_eq_of_ne hw, map_one, map_one]
      change (leftHom (z2Rep D) _ * rightHom (z2Rep D) _).rTensor Mm _ = _
      rw [Module.Basis.tensorProduct_apply, LinearMap.rTensor_tmul, mul_apply_eq_comp, h3, h2,
        map_smul, h2, smul_smul, Sum.elim_inl, TensorProduct.smul_tmul',
        mul_comm (if Λ.dst e = v then _ else _)]
    · change ((signMatter hτ hσ w).charge _).val.lTensor _ _ = _
      rw [Module.Basis.tensorProduct_apply, LinearMap.lTensor_tmul, Sum.elim_inr]
      by_cases hw : w = v
      · subst hw
        rw [Pi.mulSingle_eq_same, signMatter_charge_neg_one, LinearMap.smul_apply, hq, smul_smul,
          TensorProduct.tmul_smul, ite_eq_left rfl]
      · rw [Pi.mulSingle_eq_of_ne hw, map_one, Units.val_one, ite_eq_right hw, one_smul]
        rfl
  rw [h1, Fintype.prod_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Finset.prod_ite_eq', Finset.mem_univ, ite_true]
  rfl

omit [DecidableEq V] [Fintype V] in
include hσ in
theorem square_sign (hq2 : ∀ v ν, q v ν * q v ν = 1) (v : V) (ν : m) :
    σ v * q v ν * (σ v * q v ν) = 1 := by
  linear_combination (q v ν * q v ν) * hσ v + hq2 v ν

omit [Fintype V] [Fintype E] in
theorem matterAlg_basis (hq : ∀ v ν, τ v (bm ν) = q v ν • bm ν) (v : V) (k : E ⊕ V → κ × m) :
    matterAlg E b bm v (τ v) (configBasisL2 (E ⊕ V) (κ × m) k) =
      q v (k (.inr v)).2 • configBasisL2 (E ⊕ V) (κ × m) k := by
  refine (isFactorAction_siteAction (b.tensorProduct bm) (Sum.inr v)).apply_of_eigen
    (A := (τ v).lTensor (Space D)) (a := fun x ↦ q v x.2) (fun x ↦ ?_) k
  rw [Module.Basis.tensorProduct_apply, LinearMap.lTensor_tmul, hq, TensorProduct.tmul_smul]

section Unitary

variable (hq : ∀ v ν, τ v (bm ν) = q v ν • bm ν) (hτa : ∀ v, IsAdjoint bm (τ v) (τ v))
  (hσr : ∀ v, star (σ v) = σ v) (hl : ∀ g, IsAdjoint b (leftHom D g) (leftHom D g⁻¹))
  (hr : ∀ g, IsAdjoint b (rightHom D g) (rightHom D g⁻¹))
  (hM : ∀ v, IsUnitaryMatter bm (matter v))

include hτa hσr hl hr hM

theorem isL2Bounded_signGauge (g : V → G × ℤˣ) :
    IsL2Bounded (configBasisL2 (E ⊕ V) ((κ × Bool) × m))
      ((siteSystem (signBasis h b) bm Λ (signMatter hτ hσ)).gauge g).val 1 :=
  isL2Bounded_gauge (isAdjoint_leftHom_signBasis h hl) (isAdjoint_rightHom_signBasis h hr)
    (isUnitaryMatter_signMatter hτ hσ hM hτa hσr) g

include hq

theorem gaugeL2_neg_one_apply (v : V) (φ : ConfigL2 (E ⊕ V) ((κ × Bool) × m))
    (K : E ⊕ V → (κ × Bool) × m) :
    gaugeL2 (signBasis h b) bm Λ (signMatter hτ hσ) (Pi.mulSingle v (1, -1)) φ K =
      vertexSign Λ (fun e ↦ (K (.inl e)).1.2) v * (σ v * q v (K (.inr v)).2) * φ K :=
  extendL2_apply_of_eigen (isL2Bounded_signGauge hτ hσ hτa hσr hl hr hM _)
    (gauge_neg_one_basis hτ hσ hq v) φ K

/-- **The gauge transformations of `G` commute with `J`.** -/
theorem gaugeL2_signIsometry (g : V → G) (ψ : ConfigL2 (E ⊕ V) (κ × m)) :
    gaugeL2 (signBasis h b) bm Λ (signMatter hτ hσ) (fun v ↦ (g v, 1))
        (signIsometry κ Λ σ q ψ) =
      signIsometry κ Λ σ q (gaugeL2 b bm Λ matter g ψ) :=
  (covers_gauge hτ hσ g).extendL2_signIsometry
    (matterAlg_basis hq) vertexSign_zero (isL2Bounded_signGauge hτ hσ hτa hσr hl hr hM _)
    (isL2Bounded_gauge hl hr hM g) ψ

variable {o : κ} {μ₀ : m}

/-- **`J` maps the physical states to physical states of the enlarged theory.** -/
theorem signIsometry_mem_physicalSubspace (hq2 : ∀ v ν, q v ν * q v ν = 1)
    {ψ : ConfigL2 (E ⊕ V) (κ × m)} (hψ : ψ ∈ physicalSubspace b bm Λ matter o μ₀) :
    signIsometry κ Λ σ q ψ ∈
      physicalSubspace (signBasis h b) bm Λ (signMatter hτ hσ) (o, false) μ₀ := by
  classical
  have hl' := isAdjoint_leftHom_signBasis h hl
  have hr' := isAdjoint_rightHom_signBasis h hr
  have hM' := isUnitaryMatter_signMatter hτ hσ hM hτa hσr
  refine ⟨gaugeL2_eq_of_vertex hl' hr' hM' fun v x ↦ ?_, fun K s hK ↦ ?_⟩
  · have h1 : ∀ g : G, gaugeL2 (signBasis h b) bm Λ (signMatter hτ hσ) (Pi.mulSingle v (g, 1))
        (signIsometry κ Λ σ q ψ) = signIsometry κ Λ σ q ψ := fun g ↦ by
      have h2 : (Pi.mulSingle v (g, 1) : V → G × ℤˣ) =
          fun w ↦ ((Pi.mulSingle v g : V → G) w, 1) := funext fun w ↦ by
        by_cases hw : w = v
        · subst hw; simp
        · rw [Pi.mulSingle_eq_of_ne hw, Pi.mulSingle_eq_of_ne hw]
          rfl
      rw [h2, gaugeL2_signIsometry hτ hσ hq hτa hσr hl hr hM, hψ.1]
    have h2 : gaugeL2 (signBasis h b) bm Λ (signMatter hτ hσ) (Pi.mulSingle v (1, -1))
        (signIsometry κ Λ σ q ψ) = signIsometry κ Λ σ q ψ := lp.ext (funext fun K ↦ by
      rw [gaugeL2_neg_one_apply hτ hσ hq hτa hσr hl hr hM]
      by_cases hK : ∃ v, (K (.inr v)).1.2 = true
      · obtain ⟨w, hw⟩ := hK
        rw [signIsometry_of_bit _ hw, mul_zero]
      · push Not at hK
        rw [exists_addSign K fun v ↦ by simpa using hK v, signIsometry_addSign]
        split_ifs with h3
        · have h4 := square_sign hσ hq2 v (K (.inr v)).2
          have h5 : vertexSign Λ (fun e ↦ (K (.inl e)).1.2) v = σ v * q v (K (.inr v)).2 := h3 v
          change vertexSign Λ (fun e ↦ (K (.inl e)).1.2) v * (σ v * q v (K (.inr v)).2) * _ = _
          rw [h5, h4, one_mul]
        · rw [mul_zero, mul_zero])
    rcases eq_mul_sign x with hx | hx <;> rw [hx]
    · exact h1 _
    · rw [Pi.mulSingle_mul, gaugeL2_mul hl' hr' hM', mul_apply_eq_comp, h2, h1]
  · by_cases hK' : ∃ v, (K (.inr v)).1.2 = true
    · obtain ⟨w, hw⟩ := hK'
      exact signIsometry_of_bit _ hw
    · push Not at hK'
      rw [exists_addSign K fun v ↦ by simpa using hK' v, signIsometry_addSign,
        hψ.2 _ s fun h0 ↦ hK ?_]
      · simp
      · rcases s with e | v
        · exact h0
        · simp only [idleValue, Sum.elim_inr] at h0 ⊢
          have h3 : (K (.inr v)).1.1 = o := by
            by_contra h4
            rw [ite_eq_right h4] at h0
            norm_num at h0
          have h4 : (K (.inr v)).1.2 = false := by simpa using hK' v
          rw [ite_eq_left (Prod.ext h3 h4)]

omit hq hτa hσr hl hr hM in
include hτ in
/-- **`J` maps to the functions without flux.** -/
theorem signIsometry_mem_flatSubspace (hq : ∀ v ν, τ v (bm ν) = q v ν • bm ν)
    (ψ : ConfigL2 (E ⊕ V) (κ × m)) :
    signIsometry κ Λ σ q ψ ∈ flatSubspace h b bm plaq := fun p ↦ by
  have h1 := (covers_signProduct (h := h) (b := b) (bm := bm) (τ := τ)
    (plaq p).2).extendL2_signIsometry (Λ := Λ) (σ := σ) (q := q) (C := 1) (C' := 1)
    (matterAlg_basis hq) (fun v ↦ by rw [vertexSign_pathBits, Bool.xor_self])
    (isL2Bounded_signProduct _) .one ψ
  rw [extendL2_eq_of_toL2 (T := 1) .one fun _ ↦ rfl] at h1
  exact h1

/-- **`J` maps onto the physical states without flux** of the enlarged theory. -/
theorem signCoisometry_mem_physicalSubspace (hq2 : ∀ v ν, q v ν * q v ν = 1)
    (hfill : IsFilledBy Λ plaq) {φ : ConfigL2 (E ⊕ V) ((κ × Bool) × m)}
    (hφ : φ ∈ physicalSubspace (signBasis h b) bm Λ (signMatter hτ hσ) (o, false) μ₀)
    (hφ' : φ ∈ flatSubspace h b bm plaq) :
    signCoisometry κ Λ σ q φ ∈ physicalSubspace b bm Λ matter o μ₀ ∧
      signIsometry κ Λ σ q (signCoisometry κ Λ σ q φ) = φ := by
  classical
  have hJ : signIsometry κ Λ σ q (signCoisometry κ Λ σ q φ) = φ := by
    refine signIsometry_signCoisometry (fun K v hK ↦ hφ.2 K (.inr v) ?_) (fun ε k hk ↦ ?_)
      fun ε ζ k hζ ↦ hfill (fun ε ↦ φ (addSign ε k))
        (fun p ε ↦ apply_addBits_of_mem_flatSubspace hτ hφ' p ε k) ε ζ hζ
    · simp only [idleValue, Sum.elim_inr]
      rw [ite_eq_right fun h0 ↦ by rw [h0] at hK; exact Bool.noConfusion hK]
      norm_num
    · obtain ⟨v, hv⟩ := not_forall.1 hk
      have h1 := gaugeL2_neg_one_apply (Λ := Λ) (h := h) hτ hσ hq hτa hσr hl hr hM v φ
        (addSign ε k)
      rw [hφ.1] at h1
      by_contra h0
      have h2 : vertexSign Λ ε v * (σ v * q v (k (.inr v)).2) = 1 :=
        mul_right_cancel₀ h0 (h1.symm.trans (one_mul _).symm)
      refine hv ?_
      linear_combination (σ v * q v (k (.inr v)).2) * h2 -
        vertexSign Λ ε v * square_sign hσ hq2 v (k (.inr v)).2
  refine ⟨⟨fun g ↦ ?_, fun k s hk ↦ ?_⟩, hJ⟩
  · -- the gauge transformations commute with `J`, which is injective on the sector
    have h1 := gaugeL2_signIsometry (Λ := Λ) (h := h) hτ hσ hq hτa hσr hl hr hM g
      (signCoisometry κ Λ σ q φ)
    rw [hJ, hφ.1] at h1
    have h2 : gaugeL2 b bm Λ matter g (signCoisometry κ Λ σ q φ) ∈ paritySector κ Λ σ q :=
      (covers_gauge (h := h) (b := b) (bm := bm) (Λ := Λ) hτ hσ g).extendL2_mem_paritySector
        (matterAlg_basis hq) vertexSign_zero (isL2Bounded_gauge hl hr hM g)
        (signCoisometry_mem κ Λ σ q φ)
    rw [← signCoisometry_signIsometry h2, ← h1]
  · rw [signCoisometry_apply]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun ε _ ↦ ?_)
    split_ifs
    · refine hφ.2 _ s fun h0 ↦ hk ?_
      rcases s with e | v
      · exact h0
      · simp only [idleValue, Sum.elim_inr] at h0 ⊢
        by_contra h1
        have h3 : (k (.inr v)).1 ≠ o := fun h4 ↦ h1 (ite_eq_left h4)
        have h4 : (addSign ε k (.inr v)).1 ≠ (o, false) := fun h2 ↦ h3 (Prod.mk.inj h2).1
        rw [ite_eq_right h4] at h0
        norm_num at h0
    · rfl

/-- **The gap of the enlarged theory.** If `Ω` is a ground state with a gap `Δ` on the physical
states of one parity sector, then `J Ω` is one, with the same gap, on the physical states without
flux of the enlarged theory. -/
theorem isGappedGroundStateOn_signIsometry (hq2 : ∀ v ν, q v ν * q v ν = 1)
    (hfill : IsFilledBy Λ plaq) {d : (E ⊕ V → κ × m) → ℝ} {d' : (E ⊕ V → (κ × Bool) × m) → ℝ}
    (hd : ∀ ε k, d' (addSign ε k) = d k)
    {T : ConfigL2 (E ⊕ V) (κ × m) →L[ℂ] ConfigL2 (E ⊕ V) (κ × m)}
    {T' : ConfigL2 (E ⊕ V) ((κ × Bool) × m) →L[ℂ] ConfigL2 (E ⊕ V) ((κ × Bool) × m)}
    (hT : ∀ ψ, T' (signIsometry κ Λ σ q ψ) = signIsometry κ Λ σ q (T ψ))
    {Ω : ConfigL2 (E ⊕ V) (κ × m)} {E₀ Δ : ℝ}
    (hΩ : IsGappedGroundStateOn (physicalSubspace b bm Λ matter o μ₀ ⊓ paritySector κ Λ σ q) d T Ω
      E₀ Δ) :
    IsGappedGroundStateOn
      (physicalSubspace (signBasis h b) bm Λ (signMatter hτ hσ) (o, false) μ₀ ⊓
        flatSubspace h b bm plaq) d' T' (signIsometry κ Λ σ q Ω) E₀ Δ :=
  hΩ.map_isometry (R := signCoisometry κ Λ σ q)
    (fun _ hx ψ ↦ inner_signIsometry hx.2 ψ)
    (fun x hx ↦ ⟨signIsometry_mem_physicalSubspace hτ hσ hq hτa hσr hl hr hM hq2 hx.1,
      signIsometry_mem_flatSubspace hτ hq x⟩)
    (fun y hy ↦ by
      have h1 := signCoisometry_mem_physicalSubspace hτ hσ hq hτa hσr hl hr hM hq2 hfill hy.1 hy.2
      exact ⟨⟨h1.1, signCoisometry_mem κ Λ σ q y⟩, h1.2⟩)
    (fun _ hy ↦ finite_support_signCoisometry hy) (fun _ _ hη ↦ signIsometry_diag hd hη) hT

end Unitary

/-- **The terms of the Hamiltonian** commute with `J`. -/
theorem hermitianTerm_signIsometry (hq : ∀ v ν, τ v (bm ν) = q v ν • bm ν)
    {F' X' : Module.End ℂ ((E ⊕ V → (κ × Bool) × m) →₀ ℂ)}
    {F X : Module.End ℂ ((E ⊕ V → κ × m) →₀ ℂ)} {δ : E → Bool} {π : V → Bool}
    (hF : Covers (fun v ↦ matterAlg E b bm v (τ v)) F' F δ π)
    (hX : Covers (fun v ↦ matterAlg E b bm v (τ v)) X' X δ π)
    (hδ : ∀ v, vertexSign Λ δ v = bitSign (π v)) {y : ℂ} {C C' : ℝ}
    (hb' : IsL2Bounded (configBasisL2 (E ⊕ V) ((κ × Bool) × m)) (y • F' + star y • X') C')
    (hb : IsL2Bounded (configBasisL2 (E ⊕ V) (κ × m)) (y • F + star y • X) C)
    (ψ : ConfigL2 (E ⊕ V) (κ × m)) :
    hermitianTerm y F' X' (signIsometry κ Λ σ q ψ) =
      signIsometry κ Λ σ q (hermitianTerm y F X ψ) :=
  ((hF.smul y).add (hX.smul (star y))).extendL2_signIsometry (matterAlg_basis hq) hδ hb' hb ψ

end MatterSites

end YangMills

end LGT

end
