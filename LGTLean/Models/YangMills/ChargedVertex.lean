/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.MatterSitesGauss
import LGTLean.Models.YangMills.VertexRotation
import LGTLean.Realization.IrrepOrbit

/-!
# The flux beside a static charge and at the ends of a chain

A static charge at a vertex `v` is described by the sector of the Gauss law: the states that
transform under the gauge rotations at `v` like a fixed vector `u` of an irreducible representation
`A` of the group (`LGT.YangMills.MatterSites.TransformsLike`). No additional matter is needed. For
`A` trivial these are the gauge-invariant states at `v`.

Let the rotations at `v` act, in a configuration `x`, on the first colour index of a single link `f`
only (`LGT.YangMills.MatterSites.RotatesOut`). This holds if the matter at `v` is in an invariant
state, and `v` is the end of the chain
(`LGT.YangMills.MatterSites.rotatesOut_of_forall_dst_ne`) or the other link at `v` has no flux
(`LGT.YangMills.MatterSites.rotatesOut_of_isTrivial`). Then a state in the sector that is not zero
at `x` has the representation `A` on the link `f`
(`LGT.YangMills.MatterSites.RotatesOut.fst_eq`): **the flux of a static charge without a quark
beside it leaves through the link.** `LGT.YangMills.MatterSites.RotatesIn` is the same for the link
that enters `v`.
-/

open Matrix ManyBody Module LGT.CompactGroup
open scoped TensorProduct InnerProductSpace lp

noncomputable section

namespace LGT

namespace YangMills

namespace MatterSites

open RepFunctions GaugeSystem

/-- **The vectors that transform like the vector `u` of the representation `A`**: every finite
relation between the vectors `A(g) u` holds for the vectors `U(g) ψ`. -/
def TransformsLike {G H k : Type*} [Group G] [Fintype k] [DecidableEq k] [NormedAddCommGroup H]
    [NormedSpace ℂ H] (U : G → H →L[ℂ] H) (A : G →* Matrix k k ℂ) (u : k → ℂ) : Submodule ℂ H where
  carrier := {ψ | ∀ c : G →₀ ℂ, (c.sum fun g r ↦ r • (A g *ᵥ u)) = 0 →
    (c.sum fun g r ↦ r • U g ψ) = 0}
  zero_mem' := fun c _ ↦ by simp
  add_mem' := fun {ψ φ} hψ hφ c hc ↦ by
    simp only [map_add, smul_add, Finsupp.sum_add]
    rw [hψ c hc, hφ c hc, add_zero]
  smul_mem' := fun r ψ hψ c hc ↦ by
    have h1 : (c.sum fun g s ↦ s • U g (r • ψ)) = r • c.sum fun g s ↦ s • U g ψ := by
      rw [Finsupp.smul_sum]
      exact Finsupp.sum_congr fun g _ ↦ by rw [map_smul, smul_comm]
    rw [h1, hψ c hc, smul_zero]

/-- **The components of a covariant family**: if `U(g) ψ_a = ∑_{a'} A(g)_{a' a} ψ_{a'}`, then
`∑_a u_a ψ_a` transforms like `u`. -/
theorem sum_smul_mem_transformsLike {G H k : Type*} [Group G] [Fintype k] [DecidableEq k]
    [NormedAddCommGroup H] [NormedSpace ℂ H] {U : G → H →L[ℂ] H} {A : G →* Matrix k k ℂ}
    {ψ : k → H} (h : ∀ g a, U g (ψ a) = ∑ a', A g a' a • ψ a') (u : k → ℂ) :
    ∑ a, u a • ψ a ∈ TransformsLike U A u := fun c hc ↦ by
  have h1 : ∀ g, U g (∑ a, u a • ψ a) = ∑ a', (A g *ᵥ u) a' • ψ a' := fun g ↦ by
    simp only [map_sum, map_smul, h, Finset.smul_sum, smul_smul, Matrix.mulVec, dotProduct,
      Finset.sum_smul]
    rw [Finset.sum_comm]
    simp only [mul_comm]
  have h2 : ∀ a', ∑ g ∈ c.support, c g * (A g *ᵥ u) a' = 0 := fun a' ↦ by
    have h3 := congrFun hc a'
    simpa [Finsupp.sum, Finset.sum_apply] using h3
  simp only [Finsupp.sum, h1, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, h2, zero_smul, Finset.sum_const_zero]

theorem isClosed_transformsLike {G H k : Type*} [Group G] [Fintype k] [DecidableEq k]
    [NormedAddCommGroup H] [NormedSpace ℂ H] (U : G → H →L[ℂ] H) (A : G →* Matrix k k ℂ)
    (u : k → ℂ) : IsClosed (TransformsLike U A u : Set H) := by
  have h1 : (TransformsLike U A u : Set H) =
      ⋂ c : G →₀ ℂ, ⋂ _ : (c.sum fun g r ↦ r • (A g *ᵥ u)) = 0,
        {ψ | (c.sum fun g r ↦ r • U g ψ) = 0} := by
    ext ψ
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    rfl
  rw [h1]
  refine isClosed_iInter fun c ↦ isClosed_iInter fun _ ↦ isClosed_eq ?_ continuous_const
  exact continuous_finsetSum _ fun g _ ↦ ((U g).continuous).const_smul _

/-- An operator that commutes with the rotations preserves the sector. -/
theorem apply_mem_transformsLike {G H k : Type*} [Group G] [Fintype k] [DecidableEq k]
    [NormedAddCommGroup H] [NormedSpace ℂ H] {U : G → H →L[ℂ] H} {A : G →* Matrix k k ℂ}
    {u : k → ℂ} {T : H →L[ℂ] H} (hT : ∀ g, Commute (U g) T) {ψ : H}
    (hψ : ψ ∈ TransformsLike U A u) : T ψ ∈ TransformsLike U A u := fun c hc ↦ by
  have h1 : (c.sum fun g r ↦ r • U g (T ψ)) = T (c.sum fun g r ↦ r • U g ψ) := by
    rw [map_finsuppSum]
    refine Finsupp.sum_congr fun g _ ↦ ?_
    rw [map_smul]
    exact congrArg _ (DFunLike.congr_fun (hT g).eq ψ)
  rw [h1, hψ c hc, map_zero]

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  [TopologicalSpace G]
  {ι : Type*} {d : ι → Type*} [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] {R : IrrepFamily G d}
  {m : Type*} {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm] {V E : Type*} [DecidableEq V]
  [DecidableEq E] [Fintype V] [Fintype E]
  {b : Module.Basis (Σ J, d J × d J) ℂ (Space D)} {bm : Module.Basis m ℂ Mm} {Λ : Lattice V E}
  {matter : V → Matter D (Module.End ℂ Mm)} {v : V} {e f : E}
  {x : E ⊕ V → (Σ J, d J × d J) × m} {J K : ι}

variable (R b bm Λ matter) in
/-- The rotations at `v` act in the configuration `x` only on the first colour index of `f`. -/
def RotatesOut (v : V) (f : E) (x : E ⊕ V → (Σ J, d J × d J) × m) : Prop :=
  ∀ (h : G) (K : ι) (a q : d K) (ν : m),
    gaugeL2 b bm Λ matter (Pi.mulSingle v h) (ketL2 (Function.update x (.inl f) (⟨K, a, q⟩, ν))) =
      ∑ a', R.rep K h a' a • ketL2 (Function.update x (.inl f) (⟨K, a', q⟩, ν))

variable (R b bm Λ matter) in
/-- The rotations at `v` act in the configuration `x` only on the second colour index of `e`. -/
def RotatesIn (v : V) (e : E) (x : E ⊕ V → (Σ J, d J × d J) × m) : Prop :=
  ∀ (h : G) (J : ι) (p c : d J) (μ : m),
    gaugeL2 b bm Λ matter (Pi.mulSingle v h) (ketL2 (Function.update x (.inl e) (⟨J, p, c⟩, μ))) =
      ∑ c', star (R.rep J h c' c) • ketL2 (Function.update x (.inl e) (⟨J, p, c'⟩, μ))

variable (hl : ∀ g, IsAdjoint b (leftHom D g) (leftHom D g⁻¹))
  (hr : ∀ g, IsAdjoint b (rightHom D g) (rightHom D g⁻¹))
  (hM : ∀ v, IsUnitaryMatter bm (matter v))

omit [TopologicalSpace G] [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] in
include hl hr hM in
/-- A rotation at a vertex in terms of the inverse rotation of the configuration. -/
theorem gaugeL2_mulSingle_apply (ψ : ConfigL2 (E ⊕ V) ((Σ J, d J × d J) × m)) (h : G)
    (y : E ⊕ V → (Σ J, d J × d J) × m) :
    gaugeL2 b bm Λ matter (Pi.mulSingle v h) ψ y =
      ⟪gaugeL2 b bm Λ matter (Pi.mulSingle v h⁻¹) (ketL2 y), ψ⟫_ℂ := by
  rw [← ContinuousLinearMap.adjoint_inner_right, adjoint_gaugeL2 hl hr hM, ← Pi.mulSingle_inv,
    inv_inv, inner_ketL2]

include hl hr hM in
/-- **The flux of the charge on the outgoing link.** Let the rotations at `v` act in `x` only on the
link `f`, and let `ψ` transform like a vector `u ≠ 0` of the irreducible representation `A`. If
`ψ(x) ≠ 0`, then `f` carries the representation `A`. -/
theorem RotatesOut.fst_eq (h : RotatesOut R b bm Λ matter v f x) {A : ι} {u : d A → ℂ} (hu : u ≠ 0)
    {ψ : ConfigL2 (E ⊕ V) ((Σ J, d J × d J) × m)}
    (hψ : ψ ∈ TransformsLike (fun g ↦ gaugeL2 b bm Λ matter (Pi.mulSingle v g)) (R.rep A) u)
    (h0 : ψ x ≠ 0) : (x (.inl f)).1.1 = A := by
  classical
  obtain ⟨⟨⟨K, a, q⟩, ν⟩, hf⟩ : ∃ k, k = x (.inl f) := ⟨_, rfl⟩
  rw [← hf]
  by_contra hne
  have := R.irreducible A
  have := R.irreducible K
  have := R.inequivalent (Ne.symm (hne : K ≠ A))
  let z : d K → ℂ := fun a ↦ ψ (Function.update x (.inl f) (⟨K, a, q⟩, ν))
  have h1 : ∀ g a, gaugeL2 b bm Λ matter (Pi.mulSingle v g) ψ
      (Function.update x (.inl f) (⟨K, a, q⟩, ν)) = (R.rep K g *ᵥ z) a := fun g a ↦ by
    rw [gaugeL2_mulSingle_apply hl hr hM, h, sum_inner, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun a' _ ↦ ?_
    rw [inner_smul_left, inner_ketL2, R.star_rep_inv]
  have h2 : z = 0 := eq_zero_of_transforms_like (R.rep A) (R.rep K) hu fun c hc ↦ by
    have h3 := hψ c hc
    funext a
    have h4 := congrArg (fun φ : ConfigL2 (E ⊕ V) ((Σ J, d J × d J) × m) ↦
      φ (Function.update x (.inl f) (⟨K, a, q⟩, ν))) h3
    simp only [Finsupp.sum, lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply, h1,
      lp.coeFn_zero, Pi.zero_apply] at h4 ⊢
    exact h4
  refine h0 ?_
  have h5 := congrFun h2 a
  change ψ (Function.update x (.inl f) (⟨K, a, q⟩, ν)) = 0 at h5
  rwa [hf, Function.update_eq_self] at h5

include hl hr hM in
/-- **The flux of the charge on the incoming link.** Let the rotations at `v` act in `x` only on the
link `e`, and let `ψ` transform like a vector `u ≠ 0` of the complex conjugate of the irreducible
representation `A`. If `ψ(x) ≠ 0`, then `e` carries the representation `A`. -/
theorem RotatesIn.fst_eq (h : RotatesIn R b bm Λ matter v e x) {A : ι} {u : d A → ℂ} (hu : u ≠ 0)
    {ψ : ConfigL2 (E ⊕ V) ((Σ J, d J × d J) × m)}
    (hψ : ψ ∈ TransformsLike (fun g ↦ gaugeL2 b bm Λ matter (Pi.mulSingle v g))
      ((starRingEnd ℂ).mapMatrix.toMonoidHom.comp (R.rep A)) u)
    (h0 : ψ x ≠ 0) : (x (.inl e)).1.1 = A := by
  classical
  obtain ⟨⟨⟨J, p, c₀⟩, μ⟩, he⟩ : ∃ k, k = x (.inl e) := ⟨_, rfl⟩
  rw [← he]
  by_contra hne
  have := R.irreducible A
  have := R.irreducible J
  have := R.inequivalent (Ne.symm (hne : J ≠ A))
  let z : d J → ℂ := fun c ↦ star (ψ (Function.update x (.inl e) (⟨J, p, c⟩, μ)))
  have h1 : ∀ g c, star (gaugeL2 b bm Λ matter (Pi.mulSingle v g) ψ
      (Function.update x (.inl e) (⟨J, p, c⟩, μ))) = (R.rep J g *ᵥ z) c := fun g c ↦ by
    rw [gaugeL2_mulSingle_apply hl hr hM, h, sum_inner, Matrix.mulVec, dotProduct, star_sum]
    refine Finset.sum_congr rfl fun c' _ ↦ ?_
    have h2 : star (R.rep J g⁻¹ c' c) = R.rep J g c c' := R.star_rep_inv J g c' c
    rw [h2, inner_smul_left, inner_ketL2, star_mul', Complex.star_def, Complex.conj_conj]
    rfl
  have h2 : z = 0 := eq_zero_of_transforms_like (R.rep A) (R.rep J) (u := star u)
    (star_ne_zero.2 hu) fun c hc ↦ by
    let c' : G →₀ ℂ := c.mapRange star (star_zero ℂ)
    have hc' : (c'.sum fun g r ↦
        r • (((starRingEnd ℂ).mapMatrix.toMonoidHom.comp (R.rep A)) g *ᵥ u)) = 0 := by
      refine (Finsupp.sum_mapRange_index fun g ↦ by exact zero_smul ℂ _).trans ?_
      funext i
      have h3 := congrArg star (congrFun hc i)
      simp only [Finsupp.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        star_sum, star_zero, star_mul', Matrix.mulVec, dotProduct] at h3 ⊢
      rw [← h3]
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      congr 1
      exact Finset.sum_congr rfl fun j _ ↦ by simp
    have h3 := (Finsupp.sum_mapRange_index fun g ↦ by exact zero_smul ℂ _).symm.trans (hψ c' hc')
    funext a
    have h4 := congrArg (fun φ : ConfigL2 (E ⊕ V) ((Σ J, d J × d J) × m) ↦
      star (φ (Function.update x (.inl e) (⟨J, p, a⟩, μ)))) h3
    simp only [Finsupp.sum, lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply,
      smul_eq_mul, star_sum, star_mul', h1, star_star, lp.coeFn_zero, Pi.zero_apply,
      star_zero] at h4 ⊢
    exact h4
  refine h0 (star_eq_zero.1 ?_)
  have h5 := congrFun h2 c₀
  change star (ψ (Function.update x (.inl e) (⟨J, p, c₀⟩, μ))) = 0 at h5
  rwa [he, Function.update_eq_self] at h5

/-! ### Where the rotations act on one link only -/

variable (R) in
/-- The trivial irreducible representation. -/
structure IsTrivialIrrep (O : ι) : Prop where
  subsingleton : Subsingleton (d O)
  rep_eq : ∀ g, R.rep O g = 1

/-- An irreducible representation with a constant diagonal matrix coefficient that is not zero, as
that of the state of a link without flux, is trivial. -/
theorem isTrivialIrrep_of_apply_self {O : ι} {a : d O} (h : ∀ g, R.rep O g a a = 1) :
    IsTrivialIrrep R O := by
  classical
  have := R.irreducible O
  -- the unit vector `e_a` is fixed, since its image has norm one and the component one
  have h1 : ∀ g, R.rep O g *ᵥ Pi.single a 1 = Pi.single a 1 := fun g ↦ by
    have h2 : ∑ i, ‖R.rep O g i a‖ ^ 2 = 1 := by
      have h3 := congrFun (congrFun (Matrix.mem_unitaryGroup_iff'.1 (R.unitary O g)) a) a
      rw [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.one_apply_eq] at h3
      have h4 : ∀ i, (R.rep O g)ᴴ a i * R.rep O g i a = ((‖R.rep O g i a‖ ^ 2 : ℝ) : ℂ) :=
        fun i ↦ by
          rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_mul']
          push_cast
          rfl
      simp only [h4] at h3
      exact_mod_cast h3
    funext i
    rw [Matrix.mulVec_single_one, Matrix.col_apply]
    by_cases hi : i = a
    · rw [hi, h, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hi]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), h, norm_one, one_pow,
        add_eq_left, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _] at h2
      simpa using h2 i (Finset.mem_erase.2 ⟨hi, Finset.mem_univ i⟩)
  have h2 : ∀ g w, R.rep O g *ᵥ w = w := fun g w ↦ by
    have h3 : ∀ w : d O → ℂ, ∃ r : ℂ, w = r • Pi.single a 1 := fun w ↦ by
      obtain ⟨c, rfl⟩ := exists_sum_mulVec_eq (R.rep O) (u := Pi.single a 1) (by simp) w
      refine ⟨c.sum fun _ r ↦ r, ?_⟩
      simp only [Finsupp.sum, h1, Finset.sum_smul]
    obtain ⟨r, rfl⟩ := h3 w
    rw [Matrix.mulVec_smul, h1]
  refine ⟨⟨fun i j ↦ ?_⟩, fun g ↦ Matrix.toLin'.injective (LinearMap.ext fun w ↦ ?_)⟩
  · have h3 : ∀ i, i = a := fun i ↦ by
      obtain ⟨c, hc⟩ := exists_sum_mulVec_eq (R.rep O) (u := Pi.single a 1) (by simp)
        (Pi.single i 1)
      by_contra hi
      have h4 := congrFun hc i
      simp [Finsupp.sum, h1, Finset.sum_apply, Pi.single_eq_of_ne hi] at h4
    rw [h3 i, h3 j]
  · rw [Matrix.toLin'_apply, Matrix.toLin'_apply, h2, Matrix.one_mulVec]

/-- A vector that is fixed by the rotations transforms like a representation by the identity. -/
theorem mem_transformsLike_of_forall_eq_one {G H k : Type*} [Group G] [Fintype k] [DecidableEq k]
    [NormedAddCommGroup H] [NormedSpace ℂ H] {U : G → H →L[ℂ] H} {ρ : G →* Matrix k k ℂ}
    (hρ : ∀ g, ρ g = 1) {ψ : H} (hψ : ∀ g, U g ψ = ψ) {u : k → ℂ} (hu : u ≠ 0) :
    ψ ∈ TransformsLike U ρ u := fun c hc ↦ by
  simp only [Finsupp.sum, hρ, Matrix.one_mulVec, hψ, ← Finset.sum_smul] at hc ⊢
  rw [(smul_eq_zero.1 hc).resolve_right hu, zero_smul]

variable [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

omit hl hr hM

private theorem leftRight_left (h : G) :
    (((gaugeLink D).leftRight (h, 1)) : Module.End ℂ (Space D)) = leftHom D h := by
  change leftHom D h * rightHom D 1 = _
  rw [map_one, mul_one]

private theorem leftRight_right (h : G) :
    (((gaugeLink D).leftRight (1, h)) : Module.End ℂ (Space D)) = rightHom D h := by
  change leftHom D 1 * rightHom D h = _
  rw [map_one, one_mul]

include hl hr hM in
/-- **The left end of a chain**: a vertex without charge that is only the source of `f`. -/
theorem rotatesOut_of_forall_dst_ne (hb : IsIrrepBasis R b) (hd : ∀ e', Λ.dst e' ≠ v)
    (hs : ∀ e', Λ.src e' = v ↔ e' = f)
    (hx : ∀ h, ((matter v).charge h).val (bm (x (.inr v)).2) = bm (x (.inr v)).2) :
    RotatesOut R b bm Λ matter v f x := fun h K a q ν ↦ by
  set y := Function.update x (.inl f) ((⟨K, a, q⟩, ν) : (Σ J, d J × d J) × m) with hy
  have hyv : y (.inr v) = x (.inr v) := Function.update_of_ne Sum.inr_ne_inl _ _
  have h1 : ((siteSystem b bm Λ matter).gauge (Pi.mulSingle v h)).val =
      linkAlg V b bm f (leftHom D h) * matterAlg E b bm v ((matter v).charge h).val := by
    rw [← leftRight_left]
    exact (siteSystem b bm Λ matter).gauge_mulSingle_src hd hs h
  rw [← toL2_configBasisL2, gaugeL2, extendL2_toL2 (isL2Bounded_gauge hl hr hM _), h1,
    mul_apply_eq_comp, matterAlg_basis_of_fixed (by rw [hyv]; exact hx h),
    linkAlg_leftHom_basis hb h (Function.update_self _ _ _)]
  simp only [map_sum, map_smul, toL2_configBasisL2, hy, Function.update_idem]

include hl hr hM in
/-- **The right end of a chain**: a vertex without charge that is only the target of `e`. -/
theorem rotatesIn_of_forall_src_ne (hb : IsIrrepBasis R b) (hd : ∀ e', Λ.dst e' = v ↔ e' = e)
    (hs : ∀ e', Λ.src e' ≠ v)
    (hx : ∀ h, ((matter v).charge h).val (bm (x (.inr v)).2) = bm (x (.inr v)).2) :
    RotatesIn R b bm Λ matter v e x := fun h J p c μ ↦ by
  set y := Function.update x (.inl e) ((⟨J, p, c⟩, μ) : (Σ J, d J × d J) × m) with hy
  have hyv : y (.inr v) = x (.inr v) := Function.update_of_ne Sum.inr_ne_inl _ _
  have h1 : ((siteSystem b bm Λ matter).gauge (Pi.mulSingle v h)).val =
      linkAlg V b bm e (rightHom D h) * matterAlg E b bm v ((matter v).charge h).val := by
    rw [← leftRight_right]
    exact (siteSystem b bm Λ matter).gauge_mulSingle_dst hd hs h
  rw [← toL2_configBasisL2, gaugeL2, extendL2_toL2 (isL2Bounded_gauge hl hr hM _), h1,
    mul_apply_eq_comp, matterAlg_basis_of_fixed (by rw [hyv]; exact hx h),
    linkAlg_rightHom_basis hb h (Function.update_self _ _ _)]
  simp only [map_sum, map_smul, toL2_configBasisL2, hy, Function.update_idem]

include hl hr hM in
/-- **The incoming link without flux**: the rotations act on the outgoing link only. -/
theorem rotatesOut_of_isTrivial (hb : IsIrrepBasis R b) (hv : IsInnerVertex Λ v e f)
    (hO : IsTrivialIrrep R (x (.inl e)).1.1)
    (hx : ∀ h, ((matter v).charge h).val (bm (x (.inr v)).2) = bm (x (.inr v)).2) :
    RotatesOut R b bm Λ matter v f x := fun h K a q ν ↦ by
  obtain ⟨⟨⟨O, p, c⟩, μ⟩, he⟩ : ∃ k, k = x (.inl e) := ⟨_, rfl⟩
  rw [← he] at hO
  have := hO.subsingleton
  have hef : (.inl e : E ⊕ V) ≠ .inl f := fun h ↦ hv.ne (Sum.inl_injective h)
  set y := Function.update x (.inl f) ((⟨K, a, q⟩, ν) : (Σ J, d J × d J) × m) with hy
  have hyv : y (.inr v) = x (.inr v) := Function.update_of_ne Sum.inr_ne_inl _ _
  have hye : y (.inl e) = (⟨O, p, c⟩, μ) := (Function.update_of_ne hef _ _).trans he.symm
  rw [← toL2_configBasisL2, gaugeL2, extendL2_toL2 (isL2Bounded_gauge hl hr hM _),
    gauge_mulSingle_basis hb hv h hye (Function.update_self _ _ _) (by rw [hyv]; exact hx h)]
  simp only [map_sum, map_smul, toL2_configBasisL2]
  refine Finset.sum_congr rfl fun a' _ ↦ ?_
  rw [Fintype.sum_eq_single c fun c' hc' ↦ (hc' (Subsingleton.elim _ _)).elim, hO.rep_eq,
    Matrix.one_apply_eq, star_one, mul_one]
  congr 2
  rw [hy, Function.update_idem, Function.update_eq_self_iff, Function.update_of_ne hef]
  exact he

include hl hr hM in
/-- **The outgoing link without flux**: the rotations act on the incoming link only. -/
theorem rotatesIn_of_isTrivial (hb : IsIrrepBasis R b) (hv : IsInnerVertex Λ v e f)
    (hO : IsTrivialIrrep R (x (.inl f)).1.1)
    (hx : ∀ h, ((matter v).charge h).val (bm (x (.inr v)).2) = bm (x (.inr v)).2) :
    RotatesIn R b bm Λ matter v e x := fun h J p c μ ↦ by
  obtain ⟨⟨⟨O, a, q⟩, ν⟩, hf⟩ : ∃ k, k = x (.inl f) := ⟨_, rfl⟩
  rw [← hf] at hO
  have := hO.subsingleton
  have hef : (.inl f : E ⊕ V) ≠ .inl e := fun h ↦ hv.ne (Sum.inl_injective h).symm
  set y := Function.update x (.inl e) ((⟨J, p, c⟩, μ) : (Σ J, d J × d J) × m) with hy
  have hyv : y (.inr v) = x (.inr v) := Function.update_of_ne Sum.inr_ne_inl _ _
  have hyf : y (.inl f) = (⟨O, a, q⟩, ν) := (Function.update_of_ne hef _ _).trans hf.symm
  rw [← toL2_configBasisL2, gaugeL2, extendL2_toL2 (isL2Bounded_gauge hl hr hM _),
    gauge_mulSingle_basis (x := y) hb hv h (Function.update_self _ _ _) hyf
      (by rw [hyv]; exact hx h)]
  simp only [map_sum, map_smul, toL2_configBasisL2]
  rw [Fintype.sum_eq_single a fun a' ha' ↦ (ha' (Subsingleton.elim _ _)).elim, hO.rep_eq,
    Matrix.one_apply_eq]
  refine Finset.sum_congr rfl fun c' _ ↦ ?_
  rw [one_mul]
  congr 2
  rw [← hyf, Function.update_eq_self, hy, Function.update_idem]

end MatterSites

end YangMills

end LGT

end
