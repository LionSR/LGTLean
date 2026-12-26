/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.PartialRotationSchur
import LGTLean.Models.YangMills.StringFlux

/-!
# Two colour indices at a vertex

The rotation at a vertex `v`, restricted to a set `Y` of links and vertices, acts on the colour
indices at `v`: the first index of an outgoing link, the second one of an incoming link, and the
state of the matter at `v`. Such an index is described by a site `u`, a family `ι` of states of the
site and a representation `B` (`LGT.YangMills.MatterSites.IsLeg`). For the matter the states
transform into each other by `LGT.YangMills.MatterSites.IsMatterClass`, for example the states with
one quark, or with one hole.

Let two of the indices in `Y` be in the representations `B₁` and `B₂`, and let the other sites be
neutral. If a state is invariant under the rotations at `v`, then its values as a function of the
two indices form an intertwiner of `B₁` and the complex conjugate of `B₂`
(`LGT.YangMills.MatterSites.pair_matrix_eq`). For irreducible representations

* `LGT.YangMills.MatterSites.nonempty_equiv_of_mul_eq`: an intertwiner that is not zero gives an
  equivalence;
* `LGT.YangMills.MatterSites.cross_eq`: two intertwiners are proportional, `F w F' w' = F w' F' w`.
-/

open Matrix ManyBody Module LGT.CompactGroup LGT.ProductVacuum LGT.FluxTail
open scoped TensorProduct lp InnerProductSpace ComplexOrder

noncomputable section

namespace LGT

namespace YangMills

namespace MatterSites

open RepFunctions GaugeSystem

/-! ### Intertwiners -/

section Schur

variable {G M N : Type*} [Group G] [Fintype M] [DecidableEq M] [Fintype N] [DecidableEq N]
  {A : G →* Matrix M M ℂ} {B : G →* Matrix N N ℂ}

@[simp]
theorem conjRep_apply (A : G →* Matrix M M ℂ) (g : G) (i j : M) :
    conjRep A g i j = star (A g i j) := rfl

@[simp]
theorem conjRep_conjRep (A : G →* Matrix M M ℂ) : conjRep (conjRep A) = A :=
  MonoidHom.ext fun _ ↦ Matrix.ext fun _ _ ↦ star_star _

theorem conjRep_mem_unitaryGroup (hA : ∀ g, A g ∈ unitaryGroup M ℂ) (g : G) :
    conjRep A g ∈ unitaryGroup M ℂ := by
  have h1 : conjRep A g * star (conjRep A g) = 1 := by
    have h2 := Matrix.mem_unitaryGroup_iff.1 (hA g)
    ext i j
    have h3 := congrArg star (congrFun (congrFun h2 i) j)
    simp only [Matrix.mul_apply, star_sum, star_mul', Matrix.star_apply, conjRep_apply] at h3 ⊢
    rw [h3]
    simp only [Matrix.one_apply]
    split_ifs <;> simp
  exact Matrix.mem_unitaryGroup_iff.2 h1

/-- The complex conjugate of an irreducible unitary representation is irreducible. -/
theorem isIrreducible_conjRep (hA : ∀ g, A g ∈ unitaryGroup M ℂ)
    (h : (mulVecRepresentation A).IsIrreducible) :
    (mulVecRepresentation (conjRep A)).IsIrreducible := by
  have : Nonempty M := nonempty_of_isIrreducible A h
  refine isIrreducible_of_forall_commute _ (conjRep_mem_unitaryGroup hA) fun X hX ↦ ?_
  have h1 : ∀ g, A g * X.map star = X.map star * A g := fun g ↦ by
    ext i j
    have h2 := congrArg star (congrFun (congrFun (hX g) i) j)
    simpa [Matrix.mul_apply] using h2
  obtain ⟨c, hc⟩ := FiniteFourier.mem_range_scalar_of_isIrreducible A h1
  refine ⟨star c, ?_⟩
  ext i j
  have h2 := congrArg star (congrFun (congrFun hc i) j)
  simp only [Matrix.map_apply, star_star] at h2
  rw [← h2, scalar_apply, scalar_apply, diagonal_apply, diagonal_apply]
  split_ifs <;> simp

/-- An intertwiner that is not zero gives an equivalence. -/
theorem nonempty_equiv_of_mul_eq (hA : (mulVecRepresentation A).IsIrreducible)
    (hB : (mulVecRepresentation B).IsIrreducible) {F : Matrix N M ℂ}
    (hF : ∀ g, B g * F = F * A g) (h0 : F ≠ 0) :
    Nonempty ((mulVecRepresentation A).Equiv (mulVecRepresentation B)) := by
  by_contra h
  rw [not_nonempty_iff] at h
  exact h0 (FiniteFourier.eq_zero_of_isEmpty_equiv A B hF)

/-- **Two intertwiners of irreducible unitary representations are proportional.** -/
theorem cross_eq (hA : (mulVecRepresentation A).IsIrreducible)
    (hB : (mulVecRepresentation B).IsIrreducible) (hAu : ∀ g, A g ∈ unitaryGroup M ℂ)
    (hBu : ∀ g, B g ∈ unitaryGroup N ℂ) {F F' : Matrix N M ℂ}
    (hF : ∀ g, B g * F = F * A g) (hF' : ∀ g, B g * F' = F' * A g) (i i' : N) (j j' : M) :
    F i j * F' i' j' = F i' j' * F' i j := by
  -- the adjoint of an intertwiner
  have hstar : ∀ g, A g * F'ᴴ = F'ᴴ * B g := fun g ↦ by
    have h1 := congrArg conjTranspose (hF' g⁻¹)
    rw [conjTranspose_mul, conjTranspose_mul, B.map_inv_eq_star (hBu g), A.map_inv_eq_star (hAu g),
      star_eq_conjTranspose, star_eq_conjTranspose, conjTranspose_conjTranspose,
      conjTranspose_conjTranspose] at h1
    exact h1.symm
  obtain ⟨s, hs⟩ := FiniteFourier.mem_range_scalar_of_isIrreducible B (X := F' * F'ᴴ) fun g ↦ by
    rw [← Matrix.mul_assoc, hF', Matrix.mul_assoc, hstar, Matrix.mul_assoc]
  obtain ⟨t, ht⟩ := FiniteFourier.mem_range_scalar_of_isIrreducible A (X := F'ᴴ * F) fun g ↦ by
    rw [← Matrix.mul_assoc, hstar, Matrix.mul_assoc, hF, Matrix.mul_assoc]
  have h1 : s • F = t • F' := by
    have h2 : F' * F'ᴴ * F = F' * (F'ᴴ * F) := Matrix.mul_assoc _ _ _
    rw [← hs, ← ht, scalar_apply, scalar_apply, ← smul_one_eq_diagonal, ← smul_one_eq_diagonal,
      Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one] at h2
    exact h2
  by_cases hs0 : s = 0
  · have h3 : F' * F'ᴴ = 0 := by
      rw [← hs, hs0, map_zero]
    have h4 : F' = 0 := Matrix.self_mul_conjTranspose_eq_zero.1 h3
    simp [h4]
  · have h3 : ∀ i j, F i j = t / s * F' i j := fun i j ↦ by
      have h4 := congrFun (congrFun h1 i) j
      simp only [Matrix.smul_apply, smul_eq_mul] at h4
      field_simp
      linear_combination h4
    rw [h3, h3]
    ring

end Schur

/-! ### The indices at a vertex -/

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  [TopologicalSpace G]
  {ι : Type*} {d : ι → Type*} [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] {R : IrrepFamily G d}
  {m : Type*} {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm] {V E : Type*} [DecidableEq V]
  [DecidableEq E] [Fintype V] [Fintype E]
  {b : Module.Basis (Σ J, d J × d J) ℂ (Space D)} {bm : Module.Basis m ℂ Mm} {Λ : Lattice V E}
  {matter : V → Matter D (Module.End ℂ Mm)} {v : V} {e f : E} {Y : Finset (E ⊕ V)}
  {x y : E ⊕ V → (Σ J, d J × d J) × m} {J K : ι} {o : Σ J, d J × d J}
  {N M : Type*} [Fintype N] [DecidableEq N]
  [Fintype M] [DecidableEq M] {u w : E ⊕ V}

variable (b bm Λ matter) in
/-- **An index at the vertex `v`**: the rotation at `v` acts on the states `ι a` of the site `u` by
the matrices `B`. -/
def IsLeg (v : V) (u : E ⊕ V) (ι : N → (Σ J, d J × d J) × m) (B : G →* Matrix N N ℂ) : Prop :=
  ∀ (h : G) (x : E ⊕ V → (Σ J, d J × d J) × m) (a : N), x u = ι a →
    partialL2 b bm Λ matter {u} (Pi.mulSingle v h) (ketL2 x) =
      ∑ a', B h a' a • ketL2 (Function.update x u (ι a'))

variable (bm) in
/-- The states `q a` of the matter transform into each other by the matrices `B`. -/
def IsMatterClass (Q : Matter D (Module.End ℂ Mm)) (q : N → m) (B : G →* Matrix N N ℂ) : Prop :=
  ∀ h a, (Q.charge h).val (bm (q a)) = ∑ a', B h a' a • bm (q a')

variable (hl : ∀ g, IsAdjoint b (leftHom D g) (leftHom D g⁻¹))
  (hr : ∀ g, IsAdjoint b (rightHom D g) (rightHom D g⁻¹))
  (hM : ∀ v, IsUnitaryMatter bm (matter v))
include hl hr hM

omit [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] [TopologicalSpace G] in
/-- The matter at the vertex. -/
theorem isLeg_matter {q : N → m} {B : G →* Matrix N N ℂ}
    (hq : IsMatterClass bm (matter v) q B) (k : Σ J, d J × d J) :
    IsLeg b bm Λ matter v (.inr v) (fun a ↦ (k, q a)) B := by
  intro h x a hx
  rw [← toL2_configBasisL2, partialL2, extendL2_toL2 (isL2Bounded_partialEnd hl hr hM _ _),
    partialEnd_inr, Pi.mulSingle_eq_same, matterAlg, AlgHom.comp_apply, siteAction_basis, hx,
    Module.Basis.tensorProduct_apply]
  change toL2 _ (placeSite _ _ _ (b k ⊗ₜ[ℂ] ((matter v).charge h).val (bm (q a)))) = _
  rw [hq h a, TensorProduct.tmul_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun a' _ ↦ ?_
  rw [TensorProduct.tmul_smul, map_smul, map_smul, ← Module.Basis.tensorProduct_apply,
    placeSite_basis, toL2_configBasisL2]

variable [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- The first index of an outgoing link. -/
theorem isLeg_out (hb : IsIrrepBasis R b) (hf : Λ.src f = v) (hf' : Λ.dst f ≠ v) (q : d K)
    (ν : m) : IsLeg b bm Λ matter v (.inl f) (fun a ↦ (⟨K, a, q⟩, ν)) (R.rep K) := by
  intro h x a hx
  have h1 := partialL2_ketL2_out (matter := matter) (bm := bm) (x := x) hl hr hM hb
    (Finset.mem_singleton_self (.inl f : E ⊕ V)) hf hf' ⟨fun e he he' ↦ (he' he).elim,
      fun h ↦ by simp at h⟩ h a q ν
  have h2 : x (.inl f) = (⟨K, a, q⟩, ν) := hx
  rwa [← h2, Function.update_eq_self] at h1

/-- The second index of an incoming link. -/
theorem isLeg_in (hb : IsIrrepBasis R b) (he : Λ.dst e = v) (he' : Λ.src e ≠ v) (p : d J)
    (ν : m) : IsLeg b bm Λ matter v (.inl e) (fun c ↦ (⟨J, p, c⟩, ν)) (conjRep (R.rep J)) := by
  intro h x c hx
  have h1 := partialL2_ketL2_in (matter := matter) (bm := bm) (x := x) hl hr hM hb
    (Finset.mem_singleton_self (.inl e : E ⊕ V)) he he' ⟨fun e he he' ↦ (he' he).elim,
      fun h ↦ by simp at h⟩ h p c ν
  have h2 : x (.inl e) = (⟨J, p, c⟩, ν) := hx
  rwa [← h2, Function.update_eq_self] at h1

omit [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
private theorem partialL2_erase (hu : u ∈ Y) (g : V → G)
    (ψ : ConfigL2 (E ⊕ V) ((Σ J, d J × d J) × m)) :
    partialL2 b bm Λ matter Y g ψ =
      partialL2 b bm Λ matter {u} g (partialL2 b bm Λ matter (Y.erase u) g ψ) := by
  rw [← mul_apply_eq_comp, ← partialL2_union hl hr hM (by simp), ← Finset.insert_eq,
    Finset.insert_erase hu]

/-- **The rotation of one index.** -/
theorem partialL2_ketL2_leg (hb : IsIrrepBasis R b) (hu : u ∈ Y)
    {ι₁ : N → (Σ J, d J × d J) × m} {B₁ : G →* Matrix N N ℂ}
    (h₁ : IsLeg b bm Λ matter v u ι₁ B₁)
    (hn : IsNeutralAt R bm Λ matter v (Y.erase u) ∅ x) (h : G) (a : N) :
    partialL2 b bm Λ matter Y (Pi.mulSingle v h) (ketL2 (Function.update x u (ι₁ a))) =
      ∑ a', B₁ h a' a • ketL2 (Function.update x u (ι₁ a')) := by
  rw [partialL2_erase hl hr hM hu, partialL2_ketL2_neutral hl hr hM hb (hn.congr
    (fun s hs _ ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hs)])
    fun hs ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hs)]),
    h₁ h _ a (Function.update_self _ _ _)]
  simp only [Function.update_idem]

/-- **The rotation of two indices.** -/
theorem partialL2_ketL2_legs (hb : IsIrrepBasis R b) (hu : u ∈ Y) (hw : w ∈ Y) (huw : u ≠ w)
    {ι₁ : N → (Σ J, d J × d J) × m} {ι₂ : M → (Σ J, d J × d J) × m} {B₁ : G →* Matrix N N ℂ}
    {B₂ : G →* Matrix M M ℂ} (h₁ : IsLeg b bm Λ matter v u ι₁ B₁)
    (h₂ : IsLeg b bm Λ matter v w ι₂ B₂)
    (hn : IsNeutralAt R bm Λ matter v ((Y.erase u).erase w) ∅ x) (h : G) (a : N) (c : M) :
    partialL2 b bm Λ matter Y (Pi.mulSingle v h)
        (ketL2 (Function.update (Function.update x w (ι₂ c)) u (ι₁ a))) =
      ∑ a', ∑ c', (B₁ h a' a * B₂ h c' c) •
        ketL2 (Function.update (Function.update x w (ι₂ c')) u (ι₁ a')) := by
  have h3 := partialL2_ketL2_leg (x := Function.update x u (ι₁ a)) hl hr hM hb
    (Finset.mem_erase.2 ⟨huw.symm, hw⟩) h₂ (hn.congr
      (fun s hs _ ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hs))])
      fun hs ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hs))]) h c
  rw [Function.update_comm huw.symm, partialL2_erase hl hr hM hu, h3, map_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun c' _ ↦ ?_
  rw [map_smul, h₁ h _ a (by rw [Function.update_of_ne huw, Function.update_self]),
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun a' _ ↦ ?_
  rw [smul_smul, mul_comm, Function.update_comm huw, Function.update_idem]

omit [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
private theorem star_partialL2_single (h : G) :
    star (partialL2 b bm Λ matter Y (Pi.mulSingle v h)) =
      partialL2 b bm Λ matter Y (Pi.mulSingle v h⁻¹) := by
  rw [star_partialL2 hl hr hM, Pi.mulSingle_inv]

section Fixed

variable {ψ φ : ConfigL2 (E ⊕ V) ((Σ J, d J × d J) × m)}
  (hψ : ∀ h, partialL2 b bm Λ matter Y (Pi.mulSingle v h) ψ = ψ)
include hψ

/-- **The values of an invariant state** as a function of one index. -/
theorem leg_matrix_eq (hb : IsIrrepBasis R b) (hO : IsTrivialIrrep R o.1) (hu : u ∈ Y)
    {ι₁ : N → (Σ J, d J × d J) × m} {B₁ : G →* Matrix N N ℂ}
    (hB₁ : ∀ g, B₁ g ∈ unitaryGroup N ℂ) (h₁ : IsLeg b bm Λ matter v u ι₁ B₁)
    (hn : IsNeutralAt R bm Λ matter v (Y.erase u) ∅ x) (g : G) :
    B₁ g * Matrix.of (fun a (_ : d o.1) ↦ ψ (Function.update x u (ι₁ a))) =
      Matrix.of (fun a _ ↦ ψ (Function.update x u (ι₁ a))) * R.rep o.1 g := by
  refine matrix_mul_eq_of_fixed (y := fun a _ ↦ Function.update x u (ι₁ a))
    (star_partialL2_single (Λ := Λ) hl hr hM) (R.unitary o.1) hB₁ hψ (fun g a c ↦ ?_) g
  rw [partialL2_ketL2_leg hl hr hM hb hu h₁ hn]
  refine Finset.sum_congr rfl fun a' _ ↦ ?_
  rw [hO.rep_eq, Finset.sum_eq_single c (fun c' _ hc ↦ by
    rw [Matrix.one_apply_ne hc, star_zero, mul_zero, zero_smul])
    fun h ↦ (h (Finset.mem_univ c)).elim, Matrix.one_apply_eq, star_one, mul_one]

/-- **The values of an invariant state** as a function of two indices form an intertwiner. -/
theorem pair_matrix_eq (hb : IsIrrepBasis R b) (hu : u ∈ Y) (hw : w ∈ Y) (huw : u ≠ w)
    {ι₁ : N → (Σ J, d J × d J) × m} {ι₂ : M → (Σ J, d J × d J) × m} {B₁ : G →* Matrix N N ℂ}
    {B₂ : G →* Matrix M M ℂ} (hB₁ : ∀ g, B₁ g ∈ unitaryGroup N ℂ)
    (hB₂ : ∀ g, B₂ g ∈ unitaryGroup M ℂ) (h₁ : IsLeg b bm Λ matter v u ι₁ B₁)
    (h₂ : IsLeg b bm Λ matter v w ι₂ B₂)
    (hn : IsNeutralAt R bm Λ matter v ((Y.erase u).erase w) ∅ x) (g : G) :
    B₁ g * Matrix.of (fun a c ↦ ψ (Function.update (Function.update x w (ι₂ c)) u (ι₁ a))) =
      Matrix.of (fun a c ↦ ψ (Function.update (Function.update x w (ι₂ c)) u (ι₁ a))) *
        conjRep B₂ g := by
  refine matrix_mul_eq_of_fixed
    (y := fun a c ↦ Function.update (Function.update x w (ι₂ c)) u (ι₁ a))
    (star_partialL2_single (Λ := Λ) hl hr hM) (conjRep_mem_unitaryGroup hB₂) hB₁ hψ
    (fun g a c ↦ ?_) g
  rw [partialL2_ketL2_legs hl hr hM hb hu hw huw h₁ h₂ hn]
  simp only [conjRep_apply, star_star]

end Fixed

end MatterSites

end YangMills

end LGT

end
