/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.ChargedVertex
import LGTLean.Models.YangMills.PartialRotation

/-!
# Schur's lemma at a vertex for the part of the gauge transformations on a set of sites

Let `Y` be a set of sites, and let the rotation at a vertex `v`, restricted to `Y`
(`LGT.YangMills.MatterSites.partialL2`), act in a configuration on the colours of one link or of two
links only, because the other links of `Y` at `v` have no flux and the matter is in an invariant
state. The state outside `Y` is arbitrary.

* `LGT.YangMills.MatterSites.apply_out`, `LGT.YangMills.MatterSites.apply_in`: an operator that
  commutes with the restricted rotations does not change the representation on a single link at `v`,
  nor its colour at `v`, and its matrix elements do not depend on this colour.
* `LGT.YangMills.MatterSites.apply_pair`: in a state that the restricted rotations fix the two links
  at `v` carry the same representation, and their colours at `v` form a singlet.
-/

open Matrix ManyBody Module LGT.CompactGroup LGT.ProductVacuum
open scoped TensorProduct lp InnerProductSpace

noncomputable section

namespace LGT

namespace YangMills

namespace MatterSites

open RepFunctions GaugeSystem

/-! ### Intertwiners from unitary operators -/

section Abstract

variable {G X M N : Type*} [Group G] [Fintype M] [DecidableEq M] [Fintype N] [DecidableEq N]
  {U : G → ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} {T : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} {A : G →* Matrix M M ℂ}
  {B : G →* Matrix N N ℂ} {y : M → X} {x : N → X}

private theorem apply_eq_inner (hU : ∀ g, star (U g) = U g⁻¹) (g : G) (φ : ℓ²(X, ℂ)) (z : X) :
    U g φ z = ⟪U g⁻¹ (ketL2 z), φ⟫_ℂ := by
  rw [← hU, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left,
    inner_ketL2]

private theorem star_inv_entry (hB : ∀ g, B g ∈ unitaryGroup N ℂ) (g : G) (i j : N) :
    star (B g⁻¹ i j) = B g j i := by
  rw [map_inv_apply_eq_star _ (hB g), star_star]

/-- The matrix of an operator that commutes with the rotations is an intertwiner. -/
theorem mul_matrix_eq (hU : ∀ g, star (U g) = U g⁻¹) (hB : ∀ g, B g ∈ unitaryGroup N ℂ)
    (hT : ∀ g, Commute T (U g)) (hy : ∀ g a, U g (ketL2 (y a)) = ∑ a', A g a' a • ketL2 (y a'))
    (hx : ∀ g a, U g (ketL2 (x a)) = ∑ a', B g a' a • ketL2 (x a')) (g : G) :
    B g * Matrix.of (fun i j ↦ T (ketL2 (y j)) (x i)) =
      Matrix.of (fun i j ↦ T (ketL2 (y j)) (x i)) * A g := by
  ext i j
  have h1 := congrArg (fun φ : ℓ²(X, ℂ) ↦ φ (x i)) (DFunLike.congr_fun (hT g).eq (ketL2 (y j)))
  change T (U g _) _ = U g (T _) _ at h1
  rw [apply_eq_inner hU, hx, sum_inner, hy, map_sum, lp.coeFn_sum, Finset.sum_apply] at h1
  simp only [inner_smul_left, inner_ketL2, map_smul, lp.coeFn_smul, Pi.smul_apply,
    smul_eq_mul] at h1
  rw [Matrix.mul_apply, Matrix.mul_apply]
  refine Eq.trans (Finset.sum_congr rfl fun k _ ↦ ?_) (h1.symm.trans
    (Finset.sum_congr rfl fun k _ ↦ ?_))
  · rw [← star_inv_entry hB g k i]; rfl
  · rw [Matrix.of_apply, mul_comm]

/-- The same for rotations by the complex conjugate representations. -/
theorem mul_matrix_eq_star (hU : ∀ g, star (U g) = U g⁻¹) (hB : ∀ g, B g ∈ unitaryGroup N ℂ)
    (hT : ∀ g, Commute T (U g))
    (hy : ∀ g a, U g (ketL2 (y a)) = ∑ a', star (A g a' a) • ketL2 (y a'))
    (hx : ∀ g a, U g (ketL2 (x a)) = ∑ a', star (B g a' a) • ketL2 (x a')) (g : G) :
    B g * Matrix.of (fun i j ↦ star (T (ketL2 (y j)) (x i))) =
      Matrix.of (fun i j ↦ star (T (ketL2 (y j)) (x i))) * A g := by
  ext i j
  have h1 := congrArg (fun φ : ℓ²(X, ℂ) ↦ star (φ (x i)))
    (DFunLike.congr_fun (hT g).eq (ketL2 (y j)))
  change star (T (U g _) _) = star (U g (T _) _) at h1
  rw [apply_eq_inner hU, hx, sum_inner, hy, map_sum, lp.coeFn_sum, Finset.sum_apply] at h1
  simp only [inner_smul_left, inner_ketL2, map_smul, lp.coeFn_smul, Pi.smul_apply,
    smul_eq_mul, star_sum, star_mul', star_star] at h1
  rw [Matrix.mul_apply, Matrix.mul_apply]
  refine Eq.trans (Finset.sum_congr rfl fun k _ ↦ ?_) (h1.symm.trans
    (Finset.sum_congr rfl fun k _ ↦ ?_))
  · rw [← star_inv_entry hB g k i, Matrix.of_apply]
    simp [mul_comm]
  · rw [Matrix.of_apply, mul_comm]

/-- The values of a vector that the rotations fix form an intertwiner. -/
theorem matrix_mul_eq_of_fixed {ψ : ℓ²(X, ℂ)} {y : N → M → X} (hU : ∀ g, star (U g) = U g⁻¹)
    (hA : ∀ g, A g ∈ unitaryGroup M ℂ) (hB : ∀ g, B g ∈ unitaryGroup N ℂ)
    (hψ : ∀ g, U g ψ = ψ) (hy : ∀ g a c, U g (ketL2 (y a c)) =
      ∑ a', ∑ c', (B g a' a * star (A g c' c)) • ketL2 (y a' c')) (g : G) :
    B g * Matrix.of (fun a c ↦ ψ (y a c)) = Matrix.of (fun a c ↦ ψ (y a c)) * A g := by
  have h1 : Matrix.of (fun a c ↦ ψ (y a c)) =
      B g * Matrix.of (fun a c ↦ ψ (y a c)) * (A g)ᴴ := by
    ext a c
    have h2 : ψ (y a c) = ⟪U g⁻¹ (ketL2 (y a c)), ψ⟫_ℂ := by rw [← apply_eq_inner hU, hψ]
    rw [Matrix.of_apply, h2, hy, sum_inner, Matrix.mul_apply]
    simp only [sum_inner, inner_smul_left, inner_ketL2, Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c' _ ↦ Finset.sum_congr rfl fun a' _ ↦ ?_
    have h3 : A g⁻¹ c' c = star (A g c c') := by rw [← star_inv_entry hA g c' c, star_star]
    have h4 : starRingEnd ℂ (B g⁻¹ a' a) = B g a a' := star_inv_entry hB g a' a
    rw [conjTranspose_apply, map_mul, h4, h3, star_star, Matrix.of_apply]
    change _ * star (A g c c') * _ = _
    ring
  have h2 : (A g)ᴴ * A g = 1 := Matrix.mem_unitaryGroup_iff'.1 (hA g)
  conv_rhs => rw [h1]
  rw [Matrix.mul_assoc, h2, Matrix.mul_one]

end Abstract

/-! ### The restricted rotations at a vertex -/

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  [TopologicalSpace G]
  {ι : Type*} {d : ι → Type*} [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] {R : IrrepFamily G d}
  {m : Type*} {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm] {V E : Type*} [DecidableEq V]
  [DecidableEq E] [Fintype V] [Fintype E]
  {b : Module.Basis (Σ J, d J × d J) ℂ (Space D)} {bm : Module.Basis m ℂ Mm} {Λ : Lattice V E}
  {matter : V → Matter D (Module.End ℂ Mm)} {v : V} {e f : E} {Y : Finset (E ⊕ V)}
  {x y : E ⊕ V → (Σ J, d J × d J) × m} {J K : ι}

variable (R bm Λ matter) in
/-- **The sites of `Y` other than those of `S` are neutral at the vertex `v`**: the links at `v`
have no flux and the matter is in an invariant state. -/
structure IsNeutralAt (v : V) (Y S : Finset (E ⊕ V)) (x : E ⊕ V → (Σ J, d J × d J) × m) :
    Prop where
  link : ∀ e, .inl e ∈ Y → .inl e ∉ S → Λ.src e = v ∨ Λ.dst e = v →
    IsTrivialIrrep R (x (.inl e)).1.1
  matter : .inr v ∈ Y → ∀ h, ((matter v).charge h).val (bm (x (.inr v)).2) = bm (x (.inr v)).2

omit [DecidableEq E] [DecidableEq V] [Fintype V] [Fintype E] in
theorem IsNeutralAt.congr {S : Finset (E ⊕ V)} (h : IsNeutralAt R bm Λ matter v Y S x)
    (hxy : ∀ s ∈ Y, s ∉ S → (x s).1.1 = (y s).1.1)
    (hxy' : .inr v ∈ Y → (x (.inr v)).2 = (y (.inr v)).2) :
    IsNeutralAt R bm Λ matter v Y S y where
  link e he he' hv := by rw [← hxy _ he he']; exact h.link e he he' hv
  matter hv := by rw [← hxy' hv]; exact h.matter hv

variable (hl : ∀ g, IsAdjoint b (leftHom D g) (leftHom D g⁻¹))
  (hr : ∀ g, IsAdjoint b (rightHom D g) (rightHom D g⁻¹))
  (hM : ∀ v, IsUnitaryMatter bm (matter v))
  [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

include hl hr hM

/-- The restricted rotation fixes a neutral configuration. -/
theorem partialL2_ketL2_neutral (hb : IsIrrepBasis R b)
    (hx : IsNeutralAt R bm Λ matter v Y ∅ x) (h : G) :
    partialL2 b bm Λ matter Y (Pi.mulSingle v h) (ketL2 x) = ketL2 x := by
  refine partialL2_ketL2_of_fixed hl hr hM (fun e he ↦ ?_) fun w hw ↦ ?_
  · obtain ⟨⟨⟨K, a, q⟩, ν⟩, hf⟩ : ∃ k, k = x (.inl e) := ⟨_, rfl⟩
    by_cases hv : Λ.src e = v ∨ Λ.dst e = v
    · have hO := hx.link e he (Finset.notMem_empty _) hv
      rw [← hf] at hO
      have := hO.subsingleton
      have h1 : ∀ g, linkAlg V b bm e (leftHom D g) (configBasisL2 _ _ x) =
          configBasisL2 _ _ x := fun g ↦ by
        rw [linkAlg_leftHom_basis hb g hf.symm, Fintype.sum_eq_single a fun a' ha' ↦
          (ha' (Subsingleton.elim _ _)).elim, hO.rep_eq, Matrix.one_apply_eq, one_smul, hf,
          Function.update_eq_self]
      have h2 : ∀ g, linkAlg V b bm e (rightHom D g) (configBasisL2 _ _ x) =
          configBasisL2 _ _ x := fun g ↦ by
        rw [linkAlg_rightHom_basis hb g hf.symm, Fintype.sum_eq_single q fun a' ha' ↦
          (ha' (Subsingleton.elim _ _)).elim, hO.rep_eq, Matrix.one_apply_eq, star_one, one_smul,
          hf, Function.update_eq_self]
      rw [map_mul, mul_apply_eq_comp, h2, h1]
    · push Not at hv
      rw [Pi.mulSingle_eq_of_ne hv.1, Pi.mulSingle_eq_of_ne hv.2, map_one, map_one, one_mul,
        map_one]
      rfl
  · by_cases hv : w = v
    · subst hv
      rw [Pi.mulSingle_eq_same]
      exact matterAlg_basis_of_fixed (hx.matter hw h)
    · rw [Pi.mulSingle_eq_of_ne hv, map_one, Units.val_one, map_one]
      rfl

/-- The rotation of a single outgoing link. -/
private theorem partialL2_single_out (hb : IsIrrepBasis R b) (hf : Λ.src f = v)
    (hf' : Λ.dst f ≠ v) (h : G) {a q : d K} {ν : m} (hx : x (.inl f) = (⟨K, a, q⟩, ν)) :
    partialL2 b bm Λ matter {.inl f} (Pi.mulSingle v h) (ketL2 x) =
      ∑ a', R.rep K h a' a • ketL2 (Function.update x (.inl f) (⟨K, a', q⟩, ν)) := by
  rw [← toL2_configBasisL2, partialL2, extendL2_toL2 (isL2Bounded_partialEnd hl hr hM _ _),
    partialEnd_inl, hf, Pi.mulSingle_eq_same, Pi.mulSingle_eq_of_ne hf', map_one, mul_one,
    linkAlg_leftHom_basis hb h hx]
  simp only [map_sum, map_smul, toL2_configBasisL2]

/-- The rotation of a single incoming link. -/
private theorem partialL2_single_in (hb : IsIrrepBasis R b) (he : Λ.dst e = v)
    (he' : Λ.src e ≠ v) (h : G) {p c : d J} {μ : m} (hx : x (.inl e) = (⟨J, p, c⟩, μ)) :
    partialL2 b bm Λ matter {.inl e} (Pi.mulSingle v h) (ketL2 x) =
      ∑ c', star (R.rep J h c' c) • ketL2 (Function.update x (.inl e) (⟨J, p, c'⟩, μ)) := by
  rw [← toL2_configBasisL2, partialL2, extendL2_toL2 (isL2Bounded_partialEnd hl hr hM _ _),
    partialEnd_inl, he, Pi.mulSingle_eq_same, Pi.mulSingle_eq_of_ne he', map_one, one_mul,
    linkAlg_rightHom_basis hb h hx]
  simp only [map_sum, map_smul, toL2_configBasisL2]

omit [TopologicalSpace G] [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
private theorem partialL2_split {s : E ⊕ V} (hs : s ∈ Y) (g : V → G)
    (ψ : ConfigL2 (E ⊕ V) ((Σ J, d J × d J) × m)) :
    partialL2 b bm Λ matter Y g ψ =
      partialL2 b bm Λ matter {s} g (partialL2 b bm Λ matter (Y.erase s) g ψ) := by
  rw [← mul_apply_eq_comp, ← partialL2_union hl hr hM (by simp), ← Finset.insert_eq,
    Finset.insert_erase hs]

/-- **One outgoing link**: the restricted rotations act on its first colour index. -/
theorem partialL2_ketL2_out (hb : IsIrrepBasis R b) (hfY : .inl f ∈ Y) (hf : Λ.src f = v)
    (hf' : Λ.dst f ≠ v) (hn : IsNeutralAt R bm Λ matter v Y {.inl f} x) (h : G) (a q : d K)
    (ν : m) :
    partialL2 b bm Λ matter Y (Pi.mulSingle v h)
        (ketL2 (Function.update x (.inl f) (⟨K, a, q⟩, ν))) =
      ∑ a', R.rep K h a' a • ketL2 (Function.update x (.inl f) (⟨K, a', q⟩, ν)) := by
  have hn' : IsNeutralAt R bm Λ matter v (Y.erase (.inl f)) ∅
      (Function.update x (.inl f) ((⟨K, a, q⟩, ν) : (Σ J, d J × d J) × m)) :=
    { link := fun e he _ hv ↦ by
        have h1 := Finset.mem_erase.1 he
        rw [Function.update_of_ne h1.1]
        exact hn.link e h1.2 (by simpa using h1.1) hv
      matter := fun hv ↦ by
        rw [Function.update_of_ne Sum.inr_ne_inl]
        exact hn.matter (Finset.mem_erase.1 hv).2 }
  rw [partialL2_split hl hr hM hfY, partialL2_ketL2_neutral hl hr hM hb hn',
    partialL2_single_out hl hr hM hb hf hf' h (Function.update_self _ _ _)]
  simp only [Function.update_idem]

/-- **One incoming link**: the restricted rotations act on its second colour index. -/
theorem partialL2_ketL2_in (hb : IsIrrepBasis R b) (heY : .inl e ∈ Y) (he : Λ.dst e = v)
    (he' : Λ.src e ≠ v) (hn : IsNeutralAt R bm Λ matter v Y {.inl e} x) (h : G) (p c : d J)
    (μ : m) :
    partialL2 b bm Λ matter Y (Pi.mulSingle v h)
        (ketL2 (Function.update x (.inl e) (⟨J, p, c⟩, μ))) =
      ∑ c', star (R.rep J h c' c) • ketL2 (Function.update x (.inl e) (⟨J, p, c'⟩, μ)) := by
  have hn' : IsNeutralAt R bm Λ matter v (Y.erase (.inl e)) ∅
      (Function.update x (.inl e) ((⟨J, p, c⟩, μ) : (Σ J, d J × d J) × m)) :=
    { link := fun e he _ hv ↦ by
        have h1 := Finset.mem_erase.1 he
        rw [Function.update_of_ne h1.1]
        exact hn.link e h1.2 (by simpa using h1.1) hv
      matter := fun hv ↦ by
        rw [Function.update_of_ne Sum.inr_ne_inl]
        exact hn.matter (Finset.mem_erase.1 hv).2 }
  rw [partialL2_split hl hr hM heY, partialL2_ketL2_neutral hl hr hM hb hn',
    partialL2_single_in hl hr hM hb he he' h (Function.update_self _ _ _)]
  simp only [Function.update_idem]

/-- **An incoming and an outgoing link.** -/
theorem partialL2_ketL2_pair (hb : IsIrrepBasis R b) (hef : e ≠ f) (heY : .inl e ∈ Y)
    (hfY : .inl f ∈ Y) (he : Λ.dst e = v) (he' : Λ.src e ≠ v) (hf : Λ.src f = v)
    (hf' : Λ.dst f ≠ v) (hn : IsNeutralAt R bm Λ matter v Y {.inl e, .inl f} x) (h : G)
    (a q : d K) (ν : m) (p c : d J) (μ : m) :
    partialL2 b bm Λ matter Y (Pi.mulSingle v h) (ketL2 (Function.update
        (Function.update x (.inl f) (⟨K, a, q⟩, ν)) (.inl e) (⟨J, p, c⟩, μ))) =
      ∑ a', ∑ c', (R.rep K h a' a * star (R.rep J h c' c)) • ketL2 (Function.update
        (Function.update x (.inl f) (⟨K, a', q⟩, ν)) (.inl e) (⟨J, p, c'⟩, μ)) := by
  have hne : (.inl f : E ⊕ V) ≠ .inl e := fun h ↦ hef (Sum.inl_injective h).symm
  have hn' : IsNeutralAt R bm Λ matter v (Y.erase (.inl f)) {.inl e}
      (Function.update x (.inl f) ((⟨K, a, q⟩, ν) : (Σ J, d J × d J) × m)) :=
    { link := fun e' he1 he2 hv ↦ by
        have h1 := Finset.mem_erase.1 he1
        rw [Function.update_of_ne h1.1]
        refine hn.link e' h1.2 (fun h2 ↦ ?_) hv
        rcases Finset.mem_insert.1 h2 with h2 | h2
        exacts [he2 (Finset.mem_singleton.2 h2), h1.1 (Finset.mem_singleton.1 h2)]
      matter := fun hv ↦ by
        rw [Function.update_of_ne Sum.inr_ne_inl]
        exact hn.matter (Finset.mem_erase.1 hv).2 }
  rw [partialL2_split hl hr hM hfY, partialL2_ketL2_in hl hr hM hb
    (Finset.mem_erase.2 ⟨hne.symm, heY⟩) he he' hn', map_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun c' _ ↦ ?_
  rw [map_smul, partialL2_single_out hl hr hM hb hf hf' h (K := K) (a := a) (q := q) (ν := ν)
    (by rw [Function.update_of_ne hne, Function.update_self]), Finset.smul_sum]
  refine Finset.sum_congr rfl fun a' _ ↦ ?_
  rw [smul_smul, mul_comm, Function.update_comm hne, Function.update_idem,
    Function.update_comm hne.symm]

/-! ### The consequences -/

omit [TopologicalSpace G] [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
/-- The adjoint of a partial rotation at one vertex is the rotation by the inverse. -/
theorem star_partialL2_single (h : G) :
    star (partialL2 b bm Λ matter Y (Pi.mulSingle v h)) =
      partialL2 b bm Λ matter Y (Pi.mulSingle v h⁻¹) := by
  rw [star_partialL2 hl hr hM, Pi.mulSingle_inv]

variable {T : ConfigL2 (E ⊕ V) ((Σ J, d J × d J) × m) →L[ℂ]
  ConfigL2 (E ⊕ V) ((Σ J, d J × d J) × m)}

/-- **An operator at a single outgoing link**: different representations are not connected, and for
equal ones the matrix elements are a multiple of the identity in the colour at `v`. -/
theorem apply_out (hb : IsIrrepBasis R b) (hfY : .inl f ∈ Y) (hf : Λ.src f = v)
    (hf' : Λ.dst f ≠ v) (hx : IsNeutralAt R bm Λ matter v Y {.inl f} x)
    (hy : IsNeutralAt R bm Λ matter v Y {.inl f} y)
    (hT : ∀ h, Commute T (partialL2 b bm Λ matter Y (Pi.mulSingle v h))) :
    (J ≠ K → ∀ (a q : d K) (a' q' : d J) (ν ν' : m),
      T (ketL2 (Function.update y (.inl f) (⟨K, a, q⟩, ν)))
        (Function.update x (.inl f) (⟨J, a', q'⟩, ν')) = 0) ∧
    ∀ (q q' : d K) (ν ν' : m), ∃ z : ℂ, ∀ a a' : d K,
      T (ketL2 (Function.update y (.inl f) (⟨K, a, q⟩, ν)))
        (Function.update x (.inl f) (⟨K, a', q'⟩, ν')) = if a' = a then z else 0 := by
  have key := fun (J K : ι) (q : d K) (q' : d J) (ν ν' : m) ↦
    mul_matrix_eq (A := R.rep K) (B := R.rep J)
      (y := fun a ↦ Function.update y (.inl f) ((⟨K, a, q⟩, ν) : (Σ J, d J × d J) × m))
      (x := fun a ↦ Function.update x (.inl f) ((⟨J, a, q'⟩, ν') : (Σ J, d J × d J) × m))
      (star_partialL2_single hl hr hM (Y := Y)) (R.unitary J) hT
      (fun h a ↦ partialL2_ketL2_out hl hr hM hb hfY hf hf' hy h a q ν)
      (fun h a ↦ partialL2_ketL2_out hl hr hM hb hfY hf hf' hx h a q' ν')
  constructor
  · intro hJK a q a' q' ν ν'
    have := R.irreducible J
    have := R.irreducible K
    have := R.inequivalent hJK.symm
    exact congrFun (congrFun (FiniteFourier.eq_zero_of_isEmpty_equiv (R.rep K) (R.rep J)
      (key J K q q' ν ν')) a') a
  · intro q q' ν ν'
    have := R.irreducible K
    obtain ⟨z, hz⟩ := FiniteFourier.mem_range_scalar_of_isIrreducible (R.rep K)
      (key K K q q' ν ν')
    refine ⟨z, fun a a' ↦ ?_⟩
    have h1 := congrFun (congrFun hz a') a
    rw [scalar_apply, diagonal_apply, Matrix.of_apply] at h1
    exact h1.symm

/-- **An operator at a single incoming link.** -/
theorem apply_in (hb : IsIrrepBasis R b) (heY : .inl e ∈ Y) (he : Λ.dst e = v)
    (he' : Λ.src e ≠ v) (hx : IsNeutralAt R bm Λ matter v Y {.inl e} x)
    (hy : IsNeutralAt R bm Λ matter v Y {.inl e} y)
    (hT : ∀ h, Commute T (partialL2 b bm Λ matter Y (Pi.mulSingle v h))) :
    ∀ (p p' : d K) (ν ν' : m), ∃ z : ℂ, ∀ c c' : d K,
      T (ketL2 (Function.update y (.inl e) (⟨K, p, c⟩, ν)))
        (Function.update x (.inl e) (⟨K, p', c'⟩, ν')) = if c' = c then z else 0 := by
  intro p p' ν ν'
  have := R.irreducible K
  obtain ⟨z, hz⟩ := FiniteFourier.mem_range_scalar_of_isIrreducible (R.rep K)
    (mul_matrix_eq_star (A := R.rep K) (B := R.rep K)
      (y := fun a ↦ Function.update y (.inl e) ((⟨K, p, a⟩, ν) : (Σ J, d J × d J) × m))
      (x := fun a ↦ Function.update x (.inl e) ((⟨K, p', a⟩, ν') : (Σ J, d J × d J) × m))
      (star_partialL2_single hl hr hM (Y := Y)) (R.unitary K) hT
      (fun h a ↦ partialL2_ketL2_in hl hr hM hb heY he he' hy h p a ν)
      (fun h a ↦ partialL2_ketL2_in hl hr hM hb heY he he' hx h p' a ν'))
  refine ⟨star z, fun a a' ↦ ?_⟩
  have h1 := congrArg star (congrFun (congrFun hz a') a)
  rw [scalar_apply, diagonal_apply, Matrix.of_apply, star_star] at h1
  rw [← h1]
  split_ifs <;> simp

/-- **A state that the rotations fix**: the two links carry the same representation, and their
colours at `v` form a singlet. -/
theorem apply_pair (hb : IsIrrepBasis R b) (hef : e ≠ f) (heY : .inl e ∈ Y)
    (hfY : .inl f ∈ Y) (he : Λ.dst e = v) (he' : Λ.src e ≠ v) (hf : Λ.src f = v)
    (hf' : Λ.dst f ≠ v) (hn : IsNeutralAt R bm Λ matter v Y {.inl e, .inl f} x)
    {ψ : ConfigL2 (E ⊕ V) ((Σ J, d J × d J) × m)}
    (hψ : ∀ h, partialL2 b bm Λ matter Y (Pi.mulSingle v h) ψ = ψ) :
    (J ≠ K → ∀ (a q : d K) (p c : d J) (ν μ : m), ψ (Function.update
      (Function.update x (.inl f) (⟨K, a, q⟩, ν)) (.inl e) (⟨J, p, c⟩, μ)) = 0) ∧
    ∀ (q p : d K) (ν μ : m), ∃ z : ℂ, ∀ a c : d K, ψ (Function.update
      (Function.update x (.inl f) (⟨K, a, q⟩, ν)) (.inl e) (⟨K, p, c⟩, μ)) =
        if a = c then z else 0 := by
  have key := fun (J K : ι) (q : d K) (p : d J) (ν μ : m) ↦
    matrix_mul_eq_of_fixed (A := R.rep J) (B := R.rep K) (ψ := ψ)
      (y := fun a c ↦ Function.update (Function.update x (.inl f)
        ((⟨K, a, q⟩, ν) : (Σ J, d J × d J) × m)) (.inl e) (⟨J, p, c⟩, μ))
      (star_partialL2_single hl hr hM (Y := Y)) (R.unitary J) (R.unitary K) hψ
      (fun h a c ↦ partialL2_ketL2_pair hl hr hM hb hef heY hfY he he' hf hf' hn h a q ν p c μ)
  constructor
  · intro hJK a q p c ν μ
    have := R.irreducible J
    have := R.irreducible K
    have := R.inequivalent hJK
    exact congrFun (congrFun (FiniteFourier.eq_zero_of_isEmpty_equiv (R.rep J) (R.rep K)
      (key J K q p ν μ)) a) c
  · intro q p ν μ
    have := R.irreducible K
    obtain ⟨z, hz⟩ := FiniteFourier.mem_range_scalar_of_isIrreducible (R.rep K)
      (key K K q p ν μ)
    refine ⟨z, fun a c ↦ ?_⟩
    have h1 := congrFun (congrFun hz a) c
    rw [scalar_apply, diagonal_apply, Matrix.of_apply] at h1
    exact h1.symm

end MatterSites

end YangMills

end LGT

end
