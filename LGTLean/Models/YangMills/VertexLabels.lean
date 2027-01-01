/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.VertexLegs

/-!
# The representations of the links at a vertex of an invariant state

Let a state be invariant under the rotations at a vertex `v` restricted to a set `X` of links and
vertices, and let `x` be a configuration in it. Then, up to links with the trivial representation
and invariant matter in `X` at `v`,

* a single link in `X` at `v` has the trivial representation
  (`LGT.YangMills.MatterSites.label_out_eq`, `LGT.YangMills.MatterSites.label_in_eq`);
* an incoming and an outgoing link have the same representation
  (`LGT.YangMills.MatterSites.label_in_eq_out`);
* a link next to matter in an irreducible representation `B` has the representation that is
  equivalent to the complex conjugate of `B` if it is outgoing, and to `B` if it is incoming
  (`LGT.YangMills.MatterSites.equiv_out_of_matter`,
  `LGT.YangMills.MatterSites.equiv_in_of_matter`);
* the matter cannot be in a nontrivial irreducible representation without a link
  (`LGT.YangMills.MatterSites.equiv_of_matter`).
-/

open Matrix ManyBody Module LGT.CompactGroup LGT.ProductVacuum LGT.FluxTail
open scoped TensorProduct lp InnerProductSpace ComplexOrder

noncomputable section

namespace LGT

namespace YangMills

namespace MatterSites

open RepFunctions GaugeSystem

/-- Equivalent representations of a family are equal. -/
theorem _root_.LGT.CompactGroup.IrrepFamily.eq_of_equiv {G : Type*} [Group G] [TopologicalSpace G]
    {ι : Type*} {d : ι → Type*} [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)]
    (R : IrrepFamily G d) {J K : ι}
    (h : Nonempty ((mulVecRepresentation (R.rep J)).Equiv (mulVecRepresentation (R.rep K)))) :
    J = K := by
  by_contra hne
  exact (R.inequivalent hne).false h.some

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  [TopologicalSpace G]
  {ι : Type*} {d : ι → Type*} [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] {R : IrrepFamily G d}
  {m : Type*} {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm] {V E : Type*} [DecidableEq V]
  [DecidableEq E] [Fintype V] [Fintype E]
  {b : Module.Basis (Σ J, d J × d J) ℂ (Space D)} {bm : Module.Basis m ℂ Mm} {Λ : Lattice V E}
  {matter : V → Matter D (Module.End ℂ Mm)} {v : V} {e f : E} {X : Finset (E ⊕ V)}
  {x : E ⊕ V → (Σ J, d J × d J) × m} {o : Σ J, d J × d J} {N : Type*} [Fintype N]
  [DecidableEq N] {q : N → m} {B : G →* Matrix N N ℂ} {i : N}
  (hl : ∀ g, IsAdjoint b (leftHom D g) (leftHom D g⁻¹))
  (hr : ∀ g, IsAdjoint b (rightHom D g) (rightHom D g⁻¹))
  (hM : ∀ v, IsUnitaryMatter bm (matter v))
  [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  (hb : IsIrrepBasis R b) (hO : IsTrivialIrrep R o.1)
  {φ : ConfigL2 (E ⊕ V) ((Σ J, d J × d J) × m)}
  (hφ : ∀ h, partialL2 b bm Λ matter X (Pi.mulSingle v h) φ = φ) (hx : φ x ≠ 0)
  (hmat : .inr v ∈ X → ∀ h, ((matter v).charge h).val (bm (x (.inr v)).2) = bm (x (.inr v)).2)
  (hq : IsMatterClass bm (matter v) q B) (hBu : ∀ g, B g ∈ unitaryGroup N ℂ)
  (hBi : (mulVecRepresentation B).IsIrreducible) (hv : .inr v ∈ X) (hi : (x (.inr v)).2 = q i)

include hl hr hM hb hO hφ hx

include hmat in
/-- An outgoing link alone. -/
theorem label_out_eq (hfX : .inl f ∈ X) (hf : Λ.src f = v) (hf' : Λ.dst f ≠ v)
    (h : ∀ e', .inl e' ∈ X → e' ≠ f → Λ.src e' = v ∨ Λ.dst e' = v → (x (.inl e')).1.1 = o.1) :
    (x (.inl f)).1.1 = o.1 := by
  obtain ⟨⟨⟨J, a, c⟩, ν⟩, hJ⟩ : ∃ z, z = x (.inl f) := ⟨_, rfl⟩
  have h1 := leg_matrix_eq (x := x) (Y := X) hl hr hM hφ hb hO hfX (R.unitary J)
    (isLeg_out hl hr hM hb hf hf' c ν)
    { link := fun e' he' _ hv' ↦ by
        have h2 := Finset.mem_erase.1 he'
        rw [h e' h2.2 (fun h3 ↦ h2.1 (by rw [h3])) hv']
        exact hO
      matter := fun hv' ↦ hmat (Finset.mem_of_mem_erase hv') }
  rw [← hJ]
  refine (R.eq_of_equiv (nonempty_equiv_of_mul_eq (R.irreducible o.1) (R.irreducible J) h1
    fun h0 ↦ hx ?_)).symm
  have h2 := congrFun (congrFun h0 a) o.2.1
  rwa [Matrix.of_apply, Matrix.zero_apply, hJ, Function.update_eq_self] at h2

include hmat in
/-- An incoming link alone. -/
theorem label_in_eq (heX : .inl e ∈ X) (he : Λ.dst e = v) (he' : Λ.src e ≠ v)
    (h : ∀ e', .inl e' ∈ X → e' ≠ e → Λ.src e' = v ∨ Λ.dst e' = v → (x (.inl e')).1.1 = o.1) :
    (x (.inl e)).1.1 = o.1 := by
  obtain ⟨⟨⟨J, a, c⟩, ν⟩, hJ⟩ : ∃ z, z = x (.inl e) := ⟨_, rfl⟩
  let F : Matrix (d J) (d o.1) ℂ :=
    Matrix.of fun c' (_ : d o.1) ↦ φ (Function.update x (.inl e) (⟨J, a, c'⟩, ν))
  have h1 : ∀ g, conjRep (R.rep J) g * F = F * R.rep o.1 g :=
    leg_matrix_eq (x := x) (Y := X) hl hr hM hφ hb hO heX
    (conjRep_mem_unitaryGroup (R.unitary J)) (isLeg_in hl hr hM hb he he' a ν)
    { link := fun e' he' _ hv' ↦ by
        have h2 := Finset.mem_erase.1 he'
        rw [h e' h2.2 (fun h3 ↦ h2.1 (by rw [h3])) hv']
        exact hO
      matter := fun hv' ↦ hmat (Finset.mem_of_mem_erase hv') }
  have h2 : ∀ g, R.rep J g * F.map star = F.map star * R.rep o.1 g := fun g ↦ by
    ext i j
    have h4 := congrArg star (congrFun (congrFun (h1 g) i) j)
    simpa [Matrix.mul_apply, hO.rep_eq, Matrix.one_apply] using h4
  rw [← hJ]
  refine (R.eq_of_equiv (nonempty_equiv_of_mul_eq (R.irreducible o.1) (R.irreducible J) h2
    fun h0 ↦ hx ?_)).symm
  have h3 := congrFun (congrFun h0 c) o.2.1
  rw [Matrix.map_apply, Matrix.zero_apply, star_eq_zero] at h3
  change φ (Function.update x (.inl e) (⟨J, a, c⟩, ν)) = 0 at h3
  rwa [hJ, Function.update_eq_self] at h3

omit hO in
include hmat in
/-- **An incoming and an outgoing link.** -/
theorem label_in_eq_out (hO : IsTrivialIrrep R o.1) (heX : .inl e ∈ X) (he : Λ.dst e = v)
    (he' : Λ.src e ≠ v) (hfX : .inl f ∈ X) (hf : Λ.src f = v) (hf' : Λ.dst f ≠ v)
    (h : ∀ e', .inl e' ∈ X → e' ≠ e → e' ≠ f → Λ.src e' = v ∨ Λ.dst e' = v →
      (x (.inl e')).1.1 = o.1) : (x (.inl e)).1.1 = (x (.inl f)).1.1 := by
  have hef : e ≠ f := fun h ↦ he' (by rw [h, hf])
  obtain ⟨⟨⟨J, p, c⟩, ν⟩, hJ⟩ : ∃ z, z = x (.inl e) := ⟨_, rfl⟩
  obtain ⟨⟨⟨K, a, q⟩, ν'⟩, hK⟩ : ∃ z, z = x (.inl f) := ⟨_, rfl⟩
  have h1 := pair_matrix_eq (x := x) (Y := X) hl hr hM hφ hb hfX heX
    (fun h ↦ hef (Sum.inl_injective h).symm) (R.unitary K)
    (conjRep_mem_unitaryGroup (R.unitary J)) (isLeg_out hl hr hM hb hf hf' q ν')
    (isLeg_in hl hr hM hb he he' p ν)
    { link := fun e' he' _ hv' ↦ by
        have h2 := Finset.mem_erase.1 he'
        have h3 := Finset.mem_erase.1 h2.2
        rw [h e' h3.2 (fun h3 ↦ h2.1 (by rw [h3])) (fun h4 ↦ h3.1 (by rw [h4])) hv']
        exact hO
      matter := fun hv' ↦ hmat (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hv')) }
  rw [conjRep_conjRep] at h1
  rw [← hJ, ← hK]
  refine R.eq_of_equiv (nonempty_equiv_of_mul_eq (R.irreducible J) (R.irreducible K) h1
    fun h0 ↦ hx ?_)
  have h2 := congrFun (congrFun h0 a) c
  rwa [Matrix.of_apply, Matrix.zero_apply, hJ, Function.update_eq_self, hK,
    Function.update_eq_self] at h2

include hq hBu hBi hv hi

/-- The matter alone. -/
theorem equiv_of_matter (h : ∀ e', .inl e' ∈ X → Λ.src e' = v ∨ Λ.dst e' = v →
      (x (.inl e')).1.1 = o.1) :
    Nonempty ((mulVecRepresentation (R.rep o.1)).Equiv (mulVecRepresentation B)) := by
  have hxv : x (.inr v) = ((x (.inr v)).1, q i) := by rw [← hi]
  have h1 := leg_matrix_eq (x := x) (Y := X) hl hr hM hφ hb hO hv hBu
    (isLeg_matter hl hr hM hq (x (.inr v)).1)
    { link := fun e' he' _ hv' ↦ by
        rw [h e' (Finset.mem_of_mem_erase he') hv']
        exact hO
      matter := fun hv' ↦ (Finset.notMem_erase _ _ hv').elim }
  refine nonempty_equiv_of_mul_eq (R.irreducible o.1) hBi h1 fun h0 ↦ hx ?_
  have h2 := congrFun (congrFun h0 i) o.2.1
  rwa [Matrix.of_apply, Matrix.zero_apply, ← hxv, Function.update_eq_self] at h2

/-- **Matter and an outgoing link.** -/
theorem equiv_out_of_matter (hfX : .inl f ∈ X) (hf : Λ.src f = v) (hf' : Λ.dst f ≠ v)
    (h : ∀ e', .inl e' ∈ X → e' ≠ f → Λ.src e' = v ∨ Λ.dst e' = v → (x (.inl e')).1.1 = o.1) :
    Nonempty ((mulVecRepresentation (conjRep B)).Equiv
      (mulVecRepresentation (R.rep (x (.inl f)).1.1))) := by
  have hxv : x (.inr v) = ((x (.inr v)).1, q i) := by rw [← hi]
  obtain ⟨⟨⟨K, a, c⟩, ν⟩, hK⟩ : ∃ z, z = x (.inl f) := ⟨_, rfl⟩
  have h1 := pair_matrix_eq (x := x) (Y := X) hl hr hM hφ hb hfX hv Sum.inl_ne_inr (R.unitary K)
    hBu (isLeg_out hl hr hM hb hf hf' c ν) (isLeg_matter hl hr hM hq (x (.inr v)).1)
    { link := fun e' he' _ hv' ↦ by
        have h2 := Finset.mem_erase.1 (Finset.mem_of_mem_erase he')
        rw [h e' h2.2 (fun h3 ↦ h2.1 (by rw [h3])) hv']
        exact hO
      matter := fun hv' ↦ (Finset.notMem_erase _ _ hv').elim }
  rw [← hK]
  refine nonempty_equiv_of_mul_eq (isIrreducible_conjRep hBu hBi) (R.irreducible K) h1
    fun h0 ↦ hx ?_
  have h2 := congrFun (congrFun h0 a) i
  rwa [Matrix.of_apply, Matrix.zero_apply, ← hxv, Function.update_eq_self, hK,
    Function.update_eq_self] at h2

/-- **Matter and an incoming link.** -/
theorem equiv_in_of_matter (heX : .inl e ∈ X) (he : Λ.dst e = v) (he' : Λ.src e ≠ v)
    (h : ∀ e', .inl e' ∈ X → e' ≠ e → Λ.src e' = v ∨ Λ.dst e' = v → (x (.inl e')).1.1 = o.1) :
    Nonempty ((mulVecRepresentation (R.rep (x (.inl e)).1.1)).Equiv
      (mulVecRepresentation B)) := by
  have hxv : x (.inr v) = ((x (.inr v)).1, q i) := by rw [← hi]
  obtain ⟨⟨⟨J, p, c⟩, ν⟩, hJ⟩ : ∃ z, z = x (.inl e) := ⟨_, rfl⟩
  have h1 := pair_matrix_eq (x := x) (Y := X) hl hr hM hφ hb hv heX Sum.inr_ne_inl hBu
    (conjRep_mem_unitaryGroup (R.unitary J)) (isLeg_matter hl hr hM hq (x (.inr v)).1)
    (isLeg_in hl hr hM hb he he' p ν)
    { link := fun e' he' _ hv' ↦ by
        have h2 := Finset.mem_erase.1 he'
        have h3 := Finset.mem_erase.1 h2.2
        rw [h e' h3.2 (fun h3 ↦ h2.1 (by rw [h3])) hv']
        exact hO
      matter := fun hv' ↦ (Finset.notMem_erase _ _ (Finset.mem_of_mem_erase hv')).elim }
  rw [conjRep_conjRep] at h1
  rw [← hJ]
  refine nonempty_equiv_of_mul_eq (R.irreducible J) hBi h1 fun h0 ↦ hx ?_
  have h2 := congrFun (congrFun h0 i) c
  rwa [Matrix.of_apply, Matrix.zero_apply, hJ, Function.update_eq_self, ← hxv,
    Function.update_eq_self] at h2

end MatterSites

end YangMills

end LGT

end
