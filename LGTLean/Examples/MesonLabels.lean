/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.StringTerms
import LGTLean.Models.YangMills.QuarkClasses
import LGTLean.Models.YangMills.StringGappedReference
import LGTLean.Models.YangMills.VertexLabels

/-!
# The labels of a meson on a chain

A meson on an open chain with staggered fermions has one quark at each of two vertices `y₁ < y₂`,
one of them a hole at a full vertex, and flux in an irreducible representation `A` on the links
between them. `LGT.YangMills.MatterSites.IsMesonOn` are the labels of this state in a set `X`, and
`LGT.YangMills.MatterSites.closedVertices` the vertices at which the colours in `X` are coupled to a
singlet: the vertices with an even number of indices of the meson in `X`.

In a state that is invariant under the rotations restricted to `X` at these vertices, the
representation of the flux does not change at a vertex without quarks
(`LGT.YangMills.MatterSites.label_eq_of_neutral`), and at a vertex with one quark it changes between
the trivial representation and `A` (`LGT.YangMills.MatterSites.label_right_of_quark`,
`LGT.YangMills.MatterSites.label_left_of_quark`).
-/

open Matrix ManyBody Module LGT.CompactGroup LGT.ProductVacuum LGT.FluxTail
open scoped TensorProduct lp InnerProductSpace

noncomputable section

namespace LGT

namespace YangMills

namespace MatterSites

open RepFunctions GaugeSystem Schwinger

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [LinearOrder n] {D : G →* Matrix n n ℂ}
  [TopologicalSpace G]
  {ι : Type*} {d : ι → Type*} [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] {R : IrrepFamily G d}
  {b : Module.Basis (Σ J, d J × d J) ℂ (Space D)} {o : Σ J, d J × d J} {A : ι}
  {L y₁ y₂ : ℕ} {f : Fin (L + 1) → Bool} {X : Finset (Fin L ⊕ Fin (L + 1))}
  {x y : Fin L ⊕ Fin (L + 1) → (Σ J, d J × d J) × Finset n}

/-! ### The labels -/

variable (o X x) in
/-- The representation of the flux in `X` on the link `k`; the trivial one if the link is not in
`X`. -/
def labelAt (k : ℕ) : ι :=
  if h : ∃ h : k < L, (.inl ⟨k, h⟩ : Fin L ⊕ Fin (L + 1)) ∈ X then (x (.inl ⟨k, h.1⟩)).1.1 else o.1

omit [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] [Fintype n] [LinearOrder n] in
theorem labelAt_of_mem {e : Fin L} (h : .inl e ∈ X) : labelAt o X x e = (x (.inl e)).1.1 :=
  dite_eq_left ⟨e.isLt, h⟩

omit [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] [Fintype n] [LinearOrder n] in
theorem labelAt_of_notMem {k : ℕ} (h : ∀ e : Fin L, (e : ℕ) = k → .inl e ∉ X) :
    labelAt o X x k = o.1 := dite_eq_right fun ⟨h1, h2⟩ ↦ h ⟨k, h1⟩ rfl h2

variable (o X x) in
/-- The representation on the link on the left of the vertex `k`. -/
def labelBefore : ℕ → ι
  | 0 => o.1
  | k + 1 => labelAt o X x k

/-! ### The links at a vertex -/

variable (hl : ∀ g, IsAdjoint b (leftHom D g) (leftHom D g⁻¹))
  (hr : ∀ g, IsAdjoint b (rightHom D g) (rightHom D g⁻¹))
  (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ)
  [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  (hb : IsIrrepBasis R b) (hO : IsTrivialIrrep R o.1)
  {φ : ConfigL2 (Fin L ⊕ Fin (L + 1)) ((Σ J, d J × d J) × Finset n)} {v : Fin (L + 1)}
  (hφ : ∀ h, partialL2 b (FermionFock.basis n) (chain L) (fun _ ↦ FermionFock.matter D) X
    (Pi.mulSingle v h) φ = φ) (hx : φ x ≠ 0)

omit [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] [Fintype n] [LinearOrder n] in
private theorem labelBefore_of_mem {e : Fin L} (he : .inl e ∈ X) (hv : e.succ = v) :
    labelBefore o X x v = (x (.inl e)).1.1 := by
  subst hv
  exact labelAt_of_mem he

omit [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] [Fintype n] [LinearOrder n] in
private theorem labelBefore_of_notMem (h : ∀ e : Fin L, e.succ = v → .inl e ∉ X) :
    labelBefore o X x v = o.1 := by
  obtain ⟨v, hv⟩ := v
  cases v with
  | zero => rfl
  | succ k => exact labelAt_of_notMem fun e he ↦ h e (Fin.ext (by simpa using he))

omit [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] [Fintype n] [LinearOrder n] in
private theorem labelAt_vertex_of_mem {e : Fin L} (he : .inl e ∈ X) (hv : e.castSucc = v) :
    labelAt o X x v = (x (.inl e)).1.1 := by
  subst hv
  exact labelAt_of_mem he

omit [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] [Fintype n] [LinearOrder n] in
private theorem labelAt_vertex_of_notMem (h : ∀ e : Fin L, e.castSucc = v → .inl e ∉ X) :
    labelAt o X x v = o.1 := labelAt_of_notMem fun e he ↦ h e (Fin.ext he)

theorem ne_of_succ {e : Fin L} (h : e.succ = v) : e.castSucc ≠ v := fun h' ↦
  (Fin.castSucc_lt_succ (i := e)).ne (h'.trans h.symm)

theorem ne_of_castSucc {e : Fin L} (h : e.castSucc = v) : e.succ ≠ v := fun h' ↦
  (Fin.castSucc_lt_succ (i := e)).ne (h.trans h'.symm)

include hl hr hU hb hO hφ hx

/-- **The flux does not change at a vertex without a quark.** -/
theorem label_eq_of_neutral (hv : .inr v ∈ X → ∀ h, ((FermionFock.matter D).charge h).val
      (FermionFock.basis n (x (.inr v)).2) = FermionFock.basis n (x (.inr v)).2) :
    labelBefore o X x v = labelAt o X x v := by
  have hM := (MatterLattice.isFermionMatter_fock_lattice (V := Fin (L + 1)) hU).unitary
  by_cases h1 : ∃ e : Fin L, e.succ = v ∧ .inl e ∈ X
  · obtain ⟨e, he, heX⟩ := h1
    rw [labelBefore_of_mem heX he]
    by_cases h2 : ∃ e' : Fin L, e'.castSucc = v ∧ .inl e' ∈ X
    · obtain ⟨e', he', heX'⟩ := h2
      rw [labelAt_vertex_of_mem heX' he']
      refine label_in_eq_out (Λ := chain L) (matter := fun _ ↦ FermionFock.matter D) hl hr hM hb
        hφ hx hv hO heX he (ne_of_succ he) heX' he' (ne_of_castSucc he') fun k _ h3 h4 h5 ↦ ?_
      rcases h5 with h5 | h5
      · exact (h4 (Fin.castSucc_injective _ (h5.trans he'.symm))).elim
      · exact (h3 (Fin.succ_injective _ (h5.trans he.symm))).elim
    · push Not at h2
      rw [labelAt_vertex_of_notMem h2]
      refine label_in_eq (Λ := chain L) (matter := fun _ ↦ FermionFock.matter D) hl hr hM hb hO
        hφ hx hv heX he (ne_of_succ he) fun k hk h3 h5 ↦ ?_
      rcases h5 with h5 | h5
      · exact (h2 k h5 hk).elim
      · exact (h3 (Fin.succ_injective _ (h5.trans he.symm))).elim
  · push Not at h1
    rw [labelBefore_of_notMem h1]
    by_cases h2 : ∃ e' : Fin L, e'.castSucc = v ∧ .inl e' ∈ X
    · obtain ⟨e', he', heX'⟩ := h2
      rw [labelAt_vertex_of_mem heX' he']
      refine (label_out_eq (Λ := chain L) (matter := fun _ ↦ FermionFock.matter D) hl hr hM hb hO
        hφ hx hv heX' he' (ne_of_castSucc he') fun k hk h4 h5 ↦ ?_).symm
      rcases h5 with h5 | h5
      · exact (h4 (Fin.castSucc_injective _ (h5.trans he'.symm))).elim
      · exact (h1 k h5 hk).elim
    · push Not at h2
      rw [labelAt_vertex_of_notMem h2]

variable (hdet : ∀ g, (D g).det = 1) (hD : (mulVecRepresentation D).IsIrreducible)
  (hA : A ≠ o.1) {full : Bool} {i : n} (hv : .inr v ∈ X) (hi : (x (.inr v)).2 = quarkState full i)
include hdet hD hA hv hi

/-- **The flux on the right of a quark** without flux on its left. -/
theorem label_right_of_quark (hAq : Nonempty ((mulVecRepresentation (conjRep
      (quarkRep D full))).Equiv (mulVecRepresentation (R.rep A))))
    (h0 : labelBefore o X x v = o.1) : labelAt o X x v = A := by
  have hM := (MatterLattice.isFermionMatter_fock_lattice (V := Fin (L + 1)) hU).unitary
  have : Nonempty n := ⟨i⟩
  have hin : ∀ k : Fin L, .inl k ∈ X → k.succ = v → (x (.inl k)).1.1 = o.1 := fun k hk h1 ↦ by
    rw [← labelBefore_of_mem (o := o) (x := x) hk h1, h0]
  have hq := isMatterClass_quarkState hU hdet full
  have hB := quarkRep_mem_unitaryGroup hU full
  have hBi := isIrreducible_quarkRep hU hD full
  by_cases h2 : ∃ e' : Fin L, e'.castSucc = v ∧ .inl e' ∈ X
  · obtain ⟨e', he', heX'⟩ := h2
    rw [labelAt_vertex_of_mem heX' he']
    obtain ⟨χ⟩ := equiv_out_of_matter (Λ := chain L) (matter := fun _ ↦ FermionFock.matter D) hl
      hr hM hb hO hφ hx hq hB hBi hv hi heX' he' (ne_of_castSucc he') fun k hk h4 h5 ↦ by
        rcases h5 with h5 | h5
        · exact (h4 (Fin.castSucc_injective _ (h5.trans he'.symm))).elim
        · exact hin k hk h5
    obtain ⟨χ'⟩ := hAq
    exact R.eq_of_equiv ⟨χ.symm.trans χ'⟩
  · push Not at h2
    -- a quark without flux
    obtain ⟨χ⟩ := equiv_of_matter (Λ := chain L) (matter := fun _ ↦ FermionFock.matter D) hl hr
      hM hb hO hφ hx hq hB hBi hv hi fun k hk h5 ↦ by
        rcases h5 with h5 | h5
        · exact (h2 k h5 hk).elim
        · exact hin k hk h5
    obtain ⟨χ'⟩ := hAq
    have := hO.subsingleton
    have : Nonempty (d o.1) := ⟨o.2.1⟩
    obtain ⟨χ''⟩ := nonempty_equiv_conjRep (R.unitary o.1) hB (R.irreducible o.1) hBi ⟨χ⟩
    have h3 : conjRep (R.rep o.1) = R.rep o.1 := MonoidHom.ext fun g ↦ by
      ext a a'
      rw [conjRep_apply, hO.rep_eq, Matrix.one_apply]
      split_ifs <;> simp
    rw [h3] at χ''
    exact (hA (R.eq_of_equiv ⟨χ''.trans χ'⟩).symm).elim

/-- **The flux on the left of a quark** without flux on its right. -/
theorem label_left_of_quark (hAq : Nonempty ((mulVecRepresentation (R.rep A)).Equiv
      (mulVecRepresentation (quarkRep D full))))
    (h0 : labelAt o X x v = o.1) : labelBefore o X x v = A := by
  have hM := (MatterLattice.isFermionMatter_fock_lattice (V := Fin (L + 1)) hU).unitary
  have : Nonempty n := ⟨i⟩
  have hout : ∀ k : Fin L, .inl k ∈ X → k.castSucc = v → (x (.inl k)).1.1 = o.1 :=
    fun k hk h1 ↦ by rw [← labelAt_vertex_of_mem (o := o) (x := x) hk h1, h0]
  have hq := isMatterClass_quarkState hU hdet full
  have hB := quarkRep_mem_unitaryGroup hU full
  have hBi := isIrreducible_quarkRep hU hD full
  obtain ⟨χ'⟩ := hAq
  by_cases h2 : ∃ e' : Fin L, e'.succ = v ∧ .inl e' ∈ X
  · obtain ⟨e', he', heX'⟩ := h2
    rw [labelBefore_of_mem heX' he']
    obtain ⟨χ⟩ := equiv_in_of_matter (Λ := chain L) (matter := fun _ ↦ FermionFock.matter D) hl
      hr hM hb hO hφ hx hq hB hBi hv hi heX' he' (ne_of_succ he') fun k hk h4 h5 ↦ by
        rcases h5 with h5 | h5
        · exact hout k hk h5
        · exact (h4 (Fin.succ_injective _ (h5.trans he'.symm))).elim
    exact R.eq_of_equiv ⟨χ.trans χ'.symm⟩
  · push Not at h2
    obtain ⟨χ⟩ := equiv_of_matter (Λ := chain L) (matter := fun _ ↦ FermionFock.matter D) hl hr
      hM hb hO hφ hx hq hB hBi hv hi fun k hk h5 ↦ by
        rcases h5 with h5 | h5
        · exact hout k hk h5
        · exact (h2 k h5 hk).elim
    exact (hA (R.eq_of_equiv ⟨χ'.trans χ.symm⟩)).elim

end MatterSites

end YangMills

end LGT

end
