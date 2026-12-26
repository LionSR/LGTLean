/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.StringColours

/-!
# The flux between two static charges on an open chain is fixed where there are no quarks

An open chain has a static charge in the irreducible representation `A` at the vertex `x` and its
antiparticle at the vertex `y > x` (`LGT.YangMills.MatterSites.IsStringState`). The *reference
label* of a link is `A` between `x` and `y`, and the trivial representation elsewhere.

* `LGT.YangMills.MatterSites.IsStringState.fst_eq_of_left`: from a vertex `i` whose incoming link
  has the reference label, or from the left end of the chain, the labels are the reference labels up
  to the first vertex with matter that is not in its invariant state, as long as `y` is not reached.
* `LGT.YangMills.MatterSites.IsStringState.fst_eq_of_right`: the same from the right, down to `x`.

So **a link between `x` and `y` that has lost the flux `A` has a quark on its left and one on its
right** (`LGT.YangMills.MatterSites.IsStringState.exists_quarks`).
-/

open Matrix ManyBody Module LGT.CompactGroup LGT.PatternGap LGT.ProductVacuum
open scoped TensorProduct InnerProductSpace lp

noncomputable section

namespace LGT

namespace YangMills

namespace MatterSites

open RepFunctions GaugeSystem Schwinger

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  [TopologicalSpace G]
  {ι : Type*} {d : ι → Type*} [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] {R : IrrepFamily G d}
  {m : Type*} {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm] {L : ℕ}
  {b : Module.Basis (Σ J, d J × d J) ℂ (Space D)} {bm : Module.Basis m ℂ Mm}
  {matter : Fin (L + 1) → Matter D (Module.End ℂ Mm)}
  {A O : ι} {x y : ℕ}

/-- The complex conjugate of a matrix representation. -/
def conjRep {k : Type*} [Fintype k] [DecidableEq k] (ρ : G →* Matrix k k ℂ) : G →* Matrix k k ℂ :=
  (starRingEnd ℂ).mapMatrix.toMonoidHom.comp ρ

open Classical in
/-- The representation on a link in the reference: `A` between `x` and `y`, and `O` elsewhere. -/
def refLabel (A O : ι) (x y e : ℕ) : ι := if x ≤ e ∧ e < y then A else O

theorem refLabel_of_mem {e : ℕ} (h : x ≤ e ∧ e < y) : refLabel A O x y e = A := ite_eq_left h

theorem refLabel_of_notMem {e : ℕ} (h : ¬(x ≤ e ∧ e < y)) : refLabel A O x y e = O :=
  ite_eq_right h

variable (R b bm matter) in
/-- **The states with a static charge `A` at `x` and its antiparticle at `y`**: they transform like
a vector `u` of `A` under the rotations at `x`, like a vector `u'` of the complex conjugate of `A`
at `y`, and they are invariant at the other vertices. -/
structure IsStringState (A : ι) (x y : ℕ) (u u' : d A → ℂ)
    (ψ : ConfigL2 (Fin L ⊕ Fin (L + 1)) ((Σ J, d J × d J) × m)) : Prop where
  fixed : ∀ v : Fin (L + 1), (v : ℕ) ≠ x → (v : ℕ) ≠ y →
    ∀ h, gaugeL2 b bm (chain L) matter (Pi.mulSingle v h) ψ = ψ
  left : ∀ v : Fin (L + 1), (v : ℕ) = x →
    ψ ∈ TransformsLike (fun g ↦ gaugeL2 b bm (chain L) matter (Pi.mulSingle v g)) (R.rep A) u
  right : ∀ v : Fin (L + 1), (v : ℕ) = y → ψ ∈ TransformsLike
    (fun g ↦ gaugeL2 b bm (chain L) matter (Pi.mulSingle v g)) (conjRep (R.rep A)) u'

variable (bm matter) in
/-- The matter at `v` is in an invariant state in the configuration `z`. -/
def IsInvariantAt (z : Fin L ⊕ Fin (L + 1) → (Σ J, d J × d J) × m) (v : Fin (L + 1)) : Prop :=
  ∀ h, ((matter v).charge h).val (bm (z (.inr v)).2) = bm (z (.inr v)).2

variable (hl : ∀ g, IsAdjoint b (leftHom D g) (leftHom D g⁻¹))
  (hr : ∀ g, IsAdjoint b (rightHom D g) (rightHom D g⁻¹))
  (hM : ∀ v, IsUnitaryMatter bm (matter v))
  [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {u u' : d A → ℂ} {ψ : ConfigL2 (Fin L ⊕ Fin (L + 1)) ((Σ J, d J × d J) × m)}
  {z : Fin L ⊕ Fin (L + 1) → (Σ J, d J × d J) × m} {i j : ℕ}

namespace IsStringState

include hl hr hM in
/-- **The flux from the left.** -/
theorem fst_eq_of_left (hψ : IsStringState R b bm matter A x y u u' ψ) (hb : IsIrrepBasis R b)
    (hO : IsTrivialIrrep R O) (hu : u ≠ 0) (hxy : x < y) (h0 : ψ z ≠ 0)
    (hi : ∀ e : Fin L, (e : ℕ) + 1 = i → (z (.inl e)).1.1 = refLabel A O x y e) (e : Fin L)
    (hie : i ≤ e) (hey : (e : ℕ) < y)
    (hz : ∀ v : Fin (L + 1), i ≤ v → (v : ℕ) ≤ e → IsInvariantAt bm matter z v) :
    (z (.inl e)).1.1 = refLabel A O x y e := by
  -- one step across the vertex `e`
  have hstep : ∀ e : Fin L, (e : ℕ) < y → IsInvariantAt bm matter z e.castSucc →
      (∀ e' : Fin L, (e' : ℕ) + 1 = e → (z (.inl e')).1.1 = refLabel A O x y e') →
      (z (.inl e)).1.1 = refLabel A O x y e := fun e hey hv hin ↦ by
    have hve : ((e.castSucc : Fin (L + 1)) : ℕ) = e := rfl
    -- the vertex rotates the link `e` only, if the incoming link has no flux
    have hrot : (∀ e' : Fin L, (e' : ℕ) + 1 = e → refLabel A O x y e' = O) →
        RotatesOut R b bm (chain L) matter e.castSucc e z := fun hin' ↦ by
      rcases Nat.eq_zero_or_pos (e : ℕ) with h1 | h1
      · refine rotatesOut_of_forall_dst_ne hl hr hM hb (fun e' h2 ↦ ?_) (fun e' ↦ ?_) hv
        · have := congrArg Fin.val h2
          rw [Fin.val_succ, hve] at this
          omega
        · exact Fin.castSucc_inj
      · have h3 : ((⟨e - 1, by omega⟩ : Fin L) : ℕ) + 1 = e := by simp only; omega
        refine rotatesOut_of_isTrivial (e := ⟨e - 1, by omega⟩) hl hr hM hb
          (isInnerVertex_chain h3 rfl) ?_ hv
        rw [hin _ h3, hin' _ h3]
        exact hO
    by_cases hx : (e : ℕ) = x
    · rw [refLabel_of_mem ⟨hx.ge, hey⟩]
      exact (hrot fun e' he' ↦ refLabel_of_notMem (by omega)).fst_eq hl hr hM hu
        (hψ.left _ hx) h0
    have hfix := hψ.fixed e.castSucc hx hey.ne
    rcases Nat.eq_zero_or_pos (e : ℕ) with h1 | h1
    · rw [refLabel_of_notMem (by omega)]
      have := hO.subsingleton
      obtain ⟨t⟩ := nonempty_of_isIrreducible _ (R.irreducible O)
      exact (hrot fun e' he' ↦ by omega).fst_eq hl hr hM (u := Pi.single t 1) (by simp)
        (mem_transformsLike_of_forall_eq_one hO.rep_eq hfix (by simp)) h0
    · have h3 : ((⟨e - 1, by omega⟩ : Fin L) : ℕ) + 1 = e := by simp only; omega
      rw [← fst_eq_fst_of_apply_ne_zero (e := ⟨e - 1, by omega⟩) hl hr hM hb
        (isInnerVertex_chain h3 rfl) hfix hv h0, hin _ h3, refLabel, refLabel]
      exact if_congr (by simp only; omega) rfl rfl
  obtain ⟨e, he⟩ := e
  induction e with
  | zero => exact hstep _ hey (hz _ hie le_rfl) fun e' he' ↦ absurd he' (Nat.succ_ne_zero _)
  | succ e ih =>
    refine hstep _ hey (hz _ hie le_rfl) fun e' he' ↦ ?_
    have h1 : e' = ⟨e, by omega⟩ := Fin.ext (Nat.succ_injective he')
    rw [h1]
    rcases hie.eq_or_lt with h1 | h1
    · exact hi _ h1.symm
    · exact ih _ (Nat.le_of_lt_succ h1) ((Nat.lt_succ_self e).trans hey) fun v h2 h3 ↦
        hz v h2 (h3.trans (Nat.le_succ e))

include hl hr hM in
/-- **The flux from the right.** -/
theorem fst_eq_of_right (hψ : IsStringState R b bm matter A x y u u' ψ) (hb : IsIrrepBasis R b)
    (hO : IsTrivialIrrep R O) (hu' : u' ≠ 0) (hxy : x < y) (hyL : y ≤ L)
    (h0 : ψ z ≠ 0) (hjL : j ≤ L)
    (hj : ∀ e : Fin L, (e : ℕ) = j → (z (.inl e)).1.1 = refLabel A O x y e) (e : Fin L)
    (hej : (e : ℕ) < j) (hxe : x ≤ e)
    (hz : ∀ v : Fin (L + 1), (e : ℕ) < v → (v : ℕ) ≤ j → IsInvariantAt bm matter z v) :
    (z (.inl e)).1.1 = refLabel A O x y e := by
  -- one step across the vertex `e + 1`
  have hstep : ∀ e : Fin L, x ≤ e → IsInvariantAt bm matter z e.succ →
      (∀ e' : Fin L, (e' : ℕ) = e + 1 → (z (.inl e')).1.1 = refLabel A O x y e') →
      (z (.inl e)).1.1 = refLabel A O x y e := fun e hxe hv hin ↦ by
    have hve : ((e.succ : Fin (L + 1)) : ℕ) = e + 1 := rfl
    have heL := e.isLt
    have hrot : (∀ e' : Fin L, (e' : ℕ) = e + 1 → refLabel A O x y e' = O) →
        RotatesIn R b bm (chain L) matter e.succ e z := fun hin' ↦ by
      rcases (Nat.succ_le_of_lt heL).eq_or_lt with h1 | h1
      · refine rotatesIn_of_forall_src_ne hl hr hM hb (fun e' ↦ ?_) (fun e' h2 ↦ ?_) hv
        · exact Fin.succ_inj
        · have := congrArg Fin.val h2
          rw [Fin.val_castSucc, hve] at this
          omega
      · refine rotatesIn_of_isTrivial (f := ⟨e + 1, h1⟩) hl hr hM hb
          (isInnerVertex_chain rfl rfl) ?_ hv
        rw [hin _ rfl, hin' _ rfl]
        exact hO
    by_cases hy : (e : ℕ) + 1 = y
    · rw [refLabel_of_mem ⟨hxe, by omega⟩]
      exact (hrot fun e' he' ↦ refLabel_of_notMem (by omega)).fst_eq hl hr hM hu'
        (hψ.right _ hy) h0
    have hfix := hψ.fixed e.succ (by omega) hy
    rcases (Nat.succ_le_of_lt heL).eq_or_lt with h1 | h1
    · rw [refLabel_of_notMem (by omega)]
      have := hO.subsingleton
      obtain ⟨t⟩ := nonempty_of_isIrreducible _ (R.irreducible O)
      exact (hrot fun e' he' ↦ by omega).fst_eq hl hr hM (u := Pi.single t 1) (by simp)
        (mem_transformsLike_of_forall_eq_one (fun g ↦ by
          change (R.rep O g).map (starRingEnd ℂ) = 1
          rw [hO.rep_eq, Matrix.map_one _ (map_zero _) (map_one _)]) hfix (by simp)) h0
    · rw [fst_eq_fst_of_apply_ne_zero (f := ⟨e + 1, h1⟩) hl hr hM hb
        (isInnerVertex_chain rfl rfl) hfix hv h0, hin _ rfl, refLabel, refLabel]
      exact if_congr (by simp only; omega) rfl rfl
  obtain ⟨k, hk⟩ : ∃ k, (e : ℕ) + k + 1 = j := ⟨j - e - 1, by omega⟩
  induction k generalizing e with
  | zero =>
    exact hstep e hxe (hz _ (Nat.lt_succ_self _) (by rw [Fin.val_succ]; omega)) fun e' he' ↦
      hj e' (by omega)
  | succ k ih =>
    refine hstep e hxe (hz _ (Nat.lt_succ_self _) (by rw [Fin.val_succ]; omega)) fun e' he' ↦ ?_
    exact ih e' (by omega) (by omega) (fun v h2 h3 ↦ hz v (by omega) h3) (by omega)

include hl hr hM in
/-- **The labels just outside a set where the state is the reference.** The set has the vertices
`i, …, j`, and its ends are not at the static charges. -/
theorem fst_eq_outer (hψ : IsStringState R b bm matter A x y u u' ψ) (hb : IsIrrepBasis R b)
    (h0 : ψ z ≠ 0) (hij : i < j) (hjL : j ≤ L) (hix : i = 0 ∨ i ≠ x ∧ i ≠ y)
    (hjx : j = L ∨ j ≠ x ∧ j ≠ y)
    (hlab : ∀ e : Fin L, i ≤ e → (e : ℕ) < j → (z (.inl e)).1.1 = refLabel A O x y e)
    (hz : ∀ v : Fin (L + 1), i ≤ v → (v : ℕ) ≤ j → IsInvariantAt bm matter z v) :
    (∀ e : Fin L, (e : ℕ) + 1 = i → (z (.inl e)).1.1 = refLabel A O x y e) ∧
      ∀ e : Fin L, (e : ℕ) = j → (z (.inl e)).1.1 = refLabel A O x y e := by
  constructor
  · intro e he
    have heL := e.isLt
    obtain ⟨h1, h2⟩ := hix.resolve_left (by omega)
    have h3 : i < L := by omega
    rw [fst_eq_fst_of_apply_ne_zero (v := e.succ) (f := ⟨i, h3⟩) hl hr hM hb
        (isInnerVertex_chain rfl he.symm) (hψ.fixed _ (by rw [Fin.val_succ]; omega)
          (by rw [Fin.val_succ]; omega)) (hz _ (by rw [Fin.val_succ]; omega)
            (by rw [Fin.val_succ]; omega)) h0, hlab _ le_rfl hij, refLabel, refLabel]
    exact if_congr (by simp only; omega) rfl rfl
  · intro e he
    have heL := e.isLt
    obtain ⟨h1, h2⟩ := hjx.resolve_left (by omega)
    have h3 : ((⟨j - 1, by omega⟩ : Fin L) : ℕ) + 1 = e.castSucc := by
      rw [Fin.val_castSucc]; simp only; omega
    rw [← fst_eq_fst_of_apply_ne_zero (v := e.castSucc) (e := ⟨j - 1, by omega⟩) hl hr hM hb
      (isInnerVertex_chain h3 rfl) (hψ.fixed _ (by rw [Fin.val_castSucc]; omega)
        (by rw [Fin.val_castSucc]; omega)) (hz _ (by rw [Fin.val_castSucc]; omega)
          (by rw [Fin.val_castSucc]; omega)) h0,
      hlab _ (by simp only; omega) (by simp only; omega), refLabel, refLabel]
    exact if_congr (by simp only; omega) rfl rfl

include hl hr hM in
/-- **A link of the string that has lost its flux has a quark on each side.** Let the labels just
outside the vertices `i, …, j` be those of the reference. If a link between `x` and `y` in this set
does not carry the representation `A`, then the matter is not in an invariant state at a vertex of
the set to its left and at one to its right. -/
theorem exists_quarks (hψ : IsStringState R b bm matter A x y u u' ψ) (hb : IsIrrepBasis R b)
    (hO : IsTrivialIrrep R O) (hu : u ≠ 0) (hu' : u' ≠ 0) (hxy : x < y) (hyL : y ≤ L) (h0 : ψ z ≠ 0)
    (hjL : j ≤ L) (hi : ∀ e : Fin L, (e : ℕ) + 1 = i → (z (.inl e)).1.1 = refLabel A O x y e)
    (hj : ∀ e : Fin L, (e : ℕ) = j → (z (.inl e)).1.1 = refLabel A O x y e) (e : Fin L)
    (hie : i ≤ e) (hej : (e : ℕ) < j) (hxe : x ≤ e) (hey : (e : ℕ) < y)
    (hne : (z (.inl e)).1.1 ≠ A) :
    (∃ v : Fin (L + 1), i ≤ v ∧ (v : ℕ) ≤ e ∧ ¬IsInvariantAt bm matter z v) ∧
      ∃ v : Fin (L + 1), (e : ℕ) < v ∧ (v : ℕ) ≤ j ∧ ¬IsInvariantAt bm matter z v := by
  rw [← refLabel_of_mem (A := A) (O := O) ⟨hxe, hey⟩] at hne
  constructor
  · by_contra! h
    exact hne (hψ.fst_eq_of_left hl hr hM hb hO hu hxy h0 hi e hie hey h)
  · by_contra! h
    exact hne (hψ.fst_eq_of_right hl hr hM hb hO hu' hxy hyL h0 hjL hj e hej hxe h)

end IsStringState

end MatterSites

end YangMills

end LGT

end
