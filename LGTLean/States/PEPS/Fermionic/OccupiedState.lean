/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.FermionFockInner
import LGTLean.States.PEPS.Fermionic.TensorNetwork

/-!
# The occupied states of the physical modes and the Jordan–Wigner strings

The states `LGT.FermionicPEPS.occupiedState` are created from the vacuum by the creation operators
of the occupied physical modes, in the order of the vertices. They identify the ordered product of
the states of the vertices with the fermionic states without virtual modes.

* `LGT.FermionicPEPS.fockInner_occupiedState`: they are orthonormal.
* `LGT.FermionicPEPS.cdag_occupiedState`, `LGT.FermionicPEPS.c_occupiedState`: **a creation or
  annihilation operator of the vertex `x` acts on them as the one of the single vertex, times the
  string of the parities of the vertices before `x`.** So the identification is that of Jordan and
  Wigner.
-/

noncomputable section

namespace LGT

open FermionFock LGT.Lattice

namespace FermionFock

variable {n : Type*} [DecidableEq n] [Fintype n]

/-- The adjoint of a product of creation operators. -/
theorem fockInner_createList_left (l : List n) (u v : Fock n) :
    fockInner n (createList l u) v = fockInner n u (destroyList l v) := by
  induction l generalizing v with
  | nil => rfl
  | cons a l ih =>
    rw [createList_cons, destroyList_cons, mul_apply_eq_comp, mul_apply_eq_comp,
      fockInner_cdag_left, ih]

/-- The states created by two lists with different elements are orthogonal. -/
theorem fockInner_createList_of_ne {l l' : List n} (h : ¬∀ a, a ∈ l ↔ a ∈ l') :
    fockInner n (createList l 1) (createList l' 1) = 0 := by
  have h1 : ∀ {l l' : List n} {a : n}, a ∈ l → a ∉ l' →
      fockInner n (createList l 1) (createList l' 1) = 0 := fun {l l' a} h1 h2 ↦ by
    obtain ⟨y, hy⟩ := exists_destroyList_eq h1
    rw [fockInner_createList_left, hy, mul_apply_eq_comp, c_createList_eq_zero h2 (c_one a),
      map_zero, map_zero]
  push Not at h
  obtain ⟨a, ⟨h2, h3⟩ | ⟨h2, h3⟩⟩ := h
  · exact h1 h2 h3
  · rw [← star_fockInner, h1 h3 h2, star_zero]

theorem fockInner_createList_self {l : List n} (h : l.Nodup) :
    fockInner n (createList l 1) (createList l 1) = 1 := by
  rw [fockInner_createList_left, destroyList_createList_self h fun a _ ↦ c_one a, fockInner_one_one]

end FermionFock

namespace FermionicPEPS

variable {V E : Type*} [LinearOrder V] [LinearOrder E] [Fintype V] {n : V → Type*}
  [∀ x, LinearOrder (n x)] {M : Type*} [LinearOrder M]

omit [LinearOrder E] [LinearOrder M] in
theorem mem_allPhysical {S : ∀ x, Finset (n x)} {x : V} {i : n x} :
    (.inl ⟨x, i⟩ : Mode n (fun _ : E ↦ M) (fun _ : E ↦ M)) ∈ allPhysical S ↔ i ∈ S x := by
  refine ⟨fun h ↦ ?_, fun h ↦ List.mem_flatMap.2 ⟨x, by simp, List.mem_map.2 ⟨i, by simpa, rfl⟩⟩⟩
  obtain ⟨y, -, h⟩ := List.mem_flatMap.1 h
  obtain ⟨k, hk, h⟩ := List.mem_map.1 h
  obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 (Sum.inl_injective h)
  obtain rfl := eq_of_heq h
  simpa using hk

omit [LinearOrder E] [LinearOrder M] in
theorem nodup_allPhysical (S : ∀ x, Finset (n x)) :
    (allPhysical S : List (Mode n (fun _ : E ↦ M) (fun _ : E ↦ M))).Nodup := by
  refine List.nodup_flatMap.2 ⟨fun x _ ↦ (Finset.sort_nodup _ _).map fun i k h ↦ ?_, ?_⟩
  · exact eq_of_heq (Sigma.mk.inj_iff.1 (Sum.inl_injective h)).2
  · refine (Finset.sortedLT_sort Finset.univ).pairwise.imp fun {x y} h ↦ ?_
    refine List.disjoint_left.2 fun a h1 h2 ↦ ?_
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 h1
    obtain ⟨k, -, h3⟩ := List.mem_map.1 h2
    exact h.ne (Sigma.mk.inj_iff.1 (Sum.inl_injective h3)).1.symm

/-- **The occupied states are orthonormal.** -/
theorem fockInner_occupiedState [Fintype E] [Fintype M] [∀ x, Fintype (n x)]
    (S S' : ∀ x, Finset (n x)) :
    fockInner _ (occupiedState E M S) (occupiedState E M S') = if S = S' then 1 else 0 := by
  split_ifs with h
  · subst h
    exact fockInner_createList_self (nodup_allPhysical S)
  · refine fockInner_createList_of_ne fun h' ↦ h (funext fun x ↦ Finset.ext fun i ↦ ?_)
    rw [← mem_allPhysical (E := E) (M := M), h', mem_allPhysical]

omit [LinearOrder E] [Fintype V] [LinearOrder M] [∀ x, LinearOrder (n x)] [LinearOrder V] in
/-- A sorted list of a set with one more element. -/
theorem exists_sort_insert {ι : Type*} [LinearOrder ι] {s : Finset ι} {i : ι} (hi : i ∉ s) :
    ∃ l l', s.sort (· ≤ ·) = l ++ l' ∧ (insert i s).sort (· ≤ ·) = l ++ i :: l' ∧
      l.length = (s.filter (· < i)).card := by
  refine ⟨(s.filter (· < i)).sort (· ≤ ·), (s.filter (i < ·)).sort (· ≤ ·), ?_, ?_,
    Finset.length_sort _⟩
  · refine List.Perm.eq_of_pairwise' (Finset.pairwise_sort _ _) (List.pairwise_append.2
      ⟨Finset.pairwise_sort _ _, Finset.pairwise_sort _ _, fun a ha b hb ↦ ?_⟩) ?_
    · simp only [Finset.mem_sort, Finset.mem_filter] at ha hb
      exact (ha.2.trans hb.2).le
    · refine (List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) (List.nodup_append.2
        ⟨Finset.sort_nodup _ _, Finset.sort_nodup _ _, fun a ha b hb ↦ ?_⟩)).2 fun a ↦ ?_
      · simp only [Finset.mem_sort, Finset.mem_filter] at ha hb
        exact (ha.2.trans hb.2).ne
      · simp only [List.mem_append, Finset.mem_sort, Finset.mem_filter]
        refine ⟨fun h ↦ ?_, fun h ↦ h.elim And.left And.left⟩
        exact (lt_or_gt_of_ne fun h' : a = i ↦ hi (h' ▸ h)).imp (⟨h, ·⟩) (⟨h, ·⟩)
  · refine List.Perm.eq_of_pairwise' (Finset.pairwise_sort _ _) (List.pairwise_append.2
      ⟨Finset.pairwise_sort _ _, List.pairwise_cons.2 ⟨fun b hb ↦ ?_, Finset.pairwise_sort _ _⟩,
        fun a ha b hb ↦ ?_⟩) ?_
    · simp only [Finset.mem_sort, Finset.mem_filter] at hb
      exact hb.2.le
    · simp only [Finset.mem_sort, Finset.mem_filter, List.mem_cons] at ha hb
      rcases hb with rfl | hb
      exacts [ha.2.le, (ha.2.trans hb.2).le]
    · refine (List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) (List.nodup_append.2
        ⟨Finset.sort_nodup _ _, List.nodup_cons.2 ⟨by simp, Finset.sort_nodup _ _⟩,
          fun a ha b hb ↦ ?_⟩)).2 fun a ↦ ?_
      · simp only [Finset.mem_sort, Finset.mem_filter, List.mem_cons] at ha hb
        rcases hb with rfl | hb
        exacts [ha.2.ne, (ha.2.trans hb.2).ne]
      · simp only [List.mem_append, List.mem_cons, Finset.mem_sort, Finset.mem_filter,
          Finset.mem_insert]
        constructor
        · rintro (rfl | h)
          · exact .inr (.inl rfl)
          · exact (lt_or_gt_of_ne fun h' : a = i ↦ hi (h' ▸ h)).imp (⟨h, ·⟩) fun h' ↦ .inr ⟨h, h'⟩
        · rintro (h | rfl | h)
          exacts [.inr h.1, .inl rfl, .inr h.1]

omit [LinearOrder E] [LinearOrder M] in
/-- The occupied physical modes with one more mode. -/
theorem exists_allPhysical_insert (S : ∀ x, Finset (n x)) {x : V} {i : n x} (hi : i ∉ S x) :
    ∃ l l' : List (Mode n (fun _ : E ↦ M) (fun _ : E ↦ M)), allPhysical S = l ++ l' ∧
      allPhysical (Function.update S x (insert i (S x))) = l ++ .inl ⟨x, i⟩ :: l' ∧
      l.length = ∑ w with w < x, (S w).card + ((S x).filter (· < i)).card := by
  obtain ⟨a, a', h1, h2, h3⟩ := exists_sort_insert hi
  obtain ⟨b, b', h4, h5, h6⟩ := exists_sort_insert (s := Finset.univ.erase x) (i := x) (by simp)
  rw [Finset.insert_erase (Finset.mem_univ x)] at h5
  have hnd : (b ++ x :: b').Nodup := h5 ▸ Finset.sort_nodup _ _
  have hb : ∀ w ∈ b, w ≠ x := fun w hw h ↦ by
    have := (List.nodup_append.1 hnd).2.2 w hw x List.mem_cons_self
    exact this h
  have hb' : ∀ w ∈ b', w ≠ x := fun w hw h ↦
    (List.nodup_cons.1 (List.nodup_append.1 hnd).2.1).1 (h ▸ hw)
  let f : (∀ x, Finset (n x)) → V → List (Mode n (fun _ : E ↦ M) (fun _ : E ↦ M)) :=
    fun S x ↦ vertexPhysical E M x (S x)
  have h7 : ∀ L : List V, (∀ w ∈ L, w ≠ x) →
      L.flatMap (f (Function.update S x (insert i (S x)))) = L.flatMap (f S) := fun L hL ↦
    List.flatMap_congr fun w hw ↦ by simp only [f, Function.update_of_ne (hL w hw)]
  refine ⟨b.flatMap (f S) ++ a.map fun i ↦ .inl ⟨x, i⟩,
    (a'.map fun i ↦ .inl ⟨x, i⟩) ++ b'.flatMap (f S), ?_, ?_, ?_⟩
  · rw [allPhysical, h5, List.flatMap_append, List.flatMap_cons, vertexPhysical, h1,
      List.map_append]
    simp only [List.append_assoc]
    rfl
  · rw [allPhysical, h5, List.flatMap_append, List.flatMap_cons, vertexPhysical,
      Function.update_self, h2, List.map_append, List.map_cons]
    change b.flatMap (f _) ++ (_ ++ b'.flatMap (f _)) = _
    rw [h7 b hb, h7 b' hb']
    simp only [List.append_assoc, List.cons_append]
  · have h8 : b.toFinset = Finset.univ.filter (· < x) := by
      have h9 := h5 ▸ Finset.pairwise_sort (Finset.univ : Finset V) (· ≤ ·)
      rw [List.pairwise_append, List.pairwise_cons] at h9
      ext w
      simp only [List.mem_toFinset, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun hw ↦ lt_of_le_of_ne (h9.2.2 w hw x List.mem_cons_self) (hb w hw), fun hw ↦ ?_⟩
      have h10 : w ∈ b ++ x :: b' := h5 ▸ (by simp)
      rcases List.mem_append.1 h10 with h | h
      · exact h
      · rcases List.mem_cons.1 h with rfl | h
        · exact (lt_irrefl _ hw).elim
        · exact (hw.not_ge (h9.2.1.1 w h)).elim
    rw [List.length_append, List.length_map, h3, List.length_flatMap, ← h8,
      List.sum_toFinset _ (List.nodup_append.1 hnd).1]
    simp [f, vertexPhysical, Finset.length_sort]

/-- **A creation operator on an occupied state**: the sign of the string over the vertices before
`x`, times the action at the vertex `x`. -/
theorem cdag_occupiedState (S : ∀ x, Finset (n x)) {x : V} {i : n x} (hi : i ∉ S x) :
    cdag (.inl ⟨x, i⟩) (occupiedState E M S) =
      ((∏ w with w < x, paritySign (S w).card) * paritySign ((S x).filter (· < i)).card) •
        occupiedState E M (Function.update S x (insert i (S x))) := by
  obtain ⟨l, l', h1, h2, h3⟩ := exists_allPhysical_insert (E := E) (M := M) S hi
  have h4 := createList_mul_createList [.inl ⟨x, i⟩] l
  rw [List.length_singleton, Nat.cast_one, one_mul, h3, createList_cons, createList_nil,
    mul_one, Nat.cast_add, Nat.cast_sum, paritySign_add, paritySign_sum] at h4
  have h5 := congrArg (fun X ↦ (X * createList l') 1) h4
  simp only [smul_mul_assoc, mul_assoc] at h5
  rw [occupiedState, occupiedState, h1, h2, createList_append, createList_append, createList_cons]
  exact h5

theorem cdag_occupiedState_of_mem (S : ∀ x, Finset (n x)) {x : V} {i : n x} (hi : i ∈ S x) :
    cdag (.inl ⟨x, i⟩) (occupiedState E M S) = 0 := by
  obtain ⟨y, hy⟩ := exists_createList_eq (mem_allPhysical (E := E) (M := M).2 hi)
  rw [occupiedState, hy, mul_apply_eq_comp, ← mul_apply_eq_comp, cdag_mul_self,
    LinearMap.zero_apply]

/-- **An annihilation operator on an occupied state**, with the same sign. -/
theorem c_occupiedState (S : ∀ x, Finset (n x)) {x : V} {i : n x} (hi : i ∈ S x) :
    c (.inl ⟨x, i⟩) (occupiedState E M S) =
      ((∏ w with w < x, paritySign (S w).card) * paritySign ((S x).filter (· < i)).card) •
        occupiedState E M (Function.update S x ((S x).erase i)) := by
  set S₀ := Function.update S x ((S x).erase i) with hS₀
  have h0 : S₀ x = (S x).erase i := Function.update_self ..
  have hi' : i ∉ S₀ x := by rw [h0]; exact Finset.notMem_erase _ _
  have h1 : Function.update S₀ x (insert i (S₀ x)) = S := by
    rw [h0, Finset.insert_erase hi, hS₀, Function.update_idem, Function.update_eq_self]
  have h2 : ∏ w with w < x, paritySign (S₀ w).card = ∏ w with w < x, paritySign (S w).card :=
    Finset.prod_congr rfl fun w hw ↦ by
      rw [hS₀, Function.update_of_ne (Finset.mem_filter.1 hw).2.ne]
  have h3 : (S₀ x).filter (· < i) = (S x).filter (· < i) := by
    rw [h0]
    ext k
    simp only [Finset.mem_filter, Finset.mem_erase]
    exact ⟨fun h ↦ ⟨h.1.2, h.2⟩, fun h ↦ ⟨⟨h.2.ne, h.1⟩, h.2⟩⟩
  have h4 := cdag_occupiedState (E := E) (M := M) S₀ hi'
  rw [h1, h2, h3] at h4
  set y := (∏ w with w < x, paritySign (S w).card) * paritySign ((S x).filter (· < i)).card with hy
  have h5 : y * y = 1 := by
    rw [hy, mul_mul_mul_comm, paritySign_mul_self, mul_one, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun w _ ↦ paritySign_mul_self _
  have h6 := DFunLike.congr_fun (c_cdag_self (.inl ⟨x, i⟩ : Mode n (fun _ : E ↦ M) fun _ ↦ M))
    (occupiedState E M S₀)
  rw [LinearMap.add_apply, mul_apply_eq_comp, mul_apply_eq_comp,
    show c (.inl ⟨x, i⟩) (occupiedState E M S₀) = 0 from
      c_createList_eq_zero (fun h ↦ hi' (mem_allPhysical.1 h)) (c_one _), map_zero, add_zero, h4,
    map_smul] at h6
  have h7 := congrArg (y • ·) h6
  simp only [smul_smul, h5, one_smul] at h7
  exact h7

theorem c_occupiedState_of_notMem (S : ∀ x, Finset (n x)) {x : V} {i : n x} (hi : i ∉ S x) :
    c (.inl ⟨x, i⟩) (occupiedState E M S) = 0 :=
  c_createList_eq_zero (fun h ↦ hi (mem_allPhysical.1 h)) (c_one _)

end FermionicPEPS

end LGT

end
