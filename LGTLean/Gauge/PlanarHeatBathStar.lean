/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.PlanarChart
import LGTLean.Net.HaarMean
import LGTLean.Net.HeatBathSymmetry

/-!
# Extending a planar heat-bath estimate across a gauge star

At an interior vertex a gauge transformation acts transitively on each of the four
incident links, even for nonabelian or disconnected compact groups. The inverse gap on
the four links is at most `r³` if all plaquette weights lie in `[a, r a]`. Indeed, only two
plaquettes couple the incoming pair to the outgoing pair, and only one couples the two
links of each pair.

Thus a bound at least `r³` on a region containing three incident links extends with **no
loss** to include the fourth. This is an inequality for all functions, even those carrying
a nontrivial gauge charge.
-/

noncomputable section

open MeasureTheory Finset

namespace LGT

open HeatBath

variable {E G : Type*} [Group G] [TopologicalSpace G] {w : G → ℝ} {a r : ℝ}

/-- A positive continuous class function with uniform lower bound `a` and ratio at most `r`. -/
structure PlaquetteBounds (w : G → ℝ) (a r : ℝ) : Prop where
  /-- The plaquette weight is continuous. -/
  continuous : Continuous w
  /-- Basepoint independence. -/
  central : ∀ g h, w (h * g * h⁻¹) = w g
  /-- The lower bound is strictly positive. -/
  lower_pos : 0 < a
  /-- The single-plaquette comparison. -/
  bounds : ∀ g, a ≤ w g ∧ w g ≤ r * a

theorem PlaquetteBounds.pos (hw : PlaquetteBounds w a r) (g : G) : 0 < w g :=
  hw.lower_pos.trans_le (hw.bounds g).1

theorem PlaquetteBounds.one_le (hw : PlaquetteBounds w a r) : 1 ≤ r :=
  le_of_mul_le_mul_right (by rw [one_mul]; exact (hw.bounds 1).1.trans (hw.bounds 1).2)
    hw.lower_pos

/-- The bounds exist for every positive continuous class function on a compact group. -/
theorem PlaquetteBounds.exists_of_pos [CompactSpace G] (hc : Continuous w)
    (hw : ∀ g, 0 < w g) (hclass : ∀ g h, w (h * g * h⁻¹) = w g) :
    ∃ a r, PlaquetteBounds w a r := by
  obtain ⟨m, _, hmin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hc.continuousOn
  obtain ⟨M, _, hmax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hc.continuousOn
  refine ⟨w m, w M / w m, hc, hclass, hw m, fun g ↦ ⟨hmin (Set.mem_univ g), ?_⟩⟩
  rw [div_mul_cancel₀ _ (hw m).ne']
  exact hmax (Set.mem_univ g)

variable [IsTopologicalGroup G]

theorem PlaquetteBounds.inv (hw : PlaquetteBounds w a r) :
    PlaquetteBounds (fun g ↦ w g⁻¹) a r where
  continuous := hw.continuous.comp continuous_inv
  central g h := by simpa [mul_assoc] using hw.central g⁻¹ h
  lower_pos := hw.lower_pos
  bounds g := hw.bounds g⁻¹

namespace PlanarChart

variable {W : Weight E G} {M N : ℕ} (C : PlanarChart W.val w M N)
  (hw : PlaquetteBounds w a r)

/-- The Boltzmann factor of a single face in a chart. -/
def factor (p : ℕ × ℕ) : C(E → G, ℝ) :=
  ⟨fun x ↦ w (planarHolonomy C.h C.v x p.1 p.2),
    hw.continuous.comp (by unfold planarHolonomy; fun_prop)⟩

variable [DecidableEq E] {i j k l : ℕ}

/-- The links of a face, without orientation. -/
def face (p : ℕ × ℕ) : Finset E :=
  {C.h p.1 p.2, C.v p.1 p.2, C.h p.1 (p.2 + 1), C.v (p.1 + 1) p.2}

omit [IsTopologicalGroup G] in
theorem h_mem_face (hi : i < M) (hj₀ : 0 < j) (hj : j < N) (hk : k < M) (hl : l < N) :
    C.h i j ∈ C.face (k, l) ↔ k = i ∧ (l = j ∨ l + 1 = j) := by
  simp only [face, mem_insert, mem_singleton]
  constructor
  · rintro (h | h | h | h)
    · obtain ⟨rfl, rfl⟩ := C.h_inj hk hl.le hi hj₀ hj h.symm
      exact ⟨rfl, .inl rfl⟩
    · exact (C.v_ne_h hk.le hl hi hj₀ hj h.symm).elim
    · obtain ⟨rfl, rfl⟩ := C.h_inj hk hl hi hj₀ hj h.symm
      exact ⟨rfl, .inr rfl⟩
    · exact (C.v_ne_h hk hl hi hj₀ hj h.symm).elim
  · rintro ⟨rfl, (rfl | rfl)⟩ <;> simp

omit [IsTopologicalGroup G] in
theorem v_mem_face (hi₀ : 0 < i) (hi : i < M) (hj : j < N) (hk : k < M) (hl : l < N) :
    C.v i j ∈ C.face (k, l) ↔ (k = i ∨ k + 1 = i) ∧ l = j := by
  simp only [face, mem_insert, mem_singleton]
  constructor
  · rintro (h | h | h | h)
    · exact (C.h_ne_v hk hl.le hi₀ hi hj h.symm).elim
    · obtain ⟨rfl, rfl⟩ := C.v_inj hk.le hl hi₀ hi hj h.symm
      exact ⟨.inl rfl, rfl⟩
    · exact (C.h_ne_v hk hl hi₀ hi hj h.symm).elim
    · obtain ⟨rfl, rfl⟩ := C.v_inj hk hl hi₀ hi hj h.symm
      exact ⟨.inr rfl, rfl⟩
  · rintro ⟨(rfl | rfl), rfl⟩ <;> simp

theorem off_factor {A : Finset E} {p : ℕ × ℕ} (h : Disjoint A (C.face p)) :
    Off A (C.factor hw p) := by
  intro x y hxy
  have he (e : E) (he : e ∈ C.face p) : x e = y e :=
    hxy e (disjoint_right.mp h he)
  change w (planarHolonomy _ _ _ _ _) = w (planarHolonomy _ _ _ _ _)
  unfold planarHolonomy
  rw [he (C.h _ _) (by simp [face]), he (C.v _ _) (by simp [face]),
    he (C.h _ (_ + 1)) (by simp [face]), he (C.v (_ + 1) _) (by simp [face])]

/-- The exterior factor of any subrectangle is continuous even though a chart does not
require continuity of its rest term. -/
theorem factorization {i₀ i₁ j₀ j₁ : ℕ} (hi : i₁ ≤ M) (hj : j₁ ≤ N) :
    ∃ u : C(E → G, ℝ), (∀ x, 0 < u x) ∧ Off (C.region i₀ i₁ j₀ j₁) u ∧
      W.val = u * ∏ p ∈ Ico i₀ i₁ ×ˢ Ico j₀ j₁, C.factor hw p := by
  let I := Ico i₀ i₁ ×ˢ Ico j₀ j₁
  let J := range M ×ˢ range N
  let D := ∏ p ∈ I, C.factor hw p
  have hD (x : E → G) : 0 < D x := by
    simp only [D, prod_apply]
    exact prod_pos fun _ _ ↦ hw.pos _
  let u : C(E → G, ℝ) := ⟨fun x ↦ W.val x / D x, W.val.continuous.div D.continuous
    fun x ↦ (hD x).ne'⟩
  have sub : I ⊆ J := by
    simp only [I, J, subset_iff, mem_product, mem_Ico, mem_range]
    exact fun _ h ↦ ⟨h.1.2.trans_le hi, h.2.2.trans_le hj⟩
  have hu (x : E → G) : u x = C.rest x *
      ∏ p ∈ J \ I, w (planarHolonomy C.h C.v x p.1 p.2) := by
    apply (div_eq_iff (hD x).ne').mpr
    rw [C.weight_eq, mul_assoc]
    simp only [D, prod_apply, factor, ContinuousMap.coe_mk]
    rw [prod_sdiff sub]
  refine ⟨u, fun x ↦ div_pos (W.pos x) (hD x), ?_, ?_⟩
  · intro x y hxy
    rw [hu, hu, C.rest_congr_region hi hj hxy]
    refine congrArg _ (prod_congr rfl fun p hp ↦ congrArg w ?_)
    simp only [J, I, mem_sdiff, mem_product, mem_range, mem_Ico] at hp
    exact C.planarHolonomy_congr hi hj hp.1.1 hp.1.2
      (fun h ↦ hp.2 ⟨⟨h.1, h.2.1⟩, h.2.2⟩) hxy
  · ext x
    exact (div_mul_cancel₀ _ (hD x).ne').symm

/-! ### Geometry of the four links incident to the vertex `(i + 1, j + 1)` -/

private def outgoing (i j : ℕ) : Finset E := {C.h (i + 1) (j + 1), C.v (i + 1) (j + 1)}

private def incoming (i j : ℕ) : Finset E := {C.h i (j + 1), C.v (i + 1) j}

/-- The four links incident to the top right vertex of the face `(i, j)`. -/
def vertexStar (i j : ℕ) : Finset E := C.outgoing i j ∪ C.incoming i j

section Geometry

omit [IsTopologicalGroup G]

theorem vertexStar_eq (i j : ℕ) : C.vertexStar i j =
    {C.h (i + 1) (j + 1), C.v (i + 1) (j + 1)} ∪ {C.h i (j + 1), C.v (i + 1) j} := rfl

omit [DecidableEq E] in
private theorem h_eq (hi : i < M) (hj₀ : 0 < j) (hj : j < N) (hk : k < M) (hl : l ≤ N) :
    C.h k l = C.h i j ↔ k = i ∧ l = j :=
  ⟨C.h_inj hk hl hi hj₀ hj, by rintro ⟨rfl, rfl⟩; rfl⟩

omit [DecidableEq E] in
private theorem v_eq (hi₀ : 0 < i) (hi : i < M) (hj : j < N) (hk : k ≤ M) (hl : l < N) :
    C.v k l = C.v i j ↔ k = i ∧ l = j :=
  ⟨C.v_inj hk hl hi₀ hi hj, by rintro ⟨rfl, rfl⟩; rfl⟩

variable (hi : i + 1 < M) (hj : j + 1 < N)

include hi hj

private theorem star_disjoint : Disjoint (C.outgoing i j) (C.incoming i j) := by
  simp only [outgoing, incoming, disjoint_insert_left, disjoint_singleton_left,
    mem_insert, mem_singleton, C.h_eq (by omega : i < M) (by omega) hj hi hj.le,
    C.h_ne_v hi hj.le (by omega) hi (by omega : j < N),
    C.v_ne_h hi.le hj (by omega : i < M) (by omega) hj,
    C.v_eq (by omega) hi (by omega : j < N) hi.le hj]
  simp

theorem vertexStar_subset_region {i₀ i₁ j₀ j₁ : ℕ} (hi₁ : i₁ ≤ M) (hj₁ : j₁ ≤ N)
    (hil : i₀ ≤ i) (hir : i + 1 < i₁) (hjl : j₀ ≤ j) (hjr : j + 1 < j₁) :
    C.vertexStar i j ⊆ C.region i₀ i₁ j₀ j₁ := by
  simp only [vertexStar, outgoing, incoming, union_subset_iff, insert_subset_iff,
    singleton_subset_iff, C.h_mem_region hi₁ hj₁ hi hj.le,
    C.h_mem_region hi₁ hj₁ (by omega : i < M) hj.le, C.v_mem_region hi₁ hj₁ hi.le hj,
    C.v_mem_region hi₁ hj₁ hi.le (by omega : j < N)]
  omega

private def rotate (i j : ℕ) (e : E) (g x : G) : G :=
  (if e ∈ C.outgoing i j then g else 1) * x *
    (if e ∈ C.incoming i j then g else 1)⁻¹

private def atVertex (i j k l : ℕ) (g : G) : G :=
  if k = i + 1 ∧ l = j + 1 then g else 1

private theorem rotate_h (hk : k < M) (hl : l ≤ N) (g x : G) :
    C.rotate i j (C.h k l) g x =
      atVertex i j k l g * x * (atVertex i j (k + 1) l g)⁻¹ := by
  simp only [rotate, outgoing, incoming, atVertex, mem_insert, mem_singleton,
    C.h_eq hi (by omega) hj hk hl, C.h_eq (by omega : i < M) (by omega) hj hk hl,
    C.h_ne_v hk hl (by omega) hi (by omega : j < N), C.h_ne_v hk hl (by omega) hi hj,
    or_false, Nat.add_right_cancel_iff]

private theorem rotate_v (hk : k ≤ M) (hl : l < N) (g x : G) :
    C.rotate i j (C.v k l) g x =
      atVertex i j k l g * x * (atVertex i j k (l + 1) g)⁻¹ := by
  simp only [rotate, outgoing, incoming, atVertex, mem_insert, mem_singleton,
    C.v_eq (by omega) hi hj hk hl, C.v_eq (by omega) hi (by omega : j < N) hk hl,
    C.v_ne_h hk hl (by omega : i < M) (by omega) hj, C.v_ne_h hk hl hi (by omega) hj,
    false_or, Nat.add_right_cancel_iff]

private theorem rotate_transitive {e : E} (he : e ∈ C.vertexStar i j) (x y : G) :
    ∃ g, C.rotate i j e g x = y := by
  rcases mem_union.mp he with h | h
  · exact ⟨y * x⁻¹, by simp [rotate, h, disjoint_left.mp (C.star_disjoint hi hj) h, mul_assoc]⟩
  · exact ⟨y⁻¹ * x, by simp [rotate, h, disjoint_right.mp (C.star_disjoint hi hj) h,
      ← mul_assoc]⟩

end Geometry

omit [IsTopologicalGroup G] in
private theorem rotate_fixed (i j : ℕ) (e : E) (he : e ∉ C.vertexStar i j) (g x : G) :
    C.rotate i j e g x = x := by
  simp only [vertexStar, mem_union, not_or] at he
  simp [rotate, he]

include hw in
omit [IsTopologicalGroup G] in
private theorem rotate_invariant (hi : i + 1 < M) (hj : j + 1 < N) (g : G) (x : E → G) :
    W.val (fun e ↦ C.rotate i j e g (x e)) = W.val x := by
  rw [C.weight_eq, C.weight_eq, C.rest_congr_region (i₀ := 0) (j₀ := 0)
    (le_refl M) (le_refl N) (ω' := x)]
  · refine congrArg _ (prod_congr rfl ?_)
    rintro ⟨k, l⟩ hp
    simp only [mem_product, mem_range] at hp
    obtain ⟨hk, hl⟩ := hp
    rw [← hw.central (planarHolonomy C.h C.v x k l) (atVertex i j (k + 1) l g)]
    simp only [planarHolonomy, C.rotate_h hi hj hk hl.le, C.rotate_v hi hj hk.le hl,
      C.rotate_h hi hj hk hl, C.rotate_v hi hj hk hl]
    congr 1
    group
  · intro e he
    exact C.rotate_fixed i j e (fun h ↦ he
      (C.vertexStar_subset_region hi hj le_rfl le_rfl (Nat.zero_le _) hi (Nat.zero_le _) hj h)) g _

/-! ### The cost of the star -/

include hw in
private theorem cut_of_faces {A B : Finset E} (h : A ∪ B ⊆ C.region 0 M 0 N)
    (D : Finset (ℕ × ℕ)) {n : ℕ} (hd : #D ≤ n)
    (hfaces : ∀ k l, k < M → l < N → ¬Disjoint A (C.face (k, l)) →
      ¬Disjoint B (C.face (k, l)) → (k, l) ∈ D) : W.Cut A B (r ^ n) := by
  obtain ⟨u, hu, hoff, he⟩ := C.factorization hw (i₀ := 0) (j₀ := 0) le_rfl le_rfl
  refine Weight.cut_of_product _ D hd hu (hoff.subset h) he hw.one_le
    (a := fun _ ↦ a) (fun _ _ ↦ hw.lower_pos) (fun _ _ _ ↦ hw.bounds _) ?_
  rintro ⟨k, l⟩ hp hn
  simp only [mem_product, mem_Ico] at hp
  by_cases ha : Disjoint A (C.face (k, l))
  · exact .inl (C.off_factor hw ha)
  · exact .inr (C.off_factor hw (by_contra fun hb ↦ hn (hfaces k l hp.1.2 hp.2.2 ha hb)))

variable [Fintype E] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] (ν : Measure G) [IsProbabilityMeasure ν]

include hw in
/-- The inverse gap on the four links at an interior vertex is at most `r³`. -/
theorem poincare_vertexStar (hi : i + 1 < M) (hj : j + 1 < N) :
    W.Poincare (fun _ ↦ ν) (C.vertexStar i j) (r ^ 3) := by
  have sub := C.vertexStar_subset_region hi hj le_rfl le_rfl (Nat.zero_le _) hi (Nat.zero_le _) hj
  have hc : W.Cut (C.outgoing i j) (C.incoming i j) (r ^ 2) := by
    apply C.cut_of_faces hw sub {(i + 1, j), (i, j + 1)} (by simp)
    intro k l hk hl
    simp only [outgoing, incoming, disjoint_insert_left, disjoint_singleton_left,
      C.h_mem_face hi (by omega) hj hk hl,
      C.h_mem_face (by omega : i < M) (by omega) hj hk hl,
      C.v_mem_face (by omega) hi hj hk hl,
      C.v_mem_face (by omega) hi (by omega : j < N) hk hl, mem_insert, mem_singleton, Prod.mk.injEq]
    omega
  have hpair (k l : ℕ) (hk : k < M) (hl : l < N)
      (hsub : ({C.h k (j + 1), C.v (i + 1) l} : Finset E) ⊆ C.region 0 M 0 N)
      (f : C(E → G, ℝ)) :
      W.energy (fun _ ↦ ν) {C.h k (j + 1), C.v (i + 1) l} f ≤
        r * ∑ e ∈ ({C.h k (j + 1), C.v (i + 1) l} : Finset E),
          W.energy (fun _ ↦ ν) {e} f := by
    have h : W.Cut {C.h k (j + 1)} {C.v (i + 1) l} (r ^ 1) := by
      apply C.cut_of_faces hw (by simpa only [singleton_union] using hsub) {(k, l)} (by simp)
      intro s t hs ht
      simp only [disjoint_singleton_left, C.h_mem_face hk (by omega) hj hs ht,
        C.v_mem_face (by omega) hi hl hs ht, mem_singleton, Prod.mk.injEq]
      omega
    have hr := zero_le_one.trans hw.one_le
    simpa [C.h_ne_v hk hj.le (by omega) hi hl] using
      h.energy_union_le (fun _ ↦ ν) (pow_nonneg hr 1) f
  intro f
  rw [vertexStar, sum_union (C.star_disjoint hi hj)]
  refine (hc.energy_union_le (fun _ ↦ ν) (sq_nonneg r) f).trans ?_
  have h₁ := hpair _ _ hi hj (subset_trans subset_union_left sub) f
  have h₂ := hpair i j (by omega) (by omega) (subset_trans subset_union_right sub) f
  refine (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (sq_nonneg r)).trans ?_
  rw [← mul_add, ← mul_assoc, ← pow_succ]
  exact le_rfl

variable [ν.IsHaarMeasure]

private def starSymmetry (hi : i + 1 < M) (hj : j + 1 < N) :
    Weight.Symmetry (fun _ ↦ ν) W G (C.vertexStar i j) where
  act := C.rotate i j
  continuous e := by
    change Continuous (fun p : G × G ↦ C.rotate i j e p.1 p.2)
    by_cases ho : e ∈ C.outgoing i j <;> by_cases ht : e ∈ C.incoming i j <;>
      simp only [rotate, ho, ht, ite_true, ite_false] <;> fun_prop
  mul e g h x := by
    by_cases ho : e ∈ C.outgoing i j <;> by_cases ht : e ∈ C.incoming i j <;>
      simp [rotate, ho, ht, mul_assoc]
  fixed := C.rotate_fixed i j
  preserving e g := by
    have : ν.IsMulRightInvariant := RepFunctions.isMulRightInvariant_of_compactSpace ν
    exact (measurePreserving_mul_right ν _).comp (measurePreserving_mul_left ν _)
  invariant := C.rotate_invariant hw hi hj

include hw in
/-- **Gauge extension without loss.** Knowing the estimate on any three of the four links
at a vertex suffices to insert the last one, even when the region contains other links. -/
theorem poincare_insert_of_vertexStar (hi : i + 1 < M) (hj : j + 1 < N)
    {A : Finset E} {e : E} (he : e ∈ C.vertexStar i j) (hm : C.vertexStar i j ⊆ insert e A)
    {K : ℝ} (hK : r ^ 3 ≤ K) (h : W.Poincare (fun _ ↦ ν) A K) :
    W.Poincare (fun _ ↦ ν) (insert e A) K := by
  have : ν.IsMulRightInvariant := RepFunctions.isMulRightInvariant_of_compactSpace ν
  exact (C.starSymmetry hw ν hi hj).poincare_insert ν (C.rotate_transitive hi hj he)
    hm ((pow_nonneg (zero_le_one.trans hw.one_le) _).trans hK) h
    ((C.poincare_vertexStar hw ν hi hj).mono hK)

end PlanarChart

end LGT
