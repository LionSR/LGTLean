/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.PlanarChart
import LGTLean.Net.ChainEntropy
import LGTLean.Net.HaarMean
import LGTLean.Net.HeatBathMotion

/-!
# Extending a planar heat-bath estimate across a gauge star

At an interior vertex a gauge transformation acts transitively on each of the four
incident links, even for nonabelian or disconnected compact groups. The inverse gap on
the four links is at most `16 r²` if all plaquette weights lie in `[a, r a]`. The proof
opens the four-cycle at a single face and uses a scan with consistent prefix laws.

Thus a bound at least `16 r²` on a region containing three incident links extends with **no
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
/-- Each link is incident to at most two interior vertices, even in a chart with
identifications along the boundary. -/
theorem card_vertexStars_le_two (D : Finset (ℕ × ℕ))
    (hd : ∀ b ∈ D, b.1 + 1 < M ∧ b.2 + 1 < N) (e : E) :
    #{b ∈ D | e ∈ C.vertexStar b.1 b.2} ≤ 2 := by
  rcases (D.filter fun b ↦ e ∈ C.vertexStar b.1 b.2).eq_empty_or_nonempty with h | ⟨b, hb⟩
  · rw [h, card_empty]
    decide
  obtain ⟨hb, he⟩ := mem_filter.mp hb
  obtain ⟨h₁, h₂⟩ := hd b hb
  have hreg := C.vertexStar_subset_region h₁ h₂ le_rfl le_rfl (Nat.zero_le _) h₁
    (Nat.zero_le _) h₂ he
  have hc (p q : ℕ × ℕ) : #({p, q} : Finset _) ≤ 2 :=
    (card_insert_le _ _).trans (by simp)
  obtain ⟨i, j, ⟨_, hi, hj₀, hj⟩, rfl⟩ | ⟨i, j, ⟨hi₀, hi, _, hj⟩, rfl⟩ :=
    C.exists_of_mem_region hreg
  · refine (card_le_card ?_).trans (hc (i - 1, j - 1) (i, j - 1))
    rintro ⟨k, l⟩ h
    obtain ⟨hk, hl⟩ := hd _ (mem_filter.mp h).1
    have he := (mem_filter.mp h).2
    simp only [vertexStar_eq, mem_union, mem_insert, mem_singleton, Prod.mk.injEq] at he ⊢
    rcases he with (h | h) | (h | h)
    · have := C.h_inj hk hl.le hi hj₀ hj h.symm
      omega
    · exact (C.v_ne_h hk.le hl hi hj₀ hj h.symm).elim
    · have := C.h_inj (by omega : k < M) hl.le hi hj₀ hj h.symm
      omega
    · exact (C.v_ne_h hk.le (by omega : l < N) hi hj₀ hj h.symm).elim
  · refine (card_le_card ?_).trans (hc (i - 1, j - 1) (i - 1, j))
    rintro ⟨k, l⟩ h
    obtain ⟨hk, hl⟩ := hd _ (mem_filter.mp h).1
    have he := (mem_filter.mp h).2
    simp only [vertexStar_eq, mem_union, mem_insert, mem_singleton, Prod.mk.injEq] at he ⊢
    rcases he with (h | h) | (h | h)
    · exact (C.h_ne_v hk hl.le hi₀ hi hj h.symm).elim
    · have := C.v_inj hk.le hl hi₀ hi hj h.symm
      omega
    · exact (C.h_ne_v (by omega : k < M) hl.le hi₀ hi hj h.symm).elim
    · have := C.v_inj hk.le (by omega : l < N) hi₀ hi hj h.symm
      omega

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

/-! ### Haar integration at a face -/

variable [Fintype E] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] (ν : Measure G) [IsProbabilityMeasure ν] [ν.IsHaarMeasure]

private theorem off_resample_of_translate {A : Finset E} {e : E} {φ : C(E → G, ℝ)}
    {g : G → ℝ} (hc : Continuous g)
    (h : ∀ x, ∃ s t : G, ∀ y, φ (({e} : Finset E).piecewise y x) = g (s * y e * t)) :
    Off A (resample (fun _ ↦ ν) {e} φ) := by
  have : ν.IsMulRightInvariant := RepFunctions.isMulRightInvariant_of_compactSpace ν
  have he (x) : resample (fun _ ↦ ν) {e} φ x = ∫ z, g z ∂ν := by
    obtain ⟨s, t, hst⟩ := h x
    have hm : MeasurePreserving (fun y : E → G ↦ s * y e * t)
        (Measure.pi fun _ ↦ ν) ν := (measurePreserving_mul_right ν t).comp
      ((measurePreserving_mul_left ν s).comp (measurePreserving_eval _ e))
    simp only [resample_apply, hst]
    rw [← integral_map hm.measurable.aemeasurable hc.aestronglyMeasurable, hm.map_eq]
  exact fun x y _ ↦ (he x).trans (he y).symm

/-- Averaging any interior link on a plaquette removes *all* dependence on the other
links, with either orientation. No inversion symmetry of the weight is needed. -/
theorem off_resample_factor {A : Finset E} {e : E} {i₀ i₁ j₀ j₁ : ℕ}
    (hi : i₁ ≤ M) (hj : j₁ ≤ N) (hk : k < M) (hl : l < N)
    (he : e ∈ C.region i₀ i₁ j₀ j₁) (hf : e ∈ C.face (k, l)) :
    Off A (resample (fun _ ↦ ν) {e} (C.factor hw (k, l))) := by
  obtain ⟨i, j, hij, rfl⟩ | ⟨i, j, hij, rfl⟩ := C.exists_of_mem_region he
  · have hj' : 0 < j := by omega
    have hj'' : j < N := by omega
    obtain ⟨rfl, rfl | rfl⟩ := (C.h_mem_face (by omega) hj' hj'' hk hl).mp hf
    · apply off_resample_of_translate ν hw.inv.continuous
      intro x
      refine ⟨x (C.v (k + 1) l) * (x (C.h k (l + 1)))⁻¹ * (x (C.v k l))⁻¹, 1, fun y ↦ ?_⟩
      simp [factor, planarHolonomy, C.h_eq hk hj' hj'' hk hl,
        C.v_ne_h hk.le hl hk hj' hj'', C.v_ne_h hk hl hk hj' hj'', mul_assoc]
    · apply off_resample_of_translate ν hw.continuous
      intro x
      refine ⟨(x (C.h k l))⁻¹ * x (C.v k l), (x (C.v (k + 1) l))⁻¹, fun y ↦ ?_⟩
      simp [factor, planarHolonomy, C.h_eq hk hj' hj'' hk hl.le,
        C.v_ne_h hk.le hl hk hj' hj'', C.v_ne_h hk hl hk hj' hj'']
  · have hi' : 0 < i := by omega
    have hi'' : i < M := by omega
    obtain ⟨rfl | rfl, rfl⟩ := (C.v_mem_face hi' hi'' (by omega) hk hl).mp hf
    · apply off_resample_of_translate ν hw.continuous
      intro x
      refine ⟨(x (C.h k l))⁻¹, x (C.h k (l + 1)) * (x (C.v (k + 1) l))⁻¹, fun y ↦ ?_⟩
      simp [factor, planarHolonomy, C.v_eq hi' hi'' hl hk hl,
        C.h_ne_v hk hl.le hi' hi'' hl, C.h_ne_v hk hl hi' hi'' hl, mul_assoc]
    · apply off_resample_of_translate ν hw.inv.continuous
      intro x
      refine ⟨1, (x (C.h k (l + 1)))⁻¹ * (x (C.v k l))⁻¹ * x (C.h k l), fun y ↦ ?_⟩
      simp [factor, planarHolonomy, C.v_eq hi' hi'' hl hk.le hl,
        C.h_ne_v hk hl.le hi' hi'' hl, C.h_ne_v hk hl hi' hi'' hl, mul_assoc]

/-! ### The cost of the star -/

include hw in
/-- The four incident links form a cycle. Delete one factor, use a four-step scan around
the remaining path, then restore the omitted factor. -/
private theorem vertexStar_estimates (hi : i + 1 < M) (hj : j + 1 < N) :
    W.Poincare (fun _ ↦ ν) (C.vertexStar i j) (16 * r ^ 2) ∧
    W.Tensorizes (fun _ ↦ ν) (C.vertexStar i j) (1280 * r ^ 2 * (1 + 2 * Real.log r)) := by
  let A := C.vertexStar i j
  let I : Finset (ℕ × ℕ) := {(i + 1, j + 1), (i, j + 1), (i, j)}
  let p (e : E) : ℕ := if e = C.h (i + 1) (j + 1) then 0 else
    if e = C.v (i + 1) (j + 1) then 1 else if e = C.h i (j + 1) then 2 else 3
  let q (b : ℕ × ℕ) : ℕ := if b.1 = i + 1 then 0 else if b.2 = j + 1 then 1 else 2
  have hi' : i < M := by omega
  have hj' : j < N := by omega
  have p₀ : p (C.h (i + 1) (j + 1)) = 0 := by simp [p]
  have p₁ : p (C.v (i + 1) (j + 1)) = 1 := by
    simp [p, C.v_ne_h hi.le hj hi (by omega) hj]
  have p₂ : p (C.h i (j + 1)) = 2 := by
    simp [p, C.h_eq hi (by omega) hj hi' hj.le, C.h_ne_v hi' hj.le (by omega) hi hj]
  have p₃ : p (C.v (i + 1) j) = 3 := by
    simp [p, C.v_ne_h hi.le hj' hi (by omega) hj, C.v_ne_h hi.le hj' hi' (by omega) hj,
      C.v_eq (by omega) hi hj hi.le hj']
  have hp : Set.InjOn p ↑A := by
    simp only [Set.InjOn, mem_coe, A, vertexStar_eq, mem_union, mem_insert, mem_singleton]
    grind
  have hq : Set.InjOn q ↑I := by
    simp only [Set.InjOn, mem_coe, I, mem_insert, mem_singleton]
    rintro b (rfl | rfl | rfl) c (rfl | rfl | rfl) <;> simp [q]
  have sub : A ⊆ C.region i (i + 2) j (j + 2) :=
    C.vertexStar_subset_region hi hj hi hj le_rfl (Nat.lt_succ_self _) le_rfl (Nat.lt_succ_self _)
  obtain ⟨u, hu, hoff, he⟩ := C.factorization hw (i₀ := i) (j₀ := j) (i₁ := i + 2)
    (j₁ := j + 2) hi hj
  let U : Weight E G := ⟨u * ∏ b ∈ I, C.factor hw b, fun x ↦ by
    rw [mul_apply, prod_apply]
    exact mul_pos (hu x) (prod_pos fun _ _ ↦ hw.pos _)⟩
  have hW (x) : W.val x = C.factor hw (i + 1, j) x * U.val x := by
    have pair (n : ℕ) : Ico n (n + 2) = {n, n + 1} := by ext; simp; omega
    rw [he, pair, pair, prod_product]
    simp [U, I]
    ring
  have hr := zero_le_one.trans hw.one_le
  have hs : ∀ b ∈ I, Off (A.filter fun e ↦ p e < 1 * q b ∨ 1 * q b + 1 < p e)
      (C.factor hw b) := by
    rintro ⟨k, l⟩ hb
    simp only [I, mem_insert, mem_singleton, Prod.mk.injEq] at hb
    have hk : k < M := by omega
    have hl : l < N := by omega
    apply C.off_factor
    refine disjoint_left.mpr fun e h hf ↦ ?_
    obtain ⟨h, hbad⟩ := mem_filter.mp h
    simp only [A, vertexStar_eq, mem_union, mem_insert, mem_singleton] at h
    rcases h with (rfl | rfl) | (rfl | rfl) <;>
      simp only [C.h_mem_face hi (by omega) hj hk hl,
        C.h_mem_face hi' (by omega) hj hk hl, C.v_mem_face (by omega) hi hj hk hl,
        C.v_mem_face (by omega) hi hj' hk hl, p₀, p₁, p₂, p₃, q, one_mul] at hf hbad <;>
      split_ifs at hbad <;> omega
  have hb : ∀ b ∈ I, ∀ x, a ≤ C.factor hw b x ∧ C.factor hw b x ≤ r * a :=
    fun _ _ _ ↦ hw.bounds _
  have scan := U.scanBound_of_balanced_intervals (fun _ ↦ ν) A p hp hw.one_le (d := 1)
    (by decide) I q hq hu (hoff.subset sub) (φ := C.factor hw) rfl (a := fun _ ↦ a)
    (fun _ _ ↦ hw.lower_pos) hb hs ?_
  · have hn : ∀ e ∈ A, p e < 4 := by intro e _; simp only [p]; split_ifs <;> decide
    constructor
    · rw [show 16 * r ^ 2 = r * (4 * (4 : ℕ) * r) by norm_num; ring]
      refine Weight.Poincare.mul_factor (U := U) ?_ (by positivity) hw.lower_pos hr
        (φ := C.factor hw (i + 1, j)) (fun x ↦ hw.bounds _) hW
      exact fun f ↦ scan.energy_le_of_order _ hr hp hn f
    · have hl := Real.log_nonneg hw.one_le
      rw [show 1280 * r ^ 2 * (1 + 2 * Real.log r) =
        r * (320 * (4 : ℕ) * r * (1 + 2 * Real.log r)) by norm_num; ring]
      refine Weight.Tensorizes.mul_factor (U := U) ?_ (by positivity) hw.lower_pos hr
        (φ := C.factor hw (i + 1, j)) (fun x ↦ hw.bounds _) hW
      refine scan.tensorizes_of_order _ hw.one_le le_rfl hp ?_ hn
      intro k
      obtain ⟨L, R, _, hl, hr, he⟩ := (U.interval_cuts A p hw.one_le I q hq hu
        (hoff.subset sub) (φ := C.factor hw) rfl (a := fun _ ↦ a)
        (fun _ _ ↦ hw.lower_pos) hb hs).1 k
      exact Weight.Cut.symm ⟨L, R, hl, hr, he⟩
  · intro b hb _
    simp only [I, mem_insert, mem_singleton] at hb
    rcases hb with rfl | rfl | rfl
    · refine ⟨C.v (i + 1) (j + 1), by simp [A, vertexStar_eq], by simp [p₁, q], ?_⟩
      exact C.off_resample_factor hw ν hi hj hi hj (sub (by simp [A, vertexStar_eq]))
        (by simp [face])
    · refine ⟨C.h i (j + 1), by simp [A, vertexStar_eq], by simp [p₂, q], ?_⟩
      exact C.off_resample_factor hw ν hi hj hi' hj (sub (by simp [A, vertexStar_eq]))
        (by simp [face])
    · refine ⟨C.v (i + 1) j, by simp [A, vertexStar_eq], by simp [p₃, q], ?_⟩
      exact C.off_resample_factor hw ν hi hj hi' hj' (sub (by simp [A, vertexStar_eq]))
        (by simp [face])

include hw in
/-- The inverse heat-bath gap on a vertex star is at most `16 r²`. -/
theorem poincare_vertexStar (hi : i + 1 < M) (hj : j + 1 < N) :
    W.Poincare (fun _ ↦ ν) (C.vertexStar i j) (16 * r ^ 2) :=
  (C.vertexStar_estimates hw ν hi hj).1

include hw in
/-- Conditional entropy tensorization on a vertex star. -/
theorem tensorizes_vertexStar (hi : i + 1 < M) (hj : j + 1 < N) :
    W.Tensorizes (fun _ ↦ ν) (C.vertexStar i j) (1280 * r ^ 2 * (1 + 2 * Real.log r)) :=
  (C.vertexStar_estimates hw ν hi hj).2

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
/-- The marginal loses dependence on the fourth link of a star as soon as
it is independent of the other three. -/
theorem off_marginal_of_vertexStar (hi : i + 1 < M) (hj : j + 1 < N)
    {J A : Finset E} {e : E} (he : e ∈ C.vertexStar i j) (hm : C.vertexStar i j ⊆ insert e A)
    (h : Off A (W.marginal (fun _ ↦ ν) J).val) :
    Off (insert e A) (W.marginal (fun _ ↦ ν) J).val :=
  (C.starSymmetry hw ν hi hj).off_marginal_insert (C.rotate_transitive hi hj he) hm h

include hw in
omit [Fintype E] [T2Space G] [SecondCountableTopology G] in
/-- Realize a vertex rotation by small steps of controlled partial cost.
The same transformations work for the variance and entropy estimates. -/
theorem exists_smallStar (hi : i + 1 < M) (hj : j + 1 < N)
    {D : (E → G) → ℝ} {V : Set G} {β c δ ε : ℝ} {n : ℕ}
    (hβ : 0 ≤ β) (hW : ∀ x, W.val x = Real.exp (β * (c - D x)))
    (hD : SmallChanges D V δ) (hδ : 0 ≤ δ) (hε : 4 * δ ≤ ε)
    (hr : ∀ g : G, ∃ l : List G, l.length = n ∧ l.prod = g ∧
      ∀ h ∈ l, (∀ x : G, x⁻¹ * h * x ∈ V) ∧ h⁻¹ ∈ V) :
    ∃ σ : Weight.Symmetry (fun _ ↦ ν) W G (C.vertexStar i j),
      (∀ e ∈ C.vertexStar i j, ∀ x y, ∃ h, σ.act e h x = y) ∧
      (#(C.vertexStar i j) : ℝ) ≤ 4 ∧ σ.SmallSteps W (C.vertexStar i j) n (Real.exp (β * ε)) := by
  have hc : (#(C.vertexStar i j) : ℝ) ≤ 4 := by
    norm_cast
    rw [vertexStar_eq]
    refine (card_union_le _ _).trans ?_
    exact Nat.add_le_add card_le_two card_le_two
  let σ := C.starSymmetry hw ν hi hj
  refine ⟨σ, fun _ he ↦ C.rotate_transitive hi hj he, hc, ?_⟩
  refine σ.smallSteps_of_action hβ hW hD hδ
    ((mul_le_mul_of_nonneg_right hc hδ).trans hε) fun g ↦ ?_
  obtain ⟨l, hl, hp, hh⟩ := hr g
  refine ⟨l, hl, hp, fun t ht d hd x ↦ ?_⟩
  change x⁻¹ * C.rotate i j d t x ∈ V
  rcases mem_union.mp hd with ho | ht'
  · have ht' := disjoint_left.mp (C.star_disjoint hi hj) ho
    simpa [rotate, ho, ht', mul_assoc] using (hh t ht).1 x
  · have ho := disjoint_right.mp (C.star_disjoint hi hj) ht'
    simpa [rotate, ho, ht'] using (hh t ht).2

include hw in
/-- Gauge extension with a bound from small group elements. For a connected
compact group the number `n` in the factorization can be chosen uniformly,
independently of the volume and the inverse temperature. -/
theorem poincare_insert_of_smallStar (hi : i + 1 < M) (hj : j + 1 < N)
    {A : Finset E} {e : E} (he : e ∈ C.vertexStar i j) (hm : C.vertexStar i j ⊆ insert e A)
    {D : (E → G) → ℝ} {V : Set G} {K β c δ ε : ℝ} {n : ℕ}
    (hβ : 0 ≤ β) (hW : ∀ x, W.val x = Real.exp (β * (c - D x)))
    (hD : SmallChanges D V δ) (hδ : 0 ≤ δ) (hε : 4 * δ ≤ ε)
    (hn : 0 < n) (hr : ∀ g : G, ∃ l : List G, l.length = n ∧ l.prod = g ∧
      ∀ h ∈ l, (∀ x : G, x⁻¹ * h * x ∈ V) ∧ h⁻¹ ∈ V)
    (hK : 16 * n ^ 2 * Real.exp (β * ε) ≤ K) (h : W.Poincare (fun _ ↦ ν) A K) :
    W.Poincare (fun _ ↦ ν) (insert e A) K := by
  have : ν.IsMulRightInvariant := RepFunctions.isMulRightInvariant_of_compactSpace ν
  obtain ⟨σ, ht, hc, hs⟩ := C.exists_smallStar hw ν hi hj hβ hW hD hδ hε hr
  refine σ.poincare_insert_of_smallSteps ν (ht _ he) hm (le_trans (by positivity) hK) h hn hs ?_
  refine le_trans ?_ hK
  rw [show 16 * (n : ℝ) ^ 2 = 4 * (n : ℝ) ^ 2 * 4 by ring]
  gcongr

include hw in
/-- **Gauge extension without loss.** Knowing the estimate on any three of the four links
at a vertex suffices to insert the last one, even when the region contains other links. -/
theorem poincare_insert_of_vertexStar (hi : i + 1 < M) (hj : j + 1 < N)
    {A : Finset E} {e : E} (he : e ∈ C.vertexStar i j) (hm : C.vertexStar i j ⊆ insert e A)
    {K : ℝ} (hK : 16 * r ^ 2 ≤ K) (h : W.Poincare (fun _ ↦ ν) A K) :
    W.Poincare (fun _ ↦ ν) (insert e A) K := by
  have : ν.IsMulRightInvariant := RepFunctions.isMulRightInvariant_of_compactSpace ν
  exact (C.starSymmetry hw ν hi hj).poincare_insert ν (C.rotate_transitive hi hj he)
    hm (le_trans (by positivity) hK) h
    ((C.poincare_vertexStar hw ν hi hj).mono hK)

include hw in
/-- Inserting the last link of a star costs at most the entropy on the star. -/
theorem entropy_insert_of_vertexStar (hi : i + 1 < M) (hj : j + 1 < N)
    {A : Finset E} {e : E} (he : e ∈ C.vertexStar i j) (hm : C.vertexStar i j ⊆ insert e A)
    (F : Weight E G) :
    W.entropy (fun _ ↦ ν) (insert e A) F ≤ W.entropy (fun _ ↦ ν) A F +
      W.entropy (fun _ ↦ ν) (C.vertexStar i j) F :=
  (C.starSymmetry hw ν hi hj).entropy_insert _ F (C.rotate_transitive hi hj he) hm

end PlanarChart

end LGT
