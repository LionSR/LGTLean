/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingGauge
import LGTLean.Net.IsingWiredFree

/-!
# Placeholder
-/

open Finset LGT.RandomCluster

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.Ising

/-! ### The same set of links in two graphs -/

section Transport

variable {V E V' E' : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype V'] [DecidableEq V'] [Fintype E'] [DecidableEq E'] {src dst : E → V}
  {src' dst' : E' → V'} {S : Finset V} {f : V → V'} {h : E → E'}

/-- The links inside `S` are mapped to the links inside `f(S)`. -/
structure IsCopy (src dst : E → V) (src' dst' : E' → V') (S : Finset V) (f : V → V') (h : E → E') :
    Prop where
  inj : Set.InjOn f S
  inj_link : ∀ e e', Inside src dst S e → Inside src dst S e' → h e = h e' → e = e'
  ends : ∀ e, Inside src dst S e → src' (h e) = f (src e) ∧ dst' (h e) = f (dst e)
  surj : ∀ e', Inside src' dst' (S.image f) e' → ∃ e, Inside src dst S e ∧ h e = e'

/-- The boundary of a set of links in the other graph. -/
def push (S : Finset V) (f : V → V') (α : V → ZMod 2) : V' → ZMod 2 :=
  ∑ v ∈ S, Pi.single (f v) (α v)

theorem push_add (α β : V → ZMod 2) : push S f (α + β) = push S f α + push S f β := by
  simp only [push, Pi.add_apply, Pi.single_add, sum_add_distrib]

theorem push_zero : push S f (0 : V → ZMod 2) = 0 := by simp [push]

theorem push_single {v : V} (hv : v ∈ S) : push S f (Pi.single v 1) = Pi.single (f v) 1 := by
  rw [push, sum_eq_single_of_mem v hv]
  · simp
  · exact fun w _ hw ↦ by simp [Pi.single_eq_of_ne hw]

theorem push_apply (hf : Set.InjOn f S) (α : V → ZMod 2) {v : V} (hv : v ∈ S) :
    push S f α (f v) = α v := by
  rw [push, Finset.sum_apply, sum_eq_single_of_mem v hv]
  · simp
  · exact fun w hw hwv ↦ Pi.single_eq_of_ne (fun h1 ↦ hwv (hf hw hv h1.symm)) _

theorem bdry_image (H : IsCopy src dst src' dst' S f h) {F : Finset E}
    (hF : ∀ e ∈ F, Inside src dst S e) :
    bdry src' dst' (F.image h) = push S f (bdry src dst F) := by
  rw [bdry, sum_image fun e he e' he' ↦ H.inj_link e e' (hF e he) (hF e' he')]
  induction F using Finset.induction_on with
  | empty => simp [bdry, push_zero]
  | insert e F he ih =>
    have h1 := hF e (mem_insert_self e F)
    rw [sum_insert he, ih fun e' he' ↦ hF e' (mem_insert_of_mem he'), bdry, bdry, sum_insert he,
      push_add, Ising.ends, Ising.ends, push_add, push_single h1.1, push_single h1.2,
      (H.ends e h1).1, (H.ends e h1).2]

theorem loopSum_copy (H : IsCopy src dst src' dst' S f h) (r : ℝ) {α : V → ZMod 2}
    (hα : ∀ v ∉ S, α v = 0) :
    loopSum src dst (inner src dst S fun _ ↦ r) α =
      loopSum src' dst' (inner src' dst' (S.image f) fun _ ↦ r) (push S f α) := by
  classical
  rw [loopSum_inner, loopSum_inner]
  simp only [prod_const]
  have hout : ∀ F : Finset E, (∀ e ∈ F, Inside src dst S e) → ∀ v ∉ S, bdry src dst F v = 0 :=
    fun F hF v hv ↦ by
      rw [bdry, Finset.sum_apply]
      refine sum_eq_zero fun e he ↦ ?_
      obtain ⟨h1, h2⟩ := hF e he
      rw [Ising.ends, Pi.add_apply, Pi.single_eq_of_ne fun h3 ↦ hv (by rw [h3]; exact h1),
        Pi.single_eq_of_ne fun h3 ↦ hv (by rw [h3]; exact h2), add_zero]
  refine sum_bij (fun F _ ↦ F.image h) (fun F hF ↦ ?_) (fun F hF F' hF' hh ↦ ?_) (fun F' hF' ↦ ?_)
    fun F hF ↦ ?_
  · obtain ⟨h1, h2⟩ := (mem_filter.1 hF).2
    refine mem_filter.2 ⟨mem_univ _, by rw [bdry_image H h2, h1], fun e' he' ↦ ?_⟩
    obtain ⟨e, he, rfl⟩ := mem_image.1 he'
    exact ⟨(H.ends e (h2 e he)).1 ▸ mem_image_of_mem f (h2 e he).1,
      (H.ends e (h2 e he)).2 ▸ mem_image_of_mem f (h2 e he).2⟩
  · obtain ⟨-, h2⟩ := (mem_filter.1 hF).2
    obtain ⟨-, h2'⟩ := (mem_filter.1 hF').2
    ext e
    constructor
    · intro he
      obtain ⟨e', he', h3⟩ := mem_image.1 (hh ▸ mem_image_of_mem h he)
      rwa [← H.inj_link e' e (h2' e' he') (h2 e he) h3]
    · intro he
      obtain ⟨e', he', h3⟩ := mem_image.1 (hh.symm ▸ mem_image_of_mem h he)
      rwa [← H.inj_link e' e (h2 e' he') (h2' e he) h3]
  · obtain ⟨h1, h2⟩ := (mem_filter.1 hF').2
    set F : Finset E := univ.filter fun e ↦ Inside src dst S e ∧ h e ∈ F' with hFdef
    have hF : ∀ e ∈ F, Inside src dst S e := fun e he ↦ (mem_filter.1 he).2.1
    have hFi : F.image h = F' := by
      ext e'
      constructor
      · intro he'
        obtain ⟨e, he, rfl⟩ := mem_image.1 he'
        exact (mem_filter.1 he).2.2
      · intro he'
        obtain ⟨e, he, rfl⟩ := H.surj e' (h2 e' he')
        exact mem_image_of_mem h (mem_filter.2 ⟨mem_univ _, he, he'⟩)
    refine ⟨F, mem_filter.2 ⟨mem_univ _, funext fun v ↦ ?_, hF⟩, hFi⟩
    by_cases hv : v ∈ S
    · rw [← push_apply (f := f) H.inj (bdry src dst F) hv, ← bdry_image H hF, hFi, h1,
        push_apply H.inj α hv]
    · rw [hout F hF v hv, hα v hv]
  · obtain ⟨-, h2⟩ := (mem_filter.1 hF).2
    rw [card_image_of_injOn fun e he e' he' ↦ H.inj_link e e' (h2 e he) (h2 e' he')]

/-- **The correlations inside a set are the same in two graphs.** -/
theorem mean_copy (H : IsCopy src dst src' dst' S f h) (r : ℝ) {x v : V} (hx : x ∈ S)
    (hv : v ∈ S) :
    mean src dst (inner src dst S fun _ ↦ r) (fun σ ↦ spin {x} σ * spin {v} σ) =
      mean src' dst' (inner src' dst' (S.image f) fun _ ↦ r)
        fun σ ↦ spin {f x} σ * spin {f v} σ := by
  rw [mean_pair, mean_pair, loopSum_copy H r (α := 0) fun _ _ ↦ rfl, push_zero,
    loopSum_copy H r fun w hw ↦ ?_, push_add, push_single hx, push_single hv]
  rw [Pi.add_apply, Pi.single_eq_of_ne fun h1 ↦ hw (by rw [h1]; exact hx),
    Pi.single_eq_of_ne fun h1 ↦ hw (by rw [h1]; exact hv), add_zero]

end Transport

/-! ### The torus -/

section Torus

variable {d : ℕ}

/-- The first end of a link of the torus. -/
abbrev tsrc (L d : ℕ) : (Fin d → ZMod L) × Fin d → Fin d → ZMod L := (hypercubicTorus L d).src

/-- The second end of a link of the torus. -/
abbrev tdst (L d : ℕ) : (Fin d → ZMod L) × Fin d → Fin d → ZMod L := (hypercubicTorus L d).dst

/-- The hyperplanes through the origin. -/
def planes (M d : ℕ) [NeZero M] : Finset (Fin d → ZMod M) := univ.filter fun v ↦ ∃ i, v i = 0

/-- The map of a box to another torus. -/
def boxMap (M L : ℕ) (w : Fin d → ZMod L) (v : Fin d → ZMod M) : Fin d → ZMod L :=
  fun i ↦ ((v i).val : ZMod L) + w i

variable {M L : ℕ} [NeZero M] [NeZero L]

theorem natCast_eq_add_one_iff {K p q : ℕ} (hMK : M ≤ K) (hp : 1 ≤ p) (hpM : p < M)
    (hqM : q < M) : (p : ZMod K) = (q : ZMod K) + 1 ↔ p = q + 1 := by
  constructor
  · intro h
    have h1 : (p : ZMod K) = ((q + 1 : ℕ) : ZMod K) := by push_cast; exact h
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (hpM.trans_le hMK)] at h1
    rcases Nat.lt_or_ge (q + 1) K with h2 | h2
    · rwa [Nat.mod_eq_of_lt h2] at h1
    · have h3 : q + 1 = K := by omega
      rw [h3, Nat.mod_self] at h1
      omega
  · rintro rfl
    push_cast
    rfl

theorem natCast_inj_of_lt {K p q : ℕ} (hMK : M ≤ K) (hpM : p < M) (hqM : q < M)
    (h : (p : ZMod K) = q) : p = q := by
  rwa [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (hpM.trans_le hMK),
    Nat.mod_eq_of_lt (hqM.trans_le hMK)] at h

/-- Neighbours in a box remain neighbours, and no new ones appear. -/
theorem boxMap_eq_add_single (hML : M ≤ L) (w : Fin d → ZMod L) {u v : Fin d → ZMod M}
    (hu : u ∉ planes M d) (i : Fin d) :
    boxMap M L w u = boxMap M L w v + Pi.single i 1 ↔ u = v + Pi.single i 1 := by
  have hu0 : ∀ j, 1 ≤ (u j).val := fun j ↦ Nat.one_le_iff_ne_zero.2 fun h ↦
    hu (mem_filter.2 ⟨mem_univ _, j, (ZMod.val_eq_zero _).1 h⟩)
  have key : ∀ j, boxMap M L w u j = (boxMap M L w v + Pi.single i 1 : Fin d → ZMod L) j ↔
      u j = (v + Pi.single i 1 : Fin d → ZMod M) j := fun j ↦ by
    rw [Pi.add_apply, Pi.add_apply]
    unfold boxMap
    by_cases hj : j = i
    · subst hj
      rw [Pi.single_eq_same, Pi.single_eq_same, add_right_comm, add_left_inj,
        natCast_eq_add_one_iff hML (hu0 j) (ZMod.val_lt _) (ZMod.val_lt _),
        ← natCast_eq_add_one_iff le_rfl (hu0 j) (ZMod.val_lt _) (ZMod.val_lt _),
        ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    · rw [Pi.single_eq_of_ne hj, Pi.single_eq_of_ne hj, add_zero, add_zero, add_left_inj]
      exact ⟨fun h ↦ ZMod.val_injective M (natCast_inj_of_lt hML (ZMod.val_lt _) (ZMod.val_lt _) h),
        fun h ↦ by rw [h]⟩
  exact ⟨fun h ↦ funext fun j ↦ (key j).1 (congrFun h j),
    fun h ↦ funext fun j ↦ (key j).2 (congrFun h j)⟩

theorem boxMap_injective (hML : M ≤ L) (w : Fin d → ZMod L) :
    Function.Injective (boxMap M L w : (Fin d → ZMod M) → _) := fun u v h ↦ funext fun j ↦ by
  have h1 := congrFun h j
  unfold boxMap at h1
  exact ZMod.val_injective M (natCast_inj_of_lt hML (ZMod.val_lt _) (ZMod.val_lt _)
    (add_right_cancel h1))

theorem isCopy_boxMap (hML : M ≤ L) (w : Fin d → ZMod L) {S : Finset (Fin d → ZMod M)}
    (hS : Disjoint S (planes M d)) :
    IsCopy (tsrc M d) (tdst M d) (tsrc L d) (tdst L d) S (boxMap M L w)
      fun e ↦ (boxMap M L w e.1, e.2) where
  inj := (boxMap_injective hML w).injOn
  inj_link := fun ⟨u, i⟩ ⟨v, j⟩ _ _ h ↦ by
    rw [Prod.mk.injEq] at h
    exact Prod.ext (boxMap_injective hML w h.1) h.2
  ends := fun ⟨v, i⟩ he ↦ ⟨rfl, ((boxMap_eq_add_single hML w
    (disjoint_left.1 hS he.2) i).2 rfl).symm⟩
  surj := fun ⟨v', i⟩ ⟨h1, h2⟩ ↦ by
    obtain ⟨v, hv, rfl⟩ := mem_image.1 h1
    obtain ⟨u, hu, h3⟩ := mem_image.1 h2
    have h4 := (boxMap_eq_add_single hML w (disjoint_left.1 hS hu) i).1 h3
    exact ⟨(v, i), ⟨hv, by change v + Pi.single i 1 ∈ S; rw [← h4]; exact hu⟩, rfl⟩

/-- The sum over the links that leave a set, as a sum over its vertices. -/
theorem sum_leaving (S : Finset (Fin d → ZMod L)) (g : (Fin d → ZMod L) → ℝ) :
    ∑ e ∈ leaving (tsrc L d) (tdst L d) S, g (inEnd (tsrc L d) (tdst L d) S e) =
      ∑ v ∈ S, ∑ i, ((if v + Pi.single i 1 ∈ S then 0 else g v) +
        if v - Pi.single i 1 ∈ S then 0 else g v) := by
  classical
  have h1 : ∑ e ∈ leaving (tsrc L d) (tdst L d) S, g (inEnd (tsrc L d) (tdst L d) S e) =
      ∑ i, ∑ v, ((if v ∈ S ∧ v + Pi.single i 1 ∉ S then g v else 0) +
        if v ∉ S ∧ v + Pi.single i 1 ∈ S then g (v + Pi.single i 1) else 0) := by
    rw [sum_comm, ← sum_product', leaving, sum_filter]
    refine sum_congr rfl fun ⟨v, i⟩ _ ↦ ?_
    change (if ¬(v ∈ S ↔ v + Pi.single i 1 ∈ S) then g (if v ∈ S then v else v + Pi.single i 1)
      else 0) = _
    by_cases h1 : v ∈ S <;> by_cases h2 : v + Pi.single i 1 ∈ S <;> simp [h1, h2]
  rw [h1, sum_comm (s := S)]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [sum_add_distrib, sum_add_distrib]
  congr 1
  · rw [← sum_filter_add_sum_filter_not univ (· ∈ S), filter_mem_eq_inter, univ_inter]
    have h2 : ∑ v with v ∉ S, (if v ∈ S ∧ v + Pi.single i 1 ∉ S then g v else 0) = 0 :=
      sum_eq_zero fun v hv ↦ ite_eq_right fun h ↦ (mem_filter.1 hv).2 h.1
    rw [h2, add_zero]
    refine sum_congr rfl fun v hv ↦ ?_
    by_cases h3 : v + Pi.single i 1 ∈ S <;> simp [hv, h3]
  · rw [← Equiv.sum_comp (Equiv.subRight (Pi.single i (1 : ZMod L) : Fin d → ZMod L))]
    simp only [Equiv.subRight_apply, sub_add_cancel]
    rw [← sum_filter_add_sum_filter_not univ (· ∈ S), filter_mem_eq_inter, univ_inter]
    have h2 : ∑ v with v ∉ S, (if v - Pi.single i 1 ∉ S ∧ v ∈ S then g v else 0) = 0 :=
      sum_eq_zero fun v hv ↦ ite_eq_right fun h ↦ (mem_filter.1 hv).2 h.2
    rw [h2, add_zero]
    refine sum_congr rfl fun v hv ↦ ?_
    by_cases h3 : v - Pi.single i 1 ∈ S <;> simp [hv, h3]

/-- The sum of the correlations inside `S` from `x` to the links that leave `S`. -/
def exitSum (L d : ℕ) [NeZero L] (t : ℝ) (S : Finset (Fin d → ZMod L)) (x : Fin d → ZMod L) : ℝ :=
  ∑ e ∈ leaving (tsrc L d) (tdst L d) S,
    mean (tsrc L d) (tdst L d) (inner (tsrc L d) (tdst L d) S fun _ ↦ t)
      fun σ ↦ spin {x} σ * spin {inEnd (tsrc L d) (tdst L d) S e} σ

theorem exitSum_copy (hML : M ≤ L) (w : Fin d → ZMod L) {S : Finset (Fin d → ZMod M)}
    (hS : Disjoint S (planes M d)) (t : ℝ) {x : Fin d → ZMod M} (hx : x ∈ S) :
    exitSum L d t (S.image (boxMap M L w)) (boxMap M L w x) = exitSum M d t S x := by
  classical
  have H := isCopy_boxMap hML w hS
  have hmem : ∀ u : Fin d → ZMod L, ∀ v : Fin d → ZMod M, (∀ z ∈ S, u = boxMap M L w z ↔ v = z) →
      (u ∈ S.image (boxMap M L w) ↔ v ∈ S) := fun u v h ↦ by
    rw [mem_image]
    constructor
    · rintro ⟨z, hz, h1⟩
      rwa [(h z hz).1 h1.symm]
    · exact fun hv ↦ ⟨v, hv, ((h v hv).2 rfl).symm⟩
  rw [exitSum, exitSum, sum_leaving _ fun v ↦ mean (tsrc L d) (tdst L d)
      (inner (tsrc L d) (tdst L d) (S.image (boxMap M L w)) fun _ ↦ t)
        fun σ ↦ spin {boxMap M L w x} σ * spin {v} σ,
    sum_leaving _ fun v ↦ mean (tsrc M d) (tdst M d)
      (inner (tsrc M d) (tdst M d) S fun _ ↦ t) fun σ ↦ spin {x} σ * spin {v} σ,
    sum_image fun u _ v _ h ↦ boxMap_injective hML w h]
  refine sum_congr rfl fun v hv ↦ sum_congr rfl fun i _ ↦ ?_
  have h1 : boxMap M L w v + Pi.single i 1 ∈ S.image (boxMap M L w) ↔ v + Pi.single i 1 ∈ S :=
    hmem _ _ fun z hz ↦ by
      rw [eq_comm, boxMap_eq_add_single hML w (disjoint_left.1 hS hz), eq_comm]
  have h2 : boxMap M L w v - Pi.single i 1 ∈ S.image (boxMap M L w) ↔ v - Pi.single i 1 ∈ S :=
    hmem _ _ fun z hz ↦ by
      rw [sub_eq_iff_eq_add, boxMap_eq_add_single hML w (disjoint_left.1 hS hv), sub_eq_iff_eq_add]
  rw [mean_copy H t hx hv]
  simp only [h1, h2]

end Torus

/-! ### Decay -/

section Decay

open LGT.GroupElement YangMills

variable {d L : ℕ} [NeZero L]

theorem mean_pair_le_one {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] {src dst : E → V}
    {t : E → ℝ} (ht : ∀ e, 0 ≤ t e) (ht1 : ∀ e, t e ≤ 1) (x y : V) :
    mean src dst t (fun σ ↦ spin {x} σ * spin {y} σ) ≤ 1 := by
  refine (div_le_one (sum_weight_pos ht ht1)).2 (sum_le_sum fun σ _ ↦ ?_)
  refine mul_le_of_le_one_left (weight_nonneg ht ht1 σ) ((le_abs_self _).trans ?_)
  rw [abs_mul, abs_spin, abs_spin, one_mul]

theorem torusDist_comm (x z : ZMod L) : torusDist x z = torusDist z x := by
  have key : ∀ a : ZMod L, (-a).valMinAbs.natAbs ≤ a.valMinAbs.natAbs := fun a ↦ by
    have h1 := natAbs_valMinAbs_intCast_le (L := L) (-a.valMinAbs)
    rwa [Int.cast_neg, ZMod.coe_valMinAbs, Int.natAbs_neg] at h1
  unfold torusDist
  refine le_antisymm ?_ ?_
  · have h := key (x - z); rwa [neg_sub] at h
  · have h := key (z - x); rwa [neg_sub] at h

theorem torusDist_triangle (x y z : ZMod L) : torusDist x z ≤ torusDist x y + torusDist y z := by
  unfold torusDist
  have h1 := natAbs_valMinAbs_intCast_le (L := L) ((y - x).valMinAbs + (z - y).valMinAbs)
  rw [Int.cast_add, ZMod.coe_valMinAbs, ZMod.coe_valMinAbs, sub_add_sub_cancel'] at h1
  exact h1.trans (Int.natAbs_add_le _ _)

theorem latticeDist_comm (x z : Fin d → ZMod L) : latticeDist x z = latticeDist z x :=
  sum_congr rfl fun _ _ ↦ torusDist_comm _ _

theorem latticeDist_triangle (x y z : Fin d → ZMod L) :
    latticeDist x z ≤ latticeDist x y + latticeDist y z := by
  rw [latticeDist, latticeDist, latticeDist, ← sum_add_distrib]
  exact sum_le_sum fun _ _ ↦ torusDist_triangle _ _ _

/-- The diameter of a box. -/
theorem latticeDist_boxMap_le {M : ℕ} [NeZero M] (w : Fin d → ZMod L) (u v : Fin d → ZMod M) :
    latticeDist (boxMap M L w u) (boxMap M L w v) ≤ d * M := by
  have h1 : ∀ i, torusDist (boxMap M L w u i) (boxMap M L w v i) ≤ M := fun i ↦ by
    unfold torusDist boxMap
    have h2 := natAbs_valMinAbs_intCast_le (L := L) (((v i).val : ℤ) - (u i).val)
    push_cast at h2
    rw [add_sub_add_right_eq_sub]
    have h3 := ZMod.val_lt (v i)
    have h4 := ZMod.val_lt (u i)
    omega
  refine (sum_le_sum fun i _ ↦ h1 i).trans ?_
  simp

theorem latticeDist_outEnd_le {S : Finset (Fin d → ZMod L)} (x : Fin d → ZMod L)
    (e : (Fin d → ZMod L) × Fin d) :
    latticeDist x (outEnd (tsrc L d) (tdst L d) S e) ≤
      latticeDist x (inEnd (tsrc L d) (tdst L d) S e) + 1 := by
  have h1 := latticeDist_link x e
  unfold outEnd inEnd
  split_ifs
  · exact h1.2
  · exact h1.1

/-- **The finite criterion for exponential decay.** If in one box the correlations inside a set `S`
from a vertex `x₀ ∈ S` to the links that leave `S` have a sum less than `1/t`, the correlations decay
exponentially, uniformly in the size of the torus. -/
theorem decays_of_exitSum_lt {t : ℝ} (ht : 0 ≤ t) (ht1 : t < 1) {M : ℕ} [NeZero M]
    {S : Finset (Fin d → ZMod M)} (hS : Disjoint S (planes M d)) {x₀ : Fin d → ZMod M}
    (hx₀ : x₀ ∈ S) (h : t * exitSum M d t S x₀ < 1) : Decays d t := by
  set q : ℝ := max (t * exitSum M d t S x₀) (1 / 2) with hq
  have hq0 : 0 < q := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hq1 : q < 1 := max_lt h (by norm_num)
  set R : ℕ := d * M + 1 with hR
  have hR0 : (0 : ℝ) < R := by rw [hR]; positivity
  -- the iteration on a large torus
  have key : ∀ (L : ℕ) [NeZero L], M ≤ L → ∀ (n : ℕ) (x z : Fin d → ZMod L),
      n * R ≤ latticeDist x z → torusCorrelation d L t x z ≤ q ^ n := by
    intro L _ hML n
    induction n with
    | zero =>
      intro x z _
      rw [pow_zero]
      exact mean_pair_le_one (fun _ ↦ ht) (fun _ ↦ ht1.le) x z
    | succ n ih =>
      intro x z hxz
      set w : Fin d → ZMod L := fun i ↦ x i - ((x₀ i).val : ZMod L) with hw
      have hwx : boxMap M L w x₀ = x := funext fun i ↦ by rw [boxMap, hw]; ring
      set S' := S.image (boxMap M L w) with hS'
      have hx : x ∈ S' := by rw [← hwx]; exact mem_image_of_mem _ hx₀
      have hdiam : ∀ v ∈ S', latticeDist x v ≤ d * M := fun v hv ↦ by
        obtain ⟨u, -, rfl⟩ := mem_image.1 hv
        rw [← hwx]
        exact latticeDist_boxMap_le w x₀ u
      have hz : z ∉ S' := fun hz ↦ by
        have h1 := hdiam z hz
        have h2 : R ≤ (n + 1) * R := Nat.le_mul_of_pos_left R (Nat.succ_pos n)
        omega
      have hSL := simon_lieb (src := tsrc L d) (dst := tdst L d) (t := fun _ ↦ t) (fun _ ↦ ht) hx hz
      refine hSL.trans ?_
      have ht' : ∀ e, 0 ≤ inner (tsrc L d) (tdst L d) S' (fun _ ↦ t) e ∧
          inner (tsrc L d) (tdst L d) S' (fun _ ↦ t) e ≤ 1 := fun e ↦ by
        unfold inner
        split_ifs
        · exact ⟨ht, ht1.le⟩
        · exact ⟨le_rfl, zero_le_one⟩
      have h3 : ∀ e ∈ leaving (tsrc L d) (tdst L d) S',
          t * (mean (tsrc L d) (tdst L d) (inner (tsrc L d) (tdst L d) S' fun _ ↦ t)
              (fun σ ↦ spin {x} σ * spin {inEnd (tsrc L d) (tdst L d) S' e} σ) *
            mean (tsrc L d) (tdst L d) (fun _ ↦ t)
              fun σ ↦ spin {outEnd (tsrc L d) (tdst L d) S' e} σ * spin {z} σ) ≤
          t * mean (tsrc L d) (tdst L d) (inner (tsrc L d) (tdst L d) S' fun _ ↦ t)
              (fun σ ↦ spin {x} σ * spin {inEnd (tsrc L d) (tdst L d) S' e} σ) * q ^ n := by
        intro e he
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ ?_) ht
        · refine ih _ z ?_
          have hin : inEnd (tsrc L d) (tdst L d) S' e ∈ S' := by
            have h4 := (mem_filter.1 he).2
            unfold inEnd
            split_ifs with h5
            · exact h5
            · by_contra h6
              exact h4 ⟨fun h7 ↦ (h5 h7).elim, fun h7 ↦ (h6 h7).elim⟩
          have h4 := hdiam _ hin
          have h5 := latticeDist_outEnd_le (S := S') x e
          have h6 := latticeDist_triangle x (outEnd (tsrc L d) (tdst L d) S' e) z
          have h7 : (n + 1) * R = n * R + R := by ring
          omega
        · exact mean_nonneg (fun e ↦ (ht' e).1) (fun e ↦ (ht' e).2)
            ((isPositive_spin _).mul (isPositive_spin _))
      refine (sum_le_sum h3).trans ?_
      rw [← sum_mul, ← mul_sum, pow_succ, mul_comm (q ^ n)]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have h8 := exitSum_copy hML w hS t hx₀
      rw [hwx] at h8
      change t * exitSum L d t S' x ≤ q
      rw [h8]
      exact le_max_left _ _
  -- the constants
  set σ : ℝ := -Real.log q / R with hσ
  have hlog : Real.log q < 0 := Real.log_neg hq0 hq1
  have hσ0 : 0 < σ := div_pos (neg_pos.2 hlog) hR0
  refine ⟨max q⁻¹ (Real.exp (σ * (d * M))), σ, lt_max_of_lt_left (inv_pos.2 hq0), hσ0,
    fun L _ x y _ ↦ ?_⟩
  rw [latticeDist_comm y x]
  set D := latticeDist x y with hD
  rcases le_or_gt M L with hML | hLM
  · have h1 := key L hML (D / R) x y (Nat.div_mul_le_self D R)
    refine h1.trans ?_
    have h2 : q ^ (D / R) ≤ q⁻¹ * Real.exp (-(σ * D)) := by
      have h3 : (D : ℝ) / R - 1 ≤ (D / R : ℕ) := by
        have h4 : D < (D / R + 1) * R := by
          have := Nat.lt_div_mul_add (a := D) (b := R) (by omega)
          linarith
        have h5 : (D : ℝ) < ((D / R : ℕ) + 1) * R := by exact_mod_cast h4
        rw [sub_le_iff_le_add, div_le_iff₀ hR0]
        exact h5.le
      have h6 : q ^ (D / R) = Real.exp ((D / R : ℕ) * Real.log q) := by
        rw [Real.exp_mul, ← Real.rpow_natCast, Real.rpow_def_of_pos hq0, ← Real.exp_mul, mul_comm]
      have h7 : q⁻¹ = Real.exp (-Real.log q) := by rw [Real.exp_neg, Real.exp_log hq0]
      rw [h6, h7, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have h8 : -(σ * D) = D / R * Real.log q := by rw [hσ]; ring
      rw [h8]
      nlinarith
    exact h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  · refine (mean_pair_le_one (fun _ ↦ ht) (fun _ ↦ ht1.le) x y).trans ?_
    have h1 : (D : ℝ) ≤ d * M := by
      have h2 : D ≤ d * M := by
        have h3 : ∀ i, torusDist (x i) (y i) ≤ M := fun i ↦ by
          have h4 := natAbs_valMinAbs_intCast_le (L := L) (((y i).val : ℤ) - (x i).val)
          push_cast at h4
          rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at h4
          have h5 := ZMod.val_lt (y i)
          have h6 := ZMod.val_lt (x i)
          unfold torusDist
          omega
        refine (sum_le_sum fun i _ ↦ h3 i).trans ?_
        simp
      exact_mod_cast h2
    calc (1 : ℝ) ≤ Real.exp (σ * (d * M)) * Real.exp (-(σ * D)) := by
          rw [← Real.exp_add]
          exact Real.one_le_exp (by nlinarith)
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

end Decay

end LGT.Ising

end
