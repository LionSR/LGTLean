/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.PottsSlit
import LGTLean.Net.SpaceTimeLocal
import LGTLean.Net.SpinRatio

/-!
# The mean of a local operator given the clusters is a local function

The quantum Potts model on the torus `(ℤ/M)^d` and the operators "multiply with `F(s)`, then
`s ↦ s t`" of `LGTLean/Net/PottsSlit.lean`, near the vertex `x₀`: `F` and `t` are those of a
function `F₀` of the spins on `ℤ^d` and a configuration `t₀` on `ℤ^d`, where `F₀` depends on the
spins in a finite set `Y` only, and `t₀` is trivial outside of `Y`.

* `LGT.SpaceTime.slitRatio`: the mean of the operator given the open bonds, the ratio of the sum of
  `F` over the spins of `LGT.SpaceTime.slitSpins` and the number of the spins without the operator.
* `LGT.SpaceTime.slitRatio_eq_boxRatio`: **if no vertex of `Y`, at the times `0` and `-1`, is
  joined to a large distance, this is the function `LGT.SpaceTime.boxRatio` of the open bonds in a
  box**, which is the same for all large tori.

This file mentions no gauge theory. It moves to QICLean together with
`LGTLean/Net/RandomCluster.lean`.
-/

open Finset LGT.Clusters LGT.RandomCluster LGT.HomogeneousClusters LGT.SpinRatio

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.SpaceTime

variable {d M T : ℕ} [NeZero M] [NeZero T] {K : Type*} [CommGroup K] [Fintype K] [DecidableEq K]

/-! ### The two ratios -/

open scoped Classical in
/-- **The mean of an operator given the open bonds.** -/
def slitRatio (F : ((Fin d → ZMod M) → K) → ℝ) (t : (Fin d → ZMod M) → K)
    (O : Finset (Bond d M T)) : ℝ :=
  (∑ g ∈ slitSpins 1 t O, F fun y ↦ g (y, 0)) /
    Nat.card (comp (fun e ↦ constOn K (ends e)) (constOn K ∅) O)

/-- The conditions of the open bonds. -/
def torusCond (t : (Fin d → ZMod M) → K) (O : Finset (Bond d M T)) (v v' : Vertex d M T) (k : K) :
    Prop :=
  ∃ e ∈ O, e.1 = v ∧ e.1 + step e.2 = v' ∧ k = if e.2 = none ∧ e.1.2 + 1 = 0 then t e.1.1 else 1

theorem slitRatio_eq_ratio (F : ((Fin d → ZMod M) → K) → ℝ) (t : (Fin d → ZMod M) → K)
    (O : Finset (Bond d M T)) :
    slitRatio F t O = ratio (torusCond t O) fun g ↦ F fun y ↦ g (y, 0) := by
  classical
  have h1 : ∀ g : Vertex d M T → K, IsTwistedSpins (torusCond t O) g ↔ ∀ e ∈ O, IsSlit 1 t g e :=
    fun g ↦ by
      constructor
      · intro h e he
        have h2 := h _ _ _ ⟨e, he, rfl, rfl, rfl⟩
        unfold IsSlit
        split_ifs at h2 ⊢
        · exact h2
        · rw [twist_one, mul_one, h2, mul_one]
      · rintro h _ _ _ ⟨e, he, rfl, rfl, rfl⟩
        have h2 := h e he
        unfold IsSlit at h2
        split_ifs at h2 ⊢
        · exact h2
        · rw [twist_one, mul_one] at h2
          rw [h2, mul_one]
  have h2 : ∀ g : Vertex d M T → K, IsPlainSpins (torusCond t O) g ↔
      g ∈ comp (fun e ↦ constOn K (ends e)) (constOn K ∅) O := fun g ↦ by
    rw [← isTwisted_one]
    constructor
    · intro h e he
      rw [twist_one, mul_one]
      exact h _ _ _ ⟨e, he, rfl, rfl, rfl⟩
    · rintro h _ _ _ ⟨e, he, rfl, rfl, rfl⟩
      have h3 := h e he
      rwa [twist_one, mul_one] at h3
  have h3 : ∑ g ∈ slitSpins 1 t O, F (fun y ↦ g (y, 0)) =
      ∑ g : Vertex d M T → K with IsTwistedSpins (torusCond t O) g, F fun y ↦ g (y, 0) := by
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext g
    rw [slitSpins, mem_filter, mem_filter, h1]
  have h4 : Nat.card (comp (fun e ↦ constOn K (ends e)) (constOn K ∅) O) =
      (univ.filter (IsPlainSpins (torusCond t O))).card :=
    Nat.subtype_card _ fun g ↦ by rw [mem_filter, h2]; exact and_iff_right (mem_univ g)
  rw [slitRatio, ratio, h3, h4]
  congr!

variable {τ : ℝ} {n : ℕ}

/-- The conditions of the open bonds in the box that start at a distance of at most `n`. -/
def boxCond (τ : ℝ) (n : ℕ) (t₀ : (Fin d → ℤ) → K) (O : Finset (BoxBond d τ (3 * n : ℕ)))
    (z z' : BoxPoint d τ (3 * n : ℕ)) (k : K) : Prop :=
  ∃ e ∈ O, pointLen τ e.val.1 ≤ n ∧ e.val.1 = z.val ∧ e.val.1 + pointStep e.val.2 = z'.val ∧
    k = if e.val.2 = none ∧ e.val.1.2 + 1 = 0 then t₀ e.val.1.1 else 1

open scoped Classical in
/-- The spins at the time `0` of spins on a set of points. -/
def atZero {U : Type*} (j : U → Point d) (g : U → K) (y : Fin d → ℤ) : K :=
  if h : ∃ u, j u = (y, 0) then g h.choose else 1

theorem atZero_eq {U : Type*} {j : U → Point d} (hj : Function.Injective j) (g : U → K) {u : U}
    {y : Fin d → ℤ} (h : j u = (y, 0)) : atZero j g y = g u := by
  have h' : ∃ u, j u = (y, 0) := ⟨u, h⟩
  rw [atZero, dite_eq_left h']
  exact congrArg g (hj (h'.choose_spec.trans h.symm))

/-- **The function of the open bonds in the box.** -/
def boxRatio (τ : ℝ) (n : ℕ) [Fintype (BoxPoint d τ (3 * n : ℕ))] (F₀ : ((Fin d → ℤ) → K) → ℝ)
    (t₀ : (Fin d → ℤ) → K) (O : Finset (BoxBond d τ (3 * n : ℕ))) : ℝ :=
  ratio (boxCond τ n t₀ O) fun g ↦ F₀ (atZero Subtype.val g)

/-! ### They are equal without long connections -/

theorem reach_bond_iff {O : Finset (Bond d M T)} {b : Finset (Vertex d M T)} {e : Bond d M T}
    (he : e ∈ O) : Reach ends O b e.1 ↔ Reach ends O b (e.1 + step e.2) :=
  ⟨fun h ↦ h.step he (mem_ends.2 (.inl rfl)) (mem_ends.2 (.inr rfl)),
    fun h ↦ h.step he (mem_ends.2 (.inr rfl)) (mem_ends.2 (.inl rfl))⟩

/-- The points of a region at the times `0` and `-1`. -/
def slitPoints (Y : Finset (Fin d → ℤ)) (z : Point d) : Prop := z.1 ∈ Y ∧ (z.2 = 0 ∨ z.2 = -1)

/-- **The mean given the open bonds is a local function.** -/
theorem slitRatio_eq_boxRatio (hτ : 1 ≤ τ) [Fintype (BoxPoint d τ (3 * n : ℕ))]
    [Fintype (BoxBond d τ (3 * n : ℕ))] (hL : IsLarge M T τ (3 * n : ℕ)) (x₀ : Fin d → ZMod M)
    {Y : Finset (Fin d → ℤ)} {n' : ℕ}
    (hY : ∀ z, slitPoints Y z → pointLen τ z + n' ≤ n) (hn : 1 ≤ n)
    {F₀ : ((Fin d → ℤ) → K) → ℝ} {t₀ : (Fin d → ℤ) → K}
    (hF₀ : ∀ s s', (∀ y ∈ Y, s y = s' y) → F₀ s = F₀ s') (ht₀ : ∀ y ∉ Y, t₀ y = 1)
    {F : ((Fin d → ZMod M) → K) → ℝ} {t : (Fin d → ZMod M) → K}
    (hF : ∀ s, F s = F₀ fun y ↦ s fun i ↦ (y i : ZMod M) + x₀ i)
    (ht : ∀ v, t v = t₀ fun i ↦ (v i - x₀ i).valMinAbs) {O : Finset (Bond d M T)}
    (hO : ∀ z, slitPoints Y z →
      ¬Reach ends O (far (dist τ) (toTorus z + (x₀, 0)) n') (toTorus z + (x₀, 0))) :
    slitRatio F t O = boxRatio τ n F₀ t₀
      (restrictBonds (boxEmb (by linarith) hL ((x₀, 0) : Vertex d M T)) O) := by
  classical
  have hτ0 : 0 < τ := by linarith
  set x : Vertex d M T := (x₀, 0) with hx
  have hn3 : (n : ℝ) < (3 * n : ℕ) := by exact_mod_cast (by omega : n < 3 * n)
  -- the clusters of the region
  set C : Vertex d M T → Prop := fun v ↦
    ∃ w, slitPoints Y w ∧ Reach ends O {toTorus w + x} v with hC
  have hstep : ∀ e ∈ O, (C e.1 ↔ C (e.1 + step e.2)) := fun e he ↦
    exists_congr fun w ↦ and_congr_right fun _ ↦ reach_bond_iff he
  -- they stay in the box
  have hin : ∀ v, C v → pointLen τ (ofTorus (v - x)) ≤ n := by
    rintro v ⟨w, hw, hr⟩
    have h1 : v ∉ far (dist τ) (toTorus w + x) n' := fun h1 ↦
      hO w hw (reach_symm hr (.start h1))
    rw [mem_far, not_le] at h1
    have h2 := dist_triangle hτ0 v (toTorus w + x) x
    have hwn := hY w hw
    have h3 : dist τ (toTorus w + x) x = pointLen τ w := by
      rw [dist, add_sub_cancel_right, ← pointLen_ofTorus, ofTorus_toTorus hL (isNear_of_lt hτ0 ?_)]
      have : (0 : ℝ) ≤ n' := Nat.cast_nonneg _
      linarith
    rw [dist_comm τ v (toTorus w + x)] at h2
    rw [pointLen_ofTorus]
    change dist τ v x ≤ n
    linarith
  have hback : ∀ v, C v → toTorus (ofTorus (v - x)) + x = v := fun v _ ↦ by
    rw [toTorus_ofTorus, sub_add_cancel]
  -- the common set of points
  let U := {z : BoxPoint d τ (3 * n : ℕ) // C (toTorus z.val + x)}
  let j₁ : U ↪ BoxPoint d τ (3 * n : ℕ) := ⟨Subtype.val, Subtype.val_injective⟩
  have hnear : ∀ z : BoxPoint d τ (3 * n : ℕ), IsNear τ (3 * n : ℕ) z.val := fun z ↦
    isNear_of_lt hτ0 z.property
  have hinj : ∀ z z' : Point d, IsNear τ (3 * n : ℕ) z → IsNear τ (3 * n : ℕ) z' →
      (toTorus z + x : Vertex d M T) = toTorus z' + x → z = z' := fun z z' h h' he ↦ by
    have h1 := congrArg ofTorus (add_right_cancel he)
    rwa [ofTorus_toTorus hL h, ofTorus_toTorus hL h'] at h1
  let j₂ : U ↪ Vertex d M T := ⟨fun u ↦ toTorus u.val.val + x, fun u u' h ↦
    Subtype.ext (Subtype.ext (hinj _ _ (hnear _) (hnear _) h))⟩
  have hr₂ : ∀ v, v ∈ Set.range j₂ ↔ C v := fun v ↦ by
    constructor
    · rintro ⟨u, rfl⟩
      exact u.property
    · intro h
      refine ⟨⟨⟨ofTorus (v - x), (hin v h).trans_lt hn3⟩, ?_⟩, hback v h⟩
      change C (toTorus (ofTorus (v - x)) + x)
      rwa [hback v h]
  have hr₁ : ∀ z, z ∈ Set.range j₁ ↔ C (toTorus z.val + x) := fun z ↦
    ⟨fun ⟨u, h⟩ ↦ h ▸ u.property, fun h ↦ ⟨⟨z, h⟩, rfl⟩⟩
  -- the labels
  have hzero : ∀ z : Point d, IsNear τ (3 * n : ℕ) z →
      ((toTorus z + x : Vertex d M T).2 + 1 = 0 ↔ z.2 + 1 = 0) := fun z hz ↦ by
    have h1 : (toTorus z + x : Vertex d M T).2 = (z.2 : ZMod T) := add_zero _
    rw [h1]
    constructor
    · intro h2
      have h3 : ((z.2 : ℤ) : ZMod T) = ((-1 : ℤ) : ZMod T) := by
        push_cast
        exact eq_neg_of_add_eq_zero_left h2
      have h4 := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h3
      have h5 : 2 * z.2.natAbs < T := by
        exact_mod_cast (show (2 : ℝ) * z.2.natAbs < T by linarith [hz.2, hL.time])
      have h6 : 2 < T := by
        have h7 : (0 : ℝ) ≤ (3 * n : ℕ) * τ := by positivity
        exact_mod_cast (show (2 : ℝ) < T by linarith [hL.time])
      obtain ⟨k, hk⟩ := h4
      have h7 : k = 0 := by
        by_contra h8
        have h9 : (T : ℤ) ≤ |(T : ℤ) * k| := by
          rw [abs_mul, Nat.abs_cast]
          exact le_mul_of_one_le_right (Int.natCast_nonneg T) (Int.one_le_abs h8)
        rw [← hk] at h9
        have h10 : |(-1 : ℤ) - z.2| ≤ 1 + |z.2| := by
          have := abs_sub (-1 : ℤ) z.2
          simpa using this
        rw [Int.abs_eq_natAbs z.2] at h10
        omega
      rw [h7, mul_zero] at hk
      omega
    · intro h2
      have h3 := congrArg (Int.cast : ℤ → ZMod T) h2
      push_cast at h3
      exact h3
  have hlab : ∀ z : Point d, IsNear τ (3 * n : ℕ) z → t (toTorus z + x : Vertex d M T).1 = t₀ z.1 :=
    fun z hz ↦ by
      rw [ht]
      congr 1
      funext i
      have h1 := congrFun (congrArg Prod.fst (ofTorus_toTorus (M := M) (T := T) hL hz)) i
      have h2 : (toTorus z + x : Vertex d M T).1 i - x₀ i = (toTorus z : Vertex d M T).1 i :=
        add_sub_cancel_right _ _
      rw [h2]
      exact h1
  have hslit : ∀ z : Point d, z.2 + 1 = 0 → t₀ z.1 ≠ 1 → C (toTorus z + x) := fun z hz h1 ↦
    ⟨z, ⟨by_contra fun h2 ↦ h1 (ht₀ _ h2), .inr (by omega)⟩, .start (mem_singleton_self _)⟩
  -- the function of the spins
  let F' : (U → K) → ℝ := fun g ↦ F₀ (atZero (fun u : U ↦ u.val.val) g)
  have hYU : ∀ y ∈ Y, ∃ u : U, u.val.val = (y, 0) := fun y hy ↦ by
    have h1 : slitPoints Y ((y, 0) : Point d) := ⟨hy, .inl rfl⟩
    have h2 : pointLen τ ((y, 0) : Point d) < (3 * n : ℕ) := by
      have h3 := hY _ h1
      have : (0 : ℝ) ≤ n' := Nat.cast_nonneg _
      linarith
    exact ⟨⟨⟨(y, 0), h2⟩, (y, 0), h1, .start (mem_singleton_self _)⟩, rfl⟩
  have hinjU : Function.Injective fun u : U ↦ u.val.val :=
    Subtype.val_injective.comp Subtype.val_injective
  rw [slitRatio_eq_ratio, boxRatio, ratio_eq_of_embedding j₂ (F' := F'),
    ratio_eq_of_embedding j₁ (F' := F')]
  · -- the conditions on the common set
    congr 1
    funext u u' k
    refine propext ⟨?_, ?_⟩
    · rintro ⟨⟨v, o⟩, he, h1, h2, h3⟩
      change v = toTorus u.val.val + x at h1
      change v + step o = toTorus u'.val.val + x at h2
      subst h1
      have h4 : u.val.val + pointStep o = u'.val.val :=
        hinj _ _ (isNear_add_step hτ0 u.val.property) (hnear _) (by
          rw [toTorus_add, toTorus_pointStep, add_right_comm]
          exact h2)
      have h5 : pointLen τ u.val.val ≤ n := by
        have := hin _ u.property
        rwa [add_sub_cancel_right, ofTorus_toTorus hL (hnear _)] at this
      refine ⟨⟨(u.val.val, o), .inl u.val.property⟩, mem_restrictBonds.2 he, h5, rfl, h4, ?_⟩
      rw [h3]
      refine ite_congr (propext (and_congr_right fun _ ↦ hzero _ (hnear _)))
        (fun _ ↦ hlab _ (hnear _)) fun _ ↦ rfl
    · rintro ⟨⟨⟨z, o⟩, hz⟩, he, -, h1, h2, h3⟩
      change z = u.val.val at h1
      change z + pointStep o = u'.val.val at h2
      subst h1
      refine ⟨(toTorus u.val.val + x, o), mem_restrictBonds.1 he, rfl, ?_, ?_⟩
      · change _ = toTorus u'.val.val + x
        rw [← h2, toTorus_add, toTorus_pointStep, add_right_comm]
      · rw [h3]
        refine (ite_congr (propext (and_congr_right fun _ ↦ hzero _ (hnear _)))
          (fun _ ↦ hlab _ (hnear _)) fun _ ↦ rfl).symm
  · -- the box
    rintro z z' k ⟨e, he, -, h1, h2, -⟩
    rw [hr₁, hr₁]
    have h3 := hstep _ (mem_restrictBonds.1 he)
    have h4 : (boxEmb hτ0 hL x e).1 = toTorus z.val + x := by rw [← h1]; rfl
    have h5 : (boxEmb hτ0 hL x e).1 + step (boxEmb hτ0 hL x e).2 = toTorus z'.val + x := by
      rw [← h2, toTorus_add, toTorus_pointStep, add_right_comm]
      rfl
    rwa [h5, h4] at h3
  · rintro z z' k ⟨e, he, -, h1, -, h3⟩ h4
    rw [hr₁] at h4
    rw [h3]
    split_ifs with h5
    · by_contra h6
      exact h4 (h1 ▸ hslit _ h5.2 h6)
    · rfl
  · intro g
    refine hF₀ _ _ fun y hy ↦ ?_
    obtain ⟨u, hu⟩ := hYU y hy
    rw [atZero_eq Subtype.val_injective g (u := j₁ u) hu, atZero_eq hinjU _ hu]
  · -- the torus
    rintro v v' k ⟨e, he, rfl, rfl, -⟩
    rw [hr₂, hr₂]
    exact hstep e he
  · rintro v v' k ⟨e, he, rfl, rfl, h3⟩ h4
    rw [hr₂] at h4
    rw [h3]
    split_ifs with h5
    · by_contra h6
      rw [ht] at h6
      refine h4 ⟨((fun i ↦ (e.1.1 i - x₀ i).valMinAbs), -1), ⟨by_contra fun h7 ↦ h6 (ht₀ _ h7),
        .inr rfl⟩, ?_⟩
      have h7 : (toTorus ((fun i ↦ (e.1.1 i - x₀ i).valMinAbs), -1) + x : Vertex d M T) = e.1 := by
        refine Prod.ext (funext fun i ↦ ?_) ?_
        · change (((e.1.1 i - x₀ i).valMinAbs : ℤ) : ZMod M) + x₀ i = _
          rw [ZMod.coe_valMinAbs, sub_add_cancel]
        · change ((-1 : ℤ) : ZMod T) + 0 = _
          push_cast
          rw [add_zero]
          exact (eq_neg_of_add_eq_zero_left h5.2).symm
      rw [h7]
      exact .start (mem_singleton_self _)
    · rfl
  · intro g
    rw [hF]
    refine hF₀ _ _ fun y hy ↦ ?_
    obtain ⟨u, hu⟩ := hYU y hy
    rw [atZero_eq hinjU _ hu]
    refine congrArg g ?_
    change _ = toTorus u.val.val + x
    rw [hu]
    refine Prod.ext rfl ?_
    change (0 : ZMod T) = ((0 : ℤ) : ZMod T) + 0
    simp

/-! ### Two tori -/

theorem ratio_mem_Icc {V : Type*} [Fintype V] (r : V → V → K → Prop) {F : (V → K) → ℝ}
    (h0 : ∀ g, 0 ≤ F g) (h1 : ∀ g, F g ≤ 1)
    (h : ∀ g g', IsTwistedSpins r g → IsTwistedSpins r g' → IsPlainSpins r (g / g')) :
    ratio r F ∈ Set.Icc 0 1 := by
  classical
  have h2 : (∑ g : V → K with IsTwistedSpins r g, F g) ≤ (univ.filter (IsPlainSpins r)).card := by
    refine (sum_le_card_nsmul _ _ 1 fun g _ ↦ h1 g).trans ?_
    rw [nsmul_eq_mul, mul_one, Nat.cast_le]
    rcases (univ.filter (IsTwistedSpins r)).eq_empty_or_nonempty with h3 | ⟨g₀, h₀⟩
    · rw [h3]; exact Nat.zero_le _
    · refine card_le_card_of_injOn (· / g₀) (fun g hg ↦ ?_) fun g _ g' _ h ↦ div_left_injective h
      exact mem_filter.2 ⟨mem_univ _, h _ _ (mem_filter.1 hg).2 (mem_filter.1 h₀).2⟩
  rw [ratio]
  refine ⟨div_nonneg (sum_nonneg fun g _ ↦ h0 g) (Nat.cast_nonneg _),
    div_le_one_of_le₀ (le_trans (le_of_eq ?_) h2) (Nat.cast_nonneg _)⟩
  congr!

theorem isPlainSpins_div {V : Type*} {r : V → V → K → Prop} {g g' : V → K}
    (h : IsTwistedSpins r g) (h' : IsTwistedSpins r g') : IsPlainSpins r (g / g') :=
  fun v v' k hr ↦ by
    rw [Pi.div_apply, Pi.div_apply, h _ _ _ hr, h' _ _ _ hr, mul_div_mul_right_eq_div]

open scoped Classical in
/-- Means of functions that agree outside of an event. -/
theorem abs_mean_sub_mean_le {E : Type*} [Fintype E] [DecidableEq E] {μ : Finset E → ℝ}
    (hμ : ∀ O, 0 < μ O) {f g : Finset E → ℝ} (hf : ∀ O, f O ∈ Set.Icc 0 1)
    (hg : ∀ O, g O ∈ Set.Icc 0 1) (P : Finset E → Prop) (h : ∀ O, ¬P O → f O = g O) :
    |DecisionTree.mean μ f - DecisionTree.mean μ g| ≤
      DecisionTree.mean μ fun O ↦ if P O then 1 else 0 := by
  have hZ : 0 < ∑ O, μ O := sum_pos (fun O _ ↦ hμ O) univ_nonempty
  rw [DecisionTree.mean, DecisionTree.mean, DecisionTree.mean, ← sub_div, ← sum_sub_distrib,
    abs_div, abs_of_pos hZ]
  refine div_le_div_of_nonneg_right ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun O _ ↦ ?_)) hZ.le
  rw [← sub_mul, abs_mul, abs_of_pos (hμ O)]
  refine mul_le_mul_of_nonneg_right ?_ (hμ O).le
  split_ifs with h1
  · rw [abs_le]
    constructor <;> linarith [(hf O).1, (hf O).2, (hg O).1, (hg O).2]
  · rw [h O h1, sub_self, abs_zero]

variable {α β : ℝ}

/-- The points of the region as a finite set. -/
def slitFinset (Y : Finset (Fin d → ℤ)) : Finset (Point d) := by
  classical
  exact Y.image (fun y ↦ (y, 0)) ∪ Y.image fun y ↦ (y, -1)

theorem mem_slitFinset {Y : Finset (Fin d → ℤ)} {z : Point d} :
    z ∈ slitFinset Y ↔ slitPoints Y z := by
  classical
  obtain ⟨y, i⟩ := z
  simp only [slitFinset, mem_union, mem_image, Prod.mk.injEq, slitPoints]
  constructor
  · rintro (⟨y, hy, rfl, rfl⟩ | ⟨y, hy, rfl, rfl⟩)
    exacts [⟨hy, .inl rfl⟩, ⟨hy, .inr rfl⟩]
  · rintro ⟨hy, rfl | rfl⟩
    exacts [.inl ⟨y, hy, rfl, rfl⟩, .inr ⟨y, hy, rfl, rfl⟩]

theorem card_slitFinset_le (Y : Finset (Fin d → ℤ)) : (slitFinset Y).card ≤ 2 * Y.card := by
  classical
  rw [slitFinset, two_mul]
  exact (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)

open scoped Classical in
/-- **The mean of a local operator is that of a local function of the clusters**, up to the
probability of a long connection. -/
theorem abs_mean_slitRatio_sub_le (hα : 0 < α) (hβ : 0 < β) (hτ : 1 ≤ τ)
    [Fintype (BoxPoint d τ (3 * n : ℕ))] [Fintype (BoxBond d τ (3 * n : ℕ))]
    (hL : IsLarge M T τ (3 * n : ℕ)) (x₀ : Fin d → ZMod M) {Y : Finset (Fin d → ℤ)} {n' : ℕ}
    (hY : ∀ z, slitPoints Y z → pointLen τ z + n' ≤ n) (hn : 1 ≤ n)
    {F₀ : ((Fin d → ℤ) → K) → ℝ} {t₀ : (Fin d → ℤ) → K} (h0 : ∀ s, 0 ≤ F₀ s) (h1 : ∀ s, F₀ s ≤ 1)
    (hF₀ : ∀ s s', (∀ y ∈ Y, s y = s' y) → F₀ s = F₀ s') (ht₀ : ∀ y ∉ Y, t₀ y = 1)
    {F : ((Fin d → ZMod M) → K) → ℝ} {t : (Fin d → ZMod M) → K}
    (hF : ∀ s, F s = F₀ fun y ↦ s fun i ↦ (y i : ZMod M) + x₀ i)
    (ht : ∀ v, t v = t₀ fun i ↦ (v i - x₀ i).valMinAbs) {θ : ℝ}
    (hθ : ∀ v : Vertex d M T,
      radiusProb K ends (dist τ) (odds (Fintype.card K) α β τ) n' v ≤ θ) :
    |DecisionTree.mean (clusterWeight K ends (odds (Fintype.card K) α β τ) ∅)
        (slitRatio (T := T) F t) -
      DecisionTree.mean (clusterWeight K ends (odds (Fintype.card K) α β τ) ∅) (fun O ↦
        boxRatio τ n F₀ t₀ (restrictBonds
          (boxEmb (by linarith) hL ((x₀, 0) : Vertex d M T)) O))| ≤ 2 * Y.card * θ := by
  have hτ0 : 0 < τ := by linarith
  have hq : (0 : ℝ) < Fintype.card K := Nat.cast_pos.2 Fintype.card_pos
  have ha := odds_pos (d := d) (M := M) (T := T) hq hα hβ hτ0
  have hpos := clusterWeight_pos (G := K) (S := ends) ha
  set P : Finset (Bond d M T) → Prop := fun O ↦ ∃ z ∈ slitFinset Y,
    Reach ends O (far (dist τ) (toTorus z + (x₀, 0) : Vertex d M T) n') (toTorus z + (x₀, 0))
      with hP
  refine (abs_mean_sub_mean_le (hpos ∅) (fun O ↦ ?_) (fun O ↦ ?_) P fun O hO ↦ ?_).trans ?_
  · rw [slitRatio_eq_ratio]
    exact ratio_mem_Icc _ (fun g ↦ by rw [hF]; exact h0 _) (fun g ↦ by rw [hF]; exact h1 _)
      fun g g' ↦ isPlainSpins_div
  · exact ratio_mem_Icc _ (fun g ↦ h0 _) (fun g ↦ h1 _) fun g g' ↦ isPlainSpins_div
  · refine slitRatio_eq_boxRatio hτ hL x₀ hY hn hF₀ ht₀ hF ht fun z hz hr ↦ hO ?_
    exact ⟨z, mem_slitFinset.2 hz, hr⟩
  · have h2 : ∀ O, (if P O then (1 : ℝ) else 0) ≤ ∑ z ∈ slitFinset Y,
        if Reach ends O (far (dist τ) (toTorus z + (x₀, 0) : Vertex d M T) n')
          (toTorus z + (x₀, 0)) then 1 else 0 := fun O ↦ by
      split_ifs with h3
      · obtain ⟨z, hz, h4⟩ := h3
        refine le_trans (le_of_eq (ite_eq_left h4).symm) (single_le_sum (f := fun z ↦
          if Reach ends O (far (dist τ) (toTorus z + (x₀, 0) : Vertex d M T) n')
            (toTorus z + (x₀, 0)) then (1 : ℝ) else 0) (fun z _ ↦ reach_nonneg _ _ _) hz)
      · exact sum_nonneg fun z _ ↦ reach_nonneg _ _ _
    refine le_trans (DecisionTree.mean_mono (hpos ∅) fun O ↦
      le_trans (le_of_eq (ite_congr rfl (fun _ ↦ rfl) fun _ ↦ rfl)) (h2 O)) ?_
    rw [mean_sum]
    have h3 : ∀ v : Vertex d M T, DecisionTree.mean
        (clusterWeight K ends (odds (Fintype.card K) α β τ) ∅)
          (fun O ↦ if Reach ends O (far (dist τ) v n') v then 1 else 0) ≤ θ := fun v ↦
      (mean_le_mean (G := K) (S := ends) ha (empty_subset (far (dist τ) v (2 * n')))
        (reach_nonneg _ _) (monotone_reach _ _)).trans (hθ v)
    have hθ0 : 0 ≤ θ := (radiusProb_mem_Icc (G := K) (ρ := dist τ) ha n'
      (0 : Vertex d M T)).1.trans (hθ 0)
    refine (sum_le_card_nsmul _ _ θ fun z _ ↦ h3 _).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_slitFinset_le Y) hθ0

/-- The bonds of the box that start at a distance of at most `n`. -/
def innerBonds (d : ℕ) (τ : ℝ) (n : ℕ) [Fintype (BoxBond d τ (3 * n : ℕ))] :
    Finset (BoxBond d τ (3 * n : ℕ)) := by
  classical
  exact univ.filter fun e ↦ pointLen τ e.val.1 ≤ n

/-- The number of these bonds is of the order of the number of time steps. -/
theorem card_innerBonds_le (m : ℕ) [Fintype (BoxBond d ((m : ℝ) + 1) (3 * n : ℕ))] :
    ((innerBonds d ((m : ℝ) + 1) n).card : ℝ) ≤
      (d + 1) * (2 * n + 1) ^ (d + 1) * ((m : ℝ) + 1) := by
  classical
  have hτ : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  set S : Finset (Point d × Option (Fin d)) :=
    (Fintype.piFinset (fun _ : Fin d ↦ Finset.Icc (-(n : ℤ)) n) ×ˢ
      Finset.Icc (-((n * (m + 1) : ℕ) : ℤ)) (n * (m + 1) : ℕ)) ×ˢ univ with hS
  have h1 : (innerBonds d ((m : ℝ) + 1) n).card ≤ S.card := by
    refine card_le_card_of_injOn Subtype.val (fun e he ↦ ?_) fun _ _ _ _ h ↦ Subtype.ext h
    have h2 : pointLen ((m : ℝ) + 1) e.val.1 ≤ n := (mem_filter.1 he).2
    have h3 : ∀ i, (e.val.1.1 i).natAbs ≤ n := fun i ↦ by
      have h4 := (Nat.cast_le (α := ℝ)).2
        (le_sup (f := fun i ↦ (e.val.1.1 i).natAbs) (mem_univ i))
      exact_mod_cast h4.trans ((le_max_left _ _).trans h2)
    have h4 : e.val.1.2.natAbs ≤ n * (m + 1) := by
      have h5 := (div_le_iff₀ hτ).1 ((le_max_right _ _).trans h2)
      exact_mod_cast h5
    refine mem_coe.2 (mem_product.2 ⟨mem_product.2 ⟨Fintype.mem_piFinset.2 fun i ↦ ?_, ?_⟩,
      mem_univ _⟩)
    · have := h3 i
      exact mem_Icc.2 ⟨by omega, by omega⟩
    · exact mem_Icc.2 ⟨by omega, by omega⟩
  have h2 : S.card = (2 * n + 1) ^ d * (2 * (n * (m + 1)) + 1) * (d + 1) := by
    rw [hS, card_product, card_product, Fintype.card_piFinset, prod_const, card_univ,
      Fintype.card_fin, Int.card_Icc, Int.card_Icc, card_univ, Fintype.card_option,
      Fintype.card_fin]
    congr 3 <;> omega
  have h3 : (S.card : ℝ) ≤ (d + 1) * (2 * n + 1) ^ (d + 1) * ((m : ℝ) + 1) := by
    rw [h2]
    push_cast
    have h4 : (2 * (n * ((m : ℝ) + 1)) + 1) ≤ (2 * n + 1) * ((m : ℝ) + 1) := by
      nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    calc _ ≤ (2 * (n : ℝ) + 1) ^ d * ((2 * n + 1) * ((m : ℝ) + 1)) * (d + 1) := by gcongr
      _ = _ := by ring
  exact (Nat.cast_le.2 h1).trans h3

/-- The function of the open bonds in the box depends on the inner bonds only. -/
theorem boxRatio_inter [Fintype (BoxPoint d τ (3 * n : ℕ))] [Fintype (BoxBond d τ (3 * n : ℕ))]
    [DecidableEq (BoxBond d τ (3 * n : ℕ))] (F₀ : ((Fin d → ℤ) → K) → ℝ) (t₀ : (Fin d → ℤ) → K)
    (O : Finset (BoxBond d τ (3 * n : ℕ))) :
    boxRatio τ n F₀ t₀ (O ∩ innerBonds d τ n) = boxRatio τ n F₀ t₀ O := by
  rw [boxRatio, boxRatio]
  congr 1
  funext z z' k
  refine propext ⟨fun ⟨e, he, h⟩ ↦ ⟨e, (mem_inter.1 he).1, h⟩, fun ⟨e, he, h⟩ ↦
    ⟨e, mem_inter.2 ⟨he, ?_⟩, h⟩⟩
  simp only [innerBonds, mem_filter, mem_univ, true_and]
  exact h.1

/-- **A local operator in two tori.** The operators in the two tori are given by the same function
`F₀` and the same `t₀` on `ℤ^d`, near `x₀` and `x₀'`. -/
theorem abs_mean_slitRatio_two_tori_le {M' T' m : ℕ} [NeZero M'] [NeZero T'] (hα : 0 < α)
    (hβ : 0 < β) (hL : IsLarge M T ((m : ℝ) + 1) (3 * n : ℕ))
    (hL' : IsLarge M' T' ((m : ℝ) + 1) (3 * n : ℕ)) (x₀ : Fin d → ZMod M) (x₀' : Fin d → ZMod M')
    {Y : Finset (Fin d → ℤ)} {n' : ℕ}
    (hY : ∀ z, slitPoints Y z → pointLen ((m : ℝ) + 1) z + n' ≤ n) (hn : 1 ≤ n)
    {F₀ : ((Fin d → ℤ) → K) → ℝ} {t₀ : (Fin d → ℤ) → K} (h0 : ∀ s, 0 ≤ F₀ s) (h1 : ∀ s, F₀ s ≤ 1)
    (hF₀ : ∀ s s', (∀ y ∈ Y, s y = s' y) → F₀ s = F₀ s') (ht₀ : ∀ y ∉ Y, t₀ y = 1)
    {F : ((Fin d → ZMod M) → K) → ℝ} {t : (Fin d → ZMod M) → K}
    (hF : ∀ s, F s = F₀ fun y ↦ s fun i ↦ (y i : ZMod M) + x₀ i)
    (ht : ∀ v, t v = t₀ fun i ↦ (v i - x₀ i).valMinAbs)
    {F' : ((Fin d → ZMod M') → K) → ℝ} {t' : (Fin d → ZMod M') → K}
    (hF' : ∀ s, F' s = F₀ fun y ↦ s fun i ↦ (y i : ZMod M') + x₀' i)
    (ht' : ∀ v, t' v = t₀ fun i ↦ (v i - x₀' i).valMinAbs) {θ θ' : ℝ}
    (hθ : ∀ v : Vertex d M T, radiusProb K ends (dist ((m : ℝ) + 1))
      (odds (Fintype.card K) α β ((m : ℝ) + 1)) n v ≤ θ)
    (hθ₂ : ∀ v : Vertex d M' T', radiusProb K ends (dist ((m : ℝ) + 1))
      (odds (Fintype.card K) α β ((m : ℝ) + 1)) n v ≤ θ)
    (hθ' : ∀ v : Vertex d M T, radiusProb K ends (dist ((m : ℝ) + 1))
      (odds (Fintype.card K) α β ((m : ℝ) + 1)) n' v ≤ θ')
    (hθ₂' : ∀ v : Vertex d M' T', radiusProb K ends (dist ((m : ℝ) + 1))
      (odds (Fintype.card K) α β ((m : ℝ) + 1)) n' v ≤ θ') :
    |DecisionTree.mean (clusterWeight K ends (odds (Fintype.card K) α β ((m : ℝ) + 1)) ∅)
        (slitRatio (T := T) F t) -
      DecisionTree.mean (clusterWeight K ends (odds (Fintype.card K) α β ((m : ℝ) + 1)) ∅)
        (slitRatio (T := T') F' t')| ≤
      4 * Y.card * θ' + 4 * ((d + 1) * (2 * n + 1) ^ (d + 1)) * (α + β) * θ := by
  classical
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hτ : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith
  have hτ0 : (0 : ℝ) < (m : ℝ) + 1 := by linarith
  have := finite_boxPoint (d := d) hτ0 (3 * n : ℕ)
  have := finite_boxBond (d := d) hτ0 (3 * n : ℕ)
  let _ : Fintype (BoxPoint d ((m : ℝ) + 1) (3 * n : ℕ)) := Fintype.ofFinite _
  let _ : Fintype (BoxBond d ((m : ℝ) + 1) (3 * n : ℕ)) := Fintype.ofFinite _
  have h2 := abs_le.1 (abs_mean_slitRatio_sub_le hα hβ hτ hL x₀ hY hn h0 h1 hF₀ ht₀ hF ht hθ')
  have h3 := abs_le.1 (abs_mean_slitRatio_sub_le hα hβ hτ hL' x₀' hY hn h0 h1 hF₀ ht₀ hF' ht' hθ₂')
  have h4 := abs_mean_box_sub_le (G := K) hα hβ hτ0 hL hL' ((x₀, 0) : Vertex d M T)
    ((x₀', 0) : Vertex d M' T') (h := boxRatio ((m : ℝ) + 1) n F₀ t₀)
    (fun O ↦ (ratio_mem_Icc _ (fun g ↦ h0 _) (fun g ↦ h1 _) fun g g' ↦ isPlainSpins_div).1)
    (fun O ↦ (ratio_mem_Icc _ (fun g ↦ h0 _) (fun g ↦ h1 _) fun g g' ↦ isPlainSpins_div).2)
    (innerBonds d ((m : ℝ) + 1) n) (boxRatio_inter F₀ t₀)
    (fun e he ↦ by simpa [innerBonds] using he) (θ := θ)
    (by simpa only [Nat.card_eq_fintype_card] using hθ)
    (by simpa only [Nat.card_eq_fintype_card] using hθ₂)
  simp only [Nat.card_eq_fintype_card] at h4
  have hq : (0 : ℝ) < Fintype.card K := Nat.cast_pos.2 Fintype.card_pos
  have hθ0 : 0 ≤ θ := (radiusProb_mem_Icc (G := K) (S := ends) (ρ := dist ((m : ℝ) + 1))
    (odds_pos (d := d) (M := M) (T := T) hq hα hβ hτ0) n (0 : Vertex d M T)).1.trans (hθ 0)
  have h5 : 4 * ((innerBonds d ((m : ℝ) + 1) n).card : ℝ) * ((α + β) / ((m : ℝ) + 1)) * θ ≤
      4 * ((d + 1) * (2 * n + 1) ^ (d + 1)) * (α + β) * θ := by
    refine mul_le_mul_of_nonneg_right ?_ hθ0
    have h6 := mul_le_mul_of_nonneg_right (card_innerBonds_le (d := d) (n := n) m)
      (show (0 : ℝ) ≤ (α + β) / ((m : ℝ) + 1) by positivity)
    have h7 : ((d : ℝ) + 1) * (2 * n + 1) ^ (d + 1) * ((m : ℝ) + 1) * ((α + β) / ((m : ℝ) + 1)) =
        (d + 1) * (2 * n + 1) ^ (d + 1) * (α + β) := by field_simp
    rw [h7] at h6
    linarith
  have h6 := abs_le.1 (h4.trans h5)
  rw [abs_le]
  constructor <;> linarith [h2.1, h2.2, h3.1, h3.2, h6.1, h6.2]

end LGT.SpaceTime

end
