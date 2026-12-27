/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SlitLocal
import LGTLean.Net.WiredTori

/-!
# The mean of a local operator depends only on which points are joined

The quantum Potts model on the torus `(ℤ/M)^d` and the operators "multiply with `F(s)`, then
`s ↦ s t`" near the vertex `x₀`, as in `LGTLean/Net/SlitLocal.lean`: `F` and `t` are those of a
function `F₀` of the spins in a finite set `Y ⊆ ℤ^d` and of a configuration `t₀` that is trivial
outside of `Y`. Let `A` be the bonds in time from `(y, -1)` to `(y, 0)`, `y ∈ Y`.

* `LGT.SpaceTime.slitRatio_eq_patternRatio`: the mean of the operator given the open bonds
  (`LGT.SpaceTime.slitRatio`) depends only on which of the points `(y, -1)`, `(y, 0)` are joined by
  the open bonds that are not in `A`, and on which bonds of `A` are open, by a function that does
  not depend on the torus.
* `LGT.SpaceTime.exists_slitRatio_eq_sum`: **so it is a linear combination of the indicator
  functions of increasing events (`LGT.SpaceTime.Pattern`), with the same coefficients for all tori
  and all numbers of time steps.**

No decay of the clusters is assumed. The operators need not be increasing or decreasing in the
clusters; the increasing events are what can be compared between two tori
(`LGT.SpaceTime.mean_pattern_le`).

This file mentions no gauge theory. It moves to QICLean together with
`LGTLean/Net/RandomCluster.lean`.
-/

open Finset LGT.Clusters LGT.RandomCluster LGT.HomogeneousClusters

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.SpaceTime

/-! ### Functions of a finite set as combinations of increasing ones -/

/-- **Every function of the subsets of a finite set is a linear combination of the indicator
functions of `{S | P ⊆ S}`.** -/
theorem exists_increasing_coeff {ι : Type*} [Fintype ι] [DecidableEq ι] (Φ : Finset ι → ℝ) :
    ∃ c : Finset ι → ℝ, ∀ S, Φ S = ∑ P, c P * if P ⊆ S then 1 else 0 := by
  have key : ∀ n : ℕ, ∃ c : Finset ι → ℝ, (∀ P, n < P.card → c P = 0) ∧
      ∀ S, S.card ≤ n → Φ S = ∑ P, c P * if P ⊆ S then 1 else 0 := fun n ↦ by
    induction n with
    | zero =>
      refine ⟨fun P ↦ if P = ∅ then Φ ∅ else 0, fun P hP ↦ ite_eq_right fun h ↦ ?_, fun S hS ↦ ?_⟩
      · simp [h] at hP
      · obtain rfl : S = ∅ := card_eq_zero.1 (Nat.le_zero.1 hS)
        simp
    | succ n ih =>
      obtain ⟨c, h0, h⟩ := ih
      refine ⟨fun P ↦ if P.card = n + 1 then Φ P - ∑ Q, c Q * (if Q ⊆ P then 1 else 0) else c P,
        fun P hP ↦ ?_, fun S hS ↦ ?_⟩
      · beta_reduce
        rw [ite_eq_right (by omega), h0 P (by omega)]
      · rcases hS.lt_or_eq with h1 | h1
        · rw [h S (by omega)]
          refine sum_congr rfl fun P _ ↦ ?_
          beta_reduce
          by_cases hPS : P ⊆ S
          · have := card_le_card hPS
            rw [ite_eq_right (by omega : ¬P.card = n + 1)]
          · rw [ite_eq_right hPS, mul_zero, mul_zero]
        · have h2 : ∀ P, (if P.card = n + 1 then Φ P - ∑ Q, c Q * (if Q ⊆ P then 1 else 0) else
              c P) * (if P ⊆ S then 1 else 0) = c P * (if P ⊆ S then 1 else 0) +
                if P = S then Φ S - ∑ Q, c Q * (if Q ⊆ S then 1 else 0) else 0 := fun P ↦ by
            by_cases hP : P = S
            · subst hP
              rw [ite_eq_left h1, ite_eq_left subset_rfl, ite_eq_left rfl, h0 P (by omega)]
              ring
            · rw [ite_eq_right hP, add_zero]
              by_cases hPS : P ⊆ S
              · rw [ite_eq_right fun h3 ↦ hP (eq_of_subset_of_card_le hPS (by omega))]
              · rw [ite_eq_right hPS, mul_zero, mul_zero]
          rw [sum_congr rfl fun P _ ↦ h2 P, sum_add_distrib, sum_ite_eq' univ S,
            ite_eq_left (mem_univ S), add_sub_cancel]
  obtain ⟨c, -, h⟩ := key (Fintype.card ι)
  exact ⟨c, fun S ↦ h S (card_le_univ S)⟩

/-! ### Restrictions of the spins to some points -/

section Restrict

variable {V U K : Type*} [Fintype V] [Fintype U] [CommGroup K] [Fintype K] [DecidableEq K]

open scoped Classical in
/-- **A sum over a group of spins, for a function of the spins at some points.** -/
theorem sum_subgroup_restrict (N : Subgroup (V → K)) (j : U → V) {R : (U → K) → Prop}
    (h1 : ∀ g ∈ N, R fun u ↦ g (j u)) (h2 : ∀ h, R h → ∃ g ∈ N, ∀ u, g (j u) = h u)
    (w : (U → K) → ℝ) : ∑ g : V → K with g ∈ N, w (fun u ↦ g (j u)) =
      ((univ.filter fun g : V → K ↦ g ∈ N ∧ ∀ u, g (j u) = 1).card : ℝ) *
        ∑ h : U → K with R h, w h := by
  rw [← sum_fiberwise_of_maps_to (s := univ.filter fun g : V → K ↦ g ∈ N)
    (t := univ.filter R) (g := fun g u ↦ g (j u))
    fun g hg ↦ mem_filter.2 ⟨mem_univ _, h1 g (mem_filter.1 hg).2⟩, mul_sum]
  refine sum_congr rfl fun h hh ↦ ?_
  obtain ⟨g₀, hg₀, hj⟩ := h2 h (mem_filter.1 hh).2
  rw [sum_congr rfl fun g hg ↦ by rw [(mem_filter.1 hg).2], sum_const, nsmul_eq_mul]
  congr 2
  refine card_bij (fun g _ ↦ g * g₀⁻¹) (fun g hg ↦ ?_) (fun g _ g' _ h ↦ mul_right_cancel h)
    fun g hg ↦ ⟨g * g₀, ?_, mul_inv_cancel_right _ _⟩
  · obtain ⟨h3, h4⟩ := mem_filter.1 hg
    refine mem_filter.2 ⟨mem_univ _, N.mul_mem (mem_filter.1 h3).2 (N.inv_mem hg₀), fun u ↦ ?_⟩
    rw [Pi.mul_apply, Pi.inv_apply, hj, ← congrFun h4 u, mul_inv_cancel]
  · obtain ⟨-, h3, h4⟩ := mem_filter.1 hg
    refine mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, N.mul_mem h3 hg₀⟩, funext fun u ↦ ?_⟩
    rw [Pi.mul_apply, h4, one_mul, hj]

end Restrict

variable {d : ℕ} {K : Type*} [CommGroup K] [Fintype K] [DecidableEq K]

/-- **Values at some points extend to spins that fit the open bonds** if they are equal at joined
points. -/
theorem exists_extension {M T : ℕ} [NeZero M] [NeZero T] {U : Type*} (j : U → Vertex d M T)
    {A O : Finset (Bond d M T)} {h : U → K}
    (hh : ∀ u u', JoinedOff K ∅ A (j u) (j u') O → h u = h u') :
    ∃ g ∈ comp (fun e ↦ constOn K (ends e)) (constOn K ∅) (O \ A), ∀ u, g (j u) = h u := by
  classical
  refine ⟨fun v ↦ if H : ∃ u, JoinedOff K ∅ A (j u) v O then h H.choose else 1,
    mem_comp.2 ⟨fun u hu ↦ absurd hu (notMem_empty u), fun e he ↦ mem_constOn_ends.2 ?_⟩,
      fun u ↦ ?_⟩
  · have h1 : ∀ u, JoinedOff K ∅ A (j u) e.1 O ↔ JoinedOff K ∅ A (j u) (e.1 + step e.2) O :=
      fun u ↦ forall₂_congr fun g hg ↦ by rw [mem_constOn_ends.1 ((mem_comp.1 hg).2 e he)]
    simp only [h1]
  · have H : ∃ u', JoinedOff K ∅ A (j u') (j u) O := ⟨u, fun g _ ↦ rfl⟩
    beta_reduce
    rw [dite_eq_left H]
    exact hh _ _ H.choose_spec

/-! ### The function of the pattern -/

/-- The points of `Y` at the times `0` and `-1`. -/
def slitPoint (u : (Fin d → ℤ) × Bool) : Point d := (u.1, if u.2 then 0 else -1)

/-- The points where the bonds between these times begin. -/
def slitStarts (Y : Finset (Fin d → ℤ)) : Finset (Point d) := Y.map ⟨fun y ↦ (y, -1), fun _ _ h ↦
  congrArg Prod.fst h⟩

theorem mem_slitStarts {Y : Finset (Fin d → ℤ)} {z : Point d} :
    z ∈ slitStarts Y ↔ z.1 ∈ Y ∧ z.2 = -1 := by
  rw [slitStarts, mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨hy, rfl⟩
  · rintro ⟨h1, h2⟩
    exact ⟨z.1, h1, Prod.ext rfl h2.symm⟩

open scoped Classical in
/-- **The mean of the operator** as a function of the joined pairs `ρ` and the open bonds `b`. -/
def patternRatio (Y : Finset (Fin d → ℤ)) (F₀ : ((Fin d → ℤ) → K) → ℝ) (t₀ : (Fin d → ℤ) → K)
    (ρ : Y × Bool → Y × Bool → Prop) (b : Y → Prop) : ℝ :=
  (∑ h : Y × Bool → K with (∀ u u', ρ u u' → h u = h u') ∧
      ∀ y, b y → h (y, false) = h (y, true) * t₀ y,
    F₀ fun y ↦ if hy : y ∈ Y then h (⟨y, hy⟩, true) else 1) /
      ((univ.filter fun h : Y × Bool → K ↦ (∀ u u', ρ u u' → h u = h u') ∧
        ∀ y, b y → h (y, false) = h (y, true)).card : ℝ)

section Torus

variable {M T : ℕ} [NeZero M] [NeZero T]

/-- **The mean of the operator given the open bonds is a function of the pattern.** -/
theorem slitRatio_eq_patternRatio (x₀ : Fin d → ZMod M) {Y : Finset (Fin d → ℤ)}
    (hY : ∀ y ∈ Y, ∀ i, 2 * (y i).natAbs < M) {F₀ : ((Fin d → ℤ) → K) → ℝ} {t₀ : (Fin d → ℤ) → K}
    (hF₀ : ∀ s s', (∀ y ∈ Y, s y = s' y) → F₀ s = F₀ s') (ht₀ : ∀ y ∉ Y, t₀ y = 1)
    {F : ((Fin d → ZMod M) → K) → ℝ} {t : (Fin d → ZMod M) → K}
    (hF : ∀ s, F s = F₀ fun y ↦ s fun i ↦ (y i : ZMod M) + x₀ i)
    (ht : ∀ v, t v = t₀ fun i ↦ (v i - x₀ i).valMinAbs) (O : Finset (Bond d M T)) :
    slitRatio F t O = patternRatio Y F₀ t₀
      (fun u u' ↦ JoinedOff K ∅ (placeBonds (x₀, 0) (slitStarts Y))
        (toTorus (slitPoint (u.1.val, u.2)) + (x₀, 0))
          (toTorus (slitPoint (u'.1.val, u'.2)) + (x₀, 0)) O)
      fun y ↦ (toTorus (y.val, -1) + (x₀, 0), none) ∈ O := by
  classical
  set x : Vertex d M T := (x₀, 0) with hx
  set A := placeBonds x (slitStarts Y) with hA
  set j : Y × Bool → Vertex d M T := fun u ↦ toTorus (slitPoint (u.1.val, u.2)) + x with hj
  set N := comp (fun e ↦ constOn K (ends e)) (constOn K ∅) (O \ A) with hN
  set b : Y → Prop := fun y ↦ ((toTorus (y.val, -1) + x, none) : Bond d M T) ∈ O with hb
  have hstep : ∀ y : Y, (toTorus (y.val, -1) + x : Vertex d M T) + step none = j (y, true) :=
    fun y ↦ by
      rw [add_right_comm, ← toTorus_pointStep, ← toTorus_add]
      simp [hj, slitPoint, pointStep]
  have hfst : ∀ y : Y, (toTorus (y.val, -1) + x : Vertex d M T) = j (y, false) := fun y ↦ by
    simp [hj, slitPoint]
  have hsnd : ∀ y : Y, (toTorus (y.val, -1) + x : Vertex d M T).2 + 1 = 0 := fun y ↦ by
    simp [toTorus, hx]
  have htY : ∀ y : Y, t (toTorus (y.val, -1) + x : Vertex d M T).1 = t₀ y.val := fun y ↦ by
    rw [ht]
    congr 1
    funext i
    have h1 : (toTorus (y.val, -1) + x : Vertex d M T).1 i - x₀ i = (y.val i : ZMod M) :=
      add_sub_cancel_right _ _
    rw [h1]
    have h2 := hY _ y.property i
    refine (ZMod.valMinAbs_spec _ _).2 ⟨rfl, ?_, ?_⟩ <;> omega
  -- slit bonds outside of `A` have a trivial label
  have hout : ∀ e : Bond d M T, e ∉ A → e.2 = none → e.1.2 + 1 = 0 → t e.1.1 = 1 :=
      fun e he h1 h2 ↦ by
    by_contra h3
    rw [ht] at h3
    refine he (mem_image.2 ⟨((fun i ↦ (e.1.1 i - x₀ i).valMinAbs), -1), mem_slitStarts.2
      ⟨by_contra fun h4 ↦ h3 (ht₀ _ h4), rfl⟩, Prod.ext (Prod.ext (funext fun i ↦ ?_) ?_) h1.symm⟩)
    · change (((e.1.1 i - x₀ i).valMinAbs : ℤ) : ZMod M) + x₀ i = _
      rw [ZMod.coe_valMinAbs, sub_add_cancel]
    · change ((-1 : ℤ) : ZMod T) + 0 = _
      push_cast
      rw [add_zero]
      exact (eq_neg_of_add_eq_zero_left h2).symm
  have hinA : ∀ e ∈ A, ∃ y : Y, e = (toTorus (y.val, -1) + x, none) := fun e he ↦ by
    obtain ⟨z, hz, rfl⟩ := mem_image.1 he
    obtain ⟨h1, h2⟩ := mem_slitStarts.1 hz
    exact ⟨⟨z.1, h1⟩, by rw [← h2]⟩
  -- the conditions for the spins
  have hN' : ∀ g : Vertex d M T → K, g ∈ N ↔ ∀ e ∈ O \ A, g e.1 = g (e.1 + step e.2) := fun g ↦ by
    rw [hN, mem_comp]
    refine ⟨fun h e he ↦ mem_constOn_ends.1 (h.2 e he), fun h ↦
      ⟨fun u hu ↦ absurd hu (notMem_empty u), fun e he ↦ mem_constOn_ends.2 (h e he)⟩⟩
  have hsplit : ∀ p : Bond d M T → Prop,
      (∀ e ∈ O, p e) ↔ (∀ e ∈ O \ A, p e) ∧ ∀ y, b y → p (toTorus (y.val, -1) + x, none) :=
    fun p ↦ by
      refine ⟨fun h ↦ ⟨fun e he ↦ h e (mem_sdiff.1 he).1, fun y hy ↦ h _ hy⟩, fun h e he ↦ ?_⟩
      by_cases heA : e ∈ A
      · obtain ⟨y, rfl⟩ := hinA e heA
        exact h.2 y he
      · exact h.1 e (mem_sdiff.2 ⟨he, heA⟩)
  have hslit : ∀ g : Vertex d M T → K, g ∈ slitSpins 1 t O ↔
      g ∈ N ∧ ∀ y, b y → g (j (y, false)) = g (j (y, true)) * t₀ y := fun g ↦ by
    rw [slitSpins, mem_filter, hsplit, hN']
    refine (and_iff_right (mem_univ _)).trans (and_congr (forall₂_congr fun e he ↦ ?_)
      (forall₂_congr fun y _ ↦ ?_))
    · unfold IsSlit
      split_ifs with h1
      · rw [hout e (mem_sdiff.1 he).2 h1.1 h1.2, mul_one]
      · rw [twist_one, mul_one]
    · unfold IsSlit
      rw [ite_eq_left ⟨rfl, hsnd y⟩]
      dsimp only
      rw [hstep, htY, hfst]
  have hcomp : ∀ g : Vertex d M T → K, g ∈ comp (fun e ↦ constOn K (ends e)) (constOn K ∅) O ↔
      g ∈ N ∧ ∀ y, b y → g (j (y, false)) = g (j (y, true)) := fun g ↦ by
    have h1 : g ∈ comp (fun e ↦ constOn K (ends e)) (constOn K ∅) O ↔
        ∀ e ∈ O, g e.1 = g (e.1 + step e.2) := by
      rw [mem_comp]
      exact ⟨fun h e he ↦ mem_constOn_ends.1 (h.2 e he), fun h ↦
        ⟨fun u hu ↦ absurd hu (notMem_empty u), fun e he ↦ mem_constOn_ends.2 (h e he)⟩⟩
    rw [h1, hsplit, hN']
    refine and_congr_right fun _ ↦ forall₂_congr fun y _ ↦ ?_
    dsimp only
    rw [hstep, hfst]
  -- the restriction to the points
  set R : (Y × Bool → K) → Prop := fun h ↦ ∀ u u', JoinedOff K ∅ A (j u) (j u') O → h u = h u'
    with hR
  have key := sum_subgroup_restrict N j (R := R) (fun g hg u u' h ↦ h g hg)
    fun h hh ↦ exists_extension j hh
  set c : ℝ := ((univ.filter fun g : Vertex d M T → K ↦ g ∈ N ∧ ∀ u, g (j u) = 1).card : ℝ) with hc
  have hc0 : c ≠ 0 := by
    have : 0 < (univ.filter fun g : Vertex d M T → K ↦ g ∈ N ∧ ∀ u, g (j u) = 1).card :=
      card_pos.2 ⟨1, mem_filter.2 ⟨mem_univ _, N.one_mem, fun _ ↦ rfl⟩⟩
    exact (Nat.cast_pos.2 this).ne'
  have hFg : ∀ g : Vertex d M T → K, F (fun y ↦ g (y, 0)) =
      F₀ fun y ↦ if hy : y ∈ Y then g (j (⟨y, hy⟩, true)) else 1 := fun g ↦ by
    rw [hF]
    refine hF₀ _ _ fun y hy ↦ ?_
    rw [dite_eq_left hy]
    refine congrArg g (Prod.ext rfl ?_)
    simp [hj, slitPoint, toTorus, hx]
  have hsum : ∀ (w : (Y × Bool → K) → ℝ) (q : (Y × Bool → K) → Prop)
      (s : Finset (Vertex d M T → K)),
      (∀ g, g ∈ s ↔ g ∈ N ∧ q fun u ↦ g (j u)) → ∑ g ∈ s, w (fun u ↦ g (j u)) =
        c * ∑ h : Y × Bool → K with R h ∧ q h, w h := fun w q s hs ↦ by
    have h1 := key fun h ↦ if q h then w h else 0
    rw [← sum_filter, ← sum_filter, filter_filter, filter_filter] at h1
    refine Eq.trans (sum_congr ?_ fun _ _ ↦ rfl) (h1.trans ?_)
    · ext g
      simp only [hs, mem_filter, mem_univ, true_and]
    · rw [hc]
      congr!
  have hnum := hsum (fun h ↦ F₀ fun y ↦ if hy : y ∈ Y then h (⟨y, hy⟩, true) else 1)
    (fun h ↦ ∀ y, b y → h (y, false) = h (y, true) * t₀ y) _ hslit
  have hden := hsum (fun _ ↦ 1) (fun h ↦ ∀ y, b y → h (y, false) = h (y, true))
    (univ.filter fun g ↦ g ∈ comp (fun e ↦ constOn K (ends e)) (constOn K ∅) O) fun g ↦ by
      rw [mem_filter, and_iff_right (mem_univ g), hcomp]
  have hcard : (Nat.card (comp (fun e : Bond d M T ↦ constOn K (ends e)) (constOn K ∅) O) : ℝ) =
      ∑ g : Vertex d M T → K with g ∈ comp (fun e ↦ constOn K (ends e)) (constOn K ∅) O, 1 := by
    rw [sum_const, nsmul_eq_mul, mul_one]
    exact congrArg _ (Nat.subtype_card _ fun g ↦ by rw [mem_filter, and_iff_right (mem_univ g)])
  rw [slitRatio, hcard, hden, sum_congr rfl fun g _ ↦ hFg g, hnum, mul_div_mul_left _ _ hc0,
    patternRatio, sum_const, nsmul_eq_mul, mul_one]
  congr!

/-! ### The combination of increasing events -/

/-- The pairs of points in a set of conditions. -/
def pairsOf {Y : Finset (Fin d → ℤ)} (P : Finset ((Y × Bool) × (Y × Bool) ⊕ Y)) :
    Finset (Point d × Point d) := by
  classical
  exact P.toLeft.image fun p ↦ (slitPoint (p.1.1.val, p.1.2), slitPoint (p.2.1.val, p.2.2))

/-- The points of the bonds in a set of conditions. -/
def startsOf {Y : Finset (Fin d → ℤ)} (P : Finset ((Y × Bool) × (Y × Bool) ⊕ Y)) :
    Finset (Point d) := by
  classical
  exact P.toRight.image fun y ↦ (y.val, -1)

theorem startsOf_subset {Y : Finset (Fin d → ℤ)} (P : Finset ((Y × Bool) × (Y × Bool) ⊕ Y)) :
    startsOf P ⊆ slitStarts Y := fun z hz ↦ by
  classical
  obtain ⟨y, -, rfl⟩ := mem_image.1 hz
  exact mem_slitStarts.2 ⟨y.property, rfl⟩

theorem mem_pairsOf {Y : Finset (Fin d → ℤ)} {P : Finset ((Y × Bool) × (Y × Bool) ⊕ Y)}
    {p : Point d × Point d} (hp : p ∈ pairsOf P) : slitPoints Y p.1 ∧ slitPoints Y p.2 := by
  classical
  obtain ⟨⟨⟨y, s⟩, y', s'⟩, -, rfl⟩ := mem_image.1 hp
  refine ⟨⟨y.property, ?_⟩, y'.property, ?_⟩
  · cases s <;> simp [slitPoint]
  · cases s' <;> simp [slitPoint]

open scoped Classical in
/-- **The mean given the open bonds is a combination of increasing events**, with coefficients that
depend neither on the torus nor on the number of the time steps. -/
theorem exists_slitRatio_eq_sum {Y : Finset (Fin d → ℤ)} {F₀ : ((Fin d → ℤ) → K) → ℝ}
    {t₀ : (Fin d → ℤ) → K} (hF₀ : ∀ s s', (∀ y ∈ Y, s y = s' y) → F₀ s = F₀ s')
    (ht₀ : ∀ y ∉ Y, t₀ y = 1) :
    ∃ c : Finset ((Y × Bool) × (Y × Bool) ⊕ Y) → ℝ, ∀ (M T : ℕ) [NeZero M] [NeZero T],
      (∀ y ∈ Y, ∀ i, 2 * (y i).natAbs < M) → ∀ (x₀ : Fin d → ZMod M)
        (F : ((Fin d → ZMod M) → K) → ℝ) (t : (Fin d → ZMod M) → K),
        (∀ s, F s = F₀ fun y ↦ s fun i ↦ (y i : ZMod M) + x₀ i) →
        (∀ v, t v = t₀ fun i ↦ (v i - x₀ i).valMinAbs) → ∀ O : Finset (Bond d M T),
          slitRatio F t O = ∑ P, c P * if Pattern K ∅ (placeBonds (x₀, 0) (slitStarts Y))
            (placeBonds (x₀, 0) (startsOf P)) (placePairs (x₀, 0) (pairsOf P)) O then 1 else 0 := by
  obtain ⟨c, hc⟩ := exists_increasing_coeff fun S : Finset ((Y × Bool) × (Y × Bool) ⊕ Y) ↦
    patternRatio Y F₀ t₀ (fun u u' ↦ .inl (u, u') ∈ S) fun y ↦ .inr y ∈ S
  refine ⟨c, fun M T _ _ hY x₀ F t hF ht O ↦ ?_⟩
  rw [slitRatio_eq_patternRatio x₀ hY hF₀ ht₀ hF ht O]
  have h1 := hc (univ.filter (Sum.elim (fun p ↦ JoinedOff K ∅ (placeBonds (x₀, 0) (slitStarts Y))
    (toTorus (slitPoint (p.1.1.val, p.1.2)) + (x₀, 0))
      (toTorus (slitPoint (p.2.1.val, p.2.2)) + (x₀, 0)) O)
        fun y ↦ ((toTorus (y.val, -1) + (x₀, 0), none) : Bond d M T) ∈ O))
  simp only [mem_filter, mem_univ, true_and, Sum.elim_inl, Sum.elim_inr] at h1
  rw [h1]
  refine sum_congr rfl fun P _ ↦ ?_
  congr 1
  refine if_congr ?_ rfl rfl
  constructor
  · refine fun h ↦ ⟨fun p hp ↦ ?_, fun e he ↦ ?_⟩
    · obtain ⟨p₁, h₁, rfl⟩ := mem_image.1 hp
      obtain ⟨p₂, h₂, rfl⟩ := mem_image.1 h₁
      exact (mem_filter.1 (h (mem_toLeft.1 h₂))).2
    · obtain ⟨z, hz, rfl⟩ := mem_image.1 he
      obtain ⟨y, hy, rfl⟩ := mem_image.1 hz
      exact (mem_filter.1 (h (mem_toRight.1 hy))).2
  · rintro ⟨h2, h3⟩ (p | y) hp
    · exact mem_filter.2 ⟨mem_univ _,
        h2 _ (mem_image_of_mem _ (mem_image_of_mem _ (mem_toLeft.2 hp)))⟩
    · exact mem_filter.2 ⟨mem_univ _,
        h3 (mem_image_of_mem _ (mem_image_of_mem _ (mem_toRight.2 hp)))⟩

end Torus

end LGT.SpaceTime

end
