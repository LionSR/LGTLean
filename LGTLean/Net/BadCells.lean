/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.PlaneContours
import LGTLean.Net.TorusPeierls

/-!
# Peierls' argument for cells with one bad kind

Let `ρ ≥ 0` be weights of a finite set of configurations, and let every cell `x ∈ (ℤ/L)^D` be bad or
not. If the configurations with bad cells in a set `T` have a weight of at most `u ^ (4 #T)`, for
every `T`, and `A` is a set of cells such that between a cell in `A` and a neighbour that is not in
`A` one of the two is bad, then **for any two cells `x`, `y`, the configurations for which exactly
one of them is in `A` have a weight of at most `256 e D u`**, if `32 e u ≤ 1`
(`LGT.BadCells.separated_le`). The exponent `4` is needed since one bad cell can be at four walls
in a plane.

The mixed cubes of the Potts model with many colours are the case of
`LGTLean/Net/PottsOrder.lean` (`LGT.Potts.HasFewMixedCubes.separated_le`). The file mentions no
gauge theory; it belongs in QICLean.
-/

open Finset Function

namespace LGT.BadCells

variable {D L : ℕ} [NeZero L] {Ω : Type*} [Fintype Ω] {ρ : Ω → ℝ} {u : ℝ}
  {bad A : Ω → (Fin D → ZMod L) → Prop} (hρ : ∀ g, 0 ≤ ρ g)
  (hbad : ∀ T : Finset (Fin D → ZMod L), eventWeight ρ {g | ∀ x ∈ T, bad g x} ≤ u ^ (4 * #T))
  (hA : ∀ g x k, ¬ (A g x ↔ A g (x + Pi.single k 1)) → bad g x ∨ bad g (x + Pi.single k 1))

include hρ hbad hA

/-- Many walls of a set are improbable, if every wall has a bad cell at one of its ends. -/
theorem sum_walls_le (hu0 : 0 ≤ u) (hu1 : u ≤ 1) {i j : Fin D} (hij : i ≠ j)
    (x : Fin D → ZMod L) (Q : Finset (PlaneLink L)) :
    eventWeight ρ {g | Q ⊆ planeWalls fun p ↦ A g (planePoint x i j p)} ≤
      (2 * u) ^ #Q := by
  classical
  -- the bad cell at one of the ends of every link
  set pt : PlaneLink L → Bool → (Fin D → ZMod L) :=
    fun l s ↦ planePoint x i j (if s then planeDst l else l.1) with hpt
  set F : (Q → Bool) → Set Ω :=
    fun f ↦ {g | ∀ y ∈ univ.image fun l : Q ↦ pt l (f l), bad g y} with hF
  have hsub : {g | Q ⊆ planeWalls fun p ↦ A g (planePoint x i j p)} ⊆ ⋃ f, F f :=
    fun g hg ↦ by
      have h1 : ∀ l : Q, ∃ s, bad g (pt l s) := fun l ↦ by
        have h2 := mem_planeWalls.1 (hg l.property)
        rw [planePoint_planeDst x hij] at h2
        rcases hA _ _ _ h2 with h3 | h3
        · exact ⟨false, h3⟩
        · refine ⟨true, ?_⟩
          simp only [hpt, ite_true, planePoint_planeDst x hij]
          exact h3
      choose f hf using h1
      refine Set.mem_iUnion.2 ⟨f, fun y hy ↦ ?_⟩
      obtain ⟨l, -, rfl⟩ := mem_image.1 hy
      exact hf l
  have hunion : eventWeight ρ (⋃ f, F f) ≤ ∑ f, eventWeight ρ (F f) := by
    simp only [eventWeight]
    rw [sum_comm]
    refine sum_le_sum fun g _ ↦ ?_
    by_cases h : g ∈ ⋃ f, F f
    · obtain ⟨f, hf⟩ := Set.mem_iUnion.1 h
      rw [Set.indicator_of_mem h, ← Set.indicator_of_mem hf ρ]
      exact single_le_sum (f := fun f ↦ (F f).indicator ρ g)
        (fun f _ ↦ Set.indicator_nonneg (fun g _ ↦ hρ g) _) (mem_univ f)
    · rw [Set.indicator_of_notMem h]
      exact sum_nonneg fun f _ ↦ Set.indicator_nonneg (fun g _ ↦ hρ g) _
  have hterm : ∀ f, eventWeight ρ (F f) ≤ u ^ #Q := fun f ↦ by
    refine (hbad _).trans (pow_le_pow_of_le_one hu0 hu1 ?_)
    -- every vertex of the plane has four links
    have h1 := card_le_mul_card_image (univ : Finset Q) (f := fun l : Q ↦ pt l (f l)) 4
      fun y hy ↦ by
        obtain ⟨l₀, -, hl₀⟩ := mem_image.1 hy
        set p : ZMod L × ZMod L :=
          if f l₀ then planeDst l₀.val else l₀.val.1 with hp
        have hyp : planePoint x i j p = y := hl₀
        refine le_trans (card_le_card_of_injOn (t := ({(p, false), (p, true),
          ((p.1 - 1, p.2), false), ((p.1, p.2 - 1), true)} : Finset (PlaneLink L)))
            (fun l ↦ l.val) (fun l hl ↦ ?_) fun l _ l' _ h ↦ Subtype.ext h) card_le_four
        have h2 : pt l (f l) = y := by simpa using hl
        rw [← hyp] at h2
        have h3 := planePoint_injective x hij h2
        obtain ⟨⟨⟨a, b⟩, s⟩, hlQ⟩ := l
        cases hfl : f ⟨((a, b), s), hlQ⟩
        · rw [hfl] at h3
          simp only [Bool.false_eq_true, ite_false] at h3
          rw [← h3]
          cases s <;> simp
        · rw [hfl] at h3
          simp only [ite_true] at h3
          rw [← h3]
          cases s <;> simp [planeDst]
    rwa [card_univ, Fintype.card_coe] at h1
  calc _ ≤ ∑ f, eventWeight ρ (F f) := (eventWeight_mono hρ hsub).trans hunion
    _ ≤ ∑ _f : Q → Bool, u ^ #Q := sum_le_sum fun f _ ↦ hterm f
    _ = _ := by simp [mul_pow]

/-- **Peierls' bound for two cells** whose vertices differ in one coordinate. -/
theorem separated_le_of_update (hu0 : 0 ≤ u) (hu : 32 * Real.exp 1 * u ≤ 1)
    {i j : Fin D} (hij : i ≠ j) (x : Fin D → ZMod L) (a : ZMod L) :
    eventWeight ρ {g | ¬ (A g x ↔ A g (update x i a))} ≤
      256 * Real.exp 1 * u := by
  classical
  have he : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have hu1 : u ≤ 1 := by nlinarith
  set A' : Ω → ZMod L × ZMod L → Prop :=
    fun g p ↦ A g (planePoint x i j p) with hA'
  have hP : ∀ Q : Finset (PlaneLink L),
      ∑ g with Q ⊆ planeWalls (A' g), ρ g ≤ (2 * u) ^ #Q := fun Q ↦ by
    have h1 := eventWeight_eq_sum_filter ρ {g | Q ⊆ planeWalls (A' g)}
    simp only [Set.mem_ofPred_eq] at h1
    rw [← h1]
    exact sum_walls_le hρ hbad hA hu0 hu1 hij x Q
  have h := sum_separated_le hρ (by positivity) (by linarith) hP (x i) (x j)
    (m := (a - x i).val) (ZMod.val_lt _).le
  have h1 := eventWeight_eq_sum_filter ρ
    {g | ¬ (A' g (x i, x j) ↔ A' g (x i + ((a - x i).val : ℕ), x j))}
  simp only [Set.mem_ofPred_eq] at h1
  rw [← h1] at h
  refine (eventWeight_mono hρ fun g hg ↦ ?_).trans (h.trans_eq (by ring))
  have h2 : planePoint x i j (x i, x j) = x := by simp [planePoint]
  have h3 : planePoint x i j (x i + ((a - x i).val : ℕ), x j) = update x i a := by
    rw [ZMod.natCast_zmod_val, add_sub_cancel]
    funext k
    by_cases h1 : k = j
    · subst h1
      simp [planePoint, hij.symm]
    · simp [planePoint, h1]
  simpa only [hA', Set.mem_ofPred_eq, h2, h3] using hg

/-- **Peierls' bound for any two cells.** -/
theorem separated_le (hD : 2 ≤ D) (hu0 : 0 ≤ u) (hu : 32 * Real.exp 1 * u ≤ 1)
    (x y : Fin D → ZMod L) :
    eventWeight ρ {g | ¬ (A g x ↔ A g y)} ≤
      D * (256 * Real.exp 1 * u) := by
  have key : ∀ J : Finset (Fin D),
      eventWeight ρ {g | ¬ (A g x ↔ A g (J.piecewise y x))} ≤
        J.card * (256 * Real.exp 1 * u) := fun J ↦ by
    induction J using Finset.induction_on with
    | empty => simp [eventWeight]
    | insert i J hi ih =>
      have : Nontrivial (Fin D) := Fin.nontrivial_iff_two_le.2 hD
      obtain ⟨j, hj⟩ := exists_ne i
      have h1 := separated_le_of_update hρ hbad hA hu0 hu hj.symm (J.piecewise y x) (y i)
      rw [← piecewise_insert] at h1
      rw [card_insert_of_notMem hi]
      push_cast
      rw [add_mul, one_mul]
      refine le_trans ((eventWeight_mono hρ fun g hg ↦ ?_).trans
        (eventWeight_union_le hρ _ _)) (add_le_add ih h1)
      simp only [Set.mem_union, Set.mem_ofPred_eq] at hg ⊢
      tauto
  have h := key univ
  rwa [piecewise_univ, card_univ, Fintype.card_fin] at h

end LGT.BadCells
