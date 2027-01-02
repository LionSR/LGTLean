/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Winding.Domination
import LGTLean.Net.SpinRatio

/-!
# Gaussian domination for a graph embedded in a reflection symmetric graph

Let `score ψ f` be the expectation in a real wave function `ψ` of minus the Hamiltonian of a spin
system on a finite graph with sites `V` and links `E`,
`b ∑_v k_v - (a/2) ∑_e (s_{src e} - s_{dst e} - f_e)²`, with a real field `f` on the links
(`LGT.Winding.score`). Here `|s| ≤ 1`, `k` is an involution of the spin values and `a, b ≥ 0`. If
the graph has enough reflections, a bound `score ψ 0 ≤ B ‖ψ‖²` for all `ψ` extends to all fields
`f` by `LGT.Winding.score_le_zero_field`. We treat a graph without reflections.

Let the sites and links be embedded in those of a second graph with links `D`, in which every link
joins the two halves of a reflection, and let `A ⊆ E` be a set of links for which the embedding
respects the ends. Then `score ψ 0 ≤ B ‖ψ‖²` for all `ψ` implies, for all `ψ` and `f`,

`score ψ f ≤ (B + 2a (|E| + |D| - 2|A|)) ‖ψ‖²`.

Each link outside `A`, on either graph, costs at most `2a`, and the sites of the second graph
outside the image of `V` cost nothing, since the wave function may be taken constant in their
spins.

## Main results

* `LGT.Winding.score_bound_of_extension`: the bound above.
-/

open Finset

noncomputable section

namespace LGT.Winding

open SpinRatio

variable {V E W D S : Type*} [Fintype V] [DecidableEq V] [Fintype E]
  [Fintype W] [DecidableEq W] [Fintype D] [Fintype S]
  {src dst : E → V} {u v : D → W} {s : S → ℝ} {k : S → S} {a b : ℝ}

private def changeCost (k : S → S) (ψ : (V → S) → ℝ) (i : V) :=
  ∑ x, (ψ x - ψ (Function.update x i (k (x i)))) ^ 2

private def action (src dst : E → V) (s : S → ℝ) (k : S → S) (a b : ℝ)
    (ψ : (V → S) → ℝ) (f : E → ℝ) (sites : Finset V) (bonds : Finset E) :=
  b / 2 * (∑ i ∈ sites, changeCost k ψ i) +
  a / 2 * ∑ e ∈ bonds, bondCost s ψ (src e) (dst e) (f e)

private theorem full_action (hk : Function.Involutive k) (ψ : (V → S) → ℝ) (f : E → ℝ) :
    action src dst s k a b ψ f univ univ =
      b * Fintype.card V * (∑ x, ψ x ^ 2) - score src dst s k a b ψ f := by
  have he (i) : changeCost k ψ i = 2 * (∑ x, ψ x ^ 2) - 2 * flipScore k ψ i := by
    let T (x : V → S) := Function.update x i (k (x i))
    have ht : Function.Involutive T := by intro x; simp [T, hk _]
    have h := Fintype.sum_bijective T ht.bijective (fun x ↦ ψ (T x) ^ 2)
      (fun x ↦ ψ x ^ 2) (fun _ ↦ rfl)
    change ∑ x, (ψ x - ψ (T x)) ^ 2 = 2 * (∑ x, ψ x ^ 2) - 2 * ∑ x, ψ x * ψ (T x)
    simp only [sub_sq, mul_assoc (2 : ℝ), sum_sub_distrib, sum_add_distrib, ← mul_sum, h]
    ring
  simp only [action, he, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum, score]
  ring

private theorem action_ge (ha : 0 ≤ a) (hb : 0 ≤ b) (ψ : (V → S) → ℝ)
    (f : E → ℝ) (A : Finset V) (B : Finset E) :
    action src dst s k a b ψ f A B ≤ action src dst s k a b ψ f univ univ := by
  unfold action
  apply add_le_add
  · exact mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg (subset_univ A) (fun _ _ _ ↦
        sum_nonneg fun _ _ ↦ sq_nonneg _)) (by positivity)
  exact mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg (subset_univ B) (fun _ _ _ ↦
      sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))) (by positivity)

private theorem action_le (ha : 0 ≤ a) (hs : ∀ g, |s g| ≤ 1) (ψ : (V → S) → ℝ)
    (f : E → ℝ) (A : Finset V) (B : Finset E)
    (hψ : ∀ i ∉ A, ∀ x, ψ (Function.update x i (k (x i))) = ψ x)
    (hf : ∀ e ∉ B, f e = 0) :
    action src dst s k a b ψ f univ univ ≤ action src dst s k a b ψ f A B +
      2 * a * (Fintype.card E - (B.card : ℝ)) * ∑ x, ψ x ^ 2 := by
  classical
  have h₁ : ∑ i ∈ A, changeCost k ψ i = ∑ i, changeCost k ψ i := by
    refine sum_subset (subset_univ _) ?_
    intro i _ hi
    simp [changeCost, hψ i hi]
  let C (e) := bondCost s ψ (src e) (dst e) (f e)
  have he (e) (h : e ∈ Bᶜ) : C e ≤ 4 * ∑ x, ψ x ^ 2 := by
    unfold C bondCost
    rw [hf _ (mem_compl.mp h), mul_sum]
    refine sum_le_sum fun x _ ↦ ?_
    rw [sub_zero, mul_comm (ψ x ^ 2)]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have h' := (abs_sub _ _).trans (add_le_add (hs (x (src e))) (hs (x (dst e))))
    nlinarith [sq_abs (s (x (src e)) - s (x (dst e))), abs_nonneg (s (x (src e)) - s (x (dst e)))]
  have h₂ := sum_le_sum he
  rw [sum_const, nsmul_eq_mul, card_compl, Nat.cast_sub (card_le_univ B)] at h₂
  unfold action
  rw [h₁]
  change _ + a / 2 * (∑ e, C e) ≤ _ + a / 2 * (∑ e ∈ B, C e) + _
  rw [← sum_add_sum_compl B C]
  linarith only [mul_le_mul_of_nonneg_left h₂ ha]

variable (J : V ↪ W) (K : E ↪ D) (A : Finset E)
  (h₁ : ∀ e ∈ A, u (K e) = J (src e)) (h₂ : ∀ e ∈ A, v (K e) = J (dst e))

local notation "Y" => ({w // w ∉ Set.range J} → S)

open Classical in
private theorem change_glue (φ : (W → S) → ℝ) (k : S → S) (i : V) :
    changeCost k φ (J i) =
      ∑ y : Y, changeCost k (fun x ↦ φ (glue J (x, y))) i := by
  classical
  have h (x : V → S) (y : Y) :
      Function.update (glue J (x, y)) (J i) (k (glue J (x, y) (J i))) =
        glue J (Function.update x i (k (x i)), y) := by
    funext w
    by_cases hw : w ∈ Set.range J
    · obtain ⟨j, rfl⟩ := hw
      by_cases hj : j = i
      · subst j
        rw [Function.update_self, glue_apply_image, glue_apply_image]
        exact (Function.update_self i (k (x i)) x).symm
      rw [Function.update_of_ne (J.injective.ne hj), glue_apply_image, glue_apply_image]
      exact (Function.update_of_ne hj (k (x i)) x).symm
    rw [Function.update_of_ne (show w ≠ J i from fun h ↦ hw ⟨i, h.symm⟩),
      glue_apply_outside J _ hw, glue_apply_outside J _ hw]
  unfold changeCost
  rw [← (glue J).sum_comp, Fintype.sum_prod_type_right]
  simp only [h]

open Classical in
omit [Fintype E] [Fintype D] in
include h₁ h₂ in
private theorem action_glue (φ : (W → S) → ℝ) (f : E → ℝ) (g : D → ℝ)
    (hg : ∀ e ∈ A, g (K e) = f e) :
    action u v s k a b φ g (univ.map J) (A.map K) =
      ∑ y : Y, action src dst s k a b (fun x ↦ φ (glue J (x, y))) f univ A := by
  have h (e) (he : e ∈ A) :
      bondCost s φ (u (K e)) (v (K e)) (g (K e)) =
      ∑ y : Y, bondCost s (fun x ↦ φ (glue J (x, y))) (src e) (dst e) (f e) := by
    unfold bondCost
    rw [← (glue J).sum_comp, Fintype.sum_prod_type_right, h₁ _ he, h₂ _ he, hg _ he]
    simp only [glue_apply_image]
  unfold action
  rw [sum_map, sum_map, sum_add_distrib, ← mul_sum, ← mul_sum,
    sum_congr rfl fun e he ↦ h e he]
  simp_rw [change_glue J φ k]
  congr 2 <;> exact sum_comm

open Classical in
include h₁ h₂ in
private theorem extension_lower (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : ∀ g, |s g| ≤ 1)
    (hk : Function.Involutive k) {B : ℝ} (hB : ∀ ψ, score src dst s k a b ψ 0 ≤
      B * ∑ x, ψ x ^ 2) (φ : (W → S) → ℝ) :
    (b * Fintype.card V - B - 2 * a * (Fintype.card E - (A.card : ℝ))) *
      (∑ x, φ x ^ 2) ≤ action u v s k a b φ 0 univ univ := by
  let ψ (y : Y) x := φ (glue J (x, y))
  refine le_trans ?_ (action_ge ha hb φ 0 (univ.map J) (A.map K))
  rw [action_glue J K A h₁ h₂ φ 0 0 (fun _ _ ↦ rfl),
    ← (glue J).sum_comp, Fintype.sum_prod_type_right, mul_sum]
  refine sum_le_sum fun y _ ↦ ?_
  have h := action_le (src := src) (dst := dst) (k := k) (b := b) ha hs
    (ψ y) 0 univ A (fun i hi ↦ (hi (mem_univ i)).elim) (fun _ _ ↦ rfl)
  rw [full_action hk] at h
  change _ * (∑ x, ψ y x ^ 2) ≤ action src dst s k a b (ψ y) 0 univ A
  linarith only [h, hB (ψ y)]

omit [Fintype W] [DecidableEq W] in
include h₁ h₂ in
/-- **Gaussian domination through an embedding.** Let `a, b ≥ 0`, `|s| ≤ 1`, and `k` an
involution. Embed the graph with links `E` in a graph with links `D` in which every link joins the
two halves of a link reflection, such that the links in `A ⊆ E` keep their ends. If
`score ψ 0 ≤ B ‖ψ‖²` for all `ψ`, then `score ψ f ≤ (B + 2a (|E| + |D| - 2|A|)) ‖ψ‖²` for all `ψ`
and all fields `f`. -/
theorem score_bound_of_extension [Finite W] [Nonempty S] (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs : ∀ g, |s g| ≤ 1) (hk : Function.Involutive k)
    (href : ∀ e, ∃ (R : Equiv.Perm W) (ρ : Equiv.Perm D) (H : W → Prop),
      IsLinkReflection u v R ρ H ∧ ¬ (H (u e) ↔ H (v e)))
    {B : ℝ} (hB : ∀ ψ, score src dst s k a b ψ 0 ≤ B * ∑ x, ψ x ^ 2)
    (ψ : (V → S) → ℝ) (f : E → ℝ) :
    score src dst s k a b ψ f ≤
      (B + 2 * a * (Fintype.card E + (Fintype.card D : ℝ) - 2 * A.card)) * ∑ x, ψ x ^ 2 := by
  classical
  let _ := Fintype.ofFinite W
  let φ (x : W → S) := ψ (x ∘ J)
  let g (d : D) := if d ∈ A.map K then Function.extend K f 0 d else 0
  have hg (e) (he : e ∈ A) : g (K e) = f e := by
    unfold g
    rw [ite_eq_left (mem_map.mpr ⟨e, he, rfl⟩), K.injective.extend_apply]
  have hφ (x y) : φ (glue J (x, y)) = ψ x :=
    congrArg ψ (funext fun i ↦ glue_apply_image J (x, y) i)
  have he (i) (hi : i ∉ (univ.map J)) (x : W → S) :
      φ (Function.update x i (k (x i))) = φ x := by
    apply congrArg ψ
    funext j
    exact Function.update_of_ne (show J j ≠ i from
      fun h ↦ hi (mem_map.mpr ⟨j, mem_univ _, h⟩)) _ _
  let M : ℝ := Fintype.card Y
  have hn : ∑ x, φ x ^ 2 = M * ∑ x, ψ x ^ 2 := by
    rw [← (glue J).sum_comp, Fintype.sum_prod_type_right]
    simp only [hφ, sum_const, card_univ, nsmul_eq_mul, M]
  have hc : action u v s k a b φ g (univ.map J) (A.map K) =
      M * action src dst s k a b ψ f univ A := by
    rw [action_glue J K A h₁ h₂ φ f g hg]
    simp only [hφ, sum_const, card_univ, nsmul_eq_mul, M]
  have hm : 0 < M := Nat.cast_pos.mpr Fintype.card_pos
  have hu := action_le (src := u) (dst := v) (b := b) ha hs φ g
    (univ.map J) (A.map K) he (fun e h ↦ ite_eq_right h)
  rw [hn, hc, card_map] at hu
  obtain ⟨χ, hχ, h⟩ := score_le_zero_field href s k ha b φ g
  have hl := extension_lower J K A h₁ h₂ ha hb hs hk hB χ
  rw [hχ, hn] at hl
  have hi : action u v s k a b χ 0 univ univ ≤ action u v s k a b φ g univ univ := by
    rw [full_action hk, full_action hk, hχ]
    exact sub_le_sub_left h _
  have hx := action_ge (src := src) (dst := dst) (s := s) (k := k) ha hb ψ f univ A
  rw [full_action hk] at hx
  apply (mul_le_mul_iff_right₀ hm).mp
  linarith only [hl.trans (hi.trans hu), mul_le_mul_of_nonneg_left hx hm.le]

end LGT.Winding
