/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# The Schwarz inequality of a reflection for a product over cells

Let `F f = Σ_g ∏_b φ b (f b) g` be a sum over the configurations `g : I → Y` of finitely many
variables, with a factor `φ b (f b) ≥ 0` for every *cell* `b`, which depends on the variables in
the closed cell `supp b` and on a symbol `f b`. A reflection acts on the cells, and exchanges those
on the right with those on the left; it acts on the variables, and the variables that belong to a
cell on the right and to one on the left are fixed. The factors are invariant.

`LGT.ReflectedProduct.sq_le`: **then `F f ^ 2 ≤ F f₊ · F f₋`**, where `f₊` and `f₋` are the
reflection symmetric patterns that agree with `f` on the right and on the left. This is the
hypothesis of the chessboard estimate (`ReflectionMaximum.chessboard_torus`).

*Proof.* Given the variables that are fixed, the sum is a product of a sum over the variables on
the right and one over those on the left. The reflection exchanges the two. No factor has to be of
positive type, since the planes of the reflection contain the variables that couple the two sides.

The file mentions no gauge theory; it belongs in QICLean.
-/

open Finset Function

noncomputable section

namespace LGT.ReflectedProduct

variable {I Y : Type*} [Fintype I] [DecidableEq I] [Fintype Y] [DecidableEq Y]

open scoped Classical in
/-- The values of `h` on `S` and those of `g` elsewhere. -/
def mix (S : Set I) (h g : I → Y) (i : I) : Y := if i ∈ S then h i else g i

/-- The sum over the variables in `S`, with a multiplicity. -/
def sumOver (S : Set I) (f : (I → Y) → ℝ) (g : I → Y) : ℝ := ∑ h, f (mix S h g)

theorem sum_sumOver (S : Set I) (f : (I → Y) → ℝ) :
    ∑ g, sumOver S f g = Fintype.card (I → Y) * ∑ g, f g := by
  classical
  have h : Involutive fun q : (I → Y) × (I → Y) ↦ (mix S q.2 q.1, mix S q.1 q.2) := fun q ↦ by
    refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_) <;> by_cases hi : i ∈ S <;>
      simp [mix, hi]
  simp only [sumOver]
  rw [← Fintype.sum_prod_type' fun g h ↦ f (mix S h g),
    show ∑ q : (I → Y) × (I → Y), f (mix S q.2 q.1) = ∑ q : (I → Y) × (I → Y), f q.1 from
      Equiv.sum_comp h.toPerm fun q ↦ f q.1, Fintype.sum_prod_type]
  simp [mul_sum]

theorem sumOver_mul {S : Set I} {f f' : (I → Y) → ℝ}
    (h : ∀ g g', (∀ i ∉ S, g i = g' i) → f g = f g') (g : I → Y) :
    sumOver S (fun g ↦ f g * f' g) g = f g * sumOver S f' g := by
  rw [sumOver, sumOver, mul_sum]
  exact sum_congr rfl fun k _ ↦ by rw [h (mix S k g) g fun i hi ↦ by simp [mix, hi]]

/-- **The sum as a sum over the fixed variables**, of the product of the two sums. -/
theorem card_sq_mul_sum {R L : Set I} {U V : (I → Y) → ℝ}
    (hU : ∀ g g', (∀ i ∉ L, g i = g' i) → U g = U g')
    (hV : ∀ g g', (∀ i ∉ R, g i = g' i) → V g = V g') :
    (Fintype.card (I → Y) : ℝ) ^ 2 * ∑ g, U g * V g = ∑ g, sumOver R U g * sumOver L V g := by
  have h1 : ∀ g, sumOver R (fun g ↦ U g * V g) g = V g * sumOver R U g := fun g ↦ by
    simp only [mul_comm (U _)]
    exact sumOver_mul hV g
  have h2 : ∀ g g', (∀ i ∉ L, g i = g' i) → sumOver R U g = sumOver R U g' := fun g g' h ↦
    sum_congr rfl fun k _ ↦ hU _ _ fun i hi ↦ by
      unfold mix
      split_ifs
      exacts [rfl, h i hi]
  have h3 : ∀ g, sumOver L (fun g ↦ V g * sumOver R U g) g = sumOver R U g * sumOver L V g :=
    fun g ↦ by
      simp only [mul_comm (V _)]
      exact sumOver_mul h2 g
  rw [sq, mul_assoc, ← sum_sumOver R, sum_congr rfl fun g _ ↦ h1 g, ← sum_sumOver L,
    sum_congr rfl fun g _ ↦ h3 g]

/-- **The Schwarz inequality of a reflection.** -/
theorem sq_sum_le {R L : Set I} (Θ : Equiv.Perm (I → Y))
    (hΘ : ∀ h g, ∀ i ∉ L, Θ (mix L h g) i = mix R (Θ h) g i)
    (hΘ' : ∀ h g, ∀ i ∉ R, Θ (mix R h g) i = mix L (Θ h) g i) {U V : (I → Y) → ℝ}
    (hU : ∀ g g', (∀ i ∉ L, g i = g' i) → U g = U g')
    (hV : ∀ g g', (∀ i ∉ R, g i = g' i) → V g = V g')
    (hΘU : ∀ g g', (∀ i ∉ R, g i = g' i) → U (Θ g) = U (Θ g'))
    (hΘV : ∀ g g', (∀ i ∉ L, g i = g' i) → V (Θ g) = V (Θ g')) :
    (∑ g, U g * V g) ^ 2 ≤ (∑ g, U g * U (Θ g)) * ∑ g, V (Θ g) * V g := by
  rcases isEmpty_or_nonempty (I → Y) with h0 | h0
  · simp
  have hc : (0 : ℝ) < Fintype.card (I → Y) := Nat.cast_pos.2 Fintype.card_pos
  have h1 : ∀ g, sumOver L (fun g ↦ U (Θ g)) g = sumOver R U g := fun g ↦ by
    rw [sumOver, sumOver, ← Equiv.sum_comp Θ fun h ↦ U (mix R h g)]
    exact sum_congr rfl fun h _ ↦ hU _ _ fun i hi ↦ hΘ h g i hi
  have h2 : ∀ g, sumOver R (fun g ↦ V (Θ g)) g = sumOver L V g := fun g ↦ by
    rw [sumOver, sumOver, ← Equiv.sum_comp Θ fun h ↦ V (mix L h g)]
    exact sum_congr rfl fun h _ ↦ hV _ _ fun i hi ↦ hΘ' h g i hi
  have e1 := card_sq_mul_sum hU hV
  have e2 := card_sq_mul_sum hU hΘU
  have e3 := card_sq_mul_sum hΘV hV
  simp only [h1] at e2
  simp only [h2] at e3
  have h3 := sum_mul_sq_le_sq_mul_sq univ (sumOver R U) (sumOver L V)
  simp only [sq (sumOver _ _ _), ← e2, ← e3, ← e1] at h3
  refine le_of_mul_le_mul_left ?_ (by positivity : 0 < ((Fintype.card (I → Y) : ℝ) ^ 2) ^ 2)
  calc _ = ((Fintype.card (I → Y) : ℝ) ^ 2 * ∑ g, U g * V g) ^ 2 := by ring
    _ ≤ _ := h3
    _ = _ := by ring

variable {B W : Type*} [Fintype B] (φ : B → W → (I → Y) → ℝ)

/-- The sum over the configurations for a pattern of symbols. -/
def total (f : B → W) : ℝ := ∑ g, ∏ b, φ b (f b) g

open scoped Classical in
/-- **The Schwarz inequality for a product over cells.** `ρ` is the reflection of the cells, and
`(Θ g) i = τ i (g (θ i))` that of the configurations. -/
theorem sq_le (right : B → Prop) (supp : B → Set I) (ρ : Equiv.Perm B) (θ : I → I)
    (τ : I → Y → Y) (hφ : ∀ b v g g', (∀ i ∈ supp b, g i = g' i) → φ b v g = φ b v g')
    (hρ : ∀ b, right (ρ b) ↔ ¬ right b) (hρ2 : ∀ b, ρ (ρ b) = b) (hθ : ∀ i, θ (θ i) = i)
    (hτ : ∀ i y, τ i (τ (θ i) y) = y)
    (hinv : ∀ b v g, φ (ρ b) v (fun i ↦ τ i (g (θ i))) = φ b v g)
    (hsupp : ∀ b i, i ∈ supp b → θ i ∈ supp (ρ b))
    (hplane : ∀ i b b', i ∈ supp b → i ∈ supp b' → right b → ¬ right b' →
      θ i = i ∧ ∀ y, τ i y = y) (f : B → W) :
    total φ f ^ 2 ≤ total φ (fun b ↦ if right b then f b else f (ρ b)) *
      total φ fun b ↦ if right b then f (ρ b) else f b := by
  set Θ : Equiv.Perm (I → Y) := Involutive.toPerm (fun g i ↦ τ i (g (θ i))) fun g ↦
    funext fun i ↦ by simp only [hτ, hθ] with hΘ
  have hΘa : ∀ g i, Θ g i = τ i (g (θ i)) := fun _ _ ↦ rfl
  set L : Set I := {i | ∀ b, right b → i ∉ supp b} with hL
  set R : Set I := {i | ∀ b, ¬ right b → i ∉ supp b} with hR
  have hsupp' : ∀ b i, θ i ∈ supp b → i ∈ supp (ρ b) := fun b i h ↦ by
    have := hsupp b _ h
    rwa [hθ] at this
  have hθR : ∀ i ∈ R, θ i ∈ L := fun i hi b hb h ↦
    hi (ρ b) (by rw [hρ, not_not]; exact hb) (hsupp' b i h)
  have hθL : ∀ i ∈ L, θ i ∈ R := fun i hi b hb h ↦ hi (ρ b) ((hρ b).2 hb) (hsupp' b i h)
  -- the fixed variables
  have hP : ∀ i, i ∉ L → i ∉ R → θ i = i ∧ ∀ y, τ i y = y := fun i h1 h2 ↦ by
    simp only [hL, hR, Set.mem_ofPred_eq, not_forall, not_not] at h1 h2
    obtain ⟨b, hb, h3⟩ := h1
    obtain ⟨b', hb', h4⟩ := h2
    exact hplane i b b' h3 h4 hb hb'
  have hmix : ∀ S S' : Set I, (∀ i ∈ S', θ i ∈ S) → (∀ i ∉ S, i ∉ S' → θ i = i ∧ ∀ y, τ i y = y) →
      ∀ h g, ∀ i ∉ S, Θ (mix S h g) i = mix S' (Θ h) g i := fun S S' h1 h2 h g i hi ↦ by
    rw [hΘa]
    by_cases h3 : i ∈ S'
    · simp only [mix, h3, h1 i h3, ite_true, hΘa]
    · obtain ⟨h4, h5⟩ := h2 i hi h3
      simp only [mix, h3, h4, hi, ite_false, h5]
  -- the two halves of the product
  set U : (B → W) → (I → Y) → ℝ := fun f g ↦ ∏ b with right b, φ b (f b) g with hU
  set V : (B → W) → (I → Y) → ℝ := fun f g ↦ ∏ b with ¬ right b, φ b (f b) g with hV
  have hUL : ∀ f g g', (∀ i ∉ L, g i = g' i) → U f g = U f g' := fun f g g' h ↦
    prod_congr rfl fun b hb ↦ hφ b _ _ _ fun i hi ↦ h i fun h1 ↦ h1 b (mem_filter.1 hb).2 hi
  have hVR : ∀ f g g', (∀ i ∉ R, g i = g' i) → V f g = V f g' := fun f g g' h ↦
    prod_congr rfl fun b hb ↦ hφ b _ _ _ fun i hi ↦ h i fun h1 ↦ h1 b (mem_filter.1 hb).2 hi
  have hinv' : ∀ b v g, φ b v (Θ g) = φ (ρ b) v g := fun b v g ↦ by
    have h1 := hinv (ρ b) v g
    rwa [hρ2] at h1
  have hUV : ∀ f g, U f (Θ g) = V (fun b ↦ f (ρ b)) g := fun f g ↦ by
    simp only [hU, hV, hinv']
    refine prod_bij' (fun b _ ↦ ρ b) (fun b _ ↦ ρ b) (fun b hb ↦ ?_) (fun b hb ↦ ?_)
      (fun b _ ↦ hρ2 b) (fun b _ ↦ hρ2 b) fun b _ ↦ by rw [hρ2]
    · simpa [hρ] using hb
    · simpa [hρ] using hb
  have hVU : ∀ f g, V f (Θ g) = U (fun b ↦ f (ρ b)) g := fun f g ↦ by
    simp only [hU, hV, hinv']
    refine prod_bij' (fun b _ ↦ ρ b) (fun b _ ↦ ρ b) (fun b hb ↦ ?_) (fun b hb ↦ ?_)
      (fun b _ ↦ hρ2 b) (fun b _ ↦ hρ2 b) fun b _ ↦ by rw [hρ2]
    · simpa [hρ] using hb
    · simpa [hρ] using hb
  have htotal : ∀ f, total φ f = ∑ g, U f g * V f g := fun f ↦
    sum_congr rfl fun g _ ↦ (prod_filter_mul_prod_filter_not univ right _).symm
  have key := sq_sum_le Θ (hmix L R hθR hP) (hmix R L hθL fun i h1 h2 ↦ hP i h2 h1)
    (hUL f) (hVR f) (fun g g' h ↦ by rw [hUV, hUV]; exact hVR _ g g' h)
      fun g g' h ↦ by rw [hVU, hVU]; exact hUL _ g g' h
  rw [← htotal] at key
  refine key.trans_eq (congrArg₂ (· * ·) ?_ ?_)
  · rw [htotal]
    refine sum_congr rfl fun g _ ↦ ?_
    rw [hUV]
    congr 1
    · exact prod_congr rfl fun b hb ↦ by simp only [(mem_filter.1 hb).2, ite_true]
    · exact prod_congr rfl fun b hb ↦ by simp only [(mem_filter.1 hb).2, ite_false]
  · rw [htotal]
    refine sum_congr rfl fun g _ ↦ ?_
    rw [hVU]
    congr 1
    · exact prod_congr rfl fun b hb ↦ by simp only [(mem_filter.1 hb).2, ite_true]
    · exact prod_congr rfl fun b hb ↦ by simp only [(mem_filter.1 hb).2, ite_false]

end LGT.ReflectedProduct

end
