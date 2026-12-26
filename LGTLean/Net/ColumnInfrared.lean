/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.PhaseInfraredBound

/-!
# An infrared bound for finite alphabets with a linear observable

On a finite graph let every vertex carry a letter of a finite alphabet, with a weight `w ≥ 0` for
each letter and a kernel `K(x, y) = Σ_u κ(x, u) κ(y, u) ≥ 0` for each link. Let `φ` be a real
function of the letters. The kernel is **linear for `φ`** (`LGT.IsLinearKernel`) if there is a
function `ζ` of the intermediate letters with mean `φ(x) + φ(y)` between `x` and `y` and with a
variance of at most `Λ`.

**The infrared bound** (`LGT.IsLinearKernel.infrared_bound`): if every link is cut by one of
finitely many reflections, then for every function `f` of the links

`Σ_g W(g) (Σ_{(x, y)} f_{xy} (φ(g_x) - φ(g_y)))² ≤ Λ Σ f² Σ_g W(g)`.

For the Ising model in space and time a letter is the configuration of a column in time, with the
couplings in time in the weight `w`, and `φ` is the sum of the spins of the column.

*Proof.* As in `LGTLean/Net/PhaseReflection.lean` and `LGTLean/Net/PhaseInfraredBound.lean`, with a
linear function in the place of a phase: for a reflection the square with
`Σ_e δ_e (2 φ(g_{t_e}) - ζ(u_e))` on the cut links is positive before the sum over `u`.

This file mentions no gauge theory; it belongs in QICLean.
-/

open Finset
open scoped ComplexConjugate

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT

/-! ### Sums of independent variables -/

section Independent

variable {ι U : Type*} [Fintype ι] [DecidableEq ι] [Fintype U] {p : ι → U → ℝ} {k m v δ : ι → ℝ}
  {ζ : ι → U → ℝ}

theorem sum_prod_eq (hk : ∀ i, ∑ u, p i u = k i) : ∑ u : ι → U, ∏ i, p i (u i) = ∏ i, k i := by
  classical
  have h1 := (prod_univ_sum (fun _ : ι ↦ (univ : Finset U)) p).symm
  rw [Fintype.piFinset_univ] at h1
  rw [h1]
  exact prod_congr rfl fun i _ ↦ hk i

theorem sum_prod_mul_one (hk : ∀ i, ∑ u, p i u = k i)
    (hm : ∀ i, ∑ u, p i u * ζ i u = m i * k i) (j : ι) :
    ∑ u : ι → U, (∏ i, p i (u i)) * ζ j (u j) = m j * ∏ i, k i := by
  have h1 : ∀ u : ι → U, (∏ i, p i (u i)) * ζ j (u j) =
      ∏ i, p i (u i) * if i = j then ζ j (u i) else 1 := fun u ↦ by
    rw [prod_mul_distrib, prod_ite_eq' univ j fun i ↦ ζ j (u i), ite_eq_left (mem_univ j)]
  rw [sum_congr rfl fun u _ ↦ h1 u,
    sum_prod_eq (p := fun i u ↦ p i u * if i = j then ζ j u else 1)
      (k := fun i ↦ (if i = j then m j else 1) * k i)]
  · rw [prod_mul_distrib, prod_ite_eq' univ j, ite_eq_left (mem_univ j)]
  · intro i
    by_cases h : i = j
    · subst h
      simpa using hm i
    · simpa [h] using hk i

theorem sum_prod_mul_two (hk : ∀ i, ∑ u, p i u = k i)
    (hm : ∀ i, ∑ u, p i u * ζ i u = m i * k i) {j j' : ι} (hjj : j ≠ j') :
    ∑ u : ι → U, (∏ i, p i (u i)) * (ζ j (u j) * ζ j' (u j')) = m j * m j' * ∏ i, k i := by
  have h1 : ∀ u : ι → U, (∏ i, p i (u i)) * (ζ j (u j) * ζ j' (u j')) =
      ∏ i, p i (u i) * ((if i = j then ζ j (u i) else 1) * if i = j' then ζ j' (u i) else 1) :=
    fun u ↦ by
      rw [prod_mul_distrib, prod_mul_distrib, prod_ite_eq' univ j fun i ↦ ζ j (u i),
        prod_ite_eq' univ j' fun i ↦ ζ j' (u i), ite_eq_left (mem_univ j),
        ite_eq_left (mem_univ j')]
  rw [sum_congr rfl fun u _ ↦ h1 u,
    sum_prod_eq (p := fun i u ↦ p i u * ((if i = j then ζ j u else 1) *
        if i = j' then ζ j' u else 1))
      (k := fun i ↦ ((if i = j then m j else 1) * if i = j' then m j' else 1) * k i)]
  · rw [prod_mul_distrib, prod_mul_distrib, prod_ite_eq' univ j, prod_ite_eq' univ j',
      ite_eq_left (mem_univ j), ite_eq_left (mem_univ j')]
  · intro i
    by_cases h : i = j
    · subst h
      simpa [hjj] using hm i
    · by_cases h' : i = j'
      · subst h'
        simpa [h] using hm i
      · simpa [h, h'] using hk i

/-- The mean of a sum of independent variables. -/
theorem sum_prod_mul_linear (hk : ∀ i, ∑ u, p i u = k i)
    (hm : ∀ i, ∑ u, p i u * ζ i u = m i * k i) :
    ∑ u : ι → U, (∏ i, p i (u i)) * ∑ i, δ i * ζ i (u i) = (∑ i, δ i * m i) * ∏ i, k i := by
  simp only [mul_sum]
  rw [sum_comm, sum_mul]
  refine sum_congr rfl fun j _ ↦ ?_
  have h1 : ∀ u : ι → U, (∏ i, p i (u i)) * (δ j * ζ j (u j)) =
      δ j * ((∏ i, p i (u i)) * ζ j (u j)) := fun u ↦ by ring
  rw [sum_congr rfl fun u _ ↦ h1 u, ← mul_sum, sum_prod_mul_one hk hm]
  ring

/-- The second moment of a sum of independent variables. -/
theorem sum_prod_mul_sq (hk : ∀ i, ∑ u, p i u = k i)
    (hm : ∀ i, ∑ u, p i u * ζ i u = m i * k i)
    (hv : ∀ i, ∑ u, p i u * ζ i u ^ 2 = (m i ^ 2 + v i) * k i) :
    ∑ u : ι → U, (∏ i, p i (u i)) * (∑ i, δ i * ζ i (u i)) ^ 2 =
      ((∑ i, δ i * m i) ^ 2 + ∑ i, δ i ^ 2 * v i) * ∏ i, k i := by
  have hsq : ∀ j, ∑ u : ι → U, (∏ i, p i (u i)) * (ζ j (u j) * ζ j (u j)) =
      (m j ^ 2 + v j) * ∏ i, k i := fun j ↦ by
    classical
    have h1 : ∀ u : ι → U, (∏ i, p i (u i)) * (ζ j (u j) * ζ j (u j)) =
        ∏ i, p i (u i) * if i = j then ζ j (u i) * ζ j (u i) else 1 := fun u ↦ by
      rw [prod_mul_distrib, prod_ite_eq' univ j fun i ↦ ζ j (u i) * ζ j (u i),
        ite_eq_left (mem_univ j)]
    rw [sum_congr rfl fun u _ ↦ h1 u,
      sum_prod_eq (p := fun i u ↦ p i u * if i = j then ζ j u * ζ j u else 1)
        (k := fun i ↦ (if i = j then m j ^ 2 + v j else 1) * k i)]
    · rw [prod_mul_distrib, prod_ite_eq' univ j, ite_eq_left (mem_univ j)]
    · intro i
      by_cases h : i = j
      · subst h
        simpa [sq] using hv i
      · simpa [h] using hk i
  have h2 : ∀ u : ι → U, (∏ i, p i (u i)) * (∑ i, δ i * ζ i (u i)) ^ 2 =
      ∑ j, ∑ j', δ j * δ j' * ((∏ i, p i (u i)) * (ζ j (u j) * ζ j' (u j'))) := fun u ↦ by
    rw [sq, sum_mul_sum, mul_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [mul_sum]
    exact sum_congr rfl fun j' _ ↦ by ring
  rw [sum_congr rfl fun u _ ↦ h2 u, sum_comm]
  have h3 : ∀ j, ∑ u : ι → U, ∑ j', δ j * δ j' * ((∏ i, p i (u i)) * (ζ j (u j) * ζ j' (u j'))) =
      (∑ j', δ j * δ j' * (m j * m j') + δ j ^ 2 * v j) * ∏ i, k i := fun j ↦ by
    rw [sum_comm]
    have h4 : ∀ j', ∑ u : ι → U, δ j * δ j' * ((∏ i, p i (u i)) * (ζ j (u j) * ζ j' (u j'))) =
        (δ j * δ j' * (m j * m j') + if j = j' then δ j ^ 2 * v j else 0) * ∏ i, k i :=
      fun j' ↦ by
        rw [← mul_sum]
        by_cases h : j = j'
        · subst h
          rw [hsq, ite_eq_left rfl]
          ring
        · rw [sum_prod_mul_two hk hm h, ite_eq_right h]
          ring
    rw [sum_congr rfl fun j' _ ↦ h4 j', ← sum_mul, sum_add_distrib, sum_ite_eq,
      ite_eq_left (mem_univ j)]
  have h5 : ∑ j, ∑ j', δ j * δ j' * (m j * m j') = (∑ j, δ j * m j) ^ 2 := by
    rw [sq, sum_mul_sum]
    exact sum_congr rfl fun j _ ↦ sum_congr rfl fun j' _ ↦ by ring
  rw [sum_congr rfl fun j _ ↦ h3 j, ← sum_mul, sum_add_distrib, h5]

end Independent

/-! ### The kernel -/

/-- **A kernel that is linear for `φ`.** -/
structure IsLinearKernel {S U : Type*} [Fintype U] (K : S → S → ℝ) (κ : S → U → ℝ) (φ : S → ℝ)
    (ζ : U → ℝ) (Λ : ℝ) : Prop where
  nonneg : ∀ x y, 0 ≤ K x y
  factor : ∀ x y, ∑ u, κ x u * κ y u = K x y
  mean : ∀ x y, ∑ u, κ x u * κ y u * ζ u = (φ x + φ y) * K x y
  second : ∀ x y, ∃ v, v ≤ Λ ∧ ∑ u, κ x u * κ y u * ζ u ^ 2 = ((φ x + φ y) ^ 2 + v) * K x y

namespace IsLinearKernel

variable {S U V E : Type*} [Fintype S] [Fintype U] [Fintype V] [DecidableEq V] [Fintype E]
  {K : S → S → ℝ} {κ : S → U → ℝ} {φ : S → ℝ} {ζ : U → ℝ} {Λ : ℝ}
  (hK : IsLinearKernel K κ φ ζ Λ) {w : S → ℝ}

/-- The weight of a configuration. -/
def weight (K : S → S → ℝ) (w : S → ℝ) (src dst : E → V) (g : V → S) : ℝ :=
  (∏ x, w (g x)) * ∏ e, K (g (src e)) (g (dst e))

include hK

theorem symm (x y : S) : K x y = K y x := by
  rw [← hK.factor, ← hK.factor]
  exact sum_congr rfl fun u _ ↦ mul_comm _ _

theorem weight_nonneg (hw : ∀ x, 0 ≤ w x) (src dst : E → V) (g : V → S) :
    0 ≤ weight K w src dst g :=
  mul_nonneg (prod_nonneg fun _ _ ↦ hw _) (prod_nonneg fun _ _ ↦ hK.nonneg _ _)

variable {src dst : E → V} {R : Equiv.Perm V} {ρ : Equiv.Perm E} {H : V → Prop}

omit hK in
open scoped Classical in
/-- The part of the weight in one half. -/
def half (K : S → S → ℝ) (w : S → ℝ) (src dst : E → V) (H : V → Prop) (g : V → S) : ℝ :=
  (∏ x, if H x then w (g x) else 1) *
    ∏ e, if H (src e) ∧ H (dst e) then K (g (src e)) (g (dst e)) else 1

open scoped Classical in
/-- The weight as a product of the two halves and the cut links. -/
theorem weight_eq (hR : IsLinkReflection src dst R ρ H) (g : V → S) :
    weight K w src dst g = half K w src dst H g * half K w src dst H (g ∘ R) *
      ∏ e : {e // ¬ (H (src e) ↔ H (dst e))},
        K (g (cutEnd src dst H e)) (g (R (cutEnd src dst H e))) := by
  have h1 : (∏ x, if H x then w ((g ∘ R) x) else 1) = ∏ x, if ¬ H x then w (g x) else 1 := by
    rw [← Equiv.prod_comp R fun x ↦ if ¬ H x then w (g x) else 1]
    refine prod_congr rfl fun x _ ↦ ?_
    simp only [hR.exchange, not_not, Function.comp_apply]
  have h2 : (∏ e, if H (src e) ∧ H (dst e) then K ((g ∘ R) (src e)) ((g ∘ R) (dst e)) else 1) =
      ∏ e, if ¬ H (src e) ∧ ¬ H (dst e) then K (g (src e)) (g (dst e)) else 1 := by
    rw [← Equiv.prod_comp ρ fun e ↦ if ¬ H (src e) ∧ ¬ H (dst e) then
      K (g (src e)) (g (dst e)) else 1]
    refine prod_congr rfl fun e _ ↦ ?_
    rcases hR.link e with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp only [h1, h2, hR.exchange, not_not, Function.comp_apply]
    · simp only [h1, h2, hR.exchange, not_not, Function.comp_apply, hK.symm (g (R (dst e))),
        and_comm (a := H (dst e))]
  have h3 : ∏ e : {e // ¬ (H (src e) ↔ H (dst e))},
      K (g (cutEnd src dst H e)) (g (R (cutEnd src dst H e))) =
        ∏ e, if ¬ (H (src e) ↔ H (dst e)) then K (g (src e)) (g (dst e)) else 1 := by
    rw [← prod_filter, prod_subtype (univ.filter fun e ↦ ¬ (H (src e) ↔ H (dst e)))
      (p := fun e ↦ ¬ (H (src e) ↔ H (dst e))) (by simp)]
    refine prod_congr rfl fun e _ ↦ ?_
    rcases hR.cut_ends e.property with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · rw [← h4, ← h3]
    · rw [← h4, ← h3, hK.symm]
  have h4 : ∏ x, w (g x) = (∏ x, if H x then w (g x) else 1) *
      ∏ x, if ¬ H x then w (g x) else 1 := by
    rw [← prod_mul_distrib]
    exact prod_congr rfl fun x _ ↦ by by_cases h : H x <;> simp [h]
  have h5 : ∏ e, K (g (src e)) (g (dst e)) =
      (∏ e, if H (src e) ∧ H (dst e) then K (g (src e)) (g (dst e)) else 1) *
        (∏ e, if ¬ H (src e) ∧ ¬ H (dst e) then K (g (src e)) (g (dst e)) else 1) *
          ∏ e, if ¬ (H (src e) ↔ H (dst e)) then K (g (src e)) (g (dst e)) else 1 := by
    rw [← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_congr rfl fun e _ ↦ ?_
    by_cases hs : H (src e) <;> by_cases hd : H (dst e) <;> simp [hs, hd]
  rw [half, half, h1, h2, h3, weight, h4, h5]
  ring

omit hK in
/-- **Two halves that are images of each other.** -/
theorem sum_mul_comp_nonneg (hex : ∀ x, H (R x) ↔ ¬ H x)
    {Φ : (V → S) → ℝ} (hΦ : ∀ g g', (∀ x, H x → g x = g' x) → Φ g = Φ g') :
    0 ≤ ∑ g, Φ g * Φ (g ∘ R) := by
  classical
  rcases isEmpty_or_nonempty S with hS | hS
  · rcases isEmpty_or_nonempty V with hV | hV
    · refine sum_nonneg fun g _ ↦ ?_
      rw [show g ∘ R = g from Subsingleton.elim _ _]
      exact mul_self_nonneg _
    · rw [Fintype.sum_empty]
  obtain ⟨g₀⟩ : Nonempty (V → S) := inferInstance
  set e := Equiv.piEquivPiSubtypeProd H (fun _ : V ↦ S) with he
  set Φ₁ : ({x // H x} → S) → ℝ := fun a ↦ Φ (e.symm (a, fun x ↦ g₀ x)) with hΦ₁
  set Φ₂ : ({x // ¬ H x} → S) → ℝ := fun b ↦ Φ (e.symm (fun x ↦ g₀ x, b) ∘ R) with hΦ₂
  have hes : ∀ a b x, e.symm (a, b) x = if h : H x then a ⟨x, h⟩ else b ⟨x, h⟩ := fun a b x ↦ rfl
  have h1 : ∀ p, Φ (e.symm p) = Φ₁ p.1 := fun p ↦ hΦ _ _ fun x hx ↦ by
    change e.symm (p.1, p.2) x = e.symm (p.1, _) x
    rw [hes, hes, dite_eq_left hx, dite_eq_left hx]
  have h2 : ∀ p, Φ (e.symm p ∘ R) = Φ₂ p.2 := fun p ↦ hΦ _ _ fun x hx ↦ by
    have h3 : ¬ H (R x) := fun h ↦ (hex x).1 h hx
    change e.symm (p.1, p.2) (R x) = e.symm (_, p.2) (R x)
    rw [hes, hes, dite_eq_right h3, dite_eq_right h3]
  have h3 : ∑ g, Φ g * Φ (g ∘ R) = (∑ a, Φ₁ a) * ∑ b, Φ₂ b := by
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type, sum_mul_sum]
    exact sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ by rw [h1, h2]
  have h4 : ∑ g, Φ g = Fintype.card ({x // ¬ H x} → S) * ∑ a, Φ₁ a := by
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    simp only [h1, sum_const, card_univ, nsmul_eq_mul]
    rw [mul_sum]
  have h5 : ∑ g, Φ (g ∘ R) = Fintype.card ({x // H x} → S) * ∑ b, Φ₂ b := by
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    simp only [h2, sum_const, card_univ, nsmul_eq_mul]
  have h6 : ∑ g : V → S, Φ (g ∘ R) = ∑ g, Φ g :=
    Equiv.sum_comp (R.symm.arrowCongr (Equiv.refl S)) Φ
  have hc1 : (0 : ℝ) < Fintype.card ({x // ¬ H x} → S) := Nat.cast_pos.2 Fintype.card_pos
  have hc2 : (0 : ℝ) < Fintype.card ({x // H x} → S) := Nat.cast_pos.2 Fintype.card_pos
  rw [h3]
  have h7 : 0 ≤ (Fintype.card ({x // ¬ H x} → S) * ∑ a, Φ₁ a) *
      (Fintype.card ({x // H x} → S) * ∑ b, Φ₂ b) := by
    rw [← h4, ← h5, h6]
    exact mul_self_nonneg _
  have h8 : 0 ≤ ((Fintype.card ({x // ¬ H x} → S) : ℝ) * Fintype.card ({x // H x} → S)) *
      ((∑ a, Φ₁ a) * ∑ b, Φ₂ b) := by linarith
  exact (mul_nonneg_iff_of_pos_left (mul_pos hc1 hc2)).1 h8

open scoped Classical in
/-- **Reflection positivity with the square completed on the cut links.** -/
theorem reflection_linear (hw : ∀ x, 0 ≤ w x) (hR : IsLinkReflection src dst R ρ H)
    {D : (V → S) → ℝ} (hD : ∀ g g', (∀ x, H x → g x = g' x) → D g = D g') (δ : E → ℝ) :
    -(Λ * (∑ e : {e // ¬ (H (src e) ↔ H (dst e))}, δ e ^ 2) * ∑ g, weight K w src dst g) ≤
      ∑ g, weight K w src dst g *
        ((D g + ∑ e : {e // ¬ (H (src e) ↔ H (dst e))}, δ e *
            (φ (g (cutEnd src dst H e)) - φ (g (R (cutEnd src dst H e))))) *
          (D (g ∘ R) - ∑ e : {e // ¬ (H (src e) ↔ H (dst e))}, δ e *
            (φ (g (cutEnd src dst H e)) - φ (g (R (cutEnd src dst H e)))))) := by
  set t : {e // ¬ (H (src e) ↔ H (dst e))} → V := fun e ↦ cutEnd src dst H e with ht
  set δ' : {e // ¬ (H (src e) ↔ H (dst e))} → ℝ := fun e ↦ δ e with hδ'
  have htH : ∀ e, H (t e) := fun e ↦ by
    rw [ht]
    dsimp only
    rw [cutEnd]
    split_ifs with hs
    · exact hs
    · by_contra hd
      exact e.property (by simp [hs, hd])
  -- the function before the sum over the variables of the cut links
  set Φ : ({e // ¬ (H (src e) ↔ H (dst e))} → U) → (V → S) → ℝ := fun u g ↦
    half K w src dst H g * (∏ e, κ (g (t e)) (u e)) *
      (D g + ∑ e, δ' e * (2 * φ (g (t e))) - ∑ e, δ' e * ζ (u e)) with hΦ
  have hΦH : ∀ u g g', (∀ x, H x → g x = g' x) → Φ u g = Φ u g' := fun u g g' h ↦ by
    have h1 : half K w src dst H g = half K w src dst H g' := by
      rw [half, half]
      congr 1
      · refine prod_congr rfl fun x _ ↦ ?_
        split_ifs with hx
        · rw [h x hx]
        · rfl
      · refine prod_congr rfl fun e _ ↦ ?_
        split_ifs with he
        · rw [h _ he.1, h _ he.2]
        · rfl
    have h2 : ∀ e, g (t e) = g' (t e) := fun e ↦ h _ (htH e)
    simp only [hΦ, h1, h2, hD g g' h]
  have hpos : 0 ≤ ∑ u, ∑ g, Φ u g * Φ u (g ∘ R) := sum_nonneg fun u _ ↦
    sum_mul_comp_nonneg hR.exchange (hΦH u)
  rw [sum_comm] at hpos
  -- the sum over the variables
  have hsum : ∀ g, ∑ u, Φ u g * Φ u (g ∘ R) ≤ weight K w src dst g *
      ((D g + ∑ e, δ' e * (φ (g (t e)) - φ (g (R (t e))))) *
        (D (g ∘ R) - ∑ e, δ' e * (φ (g (t e)) - φ (g (R (t e))))) + Λ * ∑ e, δ' e ^ 2) := fun g ↦ by
    choose v hvΛ hv using fun e ↦ hK.second (g (t e)) (g (R (t e)))
    set k : {e // ¬ (H (src e) ↔ H (dst e))} → ℝ := fun e ↦ K (g (t e)) (g (R (t e))) with hk
    set m : {e // ¬ (H (src e) ↔ H (dst e))} → ℝ := fun e ↦ φ (g (t e)) + φ (g (R (t e))) with hm
    have e0 := sum_prod_eq (p := fun e u ↦ κ (g (t e)) u * κ (g (R (t e))) u) (k := k)
      fun e ↦ hK.factor _ _
    have e1 := sum_prod_mul_linear (p := fun e u ↦ κ (g (t e)) u * κ (g (R (t e))) u) (k := k)
      (m := m) (ζ := fun _ ↦ ζ) (δ := δ') (fun e ↦ hK.factor _ _) fun e ↦ hK.mean _ _
    have e2 := sum_prod_mul_sq (p := fun e u ↦ κ (g (t e)) u * κ (g (R (t e))) u) (k := k)
      (m := m) (v := v) (ζ := fun _ ↦ ζ) (δ := δ') (fun e ↦ hK.factor _ _)
        (fun e ↦ hK.mean _ _) hv
    set a := half K w src dst H g * half K w src dst H (g ∘ R) with ha
    set A := D g + ∑ e, δ' e * (2 * φ (g (t e))) with hA
    set B := D (g ∘ R) + ∑ e, δ' e * (2 * φ (g (R (t e)))) with hB
    have h1 : ∀ u, Φ u g * Φ u (g ∘ R) = a * (A * B * ∏ e, κ (g (t e)) (u e) * κ (g (R (t e))) (u e)
        - (A + B) * ((∏ e, κ (g (t e)) (u e) * κ (g (R (t e))) (u e)) * ∑ e, δ' e * ζ (u e)) +
          (∏ e, κ (g (t e)) (u e) * κ (g (R (t e))) (u e)) * (∑ e, δ' e * ζ (u e)) ^ 2) :=
      fun u ↦ by
        simp only [hΦ, Function.comp_apply, ← hA, ← hB]
        rw [ha, prod_mul_distrib]
        ring
    rw [sum_congr rfl fun u _ ↦ h1 u, ← mul_sum, sum_add_distrib, sum_sub_distrib, ← mul_sum,
      ← mul_sum, e0, e1, e2, hK.weight_eq hR g]
    have h2 : ∑ e, δ' e * (φ (g (t e)) - φ (g (R (t e)))) =
        ∑ e, δ' e * (2 * φ (g (t e))) - ∑ e, δ' e * m e := by
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun e _ ↦ by rw [hm]; ring
    have h3 : ∑ e, δ' e * (φ (g (t e)) - φ (g (R (t e)))) =
        ∑ e, δ' e * m e - ∑ e, δ' e * (2 * φ (g (R (t e)))) := by
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun e _ ↦ by rw [hm]; ring
    have ha0 : 0 ≤ a := by
      have h4 : ∀ g, 0 ≤ half K w src dst H g := fun g ↦
        mul_nonneg (prod_nonneg fun x _ ↦ by split_ifs <;> [exact hw _; norm_num])
          (prod_nonneg fun e _ ↦ by split_ifs <;> [exact hK.nonneg _ _; norm_num])
      exact mul_nonneg (h4 _) (h4 _)
    have hk0 : 0 ≤ ∏ e, k e := prod_nonneg fun e _ ↦ hK.nonneg _ _
    have hv1 : ∑ e, δ' e ^ 2 * v e ≤ Λ * ∑ e, δ' e ^ 2 := by
      rw [mul_sum]
      exact sum_le_sum fun e _ ↦ by
        rw [mul_comm Λ]
        exact mul_le_mul_of_nonneg_left (hvΛ e) (sq_nonneg _)
    have h5 := mul_le_mul_of_nonneg_left hv1 (mul_nonneg ha0 hk0)
    have h6 : (D g + ∑ e, δ' e * (φ (g (t e)) - φ (g (R (t e))))) *
        (D (g ∘ R) - ∑ e, δ' e * (φ (g (t e)) - φ (g (R (t e))))) =
          (A - ∑ e, δ' e * m e) * (B - ∑ e, δ' e * m e) := by
      nth_rw 1 [h2]
      rw [h3, hA, hB]
      ring
    rw [h6]
    change a * (A * B * ∏ e, k e - _ + _) ≤ a * (∏ e, k e) * _
    linarith
  have h1 := hpos.trans (sum_le_sum fun g _ ↦ hsum g)
  rw [sum_congr rfl fun g _ ↦ mul_add _ _ _, sum_add_distrib, ← sum_mul] at h1
  change -(Λ * (∑ e, δ' e ^ 2) * _) ≤ ∑ g, weight K w src dst g *
    ((D g + ∑ e, δ' e * (φ (g (t e)) - φ (g (R (t e))))) *
      (D (g ∘ R) - ∑ e, δ' e * (φ (g (t e)) - φ (g (R (t e))))))
  linarith

omit hK in
theorem gradSum_eq_real (φ : S → ℝ) (src dst : E → V) (h : V → ℝ) (g : V → S) :
    gradSum (fun x ↦ (φ x : ℂ)) src dst h g =
      ((∑ e, (h (src e) - h (dst e)) * (φ (g (src e)) - φ (g (dst e))) : ℝ) : ℂ) := by
  rw [gradSum]
  push_cast
  rfl

/-- The weight is invariant under the reflection. -/
theorem weight_comp (hR : IsLinkReflection src dst R ρ H) (g : V → S) :
    weight K w src dst (g ∘ R) = weight K w src dst g := by
  rw [weight, weight]
  congr 1
  · exact Equiv.prod_comp R fun x ↦ w (g x)
  · rw [← Equiv.prod_comp ρ]
    refine prod_congr rfl fun e _ ↦ ?_
    rcases hR.link e with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2, Function.comp_apply, Function.comp_apply, hR.involutive, hR.involutive]
    · rw [h1, h2, Function.comp_apply, Function.comp_apply, hR.involutive, hR.involutive, hK.symm]

open scoped Classical in
/-- **One reflection.** -/
theorem sum_sq_gradSum_le (hw : ∀ x, 0 ≤ w x) (hR : IsLinkReflection src dst R ρ H) (h : V → ℝ) :
    2 * ∑ g, weight K w src dst g * ‖gradSum (fun x ↦ (φ x : ℂ)) src dst h g‖ ^ 2 ≤
      ∑ g, weight K w src dst g *
          ‖gradSum (fun x ↦ (φ x : ℂ)) src dst (foldFun R H h) g‖ ^ 2 +
        ∑ g, weight K w src dst g *
          ‖gradSum (fun x ↦ (φ x : ℂ)) src dst (foldFun R H (h ∘ R)) g‖ ^ 2 +
        2 * (Λ * ∑ e with ¬ (H (src e) ↔ H (dst e)), cutGrad src dst R H h e ^ 2) *
          ∑ g, weight K w src dst g := by
  set χ : S → ℂ := fun x ↦ (φ x : ℂ) with hχ
  set W := weight K w src dst with hW
  -- the real parts
  set P : (V → ℝ) → (V → S) → ℝ := fun h g ↦ ∑ e with H (src e) ∧ H (dst e),
    (h (src e) - h (dst e)) * (φ (g (src e)) - φ (g (dst e))) with hP
  have hPc : ∀ h g, gradHalf χ src dst H h g = (P h g : ℂ) := fun h g ↦ by
    rw [gradHalf, hP]
    push_cast
    rfl
  set C : (V → S) → ℝ := fun g ↦ ∑ e : {e // ¬ (H (src e) ↔ H (dst e))}, cutGrad src dst R H h e *
    (φ (g (cutEnd src dst H e)) - φ (g (R (cutEnd src dst H e)))) with hC
  have hsub : ∀ f : E → ℝ, ∑ e : {e // ¬ (H (src e) ↔ H (dst e))}, f e =
      ∑ e with ¬ (H (src e) ↔ H (dst e)), f e := fun f ↦
    (sum_subtype (univ.filter fun e ↦ ¬ (H (src e) ↔ H (dst e)))
      (p := fun e ↦ ¬ (H (src e) ↔ H (dst e))) (by simp) f).symm
  have hCc : ∀ g, gradCut χ src dst R H h g = (C g : ℂ) := fun g ↦ by
    rw [gradCut, hC]
    dsimp only
    rw [hsub fun e ↦ cutGrad src dst R H h e *
      (φ (g (cutEnd src dst H e)) - φ (g (R (cutEnd src dst H e))))]
    push_cast
    rfl
  have hRR : (h ∘ R) ∘ R = h := funext fun x ↦ congrArg h (hR.involutive x)
  have hgRR : ∀ g : V → S, (g ∘ R) ∘ R = g := fun g ↦ funext fun x ↦ congrArg g (hR.involutive x)
  set I : (V → ℝ) → (V → S) → ℝ := fun h g ↦ ‖gradSum χ src dst h g‖ ^ 2 with hI
  have hinv : ∀ f : (V → S) → ℝ, ∑ g, W g * f (g ∘ R) = ∑ g, W g * f g := fun f ↦ by
    have h1 := Equiv.sum_comp (R.symm.arrowCongr (Equiv.refl S)) fun g ↦ W g * f g
    rw [← h1]
    refine sum_congr rfl fun g _ ↦ ?_
    have h2 : (R.symm.arrowCongr (Equiv.refl S)) g = g ∘ R := rfl
    rw [h2, hW, hK.weight_comp hR]
  -- the identity at one configuration
  have hpoint : ∀ g, I (foldFun R H h) g + I (foldFun R H (h ∘ R)) g - 2 * I h g +
      (I (foldFun R H h) (g ∘ R) + I (foldFun R H (h ∘ R)) (g ∘ R) - 2 * I h (g ∘ R)) =
        4 * ((P h g - P (h ∘ R) g + C g) * (P h (g ∘ R) - P (h ∘ R) (g ∘ R) - C g)) := fun g ↦ by
    have h1 := sq_norm_identity (P h g : ℂ) (P h (g ∘ R)) (P (h ∘ R) g) (P (h ∘ R) (g ∘ R)) (C g)
    have e1 : gradSum χ src dst (foldFun R H h) g = (P h g : ℂ) + P h (g ∘ R) := by
      rw [hR.gradSum_foldFun, hPc, hPc]
    have e2 : gradSum χ src dst (foldFun R H (h ∘ R)) g =
        (P (h ∘ R) g : ℂ) + P (h ∘ R) (g ∘ R) := by rw [hR.gradSum_foldFun, hPc, hPc]
    have e3 : gradSum χ src dst h g = (P h g : ℂ) + P (h ∘ R) (g ∘ R) + C g := by
      rw [hR.gradSum_eq, hPc, hPc, hCc]
    have e4 : gradSum χ src dst (foldFun R H h) (g ∘ R) = (P h (g ∘ R) : ℂ) + P h g := by
      rw [hR.gradSum_foldFun, hPc, hPc, hgRR]
    have e5 : gradSum χ src dst (foldFun R H (h ∘ R)) (g ∘ R) =
        (P (h ∘ R) (g ∘ R) : ℂ) + P (h ∘ R) g := by rw [hR.gradSum_foldFun, hPc, hPc, hgRR]
    have e6 : gradSum χ src dst h (g ∘ R) = (P h (g ∘ R) : ℂ) + P (h ∘ R) g + -(C g : ℂ) := by
      rw [hR.gradSum_eq, hPc, hPc, hgRR, hR.gradCut_comp, hCc]
    simp only [hI]
    rw [e1, e2, e3, e4, e5, e6, h1]
    congr 1
    rw [← Complex.ofReal_sub, ← Complex.ofReal_add, ← Complex.ofReal_sub, ← Complex.ofReal_sub,
      Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]
  have h1 := hK.reflection_linear hw hR (D := fun g ↦ P h g - P (h ∘ R) g) (fun g g' hg ↦ by
    have h2 : ∀ h, P h g = P h g' := fun h ↦ sum_congr rfl fun e he ↦ by
      obtain ⟨h3, h4⟩ := (mem_filter.1 he).2
      rw [hg _ h3, hg _ h4]
    rw [h2, h2]) (cutGrad src dst R H h)
  rw [hsub fun e ↦ cutGrad src dst R H h e ^ 2] at h1
  have h2 : ∑ g, W g * (I (foldFun R H h) g + I (foldFun R H (h ∘ R)) g - 2 * I h g +
      (I (foldFun R H h) (g ∘ R) + I (foldFun R H (h ∘ R)) (g ∘ R) - 2 * I h (g ∘ R))) =
        2 * (∑ g, W g * I (foldFun R H h) g + ∑ g, W g * I (foldFun R H (h ∘ R)) g -
          2 * ∑ g, W g * I h g) := by
    have h3 : ∀ g, W g * (I (foldFun R H h) g + I (foldFun R H (h ∘ R)) g - 2 * I h g +
        (I (foldFun R H h) (g ∘ R) + I (foldFun R H (h ∘ R)) (g ∘ R) - 2 * I h (g ∘ R))) =
          W g * I (foldFun R H h) g + W g * I (foldFun R H (h ∘ R)) g - 2 * (W g * I h g) +
            (W g * I (foldFun R H h) (g ∘ R) + W g * I (foldFun R H (h ∘ R)) (g ∘ R) -
              2 * (W g * I h (g ∘ R))) := fun g ↦ by ring
    rw [sum_congr rfl fun g _ ↦ h3 g]
    simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum]
    rw [hinv (I (foldFun R H h)), hinv (I (foldFun R H (h ∘ R))), hinv (I h)]
    ring
  rw [sum_congr rfl fun g _ ↦ congrArg (W g * ·) (hpoint g)] at h2
  have h3 : ∑ g, W g * (4 * ((P h g - P (h ∘ R) g + C g) *
      (P h (g ∘ R) - P (h ∘ R) (g ∘ R) - C g))) = 4 * ∑ g, W g *
        ((P h g - P (h ∘ R) g + C g) * (P h (g ∘ R) - P (h ∘ R) (g ∘ R) - C g)) := by
    rw [mul_sum]
    exact sum_congr rfl fun g _ ↦ by ring
  have h4 : 4 * ∑ g, W g * ((P h g - P (h ∘ R) g + C g) *
      (P h (g ∘ R) - P (h ∘ R) (g ∘ R) - C g)) = 2 * (∑ g, W g * I (foldFun R H h) g +
        ∑ g, W g * I (foldFun R H (h ∘ R)) g - 2 * ∑ g, W g * I h g) := by
    rw [← h3]
    exact h2
  change _ ≤ ∑ g, W g * ((P h g - P (h ∘ R) g + C g) *
    (P h (g ∘ R) - P (h ∘ R) (g ∘ R) - C g)) at h1
  linarith

/-- **The infrared bound.** On a finite graph in which every link is cut by one of finitely many
reflections. -/
theorem infrared_bound (hw : ∀ x, 0 ≤ w x) (hΛ : 0 ≤ Λ) {ι : Type*} [Fintype ι]
    {R : ι → Equiv.Perm V} {ρ : ι → Equiv.Perm E} {H : ι → V → Prop}
    (hR : ∀ p, IsLinkReflection src dst (R p) (ρ p) (H p))
    (hcut : ∀ e, ∃ p, ¬ (H p (src e) ↔ H p (dst e))) (f : E → ℝ) :
    ∑ g, weight K w src dst g * (∑ e, f e * (φ (g (src e)) - φ (g (dst e)))) ^ 2 ≤
      Λ * (∑ g, weight K w src dst g) * ∑ e, f e ^ 2 := by
  classical
  set Z := ∑ g, weight K w src dst g with hZ
  have hW0 := hK.weight_nonneg hw src dst
  have hZ0 : 0 ≤ Z := sum_nonneg fun g _ ↦ hW0 g
  set I : (V → ℝ) → ℝ := fun h ↦ ∑ g, weight K w src dst g *
    ‖gradSum (fun x ↦ (φ x : ℂ)) src dst h g‖ ^ 2 with hI
  set b := Λ * Z with hb
  have hE0 : ∀ h : V → ℝ, 0 ≤ gradEnergy src dst h := fun h ↦ sum_nonneg fun _ _ ↦ sq_nonneg _
  have key : ∀ h, I h ≤ b * gradEnergy src dst h := by
    intro h
    rcases isEmpty_or_nonempty E with hE | hE
    · simp [hI, gradSum, gradEnergy]
    rcases isEmpty_or_nonempty S with hS | hS
    · have : Nonempty V := ⟨src (Classical.arbitrary E)⟩
      simp [hI, hb, hZ]
    have hι : 0 < Fintype.card ι := by
      obtain ⟨p, -⟩ := hcut (Classical.arbitrary E)
      exact Fintype.card_pos_iff.2 ⟨p⟩
    -- a first bound
    obtain ⟨B, hB⟩ : ∃ B, ∀ x y, (φ x - φ y) ^ 2 ≤ B := by
      obtain ⟨p, hp⟩ := Finite.exists_max fun p : S × S ↦ (φ p.1 - φ p.2) ^ 2
      exact ⟨_, fun x y ↦ hp (x, y)⟩
    have hB0 : 0 ≤ B := (sq_nonneg _).trans (hB (Classical.arbitrary S) (Classical.arbitrary S))
    have hfirst : ∀ h, I h ≤ Fintype.card E * B * Z * gradEnergy src dst h := fun h ↦ by
      have h1 : ∀ g : V → S, ‖gradSum (fun x ↦ (φ x : ℂ)) src dst h g‖ ^ 2 ≤
          Fintype.card E * B * gradEnergy src dst h := fun g ↦ by
        rw [gradSum_eq_real, Complex.norm_real, Real.norm_eq_abs, sq_abs]
        have h3 := sum_mul_sq_le_sq_mul_sq univ (fun e ↦ h (src e) - h (dst e))
          fun e ↦ φ (g (src e)) - φ (g (dst e))
        refine h3.trans ?_
        have h4 : ∑ e, (φ (g (src e)) - φ (g (dst e))) ^ 2 ≤ Fintype.card E * B := by
          refine (sum_le_sum fun e _ ↦ hB _ _).trans_eq ?_
          rw [sum_const, card_univ, nsmul_eq_mul]
        have h5 := mul_le_mul_of_nonneg_left h4 (hE0 h)
        rw [gradEnergy] at h5 ⊢
        linarith
      refine (sum_le_sum fun g _ ↦ mul_le_mul_of_nonneg_left (h1 g) (hW0 g)).trans_eq ?_
      rw [← sum_mul]
      ring
    refine le_of_forall_improve (N := Fintype.card ι) (b := b)
      (l₀ := max b (Fintype.card E * B * Z)) hι
      (fun lam ↦ ∀ h, I h ≤ lam * gradEnergy src dst h) (fun lam hl ↦ hl h)
      (fun lam hbl hl h ↦ ?_) (le_max_left _ _) fun h ↦ (hfirst h).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (hE0 h))
    have h1 : ∀ p, I h ≤ lam * gradEnergy src dst h - (lam - b) *
        ∑ e with ¬ (H p (src e) ↔ H p (dst e)), (h (src e) - h (dst e)) ^ 2 := fun p ↦ by
      have h2 := hK.sum_sq_gradSum_le hw (hR p) h
      have h3 := (hR p).gradEnergy_fold h
      rw [(hR p).sum_cutGrad] at h2 h3
      have h4 := hl (foldFun (R p) (H p) h)
      have h5 := hl (foldFun (R p) (H p) (h ∘ R p))
      rw [← hZ] at h2
      change 2 * I h ≤ I _ + I _ + _ at h2
      set S := ∑ e with ¬ (H p (src e) ↔ H p (dst e)), (h (src e) - h (dst e)) ^ 2
      have h6 : 2 * (Λ * S) * Z = 2 * (b * S) := by rw [hb]; ring
      have h7 : lam * gradEnergy src dst (foldFun (R p) (H p) h) +
          lam * gradEnergy src dst (foldFun (R p) (H p) (h ∘ R p)) + 2 * (lam * S) =
            2 * (lam * gradEnergy src dst h) := by
        linear_combination lam * h3
      rw [h6] at h2
      linarith
    have h2 : gradEnergy src dst h ≤ ∑ p, ∑ e with ¬ (H p (src e) ↔ H p (dst e)),
        (h (src e) - h (dst e)) ^ 2 := by
      simp only [sum_filter]
      rw [sum_comm]
      refine sum_le_sum fun e _ ↦ ?_
      obtain ⟨p, hp⟩ := hcut e
      refine le_trans (le_of_eq ?_) (single_le_sum (fun q _ ↦ ?_) (mem_univ p))
      · rw [ite_eq_left hp]
      · split_ifs <;> positivity
    have h3 := sum_le_sum fun p (_ : p ∈ (univ : Finset ι)) ↦ h1 p
    rw [sum_const, card_univ, nsmul_eq_mul, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul,
      ← mul_sum] at h3
    have hN : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 hι
    have h4 := mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 hbl)
    refine le_of_mul_le_mul_left ?_ hN
    have h5 : (Fintype.card ι : ℝ) * ((lam - (lam - b) / Fintype.card ι) *
        gradEnergy src dst h) = Fintype.card ι * (lam * gradEnergy src dst h) -
          (lam - b) * gradEnergy src dst h := by
      field_simp
    rw [h5]
    linarith
  obtain ⟨h, h1, h2⟩ := exists_gradient src dst f
  have hb0 : 0 ≤ b := mul_nonneg hΛ hZ0
  refine le_trans (le_of_eq ?_) ((key h).trans (mul_le_mul_of_nonneg_left h1 hb0))
  refine sum_congr rfl fun g _ ↦ ?_
  congr 1
  have h3 := h2 fun v ↦ (φ (g v) : ℂ)
  have h4 : gradSum (fun x ↦ (φ x : ℂ)) src dst h g =
      ((∑ e, f e * (φ (g (src e)) - φ (g (dst e))) : ℝ) : ℂ) := by
    rw [gradSum, ← h3]
    push_cast
    rfl
  rw [h4, Complex.norm_real, Real.norm_eq_abs, sq_abs]

end IsLinearKernel

end LGT

end
