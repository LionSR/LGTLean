/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.TwoLevelOscillation

/-!
# An upper bound of the splitting of two levels by a supersolution

Let `H` be a real symmetric matrix with nonpositive elements outside the diagonal, with a ground
state `φ` that has the same weight at two sites `S` and `B`. Let `f` be nonnegative, `f S = 1`, and
`(H - E) f ≥ 0` at all sites except `S` and `B`. Then the splitting of the two lowest levels is
bounded by the flow of `f` into `B` (`LGT.TwoLevel.splitting_le_of_supersolution`).

The sites may be grouped into fibres, in which only the norms are compared
(`LGT.TwoLevel.splitting_le_of_fibres`). The function `f` then lives on the fibres, and the hops
enter by the norms of their blocks.

The trial state for the next level is the minimum of `f` and `φ / φ_S`, in each fibre a multiple of
`φ`. It is compared with `φ` itself, which solves the equation. The operator is not inverted.

The statements mention no gauge theory; the file moves to QICLean.
-/

open Finset Matrix

namespace LGT

namespace TwoLevel

variable {X : Type*} [Fintype X] [DecidableEq X] {H : Matrix X X ℝ}

/-- The ground energy is at most each diagonal element. -/
theorem IsGroundState.le_apply_self {E : ℝ} {φ : X → ℝ} (hφ : IsGroundState H E φ) (x : X) :
    E ≤ H x x := by
  have h1 := hφ.le (Pi.single x 1)
  rwa [single_dotProduct, Pi.single_eq_same, one_mul, mul_one, mulVec_single_one,
    single_dotProduct, one_mul] at h1

/-- The hops, the negative of the elements outside the diagonal. -/
def hopPart (H : Matrix X X ℝ) (x z : X) : ℝ := if x = z then 0 else -H x z

/-- The norm of the part of a vector in a fibre. -/
noncomputable def fibreNorm {Y : Type*} [DecidableEq Y] (c : X → Y) (n : Y) (u : X → ℝ) : ℝ :=
  √(∑ x with c x = n, u x ^ 2)

theorem mulVec_eq_sub (H : Matrix X X ℝ) (v : X → ℝ) (x : X) :
    (H *ᵥ v) x = H x x * v x - ∑ z, hopPart H x z * v z := by
  have h1 : ∑ z, (H x z * v z + hopPart H x z * v z) = H x x * v x := by
    rw [sum_eq_single x (fun z _ hz ↦ by rw [hopPart, ite_eq_right hz.symm]; ring) fun h ↦
      absurd (mem_univ _) h, hopPart, ite_eq_left rfl]
    ring
  rw [sum_add_distrib] at h1
  rw [mulVec, dotProduct]
  linarith

/-- **The splitting is bounded by the flow of a supersolution on fibres.** Let the sites be grouped
into fibres by `c`, such that `S` and `B` are alone in theirs. Let `G n` bound the hops into the
fibre `n` from every vector whose norm in each fibre is at most `F`, and let `G n ≤ (H_xx - E) F n`
for all sites `x` in the fibre `n`, except for `S` and `B`. -/
theorem splitting_le_of_fibres {Y : Type*} [DecidableEq Y] (hH : H.IsSymm)
    {E E' : ℝ} {φ : X → ℝ} (hφ : IsGroundState H E φ)
    (h0 : ∀ x, 0 < φ x)
    (hnext : ∀ y : X → ℝ, φ ⬝ᵥ y = 0 → E' * (y ⬝ᵥ y) ≤ y ⬝ᵥ H *ᵥ y) (hle : E ≤ E') {S B : X}
    (hne : S ≠ B) (heq : φ S = φ B) (c : X → Y) (hS : ∀ x, c x = c S → x = S)
    (hB : ∀ x, c x = c B → x = B) {F G : Y → ℝ} (hF : ∀ n, 0 ≤ F n) (hFS : F (c S) = 1)
    (hFB : F (c B) < 1)
    (hhop : ∀ y : X → ℝ, (∀ x, 0 ≤ y x) → (∀ n, fibreNorm c n y ≤ F n) → ∀ u : X → ℝ,
      (∀ x, 0 ≤ u x) → ∀ n, ∑ x with c x = n, u x * ∑ z, hopPart H x z * y z ≤
        fibreNorm c n u * G n)
    (hsuper : ∀ x, x ≠ S → x ≠ B → G (c x) ≤ (H x x - E) * F (c x)) :
    (E' - E) * (1 - F (c B)) ≤ 2 * G (c B) := by
  set w := φ S with hw
  have hw0 : 0 < w := h0 S
  set g : X → ℝ := fun x ↦ φ x / w with hg
  have hg0 : ∀ x, 0 < g x := fun x ↦ div_pos (h0 x) hw0
  have hgE : ∀ x, (H *ᵥ g) x = E * g x := fun x ↦ by
    have h1 : g = w⁻¹ • φ := funext fun x ↦ by simp [hg, div_eq_inv_mul]
    rw [h1, mulVec_smul, hφ.eigen]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  have hgS : g S = 1 := by simp [hg, ← hw, div_self hw0.ne']
  have hgB : g B = 1 := by simp [hg, ← heq, div_self hw0.ne']
  set ν : Y → ℝ := fun n ↦ fibreNorm c n g with hν
  have hν0 : ∀ x, 0 < ν (c x) := fun x ↦ Real.sqrt_pos.2
    (sum_pos (fun z _ ↦ pow_pos (hg0 z) 2) ⟨x, mem_filter.2 ⟨mem_univ x, rfl⟩⟩)
  have hfS : ({x | c x = c S} : Finset X) = {S} := by
    ext x
    rw [mem_filter, mem_singleton]
    exact ⟨fun h ↦ hS x h.2, fun h ↦ ⟨mem_univ x, by rw [h]⟩⟩
  have hfB : ({x | c x = c B} : Finset X) = {B} := by
    ext x
    rw [mem_filter, mem_singleton]
    exact ⟨fun h ↦ hB x h.2, fun h ↦ ⟨mem_univ x, by rw [h]⟩⟩
  have hνS : ν (c S) = 1 := by
    simp only [hν, fibreNorm]
    rw [hfS, sum_singleton, hgS, one_pow, Real.sqrt_one]
  have hνB : ν (c B) = 1 := by
    simp only [hν, fibreNorm]
    rw [hfB, sum_singleton, hgB, one_pow, Real.sqrt_one]
  -- the trial state
  set μ : Y → ℝ := fun n ↦ min 1 (F n / ν n) with hμ
  have hμ0 : ∀ n, 0 ≤ μ n := fun n ↦ le_min zero_le_one (div_nonneg (hF n) (Real.sqrt_nonneg _))
  set y : X → ℝ := fun x ↦ μ (c x) * g x with hy
  have hy0 : ∀ x, 0 ≤ y x := fun x ↦ mul_nonneg (hμ0 _) (hg0 x).le
  have hyn : ∀ n, fibreNorm c n y ≤ F n := fun n ↦ by
    have h1 : fibreNorm c n y = μ n * ν n := by
      simp only [fibreNorm, hν]
      rw [← Real.sqrt_sq (hμ0 n), ← Real.sqrt_mul (sq_nonneg _), mul_sum]
      congr 1
      refine sum_congr rfl fun x hx ↦ ?_
      simp only [hy, (mem_filter.1 hx).2]
      ring
    rw [h1]
    rcases (Real.sqrt_nonneg (∑ x with c x = n, g x ^ 2)).eq_or_lt with h | h
    · have h2 : ν n = 0 := h.symm
      rw [h2, mul_zero]
      exact hF n
    · have h2 : 0 < ν n := h
      calc _ ≤ F n / ν n * ν n := mul_le_mul_of_nonneg_right (min_le_right _ _) h2.le
        _ = F n := div_mul_cancel₀ _ h2.ne'
  have hyS : y S = 1 := by simp [hy, hμ, hνS, hFS, hgS]
  have hyB : y B = F (c B) := by
    simp only [hy, hμ, hνB, hgB, div_one, mul_one]
    exact min_eq_right hFB.le
  set R : X → ℝ := fun x ↦ (H *ᵥ y) x - E * y x with hR
  have hRx : ∀ x, R x = (H x x - E) * y x - ∑ z, hopPart H x z * y z := fun x ↦ by
    simp only [hR]
    rw [mulVec_eq_sub]
    ring
  have hgR : ∑ x, g x * R x = 0 := by
    have h1 : g ⬝ᵥ H *ᵥ y = E * (g ⬝ᵥ y) := by
      rw [dotProduct_mulVec_symm hH, dotProduct, dotProduct, mul_sum]
      exact sum_congr rfl fun x _ ↦ by rw [hgE]; ring
    simp only [dotProduct] at h1
    simp only [hR, mul_sub, sum_sub_distrib]
    rw [h1, mul_sum]
    exact sub_eq_zero.2 (sum_congr rfl fun x _ ↦ by ring)
  -- the flow into `B`
  have hEB : E ≤ H B B := hφ.le_apply_self B
  have hRB : -R B ≤ G (c B) := by
    have h1 := hhop y hy0 hyn g (fun x ↦ (hg0 x).le) (c B)
    change _ ≤ ν (c B) * _ at h1
    rw [hfB, sum_singleton, hgB, one_mul, hνB, one_mul] at h1
    have h2 := mul_nonneg (sub_nonneg.2 hEB) (hy0 B)
    rw [hRx]
    linarith
  -- the comparison in one fibre
  have hfib : ∀ n ∈ univ.image c, n ≠ c B → 0 ≤ ∑ x with c x = n, (g x - y x) * R x :=
    fun n hn hnB ↦ by
      obtain ⟨x₀, -, rfl⟩ := mem_image.1 hn
      by_cases hx₀ : x₀ = S
      · rw [hx₀, hfS, sum_singleton, hgS, hyS, sub_self, zero_mul]
      have hx₀B : x₀ ≠ B := fun h ↦ hnB (by rw [h])
      have h1 : ∑ x with c x = c x₀, (g x - y x) * R x =
          (1 - μ (c x₀)) * ∑ x with c x = c x₀, g x * R x := by
        rw [mul_sum]
        refine sum_congr rfl fun x hx ↦ ?_
        simp only [hy, (mem_filter.1 hx).2]
        ring
      rw [h1]
      rcases le_total 1 (F (c x₀) / ν (c x₀)) with h2 | h2
      · rw [show μ (c x₀) = 1 from min_eq_left h2, sub_self, zero_mul]
      have h3 : μ (c x₀) = F (c x₀) / ν (c x₀) := min_eq_right h2
      refine mul_nonneg (sub_nonneg.2 (min_le_left _ _)) ?_
      have h4 := hhop y hy0 hyn g (fun x ↦ (hg0 x).le) (c x₀)
      change _ ≤ ν (c x₀) * _ at h4
      have h5 : ν (c x₀) * G (c x₀) ≤
          ∑ x with c x = c x₀, (H x x - E) * (μ (c x₀) * g x ^ 2) := by
        have h6 : ν (c x₀) ^ 2 = ∑ x with c x = c x₀, g x ^ 2 :=
          Real.sq_sqrt (sum_nonneg fun x _ ↦ sq_nonneg _)
        have hn := hν0 x₀
        have h8 : ∀ x ∈ ({x | c x = c x₀} : Finset X),
            G (c x₀) / ν (c x₀) * g x ^ 2 ≤ (H x x - E) * (μ (c x₀) * g x ^ 2) := fun x hx ↦ by
          have hx := (mem_filter.1 hx).2
          have h9 := hsuper x (fun h ↦ hx₀ (hS x₀ (by rw [← hx, h]))) fun h ↦
            hx₀B (hB x₀ (by rw [← hx, h]))
          rw [hx] at h9
          rw [h3, ← mul_assoc, ← mul_div_assoc]
          exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h9 hn.le) (sq_nonneg _)
        refine le_trans (le_of_eq ?_) (sum_le_sum h8)
        rw [← mul_sum, ← h6]
        field_simp
      have h7 : ∑ x with c x = c x₀, g x * R x =
          ∑ x with c x = c x₀, (H x x - E) * (μ (c x₀) * g x ^ 2) -
            ∑ x with c x = c x₀, g x * ∑ z, hopPart H x z * y z := by
        rw [← sum_sub_distrib]
        refine sum_congr rfl fun x hx ↦ ?_
        rw [hRx]
        have : y x = μ (c x₀) * g x := by simp only [hy, (mem_filter.1 hx).2]
        rw [this]
        ring
      rw [h7]
      linarith
  have hyR : ∑ x, y x * R x ≤ (1 - F (c B)) * G (c B) := by
    have h1 : -((1 - F (c B)) * G (c B)) ≤ ∑ x, (g x - y x) * R x := by
      rw [← sum_fiberwise_of_maps_to (s := univ) (t := univ.image c) (g := c)
        fun x _ ↦ mem_image_of_mem c (mem_univ x),
        ← add_sum_erase _ _ (mem_image_of_mem c (mem_univ B)), hfB, sum_singleton, hgB, hyB]
      have h2 : 0 ≤ ∑ n ∈ (univ.image c).erase (c B), ∑ x with c x = n, (g x - y x) * R x :=
        sum_nonneg fun n hn ↦ hfib n (mem_of_mem_erase hn) (ne_of_mem_erase hn)
      have h3 := mul_le_mul_of_nonneg_left hRB (sub_nonneg.2 hFB.le)
      linarith
    simp only [sub_mul, sum_sub_distrib, hgR] at h1
    linarith
  -- the trial state is far from the ground state
  set o := φ ⬝ᵥ y with ho
  have h1 : (E' - E) * (y ⬝ᵥ y - o ^ 2) ≤ ∑ x, y x * R x := by
    have h2 := hnext (y + (-o) • φ) (by
      rw [dotProduct_add, dotProduct_smul, hφ.normalized, smul_eq_mul, ← ho]
      ring)
    have h3 : φ ⬝ᵥ H *ᵥ y = E * o := by
      rw [dotProduct_mulVec_symm hH, hφ.eigen, dotProduct_smul, dotProduct_comm y, smul_eq_mul]
    have h4 : φ ⬝ᵥ H *ᵥ φ = E := by
      rw [hφ.eigen, dotProduct_smul, hφ.normalized, smul_eq_mul, mul_one]
    have h5 : ∑ x, y x * R x = y ⬝ᵥ H *ᵥ y - E * (y ⬝ᵥ y) := by
      simp only [hR, mul_sub, sum_sub_distrib, dotProduct, mul_sum]
      exact congrArg _ (sum_congr rfl fun x _ ↦ by ring)
    rw [form_add hH, self_add, hφ.normalized, ← ho, h3, h4] at h2
    rw [h5]
    linarith
  have h2 : (1 - F (c B)) ^ 2 / 2 ≤ y ⬝ᵥ y - o ^ 2 := by
    have h3 : y ⬝ᵥ y - o ^ 2 = ∑ x, (y x - o * φ x) ^ 2 := by
      have h4 := self_add y φ (-o)
      rw [hφ.normalized, ← ho] at h4
      have h5 : (y + -o • φ) ⬝ᵥ (y + -o • φ) = ∑ x, (y x - o * φ x) ^ 2 := by
        rw [dotProduct]
        refine sum_congr rfl fun x _ ↦ ?_
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      rw [← h5, h4]
      ring
    have hsplit : ∀ G : X → ℝ, ∑ x, G x = G S + (G B + ∑ x ∈ (univ.erase S).erase B, G x) :=
      fun G ↦ by
        rw [← add_sum_erase _ _ (mem_univ S),
          ← add_sum_erase _ _ (mem_erase.2 ⟨hne.symm, mem_univ B⟩)]
    have h4 : 0 ≤ ∑ x ∈ (univ.erase S).erase B, (y x - o * φ x) ^ 2 :=
      sum_nonneg fun x _ ↦ sq_nonneg _
    rw [h3, hsplit, hyS, hyB, ← heq]
    nlinarith [sq_nonneg ((1 - o * w) + (F (c B) - o * w))]
  have hG := sub_nonneg.2 hle
  have hb : 0 < 1 - F (c B) := by linarith
  have h3 : (1 - F (c B)) * ((E' - E) * (1 - F (c B))) ≤ (1 - F (c B)) * (2 * G (c B)) := by
    have h4 := mul_le_mul_of_nonneg_left h2 hG
    nlinarith
  exact le_of_mul_le_mul_left h3 hb

/-- **The splitting is bounded by the flow of a supersolution.** -/
theorem splitting_le_of_supersolution (hH : H.IsSymm) (hneg : ∀ x y, x ≠ y → H x y ≤ 0)
    {E E' : ℝ} {φ : X → ℝ} (hφ : IsGroundState H E φ) (h0 : ∀ x, 0 < φ x)
    (hnext : ∀ y : X → ℝ, φ ⬝ᵥ y = 0 → E' * (y ⬝ᵥ y) ≤ y ⬝ᵥ H *ᵥ y) (hle : E ≤ E') {S B : X}
    (hne : S ≠ B) (heq : φ S = φ B) {f : X → ℝ} (hf : ∀ x, 0 ≤ f x) (hfS : f S = 1)
    (hfB : f B < 1) (hsuper : ∀ x, x ≠ S → x ≠ B → E * f x ≤ (H *ᵥ f) x) :
    (E' - E) * (1 - f B) ≤ 2 * ∑ z ∈ univ.erase B, -H B z * f z := by
  have hnorm : ∀ (n : X) (u : X → ℝ), (∀ x, 0 ≤ u x) → fibreNorm id n u = u n := fun n u hu ↦ by
    have h1 : ({x | id x = n} : Finset X) = {n} := by ext; simp
    rw [fibreNorm, h1, sum_singleton, Real.sqrt_sq (hu n)]
  have h1 := splitting_le_of_fibres hH hφ h0 hnext hle hne heq id (fun _ h ↦ h) (fun _ h ↦ h)
    (F := f) (G := fun x ↦ ∑ z, hopPart H x z * f z) hf hfS hfB
    (fun y hy hyn u hu n ↦ by
      have h2 : ({x | id x = n} : Finset X) = {n} := by ext; simp
      rw [h2, sum_singleton, hnorm n u hu]
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left ?_ ?_) (hu n)
      · have := hyn z
        rwa [hnorm z y hy] at this
      · rw [hopPart]
        split_ifs with h
        · rfl
        · exact neg_nonneg.2 (hneg _ _ h))
    fun x hx hx' ↦ by
      have h2 := hsuper x hx hx'
      rw [mulVec_eq_sub] at h2
      simp only [id_eq]
      linarith
  refine h1.trans (le_of_eq ?_)
  simp only [id_eq]
  rw [← add_sum_erase _ (fun z ↦ hopPart H B z * f z) (mem_univ B), hopPart, ite_eq_left rfl,
    zero_mul, zero_add]
  congr 1
  exact sum_congr rfl fun z hz ↦ by rw [hopPart, ite_eq_right (ne_of_mem_erase hz).symm]

end TwoLevel

end LGT
