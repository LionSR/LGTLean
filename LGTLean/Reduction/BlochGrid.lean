/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.BlochLimit

/-!
# Sampling a dispersive energy on the torus

Let a Lipschitz function on momentum space rise by at least `4 δ` from
the origin to the opposite corner of the zone. Every interval in the
middle `2 δ` then contains values at many distinct torus momenta.
The estimate is linear in the width down to the scale of the mesh.

To see this, draw lines parallel to the diagonal with starting points
on one face of a small cube. Each crosses the interval. Consecutive
mesh points near a crossing stay in the interval. The first coordinate
distinguishes steps along the line, and the remaining coordinates
distinguish the lines, even modulo the periods.
-/

noncomputable section

namespace LGT

variable {L D : ℕ} [NeZero L]

/-- The character with a prescribed list of integer frequencies. -/
def gridCharacter (L : ℕ) [NeZero L] (n : Fin D → ℕ) : AddChar (Fin D → ZMod L) ℂ :=
  ZMod.stdAddChar.compAddMonoidHom
    { toFun := fun z ↦ ∑ μ, (n μ : ZMod L) * z μ
      map_zero' := by simp
      map_add' := fun x y ↦ by simp [Finset.sum_add_distrib, mul_add] }

theorem gridCharacter_single (n : Fin D → ℕ) (μ : Fin D) :
    gridCharacter L n (Pi.single μ 1) = ZMod.stdAddChar (n μ : ZMod L) := by
  rw [gridCharacter, AddChar.compAddMonoidHom_apply]
  apply congrArg ZMod.stdAddChar
  change ∑ ν, (n ν : ZMod L) * (Pi.single μ 1 : Fin D → ZMod L) ν = _
  rw [Finset.sum_eq_single μ]
  · simp
  · intro ν _ hν
    simp [Pi.single_eq_of_ne hν]
  · simp

theorem gridCharacter_phase (L : ℕ) [NeZero L] (n : Fin D → ℕ) (μ : Fin D) :
    gridCharacter L n (Pi.single μ 1) =
      Complex.exp (Complex.I * ((2 * Real.pi / L * n μ : ℝ) : ℂ)) := by
  rw [gridCharacter_single, ← Int.cast_natCast, ZMod.stdAddChar_coe]
  congr 1
  push_cast
  ring

omit [NeZero L] in
private theorem eq_of_natCast_eq {m n : ℕ} (hm : m < L) (hn : n < L)
    (h : (m : ZMod L) = n) : m = n := by
  simpa only [ZMod.val_natCast_of_lt hm, ZMod.val_natCast_of_lt hn] using congrArg ZMod.val h

private def faceIndex {R : ℕ} (p : Fin D → Fin R) : Fin (D + 1) → ℕ :=
  Fin.cons 0 (fun i ↦ (p i).val)

private theorem gridCharacter_injective {R S : ℕ}
    (hR : R ≤ L) (q : (Fin D → Fin R) → ℕ) (hq : ∀ p, q p + S ≤ L) :
    Function.Injective (fun y : (Fin D → Fin R) × Fin S ↦
      gridCharacter L (fun i ↦ faceIndex y.1 i + (q y.1 + y.2.val))) := by
  rintro ⟨p, b⟩ ⟨p', b'⟩ h
  have he (i : Fin (D + 1)) :
      (faceIndex p i : ZMod L) + ↑(q p + b.val : ℕ) =
        (faceIndex p' i : ZMod L) + ↑(q p' + b'.val : ℕ) := by
    have hh := DFunLike.congr_fun h (Pi.single i 1)
    simp only [gridCharacter_single, Nat.cast_add] at hh
    simpa only [Nat.cast_add] using ZMod.injective_stdAddChar hh
  have hh : ((q p + b.val : ℕ) : ZMod L) = ((q p' + b'.val : ℕ) : ZMod L) := by
    simpa [faceIndex] using he 0
  have hp : p = p' := by
    funext i
    have hi := he i.succ
    rw [hh] at hi
    apply Fin.ext
    apply eq_of_natCast_eq ((p i).isLt.trans_le hR) ((p' i).isLt.trans_le hR)
    simpa [faceIndex] using add_right_cancel hi
  subst p'
  have heq : q p + b.val = q p + b'.val :=
    eq_of_natCast_eq (by have := hq p; omega) (by have := hq p; omega) hh
  exact Prod.ext rfl (Fin.ext (Nat.add_left_cancel heq))

section Diagonal

variable {F : (Fin D → ℝ) → ℝ} {H δ : ℝ}

/-- The diagonal rise bounds its own size in terms of the Lipschitz constant. -/
theorem four_mul_le_mul_pi_of_rise (hH : 0 < H)
    (hl : ∀ p q, |F p - F q| ≤ H * dist p q)
    (hr : 4 * δ ≤ F (fun _ ↦ Real.pi) - F 0) : 4 * δ ≤ H * Real.pi := by
  refine hr.trans ((le_abs_self _).trans ((hl _ _).trans
    (mul_le_mul_of_nonneg_left ?_ hH.le)))
  rw [dist_zero_right]
  exact (pi_norm_le_iff_of_nonneg Real.pi_pos.le).2 fun _ ↦ by
    simp [Real.norm_eq_abs]

/-- Every energy in the middle interval occurs on every sufficiently
close translate of the diagonal. -/
theorem exists_diagonal_crossing (hH : 0 < H)
    (hl : ∀ p q, |F p - F q| ≤ H * dist p q)
    (hr : 4 * δ ≤ F (fun _ ↦ Real.pi) - F 0)
    {k : Fin D → ℝ} (hk : H * ‖k‖ ≤ δ)
    {e : ℝ} (he : e ∈ Set.Icc (F 0 + δ) (F 0 + 3 * δ)) :
    ∃ s ∈ Set.Icc (0 : ℝ) Real.pi, F (k + fun _ ↦ s) = e := by
  have hc : LipschitzWith ⟨H, hH.le⟩ F :=
    lipschitzWith_iff_dist_le_mul.2 fun p q ↦ by rw [Real.dist_eq]; exact hl p q
  have hc' : Continuous (fun s : ℝ ↦ F (k + fun _ ↦ s)) :=
    hc.continuous.comp (continuous_const.add (continuous_pi fun _ ↦ continuous_id))
  apply intermediate_value_Icc Real.pi_pos.le hc'.continuousOn
  have h₁ := (le_abs_self _).trans (hl k 0)
  rw [dist_zero_right] at h₁
  have h₂ := (neg_le_abs _).trans (hl (k + fun _ ↦ Real.pi) (fun _ ↦ Real.pi))
  rw [dist_eq_norm, add_sub_cancel_right] at h₂
  change F (k + 0) ≤ e ∧ e ≤ F (k + fun _ ↦ Real.pi)
  rw [add_zero]
  constructor <;> linarith only [hk, hr, h₁, h₂, he.1, he.2]

private theorem diagonal_dist_le (k : Fin D → ℝ) (s t : ℝ) :
    dist (k + fun _ ↦ s) (k + fun _ ↦ t) ≤ |s - t| := by
  rw [dist_eq_norm]
  exact (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun i ↦ by simp [Real.norm_eq_abs]

end Diagonal

private theorem exists_grid_segment {S L : ℕ} {c s : ℝ} (hc : 0 < c)
    (hL : c * L = 2 * Real.pi) (hS : c * S ≤ Real.pi)
    (hs : s ∈ Set.Icc (0 : ℝ) Real.pi) :
    ∃ q : ℕ, q + S ≤ L ∧ ∀ b : Fin S, |c * ↑(q + b.val : ℕ) - s| ≤ c * S := by
  let q := ⌊s / c⌋₊
  have h₁ : c * q ≤ s := (le_div_iff₀' hc).1 (Nat.floor_le (div_nonneg hs.1 hc.le))
  have h₂ : s < c * (q + 1 : ℝ) := (div_lt_iff₀' hc).1 (Nat.lt_floor_add_one _)
  refine ⟨q, ?_, fun b ↦ ?_⟩
  · have hh : (↑(q + S : ℕ) : ℝ) ≤ L := by
      apply le_of_mul_le_mul_left _ hc
      rw [hL, Nat.cast_add, mul_add]
      linarith only [hs.2, h₁, hS]
    exact_mod_cast hh
  have hb : (b.val : ℝ) + 1 ≤ S := by exact_mod_cast b.isLt
  have hp := mul_le_mul_of_nonneg_left hb hc.le
  have hn := mul_nonneg hc.le (Nat.cast_nonneg (α := ℝ) b.val)
  rw [Nat.cast_add, abs_le]
  constructor <;> linarith only [h₁, h₂, hp, hn, hc]

private theorem faceIndex_le {R : ℕ} (p : Fin D → Fin R) (i : Fin (D + 1)) :
    faceIndex p i ≤ R := by
  cases i using Fin.cases with
  | zero => simp [faceIndex]
  | succ i => simp [faceIndex]

private theorem grid_samples {R S L : ℕ} [NeZero L]
    {F : (Fin (D + 1) → ℝ) → ℝ} {H δ c : ℝ} (hH : 0 < H)
    (hl : ∀ p q, |F p - F q| ≤ H * dist p q)
    (hr : 4 * δ ≤ F (fun _ ↦ Real.pi) - F 0)
    (hc : 0 < c) (hL : c * L = 2 * Real.pi)
    {u w : ℝ} (hu : F 0 + δ ≤ u) (hv : u + w ≤ F 0 + 3 * δ)
    (hR : H * (c * R) ≤ δ) (hS : H * (c * S) ≤ w / 2) :
    ∃ χ : ((Fin D → Fin R) × Fin S) ↪ AddChar (Fin (D + 1) → ZMod L) ℂ,
      ∀ y, ∃ k : Fin (D + 1) → ℝ, F k ∈ Set.Icc u (u + w) ∧
        ∀ μ, χ y (Pi.single μ 1) = Complex.exp (Complex.I * k μ) := by
  have hd := four_mul_le_mul_pi_of_rise hH hl hr
  have hw : 0 ≤ w := by linarith only [hS, show 0 ≤ H * (c * S) by positivity]
  have hR' : R ≤ L := by
    have hh : (R : ℝ) ≤ L := by
      apply le_of_mul_le_mul_left _ hc
      rw [hL]
      apply le_of_mul_le_mul_left _ hH
      linarith only [hR, hd, mul_pos hH Real.pi_pos]
    exact_mod_cast hh
  have hS' : c * S ≤ Real.pi := by
    apply le_of_mul_le_mul_left _ hH
    linarith only [hS, hu, hv, hd, mul_pos hH Real.pi_pos]
  let a := fun p : Fin D → Fin R ↦ fun i ↦ c * faceIndex p i
  have ha (p) : H * ‖a p‖ ≤ δ := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hH.le) hR
    apply (pi_norm_le_iff_of_nonneg (by positivity)).2
    intro i
    unfold a
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.2 (faceIndex_le p i)) hc.le
  have hm : u + w / 2 ∈ Set.Icc (F 0 + δ) (F 0 + 3 * δ) := by
    constructor <;> linarith only [hu, hv, hw]
  choose s hs he using fun p ↦ exists_diagonal_crossing hH hl hr (ha p) hm
  choose q hq hq' using fun p ↦ exists_grid_segment hc hL hS' (hs p)
  refine ⟨⟨_, gridCharacter_injective hR' q hq⟩, ?_⟩
  rintro ⟨p, b⟩
  let t := c * (↑(q p + b.val : ℕ) : ℝ)
  refine ⟨a p + fun _ ↦ t, ?_, fun μ ↦ ?_⟩
  · have hx := (hl _ _).trans (mul_le_mul_of_nonneg_left
      ((diagonal_dist_le (a p) t (s p)).trans (hq' p b)) hH.le)
    rw [he p, abs_le] at hx
    constructor <;> linarith only [hx.1, hx.2, hS]
  · have heq : c = 2 * Real.pi / L :=
      (eq_div_iff (Nat.cast_ne_zero.mpr (NeZero.ne L) : (L : ℝ) ≠ 0)).2 hL
    change gridCharacter L (fun i ↦ faceIndex p i + (q p + b.val)) (Pi.single μ 1) = _
    rw [gridCharacter_phase, ← heq, Pi.add_apply]
    simp only [a, t, Nat.cast_add, mul_add]

private theorem half_le_natFloor {x : ℝ} (hx : 1 ≤ x) : x / 2 ≤ ⌊x⌋₊ := by
  have h : (1 : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast Nat.floor_pos.2 hx
  linarith only [h, Nat.lt_floor_add_one x]

/-- **A lower bound on the number of momenta in an energy window.**
The fraction of the grid in a window of width `w` is at least
`(δ/(4π H))^(D-1) w/(8π H)`, provided the width is at least
`4π H/L`. We retain the individual characters to distinguish
degenerate energies. -/
theorem exists_many_grid_momenta [NeZero D] {F : (Fin D → ℝ) → ℝ} {H δ : ℝ}
    (hH : 0 < H) (hl : ∀ p q, |F p - F q| ≤ H * dist p q)
    (hr : 4 * δ ≤ F (fun _ ↦ Real.pi) - F 0)
    {u w : ℝ} (hu : F 0 + δ ≤ u) (hv : u + w ≤ F 0 + 3 * δ)
    (hw : 4 * Real.pi * H ≤ L * w) :
    ∃ (n : ℕ) (χ : Fin n ↪ AddChar (Fin D → ZMod L) ℂ),
      (δ / (4 * Real.pi * H)) ^ (D - 1) * (w / (8 * Real.pi * H)) * (L : ℝ) ^ D ≤ n ∧
        ∀ y, ∃ k : Fin D → ℝ, F k ∈ Set.Icc u (u + w) ∧
          ∀ μ, χ y (Pi.single μ 1) = Complex.exp (Complex.I * k μ) := by
  cases D with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ D =>
    let c := 2 * Real.pi / L
    have hL : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
    have hc : 0 < c := by unfold c; positivity
    have he : c * L = 2 * Real.pi := div_mul_cancel₀ _ hL.ne'
    have h₁ : H * c ≤ w / 2 := by
      apply le_of_mul_le_mul_right _ hL
      rw [mul_assoc, he]
      linarith only [hw]
    have h₂ : H * c ≤ δ := by linarith only [h₁, hu, hv]
    let R := ⌊δ / (H * c)⌋₊
    let S := ⌊(w / 2) / (H * c)⌋₊
    have h₃ : 1 ≤ δ / (H * c) := (one_le_div (by positivity)).2 h₂
    have h₄ : 1 ≤ (w / 2) / (H * c) := (one_le_div (by positivity)).2 h₁
    have hR : H * (c * R) ≤ δ := by
      rw [← mul_assoc]
      exact (le_div_iff₀' (mul_pos hH hc)).1 (Nat.floor_le (zero_le_one.trans h₃))
    have hS : H * (c * S) ≤ w / 2 := by
      rw [← mul_assoc]
      exact (le_div_iff₀' (mul_pos hH hc)).1 (Nat.floor_le (zero_le_one.trans h₄))
    obtain ⟨χ, hχ⟩ := grid_samples hH hl hr hc he hu hv hR hS
    let Y := (Fin D → Fin R) × Fin S
    refine ⟨Fintype.card Y, (Fintype.equivFin Y).symm.toEmbedding.trans χ, ?_,
      fun i ↦ hχ ((Fintype.equivFin Y).symm i)⟩
    have ht : (0 : ℝ) ≤ δ / (H * c) / 2 := half_pos (zero_lt_one.trans_le h₃) |>.le
    have hs : (0 : ℝ) ≤ (w / 2) / (H * c) / 2 := half_pos (zero_lt_one.trans_le h₄) |>.le
    simp only [Y, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
      Nat.cast_mul, Nat.cast_pow, Nat.succ_sub_one]
    refine le_trans (le_of_eq ?_) (mul_le_mul (pow_le_pow_left₀ ht (half_le_natFloor h₃) D)
      (half_le_natFloor h₄) hs (by positivity))
    rw [pow_succ, show δ / (H * c) / 2 = δ / (4 * Real.pi * H) * L by
      unfold c; field_simp; ring, mul_pow]
    unfold c
    field_simp
    ring

end LGT
