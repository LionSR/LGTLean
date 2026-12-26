/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.ReflectedTrace
import LGTLean.Models.YangMills.TorusHalves

/-!
# Staggered hopping amplitudes with antiperiodic boundary conditions, and their reflections

The hopping amplitudes `LGT.YangMills.staggeredHopping θ` on the torus `(ℤ/L)^D`, with coordinates
`0 ≤ x_μ < L`, are

`t(x, ν) = θ (-1)^{x_1 + … + x_{ν-1}} · (-1 if x_ν = L - 1, else 1)`,

the staggered signs, with the flux `π` through every square, and antiperiodic boundary conditions in
all directions. For `4 ∣ L` and `θ ≥ 0` they satisfy the conditions of
`LGT.YangMills.LatticeReflection.trace_exp_nonneg` for every reflection of the torus, with the
phases `ζ_x = i ε_x` of the vertices (`LGT.YangMills.reflectionSign`):
`LGT.YangMills.staggeredHopping_reflected` for the links of the halves,
`LGT.YangMills.outAmplitude_staggeredHopping` for the cut ones. The condition `4 ∣ L` is used only
for the cut links.
-/

open Function

noncomputable section

namespace LGT

namespace YangMills

variable {D L : ℕ} [NeZero L]

/-! ### The parity of a coordinate -/

/-- The sign of the parity of a coordinate. -/
def paritySign (u : ZMod L) : ℝ := (-1) ^ u.val

omit [NeZero L] in
theorem paritySign_mul_self (u : ZMod L) : paritySign u * paritySign u = 1 := by
  rw [paritySign, ← mul_pow]
  norm_num

theorem paritySign_add (hL : 2 ∣ L) (u v : ZMod L) :
    paritySign (u + v) = paritySign u * paritySign v := by
  rw [paritySign, paritySign, paritySign, ← pow_add, ZMod.val_add, neg_one_pow_eq_pow_mod_two,
    Nat.mod_mod_of_dvd _ hL, ← neg_one_pow_eq_pow_mod_two]

theorem paritySign_one (hL : 2 ∣ L) : paritySign (1 : ZMod L) = -1 := by
  have h := NeZero.ne L
  have : Fact (1 < L) := ⟨by omega⟩
  rw [paritySign, ZMod.val_one, pow_one]

theorem paritySign_reflect (hL : 2 ∣ L) (c u : ZMod L) :
    paritySign (2 * c + 1 - u) = -paritySign u := by
  have h1 : paritySign (2 * c + 1 - u) * paritySign u = -1 := by
    rw [← paritySign_add hL, sub_add_cancel, paritySign_add hL, two_mul, paritySign_add hL,
      paritySign_mul_self, paritySign_one hL, one_mul]
  have h2 := paritySign_mul_self u
  linear_combination paritySign u * h1 - paritySign (2 * c + 1 - u) * h2

/-- **The staggered sign** `(-1)^{x_1 + … + x_{ν-1}}`. -/
def staggeredSign (ν : Fin D) (x : Fin D → ZMod L) : ℝ := (-1) ^ ∑ μ ∈ Finset.Iio ν, (x μ).val

omit [NeZero L] in
theorem staggeredSign_eq_prod (ν : Fin D) (x : Fin D → ZMod L) :
    staggeredSign ν x = ∏ μ ∈ Finset.Iio ν, paritySign (x μ) :=
  (Finset.prod_pow_eq_pow_sum _ _ _).symm

omit [NeZero L] in
theorem staggeredSign_mul_self (ν : Fin D) (x : Fin D → ZMod L) :
    staggeredSign ν x * staggeredSign ν x = 1 := by
  rw [staggeredSign, ← mul_pow]
  norm_num

omit [NeZero L] in
/-- A change of the parity of one coordinate. -/
theorem staggeredSign_update {ν j : Fin D} (x : Fin D → ZMod L) {u : ZMod L}
    (hu : paritySign u = -paritySign (x j)) :
    staggeredSign ν (update x j u) = if j < ν then -staggeredSign ν x else staggeredSign ν x := by
  rw [staggeredSign_eq_prod, staggeredSign_eq_prod]
  split_ifs with h
  · have hj : j ∈ Finset.Iio ν := Finset.mem_Iio.2 h
    rw [← Finset.mul_prod_erase _ _ hj, ← Finset.mul_prod_erase _ (fun μ ↦ paritySign (x μ)) hj,
      update_self, hu, neg_mul]
    congr 2
    exact Finset.prod_congr rfl fun μ hμ ↦ by rw [update_of_ne (Finset.ne_of_mem_erase hμ)]
  · refine Finset.prod_congr rfl fun μ hμ ↦ ?_
    rw [update_of_ne]
    rintro rfl
    exact h (Finset.mem_Iio.1 hμ)

omit [NeZero L] in
theorem torusStep_eq_update (μ : Fin D) (x : Fin D → ZMod L) :
    torusStep μ x = update x μ (x μ + 1) := by
  funext j
  by_cases hj : j = μ
  · subst hj
    simp [torusStep]
  · simp [torusStep, hj]

theorem staggeredSign_step (hL : 2 ∣ L) (ν μ : Fin D) (x : Fin D → ZMod L) :
    staggeredSign ν (torusStep μ x) =
      if μ < ν then -staggeredSign ν x else staggeredSign ν x := by
  rw [torusStep_eq_update, staggeredSign_update]
  rw [paritySign_add hL, paritySign_one hL, mul_neg_one]

theorem staggeredSign_reflect (hL : 2 ∣ L) (ν i : Fin D) (c : ZMod L) (x : Fin D → ZMod L) :
    staggeredSign ν (reflectVertex i c x) =
      if i < ν then -staggeredSign ν x else staggeredSign ν x :=
  staggeredSign_update _ (paritySign_reflect hL c _)

/-! ### The boundary condition -/

/-- The sign of an antiperiodic boundary condition: `-1` on the links from `L - 1` to `0`. -/
def seamSign (u : ZMod L) : ℝ := if u.val = L - 1 then -1 else 1

/-- The sign that moves the antiperiodic boundary condition to the reflected links: `1` before the
coordinate `0`, and `-1` from there on, counted from the beginning of the half. -/
def windSign (c : ZMod L) (k : ℕ) : ℝ := if (c + 1).val + k < L then 1 else -1

omit [NeZero L] in
theorem windSign_mul_self (c : ZMod L) (k : ℕ) : windSign c k * windSign c k = 1 := by
  rw [windSign]
  split_ifs <;> norm_num

theorem seamSign_eq (c u : ZMod L) : seamSign u =
    windSign c (u - (c + 1)).val * windSign c ((u - (c + 1)).val + 1) := by
  have h1 : u.val = ((c + 1).val + (u - (c + 1)).val) % L := by
    rw [← ZMod.val_add, add_sub_cancel]
  have h2 := ZMod.val_lt (c + 1)
  have h3 := ZMod.val_lt (u - (c + 1))
  have h4 : u.val = if (c + 1).val + (u - (c + 1)).val < L then (c + 1).val + (u - (c + 1)).val
      else (c + 1).val + (u - (c + 1)).val - L := by
    rw [h1]
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  simp only [seamSign, windSign]
  split_ifs at h4 ⊢ <;> first | omega | norm_num

/-- **The staggered hopping amplitudes with antiperiodic boundary conditions**:
`t(x, ν) = θ (-1)^{x_1 + … + x_{ν-1}}`, with a further sign on the links from `x_ν = L - 1` to
`x_ν = 0`. -/
def staggeredHopping (θ : ℝ) (e : (Fin D → ZMod L) × Fin D) : ℂ :=
  ((θ * staggeredSign e.2 e.1 * seamSign (e.1 e.2) : ℝ) : ℂ)

omit [NeZero L] in
theorem star_staggeredHopping (θ : ℝ) (e : (Fin D → ZMod L) × Fin D) :
    star (staggeredHopping θ e) = staggeredHopping θ e := Complex.conj_ofReal _

omit [NeZero L] in
theorem norm_staggeredHopping {θ : ℝ} (hθ : 0 ≤ θ) (e : (Fin D → ZMod L) × Fin D) :
    ‖staggeredHopping θ e‖ = θ := by
  have h1 : |staggeredSign e.2 e.1| = 1 := by rw [staggeredSign, abs_pow]; norm_num
  have h2 : |seamSign (e.1 e.2)| = 1 := by rw [seamSign]; split_ifs <;> norm_num
  rw [staggeredHopping, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, h1, h2, mul_one,
    mul_one, abs_of_nonneg hθ]

/-! ### The reflection -/

variable (i : Fin D) (c : ZMod L)

/-- The sign of a vertex for the reflection, as a function of its distance from the beginning of the
half. -/
def heightSign (k : ℕ) : ℝ := (-1) ^ k * (windSign c k * windSign c (L - 1 - k))

/-- **The signs of the vertices for the reflection.** -/
def reflectionSign (x : Fin D → ZMod L) : ℝ :=
  staggeredSign i x * heightSign c (x i - (c + 1)).val

omit [NeZero L] in
theorem heightSign_mul_self (k : ℕ) : heightSign c k * heightSign c k = 1 := by
  have h1 : ((-1 : ℝ) ^ k) * (-1) ^ k = 1 := by rw [← mul_pow]; norm_num
  have h2 := windSign_mul_self c k
  have h3 := windSign_mul_self c (L - 1 - k)
  rw [heightSign]
  linear_combination (windSign c k * windSign c k * (windSign c (L - 1 - k) *
    windSign c (L - 1 - k))) * h1 + windSign c (L - 1 - k) * windSign c (L - 1 - k) * h2 + h3

omit [NeZero L] in
theorem reflectionSign_mul_self (x : Fin D → ZMod L) :
    reflectionSign i c x * reflectionSign i c x = 1 := by
  have h1 := staggeredSign_mul_self i x
  have h2 := heightSign_mul_self c (x i - (c + 1)).val
  rw [reflectionSign]
  linear_combination heightSign c (x i - (c + 1)).val * heightSign c (x i - (c + 1)).val * h1 + h2

/-- The signs at the ends of a link in another direction. -/
theorem reflectionSign_step_ne (hL : 2 ∣ L) {ν : Fin D} (hν : ν ≠ i) (x : Fin D → ZMod L) :
    reflectionSign i c x * reflectionSign i c (torusStep ν x) = if ν < i then -1 else 1 := by
  have h1 : (torusStep ν x) i = x i := by simp [torusStep, Pi.single_eq_of_ne hν.symm]
  have h2 := reflectionSign_mul_self i c x
  have h3 : reflectionSign i c (torusStep ν x) =
      if ν < i then -reflectionSign i c x else reflectionSign i c x := by
    rw [reflectionSign, h1, staggeredSign_step hL, reflectionSign]
    split_ifs
    · rw [neg_mul]
    · rfl
  rw [h3]
  split_ifs
  · rw [mul_neg, h2]
  · exact h2

/-- The signs at the ends of a link of the half in the direction `i`. -/
theorem reflectionSign_step_same (hL : 2 ∣ L) {x : Fin D → ZMod L}
    (hx : torusStep i x ∈ halfTorus i c) (hx0 : x ∈ halfTorus i c) :
    -(reflectionSign i c x * reflectionSign i c (torusStep i x)) =
      seamSign (x i) * seamSign ((reflectVertex i c (torusStep i x)) i) := by
  have h1 : (torusStep i x) i - (c + 1) = x i - (c + 1) + 1 := by
    simp [torusStep]
    ring
  have h2 : (reflectVertex i c (torusStep i x)) i - (c + 1) = -1 - (x i - (c + 1) + 1) := by
    simp [torusStep, reflectVertex]
    ring
  simp only [halfTorus, Set.mem_ofPred_eq] at hx hx0
  have h3 := ZMod.val_lt (x i - (c + 1))
  have h4 := val_add_one' (x i - (c + 1))
  rw [h1] at hx
  rw [ite_eq_right (by omega)] at h4
  rw [seamSign_eq c (x i), seamSign_eq c ((reflectVertex i c (torusStep i x)) i), h2,
    val_neg_one_sub, reflectionSign, reflectionSign, h1, staggeredSign_step hL,
    ite_eq_right (lt_irrefl i), heightSign, heightSign, h4]
  set k := (x i - (c + 1)).val
  have h5 : L - 1 - (k + 1) + 1 = L - 1 - k := by omega
  rw [h5]
  have h6 := staggeredSign_mul_self i x
  have h7 : ((-1 : ℝ) ^ k) * (-1) ^ k = 1 := by rw [← mul_pow]; norm_num
  rw [pow_succ]
  linear_combination (windSign c k * windSign c (L - 1 - k) * windSign c (k + 1) *
    windSign c (L - 1 - (k + 1))) * ((-1 : ℝ) ^ k * (-1) ^ k * h6 + h7)

/-- The phases of the vertices for the reflection. -/
def reflectionPhase (v : HalfVertex (L := L) i c) : ℂ :=
  Complex.I * ((reflectionSign i c v.val : ℝ) : ℂ)

omit [NeZero L] in
theorem star_reflectionPhase (v : HalfVertex (L := L) i c) :
    star (reflectionPhase i c v) = -reflectionPhase i c v := by
  simp [reflectionPhase]

omit [NeZero L] in
theorem reflectionPhase_mul (v w : HalfVertex (L := L) i c) : reflectionPhase i c v *
    reflectionPhase i c w = ((-(reflectionSign i c v.val * reflectionSign i c w.val) : ℝ) : ℂ) := by
  rw [reflectionPhase, reflectionPhase]
  push_cast
  linear_combination ((reflectionSign i c v.val : ℂ) * (reflectionSign i c w.val : ℂ)) *
    Complex.I_mul_I

omit [NeZero L] in
theorem star_mul_reflectionPhase (v : HalfVertex (L := L) i c) :
    star (reflectionPhase i c v) * reflectionPhase i c v = 1 := by
  rw [star_reflectionPhase, neg_mul, reflectionPhase_mul, reflectionSign_mul_self]
  norm_num

/-- **The amplitudes of the mirror images of the links.** -/
theorem staggeredHopping_reflected (hL : 2 ∣ L) (θ : ℝ) (e : HalfLink (L := L) i c) :
    staggeredHopping θ ((torusReflection i c hL).link (.inr (.inr e))) =
      if (torusReflection i c hL).flip e then
        -(reflectionPhase i c ((torusReflection i c hL).src e) *
            star (reflectionPhase i c ((torusReflection i c hL).dst e))) *
          star (staggeredHopping θ ((torusReflection i c hL).link (.inl e))) else
        -(star (reflectionPhase i c ((torusReflection i c hL).src e)) *
            reflectionPhase i c ((torusReflection i c hL).dst e)) *
          staggeredHopping θ ((torusReflection i c hL).link (.inl e)) := by
  have h1 : (torusReflection i c hL).link (.inl e) = e.val := rfl
  have h2 : (torusReflection i c hL).link (.inr (.inr e)) = reflectCell i c (· = i) e.val := rfl
  have h3 : ((torusReflection i c hL).src e).val = e.val.1 := rfl
  have h4 : ((torusReflection i c hL).dst e).val = torusStep e.val.2 e.val.1 := rfl
  have h5 : (torusReflection i c hL).flip e = decide (e.val.2 = i) := rfl
  rw [h1, h2, h5, star_staggeredHopping, star_reflectionPhase, star_reflectionPhase]
  simp only [mul_neg, neg_mul, neg_neg]
  rw [reflectionPhase_mul, h3, h4, ite_self]
  rw [staggeredHopping, staggeredHopping, ← Complex.ofReal_mul]
  congr 1
  have hm := e.step_mem
  obtain ⟨⟨x, ν⟩, hx, hx2⟩ := e
  simp only [reflectCell] at hm hx ⊢
  by_cases hν : ν = i
  · subst hν
    rw [ite_eq_left rfl, reflectionSign_step_same _ c hL hm hx, staggeredSign_reflect hL,
      ite_eq_right (lt_irrefl _), staggeredSign_step hL, ite_eq_right (lt_irrefl _)]
    have h6 : seamSign (x ν) * seamSign (x ν) = 1 := by
      rw [seamSign]
      split_ifs <;> norm_num
    linear_combination -(θ * staggeredSign ν x *
      seamSign ((reflectVertex ν c (torusStep ν x)) ν)) * h6
  · rw [ite_eq_right hν, reflectionSign_step_ne i c hL hν, staggeredSign_reflect hL]
    have h6 : (reflectVertex i c x) ν = x ν := by simp [reflectVertex, hν]
    rw [h6]
    rcases lt_or_gt_of_ne hν with h | h
    · rw [ite_eq_right h.not_gt, ite_eq_left h]
      ring
    · rw [ite_eq_left h, ite_eq_right h.not_gt]
      ring

/-- **The amplitudes of the cut links**, for `4 ∣ L`. -/
theorem outAmplitude_staggeredHopping (hL4 : 4 ∣ L) (θ : ℝ) (q : CutLink (L := L) i c) :
    (torusReflection i c ((by norm_num : 2 ∣ 4).trans hL4)).outAmplitude (staggeredHopping θ) q =
      -(((-1 : ℝ) : ℂ) * (θ : ℂ) * Complex.I) * reflectionPhase i c
        ((torusReflection i c ((by norm_num : 2 ∣ 4).trans hL4)).foot q) := by
  have hL : 2 ∣ L := (by norm_num : 2 ∣ 4).trans hL4
  have h1 : (torusReflection i c hL).outAmplitude (staggeredHopping θ) q =
      staggeredHopping θ q.val := by
    rw [LatticeReflection.outAmplitude]
    split_ifs
    · exact star_staggeredHopping _ _
    · rfl
  have h2 : (torusReflection i c hL).foot q = cutFoot i c q := rfl
  have h3 : -(((-1 : ℝ) : ℂ) * (θ : ℂ) * Complex.I) * reflectionPhase i c (cutFoot i c q) =
      ((-(θ * reflectionSign i c (cutFoot i c q).val) : ℝ) : ℂ) := by
    rw [reflectionPhase]
    push_cast
    linear_combination ((θ : ℂ) * (reflectionSign i c (cutFoot i c q).val : ℂ)) * Complex.I_mul_I
  rw [h1, h2, h3, staggeredHopping]
  congr 1
  obtain ⟨⟨x, ν⟩, hν, hcut⟩ := q
  have hν' : ν = i := hν
  subst hν'
  simp only at hcut ⊢
  have h4 : (torusStep ν x) ν - (c + 1) = x ν - (c + 1) + 1 := by
    simp [torusStep]
    ring
  have h5 := ZMod.val_lt (x ν - (c + 1))
  have h6 := val_add_one' (x ν - (c + 1))
  have hL0 := NeZero.ne L
  have hm : x ∈ halfTorus ν c ↔ (x ν - (c + 1)).val < L / 2 := Iff.rfl
  have hm' : torusStep ν x ∈ halfTorus ν c ↔ (x ν - (c + 1) + 1).val < L / 2 := by
    rw [← h4]
    rfl
  have h7 := windSign_mul_self c
  by_cases hx : x ∈ halfTorus ν c
  · -- the cut in the middle
    have hk : (x ν - (c + 1)).val + 1 = L / 2 := by
      have h8 := hm.1 hx
      by_contra h9
      refine hcut ⟨fun _ ↦ hx, fun _ ↦ hm'.2 ?_⟩
      rw [h6, ite_eq_right (by omega)]
      omega
    have h8 : (cutFoot ν c ⟨(x, ν), hν, hcut⟩).val = x := by simp [cutFoot, hx]
    rw [h8, reflectionSign, heightSign, seamSign_eq c (x ν)]
    have h9 : L - 1 - (x ν - (c + 1)).val = (x ν - (c + 1)).val + 1 := by omega
    have h10 : ((-1 : ℝ) ^ (x ν - (c + 1)).val) = -1 := by
      refine Odd.neg_one_pow ?_
      rw [Nat.odd_iff]
      omega
    rw [h9, h10]
    ring
  · -- the cut at the beginning
    have hk : (x ν - (c + 1)).val = L - 1 := by
      by_contra h9
      refine hcut ⟨fun h ↦ (hx (hm.2 ?_)).elim, fun h ↦ (hx h).elim⟩
      have h8 := hm'.1 h
      rw [h6, ite_eq_right h9] at h8
      omega
    have h8 : (cutFoot ν c ⟨(x, ν), hν, hcut⟩).val = torusStep ν x := by simp [cutFoot, hx]
    rw [h8, reflectionSign, h4, h6, ite_eq_left hk, staggeredSign_step hL,
      ite_eq_right (lt_irrefl _), heightSign, seamSign_eq c (x ν), hk]
    have h9 : windSign c 0 = 1 := by
      rw [windSign, ite_eq_left (by simpa using ZMod.val_lt (c + 1))]
    have h10 : windSign c (L - 1 + 1) = -1 := by
      rw [windSign, ite_eq_right (by omega)]
    rw [h9, h10, pow_zero, Nat.sub_zero]
    ring

end YangMills

end LGT

end
