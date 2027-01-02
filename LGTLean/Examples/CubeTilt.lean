/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CubeChains

/-!
# The change of the field for histories with many cubes in one phase

The closed histories of `LGTLean/Gauge/Lattices/HypercubicBadCubes.lean` on the torus `(ℤ/2ℓ)^d`,
and the histories of events of the theory in two fields.

* `LGT.Hypercubic.alignedCount`: the number of the pairs of an aligned link and a step.
* `LGT.Hypercubic.histWeight_tilt`: **the weights for two values of the field differ by the
  exponential of this number.**
* `LGT.Hypercubic.le_alignedCount`, `LGT.Hypercubic.alignedCount_le`: `N` cubes in the Higgs phase
  during a slab of `r` steps contain at least `d r N` aligned pairs, and `N` confined ones at least
  `d r N` pairs that are not aligned. For this only the `d` links that begin at the lowest vertex of
  the cube are used, and these are different for different cubes.
* `LGT.Hypercubic.sum_inPhase_le`: **the weight of the histories with at least `N` half slabs of
  cubes that are confined for the field `h`** is at most the total weight of the closed histories
  for the field `h - λ`, times `e^{σ λ d ((2ℓ)^d 2 m - N)}`; for the Higgs phase it is that for the
  field `h + λ`, times `e^{-σ λ d N}`.
-/

open Finset Function

noncomputable section

namespace LGT.Hypercubic

open GroupElement EventHistory MatterVariables ReflectedCells HistoryCells

variable {G : Type*} [Group G] {d ℓ m r : ℕ} [NeZero ℓ] [NeZero m] [NeZero r]

/-! ### Closed histories -/

open scoped Classical in
/-- The number of the pairs of an aligned link and a step. -/
def alignedCount (g : Hist G d ℓ m r) : ℝ :=
  ∑ t, ∑ e : Link (2 * ℓ) d,
    if (squares (2 * ℓ) d).Aligned e (ReflectedCells.conf g t) then 1 else 0

/-- **The change of the field of the aligned links.** -/
theorem histWeight_tilt (x y b u u' : ℝ) (g : Hist G d ℓ m r) :
    histWeight x y b (Real.exp u) g =
      histWeight x y b (Real.exp u') g * Real.exp ((u - u') * alignedCount g) := by
  classical
  have h1 : ∀ U : Link (2 * ℓ) d ⊕ (Fin d → ZMod (2 * ℓ)) → G,
      ∏ p, conFactor (squares (2 * ℓ) d).Sat (byType b (Real.exp u)) U p =
        (∏ p, conFactor (squares (2 * ℓ) d).Sat (byType b (Real.exp u')) U p) *
          Real.exp ((u - u') * ∑ e, if (squares (2 * ℓ) d).Aligned e U then 1 else 0) := fun U ↦ by
    rw [Fintype.prod_sum_type, Fintype.prod_sum_type, mul_assoc, mul_sum, Real.exp_sum,
      ← prod_mul_distrib]
    congr 1
    refine prod_congr rfl fun e _ ↦ ?_
    change (if (squares (2 * ℓ) d).Aligned e U then Real.exp u else 1) =
      (if (squares (2 * ℓ) d).Aligned e U then Real.exp u' else 1) * _
    split_ifs
    · rw [← Real.exp_add]
      congr 1
      ring
    · simp
  simp only [histWeight, ReflectedCells.weight, h1, alignedCount]
  rw [mul_sum, Real.exp_sum, ← prod_mul_distrib]
  exact prod_congr rfl fun t _ ↦ by ring

/-- **Pairs of a link and a step in given cubes**: the links that begin at the lowest vertex. -/
theorem card_mul_le_sum {F : Link (2 * ℓ) d → ZMod (2 * m * r) → ℝ} (hF : ∀ e t, 0 ≤ F e t)
    (B : Finset ((Fin d → ZMod (2 * ℓ)) × ZMod (2 * m)))
    (hB : ∀ c ∈ B, ∀ μ, ∀ j < r, 1 ≤ F (c.1, μ) (slabStart m r c.2 + (j : ℕ))) :
    d * r * #B ≤ ∑ t, ∑ e, F e t := by
  have h1 : ∑ t, ∑ e, F e t = ∑ c : (Fin d → ZMod (2 * ℓ)) × ZMod (2 * m), ∑ j ∈ range r, ∑ μ,
      F (c.1, μ) (slabStart m r c.2 + (j : ℕ)) := by
    rw [← sum_slab fun t ↦ ∑ e, F e t, Fintype.sum_prod_type_right]
    refine sum_congr rfl fun n _ ↦ ?_
    rw [sum_comm (s := univ)]
    exact sum_congr rfl fun j _ ↦
      Fintype.sum_prod_type fun e : Link (2 * ℓ) d ↦ F e (slabStart m r n + (j : ℕ))
  have h2 : ∑ _c ∈ B, (d * r : ℝ) ≤ ∑ c ∈ B, ∑ j ∈ range r, ∑ μ : Fin d,
      F (c.1, μ) (slabStart m r c.2 + (j : ℕ)) := sum_le_sum fun c hc ↦ by
    have h3 : ∑ j ∈ range r, ∑ _μ : Fin d, (1 : ℝ) = d * r := by
      simp only [sum_const, nsmul_eq_mul, mul_one, card_univ, Fintype.card_fin, card_range]
      ring
    rw [← h3]
    exact sum_le_sum fun j hj ↦ sum_le_sum fun μ _ ↦ hB c hc μ j (mem_range.1 hj)
  rw [sum_const, nsmul_eq_mul, mul_comm] at h2
  rw [h1]
  exact h2.trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun c _ _ ↦
    sum_nonneg fun j _ ↦ sum_nonneg fun μ _ ↦ hF _ _)

omit [NeZero m] [NeZero r] in
/-- The links at the lowest vertex of a cube in one phase. -/
theorem InPhase.aligned_iff {hd : 2 ≤ d} {g : Hist G d ℓ m r}
    {c : (Fin d → ZMod (2 * ℓ)) × ZMod (2 * m)} {κ : Bool}
    (h : InPhase hd r (phaseOf κ) c.1 (ReflectedCells.slab g c.2)) (μ : Fin d) {j : ℕ}
    (hj : j ≤ r) : (squares (2 * ℓ) d).Aligned (c.1, μ)
      (ReflectedCells.conf g (slabStart m r c.2 + (j : ℕ))) ↔ κ = true := by
  refine (aligned_iff_phase h (e := (c.1, μ)) ⟨rfl, fun _ _ ↦ near_self _⟩ hj).trans ?_
  cases κ <;> simp [phaseOf]

/-- Cubes in the Higgs phase. -/
theorem le_alignedCount {hd : 2 ≤ d} (g : Hist G d ℓ m r)
    (B : Finset ((Fin d → ZMod (2 * ℓ)) × ZMod (2 * m)))
    (hB : ∀ c ∈ B, InPhase hd r (phaseOf true) c.1 (ReflectedCells.slab g c.2)) :
    d * r * #B ≤ alignedCount g := by
  classical
  refine card_mul_le_sum (fun e t ↦ by split_ifs <;> norm_num) B fun c hc μ j hj ↦ ?_
  rw [ite_eq_left (((hB c hc).aligned_iff μ hj.le).2 rfl)]

/-- Confined cubes. -/
theorem alignedCount_le {hd : 2 ≤ d} (g : Hist G d ℓ m r)
    (B : Finset ((Fin d → ZMod (2 * ℓ)) × ZMod (2 * m)))
    (hB : ∀ c ∈ B, InPhase hd r (phaseOf false) c.1 (ReflectedCells.slab g c.2)) :
    alignedCount g ≤ d * r * ((2 * ℓ) ^ d * (2 * m) - #B) := by
  classical
  have h1 := card_mul_le_sum (F := fun e t ↦ if (squares (2 * ℓ) d).Aligned e
    (ReflectedCells.conf g t) then 0 else 1) (fun e t ↦ by split_ifs <;> norm_num) B
      fun c hc μ j hj ↦ by
        rw [ite_eq_right fun h ↦ absurd (((hB c hc).aligned_iff μ hj.le).1 h) (by simp)]
  have h2 : alignedCount g + ∑ t : ZMod (2 * m * r), ∑ e : Link (2 * ℓ) d,
      (if (squares (2 * ℓ) d).Aligned e (ReflectedCells.conf g t) then (0 : ℝ) else 1) =
        2 * m * r * ((2 * ℓ) ^ d * d) := by
    rw [alignedCount, ← sum_add_distrib]
    have h3 : ∀ t : ZMod (2 * m * r), (∑ e : Link (2 * ℓ) d, if (squares (2 * ℓ) d).Aligned e
        (ReflectedCells.conf g t) then (1 : ℝ) else 0) + ∑ e : Link (2 * ℓ) d,
          (if (squares (2 * ℓ) d).Aligned e (ReflectedCells.conf g t) then (0 : ℝ) else 1) =
            (2 * ℓ) ^ d * d := fun t ↦ by
      rw [← sum_add_distrib, sum_congr rfl fun e _ ↦ (by split_ifs <;> norm_num :
        ((if (squares (2 * ℓ) d).Aligned e (ReflectedCells.conf g t) then (1 : ℝ) else 0) +
          if (squares (2 * ℓ) d).Aligned e (ReflectedCells.conf g t) then (0 : ℝ) else 1) = 1)]
      simp only [sum_const, card_univ, Fintype.card_prod, Fintype.card_fun, ZMod.card,
        Fintype.card_fin, nsmul_eq_mul, mul_one]
      push_cast
      ring
    rw [sum_congr rfl fun t _ ↦ h3 t, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
    push_cast
    ring
  linarith

/-- **The weight of a closed history with many cubes in one phase**, by that for another value of
the field: smaller for confinement, and larger for the Higgs phase. -/
theorem slabWeight_le_of_phase [Fintype G] {hd : 2 ≤ d} {σ a b J h lam : ℝ} (hσ : 0 ≤ σ)
    (ha : 0 ≤ a) (hJ : 0 ≤ J) (hlam : 0 ≤ lam) (κ : Bool) {g : Hist G d ℓ m r}
    {B : Finset ((Fin d → ZMod (2 * ℓ)) × ZMod (2 * m))}
    (hB : ∀ c ∈ B, InPhase hd r (phaseOf κ) c.1 (ReflectedCells.slab g c.2)) {N : ℕ}
    (hN : (N : ℝ) ≤ #B) :
    slabWeight σ a b J h g ≤ slabWeight σ a b J (h + bif κ then lam else -lam) g *
      Real.exp (σ * lam * d * ((bif κ then 0 else (2 * ℓ) ^ d * (2 * m : ℝ)) - N)) := by
  classical
  have hr1 : (0 : ℝ) < r := Nat.cast_pos.2 (NeZero.pos r)
  have h0 := slabWeight_nonneg (b := b) (h := h + bif κ then lam else -lam) hσ ha hJ g
  rw [slabWeight, histWeight_tilt _ _ _ _ (σ * (h + bif κ then lam else -lam) / r)]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) h0
  have hσl : 0 ≤ σ * lam := mul_nonneg hσ hlam
  have hσd : 0 ≤ σ * lam * d := by positivity
  cases κ with
  | false =>
    have h4 := alignedCount_le g B hB
    have h5 : σ * h / r - σ * (h + -lam) / r = σ * lam / r := by ring
    simp only [Bool.cond_false]
    rw [h5]
    calc _ ≤ σ * lam / r * (d * r * ((2 * ℓ) ^ d * (2 * m : ℝ) - #B)) :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = σ * lam * d * ((2 * ℓ) ^ d * (2 * m : ℝ) - #B) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hσd
  | true =>
    have h4 := le_alignedCount g B hB
    have h5 : σ * h / r - σ * (h + lam) / r = -(σ * lam / r) := by ring
    simp only [Bool.cond_true]
    rw [h5, zero_sub, neg_mul, mul_neg, neg_le_neg_iff]
    calc _ ≤ σ * lam * d * #B := mul_le_mul_of_nonneg_left hN hσd
      _ = σ * lam / r * (d * r * #B) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h4 (by positivity)

/-! ### Histories of events -/

variable [Fintype G]

/-- The cubes of a history of events that are in one phase in the first half of a slab. -/
def EventPhase (hd : 2 ≤ d) {M₀ : ℕ} (x : CubeHistory G d ℓ (steps (M₀ + 1) r)) (κ : Bool)
    (c : (Fin d → ZMod (2 * ℓ)) × Fin (M₀ + 1 + 1)) : Prop :=
  InPhase hd r (phaseOf κ) c.1 fun j ↦
    eventPath (hypercubicTorus (2 * ℓ) d) x (r * (2 * (c.2 : ℕ)) + j)

omit [NeZero r] [Fintype G] in
/-- The phase depends on the configurations in the slab only. -/
theorem inPhase_congr {hd : 2 ≤ d} {τ : Phase} {b : Fin d → ZMod (2 * ℓ)}
    {s s' : ℕ → Link (2 * ℓ) d ⊕ (Fin d → ZMod (2 * ℓ)) → G} (h : ∀ j ≤ r, s j = s' j) :
    InPhase hd r τ b s ↔ InPhase hd r τ b s' := by
  have key : ∀ {s s' : ℕ → Link (2 * ℓ) d ⊕ (Fin d → ZMod (2 * ℓ)) → G},
      (∀ j ≤ r, s j = s' j) → InPhase hd r τ b s → InPhase hd r τ b s' := fun h h1 ↦
    ⟨fun t h0 ht ↦ by rw [← h t ht, ← h 0 (Nat.zero_le r)]; exact h1.1 t h0 ht, by
      rw [← h r le_rfl, ← h 0 (Nat.zero_le r)]; exact h1.2⟩
  exact ⟨key h, key fun j hj ↦ (h j hj).symm⟩

-- the instance of the finite set of the paths is a large term
set_option synthInstance.maxSize 1000 in
open scoped Classical in
/-- **The weight of the histories with many cubes in one phase**, by the closed histories for
another value of the field: smaller for confinement, and larger for the Higgs phase. -/
theorem sum_inPhase_le {hd : 2 ≤ d} {σ a b J h lam : ℝ} (hσ : 0 ≤ σ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hJ : 0 ≤ J) (hh : 0 ≤ h) (hlam : 0 ≤ lam) (κ : Bool) (M₀ N : ℕ) :
    joint G d ℓ σ a J * ∑ x : CubeHistory G d ℓ (steps (M₀ + 1) r),
        (if N ≤ #{c | EventPhase hd x κ c} then eventWeight ((r : ℝ)⁻¹ * σ) a b J h x else 0) ≤
      (∑ g : Hist G d ℓ (M₀ + 3) r, slabWeight σ a b J (h + bif κ then lam else -lam) g) *
        Real.exp (σ * lam * d *
          ((bif κ then 0 else (2 * ℓ) ^ d * (2 * ((M₀ + 3 : ℕ) : ℝ))) - N)) := by
  classical
  set n := steps (M₀ + 1) r with hn
  have hbox : ∀ c : Fin (M₀ + 1 + 1), ∀ j ≤ r, min (r * (2 * (c : ℕ)) + j) n =
      r * (2 * (c : ℕ)) + j := fun c j hj ↦ min_eq_left (by
    have h1 : r * (2 * ((c : ℕ) + 1)) ≤ r * (2 * (M₀ + 2)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ c.isLt)
    have h2 : n = r * (2 * (M₀ + 2)) := by rw [hn, steps]; ring
    rw [mul_add, mul_add] at h1
    omega)
  let Φ : (Fin (n + 1) → Link (2 * ℓ) d ⊕ (Fin d → ZMod (2 * ℓ)) → G) → ℝ := fun γ ↦
    if N ≤ #{c : (Fin d → ZMod (2 * ℓ)) × Fin (M₀ + 1 + 1) | InPhase hd r (phaseOf κ) c.1
      fun j ↦ γ ⟨min (r * (2 * (c.2 : ℕ)) + j) n, by omega⟩} then 1 else 0
  have hΦ : ∀ γ, 0 ≤ Φ γ := fun γ ↦ by
    simp only [Φ]
    split_ifs <;> norm_num
  have h2 : ∀ s : ℕ → Link (2 * ℓ) d ⊕ (Fin d → ZMod (2 * ℓ)) → G, Φ (fun T ↦ s T) =
      if N ≤ #{c : (Fin d → ZMod (2 * ℓ)) × Fin (M₀ + 1 + 1) | InPhase hd r (phaseOf κ) c.1
        fun j ↦ s (r * (2 * (c.2 : ℕ)) + j)} then 1 else 0 := fun s ↦ by
    have h3 : ∀ c : (Fin d → ZMod (2 * ℓ)) × Fin (M₀ + 1 + 1),
        (InPhase hd r (phaseOf κ) c.1 fun j ↦ s (min (r * (2 * (c.2 : ℕ)) + j) n)) ↔
          InPhase hd r (phaseOf κ) c.1 fun j ↦ s (r * (2 * (c.2 : ℕ)) + j) := fun c ↦
      inPhase_congr fun j hj ↦ congrArg s (hbox c.2 j hj)
    simp only [Φ, h3]
  have h1 := joint_mul_sum_le (G := G) (b := b) (h := h) hσ ha hb hJ hh hΦ
  refine le_trans (le_of_eq (congrArg (joint G d ℓ σ a J * ·) (sum_congr rfl fun x _ ↦ ?_)))
    (h1.trans ?_)
  · rw [h2 fun T ↦ eventPath (hypercubicTorus (2 * ℓ) d) x T]
    unfold EventPhase
    split_ifs <;> simp
  rw [sum_mul, ← pathEquiv.sum_comp]
  refine sum_le_sum fun s _ ↦ ?_
  set g := pathEquiv s with hg
  have hw := slabWeight_nonneg (b := b) (h := h + bif κ then lam else -lam) hσ ha hJ g
  rw [h2 fun T ↦ s ((T : ℕ) : ZMod _)]
  split_ifs with h3
  swap
  · rw [mul_zero]
    exact mul_nonneg hw (Real.exp_pos _).le
  rw [mul_one]
  -- the cubes of the closed history
  let f : (Fin d → ZMod (2 * ℓ)) × Fin (M₀ + 1 + 1) ↪
      (Fin d → ZMod (2 * ℓ)) × ZMod (2 * (M₀ + 3)) :=
    ⟨fun c ↦ (c.1, ((2 * (c.2 : ℕ) : ℕ) : ZMod (2 * (M₀ + 3)))), fun c c' hc ↦ by
      have h3 := congrArg ZMod.val (Prod.mk.inj hc).2
      simp only [ZMod.val_natCast] at h3
      have := c.2.isLt
      have := c'.2.isLt
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h3
      exact Prod.ext (Prod.mk.inj hc).1 (Fin.ext (by omega))⟩
  set B := ({c : (Fin d → ZMod (2 * ℓ)) × Fin (M₀ + 1 + 1) | InPhase hd r (phaseOf κ) c.1
    fun j ↦ s ((r * (2 * (c.2 : ℕ)) + j : ℕ) : ZMod (2 * (M₀ + 3) * r))} : Finset _).map f with hBd
  refine slabWeight_le_of_phase (hd := hd) hσ ha hJ hlam κ (B := B) (fun c hc ↦ ?_) ?_
  · obtain ⟨c, hc', rfl⟩ := Finset.mem_map.1 hc
    refine (inPhase_congr fun j hj ↦ funext fun e ↦ ?_).1 (mem_filter.1 hc').2
    change s _ e = s (slabStart (M₀ + 3) r ((2 * (c.2 : ℕ) : ℕ) : ZMod (2 * (M₀ + 3))) +
      ((j : ℕ) : ZMod _)) e
    rw [slabStart_natCast]
    push_cast
    rw [mul_comm (r : ZMod (2 * (M₀ + 3) * r))]
  · rw [hBd, card_map]
    exact_mod_cast h3

end LGT.Hypercubic

end
