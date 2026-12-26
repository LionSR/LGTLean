/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.PottsOrder
import LGTLean.Net.TwoPhaseShift
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The jump of the number of ordered links in a model with many colours

The Potts model with `q` colours on the torus `(ℤ/L)^D`, `L = 4 ℓ`, `D ≥ 2`, has the weight `b^k`,
`b ≥ 1`, where `k` is the number of the links with equal spins at the ends, among the `𝒩 = D L^D`
links.

* For every `u > 0` and `q ≥ q₀(u, D)` the mixed cubes are improbable for **all** `b ≥ 1` and `L`
  (`LGT.Potts.exists_hasFewMixedCubes`).
* For every `0 < ε ≤ 1/8`, `q ≥ q₀(ε, D)` and `L ≥ L₀(q, D)` there is `b₀` between `q^{1/D} / 32`
  and `32 q^{1/D}` for which the mean of `k` is `𝒩 / 2`. If `(b / b₀)^𝒩 ≥ 16 / ε²`, the mean is at
  least `(1 - 4 ε) 𝒩`, and if `(b₀ / b)^𝒩 ≥ 16 / ε²`, it is at most `4 ε 𝒩`
  (`LGT.Potts.exists_jump`).

So the mean of `k / 𝒩` jumps from nearly zero to nearly one if `log b` changes by a constant
divided by the number of the links: the transition is of first order. The number `q₀` is not
realistic, `b₀` may depend on `L`, and nothing is proved for a small number of colours. That the
Potts model has a first-order transition for many colours is known, by the method of reflection
positivity that is used here. This file mentions no gauge theory; it belongs in QICLean.
-/

open Finset Function MeasureTheory Filter

namespace LGT

namespace Potts

variable {D L : ℕ} {X : Type*} [Fintype X] [DecidableEq X]

/-! ### Reflection positivity -/

section Kernel

variable [Nonempty X] [MeasurableSpace X] [MeasurableSingletonClass X]

/-- The kernel `A + B 1(x = y)` with `A + B / q = 1` has a square root of the same form. -/
theorem isLinkKernel_potts {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hAB : A + B * (Fintype.card X : ℝ)⁻¹ = 1) :
    IsLinkKernel (ProbabilityTheory.uniformOn (Set.univ : Set X))
      (fun x y ↦ A + B * if x = y then 1 else 0)
      (fun x y ↦ (1 - √(Fintype.card X * B) * (Fintype.card X : ℝ)⁻¹) +
        √(Fintype.card X * B) * if x = y then 1 else 0) := by
  set q : ℝ := (Fintype.card X : ℝ) with hq
  have hq0 : 0 < q := Nat.cast_pos.2 Fintype.card_pos
  set β := √(q * B) with hβ
  have hβ2 : β ^ 2 = q * B := Real.sq_sqrt (mul_nonneg hq0.le hB)
  have hint : ∀ f : X → ℝ, ∫ u, f u ∂ProbabilityTheory.uniformOn (Set.univ : Set X) =
      q⁻¹ * ∑ u, f u := fun f ↦ by
    rw [integral_fintype .of_finite, mul_sum]
    exact sum_congr rfl fun u _ ↦ by rw [uniform_real_singleton, smul_eq_mul]
  refine ⟨.of_discrete, ⟨|1 - β * q⁻¹| + β, fun x u ↦ ?_⟩, fun x y ↦ ?_, fun x y ↦ ?_, fun x ↦ ?_⟩
  · refine (abs_add_le _ _).trans (add_le_add_right ?_ _)
    split_ifs
    · rw [mul_one, abs_of_nonneg (Real.sqrt_nonneg _)]
    · rw [mul_zero, abs_zero]; exact Real.sqrt_nonneg _
  · rw [hint]
    have h1 : ∀ u : X, ((1 - β * q⁻¹) + β * if x = u then 1 else 0) *
        ((1 - β * q⁻¹) + β * if y = u then 1 else 0) = (1 - β * q⁻¹) ^ 2 +
          (1 - β * q⁻¹) * β * (if x = u then 1 else 0) +
            (1 - β * q⁻¹) * β * (if y = u then 1 else 0) +
              β ^ 2 * (if x = y then 1 else 0) * (if x = u then 1 else 0) := fun u ↦ by
      by_cases hx : x = u
      · subst hx
        by_cases hy : y = x
        · simp [hy]; ring
        · simp [hy, Ne.symm hy]; ring
      · by_cases hy : y = u
        · subst hy; simp [hx]; ring
        · simp [hx, hy]; ring
    simp only [h1, sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul, sum_ite_eq,
      mem_univ, ite_true, mul_one, hβ2]
    rw [← hq]
    have h2 : A = 1 - B * q⁻¹ := by linarith
    have h3 : β ^ 2 * q⁻¹ ^ 2 = B * q⁻¹ := by rw [hβ2]; field_simp
    have h4 : q⁻¹ * q = 1 := inv_mul_cancel₀ hq0.ne'
    split_ifs
    · rw [h2]
      linear_combination (-(1 - β * q⁻¹) ^ 2 - B) * h4 + h3
    · rw [h2]
      linear_combination (-(1 - β * q⁻¹) ^ 2) * h4 + h3
  · exact add_nonneg hA (mul_nonneg hB (by split_ifs <;> norm_num))
  · rw [hint, sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul, sum_ite_eq,
      ite_eq_left (mem_univ _), ← hq]
    have h4 : q⁻¹ * q = 1 := inv_mul_cancel₀ hq0.ne'
    linear_combination A * h4 + hAB

/-- **The weight of the model is reflection positive.** -/
theorem isReflectedLaw_weight [NeZero L] (hL : Even L) {b : ℝ} (hb : 1 ≤ b) :
    IsReflectedLaw (D := D) (L := L) (ProbabilityTheory.uniformOn (Set.univ : Set X))
      (weight 1 b) := by
  set q : ℝ := (Fintype.card X : ℝ) with hq
  have hq0 : 0 < q := Nat.cast_pos.2 Fintype.card_pos
  set A : ℝ := (1 + (b - 1) * q⁻¹)⁻¹ with hA
  have hA1 : 0 < 1 + (b - 1) * q⁻¹ :=
    add_pos_of_pos_of_nonneg one_pos (mul_nonneg (by linarith) (inv_nonneg.2 hq0.le))
  have hA0 : 0 < A := inv_pos.2 hA1
  have hK := isLinkKernel_potts (X := X) (A := A) (B := A * (b - 1)) hA0.le
    (mul_nonneg hA0.le (by linarith)) (by
      calc A + A * (b - 1) * q⁻¹ = A * (1 + (b - 1) * q⁻¹) := by ring
        _ = 1 := inv_mul_cancel₀ hA1.ne')
  have hR := hK.isReflectedLaw (D := D) (L := L) hL
  set 𝒩 := Fintype.card ((Fin D → ZMod L) × Fin D) with h𝒩
  -- the weights agree up to a factor
  have hW : ∀ g : (Fin D → ZMod L) → X, weight 1 b g = A⁻¹ ^ 𝒩 * kernelWeight
      (fun x y : X ↦ A + A * (b - 1) * if x = y then 1 else 0) torusSrc torusDst g := fun g ↦ by
    have h1 : kernelWeight (fun x y : X ↦ A + A * (b - 1) * if x = y then 1 else 0) torusSrc
        torusDst g = A ^ 𝒩 * b ^ #(orderedLinks g) := by
      have h2 : ∀ e : (Fin D → ZMod L) × Fin D, A + A * (b - 1) *
          (if g (torusSrc e) = g (torusDst e) then 1 else 0) =
            A * if e ∈ orderedLinks g then b else 1 := fun e ↦ by
        change A + A * (b - 1) * (if g e.1 = g (e.1 + Pi.single e.2 1) then 1 else 0) = _
        by_cases h : g e.1 = g (e.1 + Pi.single e.2 1)
        · rw [ite_eq_left h, ite_eq_left (mem_orderedLinks.2 h)]
          ring
        · rw [ite_eq_right h, ite_eq_right fun h' ↦ h (mem_orderedLinks.1 h')]
          ring
      rw [kernelWeight]
      simp only [h2]
      rw [prod_mul_distrib, prod_const, card_univ, prod_ite_mem, univ_inter, prod_const]
    rw [h1, weight, one_pow, one_mul, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hA0.ne', one_pow,
      one_mul]
  have hc : 0 ≤ A⁻¹ ^ 𝒩 := pow_nonneg (inv_nonneg.2 hA0.le) _
  refine ⟨.of_discrete, ⟨∑ g : (Fin D → ZMod L) → X, |weight 1 b g|, fun g ↦
    single_le_sum (f := fun g ↦ |weight 1 b g|) (fun _ _ ↦ abs_nonneg _) (mem_univ g)⟩,
    fun g ↦ weight_nonneg zero_le_one (by linarith) g, fun i k F hF hFb hFl ↦ ?_⟩
  obtain ⟨r, hr, h1⟩ := hR.reflection i k F hF hFb hFl
  refine ⟨A⁻¹ ^ 𝒩 * r, mul_nonneg hc hr, ?_⟩
  rw [Complex.ofReal_mul, ← h1, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun g ↦ ?_)
  beta_reduce
  rw [hW, Complex.ofReal_mul, mul_assoc]

end Kernel

/-! ### Few mixed cubes -/

/-- The probabilities of the model. -/
noncomputable def law [NeZero L] (b : ℝ) (g : (Fin D → ZMod L) → X) : ℝ :=
  (∑ g : (Fin D → ZMod L) → X, weight 1 b g)⁻¹ * weight 1 b g

theorem sum_weight_pos [NeZero L] [Nonempty X] {b : ℝ} (hb : 1 ≤ b) :
    0 < ∑ g : (Fin D → ZMod L) → X, weight 1 b g :=
  sum_pos (fun g _ ↦ mul_pos (by simp) (pow_pos (by linarith) _)) univ_nonempty

/-- A colouring of the vertices of the torus with two colours. -/
theorem exists_colouring {ℓ : ℕ} [NeZero ℓ] : ∃ c : (Fin D → ZMod (2 * (2 * ℓ))) → Bool,
    ∀ x i, c (x + Pi.single i 1) = !c x := by
  let φ : ZMod (2 * (2 * ℓ)) →+* ZMod 2 := ZMod.castHom (dvd_mul_right 2 _) (ZMod 2)
  refine ⟨fun x ↦ decide (∑ i, φ (x i) = 0), fun x i ↦ ?_⟩
  have h1 : ∑ j, φ ((x + Pi.single i 1 : Fin D → ZMod (2 * (2 * ℓ))) j) = ∑ j, φ (x j) + 1 := by
    simp only [Pi.add_apply, map_add, sum_add_distrib]
    congr 1
    rw [sum_eq_single i (fun j _ hj ↦ by rw [Pi.single_eq_of_ne hj, map_zero])
      fun h ↦ (h (mem_univ _)).elim, Pi.single_eq_same, map_one]
  simp only [h1]
  generalize ∑ j, φ (x j) = s
  revert s
  decide

/-- **Mixed cubes are improbable for many colours**, for every `b ≥ 1` and every size of the
torus. -/
theorem exists_hasFewMixedCubes (hD : 2 ≤ D) {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) :
    ∃ q₀ : ℕ, ∀ {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X], q₀ ≤ Fintype.card X →
      ∀ (ℓ : ℕ) [NeZero ℓ], D + 1 ≤ 2 * (2 * ℓ) → ∀ {b : ℝ}, 1 ≤ b →
        HasFewMixedCubes (D := D) (ℓ := ℓ) X (law b) u := by
  classical
  set κ : ℝ := 1 / (2 * D * (2 * D + 1)) with hκ
  have hD0 : (0 : ℝ) < D := Nat.cast_pos.2 (by omega)
  have hκ0 : 0 < κ := by positivity
  have h1 : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ (D * 2 ^ D) * (n : ℝ) ^ (-κ)) atTop (nhds 0) := by
    simpa using ((tendsto_rpow_neg_atTop hκ0).comp tendsto_natCast_atTop_atTop).const_mul
      ((2 : ℝ) ^ (D * 2 ^ D))
  obtain ⟨q₀, hq₀⟩ := eventually_atTop.1 (h1.eventually (gt_mem_nhds
    (pow_pos hu0 (4 * 2 ^ D))))
  refine ⟨q₀, fun {X} _ _ _ hq ℓ _ hL {b} hb ↦ ?_⟩
  let _ : MeasurableSpace X := ⊤
  have : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
  obtain ⟨c, hc⟩ := exists_colouring (D := D) (ℓ := ℓ)
  refine hasFewMixedCubes (isReflectedLaw_weight ⟨2 * ℓ, by ring⟩ hb) (sum_weight_pos hb) hc
    hu0.le hu1 fun τ ↦ ?_
  rw [eventWeight_eq_sum_filter]
  refine (sum_mixed_le hD hL τ zero_le_one hb).trans (mul_le_mul_of_nonneg_right ?_
    (sum_weight_pos hb).le)
  exact pow_le_pow_left₀ (by positivity) (hq₀ _ hq).le _

/-! ### The number of the clusters in general -/

/-- The number of the clusters is at most `|𝒟| / D + 1`. -/
theorem card_components_mul_le [NeZero L] (hL : D ≤ L) (O : Finset ((Fin D → ZMod L) × Fin D)) :
    Fintype.card (linkGraph O).ConnectedComponent * D ≤ #Oᶜ + D := by
  classical
  by_cases h : ∃ c, cluster O c = univ
  · obtain ⟨c, hc⟩ := h
    have h1 : Fintype.card (linkGraph O).ConnectedComponent ≤ 1 := by
      refine Fintype.card_le_one_iff.2 fun c₁ c₂ ↦ ?_
      obtain ⟨x, rfl⟩ := Quot.mk_surjective c₁
      obtain ⟨y, rfl⟩ := Quot.mk_surjective c₂
      exact (mem_cluster.1 (hc ▸ mem_univ x : x ∈ cluster O c)).trans
        (mem_cluster.1 (hc ▸ mem_univ y : y ∈ cluster O c)).symm
    calc _ ≤ 1 * D := Nat.mul_le_mul_right _ h1
      _ ≤ _ := by omega
  · push Not at h
    have h1 : ∀ c, 2 * D ≤ #(boundaryLinks (cluster O c)) := fun c ↦ by
      refine two_mul_le_card_boundaryLinks hL ?_ ?_
      · obtain ⟨x, rfl⟩ := Quot.mk_surjective c
        exact ⟨x, mem_cluster.2 rfl⟩
      · by_contra h2
        rw [not_nonempty_iff_eq_empty, compl_eq_empty_iff] at h2
        exact h c h2
    have h2 := (sum_le_sum fun c (_ : c ∈ univ) ↦ h1 c).trans (sum_card_boundaryLinks_le O)
    rw [sum_const, card_univ, smul_eq_mul] at h2
    nlinarith

/-- **The weight of the configurations with given ordered links**: at most
`q v^{|𝒟|} b^{|𝒪|}` with `v^D = q`. -/
theorem card_filter_orderedLinks_le_rpow [NeZero L] [Nonempty X] (hD : 0 < D) (hL : D ≤ L)
    (O : Finset ((Fin D → ZMod L) × Fin D)) {v : ℝ} (hv : 1 ≤ v)
    (hvq : v ^ D = Fintype.card X) :
    (#{g : (Fin D → ZMod L) → X | orderedLinks g = O} : ℝ) ≤ Fintype.card X * v ^ #Oᶜ := by
  have h1 := card_filter_orderedLinks_le (S := X) O
  have h2 := card_components_mul_le hL O
  calc _ ≤ ((Fintype.card X ^ Fintype.card (linkGraph O).ConnectedComponent : ℕ) : ℝ) :=
        Nat.cast_le.2 h1
    _ = v ^ (Fintype.card (linkGraph O).ConnectedComponent * D) := by
        push_cast
        rw [← hvq, ← pow_mul, mul_comm]
    _ ≤ v ^ (#Oᶜ + D) := pow_le_pow_right₀ hv h2
    _ = _ := by rw [pow_add, hvq, mul_comm]

/-! ### The jump -/

/-- The sum over the configurations as a sum over the sets of ordered links. -/
theorem sum_filter_weight_le [NeZero L] [Nonempty X] (hD : 0 < D) (hL : D ≤ L) {v b : ℝ}
    (hv : 1 ≤ v) (hvq : v ^ D = Fintype.card X) (hb : 0 ≤ b)
    (p : Finset ((Fin D → ZMod L) × Fin D) → Prop) [DecidablePred p] {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ O, p O → v ^ #Oᶜ * b ^ #O ≤ C) :
    ∑ g : (Fin D → ZMod L) → X with p (orderedLinks g), weight 1 b g ≤
      2 ^ Fintype.card ((Fin D → ZMod L) × Fin D) * (Fintype.card X * C) := by
  classical
  calc _ = ∑ O : Finset ((Fin D → ZMod L) × Fin D),
        ∑ g : (Fin D → ZMod L) → X with p (orderedLinks g) ∧ orderedLinks g = O, weight 1 b g := by
        refine (sum_fiberwise _ (fun g ↦ orderedLinks g) _).symm.trans ?_
        simp only [filter_filter]
    _ ≤ ∑ _O : Finset ((Fin D → ZMod L) × Fin D), (Fintype.card X : ℝ) * C := by
        refine sum_le_sum fun O _ ↦ ?_
        by_cases hO : p O
        · have h1 : ∀ g ∈ filter (fun g : (Fin D → ZMod L) → X ↦
              p (orderedLinks g) ∧ orderedLinks g = O) univ, weight 1 b g = b ^ #O :=
            fun g hg ↦ by rw [weight, (mem_filter.1 hg).2.2, one_pow, one_mul]
          rw [sum_congr rfl h1, sum_const, nsmul_eq_mul]
          have h2 : (#(filter (fun g : (Fin D → ZMod L) → X ↦
              p (orderedLinks g) ∧ orderedLinks g = O) univ) : ℝ) ≤
                Fintype.card X * v ^ #Oᶜ := by
            refine le_trans (Nat.cast_le.2 (card_le_card fun g hg ↦ mem_filter.2
              ⟨mem_univ _, (mem_filter.1 hg).2.2⟩))
              (card_filter_orderedLinks_le_rpow hD hL O hv hvq)
          calc _ ≤ Fintype.card X * v ^ #Oᶜ * b ^ #O :=
                mul_le_mul_of_nonneg_right h2 (pow_nonneg hb _)
            _ = Fintype.card X * (v ^ #Oᶜ * b ^ #O) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left (hC O hO) (Nat.cast_nonneg _)
        · rw [filter_eq_empty_iff.2 fun g _ (h : p (orderedLinks g) ∧ orderedLinks g = O) ↦
            hO (h.2 ▸ h.1), sum_empty]
          positivity
    _ = _ := by
        rw [sum_const, card_univ, Fintype.card_finset, nsmul_eq_mul]
        push_cast
        ring

variable (D) in
/-- **The jump.** Let `D ≥ 2` and `0 < ε ≤ 1/8`. There is `q₀` such that for every set of `q ≥ q₀`
colours there is `ℓ₀` with the following property. For `ℓ ≥ ℓ₀`, on the torus with `L = 4 ℓ` and
`𝒩 = D L^D` links, there is `b₀`, `q^{1/D} ≤ 32 b₀`, `b₀ ≤ 32 q^{1/D}`, `b₀ ≥ 1`, for which the mean
number of the ordered links is `𝒩 / 2`. If `b ≥ b₀` and `(b / b₀)^𝒩 ≥ 16 / ε²`, it is at least
`(1 - 4 ε) 𝒩`, and if `1 ≤ b ≤ b₀` and `(b₀ / b)^𝒩 ≥ 16 / ε²`, it is at most `4 ε 𝒩`. -/
theorem exists_jump (hD : 2 ≤ D) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 8) :
    ∃ q₀ : ℕ, ∀ {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X], q₀ ≤ Fintype.card X →
      ∃ ℓ₀ : ℕ, ∀ (ℓ : ℕ) [NeZero ℓ], ℓ₀ ≤ ℓ → ∃ b₀ : ℝ, 1 ≤ b₀ ∧
        (Fintype.card X : ℝ) ^ ((D : ℝ)⁻¹) ≤ 32 * b₀ ∧
        b₀ ≤ 32 * (Fintype.card X : ℝ) ^ ((D : ℝ)⁻¹) ∧
        (∑ g : (Fin D → ZMod (2 * (2 * ℓ))) → X, weight 1 b₀ g * #(orderedLinks g) =
          (Fintype.card ((Fin D → ZMod (2 * (2 * ℓ))) × Fin D) : ℝ) / 2 *
            ∑ g : (Fin D → ZMod (2 * (2 * ℓ))) → X, weight 1 b₀ g) ∧
        (∀ b, b₀ ≤ b → 16 / ε ^ 2 ≤
            (b / b₀) ^ Fintype.card ((Fin D → ZMod (2 * (2 * ℓ))) × Fin D) →
          (1 - 4 * ε) * Fintype.card ((Fin D → ZMod (2 * (2 * ℓ))) × Fin D) *
            ∑ g : (Fin D → ZMod (2 * (2 * ℓ))) → X, weight 1 b g ≤
              ∑ g : (Fin D → ZMod (2 * (2 * ℓ))) → X, weight 1 b g * #(orderedLinks g)) ∧
        ∀ b, 1 ≤ b → b ≤ b₀ → 16 / ε ^ 2 ≤
            (b₀ / b) ^ Fintype.card ((Fin D → ZMod (2 * (2 * ℓ))) × Fin D) →
          ∑ g : (Fin D → ZMod (2 * (2 * ℓ))) → X, weight 1 b g * #(orderedLinks g) ≤
            4 * ε * Fintype.card ((Fin D → ZMod (2 * (2 * ℓ))) × Fin D) *
              ∑ g : (Fin D → ZMod (2 * (2 * ℓ))) → X, weight 1 b g := by
  classical
  have he : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have hD0 : (0 : ℝ) < D := Nat.cast_pos.2 (by omega)
  set u : ℝ := min (32 * Real.exp 1)⁻¹ (ε ^ 2 / 2 / (256 * Real.exp 1 * D + 2)) with hu
  have hu0 : 0 < u := by positivity
  have hu2 : 32 * Real.exp 1 * u ≤ 1 := by
    calc _ ≤ 32 * Real.exp 1 * (32 * Real.exp 1)⁻¹ :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
      _ = 1 := mul_inv_cancel₀ (by positivity)
  have hu1 : u ≤ 1 := by nlinarith
  have hu3 : (256 * Real.exp 1 * D + 2) * u ≤ ε ^ 2 / 2 := by
    calc _ ≤ (256 * Real.exp 1 * D + 2) * (ε ^ 2 / 2 / (256 * Real.exp 1 * D + 2)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ = _ := mul_div_cancel₀ _ (by positivity)
  obtain ⟨q₁, hq₁⟩ := exists_hasFewMixedCubes hD hu0 hu1
  refine ⟨max q₁ (32 ^ D), fun {X} _ _ _ hq ↦ ?_⟩
  set q : ℝ := (Fintype.card X : ℝ) with hqdef
  have hq32 : (32 : ℝ) ^ D ≤ q := by
    have h1 := (le_max_right _ _).trans hq
    rw [hqdef]
    exact_mod_cast h1
  have hq0 : 0 < q := lt_of_lt_of_le (by positivity) hq32
  set v : ℝ := q ^ ((D : ℝ)⁻¹) with hv
  have hv0 : 0 ≤ v := Real.rpow_nonneg hq0.le _
  have hvD : v ^ D = q := Real.rpow_inv_natCast_pow hq0.le (by omega)
  have hv32 : 32 ≤ v := le_of_pow_le_pow_left₀ (by omega) hv0 (hvD ▸ hq32)
  -- the size of the torus
  obtain ⟨n₀, hn₀⟩ : ∃ n₀ : ℕ, 4 * q ≤ 2 ^ n₀ := by
    obtain ⟨n₀, h⟩ := pow_unbounded_of_one_lt (4 * q) (one_lt_two : (1 : ℝ) < 2)
    exact ⟨n₀, h.le⟩
  refine ⟨max D n₀, fun ℓ _ hℓ ↦ ?_⟩
  have hℓ1 : 0 < ℓ := NeZero.pos ℓ
  have hLD : D + 1 ≤ 2 * (2 * ℓ) := by have := (le_max_left _ _).trans hℓ; omega
  set 𝒩 := Fintype.card ((Fin D → ZMod (2 * (2 * ℓ))) × Fin D) with h𝒩
  -- a quarter of the links
  obtain ⟨m, hm, hmn⟩ : ∃ m, 𝒩 = 4 * m ∧ n₀ ≤ m := by
    obtain ⟨D', rfl⟩ : ∃ D', D = D' + 1 := ⟨D - 1, by omega⟩
    refine ⟨(2 * (2 * ℓ)) ^ D' * ℓ * (D' + 1), ?_, ?_⟩
    · rw [h𝒩, Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin, pow_succ]
      ring
    · calc n₀ ≤ ℓ := (le_max_right _ _).trans hℓ
        _ = 1 * ℓ * 1 := by ring
        _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.one_le_pow _ _ (by omega))) (by omega)
  have hN0 : (0 : ℝ) < 𝒩 := Nat.cast_pos.2 (by
    have : 0 < Fintype.card (Fin D → ZMod (2 * (2 * ℓ))) := Fintype.card_pos
    rw [h𝒩, Fintype.card_prod, Fintype.card_fin]
    exact Nat.mul_pos this (by omega))
  have hsmall : q * (1 / 2 : ℝ) ^ m ≤ 1 / 4 := by
    have h1 : (4 : ℝ) * q ≤ 2 ^ m := hn₀.trans (pow_le_pow_right₀ one_le_two hmn)
    rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    linarith
  -- abbreviations
  set k : ((Fin D → ZMod (2 * (2 * ℓ))) → X) → ℝ := fun g ↦ #(orderedLinks g) with hk
  have hk0 : ∀ g, 0 ≤ k g := fun g ↦ Nat.cast_nonneg _
  have hcard : ∀ O : Finset ((Fin D → ZMod (2 * (2 * ℓ))) × Fin D), #Oᶜ + #O = 𝒩 := fun O ↦
    card_compl_add_card O
  have hkN : ∀ g, k g ≤ 𝒩 := fun g ↦ Nat.cast_le.2 (card_le_univ _)
  set Z : ℝ → ℝ := fun b ↦ ∑ g : (Fin D → ZMod (2 * (2 * ℓ))) → X, weight 1 b g with hZ
  have hw : ∀ b g, weight (L := 2 * (2 * ℓ)) (D := D) (S := X) 1 b g = b ^ #(orderedLinks g) :=
    fun b g ↦ by rw [weight, one_pow, one_mul]
  have hw0 : ∀ {b : ℝ}, 0 ≤ b → ∀ g : (Fin D → ZMod (2 * (2 * ℓ))) → X, 0 ≤ weight 1 b g :=
    fun hb g ↦ weight_nonneg zero_le_one hb g
  -- the mean of `k (𝒩 - k)`
  have hmid : ∀ b, 1 ≤ b → ∑ g : (Fin D → ZMod (2 * (2 * ℓ))) → X,
      weight 1 b g * (k g * (𝒩 - k g)) ≤
      ε ^ 2 / 2 * (𝒩 : ℝ) ^ 2 * Z b := fun b hb ↦ by
    have hρ := hq₁ ((le_max_left _ _).trans hq) ℓ hLD hb
    have hZb : 0 < Z b := sum_weight_pos hb
    have h1 : ∀ g : (Fin D → ZMod (2 * (2 * ℓ))) → X, law b g * (k g * (𝒩 - k g)) =
        ∑ e, ∑ e', {g | e ∈ orderedLinks g ∧ e' ∉ orderedLinks g}.indicator (law b) g := fun g ↦ by
      have h2 : ∀ e e', {g : (Fin D → ZMod (2 * (2 * ℓ))) → X |
          e ∈ orderedLinks g ∧ e' ∉ orderedLinks g}.indicator (law b) g =
            law b g * ((if e ∈ orderedLinks g then 1 else 0) *
              if e' ∈ (orderedLinks g)ᶜ then 1 else 0) := fun e e' ↦ by
        by_cases h3 : e ∈ orderedLinks g <;> by_cases h4 : e' ∈ orderedLinks g <;>
          simp [h3, h4]
      simp only [h2, ← mul_sum, ← sum_mul]
      congr 1
      have h5 : (#(orderedLinks g)ᶜ : ℝ) = 𝒩 - k g := by
        have := hcard (orderedLinks g)
        rw [hk, ← this]; push_cast; ring
      have h6 : ∀ T : Finset ((Fin D → ZMod (2 * (2 * ℓ))) × Fin D),
          ∑ e, (if e ∈ T then (1 : ℝ) else 0) = #T := fun T ↦ by
        rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_one]
      rw [← h5, h6, h6]
    have h2 : ∑ g, law b g * (k g * (𝒩 - k g)) ≤ ε ^ 2 / 2 * (𝒩 : ℝ) ^ 2 := by
      simp only [h1]
      rw [sum_comm]
      calc _ = ∑ e, ∑ e', eventWeight (law b)
            {g : (Fin D → ZMod (2 * (2 * ℓ))) → X | e ∈ orderedLinks g ∧ e' ∉ orderedLinks g} :=
            sum_congr rfl fun e _ ↦ sum_comm
        _ ≤ ∑ _e : (Fin D → ZMod (2 * (2 * ℓ))) × Fin D,
            ∑ _e' : (Fin D → ZMod (2 * (2 * ℓ))) × Fin D, ε ^ 2 / 2 :=
            sum_le_sum fun e _ ↦ sum_le_sum fun e' _ ↦
              (hρ.ordered_disordered_le hD hu0.le hu2 e e').trans hu3
        _ = _ := by simp only [sum_const, card_univ, nsmul_eq_mul]; ring
    have h3 : ∑ g, law b g * (k g * (𝒩 - k g)) =
        (Z b)⁻¹ * ∑ g, weight 1 b g * (k g * (𝒩 - k g)) := by
      rw [mul_sum]
      exact sum_congr rfl fun g _ ↦ by rw [law, mul_assoc]
    rw [h3, inv_mul_le_iff₀ hZb] at h2
    exact h2.trans_eq (mul_comm _ _)
  -- few ordered links for small `b`
  have hlow : ∑ g : (Fin D → ZMod (2 * (2 * ℓ))) → X, weight 1 (v / 32) g * k g ≤
      𝒩 / 2 * Z (v / 32) := by
    have hb0 : 0 ≤ v / 32 := by positivity
    have h1 : ∑ g : (Fin D → ZMod (2 * (2 * ℓ))) → X with m ≤ #(orderedLinks g),
        weight 1 (v / 32) g ≤
        1 / 4 * Z (v / 32) := by
      have h2 := sum_filter_weight_le (X := X) (by omega) (by omega : D ≤ 2 * (2 * ℓ))
        (by linarith : 1 ≤ v) hvD hb0 (fun O ↦ m ≤ #O) (C := v ^ 𝒩 * (1 / 2) ^ (5 * m))
        (by positivity) fun O hO ↦ by
          have h3 : (1 / 32 : ℝ) = (1 / 2) ^ 5 := by norm_num
          calc v ^ #Oᶜ * (v / 32) ^ #O = v ^ #Oᶜ * v ^ #O * (1 / 32) ^ #O := by
                rw [div_eq_mul_one_div, mul_pow]; ring
            _ = v ^ 𝒩 * (1 / 2) ^ (5 * #O) := by rw [← pow_add, hcard, h3, ← pow_mul]
            _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num)
                (by omega)) (by positivity)
      have h4 : v ^ 𝒩 ≤ Z (v / 32) := by
        have h5 : ∀ g : (Fin D → ZMod (2 * (2 * ℓ))) → X, 1 ≤ weight 1 (v / 32) g := fun g ↦ by
          rw [hw]
          exact one_le_pow₀ (by linarith)
        have h6 := card_nsmul_le_sum univ (fun g ↦ weight 1 (v / 32) g) 1 fun g _ ↦ h5 g
        rw [card_univ, Fintype.card_fun, nsmul_eq_mul, mul_one] at h6
        refine le_trans (le_of_eq ?_) h6
        push_cast
        rw [← hqdef, ← hvD, ← pow_mul, h𝒩, Fintype.card_prod, Fintype.card_fin, mul_comm D]
      refine h2.trans ?_
      calc (2 : ℝ) ^ 𝒩 * (q * (v ^ 𝒩 * (1 / 2) ^ (5 * m))) =
            (2 ^ 𝒩 * (1 / 2) ^ 𝒩) * (q * (1 / 2) ^ m) * v ^ 𝒩 := by
            rw [show 5 * m = 𝒩 + m by omega, pow_add]; ring
        _ = (q * (1 / 2) ^ m) * v ^ 𝒩 := by rw [← mul_pow]; norm_num
        _ ≤ 1 / 4 * Z (v / 32) := mul_le_mul hsmall h4 (by positivity) (by norm_num)
    have h7 : ∀ g, weight 1 (v / 32) g * k g ≤ 𝒩 / 4 * weight 1 (v / 32) g +
        𝒩 * if m ≤ #(orderedLinks g) then weight 1 (v / 32) g else 0 := fun g ↦ by
      have h8 := hw0 hb0 g
      split_ifs with h9
      · nlinarith [mul_le_mul_of_nonneg_left (hkN g) h8]
      · have h10 : k g ≤ 𝒩 / 4 := by
          rw [hm, hk]
          push_cast
          have : (#(orderedLinks g) : ℝ) ≤ m := Nat.cast_le.2 (not_le.1 h9).le
          linarith
        nlinarith [mul_le_mul_of_nonneg_left h10 h8]
    refine (sum_le_sum fun g _ ↦ h7 g).trans ?_
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← sum_filter]
    have := mul_le_mul_of_nonneg_left h1 hN0.le
    change 𝒩 / 4 * Z (v / 32) + _ ≤ _
    linarith
  -- few disordered links for large `b`
  have hhigh : 𝒩 / 2 * Z (32 * v) ≤
      ∑ g : (Fin D → ZMod (2 * (2 * ℓ))) → X, weight 1 (32 * v) g * k g := by
    have hb0 : 0 ≤ 32 * v := by positivity
    have h1 : ∑ g : (Fin D → ZMod (2 * (2 * ℓ))) → X with m ≤ #(orderedLinks g)ᶜ,
        weight 1 (32 * v) g ≤ 1 / 4 * Z (32 * v) := by
      have h2 := sum_filter_weight_le (X := X) (by omega) (by omega : D ≤ 2 * (2 * ℓ))
        (by linarith : 1 ≤ v) hvD hb0 (fun O ↦ m ≤ #Oᶜ) (C := (32 * v) ^ 𝒩 * (1 / 2) ^ (5 * m))
        (by positivity) fun O hO ↦ by
          have h3 : 32 * v * (1 / 2) ^ 5 = v := by ring
          calc v ^ #Oᶜ * (32 * v) ^ #O = (32 * v * (1 / 2) ^ 5) ^ #Oᶜ * (32 * v) ^ #O := by rw [h3]
            _ = (32 * v) ^ #Oᶜ * (32 * v) ^ #O * (1 / 2) ^ (5 * #Oᶜ) := by
                rw [mul_pow (32 * v), ← pow_mul]; ring
            _ = (32 * v) ^ 𝒩 * (1 / 2) ^ (5 * #Oᶜ) := by rw [← pow_add, hcard]
            _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num)
                (by omega)) (by positivity)
      have h4 : (32 * v) ^ 𝒩 ≤ Z (32 * v) := by
        obtain ⟨s⟩ := ‹Nonempty X›
        have h5 : weight 1 (32 * v) (fun _ : Fin D → ZMod (2 * (2 * ℓ)) ↦ s) = (32 * v) ^ 𝒩 := by
          have h6 : orderedLinks (fun _ : Fin D → ZMod (2 * (2 * ℓ)) ↦ s) = univ := by
            ext e; simp [mem_orderedLinks]
          rw [hw, h6, card_univ]
        rw [← h5]
        exact single_le_sum (f := fun g ↦ weight 1 (32 * v) g) (fun g _ ↦ hw0 hb0 g) (mem_univ _)
      refine h2.trans ?_
      calc (2 : ℝ) ^ 𝒩 * (q * ((32 * v) ^ 𝒩 * (1 / 2) ^ (5 * m))) =
            (2 ^ 𝒩 * (1 / 2) ^ 𝒩) * (q * (1 / 2) ^ m) * (32 * v) ^ 𝒩 := by
            rw [show 5 * m = 𝒩 + m by omega, pow_add]; ring
        _ = (q * (1 / 2) ^ m) * (32 * v) ^ 𝒩 := by rw [← mul_pow]; norm_num
        _ ≤ 1 / 4 * Z (32 * v) := mul_le_mul hsmall h4 (by positivity) (by norm_num)
    have h7 : ∀ g, 3 / 4 * 𝒩 * weight 1 (32 * v) g -
        𝒩 * (if m ≤ #(orderedLinks g)ᶜ then weight 1 (32 * v) g else 0) ≤
          weight 1 (32 * v) g * k g := fun g ↦ by
      have h8 := hw0 hb0 g
      split_ifs with h9
      · nlinarith [mul_nonneg h8 (hk0 g), mul_nonneg h8 hN0.le]
      · have h10 : 3 / 4 * (𝒩 : ℝ) ≤ k g := by
          have h11 := hcard (orderedLinks g)
          have h12 : 3 * m ≤ #(orderedLinks g) := by omega
          rw [hm, hk]
          push_cast
          have : (3 * m : ℝ) ≤ #(orderedLinks g) := by exact_mod_cast h12
          linarith
        nlinarith [mul_le_mul_of_nonneg_left h10 h8]
    refine le_trans ?_ (sum_le_sum fun g _ ↦ h7 g)
    rw [sum_sub_distrib, ← mul_sum, ← mul_sum, ← sum_filter]
    have := mul_le_mul_of_nonneg_left h1 hN0.le
    change _ ≤ 3 / 4 * 𝒩 * Z (32 * v) - _
    linarith
  -- the point with the mean `𝒩 / 2`
  obtain ⟨b₀, hb₀, hzero⟩ : ∃ b₀ ∈ Set.Icc (v / 32) (32 * v),
      ∑ g : (Fin D → ZMod (2 * (2 * ℓ))) → X, weight 1 b₀ g * (k g - 𝒩 / 2) = 0 := by
    have hcont : Continuous fun b ↦ ∑ g, weight (L := 2 * (2 * ℓ)) (D := D) (S := X) 1 b g *
        (k g - 𝒩 / 2) := by
      simp only [hw]
      fun_prop
    have e1 : ∀ b, ∑ g, weight (L := 2 * (2 * ℓ)) (D := D) (S := X) 1 b g * (k g - 𝒩 / 2) =
        ∑ g, weight 1 b g * k g - 𝒩 / 2 * Z b := fun b ↦ by
      rw [hZ, mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun g _ ↦ by ring
    have h1 := intermediate_value_Icc (by linarith : v / 32 ≤ 32 * v) hcont.continuousOn
    obtain ⟨b₀, h2, h3⟩ := h1 (show (0 : ℝ) ∈ Set.Icc _ _ from
      ⟨by beta_reduce; rw [e1]; linarith, by beta_reduce; rw [e1]; linarith⟩)
    exact ⟨b₀, h2, h3⟩
  have hb1 : 1 ≤ b₀ := by linarith [hb₀.1]
  have hb0 : 0 < b₀ := by linarith
  have hmean : ∑ g : (Fin D → ZMod (2 * (2 * ℓ))) → X, weight 1 b₀ g * k g =
      𝒩 / 2 * ∑ g : (Fin D → ZMod (2 * (2 * ℓ))) → X, weight 1 b₀ g := by
    have h1 : ∑ g, weight (L := 2 * (2 * ℓ)) (D := D) (S := X) 1 b₀ g * (k g - 𝒩 / 2) =
        ∑ g, weight 1 b₀ g * k g -
          𝒩 / 2 * ∑ g : (Fin D → ZMod (2 * (2 * ℓ))) → X, weight 1 b₀ g := by
      rw [mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun g _ ↦ by ring
    linarith
  refine ⟨b₀, hb1, by linarith [hb₀.1], hb₀.2, hmean, fun b hb hshift ↦ ?_,
    fun b hb hbb hshift ↦ ?_⟩
  · have hb' : 1 ≤ b := hb1.trans hb
    exact le_mean_of_shift (k := k) (N := 𝒩) (lam := b / b₀) (hw0 hb0.le) hN0 hk0 hkN hε hε1 hmean
      (hmid b₀ hb1) ((one_le_div hb0).2 hb) (fun g ↦ by
        rw [hw, hw, hk, Real.rpow_natCast, ← mul_pow, mul_div_cancel₀ _ hb0.ne'])
      (hmid b hb') (by rwa [Real.rpow_natCast])
  · have hb'0 : 0 < b := by linarith
    exact mean_le_of_shift (k := k) (N := 𝒩) (lam := b₀ / b) (hw0 hb0.le) hN0 hk0 hkN hε hε1 hmean
      (hmid b₀ hb1) ((one_le_div hb'0).2 hbb) (fun g ↦ by
        rw [hw, hw, hk, Real.rpow_natCast, ← mul_pow, mul_div_cancel₀ _ hb'0.ne'])
      (hmid b hb) (by rwa [Real.rpow_natCast])

end Potts

end LGT
