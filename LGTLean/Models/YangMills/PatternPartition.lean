/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.PatternEnergy
import LGTLean.Reduction.ThermalState

/-!
# The partition function of the walls and the electric energy

The energy `∑_b h_b` of `LGT.YangMills.MatterSites.patternEnergy` is the electric energy of the
links and an energy `J w(n_x, n_y)` for every link with ends `x`, `y`, where `w` is zero for one
empty and one full end and at least `1/N` otherwise. On a connected lattice

`∑_x e^{-b ∑_b h_b(x)} ≤ 2^N ((1 + r) (1 + 4^N e^{-b J/N}))^{|E|}`, `∑_k e^{-b α ev(k)} ≤ 1 + r`,

where the sum is over the configurations with idle factors in the vacuum
(`LGT.YangMills.MatterSites.IsPatternEnergy.tsum_exp_neg_le`). At low temperature the logarithm is a
small number per link, plus `N log 2`.

*Proof.* A configuration is determined by the state of one vertex, the states of the links and the
states of the two ends of every link with a wall: across a link without a wall the state of one end
determines that of the other. So the walls are counted as if they were independent, with the
multiplicity `4^N` of the states of two vertices.
-/

open ManyBody
open scoped lp

noncomputable section

namespace LGT

namespace YangMills

namespace MatterSites

variable {n κ V E : Type*} [Fintype n] [Nonempty n] [Fintype V] [Fintype E]
  {Λ : Lattice V E} {o : κ} {u : Bool → E → κ → ℝ} {J Ji Je : ℝ}

/-- The states of a link and of its ends, if it has a wall. -/
def wallCode (Λ : Lattice V E) (x : E ⊕ V → κ × Finset n) (e : E) :
    κ × Option (Finset n × Finset n) :=
  ((x (.inl e)).1,
    open Classical in
    if wallEnergy (Fintype.card n) (x (.inr (Λ.src e))).2.card (x (.inr (Λ.dst e))).2.card = 0
    then none else some ((x (.inr (Λ.src e))).2, (x (.inr (Λ.dst e))).2))

omit [Nonempty n] [Fintype V] [Fintype E] in
/-- Across a link without a wall the state of one end determines that of the other. -/
theorem eq_iff_of_wallEnergy_eq_zero [Nonempty n] {A B A' B' : Finset n}
    (h : wallEnergy (Fintype.card n) A.card B.card = 0)
    (h' : wallEnergy (Fintype.card n) A'.card B'.card = 0) : A = A' ↔ B = B' := by
  have hN : Fintype.card n ≠ 0 := Fintype.card_ne_zero
  rw [wallEnergy_eq_zero_iff hN A.card_le_univ B.card_le_univ] at h
  rw [wallEnergy_eq_zero_iff hN A'.card_le_univ B'.card_le_univ] at h'
  simp only [Finset.card_eq_zero, Finset.card_eq_iff_eq_univ] at h h'
  have h0 : (∅ : Finset n) ≠ Finset.univ := Finset.univ_nonempty.ne_empty.symm
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp [h0, h0.symm]

omit [Fintype V] [Fintype E] in
/-- **A configuration is determined by the state of one vertex and the walls.** -/
theorem eq_of_wallCode_eq (v₀ : V)
    (hconn : ∀ A : Set V, (∀ e, Λ.src e ∈ A ↔ Λ.dst e ∈ A) → (∀ v, v ∈ A) ∨ ∀ v, v ∉ A)
    {x x' : E ⊕ V → κ × Finset n} (hx : ∀ s, idleValue o ∅ s x = 1)
    (hx' : ∀ s, idleValue o ∅ s x' = 1) (h0 : (x (.inr v₀)).2 = (x' (.inr v₀)).2)
    (h : wallCode Λ x = wallCode Λ x') : x = x' := by
  classical
  have hV : ∀ v, (x (.inr v)).2 = (x' (.inr v)).2 := by
    refine (hconn {v | (x (.inr v)).2 = (x' (.inr v)).2} fun e ↦ ?_).resolve_right
      fun h1 ↦ h1 v₀ h0
    have h1 := congrArg Prod.snd (congrFun h e)
    simp only [wallCode] at h1
    simp only [Set.mem_ofPred_eq]
    split_ifs at h1 with h2 h3 h3
    · exact eq_iff_of_wallEnergy_eq_zero h2 h3
    · simp only [Option.some.injEq, Prod.mk.injEq] at h1
      exact iff_of_true h1.1 h1.2
  refine funext fun s ↦ ?_
  rcases s with e | v
  · refine Prod.ext (Prod.ext_iff.1 (congrFun h e)).1 ?_
    rw [idleValue_inl_eq_one.1 (hx (.inl e)), idleValue_inl_eq_one.1 (hx' (.inl e))]
  · refine Prod.ext ?_ (hV v)
    rw [idleValue_inr_eq_one.1 (hx (.inr v)), idleValue_inr_eq_one.1 (hx' (.inr v))]

omit [Fintype n] [Nonempty n] [Fintype V] [Fintype E] in
/-- A sum of products over pairs. -/
theorem summable_mul_and_tsum_le {Y : Type*} [Fintype Y] {F : κ → ℝ} {G : Y → ℝ} {R : ℝ}
    (hF : ∀ k, 0 ≤ F k) (hG : ∀ y, 0 ≤ G y) (hs : Summable F) (hR : ∑' k, F k ≤ R) :
    Summable (fun y : κ × Y ↦ F y.1 * G y.2) ∧
      ∑' y : κ × Y, F y.1 * G y.2 ≤ R * ∑ y, G y := by
  have hGs : Summable G := .of_finite
  have h1 := hs.mul_of_nonneg hGs hF hG
  refine ⟨h1, ?_⟩
  have h2 : ∑' y, G y = ∑ y, G y := tsum_fintype G
  rw [← hs.tsum_mul_tsum hGs h1, h2]
  exact mul_le_mul_of_nonneg_right hR (Finset.sum_nonneg fun y _ ↦ hG y)

/-- **The partition function of the walls and the electric energy** is at most
`2^N ((1 + r) (1 + 4^N e^{-b J/N}))^{|E|}`. -/
theorem IsPatternEnergy.tsum_exp_neg_le [Nonempty V] (hE : IsPatternEnergy n o u J Ji Je)
    (hconn : ∀ A : Set V, (∀ e, Λ.src e ∈ A ↔ Λ.dst e ∈ A) → (∀ v, v ∈ A) ∨ ∀ v, v ∉ A)
    {ev : κ → ℝ} {α b r : ℝ} (hαu : ∀ e k, α * ev k ≤ u false e k + u true e k) (hb : 0 ≤ b)
    (hs : Summable fun k ↦ Real.exp (-(b * (α * ev k))))
    (hr : ∑' k, Real.exp (-(b * (α * ev k))) ≤ 1 + r) :
    letI f := {x : E ⊕ V → κ × Finset n | ∀ s, idleValue o ∅ s x = 1}.indicator
      fun x ↦ Real.exp (-(b * ∑ i, patternEnergy Λ o u J Ji i x))
    Summable f ∧ ∑' x, f x ≤ 2 ^ Fintype.card n *
      ((1 + r) * (1 + 4 ^ Fintype.card n * Real.exp (-(b * (J / Fintype.card n))))) ^
        Fintype.card E := by
  classical
  obtain ⟨v₀⟩ : Nonempty V := inferInstance
  set S := {x : E ⊕ V → κ × Finset n | ∀ s, idleValue o ∅ s x = 1} with hS
  set f := S.indicator fun x ↦ Real.exp (-(b * ∑ i, patternEnergy Λ o u J Ji i x)) with hf
  set j := J / Fintype.card n with hj
  have hj0 : 0 < j := hE.div_pos
  -- the energy of the code of a link
  let g : κ × Option (Finset n × Finset n) → ℝ := fun y ↦ α * ev y.1 + if y.2 = none then 0 else j
  have hsplit : ∀ y : κ × Option (Finset n × Finset n), Real.exp (-(b * g y)) =
      Real.exp (-(b * (α * ev y.1))) * Real.exp (-(b * if y.2 = none then 0 else j)) := fun y ↦ by
    rw [← Real.exp_add]
    congr 1
    simp only [g]
    ring
  have hopt : ∑ y : Option (Finset n × Finset n), Real.exp (-(b * if y = none then 0 else j)) =
      1 + 4 ^ Fintype.card n * Real.exp (-(b * j)) := by
    rw [Fintype.sum_option]
    simp only [ite_true, mul_zero, neg_zero, Real.exp_zero, reduceCtorEq, ite_false,
      Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_finset, nsmul_eq_mul]
    rw [← mul_pow]
    norm_num
  obtain ⟨hgs, hgt⟩ := summable_mul_and_tsum_le (F := fun k ↦ Real.exp (-(b * (α * ev k))))
    (G := fun y : Option (Finset n × Finset n) ↦ Real.exp (-(b * if y = none then 0 else j)))
    (fun _ ↦ (Real.exp_pos _).le) (fun _ ↦ (Real.exp_pos _).le) hs hr
  rw [hopt] at hgt
  simp only [← hsplit] at hgs hgt
  -- the energy of a configuration
  have hle : ∀ x ∈ S, ∑ e, g (wallCode Λ x e) ≤ ∑ i, patternEnergy Λ o u J Ji i x := fun x hx ↦ by
    have h0 : ∀ s, patternEnergy Λ o u J Ji (.inr s) x = 0 := fun s ↦ ite_eq_left (hx s)
    rw [Fintype.sum_sum_type, Finset.sum_eq_zero (s := (Finset.univ : Finset (E ⊕ V)))
      (fun s _ ↦ h0 s), add_zero, Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun e _ ↦ ?_
    rw [Fintype.sum_bool]
    change α * ev (x (.inl e)).1 + _ ≤ u true e (x (.inl e)).1 + (u false e (x (.inl e)).1 + J * _)
    have h1 := (x (.inr (Λ.src e))).2.card_le_univ
    have h2 := (x (.inr (Λ.dst e))).2.card_le_univ
    have h3 := hαu e (x (.inl e)).1
    have h4 := mul_nonneg hE.pos.le (wallEnergy_nonneg h1 h2)
    simp only [wallCode]
    by_cases h5 : wallEnergy (Fintype.card n) (x (.inr (Λ.src e))).2.card
        (x (.inr (Λ.dst e))).2.card = 0
    · simp only [h5, ite_true]
      linarith
    · simp only [h5, ite_false, reduceCtorEq]
      have h6 := inv_le_wallEnergy h1 h2
        fun h7 ↦ h5 ((wallEnergy_eq_zero_iff Fintype.card_ne_zero h1 h2).2 h7)
      have h7 := mul_le_mul_of_nonneg_left h6 hE.pos.le
      rw [← div_eq_mul_inv, ← hj] at h7
      linarith
  have hf0 : ∀ x, 0 ≤ f x := Set.indicator_nonneg fun x _ ↦ (Real.exp_pos _).le
  have key : ∀ F : Finset (E ⊕ V → κ × Finset n), ∑ x ∈ F, f x ≤ 2 ^ Fintype.card n *
      ((1 + r) * (1 + 4 ^ Fintype.card n * Real.exp (-(b * j)))) ^ Fintype.card E := by
    intro F
    let Φ : (E ⊕ V → κ × Finset n) → Finset n × (E → κ × Option (Finset n × Finset n)) :=
      fun x ↦ ((x (.inr v₀)).2, wallCode Λ x)
    set F' := F.filter (· ∈ S) with hF'
    have h1 : ∑ x ∈ F, f x ≤ ∑ x ∈ F', Real.exp (-(b * ∑ e, g ((Φ x).2 e))) := by
      rw [hF', Finset.sum_filter]
      refine Finset.sum_le_sum fun x _ ↦ ?_
      by_cases hx : x ∈ S
      · rw [ite_eq_left hx, hf, Set.indicator_of_mem hx]
        exact Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left (hle x hx) hb))
      · rw [ite_eq_right hx, hf, Set.indicator_of_notMem hx]
    have h2 : Set.InjOn Φ F' := fun x hx x' hx' hxx ↦
      eq_of_wallCode_eq v₀ hconn (Finset.mem_filter.1 hx).2 (Finset.mem_filter.1 hx').2
        (congrArg Prod.fst hxx) (congrArg Prod.snd hxx)
    refine h1.trans ?_
    rw [← Finset.sum_image (f := fun y : Finset n × (E → κ × Option (Finset n × Finset n)) ↦
      Real.exp (-(b * ∑ e, g (y.2 e)))) h2]
    refine (Finset.sum_le_sum_of_subset_of_nonneg (t := Finset.univ ×ˢ (F'.image Φ).image Prod.snd)
      (fun y hy ↦ Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_image_of_mem _ hy⟩)
      fun _ _ _ ↦ (Real.exp_pos _).le).trans ?_
    rw [Finset.sum_product]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_finset, nsmul_eq_mul]
    push_cast
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (sum_exp_neg_sum_le (β := b) (u := fun _ : E ↦ g) (fun _ ↦ hgs) _).trans ?_
    rw [Finset.prod_const, Finset.card_univ]
    exact pow_le_pow_left₀ (tsum_nonneg fun _ ↦ (Real.exp_pos _).le) hgt _
  exact ⟨summable_of_sum_le hf0 key, (summable_of_sum_le hf0 key).tsum_le_of_sum_le key⟩

end MatterSites

end YangMills

end LGT

end
