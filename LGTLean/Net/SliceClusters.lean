/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.TorusClusters
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Two phases in a slice of the torus `(ℤ/L)^(d+1)`

Let `K` be a set of cells of the torus `(ℤ/L)^(d+1)`, one direction of which is the time, and let
the other cells be of two kinds, such that two of them in one cube of `2 ^ (d + 1)` cells are of the
same kind. The slice is the set of the cells at the time zero.

* `LGT.SliceClusters.exists_sea`: **if each connected component of `K` has less than `L ^ d` cells,
  then the cells of the slice outside of `K` are of one kind, up to at most `(2 d + 1) Σ #γ`
  cells**, the sum over the components `γ` that meet the slice.
* `LGT.SliceClusters.sum_bad_le`: **if given cells `A` belong to a random set `K` with at most the
  weight `Z u ^ #A`, `u` small, then a component with at least `L ^ d` cells, or a sum as above of
  at least `L ^ d / (4 N)`, has at most the weight `3 L ^ (d + 1) e^{- L ^ d / (8 N)} Z`.** The
  exponent is proportional to the volume of the slice.

*Proof.* The part of a component in the change of the kind is the gradient of a potential with
values in `ℤ/2` (`LGTLean/Net/TorusClusters.lean`). If the component does not meet the slice, then
the potential is constant there. In general, one of the `L` slices has at most `#γ / L` cells of the
component. There the potential has one of its values on at most `2 d L (#γ / L)` cells, by the
isoperimetric inequality. The potential in the slice at the time zero is the same, except in the
columns with a cell of the component.
-/

open Finset Function

noncomputable section

namespace LGT.SliceClusters

open RandomClusters TorusPotential TorusClusters

variable {L d : ℕ}

/-! ### The cells of a slice -/

/-- The cell `y` at the time `t`. -/
def at' (t : ZMod L) (y : Fin d → ZMod L) : Fin (d + 1) → ZMod L := Fin.cons t y

theorem at_step (t : ZMod L) (y : Fin d → ZMod L) (i : Fin d) :
    at' t y + step L i.succ = at' t (y + step L i) := by
  funext j
  refine Fin.cases ?_ (fun j ↦ ?_) j
  · simp [at']
  · by_cases h : j = i
    · subst h
      simp [at']
    · simp [at', step_ne h, step_ne fun h' ↦ h (Fin.succ_injective _ h')]

theorem at_time (t : ZMod L) (y : Fin d → ZMod L) : at' t y + step L 0 = at' (t + 1) y := by
  funext j
  refine Fin.cases ?_ (fun j ↦ ?_) j
  · simp [at']
  · simp [at']

theorem at_tail (x : Fin (d + 1) → ZMod L) : at' (x 0) (Fin.tail x) = x := Fin.cons_self_tail x

theorem at_injective (t : ZMod L) : Injective (at' (d := d) t) := fun _ _ h ↦
  Fin.cons_right_injective (α := fun _ ↦ ZMod L) t h

/-- A component meets the slice at the time zero. -/
def Meets (γ : Finset (Fin (d + 1) → ZMod L)) : Prop := ∃ x ∈ γ, x 0 = 0

variable {K : Finset (Fin (d + 1) → ZMod L)} {κ : (Fin (d + 1) → ZMod L) → ZMod 2} [NeZero L]

/-- **The smaller part of a slice.** -/
theorem exists_const {γ : Finset (Fin (d + 1) → ZMod L)} {φ : (Fin (d + 1) → ZMod L) → ZMod 2}
    (hφ : ∀ x i, grad φ x i = part κ γ x i) :
    ∃ c, #{y : Fin d → ZMod L | φ (at' 0 y) ≠ c} ≤ (2 * d + 1) * #γ := by
  classical
  have hL : 0 < L := NeZero.pos L
  -- a slice with few cells
  obtain ⟨t, -, ht⟩ : ∃ t ∈ (univ : Finset (ZMod L)), L * #{x ∈ γ | x 0 = t} ≤ #γ := by
    refine exists_le_of_sum_le univ_nonempty (f := fun t ↦ L * #{x ∈ γ | x 0 = t})
      (g := fun _ ↦ #γ) ?_
    rw [← mul_sum, ← card_eq_sum_card_fiberwise (fun _ _ ↦ mem_coe.2 (mem_univ _)), sum_const,
      card_univ, ZMod.card, smul_eq_mul]
  set k := #{x ∈ γ | x 0 = t} with hk
  set S : Finset (Fin d → ZMod L) := {y | φ (at' t y) ≠ 0} with hS
  have hV : #S + #Sᶜ = L ^ d := by
    rw [card_add_card_compl, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have hb : ∀ i, #(crossing S (step L i)) ≤ 2 * k := fun i ↦ by
    set B : Finset (Fin d → ZMod L) := {y | at' t y ∈ γ} with hB
    have hBk : #B ≤ k := by
      rw [← card_image_of_injective B (at_injective t)]
      refine card_le_card fun x hx ↦ ?_
      obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
      exact mem_filter.2 ⟨(mem_filter.1 hy).2, by simp [at']⟩
    have h1 : crossing S (step L i) ⊆ B ∪ B.image fun y ↦ y - step L i := fun y hy ↦ by
      by_contra h2
      rw [mem_union, not_or] at h2
      have h3 : part κ γ (at' t y) i.succ = 0 := ite_eq_right fun h ↦ h.elim
        (fun h ↦ h2.1 (mem_filter.2 ⟨mem_univ _, h⟩)) fun h ↦ h2.2 (mem_image.2
          ⟨_, mem_filter.2 ⟨mem_univ _, by rwa [at_step] at h⟩, by ring⟩)
      rw [← hφ, grad, at_step] at h3
      have h4 : φ (at' t y) = φ (at' t (y + step L i)) := CharTwo.add_eq_zero.1 h3
      refine (mem_filter.1 hy).2 ?_
      simp only [hS, mem_filter, mem_univ, true_and, h4]
    exact (card_le_card h1).trans ((card_union_le _ _).trans
      (by have := card_image_le (s := B) (f := fun x ↦ x - step L i); omega))
  have hiso : min #S #Sᶜ ≤ 2 * d * #γ := by
    have h1 := card_mul_card_compl_le S
    have h2 : L * ∑ i, #(crossing S (step L i)) ≤ 2 * d * #γ := by
      refine (Nat.mul_le_mul_left _ (sum_le_sum fun i _ ↦ hb i)).trans ?_
      rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
      calc L * (d * (2 * k)) = 2 * d * (L * k) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ ht
    have h3 : L ^ d * min #S #Sᶜ ≤ 2 * (#S * #Sᶜ) := by
      rw [← hV]
      rcases le_total #S #Sᶜ with h | h
      · rw [min_eq_left h]
        nlinarith
      · rw [min_eq_right h]
        nlinarith
    exact Nat.le_of_mul_le_mul_left (h3.trans (h1.trans (Nat.mul_le_mul_left _ h2)))
      (by positivity)
  -- the columns without a cell
  set P : Finset (Fin d → ZMod L) := γ.image Fin.tail with hP
  have hcol : ∀ y ∉ P, φ (at' 0 y) = φ (at' t y) := fun y hy ↦ by
    have h1 : ∀ n : ℕ, φ (at' (n : ZMod L) y) = φ (at' 0 y) := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih =>
        have h2 : part κ γ (at' (n : ZMod L) y) 0 = 0 := ite_eq_right fun h ↦ hy <| h.elim
          (fun h ↦ mem_image.2 ⟨_, h, by simp [at']⟩)
          fun h ↦ mem_image.2 ⟨_, h, by rw [at_time]; simp [at']⟩
        rw [← hφ, grad, at_time] at h2
        rw [Nat.cast_succ, ← CharTwo.add_eq_zero.1 h2, ih]
    have h2 := h1 t.val
    rw [ZMod.natCast_zmod_val] at h2
    exact h2.symm
  have hfin : ∀ c, #{y : Fin d → ZMod L | φ (at' t y) ≠ c} ≤ 2 * d * #γ →
      #{y : Fin d → ZMod L | φ (at' 0 y) ≠ c} ≤ (2 * d + 1) * #γ := fun c hc ↦ by
    have h1 : ({y | φ (at' 0 y) ≠ c} : Finset (Fin d → ZMod L)) ⊆
        ({y | φ (at' t y) ≠ c} : Finset (Fin d → ZMod L)) ∪ P := fun y hy ↦ by
      by_cases h : y ∈ P
      · exact mem_union_right _ h
      · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, by
          rw [← hcol y h]; exact (mem_filter.1 hy).2⟩)
    have h2 : #P ≤ #γ := card_image_le
    have := (card_le_card h1).trans (card_union_le _ _)
    rw [add_mul, one_mul]
    omega
  rcases min_choice #S #Sᶜ with h1 | h1
  · exact ⟨0, hfin 0 (h1 ▸ hiso)⟩
  · refine ⟨1, hfin 1 ?_⟩
    have hSc : Sᶜ = ({y | φ (at' t y) ≠ 1} : Finset (Fin d → ZMod L)) := by
      ext y
      have h01 : ∀ c : ZMod 2, ¬ c ≠ 0 ↔ c ≠ 1 := by decide
      simp only [hS, mem_compl, mem_filter, mem_univ, true_and]
      exact h01 _
    rw [← hSc]
    exact h1 ▸ hiso

open scoped Classical in
/-- **The potential of a component in the slice.** -/
theorem exists_potential_part
    (hκ : ∀ p a b, InBox p a → InBox p b → a ∉ K → b ∉ K → κ a = κ b)
    {γ : Finset (Fin (d + 1) → ZMod L)} (hγ : γ ∈ clusters (boxGraph L (d + 1)) K)
    (hL : #γ < L ^ d) :
    ∃ ψ : (Fin (d + 1) → ZMod L) → ZMod 2, (∀ x i, grad ψ x i = part κ γ x i) ∧
      #{y : Fin d → ZMod L | ψ (at' 0 y) ≠ 0} ≤ if Meets γ then (2 * d + 1) * #γ else 0 := by
  have hL' : L * #γ < L ^ (d + 1) := by
    rw [pow_succ']
    exact Nat.mul_lt_mul_of_pos_left hL (NeZero.pos L)
  obtain ⟨φ, hφ⟩ := exists_potential (part_fluxFree hκ hγ) fun i ↦ by
    obtain ⟨x, hx⟩ := exists_line hL' i
    refine ⟨x, fun n ↦ ite_eq_right fun h ↦ h.elim (hx n) fun h ↦ hx (n + 1) ?_⟩
    rwa [succ_nsmul, ← add_assoc]
  suffices h : ∃ c, #{y : Fin d → ZMod L | φ (at' 0 y) ≠ c} ≤
      if Meets γ then (2 * d + 1) * #γ else 0 by
    obtain ⟨c, hc⟩ := h
    refine ⟨fun x ↦ φ x + c, fun x i ↦ ?_, le_trans (card_le_card fun y hy ↦ ?_) hc⟩
    · rw [← hφ]
      simp only [grad]
      linear_combination CharTwo.add_self_eq_zero c
    · refine mem_filter.2 ⟨mem_univ _, fun h ↦ (mem_filter.1 hy).2 ?_⟩
      change φ (at' 0 y) + c = 0
      rw [h]
      exact CharTwo.add_self_eq_zero c
  split_ifs with h
  · exact exists_const hφ
  · refine ⟨φ (at' 0 0), (card_eq_zero.2 (filter_eq_empty_iff.2 fun y _ ↦ not_not.2 ?_)).le⟩
    refine eq_of_hyperplane (i := 0) (t := 0) (fun x j hx hj ↦ ?_) (by simp [at']) (by simp [at'])
    have h1 : part κ γ x j = 0 := ite_eq_right fun h2 ↦ h (h2.elim (fun h2 ↦ ⟨x, h2, hx⟩)
      fun h2 ↦ ⟨_, h2, by simp [step_ne (Ne.symm hj), hx]⟩)
    rw [← hφ] at h1
    exact (CharTwo.add_eq_zero.1 h1).symm

open scoped Classical in
/-- **The slice is of one kind, up to cells near the components that meet it.** -/
theorem exists_sea (hκ : ∀ p a b, InBox p a → InBox p b → a ∉ K → b ∉ K → κ a = κ b)
    (hL : ∀ γ ∈ clusters (boxGraph L (d + 1)) K, #γ < L ^ d) :
    ∃ c : ZMod 2, #{y : Fin d → ZMod L | κ (at' 0 y) ≠ c} ≤
      ∑ γ ∈ clusters (boxGraph L (d + 1)) K, if Meets γ then (2 * d + 1) * #γ else 0 := by
  have h1 := fun γ : clusters (boxGraph L (d + 1)) K ↦
    exists_potential_part hκ γ.property (hL _ γ.property)
  choose ψ hψ1 hψ2 using h1
  have h2 : ∀ x i, κ x + ∑ γ, ψ γ x = κ (x + step L i) + ∑ γ, ψ γ (x + step L i) := fun x i ↦ by
    have h3 : grad κ x i = ∑ γ, grad (ψ γ) x i := by
      rw [← sum_part hκ x i, sum_congr rfl fun γ _ ↦ hψ1 γ x i,
        ← sum_coe_sort (clusters (boxGraph L (d + 1)) K) fun γ ↦ part κ γ x i]
    simp only [grad, sum_add_distrib] at h3
    linear_combination h3 - CharTwo.add_self_eq_zero (κ (x + step L i)) +
      CharTwo.add_self_eq_zero (∑ γ, ψ γ x)
  have h4 : ∀ x, κ x + ∑ γ, ψ γ x = κ 0 + ∑ γ, ψ γ 0 := fun x ↦
    forall_of_step (P := fun x ↦ κ x + ∑ γ, ψ γ x = κ 0 + ∑ γ, ψ γ 0)
      (fun x i hx ↦ (h2 x i).symm.trans hx) (x := 0) rfl x
  refine ⟨κ 0 + ∑ γ, ψ γ 0, ?_⟩
  have h3 : ({y | κ (at' 0 y) ≠ κ 0 + ∑ γ, ψ γ 0} : Finset (Fin d → ZMod L)) ⊆
      univ.biUnion fun γ : clusters (boxGraph L (d + 1)) K ↦ {y | ψ γ (at' 0 y) ≠ 0} :=
    fun y hy ↦ by
      have h5 : ∑ γ, ψ γ (at' 0 y) ≠ 0 := fun h ↦ by
        have h6 := h4 (at' 0 y)
        rw [h, add_zero] at h6
        exact (mem_filter.1 hy).2 h6
      obtain ⟨γ, -, h6⟩ := exists_ne_zero_of_sum_ne_zero h5
      exact mem_biUnion.2 ⟨γ, mem_univ _, mem_filter.2 ⟨mem_univ _, h6⟩⟩
  refine (card_le_card h3).trans (card_biUnion_le.trans ?_)
  rw [← sum_coe_sort (clusters (boxGraph L (d + 1)) K) fun γ ↦
    if Meets γ then (2 * d + 1) * #γ else 0]
  exact sum_le_sum fun γ _ ↦ hψ2 γ

open scoped Classical in
/-- The cells of `K` in the slice. -/
theorem card_slice_le : #{y : Fin d → ZMod L | at' 0 y ∈ K} ≤
    ∑ γ ∈ clusters (boxGraph L (d + 1)) K, if Meets γ then (2 * d + 1) * #γ else 0 := by
  have h1 : ({y | at' 0 y ∈ K} : Finset (Fin d → ZMod L)).image (at' 0) ⊆
      (clusters (boxGraph L (d + 1)) K).biUnion fun γ ↦ if Meets γ then γ else ∅ := fun x hx ↦ by
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
    have hK := (mem_filter.1 hy).2
    have h2 := self_mem_clusterAt (G := boxGraph L (d + 1)) hK
    refine mem_biUnion.2 ⟨_, clusterAt_mem hK, ?_⟩
    rw [ite_eq_left ⟨_, h2, by simp [at']⟩]
    exact h2
  rw [← card_image_of_injective _ (at_injective 0)]
  refine (card_le_card h1).trans (card_biUnion_le.trans (sum_le_sum fun γ _ ↦ ?_))
  split_ifs
  · exact Nat.le_mul_of_pos_left _ (by omega)
  · simp

/-! ### The weight of the components that meet a set -/

section Moments

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {Ω : Type*} [Fintype Ω]
  {W : Ω → ℝ} {R : Ω → Finset V} {Z u : ℝ}

open scoped Classical in
/-- The connected sets that meet `T`, sorted by their size. -/
theorem sum_isCluster_meet_le {Δ : ℕ} (hΔ : ∀ v, G.degree v ≤ Δ) (hΔ1 : 1 ≤ Δ) (T : Finset V)
    {f : ℕ → ℝ} (hf : ∀ k, 0 ≤ f k) :
    ∑ γ : Finset V with IsCluster G γ ∧ ∃ v ∈ γ, v ∈ T, f #γ ≤
      #T * ∑ k ∈ Icc 1 (Fintype.card V), (Δ ^ 2 : ℝ) ^ k * f k := by
  have h1 : ({γ : Finset V | IsCluster G γ ∧ ∃ v ∈ γ, v ∈ T} : Finset (Finset V)) ⊆
      T.biUnion fun v ↦ {γ | v ∈ γ ∧ IsCluster G γ} := fun γ hγ ↦ by
    obtain ⟨-, h, v, hv, hT⟩ := mem_filter.1 hγ
    exact mem_biUnion.2 ⟨v, hT, mem_filter.2 ⟨mem_univ _, hv, h⟩⟩
  refine (sum_le_sum_of_subset_of_nonneg h1 fun _ _ _ ↦ hf _).trans ?_
  have h0 : ∀ S : Finset V, ∑ γ ∈ S.biUnion (fun v ↦ {γ | v ∈ γ ∧ IsCluster G γ}), f #γ ≤
      ∑ v ∈ S, ∑ γ : Finset V with v ∈ γ ∧ IsCluster G γ, f #γ := fun S ↦ by
    induction S using Finset.induction_on with
    | empty => simp
    | insert v S hv ih =>
      rw [biUnion_insert, sum_insert hv]
      refine le_trans ?_ (add_le_add_right ih _)
      rw [← sum_union_inter]
      exact le_add_of_nonneg_right (sum_nonneg fun _ _ ↦ hf _)
  refine (h0 T).trans ?_
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun v _ ↦ ?_
  have h2 : ∀ γ ∈ ({γ : Finset V | v ∈ γ ∧ IsCluster G γ} : Finset (Finset V)),
      #γ ∈ Icc 1 (Fintype.card V) := fun γ hγ ↦
    mem_Icc.2 ⟨Finset.card_pos.2 ⟨v, (mem_filter.1 hγ).2.1⟩, card_le_univ _⟩
  rw [← sum_fiberwise_of_maps_to h2]
  refine sum_le_sum fun k _ ↦ ?_
  have h3 : #{γ : Finset V | v ∈ γ ∧ #γ = k ∧ (G.induce (γ : Set V)).Connected} ≤ (Δ ^ 2) ^ k := by
    refine (G.card_connected_induce_mem_le hΔ v k).trans ?_
    rw [← pow_mul]
    exact Nat.pow_le_pow_right hΔ1 (by omega)
  calc _ = ∑ γ ∈ ({γ : Finset V | v ∈ γ ∧ IsCluster G γ} : Finset (Finset V)).filter
        (fun γ ↦ #γ = k), f k := sum_congr rfl fun γ hγ ↦ by rw [(mem_filter.1 hγ).2]
    _ ≤ (#{γ : Finset V | v ∈ γ ∧ #γ = k ∧ (G.induce (γ : Set V)).Connected} : ℝ) * f k := by
        rw [sum_const, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right (Nat.cast_le.2 (card_le_card fun γ hγ ↦ ?_)) (hf k)
        obtain ⟨g1, g2⟩ := mem_filter.1 hγ
        obtain ⟨-, g3, g4⟩ := mem_filter.1 g1
        exact mem_filter.2 ⟨mem_univ _, g3, g2, g4⟩
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast h3) (hf k)

open scoped Classical in
/-- **The size of the components that meet `T` has an exponential moment**, proportional to the
number of the elements of `T`. -/
theorem sum_weight_meet_le (hW : ∀ ω, 0 ≤ W ω) (hZ : 0 ≤ Z) (hu : 0 ≤ u)
    (hR : ∀ A : Finset V, (∑ ω, if A ⊆ R ω then W ω else 0) ≤ Z * u ^ #A) {Δ : ℕ}
    (hΔ : ∀ v, G.degree v ≤ Δ) (hΔ1 : 1 ≤ Δ) (T : Finset V) {C : ℝ} (hC : 0 ≤ C)
    (hsmall : Δ ^ 2 * (Real.exp C * u) ≤ 1 / 2) (s : ℝ) :
    (∑ ω, if s ≤ ∑ γ ∈ clusters G (R ω), (if ∃ v ∈ γ, v ∈ T then C * #γ else 0) then W ω else 0) ≤
      Z * Real.exp (-s + #T * (2 * (Δ ^ 2 * (Real.exp C * u)))) := by
  set φ : Finset V → ℝ := fun γ ↦ if ∃ v ∈ γ, v ∈ T then C * #γ else 0 with hφ
  have hφ0 : ∀ γ, 0 ≤ φ γ := fun γ ↦ by
    simp only [hφ]
    split_ifs <;> positivity
  set a : Finset V → ℝ := fun γ ↦ Real.exp (φ γ) - 1 with ha
  have ha0 : ∀ γ, 0 ≤ a γ := fun γ ↦ sub_nonneg.2 (Real.one_le_exp (hφ0 γ))
  have h1 := sum_prod_clusters_le (G := G) hW hZ hu hR ha0
  have h2 : ∀ ω, (if s ≤ ∑ γ ∈ clusters G (R ω), φ γ then W ω else 0) ≤
        Real.exp (-s) * (W ω * ∏ γ ∈ clusters G (R ω), (1 + a γ)) := fun ω ↦ by
    split_ifs with h
    · have h3 : ∏ γ ∈ clusters G (R ω), (1 + a γ) =
          Real.exp (∑ γ ∈ clusters G (R ω), φ γ) := by
        rw [Real.exp_sum]
        exact prod_congr rfl fun γ _ ↦ by simp only [ha]; ring
      rw [h3, mul_left_comm, ← Real.exp_add]
      exact le_mul_of_one_le_right (hW ω) (Real.one_le_exp (by linarith))
    · exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (hW ω) (prod_nonneg fun γ _ ↦ by
        have := ha0 γ; linarith))
  have h3 : ∑ γ : Finset V with IsCluster G γ, a γ * u ^ #γ ≤
      #T * (2 * (Δ ^ 2 * (Real.exp C * u))) := by
    have h4 : ∀ γ : Finset V, a γ * u ^ #γ ≤
        if ∃ v ∈ γ, v ∈ T then (Real.exp C * u) ^ #γ else 0 := fun γ ↦ by
      simp only [ha, hφ]
      split_ifs
      · rw [mul_pow, ← Real.exp_natCast_mul, mul_comm C]
        exact mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one) (pow_nonneg hu _)
      · simp
    refine (sum_le_sum fun γ _ ↦ h4 γ).trans ?_
    rw [← sum_filter, filter_filter]
    refine (sum_isCluster_meet_le (G := G) hΔ hΔ1 T (f := fun k ↦ (Real.exp C * u) ^ k)
      fun k ↦ by positivity).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    simp only [← mul_pow]
    have h6 := sum_pow_le (by positivity) hsmall 1 (Fintype.card V)
    rwa [pow_one] at h6
  calc _ ≤ ∑ ω, Real.exp (-s) * (W ω * ∏ γ ∈ clusters G (R ω), (1 + a γ)) :=
        sum_le_sum fun ω _ ↦ h2 ω
    _ ≤ Real.exp (-s) * (Z * Real.exp (#T * (2 * (Δ ^ 2 * (Real.exp C * u))))) := by
        rw [← mul_sum]
        refine mul_le_mul_of_nonneg_left (h1.trans ?_) (Real.exp_pos _).le
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h3) hZ
    _ = _ := by rw [Real.exp_add]; ring

end Moments

/-- The number that has to be small. -/
def largeness (d : ℕ) (u : ℝ) : ℝ :=
  ((3 ^ (d + 1) : ℕ) : ℝ) ^ 2 * (Real.exp (2 * d + 1) * u)

/-- The weight of one large component. -/
theorem pow_le_exp {N w : ℝ} {V : ℕ} (hN : 1 ≤ N) (hw : 0 ≤ w) (hw1 : w ≤ 1 / 16) :
    w ^ V ≤ Real.exp (-((V : ℝ) / (8 * N))) := by
  have g1 : (1 / 16 : ℝ) ≤ Real.exp (-(1 / (8 * N))) := by
    have g2 := Real.add_one_le_exp (-(1 / (8 * N)))
    have g3 : 1 / (8 * N) ≤ 1 / 8 :=
      div_le_div_of_nonneg_left one_pos.le (by norm_num) (by linarith)
    linarith
  refine (pow_le_pow_left₀ hw (hw1.trans g1) _).trans (le_of_eq ?_)
  rw [← Real.exp_natCast_mul]
  congr 1
  ring

/-- The weight of many cells in components. -/
theorem exp_le_exp_half {N V x : ℝ} (hN : 1 ≤ N) (hV : 0 ≤ V) (hx : x ≤ 1 / (16 * N)) :
    Real.exp (-(V / (4 * N)) + V * (2 * x)) ≤ Real.exp (-(V / (8 * N))) := by
  have hN0 : 0 < N := by linarith
  refine Real.exp_le_exp.2 ?_
  have g1 := mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ 2 * V)
  have g2 : 2 * V * (1 / (16 * N)) = V / (8 * N) := by
    field_simp
    ring
  have g3 : V / (4 * N) = 2 * (V / (8 * N)) := by
    field_simp
    ring
  linarith

open scoped Classical in
/-- **Large components are improbable.** The exponent is the volume of a slice. -/
theorem sum_bad_le {Ω : Type*} [Fintype Ω] {W : Ω → ℝ} (hW : ∀ ω, 0 ≤ W ω)
    {R : Ω → Finset (Fin (d + 1) → ZMod L)} {Z u : ℝ} (hZ : 0 ≤ Z) (hu : 0 ≤ u)
    (hbad : ∀ A, (∑ ω, if A ⊆ R ω then W ω else 0) ≤ Z * u ^ #A) {N : ℕ} (hN : 1 ≤ N)
    (hsmall : 16 * N * largeness d u ≤ 1) :
    (∑ ω, if (∀ γ ∈ clusters (boxGraph L (d + 1)) (R ω), #γ < L ^ d) ∧
        4 * N * ∑ γ ∈ clusters (boxGraph L (d + 1)) (R ω),
          (if Meets γ then (2 * d + 1) * #γ else 0) < L ^ d then 0 else W ω) ≤
      3 * L ^ (d + 1) * Real.exp (-(L ^ d / (8 * N))) * Z := by
  have hdeg : ∀ v, (boxGraph L (d + 1)).degree v ≤ 3 ^ (d + 1) := fun v ↦ by
    convert degree_boxGraph_le v
  have hN0 : (1 : ℝ) ≤ N := Nat.one_le_cast.2 hN
  have hL1 : (1 : ℝ) ≤ L := Nat.one_le_cast.2 (NeZero.pos L)
  have hV : (1 : ℝ) ≤ (L : ℝ) ^ d := one_le_pow₀ hL1
  have hV' : (1 : ℝ) ≤ (L : ℝ) ^ (d + 1) := one_le_pow₀ hL1
  set x := largeness d u with hx
  have hx0 : 0 ≤ x := by rw [hx]; unfold largeness; positivity
  have hx1 : x ≤ 1 / (16 * N) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hx2 : x ≤ 1 / 16 := hx1.trans (div_le_div_of_nonneg_left one_pos.le (by norm_num)
    (by linarith))
  have hxu : ((3 ^ (d + 1) : ℕ) : ℝ) ^ 2 * u ≤ x := by
    rw [hx, largeness]
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hu (Real.one_le_exp (by positivity)))
      (by positivity)
  set T : Finset (Fin (d + 1) → ZMod L) := univ.image (at' 0) with hT
  have hTc : (#T : ℝ) = (L : ℝ) ^ d := by
    rw [hT, card_image_of_injective _ (at_injective 0), card_univ, Fintype.card_fun, ZMod.card,
      Fintype.card_fin]
    push_cast
    rfl
  have hTm : ∀ γ : Finset (Fin (d + 1) → ZMod L), (∃ v ∈ γ, v ∈ T) ↔ Meets γ := fun γ ↦ by
    refine exists_congr fun v ↦ and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · obtain ⟨y, -, rfl⟩ := mem_image.1 h
      simp [at']
    · exact mem_image.2 ⟨Fin.tail v, mem_univ _, by rw [← h, at_tail]⟩
  have h1 := sum_large_cluster_le (G := boxGraph L (d + 1)) hW hZ hu (fun A ↦ by convert hbad A)
    (fun v ↦ by convert hdeg v) (Nat.one_le_pow _ _ (by norm_num)) (by linarith) (L ^ d)
  have h2 := sum_weight_meet_le (G := boxGraph L (d + 1)) hW hZ hu (fun A ↦ by convert hbad A)
    (fun v ↦ by convert hdeg v) (Nat.one_le_pow _ _ (by norm_num)) T
    (C := 2 * d + 1) (by positivity) (by change x ≤ _; linarith) ((L : ℝ) ^ d / (4 * N))
  have hcard : (Fintype.card (Fin (d + 1) → ZMod L) : ℝ) = (L : ℝ) ^ (d + 1) := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    push_cast
    rfl
  rw [hcard] at h1
  rw [hTc] at h2
  simp only [hTm] at h2
  have h3 : ∀ ω, (if (∀ γ ∈ clusters (boxGraph L (d + 1)) (R ω), #γ < L ^ d) ∧
      4 * N * ∑ γ ∈ clusters (boxGraph L (d + 1)) (R ω),
        (if Meets γ then (2 * d + 1) * #γ else 0) < L ^ d then 0 else W ω) ≤
      (if ∃ γ ∈ clusters (boxGraph L (d + 1)) (R ω), L ^ d ≤ #γ then W ω else 0) +
      (if (L : ℝ) ^ d / (4 * N) ≤ ∑ γ ∈ clusters (boxGraph L (d + 1)) (R ω),
        (if Meets γ then (2 * d + 1 : ℝ) * #γ else 0) then W ω else 0) := fun ω ↦ by
    have g0 : ∀ (P : Prop) [Decidable P], 0 ≤ if P then W ω else 0 := fun P _ ↦ by
      split_ifs
      exacts [hW ω, le_rfl]
    by_cases h4 : (∀ γ ∈ clusters (boxGraph L (d + 1)) (R ω), #γ < L ^ d) ∧
      4 * N * ∑ γ ∈ clusters (boxGraph L (d + 1)) (R ω),
        (if Meets γ then (2 * d + 1) * #γ else 0) < L ^ d
    · rw [ite_eq_left h4]
      exact add_nonneg (g0 _) (g0 _)
    rw [ite_eq_right h4]
    by_cases h5 : ∃ γ ∈ clusters (boxGraph L (d + 1)) (R ω), L ^ d ≤ #γ
    · rw [ite_eq_left h5]
      exact le_add_of_nonneg_right (g0 _)
    by_cases h6 : (L : ℝ) ^ d / (4 * N) ≤ ∑ γ ∈ clusters (boxGraph L (d + 1)) (R ω),
        (if Meets γ then (2 * d + 1 : ℝ) * #γ else 0)
    · rw [ite_eq_left h6]
      exact le_add_of_nonneg_left (g0 _)
    exfalso
    push Not at h5
    refine h4 ⟨h5, ?_⟩
    have h7 := not_le.1 h6
    rw [lt_div_iff₀ (by positivity), mul_comm] at h7
    have h8 : ((∑ γ ∈ clusters (boxGraph L (d + 1)) (R ω),
        (if Meets γ then (2 * d + 1) * #γ else 0) : ℕ) : ℝ) =
        ∑ γ ∈ clusters (boxGraph L (d + 1)) (R ω),
          (if Meets γ then (2 * d + 1 : ℝ) * #γ else 0) := by
      rw [Nat.cast_sum]
      exact sum_congr rfl fun γ _ ↦ by split_ifs <;> push_cast <;> rfl
    rw [← h8] at h7
    exact_mod_cast h7
  set q := Real.exp (-((L : ℝ) ^ d / (8 * N))) with hq
  have h5 : (((3 ^ (d + 1) : ℕ) : ℝ) ^ 2 * u) ^ L ^ d ≤ q := by
    have g1 := pow_le_exp (V := L ^ d) hN0 (by positivity) (hxu.trans hx2)
    rwa [Nat.cast_pow L d] at g1
  have h6 : Real.exp (-((L : ℝ) ^ d / (4 * N)) + (L : ℝ) ^ d * (2 * x)) ≤ q :=
    exp_le_exp_half hN0 (by positivity) hx1
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  refine (sum_le_sum fun ω _ ↦ h3 ω).trans ?_
  rw [sum_add_distrib]
  refine (add_le_add h1 h2).trans ?_
  calc _ ≤ 2 * (L : ℝ) ^ (d + 1) * Z * q + Z * q := by
        refine add_le_add (mul_le_mul_of_nonneg_left h5 (by positivity))
          (mul_le_mul_of_nonneg_left h6 hZ)
    _ ≤ 2 * (L : ℝ) ^ (d + 1) * Z * q + (L : ℝ) ^ (d + 1) * (Z * q) :=
        add_le_add_right (le_mul_of_one_le_left (by positivity) hV') _
    _ = _ := by ring

/-! ### A time window as a circle -/

open scoped Classical in
/-- **Cells that are bad because of one of two others.** If at most two cells have the same image
under `π₀`, and the same for `π₁`, then the joint bound for the images gives one for the cells. -/
theorem sum_either_le {X Y Ω : Type*} [Fintype X] [Fintype Ω] {W : Ω → ℝ} (hW : ∀ ω, 0 ≤ W ω)
    {Z v : ℝ} (hZ : 0 ≤ Z) (hv : 0 ≤ v) (hv1 : v ≤ 1) {B : Ω → Y → Prop}
    (hB : ∀ S : Finset Y, (∑ ω, if ∀ y ∈ S, B ω y then W ω else 0) ≤ Z * (v ^ 4) ^ #S)
    {π₀ π₁ : X → Y} (h₀ : ∀ y, #{x | π₀ x = y} ≤ 2) (h₁ : ∀ y, #{x | π₁ x = y} ≤ 2)
    (A : Finset X) :
    (∑ ω, if A ⊆ ({x | B ω (π₀ x) ∨ B ω (π₁ x)} : Finset X) then W ω else 0) ≤
      Z * (2 * v) ^ #A := by
  have hfib : ∀ {π : X → Y}, (∀ y, #{x | π x = y} ≤ 2) → ∀ D : Finset X, #D ≤ 2 * #(D.image π) :=
    fun {π} h D ↦ card_le_mul_card_image D 2 fun y _ ↦
      (card_le_card (filter_subset_filter _ (subset_univ D))).trans (h y)
  have key : ∀ D ∈ A.powerset, (v ^ 4) ^ #((A \ D).image π₀ ∪ D.image π₁) ≤ v ^ #A := fun D hD ↦ by
    rw [← pow_mul]
    refine pow_le_pow_of_le_one hv hv1 ?_
    have g1 := hfib h₀ (A \ D)
    have g2 := hfib h₁ D
    have g3 := card_le_card (subset_union_left (s₁ := (A \ D).image π₀) (s₂ := D.image π₁))
    have g4 := card_le_card (subset_union_right (s₁ := (A \ D).image π₀) (s₂ := D.image π₁))
    have g5 := card_sdiff_add_card_eq_card (mem_powerset.1 hD)
    omega
  calc _ ≤ ∑ ω, ∑ D ∈ A.powerset,
        (if ∀ y ∈ (A \ D).image π₀ ∪ D.image π₁, B ω y then W ω else 0) :=
        sum_le_sum fun ω _ ↦ by
          have g0 : ∀ (P : Prop) [Decidable P], 0 ≤ if P then W ω else 0 := fun P _ ↦ by
            split_ifs
            exacts [hW ω, le_rfl]
          split_ifs with h
          · refine le_trans (le_of_eq ?_) (single_le_sum (fun D _ ↦ g0 _)
              (mem_powerset.2 (filter_subset (fun x ↦ B ω (π₁ x)) A)))
            rw [ite_eq_left]
            intro y hy
            rcases mem_union.1 hy with hy | hy
            · obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
              obtain ⟨hxA, hx1⟩ := mem_sdiff.1 hx
              exact (mem_filter.1 (h hxA)).2.resolve_right fun h2 ↦
                hx1 (mem_filter.2 ⟨hxA, h2⟩)
            · obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
              exact (mem_filter.1 hx).2
          · exact sum_nonneg fun D _ ↦ g0 _
    _ = ∑ D ∈ A.powerset, ∑ ω,
        (if ∀ y ∈ (A \ D).image π₀ ∪ D.image π₁, B ω y then W ω else 0) := sum_comm
    _ ≤ ∑ D ∈ A.powerset, Z * v ^ #A := sum_le_sum fun D hD ↦
        (hB _).trans (mul_le_mul_of_nonneg_left (key D hD) hZ)
    _ = _ := by
        rw [sum_const, card_powerset, nsmul_eq_mul, mul_pow]
        push_cast
        ring

/-- The time window `0, …, ℓ - 1`, run forward and back on a circle of the length `2 ℓ`. -/
def foldTime (ℓ : ℕ) (t : ZMod (2 * ℓ)) : ℕ := if t.val < ℓ then t.val else 2 * ℓ - 1 - t.val

variable {ℓ : ℕ} [NeZero ℓ]

theorem foldTime_lt (t : ZMod (2 * ℓ)) : foldTime ℓ t < ℓ := by
  have := NeZero.pos ℓ
  have := ZMod.val_lt t
  unfold foldTime
  split_ifs <;> omega

@[simp] theorem foldTime_zero : foldTime ℓ 0 = 0 := by
  have := NeZero.pos ℓ
  unfold foldTime
  simp [this]

/-- Neighbours on the circle are neighbours in the window, or equal. -/
theorem foldTime_add_one (t : ZMod (2 * ℓ)) : foldTime ℓ (t + 1) = foldTime ℓ t ∨
    foldTime ℓ (t + 1) = foldTime ℓ t + 1 ∨ foldTime ℓ t = foldTime ℓ (t + 1) + 1 := by
  have h0 := NeZero.pos ℓ
  have h1 := ZMod.val_lt t
  have h2 : (t + 1).val = if t.val + 1 = 2 * ℓ then 0 else t.val + 1 := by
    have : Fact (1 < 2 * ℓ) := ⟨by omega⟩
    rw [ZMod.val_add, ZMod.val_one]
    split_ifs with h
    · rw [h, Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by omega)
  unfold foldTime
  rw [h2]
  split_ifs <;> omega

/-- At most two times have the same place in the window. -/
theorem card_foldTime_le (n : ℕ) : #{t : ZMod (2 * ℓ) | foldTime ℓ t = n} ≤ 2 := by
  have h1 : ({t : ZMod (2 * ℓ) | foldTime ℓ t = n} : Finset _).image ZMod.val ⊆
      {n, 2 * ℓ - 1 - n} := fun k hk ↦ by
    obtain ⟨t, ht, rfl⟩ := mem_image.1 hk
    have h2 := (mem_filter.1 ht).2
    have h3 := ZMod.val_lt t
    unfold foldTime at h2
    rw [mem_insert, mem_singleton]
    split_ifs at h2 <;> omega
  rw [← card_image_of_injective _ (ZMod.val_injective _)]
  exact (card_le_card h1).trans card_le_two

end LGT.SliceClusters

end
