/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ClusterMoments
import LGTLean.Net.TorusPotential
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Two phases on the torus `(ℤ/L)^d`

Let `K` be a set of cells of the torus `(ℤ/L)^d`, `d ≥ 2`, and let the other cells be of two kinds,
such that two of them in one cube of `2 ^ d` cells are of the same kind.

* `LGT.TorusClusters.exists_sea`: **if each connected component of `K` has less than `L ^ (d - 1)`
  cells, then all cells outside of `K` are of one kind, up to at most
  `Σ 2 d min (#γ ^ d) (L #γ)` cells**, the sum over the components `γ`.
* `LGT.TorusClusters.sum_bad_le`: **if given cells `A` belong to a random set `K` with at most the
  weight `Z u ^ #A`, `u` small, then a component with at least `L ^ (d - 1)` cells, or a sum as
  above of at least `L ^ d / (4 N)`, has at most the weight `3 L ^ d e^{- L ^ (d - 1) / (8 N)} Z`.**
  The exponent is proportional to the area of a wall between the two kinds.

*Proof.* Take the change of the kind from a cell to its neighbour, as an element of `ℤ/2`. Each
component has its own part of this field, the changes at its cells. In a square there are cells of
at most one component, so each part has no flux. A component with less than `L ^ (d - 1)` cells
misses a line in each direction, so its part is the gradient of a potential with values in `ℤ/2`
(`LGT.TorusPotential.exists_potential`). By the isoperimetric inequality this potential has one of
its values on at most `2 d L #γ` cells. If the component has less than `L` cells, then the potential
is constant outside of the product of the projections of the component, which has at most `#γ ^ d`
cells. For `d = 2` see also `LGTLean/Net/PlanarClusters.lean`.
-/

open Finset Function

noncomputable section

namespace LGT.TorusClusters

open RandomClusters TorusPotential

variable {L d : ℕ}

/-- The cells of a cube. -/
def InBox (p a : Fin d → ZMod L) : Prop := ∀ i, a i = p i ∨ a i = p i + 1

/-- Two cells are neighbours if they belong to one cube. -/
def boxGraph (L d : ℕ) : SimpleGraph (Fin d → ZMod L) where
  Adj a b := a ≠ b ∧ ∃ p, InBox p a ∧ InBox p b
  symm := ⟨fun _ _ ⟨h, p, h1, h2⟩ ↦ ⟨h.symm, p, h2, h1⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

theorem inBox_self (p : Fin d → ZMod L) : InBox p p := fun _ ↦ .inl rfl

theorem inBox_step (p : Fin d → ZMod L) (i : Fin d) : InBox p (p + step L i) := fun j ↦ by
  by_cases h : j = i
  · subst h
    exact .inr (by simp)
  · exact .inl (by simp [step_ne h])

theorem inBox_step_step (p : Fin d → ZMod L) {i j : Fin d} (hij : i ≠ j) :
    InBox p (p + step L i + step L j) := fun k ↦ by
  by_cases h : k = i
  · subst h
    exact .inr (by simp [step_ne hij])
  · by_cases h' : k = j
    · subst h'
      exact .inr (by simp [step_ne h])
    · exact .inl (by simp [step_ne h, step_ne h'])

open scoped Classical in
/-- The number of the neighbours. -/
theorem degree_boxGraph_le [NeZero L] (a : Fin d → ZMod L) : (boxGraph L d).degree a ≤ 3 ^ d := by
  set φ : (Fin d → Fin 3) → Fin d → ZMod L := fun z i ↦ a i + ((z i : ℕ) : ZMod L) - 1 with hφ
  have h1 : (boxGraph L d).neighborFinset a ⊆ univ.image φ := fun b hb ↦ by
    have hadj : (boxGraph L d).Adj a b := by simpa using hb
    obtain ⟨-, p, h1, h2⟩ := hadj
    have h3 : ∀ i, ∃ z : Fin 3, b i = a i + ((z : ℕ) : ZMod L) - 1 := fun i ↦ by
      rcases h1 i with h1 | h1 <;> rcases h2 i with h2 | h2 <;> rw [h1, h2]
      · exact ⟨1, by simp⟩
      · refine ⟨2, ?_⟩
        change p i + 1 = p i + ((2 : ℕ) : ZMod L) - 1
        push_cast
        ring
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
    choose z hz using h3
    exact mem_image.2 ⟨z, mem_univ _, funext fun i ↦ (hz i).symm⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  exact (card_le_card h1).trans (card_image_le.trans (by simp))

/-! ### The part of a component -/

variable {K : Finset (Fin d → ZMod L)} {κ : (Fin d → ZMod L) → ZMod 2}

/-- The part of the change at the cells of `γ`. -/
def part (κ : (Fin d → ZMod L) → ZMod 2) (γ : Finset (Fin d → ZMod L)) (x : Fin d → ZMod L)
    (i : Fin d) : ZMod 2 := if x ∈ γ ∨ x + step L i ∈ γ then grad κ x i else 0

/-- In a cube with a cell of a component the part is the whole change. -/
theorem part_eq_grad (hκ : ∀ p a b, InBox p a → InBox p b → a ∉ K → b ∉ K → κ a = κ b)
    {γ : Finset (Fin d → ZMod L)} (hγ : γ ∈ clusters (boxGraph L d) K) {p c x : Fin d → ZMod L}
    (hc : InBox p c) (hcγ : c ∈ γ) {i : Fin d} (hx : InBox p x) (hx' : InBox p (x + step L i)) :
    part κ γ x i = grad κ x i := by
  have h1 : ∀ a, InBox p a → a ∈ K → a ∈ γ := fun a ha haK ↦ by
    by_cases h : c = a
    · exact h ▸ hcγ
    · exact mem_of_adj hγ hcγ haK ⟨h, p, hc, ha⟩
  unfold part
  split_ifs with h
  · rfl
  · push Not at h
    rw [grad, hκ p x _ hx hx' (fun h2 ↦ h.1 (h1 _ hx h2)) fun h2 ↦ h.2 (h1 _ hx' h2)]
    exact (CharTwo.add_self_eq_zero _).symm

/-- **The part of a component has no flux.** -/
theorem part_fluxFree (hκ : ∀ p a b, InBox p a → InBox p b → a ∉ K → b ∉ K → κ a = κ b)
    {γ : Finset (Fin d → ZMod L)} (hγ : γ ∈ clusters (boxGraph L d) K) : FluxFree (part κ γ) :=
  fun x i j ↦ by
    by_cases hij : i = j
    · rw [hij]
    have b0 := inBox_self x
    have b1 := inBox_step x i
    have b2 := inBox_step x j
    have b3 := inBox_step_step x hij
    have b4 := inBox_step_step x (Ne.symm hij)
    by_cases h : ∃ c, InBox x c ∧ c ∈ γ
    · obtain ⟨c, hc, hcγ⟩ := h
      rw [part_eq_grad hκ hγ hc hcγ b0 b1, part_eq_grad hκ hγ hc hcγ b1 b3,
        part_eq_grad hκ hγ hc hcγ b0 b2, part_eq_grad hκ hγ hc hcγ b2 b4]
      exact fluxFree_grad κ x i j
    · push Not at h
      have h1 : ∀ a i, InBox x a → InBox x (a + step L i) → part κ γ a i = 0 := fun a i ha hb ↦
        ite_eq_right fun h2 ↦ h2.elim (h a ha) (h _ hb)
      rw [h1 _ _ b0 b1, h1 _ _ b1 b3, h1 _ _ b0 b2, h1 _ _ b2 b4]

/-- **The parts add up to the whole change.** -/
theorem sum_part (hκ : ∀ p a b, InBox p a → InBox p b → a ∉ K → b ∉ K → κ a = κ b)
    (x : Fin d → ZMod L) (i : Fin d) :
    ∑ γ ∈ clusters (boxGraph L d) K, part κ γ x i = grad κ x i := by
  have hp1 := inBox_self x
  have hp2 := inBox_step x i
  by_cases h : ∃ c, InBox x c ∧ c ∈ K ∧ (c = x ∨ c = x + step L i)
  · obtain ⟨c, hc, hcK, -⟩ := h
    have h1 := clusterAt_mem (G := boxGraph L d) hcK
    have h2 := self_mem_clusterAt (G := boxGraph L d) hcK
    have h3 : ∀ γ ∈ clusters (boxGraph L d) K, γ ≠ clusterAt (boxGraph L d) K c →
        part κ γ x i = 0 := fun γ hγ hne ↦ by
      have h4 : ∀ a, InBox x a → a ∈ γ → False := fun a ha haγ ↦ by
        have h5 : c ∈ γ := by
          by_cases h6 : a = c
          · exact h6 ▸ haγ
          · exact mem_of_adj hγ haγ hcK ⟨h6, x, ha, hc⟩
        exact disjoint_left.1 (disjoint_clusters hγ h1 hne) h5 h2
      exact ite_eq_right fun h3 ↦ h3.elim (h4 _ hp1) (h4 _ hp2)
    rw [sum_eq_single_of_mem _ h1 h3]
    exact part_eq_grad hκ h1 hc h2 hp1 hp2
  · push Not at h
    have h1 : x ∉ K := fun hK ↦ (h x hp1 hK).1 rfl
    have h2 : x + step L i ∉ K := fun hK ↦ (h _ hp2 hK).2 rfl
    rw [grad, hκ x x _ hp1 hp2 h1 h2, CharTwo.add_self_eq_zero]
    refine sum_eq_zero fun γ hγ ↦ ite_eq_right fun h3 ↦ ?_
    exact h3.elim (fun h4 ↦ h1 (subset_of_mem_clusters hγ h4))
      fun h4 ↦ h2 (subset_of_mem_clusters hγ h4)

/-! ### The cells that a component encloses -/

variable [NeZero L]

/-- A bound for the number of the cells that a component with `k` cells encloses. -/
def enclosed (L d k : ℕ) : ℕ := 2 * d * min (k ^ d) (L * k)

/-- Few cells miss a line in each direction. -/
theorem exists_line {γ : Finset (Fin d → ZMod L)} (hγ : L * #γ < L ^ d) (i : Fin d) :
    ∃ x, ∀ n : ℕ, x + n • step L i ∉ γ := by
  by_contra! h
  have h1 : (univ : Finset (Fin d → ZMod L)) ⊆ (range L ×ˢ γ).image fun q ↦ q.2 - q.1 • step L i :=
    fun x _ ↦ by
      obtain ⟨n, hn⟩ := h x
      have h2 : (n % L) • step L i = n • step L i := by
        funext j
        by_cases hj : j = i
        · subst hj
          simp
        · simp [step_ne hj]
      refine mem_image.2 ⟨(n % L, x + n • step L i), mem_product.2
        ⟨mem_range.2 (Nat.mod_lt _ (NeZero.pos L)), hn⟩, ?_⟩
      simp only [h2]
      ring
  have h2 := (card_le_card h1).trans card_image_le
  rw [card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin, card_product, card_range] at h2
  omega

/-- A component with less than `L` cells: outside of the product of its projections the potential is
constant. -/
theorem min_card_le_pow (hd : 2 ≤ d) {γ : Finset (Fin d → ZMod L)} {φ : (Fin d → ZMod L) → ZMod 2}
    (hφ : ∀ x i, grad φ x i = part κ γ x i) (hsmall : #γ < L) :
    min #({x | φ x ≠ 0} : Finset (Fin d → ZMod L)) #({x | φ x ≠ 0} : Finset (Fin d → ZMod L))ᶜ ≤
      #γ ^ d := by
  set P : Fin d → Finset (ZMod L) := fun i ↦ γ.image fun x ↦ x i with hP
  have hfree : ∀ i, ∃ t, t ∉ P i := fun i ↦ by
    have h1 : #(P i) < #(univ : Finset (ZMod L)) := by
      rw [card_univ, ZMod.card]
      exact card_image_le.trans_lt hsmall
    obtain ⟨t, -, ht⟩ := exists_mem_notMem_of_card_lt_card h1
    exact ⟨t, ht⟩
  choose x₀ hx₀ using hfree
  have hplane : ∀ i x y, x i = y i → x i ∉ P i → φ x = φ y := fun i x y hxy hx ↦
    eq_of_hyperplane (i := i) (t := x i) (fun z j hz hj ↦ by
      have h1 : part κ γ z j = 0 := ite_eq_right fun h ↦ hx (h.elim
        (fun h ↦ mem_image.2 ⟨z, h, hz⟩) fun h ↦ mem_image.2 ⟨_, h, by
          simp [step_ne (Ne.symm hj), hz]⟩)
      rw [← hφ] at h1
      exact (CharTwo.add_eq_zero.1 h1).symm) rfl hxy.symm
  have hout : ∀ x, x ∉ Fintype.piFinset P → φ x = φ x₀ := fun x hx ↦ by
    rw [Fintype.mem_piFinset, not_forall] at hx
    obtain ⟨i, hi⟩ := hx
    have : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.2 hd
    obtain ⟨j, hj⟩ := exists_ne i
    have h1 : φ x = φ (update x₀ i (x i)) := hplane i _ _ (by simp) hi
    have h2 : φ x₀ = φ (update x₀ i (x i)) := hplane j _ _ (by simp [hj]) (hx₀ j)
    rw [h1, h2]
  have hcard : #(Fintype.piFinset P) ≤ #γ ^ d := by
    rw [Fintype.card_piFinset]
    calc ∏ i, #(P i) ≤ ∏ _i : Fin d, #γ := prod_le_prod fun i _ ↦ card_image_le
      _ = #γ ^ d := by simp
  refine le_trans ?_ hcard
  by_cases h0 : φ x₀ = 0
  · refine (min_le_left _ _).trans (card_le_card fun x hx ↦ ?_)
    by_contra h1
    exact (mem_filter.1 hx).2 ((hout x h1).trans h0)
  · refine (min_le_right _ _).trans (card_le_card fun x hx ↦ ?_)
    by_contra h1
    refine (mem_compl.1 hx) (mem_filter.2 ⟨mem_univ _, ?_⟩)
    rw [hout x h1]
    exact h0

/-- **The potential of a component** is different from zero on few cells. -/
theorem exists_potential_part (hd : 2 ≤ d)
    (hκ : ∀ p a b, InBox p a → InBox p b → a ∉ K → b ∉ K → κ a = κ b)
    {γ : Finset (Fin d → ZMod L)} (hγ : γ ∈ clusters (boxGraph L d) K) (hL : L * #γ < L ^ d) :
    ∃ ψ : (Fin d → ZMod L) → ZMod 2, (∀ x i, grad ψ x i = part κ γ x i) ∧
      #{x | ψ x ≠ 0} ≤ enclosed L d #γ := by
  obtain ⟨φ, hφ⟩ := exists_potential (part_fluxFree hκ hγ) fun i ↦ by
    obtain ⟨x, hx⟩ := exists_line hL i
    refine ⟨x, fun n ↦ ite_eq_right fun h ↦ h.elim (hx n) fun h ↦ hx (n + 1) ?_⟩
    rwa [succ_nsmul, ← add_assoc]
  -- the two values
  set S : Finset (Fin d → ZMod L) := {x | φ x ≠ 0} with hS
  have hSc : Sᶜ = ({x | φ x + 1 ≠ 0} : Finset (Fin d → ZMod L)) := by
    ext x
    have h01 : ∀ c : ZMod 2, ¬ c ≠ 0 ↔ c + 1 ≠ 0 := by decide
    simp only [hS, mem_compl, mem_filter, mem_univ, true_and]
    exact h01 _
  have hV : #S + #Sᶜ = L ^ d := by
    rw [card_add_card_compl, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have hLpos : 0 < L := NeZero.pos L
  -- it is enough to bound the smaller part
  suffices h : min #S #Sᶜ ≤ enclosed L d #γ by
    rcases min_choice #S #Sᶜ with h1 | h1
    · exact ⟨φ, hφ, h1 ▸ h⟩
    · refine ⟨fun x ↦ φ x + 1, fun x i ↦ ?_, by rw [← hSc]; exact h1 ▸ h⟩
      rw [← hφ]
      simp only [grad]
      linear_combination CharTwo.add_self_eq_zero (1 : ZMod 2)
  -- the boundary
  have hb : ∀ i, #(crossing S (step L i)) ≤ 2 * #γ := fun i ↦ by
    have h1 : crossing S (step L i) ⊆ γ ∪ γ.image fun x ↦ x - step L i := fun x hx ↦ by
      by_contra h2
      rw [mem_union, not_or] at h2
      have h3 : part κ γ x i = 0 := ite_eq_right fun h ↦ h.elim h2.1 fun h ↦
        h2.2 (mem_image.2 ⟨_, h, by ring⟩)
      rw [← hφ] at h3
      have h4 : φ x = φ (x + step L i) := CharTwo.add_eq_zero.1 h3
      refine (mem_filter.1 hx).2 ?_
      simp only [hS, mem_filter, mem_univ, true_and, h4]
    exact (card_le_card h1).trans ((card_union_le _ _).trans
      (by have := card_image_le (s := γ) (f := fun x ↦ x - step L i); omega))
  have hiso : min #S #Sᶜ ≤ 2 * d * (L * #γ) := by
    have h1 := card_mul_card_compl_le S
    have h2 : L * ∑ i, #(crossing S (step L i)) ≤ 2 * d * (L * #γ) := by
      refine (Nat.mul_le_mul_left _ (sum_le_sum fun i _ ↦ hb i)).trans (le_of_eq ?_)
      rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
      ring
    have h3 : L ^ d * min #S #Sᶜ ≤ 2 * (#S * #Sᶜ) := by
      rw [← hV]
      rcases le_total #S #Sᶜ with h | h
      · rw [min_eq_left h]
        nlinarith
      · rw [min_eq_right h]
        nlinarith
    have h4 : 0 < L ^ d := by positivity
    exact Nat.le_of_mul_le_mul_left (h3.trans (h1.trans (Nat.mul_le_mul_left _ h2))) h4
  unfold enclosed
  rw [← Nat.mul_min_mul_left]
  refine le_min ?_ hiso
  rcases le_or_gt L #γ with hlarge | hsmall
  · -- many cells
    refine hiso.trans (Nat.mul_le_mul_left _ ?_)
    calc L * #γ ≤ #γ * #γ := Nat.mul_le_mul_right _ hlarge
      _ = #γ ^ 2 := (sq _).symm
      _ ≤ #γ ^ d := Nat.pow_le_pow_right (by omega) hd
  · exact (min_card_le_pow hd hφ hsmall).trans (Nat.le_mul_of_pos_left _ (by omega))

open scoped Classical in
/-- **All cells are of one kind, up to those that the components enclose.** -/
theorem exists_sea (hd : 2 ≤ d)
    (hκ : ∀ p a b, InBox p a → InBox p b → a ∉ K → b ∉ K → κ a = κ b)
    (hL : ∀ γ ∈ clusters (boxGraph L d) K, L * #γ < L ^ d) :
    ∃ c : ZMod 2, #{x | κ x ≠ c} ≤ ∑ γ ∈ clusters (boxGraph L d) K, enclosed L d #γ := by
  have h1 := fun γ : clusters (boxGraph L d) K ↦
    exists_potential_part hd hκ γ.property (hL _ γ.property)
  choose ψ hψ1 hψ2 using h1
  have h2 : ∀ x i, κ x + ∑ γ, ψ γ x = κ (x + step L i) + ∑ γ, ψ γ (x + step L i) := fun x i ↦ by
    have h3 : grad κ x i = ∑ γ, grad (ψ γ) x i := by
      rw [← sum_part hκ x i, sum_congr rfl fun γ _ ↦ hψ1 γ x i,
        ← sum_coe_sort (clusters (boxGraph L d) K) fun γ ↦ part κ γ x i]
    simp only [grad, sum_add_distrib] at h3
    linear_combination h3 - CharTwo.add_self_eq_zero (κ (x + step L i)) +
      CharTwo.add_self_eq_zero (∑ γ, ψ γ x)
  have h4 : ∀ x, κ x + ∑ γ, ψ γ x = κ 0 + ∑ γ, ψ γ 0 := fun x ↦
    forall_of_step (P := fun x ↦ κ x + ∑ γ, ψ γ x = κ 0 + ∑ γ, ψ γ 0)
      (fun x i hx ↦ (h2 x i).symm.trans hx) (x := 0) rfl x
  refine ⟨κ 0 + ∑ γ, ψ γ 0, ?_⟩
  have h3 : ({x | κ x ≠ κ 0 + ∑ γ, ψ γ 0} : Finset (Fin d → ZMod L)) ⊆
      univ.biUnion fun γ : clusters (boxGraph L d) K ↦ {x | ψ γ x ≠ 0} := fun x hx ↦ by
    have h5 : ∑ γ, ψ γ x ≠ 0 := fun h ↦ by
      have h6 := h4 x
      rw [h, add_zero] at h6
      exact (mem_filter.1 hx).2 h6
    obtain ⟨γ, -, h6⟩ := exists_ne_zero_of_sum_ne_zero h5
    exact mem_biUnion.2 ⟨γ, mem_univ _, mem_filter.2 ⟨mem_univ _, h6⟩⟩
  refine (card_le_card h3).trans (card_biUnion_le.trans ?_)
  rw [← sum_coe_sort (clusters (boxGraph L d) K) fun γ ↦ enclosed L d #γ]
  exact sum_le_sum fun γ _ ↦ hψ2 γ

/-! ### The weight of large components -/

theorem enclosed_le_mul (L d k : ℕ) : (enclosed L d k : ℝ) ≤ 2 * d * L * k := by
  have h1 : enclosed L d k ≤ 2 * d * (L * k) := Nat.mul_le_mul_left _ (min_le_right _ _)
  have h2 : (enclosed L d k : ℝ) ≤ 2 * d * (L * k) := by exact_mod_cast h1
  linarith

theorem enclosed_le_pow (d L : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    (enclosed L d k : ℝ) ≤ (2 * d * 2 ^ d) ^ k := by
  have h1 : enclosed L d k ≤ (2 * d * 2 ^ d) ^ k := by
    refine (Nat.mul_le_mul_left _ (min_le_left _ _)).trans ?_
    rw [mul_pow, ← pow_mul, mul_comm d k, pow_mul]
    exact Nat.mul_le_mul (Nat.le_self_pow (by omega) _)
      (Nat.pow_le_pow_left (Nat.lt_two_pow_self).le d)
  exact_mod_cast h1

omit [NeZero L] in
theorem le_enclosed (hL : 0 < L) (hd : 2 ≤ d) (k : ℕ) : k ≤ enclosed L d k := by
  have h1 : k ≤ min (k ^ d) (L * k) :=
    le_min (Nat.le_self_pow (by omega) k) (Nat.le_mul_of_pos_left k hL)
  exact h1.trans (Nat.le_mul_of_pos_left _ (by omega))

/-- The number that has to be small. -/
def largeness (d : ℕ) (u : ℝ) : ℝ :=
  ((3 ^ d : ℕ) : ℝ) ^ 2 * (2 * d * 2 ^ d * Real.exp (2 * d) * u)

/-- The exponent in `LGT.TorusClusters.sum_bad_le`. -/
theorem exp_bad_le {l V A N x : ℝ} (hV : l * A = V) (hl : 0 < l) (hN : 0 < N)
    (hx : x ≤ 1 / (16 * N)) (hA : 0 ≤ A) :
    Real.exp (-(V / (4 * N) / l) + V * (2 * x) / l) ≤ Real.exp (-(A / (8 * N))) := by
  refine Real.exp_le_exp.2 ?_
  have h6 : -(V / (4 * N) / l) + V * (2 * x) / l = -(A / (4 * N)) + A * (2 * x) := by
    rw [← hV]
    field_simp
  have h7 := mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ 2 * A)
  have h8 : 2 * A * (1 / (16 * N)) = A / (8 * N) := by
    field_simp
    ring
  have h9 : A / (4 * N) = 2 * (A / (8 * N)) := by
    field_simp
    ring
  rw [h6, h9]
  linarith

open scoped Classical in
/-- **Large components are improbable.** The exponent is the area of a wall. -/
theorem sum_bad_le (hd : 2 ≤ d) {Ω : Type*} [Fintype Ω] {W : Ω → ℝ} (hW : ∀ ω, 0 ≤ W ω)
    {R : Ω → Finset (Fin d → ZMod L)} {Z u : ℝ} (hZ : 0 ≤ Z) (hu : 0 ≤ u)
    (hbad : ∀ A, (∑ ω, if A ⊆ R ω then W ω else 0) ≤ Z * u ^ #A) {N : ℕ} (hN : 1 ≤ N)
    (hsmall : 16 * N * largeness d u ≤ 1) :
    (∑ ω, if (∀ γ ∈ clusters (boxGraph L d) (R ω), L * #γ < L ^ d) ∧
        4 * N * ∑ γ ∈ clusters (boxGraph L d) (R ω), enclosed L d #γ < L ^ d then 0 else W ω) ≤
      3 * L ^ d * Real.exp (-(L ^ (d - 1) / (8 * N))) * Z := by
  have hdeg : ∀ v, (boxGraph L d).degree v ≤ 3 ^ d := fun v ↦ by
    convert degree_boxGraph_le v
  have hN0 : (1 : ℝ) ≤ N := Nat.one_le_cast.2 hN
  have hd1 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hLpos : 0 < L := NeZero.pos L
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 hLpos
  set x := largeness d u with hx
  have hx0 : 0 ≤ x := by rw [hx]; unfold largeness; positivity
  have hx1 : x ≤ 1 / (16 * N) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hx2 : x ≤ 1 / 16 := hx1.trans (div_le_div_of_nonneg_left one_pos.le (by norm_num)
    (by linarith))
  have hxu : ((3 ^ d : ℕ) : ℝ) ^ 2 * u ≤ x := by
    rw [hx, largeness]
    refine mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hu ?_) (by positivity)
    have h1 : (1 : ℝ) ≤ 2 ^ d := one_le_pow₀ one_le_two
    have h2 : 1 ≤ Real.exp (2 * d) := Real.one_le_exp (by positivity)
    have h3 : (1 : ℝ) ≤ 2 * d := by linarith
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h3 h1) h2
  have hpow : L * L ^ (d - 1) = L ^ d := by
    rw [← pow_succ']
    congr 1
    omega
  have hpow' : (L : ℝ) * (L : ℝ) ^ (d - 1) = (L : ℝ) ^ d := by exact_mod_cast hpow
  have h1 := sum_large_cluster_le (G := boxGraph L d) hW hZ hu (fun A ↦ by convert hbad A)
    (fun v ↦ by convert hdeg v) (Nat.one_le_pow _ _ (by norm_num)) (by linarith) (L ^ (d - 1))
  have h2 := sum_weight_clusters_le (G := boxGraph L d) hW hZ hu (fun A ↦ by convert hbad A)
    (fun v ↦ by convert hdeg v) (Nat.one_le_pow _ _ (by norm_num))
    (φ := fun k ↦ (enclosed L d k : ℝ)) (fun k ↦ Nat.cast_nonneg _) (A := 2 * d)
    (B := 2 * d * 2 ^ d) (by positivity) hL0 (enclosed_le_mul L d)
    (fun k hk ↦ enclosed_le_pow d L hk) (by change x ≤ _; linarith) ((L : ℝ) ^ d / (4 * N))
  have hcard : (Fintype.card (Fin d → ZMod L) : ℝ) = (L : ℝ) ^ d := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    push_cast
    rfl
  rw [hcard] at h1 h2
  have hV : (1 : ℝ) ≤ (L : ℝ) ^ d := one_le_pow₀ (Nat.one_le_cast.2 hLpos)
  have h3 : ∀ ω, (if (∀ γ ∈ clusters (boxGraph L d) (R ω), L * #γ < L ^ d) ∧
      4 * N * ∑ γ ∈ clusters (boxGraph L d) (R ω), enclosed L d #γ < L ^ d then 0 else W ω) ≤
      (if ∃ γ ∈ clusters (boxGraph L d) (R ω), L ^ (d - 1) ≤ #γ then W ω else 0) +
      (if (L : ℝ) ^ d / (4 * N) ≤
        ∑ γ ∈ clusters (boxGraph L d) (R ω), (enclosed L d #γ : ℝ) then W ω else 0) := fun ω ↦ by
    have g0 : ∀ (P : Prop) [Decidable P], 0 ≤ if P then W ω else 0 := fun P _ ↦ by
      split_ifs
      exacts [hW ω, le_rfl]
    by_cases h4 : (∀ γ ∈ clusters (boxGraph L d) (R ω), L * #γ < L ^ d) ∧
      4 * N * ∑ γ ∈ clusters (boxGraph L d) (R ω), enclosed L d #γ < L ^ d
    · rw [ite_eq_left h4]
      exact add_nonneg (g0 _) (g0 _)
    · rw [ite_eq_right h4]
      by_cases h5 : ∃ γ ∈ clusters (boxGraph L d) (R ω), L ^ (d - 1) ≤ #γ
      · rw [ite_eq_left h5]
        exact le_add_of_nonneg_right (g0 _)
      · push Not at h5
        have h6 : L ^ d ≤ 4 * N * ∑ γ ∈ clusters (boxGraph L d) (R ω), enclosed L d #γ :=
          not_lt.1 fun h ↦ h4 ⟨fun γ hγ ↦ by
            rw [← hpow]
            exact Nat.mul_lt_mul_of_pos_left (h5 γ hγ) hLpos, h⟩
        have h7 : (L : ℝ) ^ d ≤
            4 * N * ∑ γ ∈ clusters (boxGraph L d) (R ω), (enclosed L d #γ : ℝ) := by
          exact_mod_cast h6
        rw [ite_eq_left (show (L : ℝ) ^ d / (4 * N) ≤
          ∑ γ ∈ clusters (boxGraph L d) (R ω), (enclosed L d #γ : ℝ) by
            rw [div_le_iff₀' (by positivity)]
            exact h7)]
        exact le_add_of_nonneg_left (g0 _)
  set E := Real.exp (-((L : ℝ) ^ (d - 1) / (8 * N))) with hE
  have h4 : (((3 ^ d : ℕ) : ℝ) ^ 2 * u) ^ L ^ (d - 1) ≤ E := by
    have h5 : ((3 ^ d : ℕ) : ℝ) ^ 2 * u ≤ Real.exp (-(1 / (8 * N))) := by
      have h6 := Real.add_one_le_exp (-(1 / (8 * N : ℝ)))
      have h7 : 1 / (8 * N : ℝ) ≤ 1 / 8 :=
        div_le_div_of_nonneg_left one_pos.le (by norm_num) (by linarith)
      linarith
    refine (pow_le_pow_left₀ (by positivity) h5 _).trans (le_of_eq ?_)
    rw [← Real.exp_natCast_mul, hE]
    congr 1
    push_cast
    ring
  have h5 := exp_bad_le hpow' hL0 (by linarith : (0 : ℝ) < N) hx1
    (by positivity)
  calc _ ≤ _ := sum_le_sum fun ω _ ↦ h3 ω
    _ ≤ 2 * (L : ℝ) ^ d * Z * E + Z * E := by
        rw [sum_add_distrib]
        exact add_le_add (h1.trans (mul_le_mul_of_nonneg_left h4 (by positivity)))
          (h2.trans (mul_le_mul_of_nonneg_left h5 hZ))
    _ ≤ _ := by
        have h6 : 0 ≤ Z * E := by positivity
        nlinarith

end LGT.TorusClusters

end
