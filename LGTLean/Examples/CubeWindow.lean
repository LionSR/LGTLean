/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CircleState
import LGTLean.Examples.CubeChains
import LGTLean.Net.TorusClusters

/-!
# The density of the aligned links is not intermediate, in every dimension

The theory in two fields of a finite group on the torus `(ℤ/L)^d`, `L = 2 ℓ`, `d ≥ 2`, with both
phases allowed, confinement and the Higgs phase. Consider the cubes in one half slab. Two cubes with
a common vertex that are not off are in the same phase.

* `LGT.Hypercubic.not_window`: **if the components of the cubes that are off are small**, then the
  density of the aligned links is nearly zero or nearly one.
* `LGT.Hypercubic.sum_window_le`: **intermediate densities have at most the part
  `3 L ^ d e^{- L ^ (d - 1) / (8 N)}` of the weight of the closed histories.** The exponent is
  proportional to the area of a wall between the two phases.
* `LGT.Hypercubic.window_le`: **the same for the square of the ground state.**

The estimate for the components is in `LGTLean/Net/TorusClusters.lean`.
-/

open Finset Function Filter Topology
open scoped Matrix

noncomputable section

namespace LGT.Hypercubic

open GroupElement MatterVariables ReflectedCells RandomClusters TorusClusters

variable {d ℓ : ℕ} [NeZero ℓ]

/-! ### One half slab -/

section Slab

variable {G : Type*} [Group G] {hd : 2 ≤ d} {r N : ℕ}
  {s : ℕ → Link (2 * ℓ) d ⊕ (Fin d → ZMod (2 * ℓ)) → G}

omit [NeZero ℓ] in
/-- Two cells of one box have a common vertex, as cubes. -/
theorem exists_vertex_of_inBox {p a b : Fin d → ZMod (2 * ℓ)} (ha : TorusClusters.InBox p a)
    (hb : TorusClusters.InBox p b) :
    ∃ v, VertexIn a v ∧ VertexIn b v := by
  have key : ∀ a, TorusClusters.InBox p a → VertexIn a fun i ↦ p i + 1 :=
    fun a ha i ↦ by
      rcases ha i with h | h
      · exact .inr (by rw [h])
      · exact .inl h.symm
  exact ⟨_, key a ha, key b hb⟩

open scoped Classical in
/-- The cubes that are off. -/
def offCubes (hd : 2 ≤ d) (r : ℕ) (s : ℕ → Link (2 * ℓ) d ⊕ (Fin d → ZMod (2 * ℓ)) → G) :
    Finset (Fin d → ZMod (2 * ℓ)) := {b | IsOff (fun _ ↦ True) hd r b s}

open scoped Classical in
/-- Nearly all cubes are in the Higgs phase, or nearly none. -/
theorem cubes_pure
    (hL : ∀ γ ∈ clusters (boxGraph (2 * ℓ) d) (offCubes hd r s), 2 * ℓ * #γ < (2 * ℓ) ^ d)
    (hT : 4 * N * ∑ γ ∈ clusters (boxGraph (2 * ℓ) d) (offCubes hd r s), enclosed (2 * ℓ) d #γ <
      (2 * ℓ) ^ d) :
    4 * N * #(offCubes hd r s) < (2 * ℓ) ^ d ∧
      (4 * N * #{b | InPhase hd r (phaseOf true) b s} < (2 * ℓ) ^ d ∨
        4 * N * #{b | ¬ InPhase hd r (phaseOf true) b s} < (2 * ℓ) ^ d) := by
  set K := offCubes hd r s with hK
  set κ : (Fin d → ZMod (2 * ℓ)) → ZMod 2 := fun b ↦
    if InPhase hd r (phaseOf true) b s then 1 else 0 with hκd
  have hph : ∀ b ∉ K, ∃ κ', InPhase hd r (phaseOf κ') b s := fun b hb ↦ by
    obtain ⟨κ', -, h⟩ := exists_phaseOf fun h ↦ hb (mem_filter.2 ⟨mem_univ _, h⟩)
    exact ⟨κ', h⟩
  have hκ : ∀ p a b, TorusClusters.InBox p a → TorusClusters.InBox p b → a ∉ K → b ∉ K →
      κ a = κ b :=
    fun p a b ha hb hak hbk ↦ by
      obtain ⟨v, hv, hv'⟩ := exists_vertex_of_inBox ha hb
      obtain ⟨κ₁, h3⟩ := hph a hak
      obtain ⟨κ₂, h4⟩ := hph b hbk
      have h5 : InPhase hd r (phaseOf true) a s ↔ InPhase hd r (phaseOf true) b s := by
        obtain rfl := phaseOf_eq_space h3 h4 hv hv'
        refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
        · obtain rfl := phaseOf_eq_space h h4 hv hv'
          exact h4
        · obtain rfl := phaseOf_eq_space h3 h hv hv'
          exact h3
      simp only [hκd, h5]
  obtain ⟨c, hc⟩ := exists_sea hd hκ hL
  set T := ∑ γ ∈ clusters (boxGraph (2 * ℓ) d) K, enclosed (2 * ℓ) d #γ with hTd
  have hoff : #K ≤ T := by
    rw [← sum_card_clusters (G := boxGraph (2 * ℓ) d) (K := K)]
    exact sum_le_sum fun γ _ ↦ le_enclosed (NeZero.pos _) hd _
  have hlt : ∀ {n : ℕ}, n ≤ T → 4 * N * n < (2 * ℓ) ^ d := fun h ↦
    (Nat.mul_le_mul_left _ h).trans_lt hT
  refine ⟨hlt hoff, ?_⟩
  have h01 : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
  rcases h01 c with rfl | rfl
  · refine .inl (hlt (le_trans (card_le_card fun p hp ↦ mem_filter.2 ⟨mem_univ _, ?_⟩) hc))
    simp only [hκd, (mem_filter.1 hp).2, ite_true]
    decide
  · refine .inr (hlt (le_trans (card_le_card fun p hp ↦ mem_filter.2 ⟨mem_univ _, ?_⟩) hc))
    simp only [hκd, (mem_filter.1 hp).2, ite_false]
    decide

open scoped Classical in
/-- The number of the aligned links. -/
def alignedCard (U : Link (2 * ℓ) d ⊕ (Fin d → ZMod (2 * ℓ)) → G) : ℕ :=
  #{e | (squares (2 * ℓ) d).Aligned e U}

open scoped Classical in
/-- The links that begin at given cubes. -/
theorem card_links_le {P : Link (2 * ℓ) d → Prop} {B : Finset (Fin d → ZMod (2 * ℓ))}
    (h : ∀ e, P e → e.1 ∈ B) : #{e | P e} ≤ d * #B := by
  refine (card_le_card (t := B ×ˢ univ) fun e he ↦ mem_product.2
    ⟨h e (mem_filter.1 he).2, mem_univ _⟩).trans (le_of_eq ?_)
  rw [card_product, card_univ, Fintype.card_fin, mul_comm]

open scoped Classical in
/-- **If the components of the cubes that are off are small, then the density of the aligned links
is not intermediate.** -/
theorem not_window
    (hL : ∀ γ ∈ clusters (boxGraph (2 * ℓ) d) (offCubes hd r s), 2 * ℓ * #γ < (2 * ℓ) ^ d)
    (hT : 4 * N * ∑ γ ∈ clusters (boxGraph (2 * ℓ) d) (offCubes hd r s), enclosed (2 * ℓ) d #γ <
      (2 * ℓ) ^ d) :
    ¬ (d * (2 * ℓ) ^ d ≤ 2 * N * alignedCard (s 0) ∧
      2 * N * alignedCard (s 0) + d * (2 * ℓ) ^ d ≤ 2 * N * (d * (2 * ℓ) ^ d)) := by
  obtain ⟨h3, h1⟩ := cubes_pure (N := N) hL hT
  set V := (2 * ℓ) ^ d with hV
  have hcard : Fintype.card (Fin d → ZMod (2 * ℓ)) = V := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have hal : ∀ {e : Link (2 * ℓ) d} {κ}, InPhase hd r (phaseOf κ) e.1 s →
      ((squares (2 * ℓ) d).Aligned e (s 0) ↔ κ = true) := fun {e κ} h ↦ by
    refine (aligned_iff_phase h (e := e) ⟨rfl, fun _ _ ↦ near_self _⟩ (Nat.zero_le r)).trans ?_
    cases κ <;> simp [phaseOf]
  have hE : alignedCard (s 0) + #{e | ¬ (squares (2 * ℓ) d).Aligned e (s 0)} = d * V := by
    rw [alignedCard, card_filter_add_card_filter_not, card_univ, Fintype.card_prod, hcard,
      Fintype.card_fin, mul_comm]
  rintro ⟨h4, h5⟩
  rcases h1 with h8 | h8
  · -- the torus is confined
    have h9 : alignedCard (s 0) ≤ d * (#{b | InPhase hd r (phaseOf true) b s} +
        #(offCubes hd r s)) := by
      refine (card_links_le (B := ({b | InPhase hd r (phaseOf true) b s} : Finset _) ∪
        offCubes hd r s) fun e he ↦ ?_).trans (Nat.mul_le_mul_left _ (card_union_le _ _))
      by_cases h10 : IsOff (fun _ ↦ True) hd r e.1 s
      · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, h10⟩)
      · obtain ⟨κ, -, h11⟩ := exists_phaseOf h10
        obtain rfl := (hal h11).1 he
        exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, h11⟩)
    have h10 := Nat.mul_le_mul_left (2 * N) h9
    have h11 : d * (4 * N * #{b | InPhase hd r (phaseOf true) b s} +
        4 * N * #(offCubes hd r s)) < d * (V + V) :=
      Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    linarith
  · have h9 : #{e | ¬ (squares (2 * ℓ) d).Aligned e (s 0)} ≤
        d * #{b | ¬ InPhase hd r (phaseOf true) b s} := by
      convert card_links_le (P := fun e ↦ ¬ (squares (2 * ℓ) d).Aligned e (s 0))
        (B := {b | ¬ InPhase hd r (phaseOf true) b s}) fun e he ↦
          mem_filter.2 ⟨mem_univ _, fun h ↦ he ((hal h).2 rfl)⟩
    have h10 := Nat.mul_le_mul_left (2 * N) h9
    have h11 : d * (4 * N * #{b | ¬ InPhase hd r (phaseOf true) b s}) < d * V :=
      Nat.mul_lt_mul_of_pos_left h8 (by omega)
    have h12 := congrArg (2 * N * ·) hE
    simp only [mul_add] at h12
    linarith

end Slab

/-! ### The closed histories -/

variable {G : Type*} [Group G] [Fintype G]

/-- The configurations with an intermediate number `n` of the links with a property. -/
def IsIntermediate (d ℓ N n : ℕ) : Prop :=
  d * (2 * ℓ) ^ d ≤ 2 * N * n ∧ 2 * N * n + d * (2 * ℓ) ^ d ≤ 2 * N * (d * (2 * ℓ) ^ d)

/-- The part of the intermediate densities. -/
def windowPart (d ℓ N : ℕ) : ℝ :=
  3 * (2 * ℓ) ^ d * Real.exp (-((2 * ℓ) ^ (d - 1) / (8 * N)))

open scoped Classical in
/-- **Intermediate densities are improbable** in the closed histories. -/
theorem sum_window_le {hd : 2 ≤ d} {σ a b J h u : ℝ} (hσ : 0 ≤ σ) (ha : 0 ≤ a) (hJ : 0 ≤ J)
    (hu : 0 ≤ u) {m r : ℕ} [NeZero m] [NeZero r]
    (H : OffBound G ℓ (fun _ ↦ True) hd σ a b J h u m r) {N : ℕ} (hN : 1 ≤ N)
    (hsmall : 16 * N * largeness d u ≤ 1) :
    (∑ g : Hist G d ℓ m r, if IsIntermediate d ℓ N (alignedCard (ReflectedCells.conf g 0)) then
      slabWeight σ a b J h g else 0) ≤
      windowPart d ℓ N * ∑ g : Hist G d ℓ m r, slabWeight σ a b J h g := by
  classical
  have hW0 := fun g : Hist G d ℓ m r ↦ slabWeight_nonneg (b := b) (h := h) hσ ha hJ g
  have hZ0 : 0 ≤ ∑ g : Hist G d ℓ m r, slabWeight σ a b J h g := sum_nonneg fun g _ ↦ hW0 g
  have h0 : ∀ g : Hist G d ℓ m r, ReflectedCells.slab g 0 0 = ReflectedCells.conf g 0 := fun g ↦ by
    funext e
    simp [ReflectedCells.slab, ReflectedCells.conf]
  -- the cubes in the first slab
  have hbad : ∀ A, (∑ g, if A ⊆ offCubes hd r (ReflectedCells.slab g 0) then
      slabWeight σ a b J h g else 0) ≤
        (∑ g : Hist G d ℓ m r, slabWeight σ a b J h g) * u ^ #A := fun A ↦ by
    let f : (Fin d → ZMod (2 * ℓ)) → SpaceTime (Fin d) ℓ m := fun y i ↦ match i with
      | none => 0
      | some i => y i
    have hf : Injective f := fun y y' h ↦ funext fun i ↦ congrFun h (some i)
    have h1 := H (A.map ⟨f, hf⟩)
    rw [card_map] at h1
    refine le_trans (le_of_eq (sum_congr rfl fun g _ ↦ ?_)) h1
    have h2 : A ⊆ offCubes hd r (ReflectedCells.slab g 0) ↔ ∀ b ∈ A.map ⟨f, hf⟩,
        IsOff (fun _ ↦ True) hd r (space b) (ReflectedCells.slab g (b none)) := by
      refine ⟨fun h c hc ↦ ?_, fun h y hy ↦ mem_filter.2 ⟨mem_univ _, ?_⟩⟩
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 hc
        exact (mem_filter.1 (h hy)).2
      · exact h (f y) (Finset.mem_map.2 ⟨y, hy, rfl⟩)
    simp only [h2]
  have h1 := TorusClusters.sum_bad_le hd hW0 hZ0 hu hbad hN hsmall
  push_cast at h1
  refine (sum_le_sum fun g _ ↦ ?_).trans h1
  by_cases h2 : IsIntermediate d ℓ N (alignedCard (ReflectedCells.conf g 0))
  · rw [ite_eq_left h2, ite_eq_right fun h3 ↦ ?_]
    exact not_window (s := ReflectedCells.slab g 0) (hd := hd) (r := r) h3.1 h3.2
      (by rw [h0]; exact h2)
  · rw [ite_eq_right h2]
    split_ifs
    exacts [le_rfl, hW0 g]

/-! ### The ground state -/

/-- The sum over the links and matter variables of a function of the links in the unitary gauge. -/
theorem sum_dress {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
    (Λ : Lattice V E) (F : (E → G) → ℝ) :
    ∑ U : E ⊕ V → G, F (MatterVariables.dress Λ U) = Fintype.card (V → G) * ∑ g, F g := by
  have h1 : ∀ φ : V → G, ∑ g : E → G, F (MatterVariables.dress Λ (Sum.elim g φ)) = ∑ g, F g :=
    fun φ ↦ by
      refine Fintype.sum_equiv (Equiv.piCongrRight fun e ↦ (Equiv.mulLeft (φ (Λ.src e))⁻¹).trans
        (Equiv.mulRight (φ (Λ.dst e)))) _ _ fun g ↦ congrArg F (funext fun e ↦ ?_)
      rw [MatterVariables.dress_apply]
      rfl
  calc _ = ∑ x : (E → G) × (V → G), F (MatterVariables.dress Λ (Sum.elim x.1 x.2)) :=
        Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow _ _ _) _ _ fun U ↦ by
          congr 2
          exact (Sum.elim_comp_inl_inr U).symm
    _ = _ := by
        rw [Fintype.sum_prod_type_right]
        simp only [h1, sum_const, card_univ, nsmul_eq_mul]

open scoped Classical in
/-- **Intermediate densities are improbable in the ground state**, for the configurations of the
links. -/
theorem window_le [DecidableEq G] {hd : 2 ≤ d} {σ a b J h u l : ℝ} (hσ : 0 < σ) (ha : 0 < a)
    (hJ : 0 < J) (hu : 0 ≤ u) (H : ∀ᶠ m : ℕ in atTop, ∀ [NeZero m], ∀ᶠ r : ℕ in atTop, ∀ [NeZero r],
      OffBound G ℓ (fun _ ↦ True) hd σ a b J h u m r) {N : ℕ} (hN : 1 ≤ N)
    (hsmall : 16 * N * largeness d u ≤ 1) {Ω : (Link (2 * ℓ) d → G) → ℝ} (hΩ : ∀ g, 0 < Ω g)
    (hl : eventMatrix (hypercubicTorus (2 * ℓ) d) (hypercubicSquares (2 * ℓ) d) a b J h *ᵥ Ω =
      l • Ω) :
    ∑ g with IsIntermediate d ℓ N #{e | g e = 1}, Ω g ^ 2 ≤
      windowPart d ℓ N * ∑ g, Ω g ^ 2 := by
  set Λ := hypercubicTorus (2 * ℓ) d with hΛ
  set Q : (Link (2 * ℓ) d → G) → Prop := fun g ↦ IsIntermediate d ℓ N #{e | g e = 1} with hQ
  have h0 : ∀ U : Link (2 * ℓ) d ⊕ (Fin d → ZMod (2 * ℓ)) → G,
      alignedCard U = #{e | MatterVariables.dress Λ U e = 1} := fun U ↦ by
    unfold alignedCard
    congr 1
    ext e
    simp only [mem_filter, mem_univ, true_and]
    exact MatterVariables.aligned_iff (Λ := hypercubicTorus (2 * ℓ) d) e U
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.1 H
  have h1 := CircleLaw.weight_le_of_circle
    (a := fun e : Link (2 * ℓ) d ⊕ (Fin d → ZMod (2 * ℓ)) ↦ σ * Squares.rate a J e)
    (fun e ↦ mul_pos hσ (by rcases e with e | v; exacts [ha, hJ]))
      ((isTop_dress (hypercubicSquares (2 * ℓ) d) hΩ hl).scale σ)
        (fun U ↦ Q (MatterVariables.dress Λ U)) (m₀ := m₀) (ε := windowPart d ℓ N) fun m hm _ ↦ by
      filter_upwards [hm₀ m hm] with r hr _
      have h2 := sum_window_le hσ.le ha.le hJ.le hu hr hN hsmall
      have h4 : ∀ g : Hist G d ℓ m r, CircleLaw.law
          (fun e ↦ (r : ℝ)⁻¹ * (σ * Squares.rate a J e / Fintype.card G))
            (fun U ↦ Real.exp ((r : ℝ)⁻¹ * (σ * pot (hypercubicSquares (2 * ℓ) d) b h U))) g =
          slabWeight σ a b J h g := slabLaw_eq_slabWeight hd
      simp only [h4]
      refine le_trans (le_of_eq (sum_congr rfl fun g _ ↦ ?_)) h2
      simp only [hQ, ← h0]
      rfl
  have h2 := sum_dress Λ fun g ↦ if Q g then Ω g ^ 2 else 0
  have h3 := sum_dress Λ fun g ↦ Ω g ^ 2
  rw [h3, mul_left_comm] at h1
  rw [sum_filter]
  refine le_of_mul_le_mul_left (le_trans (le_of_eq ?_) h1)
    (Nat.cast_pos.2 (Fintype.card_pos (α := (Fin d → ZMod (2 * ℓ)) → G)))
  rw [← h2, sum_filter]

end LGT.Hypercubic

end
