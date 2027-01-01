/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.TorusBoundary
import LGTLean.Net.TorusPeierls
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Mixed cubes in models with many colours

Let spins `g_x ∈ S`, `|S| = q`, sit at the vertices of the torus `(ℤ/L)^D`, `L = 4 ℓ`, and let a
link be **ordered** if the spins at its ends agree. The weight is `a^{#disordered} b^{#ordered}`,
`0 ≤ a ≤ b`, as in the Potts model. A cube `x + {0, 1}^D` is **mixed** if it has ordered and
disordered links (`LGT.Potts.IsMixedCube`).

If all cubes `2 b + τ + {0, 1}^D` of one class `τ` are mixed, then the ordered clusters have so many
boundary links that `c ≤ |𝒟| / D - κ (L/2)^D`, `κ = 1 / (2 D (2 D + 1))`, for the number `c` of the
clusters and the set `𝒟` of the disordered links (`LGT.Potts.card_components_add_le`). Hence these
configurations have a total weight of at most `2^{D L^D} q^{-κ (L/2)^D} Z`
(`LGT.Potts.sum_mixed_le`), for **all** `a` and `b`. For large `q` this is small.

*Proof.* A cluster `C` with the boundary `∂C` contributes `1 - |∂C| / (2 D)` to `c - |𝒟| / D`. This
is zero for one vertex and never positive for `C` that is not everything, and it is at most
`-κ |∂C|` if `C` and its complement have two vertices each (`LGTLean/Net/TorusBoundary.lean`). Every
mixed cube contains a boundary link of a cluster with two vertices, and if the complement of the
cluster were one vertex, the cubes that do not contain it would not be mixed. The factor `2^{D L^D}`
is the number of the sets of ordered links.

The idea is that of the proof of first-order transitions for many colours by reflection positivity.
This file mentions no gauge theory; it belongs in QICLean.
-/

open Finset Function

namespace LGT

namespace Potts

variable {D L : ℕ} {S : Type*} [DecidableEq S]

/-! ### Ordered links and clusters -/

/-- The ordered links of a configuration. -/
def orderedLinks [NeZero L] (g : (Fin D → ZMod L) → S) : Finset ((Fin D → ZMod L) × Fin D) :=
  univ.filter fun e ↦ g e.1 = g (e.1 + Pi.single e.2 1)

theorem mem_orderedLinks [NeZero L] {g : (Fin D → ZMod L) → S} {e : (Fin D → ZMod L) × Fin D} :
    e ∈ orderedLinks g ↔ g e.1 = g (e.1 + Pi.single e.2 1) := by simp [orderedLinks]

/-- The graph of a set of links. -/
def linkGraph (O : Finset ((Fin D → ZMod L) × Fin D)) : SimpleGraph (Fin D → ZMod L) :=
  SimpleGraph.fromRel fun x y ↦ ∃ i, (x, i) ∈ O ∧ y = x + Pi.single i 1

theorem connectedComponentMk_eq {O : Finset ((Fin D → ZMod L) × Fin D)}
    {e : (Fin D → ZMod L) × Fin D} (he : e ∈ O) :
    (linkGraph O).connectedComponentMk e.1 =
      (linkGraph O).connectedComponentMk (e.1 + Pi.single e.2 1) := by
  by_cases h : e.1 = e.1 + Pi.single e.2 1
  · rw [← h]
  · refine SimpleGraph.ConnectedComponent.eq.2 (SimpleGraph.Adj.reachable ?_)
    rw [linkGraph, SimpleGraph.fromRel_adj]
    exact ⟨h, .inl ⟨e.2, he, rfl⟩⟩

/-- The spins are constant on the clusters. -/
theorem eq_of_component_eq [NeZero L] {g : (Fin D → ZMod L) → S} {x y : Fin D → ZMod L}
    (h : (linkGraph (orderedLinks g)).connectedComponentMk x =
      (linkGraph (orderedLinks g)).connectedComponentMk y) : g x = g y := by
  obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.eq.1 h
  induction p with
  | nil => rfl
  | cons hadj _ ih =>
    refine Eq.trans ?_ (ih (SimpleGraph.ConnectedComponent.eq.2 ⟨by assumption⟩))
    rw [linkGraph, SimpleGraph.fromRel_adj] at hadj
    rcases hadj.2 with ⟨i, h1, h2⟩ | ⟨i, h1, h2⟩
    · rw [h2]
      exact mem_orderedLinks.1 h1
    · rw [h2]
      exact (mem_orderedLinks.1 h1).symm

noncomputable instance [NeZero L] (O : Finset ((Fin D → ZMod L) × Fin D)) :
    Fintype (linkGraph O).ConnectedComponent := by
  classical
  exact Fintype.ofSurjective (linkGraph O).connectedComponentMk Quot.mk_surjective

/-- **The number of the configurations with given ordered links** is at most `q^c`. -/
theorem card_filter_orderedLinks_le [NeZero L] [Fintype S]
    (O : Finset ((Fin D → ZMod L) × Fin D)) :
    #{g : (Fin D → ZMod L) → S | orderedLinks g = O} ≤
      Fintype.card S ^ Fintype.card (linkGraph O).ConnectedComponent := by
  classical
  rw [← Fintype.card_fun, ← card_univ]
  refine card_le_card_of_injOn (fun g c ↦ g c.out) (fun _ _ ↦ mem_coe.2 (mem_univ _))
    fun g hg g' hg' h ↦ ?_
  have h1 : orderedLinks g = O := by simpa using hg
  have h2 : orderedLinks g' = O := by simpa using hg'
  funext x
  have h3 : (linkGraph O).connectedComponentMk
      ((linkGraph O).connectedComponentMk x).out = (linkGraph O).connectedComponentMk x :=
    Quot.out_eq _
  have h4 := congrFun h ((linkGraph O).connectedComponentMk x)
  simp only at h4
  subst h1
  rw [← eq_of_component_eq h3, h4]
  rw [← h2] at h3 ⊢
  exact eq_of_component_eq h3

/-! ### Mixed cubes -/

/-- The cube `x + {0, 1}^D` is **mixed**: it has ordered and disordered links. -/
def IsMixedCube (g : (Fin D → ZMod L) → S) (x : Fin D → ZMod L) : Prop :=
  (∃ (e : Fin D → Bool) (i : Fin D), g (x + corner L e) = g (x + corner L (flipAt i e))) ∧
    ∃ (e : Fin D → Bool) (i : Fin D), g (x + corner L e) ≠ g (x + corner L (flipAt i e))

/-- A set that contains one vertex of a cube, but not all, has a boundary link in the cube. -/
theorem exists_boundary_edge {x : Fin D → ZMod L} {C : Finset (Fin D → ZMod L)}
    {e₀ e₁ : Fin D → Bool} (h0 : x + corner L e₀ ∈ C) (h1 : x + corner L e₁ ∉ C) :
    ∃ (e : Fin D → Bool) (i : Fin D), x + corner L e ∈ C ∧ x + corner L (flipAt i e) ∉ C := by
  by_contra! h
  refine h1 ?_
  have h2 : ∀ T : Finset (Fin D), x + corner L (fun i ↦ if i ∈ T then e₁ i else e₀ i) ∈ C :=
    fun T ↦ by
      induction T using Finset.induction_on with
      | empty => simpa using h0
      | insert i T hi ih =>
        by_cases he : e₁ i = e₀ i
        · convert ih using 3
          funext k
          by_cases hk : k = i
          · subst hk; simp [hi, he]
          · simp [hk]
        · convert h _ i ih using 3
          funext k
          by_cases hk : k = i
          · subst hk
            simp only [mem_insert, true_or, ite_true, flipAt, update_self, hi, ite_false]
            revert he
            cases e₁ k <;> cases e₀ k <;> simp
          · simp [hk, flipAt]
  simpa using h2 univ

/-- The boundary link of an edge of a cube, with its lower end. -/
theorem exists_mem_boundaryLinks [NeZero L] {x : Fin D → ZMod L} {C : Finset (Fin D → ZMod L)}
    {e : Fin D → Bool} {i : Fin D} (h0 : x + corner L e ∈ C) (h1 : x + corner L (flipAt i e) ∉ C) :
    ∃ e' : Fin D → Bool, (x + corner L e', i) ∈ boundaryLinks C := by
  cases hi : e i
  · refine ⟨e, (mem_boundaryLinks C).2 ?_⟩
    rw [corner_flipAt_of_false hi, ← add_assoc] at h1
    exact fun h ↦ h1 (h.1 h0)
  · refine ⟨flipAt i e, (mem_boundaryLinks C).2 ?_⟩
    have h2 : flipAt i e i = false := by simp [flipAt, hi]
    have h3 := corner_flipAt_of_false (L := L) h2
    rw [flipAt_flipAt] at h3
    rw [add_assoc, ← h3]
    exact fun h ↦ h1 (h.2 h0)

section Components

variable {ℓ : ℕ} [NeZero ℓ] (g : (Fin D → ZMod (2 * (2 * ℓ))) → S)

open scoped Classical in
/-- The vertices of a cluster. -/
noncomputable def cluster (O : Finset ((Fin D → ZMod L) × Fin D)) [NeZero L]
    (c : (linkGraph O).ConnectedComponent) : Finset (Fin D → ZMod L) :=
  univ.filter fun x ↦ (linkGraph O).connectedComponentMk x = c

theorem mem_cluster [NeZero L] {O : Finset ((Fin D → ZMod L) × Fin D)}
    {c : (linkGraph O).ConnectedComponent} {x : Fin D → ZMod L} :
    x ∈ cluster O c ↔ (linkGraph O).connectedComponentMk x = c := by simp [cluster]

/-- Every disordered link is a boundary link of at most two clusters, an ordered one of none. -/
theorem sum_card_boundaryLinks_le [NeZero L] (O : Finset ((Fin D → ZMod L) × Fin D)) :
    ∑ c, #(boundaryLinks (cluster O c)) ≤ 2 * #Oᶜ := by
  classical
  have h1 : ∀ c, #(boundaryLinks (cluster O c)) =
      ∑ e : (Fin D → ZMod L) × Fin D, if e ∈ boundaryLinks (cluster O c) then 1 else 0 :=
    fun c ↦ by simp
  simp only [h1]
  rw [sum_comm, ← sum_add_sum_compl O]
  have h2 : ∀ e ∈ O, ∑ c, (if e ∈ boundaryLinks (cluster O c) then 1 else 0) = 0 := fun e he ↦ by
    refine sum_eq_zero fun c _ ↦ ite_eq_right ?_
    rw [mem_boundaryLinks, mem_cluster, mem_cluster, connectedComponentMk_eq he, not_not]
  have h3 : ∀ e ∈ Oᶜ, ∑ c, (if e ∈ boundaryLinks (cluster O c) then 1 else 0) ≤ 2 := fun e _ ↦ by
    rw [← card_filter]
    refine (card_le_card (t := {(linkGraph O).connectedComponentMk e.1,
      (linkGraph O).connectedComponentMk (e.1 + Pi.single e.2 1)}) fun c hc ↦ ?_).trans card_le_two
    have h4 := (mem_filter.1 hc).2
    rw [mem_boundaryLinks, mem_cluster, mem_cluster] at h4
    simp only [mem_insert, mem_singleton]
    by_contra! h5
    exact h4 ⟨fun h ↦ absurd h.symm h5.1, fun h ↦ absurd h.symm h5.2⟩
  rw [sum_eq_zero h2, zero_add]
  refine (sum_le_sum h3).trans (le_of_eq ?_)
  rw [sum_const, smul_eq_mul, mul_comm]

/-- **The number of the clusters if one class of cubes is mixed**:
`c + (L/2)^D / (2 D (2 D + 1)) ≤ |𝒟| / D`. -/
theorem card_components_add_le (hD : 2 ≤ D) (hL : D + 1 ≤ 2 * (2 * ℓ)) (τ : Fin D → Bool)
    (h : ∀ b, IsMixedCube g (cubeBase τ b)) :
    (Fintype.card (linkGraph (orderedLinks g)).ConnectedComponent : ℝ) +
      ((2 * ℓ) ^ D : ℕ) / (2 * D * (2 * D + 1)) ≤ (#(orderedLinks g)ᶜ : ℝ) / D := by
  classical
  have hℓ : 0 < ℓ := NeZero.pos ℓ
  have hD0 : (0 : ℝ) < D := Nat.cast_pos.2 (by omega)
  set O := orderedLinks g with hO
  -- a cluster with two vertices and a boundary link in every cube of the class
  have hcube : ∀ b, ∃ (c : (linkGraph O).ConnectedComponent) (e : Fin D → Bool) (i : Fin D),
      1 < #(cluster O c) ∧ (cubeBase τ b + corner _ e, i) ∈ boundaryLinks (cluster O c) :=
    fun b ↦ by
      obtain ⟨⟨e, i, h1⟩, e', i', h2⟩ := h b
      set x := cubeBase τ b
      set c := (linkGraph O).connectedComponentMk (x + corner _ e) with hc
      -- the ordered edge lies in one cluster
      have h3 : (linkGraph O).connectedComponentMk (x + corner _ (flipAt i e)) = c := by
        cases hi : e i
        · have h4 : (x + corner (2 * (2 * ℓ)) e, i) ∈ O := by
            rw [hO, mem_orderedLinks]
            rw [corner_flipAt_of_false hi, ← add_assoc] at h1
            exact h1
          have h5 := connectedComponentMk_eq h4
          rw [corner_flipAt_of_false hi, ← add_assoc, hc]
          exact h5.symm
        · have h6 : flipAt i e i = false := by simp [flipAt, hi]
          have h7 := corner_flipAt_of_false (L := 2 * (2 * ℓ)) h6
          rw [flipAt_flipAt] at h7
          have h4 : (x + corner (2 * (2 * ℓ)) (flipAt i e), i) ∈ O := by
            rw [hO, mem_orderedLinks]
            rw [h7, ← add_assoc] at h1
            exact h1.symm
          have h5 := connectedComponentMk_eq h4
          rw [hc, h7, ← add_assoc]
          exact h5
      have h4 : 1 < #(cluster O c) := by
        refine one_lt_card.2 ⟨_, mem_cluster.2 rfl, _, mem_cluster.2 h3, fun h5 ↦ ?_⟩
        have h6 := congrFun (add_left_cancel h5) i
        have : Fact (1 < 2 * (2 * ℓ)) := ⟨by omega⟩
        simp only [corner, flipAt, update_self] at h6
        cases hi : e i <;> simp [hi] at h6
      -- not all vertices of the cube lie in it
      obtain ⟨e₁, h5⟩ : ∃ e₁, x + corner _ e₁ ∉ cluster O c := by
        by_contra! h6
        exact h2 (eq_of_component_eq ((mem_cluster.1 (h6 e')).trans
          (mem_cluster.1 (h6 (flipAt i' e'))).symm))
      obtain ⟨e₂, j, h6, h7⟩ := exists_boundary_edge (mem_cluster.2 rfl) h5
      obtain ⟨e₃, h8⟩ := exists_mem_boundaryLinks h6 h7
      exact ⟨c, e₃, j, h4, h8⟩
  choose c e i hc1 hc2 using hcube
  -- the clusters are not everything
  have hne : ∀ c', (cluster O c')ᶜ.Nonempty := fun c' ↦ by
    obtain ⟨-, e', i', h2⟩ := h 0
    by_contra h3
    rw [not_nonempty_iff_eq_empty, compl_eq_empty_iff] at h3
    refine h2 (eq_of_component_eq ((mem_cluster.1 (h3 ▸ mem_univ _ : _ ∈ cluster O c')).trans
      (mem_cluster.1 (h3 ▸ mem_univ _ : _ ∈ cluster O c')).symm))
  have hne' : ∀ c', (cluster O c').Nonempty := fun c' ↦ by
    obtain ⟨x, rfl⟩ := Quot.mk_surjective c'
    exact ⟨x, mem_cluster.2 rfl⟩
  -- the complement of a cluster of a mixed cube has two vertices
  have hco : ∀ b, 1 < #(cluster O (c b))ᶜ := fun b ↦ by
    by_contra! h1
    have h2 := card_pos.2 (hne (c b))
    obtain ⟨v, hv⟩ := card_eq_one.1 (le_antisymm h1 h2)
    -- a cube without `v`
    obtain ⟨b', hb'⟩ : ∃ b' : Fin D → ZMod (2 * ℓ), ∀ e', cubeBase τ b' + corner _ e' ≠ v := by
      by_contra! h3
      obtain ⟨e₁, h4⟩ := h3 0
      obtain ⟨e₂, h5⟩ := h3 fun _ ↦ 1
      have h6 := cubeBase_add_corner_injective (h4.trans h5.symm)
      have : Fact (1 < 2 * ℓ) := ⟨by omega⟩
      exact zero_ne_one (congrFun h6 ⟨0, by omega⟩)
    obtain ⟨-, e', i', h3⟩ := h b'
    have h4 : ∀ e', cubeBase τ b' + corner _ e' ∈ cluster O (c b) := fun e' ↦ by
      by_contra h5
      have h6 : _ ∈ (cluster O (c b))ᶜ := mem_compl.2 h5
      rw [hv, mem_singleton] at h6
      exact hb' e' h6
    exact h3 (eq_of_component_eq ((mem_cluster.1 (h4 e')).trans
      (mem_cluster.1 (h4 (flipAt i' e'))).symm))
  -- the contribution of a cluster
  set κ : ℝ := 1 / (2 * D * (2 * D + 1)) with hκ
  have hterm : ∀ c', 1 + κ * #{b | c b = c'} ≤ (#(boundaryLinks (cluster O c')) : ℝ) / (2 * D) :=
    fun c' ↦ by
      rcases (filter (fun b ↦ c b = c') univ).eq_empty_or_nonempty with h1 | ⟨b, hb⟩
      · rw [h1, card_empty, Nat.cast_zero, mul_zero, add_zero, le_div_iff₀ (by positivity), one_mul]
        exact_mod_cast two_mul_le_card_boundaryLinks (by omega) (hne' c') (hne c')
      · have h2 : c b = c' := (mem_filter.1 hb).2
        have h3 := two_mul_lt_card_boundaryLinks (C := cluster O c') hL (by omega) hD
          (h2 ▸ hc1 b) (h2 ▸ hco b)
        have h4 : #{b | c b = c'} ≤ #(boundaryLinks (cluster O c')) := by
          refine card_le_card_of_injOn (fun b ↦ (cubeBase τ b + corner _ (e b), i b))
            (fun b hb ↦ ?_) fun b _ b' _ h5 ↦ cubeBase_add_corner_injective (Prod.mk.inj h5).1
          have h5 : c b = c' := by simpa using hb
          exact h5 ▸ hc2 b
        set n := #(boundaryLinks (cluster O c')) with hn
        have h5 : (2 * D + 1 : ℝ) ≤ n := by exact_mod_cast h3
        have h6 : (#{b | c b = c'} : ℝ) ≤ n := Nat.cast_le.2 h4
        have h7 : κ * #{b | c b = c'} ≤ κ * n := mul_le_mul_of_nonneg_left h6 (by positivity)
        have h8 : 1 + κ * n ≤ n / (2 * D) := by
          have h9 : (n : ℝ) / (2 * D) = κ * n + n / (2 * D + 1) := by
            rw [hκ]
            field_simp
            ring
          have h10 : 1 ≤ (n : ℝ) / (2 * D + 1) := (one_le_div (by positivity)).2 h5
          linarith
        linarith
  have hsum := sum_le_sum fun c' (_ : c' ∈ univ) ↦ hterm c'
  have h1 : ∑ c', (#{b | c b = c'} : ℝ) = ((2 * ℓ) ^ D : ℕ) := by
    have h2 := card_eq_sum_card_fiberwise (f := c) (s := univ) (t := univ) fun _ _ ↦ mem_univ _
    rw [card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin] at h2
    rw [h2]
    push_cast
    rfl
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one, ← mul_sum, h1,
    ← sum_div] at hsum
  have h3 : (∑ c', (#(boundaryLinks (cluster O c')) : ℝ)) ≤ 2 * #Oᶜ := by
    exact_mod_cast sum_card_boundaryLinks_le O
  have h4 : κ * ((2 * ℓ) ^ D : ℕ) = ((2 * ℓ) ^ D : ℕ) / (2 * D * (2 * D + 1)) := by
    rw [hκ, one_div, mul_comm, div_eq_mul_inv]
  rw [← h4]
  refine hsum.trans ?_
  rw [div_le_div_iff₀ (by positivity) hD0]
  nlinarith

end Components

/-! ### The weight of the mixed configurations -/

/-- **The weight** `a^{#disordered} b^{#ordered}` of a configuration. -/
def weight [NeZero L] (a b : ℝ) (g : (Fin D → ZMod L) → S) : ℝ :=
  a ^ #(orderedLinks g)ᶜ * b ^ #(orderedLinks g)

theorem weight_nonneg [NeZero L] {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (g : (Fin D → ZMod L) → S) :
    0 ≤ weight a b g := mul_nonneg (pow_nonneg ha _) (pow_nonneg hb _)

open scoped Classical in
/-- **The configurations with a mixed class of cubes** have a small weight if there are many
colours, for all `0 ≤ a ≤ b`. -/
theorem sum_mixed_le {ℓ : ℕ} [NeZero ℓ] [Fintype S] [Nonempty S] (hD : 2 ≤ D)
    (hL : D + 1 ≤ 2 * (2 * ℓ)) (τ : Fin D → Bool) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∑ g : (Fin D → ZMod (2 * (2 * ℓ))) → S with ∀ β, IsMixedCube g (cubeBase τ β), weight a b g ≤
      ((2 : ℝ) ^ (D * 2 ^ D) * (Fintype.card S : ℝ) ^ (-(1 / (2 * D * (2 * D + 1)) : ℝ))) ^
        ((2 * ℓ) ^ D) * ∑ g : (Fin D → ZMod (2 * (2 * ℓ))) → S, weight a b g := by
  have hD0 : (0 : ℝ) < D := Nat.cast_pos.2 (by omega)
  have hb : 0 ≤ b := ha.trans hab
  set q : ℝ := (Fintype.card S : ℝ) with hq
  have hq1 : 1 ≤ q := Nat.one_le_cast.2 Fintype.card_pos
  have hq0 : 0 < q := zero_lt_one.trans_le hq1
  set M := (2 * ℓ) ^ D with hM
  set V := Fintype.card (Fin D → ZMod (2 * (2 * ℓ))) with hV
  set N := Fintype.card ((Fin D → ZMod (2 * (2 * ℓ))) × Fin D) with hN
  have hVM : V = 2 ^ D * M := by
    rw [hV, Fintype.card_fun, ZMod.card, Fintype.card_fin, hM, ← mul_pow]
  have hNV : N = V * D := by rw [hN, Fintype.card_prod, Fintype.card_fin]
  have hV0 : 0 < V := Fintype.card_pos
  have hN0 : N ≠ 0 := by rw [hNV]; exact mul_ne_zero hV0.ne' (by omega)
  set Z := ∑ g : (Fin D → ZMod (2 * (2 * ℓ))) → S, weight a b g with hZ
  have hcard : ∀ O : Finset ((Fin D → ZMod (2 * (2 * ℓ))) × Fin D), #Oᶜ + #O = N := fun O ↦
    card_compl_add_card O
  -- the lower bounds of the partition function
  have hZa : q ^ V * a ^ N ≤ Z := by
    have h1 : ∀ g : (Fin D → ZMod (2 * (2 * ℓ))) → S, a ^ N ≤ weight a b g := fun g ↦ by
      rw [weight, ← hcard (orderedLinks g), pow_add]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hab _) (pow_nonneg ha _)
    have h2 := card_nsmul_le_sum univ (fun g ↦ weight a b g) (a ^ N) fun g _ ↦ h1 g
    rw [card_univ, Fintype.card_fun, nsmul_eq_mul] at h2
    push_cast at h2
    exact h2
  have hZb : b ^ N ≤ Z := by
    obtain ⟨s⟩ := ‹Nonempty S›
    have h1 : weight a b (fun _ : Fin D → ZMod (2 * (2 * ℓ)) ↦ s) = b ^ N := by
      have h2 : orderedLinks (fun _ : Fin D → ZMod (2 * (2 * ℓ)) ↦ s) = univ := by
        ext e; simp [mem_orderedLinks]
      rw [weight, h2, compl_univ, card_empty, pow_zero, one_mul, card_univ]
    rw [← h1]
    exact single_le_sum (fun g _ ↦ weight_nonneg ha hb g) (mem_univ _)
  have hZ0 : 0 ≤ Z := (pow_nonneg hb _).trans hZb
  set ζ : ℝ := Z ^ ((N : ℝ)⁻¹) with hζ
  have hζ0 : 0 ≤ ζ := Real.rpow_nonneg hZ0 _
  have hζN : ζ ^ N = Z := Real.rpow_inv_natCast_pow hZ0 hN0
  have hbζ : b ≤ ζ := le_of_pow_le_pow_left₀ hN0 hζ0 (hζN ▸ hZb)
  set u : ℝ := q ^ ((D : ℝ)⁻¹) with hu
  have hu0 : 0 < u := Real.rpow_pos_of_pos hq0 _
  have huD : u ^ D = q := Real.rpow_inv_natCast_pow hq0.le (by omega)
  have haζ : u * a ≤ ζ := by
    refine le_of_pow_le_pow_left₀ hN0 hζ0 ?_
    rw [hζN, mul_pow, hNV, mul_comm V D, pow_mul, huD, mul_comm D V, ← hNV]
    exact hZa
  -- the configurations with given ordered links
  set κ : ℝ := 1 / (2 * D * (2 * D + 1)) with hκ
  have hO : ∀ O : Finset ((Fin D → ZMod (2 * (2 * ℓ))) × Fin D),
      ∑ g : (Fin D → ZMod (2 * (2 * ℓ))) → S with
        (∀ β, IsMixedCube g (cubeBase τ β)) ∧ orderedLinks g = O, weight a b g ≤
          (q ^ (-κ)) ^ M * Z := fun O ↦ by
    rcases (filter (fun g : (Fin D → ZMod (2 * (2 * ℓ))) → S ↦
      (∀ β, IsMixedCube g (cubeBase τ β)) ∧ orderedLinks g = O) univ).eq_empty_or_nonempty
        with h1 | ⟨g₀, hg₀⟩
    · rw [h1, sum_empty]
      positivity
    · obtain ⟨-, h2, h3⟩ := mem_filter.1 hg₀
      have h4 := card_components_add_le g₀ hD hL τ h2
      rw [h3] at h4
      set cc := Fintype.card (linkGraph O).ConnectedComponent with hcc
      have h5 : ∑ g : (Fin D → ZMod (2 * (2 * ℓ))) → S with
          (∀ β, IsMixedCube g (cubeBase τ β)) ∧ orderedLinks g = O, weight a b g ≤
            q ^ cc * (a ^ #Oᶜ * b ^ #O) := by
        have h6 : ∀ g ∈ filter (fun g : (Fin D → ZMod (2 * (2 * ℓ))) → S ↦
            (∀ β, IsMixedCube g (cubeBase τ β)) ∧ orderedLinks g = O) univ,
            weight a b g = a ^ #Oᶜ * b ^ #O := fun g hg ↦ by
          rw [weight, (mem_filter.1 hg).2.2]
        rw [sum_congr rfl h6, sum_const, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have h7 : #(filter (fun g : (Fin D → ZMod (2 * (2 * ℓ))) → S ↦
            (∀ β, IsMixedCube g (cubeBase τ β)) ∧ orderedLinks g = O) univ) ≤
              Fintype.card S ^ cc :=
          (card_le_card fun g hg ↦ mem_filter.2 ⟨mem_univ _, (mem_filter.1 hg).2.2⟩).trans
            (card_filter_orderedLinks_le (S := S) O)
        rw [hq]
        exact_mod_cast h7
      refine h5.trans ?_
      have h8 : q ^ cc ≤ (q ^ (-κ)) ^ M * u ^ #Oᶜ := by
        rw [hu, ← Real.rpow_natCast q cc, ← Real.rpow_natCast (q ^ (-κ)) M, ← Real.rpow_mul hq0.le,
          ← Real.rpow_natCast (q ^ ((D : ℝ)⁻¹)) _, ← Real.rpow_mul hq0.le, ← Real.rpow_add hq0]
        refine Real.rpow_le_rpow_of_exponent_le hq1 ?_
        have h9 : ((2 * ℓ) ^ D : ℕ) / (2 * D * (2 * D + 1)) = κ * (M : ℝ) := by
          rw [hκ, hM]
          ring
        rw [h9, div_eq_inv_mul] at h4
        linarith
      calc q ^ cc * (a ^ #Oᶜ * b ^ #O) ≤ (q ^ (-κ)) ^ M * u ^ #Oᶜ * (a ^ #Oᶜ * b ^ #O) :=
            mul_le_mul_of_nonneg_right h8 (by positivity)
        _ = (q ^ (-κ)) ^ M * ((u * a) ^ #Oᶜ * b ^ #O) := by rw [mul_pow]; ring
        _ ≤ (q ^ (-κ)) ^ M * (ζ ^ #Oᶜ * ζ ^ #O) := by gcongr
        _ = _ := by rw [← pow_add, hcard, hζN]
  -- the sum over the sets of ordered links
  calc _ = ∑ O : Finset ((Fin D → ZMod (2 * (2 * ℓ))) × Fin D),
        ∑ g : (Fin D → ZMod (2 * (2 * ℓ))) → S with
          (∀ β, IsMixedCube g (cubeBase τ β)) ∧ orderedLinks g = O, weight a b g := by
        refine (sum_fiberwise _ (fun g ↦ orderedLinks g) _).symm.trans ?_
        simp only [filter_filter]
    _ ≤ ∑ _O : Finset ((Fin D → ZMod (2 * (2 * ℓ))) × Fin D), (q ^ (-κ)) ^ M * Z :=
        sum_le_sum fun O _ ↦ hO O
    _ = _ := by
        rw [sum_const, card_univ, Fintype.card_finset, nsmul_eq_mul, ← hN, hNV, hVM, mul_pow,
          ← pow_mul]
        push_cast
        rw [show 2 ^ D * M * D = D * 2 ^ D * M by ring]
        ring

end Potts

end LGT
