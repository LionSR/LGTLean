/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.Z2Square.ChargeSectors
import LGTLean.Examples.Z2Square.IsolatedCharge

/-!
# Closed sets of links of the square lattice as boundaries

Consider the links of `ℤ²` and a finite set `G` of links. Call `G` closed if every vertex meets an
even number of links of `G`. We prove the vanishing of the first homology of the plane with
coefficients in `ℤ₂` in this form: a closed set `G` is the boundary of a finite set `S` of
plaquettes, that is, a link lies in `G` if and only if it is a side of exactly one plaquette of
`S`. If the links of `G` start in the box `|x_μ| ≤ r`, the plaquettes can be chosen in the same
box.

Two consequences for the toric code, in which `Z_e` is the sign of the link `e`, `W_p` the product
of the signs around a plaquette, and `A_v` the product of the flips `X_e` at the vertex `v`:

* on a torus of side `L > 2r + 6`, `Π_{e ∈ G} Z_e = Π_{p ∈ S} W_p`;
* if `G` is not closed, `⟨x, Π_{e ∈ G} Z_e Π_{e ∈ F} X_e x⟩ = 0` for every vector `x` that is an
  eigenvector of all `A_v`.

## Main definitions

* `LGT.Z2.IsClosedSet`: closed sets of links.

## Main results

* `LGT.Z2.exists_plaquettes`, `LGT.Z2.prod_eq_prod_plaquetteSign`,
  `LGT.Z2.exists_inner_signFlip_eq_zero`.
-/

open Finset ManyBody

open scoped InnerProductSpace

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.Z2

local notation "𝔼" => (ℤ × ℤ) × Bool
local notation "σ" => Matrix.signOn

/-- **A closed set of links**: an even number of links at every vertex. -/
def IsClosedSet (G : Finset 𝔼) : Prop :=
  ∀ x y : ℤ, σ G ((x, y), false) * σ G ((x, y), true) *
    (σ G ((x - 1, y), false) * σ G ((x, y - 1), true)) = 1

/-- A closed finite set `G` of links that start in the box `|x_μ| ≤ r` is the boundary of a set
`S` of plaquettes in this box: a link lies in `G` if and only if exactly one of the two plaquettes
at the link lies in `S`. -/
theorem exists_plaquettes {G : Finset 𝔼} (hG : IsClosedSet G) {r : ℕ}
    (hr : ∀ e ∈ G, e.1 ∈ boxVertices r) : ∃ S ⊆ boxVertices r, ∀ x y : ℤ,
      σ G ((x, y), true) = σ S (x - 1, y) * σ S (x, y) ∧
      σ G ((x, y), false) = σ S (x, y - 1) * σ S (x, y) := by
  have h1 : ∀ x y : ℤ, ∀ i, r < x.natAbs ∨ r < y.natAbs → σ G ((x, y), i) = 1 :=
    fun x y i h ↦ ite_eq_right fun h' ↦ by
      have h2 := mem_boxVertices.1 (hr _ h')
      dsimp only at h2
      omega
  set N : ℤ := r + 1 with hN
  set k : ℤ → ℤ → ℤˣ := fun x y ↦
    ∏ i ∈ range (x + N).toNat, σ G ((-N + i + 1, y), true) with hk
  have hleft : ∀ x y, x ≤ -N → k x y = 1 := fun x y hx ↦ by
    have h2 : (x + N).toNat = 0 := by omega
    simp only [hk]
    rw [h2, range_zero, prod_empty]
  have hstep : ∀ x y, k (x + 1) y = k x y * σ G ((x + 1, y), true) := fun x y ↦ by
    by_cases hx : -N ≤ x
    · have h2 : (x + 1 + N).toNat = (x + N).toNat + 1 := by omega
      have h3 : -N + (((x + N).toNat : ℕ) : ℤ) + 1 = x + 1 := by omega
      simp only [hk]
      rw [h2, prod_range_succ, h3]
    · rw [hleft _ y (by omega), hleft _ y (by omega), h1 _ _ _ (.inl (by omega)), one_mul]
  have hsq : ∀ u : ℤˣ, u * u = 1 := Int.units_mul_self
  have hup : ∀ x y, k x y * k x (y + 1) * σ G ((x, y + 1), false) = 1 := fun x y ↦ by
    by_cases hx : x ≤ -N
    · rw [hleft x y hx, hleft x _ hx, h1 _ _ _ (.inl (by omega)), one_mul, one_mul]
    · obtain ⟨n, hn⟩ : ∃ n : ℕ, x = -N + n := ⟨(x + N).toNat, by omega⟩
      clear hx
      induction n generalizing x with
      | zero =>
        rw [hleft x y (by omega), hleft x _ (by omega), h1 _ _ _ (.inl (by omega)), one_mul,
          one_mul]
      | succ n ih =>
        have h2 := ih (x - 1) (by omega)
        have h3 := hstep (x - 1) y
        have h4 := hstep (x - 1) (y + 1)
        have h5 := hG x (y + 1)
        rw [sub_add_cancel] at h3 h4
        rw [add_sub_cancel_right] at h5
        rw [h3, h4]
        revert h2 h5
        generalize k (x - 1) y = a₁
        generalize k (x - 1) (y + 1) = a₂
        generalize σ G ((x - 1, y + 1), false) = a₃
        generalize σ G ((x, y + 1), false) = a₄
        generalize σ G ((x, y + 1), true) = a₅
        generalize σ G ((x, y), true) = a₆
        revert a₁ a₂ a₃ a₄ a₅ a₆
        decide
  have hfar : ∀ x y : ℤ, r < y.natAbs → k x y = 1 := fun x y hy ↦
    prod_eq_one fun i _ ↦ h1 _ _ _ (.inr hy)
  have hright : ∀ x y : ℤ, N ≤ x → k x y = 1 := fun x y hx ↦ by
    have h2 : ∀ n : ℕ, k x y = k x (y + n) := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih =>
        have h3 := hup x (y + n)
        rw [h1 _ _ _ (.inl (by omega)), mul_one] at h3
        rw [ih]
        push_cast
        rw [← add_assoc]
        exact (mul_eq_one_iff_eq_inv.1 h3).trans (Int.units_inv_eq_self _)
    rw [h2 (r + 1 + y.natAbs)]
    exact hfar _ _ (by omega)
  set S := (boxVertices r).filter fun p ↦ k p.1 p.2 = -1 with hS
  have hkS : ∀ x y, k x y = σ S (x, y) := fun x y ↦ by
    rcases Int.units_eq_one_or (k x y) with h | h
    · rw [h, Matrix.signOn, ite_eq_right]
      intro h'
      have h2 := (mem_filter.1 h').2
      dsimp only at h2
      rw [h] at h2
      exact absurd h2 (by decide)
    · rw [h, Matrix.signOn, ite_eq_left]
      refine mem_filter.2 ⟨?_, h⟩
      by_contra h'
      rw [mem_boxVertices] at h'
      dsimp only at h'
      have h2 : k x y = 1 := by
        by_cases hy : r < y.natAbs
        · exact hfar _ _ hy
        · by_cases hx : x ≤ -N
          · exact hleft _ _ hx
          · exact hright _ _ (by omega)
      rw [h] at h2
      exact absurd h2 (by decide)
  refine ⟨S, filter_subset _ _, fun x y ↦ ⟨?_, ?_⟩⟩
  · have h2 := hstep (x - 1) y
    rw [sub_add_cancel] at h2
    rw [← hkS, ← hkS, h2, ← mul_assoc, hsq, one_mul]
  · have h2 := hup x (y - 1)
    rw [sub_add_cancel] at h2
    rw [← hkS, ← hkS]
    exact ((mul_eq_one_iff_eq_inv.1 h2).trans (Int.units_inv_eq_self _)).symm

section Torus

variable {L : ℕ} [NeZero L]

local notation "𝓗" => StateSpace (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool)
local notation "𝒞" => ((ZMod L × ZMod L) × Bool → ℤˣ)

/-- A box does not see the seam. -/
theorem centred_sub_one {r : ℕ} (hL : 2 * r + 6 < L) (x : ZMod L) :
    centred L (x - 1) = centred L x - 1 ∨
      r < (centred L (x - 1)).natAbs ∧ r < (centred L x).natAbs ∧ r < (centred L x - 1).natAbs := by
  by_cases h : 2 * (centred L x).natAbs + 2 < L
  · exact .inl (by rw [← torusShift_symm_centred, torusShift_symm_eq L h])
  · have h1 := (isNearShift_torusShift L (centred L (x - 1))).1
    rw [torusShift_centred, sub_add_cancel] at h1
    exact .inr (by omega)

/-- On a torus of side `L > 2r + 6` let the set `G` of links correspond to the boundary of a set
of plaquettes in the box `|x_μ| ≤ r` of the plane. Then for every configuration of signs the
product over the links of `G` is the product of the holonomies of the plaquettes. -/
theorem prod_eq_prod_plaquetteSign {r : ℕ} (hL : 2 * r + 6 < L)
    {G : Finset ((ZMod L × ZMod L) × Bool)} {S : Finset (ZMod L × ZMod L)} {S₀ : Finset (ℤ × ℤ)}
    (hS₀ : S₀ ⊆ boxVertices r) (hS : S.map (torusVertex L) = S₀) (h : ∀ x y : ℤ,
      σ (G.map (torusLink L)) ((x, y), true) = σ S₀ (x - 1, y) * σ S₀ (x, y) ∧
      σ (G.map (torusLink L)) ((x, y), false) = σ S₀ (x, y - 1) * σ S₀ (x, y))
    (g : 𝒞) : ∏ e ∈ G, g e = ∏ p ∈ S, plaquetteSign g p := by
  have hone : ∀ x, signPairing 1 x = 1 := by unfold signPairing; decide
  have hneg : ∀ x, signPairing (-1) x = x := by unfold signPairing; decide
  have hmul : ∀ a b c, signPairing (a * b) c = signPairing a c * signPairing b c := by
    unfold signPairing; decide
  set k : ZMod L × ZMod L → ℤˣ := fun p ↦ if p ∈ S then -1 else 1 with hk
  have hkS : ∀ p, σ S₀ (torusVertex L p) = k p := fun p ↦ by
    simp only [Matrix.signOn, hk, ← hS, mem_map' (torusVertex L)]
  have hG : ∀ e, σ (G.map (torusLink L)) (torusLink L e) = flipOn G e := fun e ↦ by
    simp only [Matrix.signOn, flipOn, mem_map' (torusLink L)]
  have hzero : ∀ x y : ℤ, r < x.natAbs ∨ r < y.natAbs → σ S₀ (x, y) = 1 :=
    fun x y h' ↦ ite_eq_right fun h2 ↦ by
      have h3 := mem_boxVertices.1 (hS₀ h2)
      dsimp only at h3
      omega
  have h1 : ∀ x y, flipOn G ((x, y), true) = k (x - 1, y) * k (x, y) := fun x y ↦ by
    rw [← hG, ← hkS, ← hkS]
    change σ _ ((centred L x, centred L y), true) =
      σ S₀ (centred L (x - 1), centred L y) * σ S₀ (centred L x, centred L y)
    rw [(h _ _).1]
    rcases centred_sub_one hL x with h2 | h2
    · rw [h2]
    · rw [hzero _ _ (.inl h2.1), hzero _ _ (.inl h2.2.2)]
  have h2 : ∀ x y, flipOn G ((x, y), false) = k (x, y - 1) * k (x, y) := fun x y ↦ by
    rw [← hG, ← hkS, ← hkS]
    change σ _ ((centred L x, centred L y), false) =
      σ S₀ (centred L x, centred L (y - 1)) * σ S₀ (centred L x, centred L y)
    rw [(h _ _).2]
    rcases centred_sub_one hL y with h2 | h2
    · rw [h2]
    · rw [hzero _ _ (.inr h2.1), hzero _ _ (.inr h2.2.2)]
  have h3 : ∏ e ∈ G, g e = ∏ e, signPairing (flipOn G e) (g e) := by
    rw [← prod_subset (subset_univ G) fun e _ he ↦ by rw [flipOn, ite_eq_right he, hone]]
    exact prod_congr rfl fun e he ↦ by rw [flipOn, ite_eq_left he, hneg]
  have h4 : ∏ p ∈ S, plaquetteSign g p = ∏ p, signPairing (k p) (plaquetteSign g p) := by
    rw [← prod_subset (subset_univ S) fun p _ hp ↦ by simp only [hk]; rw [ite_eq_right hp, hone]]
    exact prod_congr rfl fun p hp ↦ by simp only [hk]; rw [ite_eq_left hp, hneg]
  have h5 : ∏ p : ZMod L × ZMod L, signPairing (k (p.1 - 1, p.2)) (g (p, true)) =
      ∏ p : ZMod L × ZMod L, signPairing (k p) (g ((p.1 + 1, p.2), true)) :=
    (Fintype.prod_equiv (Equiv.addRight ((1, 0) : ZMod L × ZMod L)) _ _ fun p ↦ by
      have e1 : Equiv.addRight ((1, 0) : ZMod L × ZMod L) p = (p.1 + 1, p.2) :=
        Prod.ext rfl (add_zero _)
      rw [e1]
      simp only [add_sub_cancel_right]).symm
  have h6 : ∏ p : ZMod L × ZMod L, signPairing (k (p.1, p.2 - 1)) (g (p, false)) =
      ∏ p : ZMod L × ZMod L, signPairing (k p) (g ((p.1, p.2 + 1), false)) :=
    (Fintype.prod_equiv (Equiv.addRight ((0, 1) : ZMod L × ZMod L)) _ _ fun p ↦ by
      have e1 : Equiv.addRight ((0, 1) : ZMod L × ZMod L) p = (p.1, p.2 + 1) :=
        Prod.ext (add_zero _) rfl
      rw [e1]
      simp only [add_sub_cancel_right]).symm
  rw [h3, h4, Fintype.prod_prod_type_right, Fintype.prod_bool]
  have h7 : ∏ p : ZMod L × ZMod L, signPairing (flipOn G (p, true)) (g (p, true)) =
      (∏ p : ZMod L × ZMod L, signPairing (k p) (g ((p.1 + 1, p.2), true))) *
        ∏ p, signPairing (k p) (g (p, true)) := by
    rw [← h5, ← prod_mul_distrib]
    exact prod_congr rfl fun p _ ↦ by rw [← hmul, ← h1]
  have h8 : ∏ p : ZMod L × ZMod L, signPairing (flipOn G (p, false)) (g (p, false)) =
      (∏ p : ZMod L × ZMod L, signPairing (k p) (g ((p.1, p.2 + 1), false))) *
        ∏ p, signPairing (k p) (g (p, false)) := by
    rw [← h6, ← prod_mul_distrib]
    exact prod_congr rfl fun p _ ↦ by rw [← hmul, ← h2]
  rw [h7, h8]
  simp only [← prod_mul_distrib]
  refine prod_congr rfl fun p _ ↦ ?_
  simp only [plaquetteSign, signPairing_mul_right]
  generalize signPairing (k p) (g (p, false)) = a₁
  generalize signPairing (k p) (g (p, true)) = a₂
  generalize signPairing (k p) (g ((p.1 + 1, p.2), true)) = a₃
  generalize signPairing (k p) (g ((p.1, p.2 + 1), false)) = a₄
  revert a₁ a₂ a₃ a₄
  decide

end Torus

/-- The sign `(-1)^{|G ∩ T|}` is symmetric in the two sets. -/
theorem prod_flipAt_comm {ι : Type*} [DecidableEq ι] (G T : Finset ι) :
    ∏ e ∈ G, σ T e = ∏ e ∈ T, σ G e := by
  simp only [Matrix.signOn]
  rw [prod_ite_mem, prod_ite_mem, inter_comm]

/-- The product of a function over the four links at a vertex of the plane. -/
theorem prod_shiftStar (f : 𝔼 → ℤˣ) (x y : ℤ) :
    ∏ e ∈ shiftStar (Equiv.addRight 1) (x, y), f e = f ((x, y), false) * f ((x, y), true) *
      (f ((x - 1, y), false) * f ((x, y - 1), true)) := by
  have h1 : shiftStar (Equiv.addRight 1) (x, y) =
      {((x, y), false), ((x, y), true), ((x - 1, y), false), ((x, y - 1), true)} := by
    ext ⟨⟨u, v⟩, i⟩
    have h2 : (Equiv.addRight (1 : ℤ)).symm x = x - 1 := rfl
    have h3 : (Equiv.addRight (1 : ℤ)).symm y = y - 1 := rfl
    simp only [shiftStar, mem_symmDiff, mem_singleton, mem_insert, Prod.mk.injEq, h2, h3]
    cases i <;> simp <;> omega
  have h4 : ∀ z : ℤ, z ≠ z - 1 := fun z ↦ by omega
  rw [h1, prod_insert (by simp [h4]), prod_insert (by simp [h4]), prod_insert (by simp),
    prod_singleton, mul_assoc]

/-- If a finite set `G` of links in the box of size `r` is not closed, there is a vertex `v` in
the box of size `r + 1` such that `⟨x, Π_{e ∈ G} Z_e Π_{e ∈ F} X_e x⟩ = 0` for every eigenvector
`x` of `A_v` and every `F`. -/
theorem exists_inner_signFlip_eq_zero {G : Finset 𝔼} (hG : ¬IsClosedSet G) {r : ℕ}
    (hr : ∀ e ∈ G, e.1 ∈ boxVertices r) : ∃ v ∈ boxVertices (r + 1),
      ∀ (F : Finset 𝔼) (z : ℂ) (x : ConfigL2 𝔼 ℤˣ), (planeStar v).val x = z • x →
      ⟪x, signFlip G F x⟫_ℂ = 0 := by
  simp only [IsClosedSet, not_forall] at hG
  obtain ⟨x₀, y₀, h⟩ := hG
  have hv : (x₀, y₀) ∈ boxVertices (r + 1) := by
    by_contra hv
    have h1 : ∀ x y : ℤ, ∀ i, r < x.natAbs ∨ r < y.natAbs → σ G ((x, y), i) = 1 :=
      fun x y i h ↦ ite_eq_right fun h' ↦ by
        have h2 := mem_boxVertices.1 (hr _ h')
        dsimp only at h2
        omega
    rw [mem_boxVertices] at hv
    dsimp only at hv
    refine h ?_
    rw [h1 _ _ _ (by omega), h1 _ _ _ (by omega), h1 _ _ _ (by omega), h1 _ _ _ (by omega)]
    rfl
  refine ⟨(x₀, y₀), hv, fun F z x hx ↦ ?_⟩
  set T := shiftStar (Equiv.addRight 1) (x₀, y₀) with hT
  change signFlip ∅ T x = z • x at hx
  have h1 : signAt G (σ T) = -1 := by
    have h2 : ∏ e ∈ G, σ T e = -1 := by
      rw [prod_flipAt_comm, hT, prod_shiftStar]
      exact (Int.units_eq_one_or _).resolve_left h
    have h3 := congrArg (fun u : ℤˣ ↦ ((u : ℤ) : ℂ)) h2
    push_cast at h3
    exact h3
  have hcomm : signFlip ∅ T (signFlip G F x) = -signFlip G F (signFlip ∅ T x) :=
    lp.ext (funext fun u ↦ by
      rw [lp.coeFn_neg, Pi.neg_apply, signFlip_apply, signFlip_apply, signFlip_apply,
        signFlip_apply, signAt_empty, signAt_empty, mul_right_comm u (σ T)]
      have h2 : signAt G (u * σ T) = signAt G u * signAt G (σ T) := by
        simp only [signAt, ← prod_mul_distrib, Pi.mul_apply]
        push_cast
        rfl
      rw [h2, h1]
      ring)
  have hsq : ∀ y, signFlip ∅ T (signFlip ∅ T y) = y := fun y ↦ lp.ext (funext fun u ↦ by
    rw [signFlip_apply, signFlip_apply, signAt_empty, signAt_empty, one_mul, one_mul, mul_assoc,
      Matrix.signOn_mul_self, mul_one])
  have hself : ∀ y w, ⟪signFlip ∅ T y, w⟫_ℂ = ⟪y, signFlip ∅ T w⟫_ℂ := fun y w ↦ by
    conv_lhs => rw [← star_signFlip (G := ∅) (F := T) (.inl rfl)]
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
  have h2 := hself x (signFlip ∅ T (signFlip G F x))
  rw [hsq, hcomm, hx, map_smul, inner_neg_right, inner_smul_left, inner_smul_right,
    ← mul_assoc, Complex.conj_mul'] at h2
  have h3 : ((‖z‖ ^ 2 + 1 : ℝ) : ℂ) * ⟪x, signFlip G F x⟫_ℂ = 0 := by
    push_cast
    linear_combination -h2
  refine (mul_eq_zero.1 h3).resolve_left (Complex.ofReal_ne_zero.2 ?_)
  positivity

end LGT.Z2
