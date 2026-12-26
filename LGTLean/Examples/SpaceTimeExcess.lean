/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingGaugeBounded
import LGTLean.Net.BoundaryCost

/-!
# The effect of a boundary on the dual spins in space and time

The Ising model on the torus `(ℤ/L)² × ℤ/N` (`LGT.GroupElement.sides`), in random clusters with the
coupling `α_μ` of the links in the direction `μ`, `none` for the time. For `X(χ)`, the effect on the
mean of `χ` of the spins `+1` on the hyperplanes through the origin (`LGT.Ising.excess`), let

`Y(δ) = Σ_u X(σ_u σ_{u + δ})` (`LGT.GroupElement.boxExcess`).

* **A step in space** (`LGT.GroupElement.boxExcess_step`). Let `t = α_μ/(2 + α_μ)`, `K t ≤ 1`,
  `K ≤ N` and `(2 + α_none)/α_none ≤ q`. Then
  `K t Y(δ + e_μ) ≤ q^{4 K} (1 + t)^K (Y(δ) + Y(e_μ) + 6 K Y(e_none))`.
* The correlations without the boundary do not depend on the position
  (`LGT.GroupElement.mean_box_add`).

*Proof.* `LGT.Ising.excess_ladder_le` for the links in the direction `μ` at `K` successive times.

This file mentions no gauge theory; it belongs in QICLean.
-/

open Finset

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT

namespace GroupElement

open Ising

variable {L N : ℕ} [NeZero L] [NeZero N]

/-- The effect of the hyperplanes, summed over the torus. -/
def boxExcess (L N : ℕ) [NeZero L] [NeZero N] (α : Option (Fin 2) → ℝ) (δ : Box (sides L N)) : ℝ :=
  ∑ u, Ising.excess (bsrc _) (bdst _) (dirCoupling (sides L N) α) (plus (walls (sides L N))) ⊤
    (at' u * at' (u + δ))

variable {α : Option (Fin 2) → ℝ}

theorem bondHom_box (u : Box (sides L N)) (i : Option (Fin 2)) :
    bondHom (bsrc _) (bdst _) (u, i) = at' u * at' (u + Pi.single i 1) := rfl

theorem excess_box_nonneg (hα : ∀ i, 0 ≤ α i) (χ : (Box (sides L N) → ℤˣ) →* ℤˣ) :
    0 ≤ Ising.excess (bsrc _) (bdst _) (dirCoupling (sides L N) α) (plus (walls (sides L N))) ⊤ χ :=
  Ising.excess_nonneg (src := bsrc (sides L N)) (dst := bdst (sides L N))
    (a := dirCoupling (sides L N) α) (fun e ↦ hα e.2) le_top χ

/-- The sum over a translated set of links. -/
theorem sum_excess_bond (i : Option (Fin 2)) (w : Box (sides L N)) :
    ∑ u, Ising.excess (bsrc _) (bdst _) (dirCoupling (sides L N) α) (plus (walls (sides L N))) ⊤
      (bondHom (bsrc _) (bdst _) (u + w, i)) = boxExcess L N α (Pi.single i 1) := by
  symm
  rw [boxExcess, ← Equiv.sum_comp (Equiv.addRight w)]
  refine sum_congr rfl fun u _ ↦ ?_
  rw [bondHom_box, Equiv.coe_addRight]

/-- The point `j` time steps later. -/
def later (u : Box (sides L N)) (j : ℕ) : Box (sides L N) :=
  u + Pi.single none (j : ZMod (sides L N none))

theorem later_succ (u : Box (sides L N)) (j : ℕ) :
    later u (j + 1) = later u j + Pi.single none 1 := by
  rw [later, later, add_assoc]
  congr 1
  funext i
  rcases i with - | i
  · rw [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_same, Pi.single_eq_same]
    push_cast
    rfl
  · rw [Pi.add_apply, Pi.single_eq_of_ne (Option.some_ne_none i),
      Pi.single_eq_of_ne (Option.some_ne_none i), Pi.single_eq_of_ne (Option.some_ne_none i),
      add_zero]

theorem later_zero (u : Box (sides L N)) : later u 0 = u := by
  rw [later, Nat.cast_zero, Pi.single_zero, add_zero]

theorem later_injOn (u : Box (sides L N)) {j j' : ℕ} (hj : j < N) (hj' : j' < N)
    (h : later u j = later u j') : j = j' := by
  have h1 := congrFun (add_left_cancel h) none
  rw [Pi.single_eq_same, Pi.single_eq_same] at h1
  have h2 := congrArg ZMod.val h1
  rwa [ZMod.val_natCast_of_lt (n := sides L N none) hj,
    ZMod.val_natCast_of_lt (n := sides L N none) hj'] at h2

/-- The links in time of the two sides of a ladder. -/
def ladderSides (p : Box (sides L N)) (μ : Fin 2) (K : ℕ) :
    Finset (Box (sides L N) × Option (Fin 2)) :=
  (range K).image (fun j ↦ (later p j, none)) ∪
    (range K).image fun j ↦ (later (p + Pi.single (some μ) 1) j, none)

/-- The rungs of a ladder. -/
def ladderRungs (p : Box (sides L N)) (μ : Fin 2) (K : ℕ) :
    Finset (Box (sides L N) × Option (Fin 2)) :=
  (range K).image fun j ↦ (later p j, some μ)

theorem ladder_parallel (p : Box (sides L N)) (μ : Fin 2) (K : ℕ) :
    ∀ j ≤ K, ∃ F ⊆ ladderSides p μ K, bondHom (bsrc _) (bdst _) (later p j, some μ) =
      bondHom (bsrc _) (bdst _) (p, some μ) * bondProd (bsrc _) (bdst _) F := by
  intro j
  induction j with
  | zero =>
    intro _
    exact ⟨∅, empty_subset _, by rw [later_zero, bondProd, prod_empty, mul_one]⟩
  | succ j ih =>
    intro hj
    obtain ⟨F, hF, h1⟩ := ih (by omega)
    set f₁ : Box (sides L N) × Option (Fin 2) := (later p j, none)
    set f₂ : Box (sides L N) × Option (Fin 2) := (later (p + Pi.single (some μ) 1) j, none)
    have hf₁ : f₁ ∈ ladderSides p μ K :=
      mem_union_left _ (mem_image_of_mem _ (mem_range.2 (by omega)))
    have hf₂ : f₂ ∈ ladderSides p μ K := mem_union_right _
      (mem_image.2 ⟨j, mem_range.2 (by omega), rfl⟩)
    refine ⟨symmDiff (symmDiff F {f₁}) {f₂}, symmDiff_le_sup.trans (union_subset
      (symmDiff_le_sup.trans (union_subset hF (singleton_subset_iff.2 hf₁)))
        (singleton_subset_iff.2 hf₂)), ?_⟩
    rw [← bondProd_mul, ← bondProd_mul, ← mul_assoc, ← mul_assoc, ← h1]
    have h2 : ∀ f, bondProd (bsrc (sides L N)) (bdst (sides L N)) {f} =
        bondHom (bsrc _) (bdst _) f := fun f ↦ prod_singleton _ _
    have h3 : later (p + Pi.single (some μ) 1) j = later p j + Pi.single (some μ) 1 := by
      rw [later, later, add_right_comm]
    rw [h2, h2]
    simp only [f₁, f₂, bondHom_box, h3, later_succ]
    have hs : ∀ v : Box (sides L N), (at' v * at' v : (Box (sides L N) → ℤˣ) →* ℤˣ) = 1 :=
      at'_mul_self
    rw [add_right_comm (later p j) (Pi.single (some μ) 1) (Pi.single none 1)]
    set A : (Box (sides L N) → ℤˣ) →* ℤˣ := at' (later p j)
    set B : (Box (sides L N) → ℤˣ) →* ℤˣ := at' (later p j + Pi.single (some μ) 1)
    set C : (Box (sides L N) → ℤˣ) →* ℤˣ := at' (later p j + Pi.single none 1)
    set D : (Box (sides L N) → ℤˣ) →* ℤˣ :=
      at' (later p j + Pi.single none 1 + Pi.single (some μ) 1)
    have hA : A * A = 1 := hs _
    have hB : B * B = 1 := hs _
    calc C * D = (A * A) * (B * B) * (C * D) := by rw [hA, hB, one_mul, one_mul]
      _ = A * B * (A * C) * (B * D) := by ac_rfl

/-- **A step in space.** -/
theorem boxExcess_step (hα : ∀ i, 0 < α i) (μ : Fin 2) {K : ℕ} (hKN : K ≤ N) {t q : ℝ}
    (ht : 0 ≤ t) (htα : α (some μ) * (1 - t) = 2 * t) (hKt : K * t ≤ 1) (hq : 1 ≤ q)
    (hqα : (2 + α none) / α none ≤ q) (δ : Box (sides L N)) :
    K * t * boxExcess L N α (δ + Pi.single (some μ) 1) ≤ (q ^ (2 * K)) ^ 2 * (1 + t) ^ K *
      (boxExcess L N α δ + boxExcess L N α (Pi.single (some μ) 1) +
        6 * K * boxExcess L N α (Pi.single none 1)) := by
  classical
  have hα0 : ∀ i, 0 ≤ α i := fun i ↦ (hα i).le
  set X := Ising.excess (bsrc _) (bdst _) (dirCoupling (sides L N) α)
    (plus (walls (sides L N))) ⊤ with hX
  have hX0 : ∀ χ, 0 ≤ X χ := excess_box_nonneg hα0
  have hc0 : 0 ≤ (q ^ (2 * K)) ^ 2 * (1 + t) ^ K := by positivity
  -- one position
  have hone : ∀ u : Box (sides L N), K * t * X (at' u * at' (u + (δ + Pi.single (some μ) 1))) ≤
      (q ^ (2 * K)) ^ 2 * (1 + t) ^ K * (X (at' u * at' (u + δ)) +
        X (bondHom (bsrc _) (bdst _) (u + δ, some μ)) +
          3 * ∑ j ∈ range K, (X (bondHom (bsrc _) (bdst _) (later (u + δ) j, none)) +
            X (bondHom (bsrc _) (bdst _)
              (later (u + δ + Pi.single (some μ) 1) j, none)))) := fun u ↦ by
    set p := u + δ with hp
    set W := ladderRungs p μ K with hW
    set G := ladderSides p μ K with hG
    have hcard : #W = K := by
      rw [hW, ladderRungs, card_image_of_injOn, card_range]
      intro j hj j' hj' h
      exact later_injOn p ((mem_range.1 hj).trans_le hKN) ((mem_range.1 hj').trans_le hKN)
        (Prod.mk.inj h).1
    have hcardG : #G ≤ 2 * K := by
      refine (card_union_le _ _).trans ?_
      have h1 := card_image_le (s := range K)
        (f := fun j ↦ ((later p j, none) : Box (sides L N) × Option (Fin 2)))
      have h2 := card_image_le (s := range K) (f := fun j ↦
        ((later (p + Pi.single (some μ) 1) j, none) : Box (sides L N) × Option (Fin 2)))
      rw [card_range] at h1 h2
      omega
    have h1 := excess_ladder_le (src := bsrc _) (dst := bdst _) (a := dirCoupling (sides L N) α)
      (D := ⊤) (D' := plus (walls (sides L N))) (fun e ↦ hα0 e.2) le_top (W := W) (G := G) (t := t)
      (q := q) ht (fun e he ↦ by
        obtain ⟨j, -, rfl⟩ := mem_image.1 he
        exact htα) (by rw [hcard]; exact hKt) hq (fun f hf ↦ by
        rcases mem_union.1 hf with h | h <;>
        · obtain ⟨j, -, rfl⟩ := mem_image.1 h
          exact ⟨hα none, hqα⟩) (e₀ := (p, some μ)) (fun e he ↦ by
        obtain ⟨j, hj, rfl⟩ := mem_image.1 he
        exact ladder_parallel p μ K j (mem_range.1 hj).le) (at' u * at' p)
    rw [hcard] at h1
    have h2 : (at' u * at' p * bondHom (bsrc _) (bdst _) (p, some μ) :
        (Box (sides L N) → ℤˣ) →* ℤˣ) = at' u * at' (u + (δ + Pi.single (some μ) 1)) := by
      rw [bondHom_box, mul_assoc, ← mul_assoc (at' p), at'_mul_self, one_mul, ← add_assoc]
    rw [h2] at h1
    refine h1.trans ?_
    have h3 : ∑ f ∈ G, X (bondHom (bsrc _) (bdst _) f) ≤
        ∑ j ∈ range K, (X (bondHom (bsrc _) (bdst _) (later p j, none)) +
          X (bondHom (bsrc _) (bdst _) (later (p + Pi.single (some μ) 1) j, none))) := by
      rw [sum_add_distrib]
      have h4 := sum_union_inter (s₁ := (range K).image fun j ↦
          ((later p j, none) : Box (sides L N) × Option (Fin 2)))
        (s₂ := (range K).image fun j ↦ (later (p + Pi.single (some μ) 1) j, none))
        (f := fun f ↦ X (bondHom (bsrc _) (bdst _) f))
      have h5 : 0 ≤ ∑ f ∈ ((range K).image fun j ↦
          ((later p j, none) : Box (sides L N) × Option (Fin 2))) ∩
            (range K).image (fun j ↦ (later (p + Pi.single (some μ) 1) j, none)),
              X (bondHom (bsrc _) (bdst _) f) := sum_nonneg fun f _ ↦ hX0 _
      have h6 := sum_image_le_of_nonneg (s := range K) (g := fun j ↦
        ((later p j, none) : Box (sides L N) × Option (Fin 2)))
          (f := fun f ↦ X (bondHom (bsrc _) (bdst _) f)) fun f _ ↦ hX0 _
      have h7 := sum_image_le_of_nonneg (s := range K) (g := fun j ↦
        ((later (p + Pi.single (some μ) 1) j, none) : Box (sides L N) × Option (Fin 2)))
          (f := fun f ↦ X (bondHom (bsrc _) (bdst _) f)) fun f _ ↦ hX0 _
      change ∑ f ∈ _ ∪ _, X (bondHom (bsrc _) (bdst _) f) ≤ _
      linarith
    have h4 : (q ^ #G) ^ 2 * (1 + t) ^ K ≤ (q ^ (2 * K)) ^ 2 * (1 + t) ^ K := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ hq hcardG) 2
    refine mul_le_mul h4 (by linarith) ?_ hc0
    exact add_nonneg (add_nonneg (hX0 _) (hX0 _)) (mul_nonneg (by norm_num)
      (sum_nonneg fun f _ ↦ hX0 _))
  have h1 := sum_le_sum fun u (_ : u ∈ univ) ↦ hone u
  rw [← mul_sum, ← mul_sum] at h1
  refine h1.trans (le_of_eq ?_)
  congr 1
  rw [sum_add_distrib, sum_add_distrib, sum_excess_bond, ← mul_sum, sum_comm]
  have h2 : ∀ j ∈ range K, ∑ u : Box (sides L N),
      (X (bondHom (bsrc _) (bdst _) (later (u + δ) j, none)) +
        X (bondHom (bsrc _) (bdst _) (later (u + δ + Pi.single (some μ) 1) j, none))) =
          2 * boxExcess L N α (Pi.single none 1) := fun j _ ↦ by
    rw [sum_add_distrib]
    simp only [later, add_assoc]
    rw [sum_excess_bond, sum_excess_bond]
    ring
  rw [sum_congr rfl h2, sum_const, card_range, nsmul_eq_mul]
  have h3 : ∑ u, X (at' u * at' (u + δ)) = boxExcess L N α δ := rfl
  rw [h3]
  ring

theorem boxExcess_zero (hα : ∀ i, 0 ≤ α i) : boxExcess L N α 0 = 0 := by
  refine sum_eq_zero fun u _ ↦ ?_
  have ha : ∀ e : Box (sides L N) × Option (Fin 2), 0 ≤ dirCoupling (sides L N) α e :=
    fun e ↦ hα e.2
  rw [add_zero, at'_mul_self, Ising.excess, clusterMean_one ha, clusterMean_one ha, sub_self]

theorem boxExcess_nonneg (hα : ∀ i, 0 ≤ α i) (δ : Box (sides L N)) : 0 ≤ boxExcess L N α δ :=
  sum_nonneg fun _ _ ↦ excess_box_nonneg hα _

/-- The correlations are invariant under the translations of the torus. -/
theorem mean_box_add {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ι → ℕ} [∀ i, NeZero (M i)]
    (t : ι → ℝ) (x y w : Box M) :
    mean (bsrc M) (bdst M) (dirCoupling M t) (fun σ ↦ spin {x + w} σ * spin {y + w} σ) =
      mean (bsrc M) (bdst M) (dirCoupling M t) fun σ ↦ spin {x} σ * spin {y} σ := by
  classical
  have H : IsCopy (bsrc M) (bdst M) (bsrc M) (bdst M) univ (· + w) fun e ↦ (e.1 + w, e.2) :=
    { inj := fun u _ v _ h ↦ add_right_cancel h
      inj_link := fun ⟨u, i⟩ ⟨v, j⟩ _ _ h ↦ by
        rw [Prod.mk.injEq] at h
        exact Prod.ext (add_right_cancel h.1) h.2
      ends := fun ⟨v, i⟩ _ ↦ ⟨rfl, add_right_comm v w _⟩
      surj := fun ⟨v, i⟩ _ ↦ ⟨(v - w, i), ⟨mem_univ _, mem_univ _⟩, by simp⟩ }
  have h1 := mean_copy H (t := dirCoupling M t) (t' := dirCoupling M t) (fun _ _ ↦ rfl)
    (mem_univ x) (mem_univ y)
  have h2 : (univ : Finset (Box M)).image (· + w) = univ :=
    image_univ_of_surjective fun v ↦ ⟨v - w, sub_add_cancel v w⟩
  have h3 : Ising.inner (bsrc M) (bdst M) univ (dirCoupling M t) = dirCoupling M t :=
    funext fun e ↦ ite_eq_left ⟨mem_univ _, mem_univ _⟩
  rw [h2, h3] at h1
  exact h1.symm

end GroupElement

end LGT

end
