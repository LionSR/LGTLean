/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ReflectedCells
import LGTLean.Net.RunSum

/-!
# Closed histories with bad cells on a torus

The cells and reflections are those of `LGTLean/Net/ReflectedCells.lean`. A closed history gives a
value to each variable at each of the times `ℤ/(2 m r)`, in `2 m` slabs of `r` steps
(`LGT.ReflectedCells.History`), and has the weight `LGT.ReflectedCells.weight`.

* `LGT.ReflectedCells.System.prod_cellWeight`: the weight is the product of those of the cells in the
  slabs.
* `LGT.ReflectedCells.sum_all_bad_le`: the bound of `LGT.RunConstraints.sum_bad_le` for the
  histories for which all cells are bad.
* `LGT.ReflectedCells.System.sum_bad_le`: **if this bound is at most the part `u ^ N` of a lower
  bound `Z₀` of the total weight, `N` the number of the cells, then for every set `A` of cells in the
  slabs the histories for which all cells in `A` are bad have at most the part `u ^ #A` of the total
  weight.** The number of the slabs is independent of the side of the torus.
-/

open Finset Function ReflectionMaximum

noncomputable section

namespace LGT.ReflectedCells

open LinkHistory HistoryCells

variable {E X P : Type*}

/-- A closed history. -/
abbrev History (E X : Type*) (m r : ℕ) : Type _ := E × ZMod (2 * m * r) → X

/-- The configuration at a time. -/
def conf {m r : ℕ} (g : History E X m r) (t : ZMod (2 * m * r)) (e : E) : X := g (e, t)

section Weight

variable [Fintype E] [DecidableEq E] [Fintype P] {m r : ℕ} [NeZero m] [NeZero r]

/-- **The weight of a closed history.** -/
def weight (flat : P → (E → X) → Prop) (x : E → ℝ) (γ : P → ℝ) (g : History E X m r) : ℝ :=
  ∏ t, ((∏ e, stepFactor x (conf g t) (conf g (t + 1)) e) * ∏ p, conFactor flat γ (conf g t) p)

variable {flat : P → (E → X) → Prop} {x : E → ℝ} {γ : P → ℝ}

theorem weight_nonneg (hx : ∀ e, 0 ≤ x e) (hγ : ∀ p, 0 ≤ γ p) (g : History E X m r) :
    0 ≤ weight flat x γ g :=
  prod_nonneg fun _ _ ↦ mul_nonneg (prod_nonneg fun e _ ↦ stepFactor_nonneg hx _ _ e)
    (prod_nonneg fun p _ ↦ conFactor_nonneg hγ _ p)

end Weight

variable {I : Type*} [Fintype I] [DecidableEq I] {ℓ m r : ℕ} [NeZero ℓ] [NeZero m] [NeZero r]
  [Fintype E] [DecidableEq E] [Fintype P] [DecidableEq P]
  {bd : P → Finset E} {flat : P → (E → X) → Prop} {var : (I → ZMod (2 * ℓ)) → Finset E}
  {con : (I → ZMod (2 * ℓ)) → Finset P} {kinds : (I → ZMod (2 * ℓ)) → Finset E → Prop}
  {x : E → ℝ} {γ : P → ℝ}

/-- What a history does in a slab. -/
def slab (g : History E X m r) (n : ZMod (2 * m)) (j : ℕ) (e : E) : X :=
  g (e, slabStart m r n + j)

/-- A product over the cells in the slabs. -/
theorem prod_spaceTime (F : (I → ZMod (2 * ℓ)) → ZMod (2 * m) → ℝ) :
    ∏ b : SpaceTime I ℓ m, F (space b) (b none) = ∏ n, ∏ y, F y n := by
  rw [← Fintype.prod_prod_type' fun n y ↦ F y n]
  let φ : SpaceTime I ℓ m ≃ ZMod (2 * m) × (I → ZMod (2 * ℓ)) :=
    { toFun := fun b ↦ (b none, space b)
      invFun := fun q i ↦ match i with
        | none => q.1
        | some i => q.2 i
      left_inv := fun b ↦ funext fun i ↦ by cases i <;> rfl
      right_inv := fun q ↦ rfl }
  exact φ.prod_comp fun q ↦ F q.2 q.1

/-- **The weight is a product over the cells in the slabs.** -/
theorem System.prod_cellWeight (𝒮 : System I ℓ bd flat var con kinds x γ) (g : History E X m r) :
    ∏ b : SpaceTime I ℓ m, cellWeight flat var con x γ r (space b) (slab g (b none)) =
      weight flat x γ g := by
  rw [prod_spaceTime fun y n ↦ cellWeight flat var con x γ r y (slab g n)]
  simp only [prod_cellWeight_space 𝒮.exists_var 𝒮.exists_con 𝒮.rate_nonneg 𝒮.weight_nonneg]
  have hg : ∀ t, 0 ≤ ∏ p, conFactor flat γ (conf g t) p := fun t ↦
    prod_nonneg fun p _ ↦ conFactor_nonneg 𝒮.weight_nonneg _ p
  have h1 : ∀ n j, slab g n j = conf g (slabStart m r n + (j : ℕ)) := fun _ _ ↦ rfl
  have h2 : ∀ n j, slab g n (j + 1) = conf g (slabStart m r n + (j : ℕ) + 1) := fun n j ↦ by
    rw [h1, Nat.cast_succ, add_assoc]
  simp only [h2, h1]
  rw [prod_slab fun t ↦ (∏ e, stepFactor x (conf g t) (conf g (t + 1)) e) *
    (√(∏ p, conFactor flat γ (conf g t) p) * √(∏ p, conFactor flat γ (conf g (t + 1)) p))]
  rw [weight, prod_mul_distrib, prod_mul_distrib, prod_mul_distrib]
  congr 1
  have h3 : ∏ t, √(∏ p, conFactor flat γ (conf g (t + 1)) p) =
      ∏ t, √(∏ p, conFactor flat γ (conf g t) p) :=
    Equiv.prod_comp (Equiv.addRight (1 : ZMod (2 * m * r)))
      fun t ↦ √(∏ p, conFactor flat γ (conf g t) p)
  rw [h3, ← prod_mul_distrib]
  exact prod_congr rfl fun t _ ↦ Real.mul_self_sqrt (hg t)

variable [Fintype X] [DecidableEq X] [Nonempty X]

/-! ### Bad cells everywhere -/

/-- A closed history as a path. -/
def toPath (g : History E X m r) (i : Fin (2 * m * r + 1)) (e : E) : X := g (e, ((i : ℕ) : ZMod _))

theorem stopped_toPath (g : History E X m r) {t : ℕ} (ht : t ≤ 2 * m * r) :
    stopped (toPath g) t = conf g t := by
  rw [stopped_of_le _ ht]
  rfl

theorem toPath_injective : Injective (toPath : History E X m r → _) := fun g g' h ↦ by
  funext ⟨e, t⟩
  have h1 := congrFun (congrFun h ⟨t.val, (ZMod.val_lt t).trans (Nat.lt_succ_self _)⟩) e
  simp only [toPath, ZMod.natCast_zmod_val] at h1
  exact h1

open scoped Classical in
theorem weight_eq_path (g : History E X m r) : weight flat x γ g = ∏ t ∈ range (2 * m * r),
    ((∏ e, (x e + if stopped (toPath g) (t + 1) e = stopped (toPath g) t e then 1 else 0)) *
      ∏ p, conFactor flat γ (stopped (toPath g) (t + 1)) p) := by
  have h1 : ∏ t ∈ range (2 * m * r),
      ((∏ e, (x e + if stopped (toPath g) (t + 1) e = stopped (toPath g) t e then 1 else 0)) *
        ∏ p, conFactor flat γ (stopped (toPath g) (t + 1)) p) =
      ∏ t ∈ range (2 * m * r), (fun t : ZMod (2 * m * r) ↦
        (∏ e, stepFactor x (conf g t) (conf g (t + 1)) e) *
          ∏ p, conFactor flat γ (conf g (t + 1)) p) (t : ℕ) := prod_congr rfl fun t ht ↦ by
    have h2 := mem_range.1 ht
    rw [stopped_toPath g h2.le, stopped_toPath g h2, Nat.cast_succ]
    refine congrArg₂ (· * ·) (prod_congr rfl fun e _ ↦ ?_) rfl
    unfold stepFactor
    congr
  rw [h1, prod_range_eq (2 * m * r) fun t ↦ (∏ e, stepFactor x (conf g t) (conf g (t + 1)) e) *
    ∏ p, conFactor flat γ (conf g (t + 1)) p, weight, prod_mul_distrib, prod_mul_distrib]
  congr 1
  exact (Equiv.prod_comp (Equiv.addRight (1 : ZMod (2 * m * r)))
    fun t ↦ ∏ p, conFactor flat γ (conf g t) p).symm

/-- A cell that is bad in a slab of the closed history is bad for the path. -/
theorem isBadCellAt_toPath (𝒮 : System I ℓ bd flat var con kinds x γ) {g : History E X m r}
    {y : I → ZMod (2 * ℓ)} {n : ℕ} (hn : n < 2 * m)
    (h : IsBad bd flat var con kinds r y (slab g (n : ZMod (2 * m)))) :
    IsBadCellAt bd flat var con kinds r (stopped (toPath g)) (y, n) := by
  have hle : r * (n + 1) ≤ 2 * m * r := by
    rw [mul_comm]
    exact Nat.mul_le_mul_right r hn
  have h2 : ∀ j ≤ r, slab g (n : ZMod (2 * m)) j = stopped (toPath g) (r * n + j) := fun j hj ↦ by
    rw [stopped_toPath g (le_trans (by rw [Nat.mul_succ]; omega) hle)]
    funext e
    simp only [slab, conf, slabStart_natCast]
    push_cast
    exact congrArg (fun z ↦ g (e, z)) (by ring)
  have h3 := isBad_of_eq (s' := fun j ↦ stopped (toPath g) (r * n + j)) 𝒮.bd_subset 𝒮.flat_congr
    (fun e _ j hj ↦ congrFun (h2 j hj) e) h
  refine fun O hO hOy hg ↦ h3 O hO hOy ⟨fun t _ ht ↦ ?_, fun e he heO ↦ ?_⟩
  · exact hg.1 (r * n + t) (Nat.le_add_right _ _) (by simp only [Nat.mul_succ]; omega)
  · have h4 := hg.2 e he heO
    rw [Nat.mul_succ] at h4
    exact h4

open scoped Classical in
/-- **The weight of the histories for which all cells are bad.** -/
theorem sum_all_bad_le (𝒮 : System I ℓ bd flat var con kinds x γ) {D ξ : E → ℝ} {M : E → ℕ}
    {k v : ℕ} {Λ w η z θ : ℝ} (hD : ∀ e, D e = 1 + x e * Fintype.card X)
    (H : RunConstraints.IsControlled bd flat var con kinds (fun U ↦ ∏ p, conFactor flat γ U p) D ξ
      M k r Λ w η z) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hθ : ∀ e, (D e ^ r)⁻¹ ≤ θ ^ M e)
    (hv : ∀ y, #(var y) ≤ v) :
    ∑ g : History E X m r, (if ∀ b : SpaceTime I ℓ m,
        IsBad bd flat var con kinds r (space b) (slab g (b none)) then weight flat x γ g else 0) ≤
      (∏ e, (2 * Fintype.card X * (1 + 2 * (D e - 1) * z) ^ (2 * m * r))) * Λ ^ (2 * m * r) *
        (η + (w ^ r)⁻¹ + v * θ) ^ Fintype.card (SpaceTime I ℓ m) := by
  set C : Finset ((I → ZMod (2 * ℓ)) × ℕ) := univ ×ˢ range (2 * m) with hC
  have hCR : ∀ y ∈ C, r * (y.2 + 1) ≤ 2 * m * r := fun y hy ↦ by
    rw [mul_comm]
    exact Nat.mul_le_mul_right r (mem_range.1 (mem_product.1 hy).2)
  have hcard : Fintype.card (SpaceTime I ℓ m) = #C := by
    have h1 := prod_spaceTime (I := I) (ℓ := ℓ) (m := m) fun _ _ ↦ (2 : ℝ)
    simp only [prod_const, card_univ, ← pow_mul] at h1
    have h2 := Nat.pow_right_injective (le_refl 2) (by exact_mod_cast h1 :
      2 ^ Fintype.card (SpaceTime I ℓ m) = 2 ^ _)
    rw [h2, hC, card_product, card_range, card_univ, ZMod.card]
  have key := RunConstraints.sum_bad_le (R := 2 * m * r) (C := C) 𝒮.rate_nonneg hD H hθ0 hθ1 hθ hv
    hCR
  rw [hcard]
  refine le_trans ?_ key
  set T : (Fin (2 * m * r + 1) → E → X) → ℝ := fun h ↦
    if ∀ y ∈ C, IsBadCellAt bd flat var con kinds r (stopped h) y then
      ∏ t ∈ range (2 * m * r),
        ((∏ e, (x e + if stopped h (t + 1) e = stopped h t e then 1 else 0)) *
          ∏ p, conFactor flat γ (stopped h (t + 1)) p) else 0 with hT
  have hT0 : ∀ h, 0 ≤ T h := fun h ↦ by
    simp only [hT]
    split_ifs
    · refine prod_nonneg fun t _ ↦ mul_nonneg (prod_nonneg fun e _ ↦ ?_)
        (prod_nonneg fun p _ ↦ conFactor_nonneg 𝒮.weight_nonneg _ p)
      have := 𝒮.rate_nonneg e
      split_ifs <;> positivity
    · exact le_rfl
  calc _ ≤ ∑ g : History E X m r, T (toPath g) := sum_le_sum fun g _ ↦ by
        split_ifs with h
        · refine le_of_eq ?_
          simp only [hT]
          rw [if_pos, weight_eq_path]
          rintro ⟨y, n⟩ hyn
          refine isBadCellAt_toPath 𝒮 (mem_range.1 (mem_product.1 hyn).2) ?_
          exact h fun i ↦ match i with
            | none => ((n : ℕ) : ZMod (2 * m))
            | some i => y i
        · exact hT0 _
    _ = ∑ h ∈ univ.image toPath, T h := (sum_image fun g _ g' _ h ↦ toPath_injective h).symm
    _ ≤ ∑ h, T h := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun h _ _ ↦ hT0 h
    _ = _ := by
        refine sum_congr rfl fun h _ ↦ ?_
        simp only [hT]

open scoped Classical in
/-- **Many bad cells are improbable.** See the module docstring. -/
theorem System.sum_bad_le (𝒮 : System I ℓ bd flat var con kinds x γ) {u : ℝ} (hu : 0 ≤ u)
    (h : ∑ g : History E X m r, (if ∀ b : SpaceTime I ℓ m,
        IsBad bd flat var con kinds r (space b) (slab g (b none)) then weight flat x γ g else 0) ≤
      (∑ g : History E X m r, weight flat x γ g) * u ^ Fintype.card (SpaceTime I ℓ m))
    (A : Finset (SpaceTime I ℓ m)) :
    ∑ g : History E X m r, (if ∀ b ∈ A,
        IsBad bd flat var con kinds r (space b) (slab g (b none)) then weight flat x γ g else 0) ≤
      (∑ g : History E X m r, weight flat x γ g) * u ^ #A := by
  have key := (𝒮.geometry m).sum_property_le (r := r)
    (w := fun b s ↦ cellWeight flat var con x γ r (space b) s)
    (B := fun b s ↦ IsBad bd flat var con kinds r (space b) s)
    (fun b s ↦ cellWeight_nonneg 𝒮.rate_nonneg 𝒮.weight_nonneg r _ s) (𝒮.isInvariant_weight r)
    (𝒮.isInvariant_bad r) hu
  have h1 : ∀ g : History E X m r, ∏ b : SpaceTime I ℓ m,
      cellWeight flat var con x γ r (space b) ((𝒮.geometry m).slab g (b none)) =
        weight flat x γ g := 𝒮.prod_cellWeight
  have h2 := key (by
    refine le_trans (le_of_eq ?_) (h.trans_eq ?_)
    · exact sum_congr rfl fun g _ ↦ if_congr Iff.rfl (h1 g) rfl
    · exact congrArg (· * _) (sum_congr rfl fun g _ ↦ (h1 g).symm)) A
  refine le_trans (le_of_eq ?_) (h2.trans_eq ?_)
  · exact sum_congr rfl fun g _ ↦ if_congr Iff.rfl (h1 g).symm rfl
  · exact congrArg (· * _) (sum_congr rfl fun g _ ↦ h1 g)

end LGT.ReflectedCells

end
