/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ClosedSums
import LGTLean.Net.ReflectedCells
import LGTLean.Net.RunSum

/-!
# Closed histories with bad cells on a torus

The cells and reflections are those of `LGTLean/Net/ReflectedCells.lean`. A closed history gives a
value to each variable at each of the times `ℤ/(2 m r)`, in `2 m` slabs of `r` steps
(`LGT.ReflectedCells.History`), and has the weight `LGT.ReflectedCells.weight`.

* `LGT.ReflectedCells.System.prod_cellWeight`: the weight is the product of those of the cells in
  the slabs.
* `LGT.ReflectedCells.sum_all_bad_le`: the bound of `LGT.RunConstraints.sum_bad_le` for the
  histories for which all cells are bad.
* `LGT.ReflectedCells.le_sum_weight`: the total weight from below, by the histories for which some
  variables are constant.
* `LGT.ReflectedCells.System.sum_bad_le`: **if this bound is at most the part `u ^ N` of a lower
  bound `Z₀` of the total weight, `N` the number of the cells, then for every set `A` of cells in
  the slabs the histories for which all cells in `A` are bad have at most the part `u ^ #A` of the
  total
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
def weight (flat : P → (E → X) → Prop) (x : E → X → X → ℝ) (γ : P → ℝ) (g : History E X m r) : ℝ :=
  ∏ t, ((∏ e, stepFactor x (conf g t) (conf g (t + 1)) e) * ∏ p, conFactor flat γ (conf g t) p)

variable {flat : P → (E → X) → Prop} {x : E → X → X → ℝ} {γ : P → ℝ}

theorem weight_nonneg (hx : ∀ e a b, 0 ≤ x e a b) (hγ : ∀ p, 0 ≤ γ p) (g : History E X m r) :
    0 ≤ weight flat x γ g :=
  prod_nonneg fun _ _ ↦ mul_nonneg (prod_nonneg fun e _ ↦ stepFactor_nonneg hx _ _ e)
    (prod_nonneg fun p _ ↦ conFactor_nonneg hγ _ p)

end Weight

variable {I : Type*} [Fintype I] [DecidableEq I] {ℓ m r : ℕ} [NeZero ℓ] [NeZero m] [NeZero r]
  [Fintype E] [DecidableEq E] [Fintype P] [DecidableEq P]
  {bd : P → Finset E} {flat : P → (E → X) → Prop} {var : (I → ZMod (2 * ℓ)) → Finset E}
  {con : (I → ZMod (2 * ℓ)) → Finset P} {kinds : (I → ZMod (2 * ℓ)) → Finset E → Prop}
  {x : E → X → X → ℝ} {γ : P → ℝ}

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
    ((∏ e, (x e (stopped (toPath g) t e) (stopped (toPath g) (t + 1) e) +
      if stopped (toPath g) (t + 1) e = stopped (toPath g) t e then 1 else 0)) *
        ∏ p, conFactor flat γ (stopped (toPath g) (t + 1)) p) := by
  have h1 : ∏ t ∈ range (2 * m * r),
      ((∏ e, (x e (stopped (toPath g) t e) (stopped (toPath g) (t + 1) e) +
        if stopped (toPath g) (t + 1) e = stopped (toPath g) t e then 1 else 0)) *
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
theorem sum_all_bad_le {x : E → ℝ} (hx : ∀ e, 0 ≤ x e) {K : E → X → X → ℝ} {k : ℝ}
    (hK : RunConstraints.IsStepKernel K k)
    (𝒮 : System I ℓ bd flat var con kinds (fun e a b ↦ x e * K e a b) γ) {D ξ : E → ℝ} {M : E → ℕ}
    {κ k' v : ℕ} {Λ w η z θ : ℝ} (hD : ∀ e, D e = 1 + x e * Fintype.card X)
    (H : RunConstraints.IsControlled bd flat var con kinds (fun U ↦ ∏ p, conFactor flat γ U p) D ξ
      M κ k' r Λ w η z k) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hθ : ∀ e, (D e ^ r)⁻¹ ≤ θ ^ M e)
    (hv : ∀ y, #(var y) ≤ v) :
    ∑ g : History E X m r, (if ∀ b : SpaceTime I ℓ m,
        IsBad bd flat var con kinds r (space b) (slab g (b none)) then
          weight flat (fun e a b ↦ x e * K e a b) γ g else 0) ≤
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
  have key := RunConstraints.sum_bad_le (R := 2 * m * r) (C := C) hK hx hD H hθ0 hθ1 hθ hv hCR
  rw [hcard]
  refine le_trans ?_ key
  set T : (Fin (2 * m * r + 1) → E → X) → ℝ := fun h ↦
    if ∀ y ∈ C, IsBadCellAt bd flat var con kinds r (stopped h) y then
      ∏ t ∈ range (2 * m * r),
        ((∏ e, (x e * K e (stopped h t e) (stopped h (t + 1) e) +
          if stopped h (t + 1) e = stopped h t e then 1 else 0)) *
            ∏ p, conFactor flat γ (stopped h (t + 1)) p) else 0 with hT
  have hT0 : ∀ h, 0 ≤ T h := fun h ↦ by
    simp only [hT]
    split_ifs
    · refine prod_nonneg fun t _ ↦ mul_nonneg (prod_nonneg fun e _ ↦ ?_)
        (prod_nonneg fun p _ ↦ conFactor_nonneg 𝒮.weight_nonneg _ p)
      have := 𝒮.rate_nonneg e (stopped h t e) (stopped h (t + 1) e)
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
/-- **The chessboard estimate for a property of the cells.** See the module docstring. -/
theorem System.sum_property_le (𝒮 : System I ℓ bd flat var con kinds x γ)
    {B : SpaceTime I ℓ m → (ℕ → E → X) → Prop} (hB : (𝒮.geometry m).IsInvariant r B) {u : ℝ}
    (hu : 0 ≤ u)
    (h : ∑ g : History E X m r, (if ∀ b : SpaceTime I ℓ m, B b (slab g (b none)) then
        weight flat x γ g else 0) ≤
      (∑ g : History E X m r, weight flat x γ g) * u ^ Fintype.card (SpaceTime I ℓ m))
    (A : Finset (SpaceTime I ℓ m)) :
    ∑ g : History E X m r, (if ∀ b ∈ A, B b (slab g (b none)) then weight flat x γ g else 0) ≤
      (∑ g : History E X m r, weight flat x γ g) * u ^ #A := by
  have key := (𝒮.geometry m).sum_property_le (r := r)
    (w := fun b s ↦ cellWeight flat var con x γ r (space b) s) (B := B)
    (fun b s ↦ cellWeight_nonneg 𝒮.rate_nonneg 𝒮.weight_nonneg r _ s) (𝒮.isInvariant_weight r)
    hB hu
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

open scoped Classical in
/-- **Many bad cells are improbable.** -/
theorem System.sum_bad_le (𝒮 : System I ℓ bd flat var con kinds x γ) {u : ℝ} (hu : 0 ≤ u)
    (h : ∑ g : History E X m r, (if ∀ b : SpaceTime I ℓ m,
        IsBad bd flat var con kinds r (space b) (slab g (b none)) then weight flat x γ g else 0) ≤
      (∑ g : History E X m r, weight flat x γ g) * u ^ Fintype.card (SpaceTime I ℓ m))
    (A : Finset (SpaceTime I ℓ m)) :
    ∑ g : History E X m r, (if ∀ b ∈ A,
        IsBad bd flat var con kinds r (space b) (slab g (b none)) then weight flat x γ g else 0) ≤
      (∑ g : History E X m r, weight flat x γ g) * u ^ #A :=
  𝒮.sum_property_le (B := fun b s ↦ IsBad bd flat var con kinds r (space b) s)
    (𝒮.isInvariant_bad r) hu h A

/-! ### The total weight from below -/

omit [Fintype I] [DecidableEq I] [NeZero ℓ] [DecidableEq P] in
/-- **The histories for which the variables in `T` are constant.** If the constraints have a weight
of at least `w₀` for these values, whatever the other variables are, then the total weight is at
least that of independent free variables. -/
theorem le_sum_weight {x : E → ℝ} (hx : ∀ e, 0 ≤ x e) {K : E → X → X → ℝ} {k : ℝ}
    (hK : RunConstraints.IsStepKernel K k) (hγ : ∀ p, 0 ≤ γ p) (T : Finset E) (a : E → X) {w₀ : ℝ}
    (hw₀ : 0 ≤ w₀) (h : ∀ U : E → X, (∀ e ∈ T, U e = a e) → w₀ ≤ ∏ p, conFactor flat γ U p) :
    (w₀ * ∏ e ∈ Tᶜ, (1 + Fintype.card X * x e)) ^ (2 * m * r) ≤
      ∑ g : History E X m r, weight flat (fun e a b ↦ x e * K e a b) γ g := by
  classical
  have hxK : ∀ e a b, 0 ≤ x e * K e a b := fun e a b ↦ mul_nonneg (hx e) (hK.nonneg e a b)
  set V := {e // e ∈ Tᶜ} with hV
  set φ : (V × ZMod (2 * m * r) → X) → History E X m r := fun g y ↦
    if h : y.1 ∈ Tᶜ then g (⟨y.1, h⟩, y.2) else a y.1 with hφ
  have hinj : Injective φ := fun g g' h ↦ funext fun ⟨v, t⟩ ↦ by
    have h1 := congrFun h (v.val, t)
    simpa only [hφ, dif_pos v.property] using h1
  have h1 : ∏ v : V, (1 + Fintype.card X * x v.val) ^ (2 * m * r) ≤
      ∑ g : V × ZMod (2 * m * r) → X, ∏ t, ∏ v : V, (x v.val * K v.val (g (v, t)) (g (v, t + 1)) +
        if g (v, t + 1) = g (v, t) then 1 else 0) := by
    have h0 : ∀ N, N = 2 * (m * r) → ∀ [NeZero N],
        ∏ v : V, (1 + Fintype.card X * x v.val) ^ N ≤ ∑ g : V × ZMod N → X, ∏ t, ∏ v : V,
          (x v.val * K v.val (g (v, t)) (g (v, t + 1)) +
            if g (v, t + 1) = g (v, t) then 1 else 0) := by
      rintro _ rfl _
      exact MatterCells.le_sum_kernel_steps (G := X) (V := V) (m * r)
        (K := fun v ↦ K v.val) (fun v ↦ hK.symm _) (fun v ↦ hK.sum_eq _) fun v ↦ hx _
    exact h0 _ (mul_assoc _ _ _)
  have h2 : ∀ g, w₀ ^ (2 * m * r) *
      ∏ t, ∏ v : V, (x v.val * K v.val (g (v, t)) (g (v, t + 1)) +
        if g (v, t + 1) = g (v, t) then 1 else 0) ≤
          weight flat (fun e a b ↦ x e * K e a b) γ (φ g) := fun g ↦ by
    have h3 : w₀ ^ (2 * m * r) = ∏ _t : ZMod (2 * m * r), w₀ := by
      rw [prod_const, card_univ, ZMod.card]
    rw [h3, ← prod_mul_distrib, weight]
    have hstep : ∀ t, 0 ≤ ∏ v : V, (x v.val * K v.val (g (v, t)) (g (v, t + 1)) +
        if g (v, t + 1) = g (v, t) then (1 : ℝ) else 0) :=
      fun t ↦ prod_nonneg fun v _ ↦ by
        have := hxK v.val (g (v, t)) (g (v, t + 1))
        split_ifs <;> positivity
    refine prod_le_prod₀ (fun t _ ↦ mul_nonneg hw₀ (hstep t)) fun t _ ↦ ?_
    rw [mul_comm]
    refine mul_le_mul ?_ (h _ fun e he ↦ ?_) hw₀
      (prod_nonneg fun e _ ↦ stepFactor_nonneg hxK _ _ e)
    · rw [← prod_mul_prod_compl T]
      have h4 : ∏ e ∈ Tᶜ, stepFactor (fun e a b ↦ x e * K e a b) (conf (φ g) t)
          (conf (φ g) (t + 1)) e =
          ∏ v : V, (x v.val * K v.val (g (v, t)) (g (v, t + 1)) +
            if g (v, t + 1) = g (v, t) then 1 else 0) := by
        rw [← prod_coe_sort Tᶜ]
        refine prod_congr rfl fun v _ ↦ ?_
        have h5 : ∀ t, conf (φ g) t v.val = g (v, t) := fun t ↦ dif_pos v.property
        simp only [stepFactor, h5]
      rw [h4]
      refine le_mul_of_one_le_left (hstep t) (one_le_prod₀ fun e he ↦ ?_)
      have h5 : ∀ t, conf (φ g) t e = a e := fun t ↦ dif_neg fun h ↦ (mem_compl.1 h) he
      rw [stepFactor, h5, h5, if_pos rfl]
      exact le_add_of_nonneg_left (hxK e _ _)
    · exact dif_neg fun h ↦ (mem_compl.1 h) he
  calc _ = w₀ ^ (2 * m * r) * ∏ v : V, (1 + Fintype.card X * x v.val) ^ (2 * m * r) := by
        rw [mul_pow, ← prod_pow, ← prod_coe_sort Tᶜ]
    _ ≤ w₀ ^ (2 * m * r) * ∑ g : V × ZMod (2 * m * r) → X,
          ∏ t, ∏ v : V, (x v.val * K v.val (g (v, t)) (g (v, t + 1)) +
            if g (v, t + 1) = g (v, t) then 1 else 0) :=
        mul_le_mul_of_nonneg_left h1 (pow_nonneg hw₀ _)
    _ ≤ ∑ g, weight flat (fun e a b ↦ x e * K e a b) γ (φ g) := by
        rw [mul_sum]
        exact sum_le_sum fun g _ ↦ h2 g
    _ = ∑ g ∈ univ.image φ, weight flat (fun e a b ↦ x e * K e a b) γ g :=
        (sum_image fun g _ g' _ h ↦ hinj h).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun g _ _ ↦ weight_nonneg hxK hγ g

/-! ### Constant variables, from above -/

omit [Fintype I] [DecidableEq I] [NeZero ℓ] [DecidableEq P] in
open scoped Classical in
/-- **The weight of the histories for which the variables in `T` never change**, if the product of
the constraints is at most `w₀` at all times, for a uniform choice of the new values. -/
theorem sum_const_le {x : E → ℝ} (hx : ∀ e, 0 ≤ x e) (hγ : ∀ p, 0 ≤ γ p) (T : Finset E) {w₀ : ℝ}
    (hw₀ : 0 ≤ w₀) {Q : History E X m r → Prop}
    (hQ : ∀ g, Q g → (∀ e ∈ T, ∀ t, g (e, t + 1) = g (e, t)) ∧
      ∀ t, ∏ p, conFactor flat γ (conf g t) p ≤ w₀) :
    ∑ g : History E X m r, (if Q g then weight flat (fun e _ _ ↦ x e) γ g else 0) ≤
      (Fintype.card X : ℝ) ^ Fintype.card E *
        (w₀ * ((∏ e ∈ T, (1 + x e)) * ∏ e ∈ Tᶜ, (1 + Fintype.card X * x e))) ^ (2 * m * r) := by
  set R := 2 * m * r with hR
  let f : E → (ZMod R → X) → ℝ := fun e h ↦
    if e ∈ T → ∀ t, h (t + 1) = h t then ∏ t, (x e + if h (t + 1) = h t then 1 else 0) else 0
  have hprod : ∀ e (h : ZMod R → X), 0 ≤ ∏ t, (x e + if h (t + 1) = h t then (1 : ℝ) else 0) :=
    fun e h ↦ prod_nonneg fun t _ ↦ by have := hx e; split_ifs <;> positivity
  have hf : ∀ e h, 0 ≤ f e h := fun e h ↦ by
    simp only [f]
    split_ifs
    exacts [hprod e h, le_rfl]
  have h1 : ∀ g : History E X m r, (if Q g then weight flat (fun e _ _ ↦ x e) γ g else 0) ≤
      w₀ ^ R * ∏ e, f e fun t ↦ g (e, t) := fun g ↦ by
    split_ifs with hg
    · obtain ⟨h2, h3⟩ := hQ g hg
      have h4 : ∏ e, f e (fun t ↦ g (e, t)) =
          ∏ t, ∏ e, stepFactor (fun e _ _ ↦ x e) (conf g t) (conf g (t + 1)) e := by
        rw [prod_comm]
        refine prod_congr rfl fun e _ ↦ ?_
        simp only [f]
        rw [if_pos (h2 e)]
        refine prod_congr rfl fun t _ ↦ ?_
        unfold stepFactor
        congr!
      have h5 : w₀ ^ R = ∏ _t : ZMod R, w₀ := by rw [prod_const, card_univ, ZMod.card]
      rw [h4, h5, ← prod_mul_distrib, weight]
      refine prod_le_prod₀ (fun t _ ↦ mul_nonneg (prod_nonneg fun e _ ↦
          stepFactor_nonneg (fun e _ _ ↦ hx e) _ _ e)
          (prod_nonneg fun p _ ↦ conFactor_nonneg hγ _ p)) fun t _ ↦ ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (h3 t)
        (prod_nonneg fun e _ ↦ stepFactor_nonneg (fun e _ _ ↦ hx e) _ _ e)
    · exact mul_nonneg (pow_nonneg hw₀ _) (prod_nonneg fun e _ ↦ hf e fun t ↦ g (e, t))
  have h2 : ∑ g : History E X m r, ∏ e, f e (fun t ↦ g (e, t)) = ∏ e, ∑ h, f e h := by
    have h3 := (prod_univ_sum (fun _ : E ↦ (univ : Finset (ZMod R → X))) f).symm
    rw [Fintype.piFinset_univ] at h3
    rw [← h3]
    exact Fintype.sum_equiv (Equiv.curry _ _ _) _ _ fun g ↦ rfl
  have h3 : ∀ e, ∑ h, f e h ≤ Fintype.card X *
      (if e ∈ T then 1 + x e else 1 + Fintype.card X * x e) ^ R := fun e ↦ by
    by_cases he : e ∈ T
    · simp only [f, he, forall_true_left, ite_true]
      convert sum_const_link_le R (hx e)
    · simp only [f, he, false_implies, ite_true, ite_false]
      convert sum_link_le (G := X) R (hx e)
  refine (sum_le_sum fun g _ ↦ h1 g).trans ?_
  rw [← mul_sum, h2]
  refine (mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun e _ ↦ sum_nonneg fun h _ ↦ hf e h)
    fun e _ ↦ h3 e) (pow_nonneg hw₀ _)).trans (le_of_eq ?_)
  rw [prod_mul_distrib, prod_const, card_univ, prod_pow, prod_ite, mul_pow w₀]
  have h4 : univ.filter (fun e ↦ e ∈ T) = T := by ext; simp
  have h5 : univ.filter (fun e ↦ e ∉ T) = Tᶜ := by ext; simp
  rw [h4, h5]
  ring

end LGT.ReflectedCells

end
