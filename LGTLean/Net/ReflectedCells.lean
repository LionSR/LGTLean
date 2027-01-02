/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.CellHistories
import LGTLean.Net.SlabChessboard
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Cells of variables and constraints on a torus with reflections

`E` are variables with values in `X`, `P` constraints on them, and the cells are the points `b` of a
torus `(ℤ/2ℓ)^I`; the cell `b` has the variables `var b` and the constraints `con b`, and sets of
variables that are its good kinds, as in `LGTLean/Net/CellHistories.lean`. A *reflection*
(`LGT.ReflectedCells.Reflection`) acts on all of these. `LGT.ReflectedCells.System` asks for one
reflection for every direction `i` and every place `c` on the torus.

The weight of a closed history, with `2 m` slabs of `r` steps, is a product over the steps

`∏_e (x e a a' + 1{a' = a}) · ∏_p (γ p if p is satisfied)`, `a` and `a'` the old and the new value.

The rate `x e` of a uniform choice of the new value does not depend on the values. It is symmetric
in them, and invariant under the reflections.

* `LGT.ReflectedCells.System.geometry`: the cells in the slabs, as a geometry in the sense of
  `LGTLean/Net/SlabChessboard.lean`. The number of the slabs is independent of the side of the
  torus.
* `LGT.ReflectedCells.prod_cellWeight`: **the weight is a product over the cells in the slabs.**
  Each variable gives an equal part of its factor, in the sense of roots, to each cell that it is
  in, and each constraint half of it at the beginning and half of it at the end of a step.
* `LGT.ReflectedCells.System.isInvariant_bad`, `LGT.ReflectedCells.System.isInvariant_weight`:
  the property to be bad and the weight of a cell are invariant.
-/

open Finset Function ReflectionMaximum

noncomputable section

namespace LGT.ReflectedCells

open LinkHistory HistoryCells

variable {E X P Y : Type*}

/-! ### Reflections of cells -/

/-- The reflection of a configuration. -/
def act (move : E → E) (value : E → X → X) (U : E → X) (e : E) : X := value e (U (move e))

/-- **A reflection of the variables, constraints and cells.** -/
structure Reflection [DecidableEq E] (bd : P → Finset E) (flat : P → (E → X) → Prop)
    (var : Y → Finset E) (con : Y → Finset P) (kinds : Y → Finset E → Prop) where
  /-- The reflection of the variables. -/
  move : E → E
  /-- The reflection of the values. -/
  value : E → X → X
  /-- The reflection of the constraints. -/
  cons : P → P
  /-- The reflection of the cells. -/
  cell : Y → Y
  move_move : ∀ e, move (move e) = e
  cons_cons : ∀ p, cons (cons p) = p
  cell_cell : ∀ y, cell (cell y) = y
  value_value : ∀ e a, value e (value (move e) a) = a
  var_mem : ∀ y, ∀ e ∈ var y, move e ∈ var (cell y)
  con_mem : ∀ y, ∀ p ∈ con y, cons p ∈ con (cell y)
  bd_mem : ∀ p, ∀ e ∈ bd p, move e ∈ bd (cons p)
  flat_act : ∀ p U, flat (cons p) (act move value U) ↔ flat p U
  kinds_image : ∀ y O, kinds y O → kinds (cell y) (O.image move)

section Single

variable [DecidableEq E] {bd : P → Finset E} {flat : P → (E → X) → Prop} {var : Y → Finset E}
  {con : Y → Finset P} {kinds : Y → Finset E → Prop}

/-- A cell is bad in the slab with the configurations `s 0, …, s r`. -/
def IsBad (bd : P → Finset E) (flat : P → (E → X) → Prop) (var : Y → Finset E)
    (con : Y → Finset P) (kinds : Y → Finset E → Prop) (r : ℕ) (y : Y) (s : ℕ → E → X) : Prop :=
  ∀ O, kinds y O → O ⊆ var y → ¬ IsGoodCell bd flat var con s y O 0 r

/-- Whether a cell is bad depends on its variables only. -/
theorem isBad_of_eq (hcon : ∀ y, ∀ p ∈ con y, bd p ⊆ var y)
    (hflat : ∀ p g g', (∀ e ∈ bd p, g e = g' e) → flat p g → flat p g') {r : ℕ} {y : Y}
    {s s' : ℕ → E → X} (h : ∀ e ∈ var y, ∀ j ≤ r, s j e = s' j e)
    (hs : IsBad bd flat var con kinds r y s) : IsBad bd flat var con kinds r y s' := by
  refine fun O hO hOy hg ↦ hs O hO hOy ⟨fun t h0 ht ↦ ⟨fun e he ↦ ?_, fun p hp ↦ ?_⟩,
    fun e he heO h1 ↦ ?_⟩
  · rw [h e (hOy he) t ht, h e (hOy he) 0 (Nat.zero_le r)]
    exact (hg.1 t h0 ht).1 e he
  · rw [← (hg.1 t h0 ht).2 p hp]
    exact ⟨hflat p _ _ fun e he ↦ h e (hcon y p hp he) t ht,
      hflat p _ _ fun e he ↦ (h e (hcon y p hp he) t ht).symm⟩
  · rw [h e he r le_rfl, h e he 0 (Nat.zero_le r)] at h1
    exact hg.2 e he heO h1

theorem isBad_reverse_of {r : ℕ} {y : Y} {s : ℕ → E → X}
    (h : IsBad bd flat var con kinds r y fun j ↦ s (r - j)) :
    IsBad bd flat var con kinds r y s := fun O hO hOy hg ↦ h O hO hOy
  ⟨fun t _ _ ↦ ⟨fun e he ↦ by
    dsimp only
    rw [(hg.1 (r - t) (Nat.zero_le _) (Nat.sub_le _ _)).1 e he,
      (hg.1 (r - 0) (Nat.zero_le _) (Nat.sub_le _ _)).1 e he],
    (hg.1 (r - t) (Nat.zero_le _) (Nat.sub_le _ _)).2⟩, fun e he heO ↦ by
      dsimp only
      rw [Nat.sub_self, Nat.sub_zero]
      exact (hg.2 e he heO).symm⟩

namespace Reflection

variable (ρ : Reflection bd flat var con kinds)

theorem value_injective (e : E) : Injective (ρ.value e) := fun a b h ↦ by
  have h1 := ρ.value_value (ρ.move e)
  rw [ρ.move_move] at h1
  rw [← h1 a, h, h1]

theorem act_act (U : E → X) : act ρ.move ρ.value (act ρ.move ρ.value U) = U := funext fun e ↦ by
  simp only [act, ρ.value_value, ρ.move_move]

theorem mem_image_move {O : Finset E} {e : E} : e ∈ O.image ρ.move ↔ ρ.move e ∈ O := by
  refine ⟨fun h ↦ ?_, fun h ↦ mem_image.2 ⟨_, h, ρ.move_move e⟩⟩
  obtain ⟨f, hf, rfl⟩ := mem_image.1 h
  rwa [ρ.move_move]

theorem bd_image (p : P) (O : Finset E) : bd (ρ.cons p) ⊆ O.image ρ.move ↔ bd p ⊆ O := by
  refine ⟨fun h e he ↦ ?_, fun h e he ↦ ρ.mem_image_move.2 (h ?_)⟩
  · have h1 := ρ.mem_image_move.1 (h (ρ.bd_mem p e he))
    rwa [ρ.move_move] at h1
  · have h1 := ρ.bd_mem _ e he
    rwa [ρ.cons_cons] at h1

/-- **The reflection of a good cell is good.** -/
theorem isGoodCell_act {r : ℕ} {y : Y} {O : Finset E} {s : ℕ → E → X}
    (h : IsGoodCell bd flat var con s y O 0 r) :
    IsGoodCell bd flat var con (fun j ↦ act ρ.move ρ.value (s j)) (ρ.cell y) (O.image ρ.move)
      0 r := by
  refine ⟨fun t h0 ht ↦ ⟨fun e he ↦ ?_, fun p hp ↦ ?_⟩, fun e he heO h1 ↦ ?_⟩
  · exact congrArg (ρ.value e) ((h.1 t h0 ht).1 _ (ρ.mem_image_move.1 he))
  · have h1 := ρ.con_mem _ p hp
    rw [ρ.cell_cell] at h1
    have h2 := ρ.flat_act (ρ.cons p) (s t)
    have h3 := ρ.bd_image (ρ.cons p) O
    rw [ρ.cons_cons] at h2 h3
    rw [h2, h3]
    exact (h.1 t h0 ht).2 _ h1
  · have h2 := ρ.var_mem _ e he
    rw [ρ.cell_cell] at h2
    exact h.2 _ h2 (fun h3 ↦ heO (ρ.mem_image_move.2 h3)) (ρ.value_injective e h1)

theorem isBad_of_act {r : ℕ} {y : Y} {s : ℕ → E → X}
    (h : IsBad bd flat var con kinds r (ρ.cell y) fun j ↦ act ρ.move ρ.value (s j)) :
    IsBad bd flat var con kinds r y s := fun O hO hOy hg ↦
  h _ (ρ.kinds_image y O hO) (fun e he ↦ by
    have := ρ.var_mem y _ (hOy (ρ.mem_image_move.1 he))
    rwa [ρ.move_move] at this) (ρ.isGoodCell_act hg)

theorem isBad_act {r : ℕ} {y : Y} {s : ℕ → E → X} :
    IsBad bd flat var con kinds r (ρ.cell y) (fun j ↦ act ρ.move ρ.value (s j)) ↔
      IsBad bd flat var con kinds r y s := by
  refine ⟨ρ.isBad_of_act, fun h ↦ ρ.isBad_of_act ?_⟩
  simp only [ρ.act_act, ρ.cell_cell]
  exact h

end Reflection

/-! ### The weight of a cell -/

open scoped Classical in
/-- The number of the cells with a variable. -/
def varCount [Fintype Y] (var : Y → Finset E) (e : E) : ℕ := #(univ.filter fun y ↦ e ∈ var y)

open scoped Classical in
/-- The factor of a variable in a step. -/
def stepFactor (x : E → X → X → ℝ) (U U' : E → X) (e : E) : ℝ :=
  x e (U e) (U' e) + if U' e = U e then 1 else 0

open scoped Classical in
/-- The factor of a constraint. -/
def conFactor (flat : P → (E → X) → Prop) (γ : P → ℝ) (U : E → X) (p : P) : ℝ :=
  if flat p U then γ p else 1

/-- **The weight of a cell** in the slab with the configurations `s 0, …, s r`. -/
def cellWeight [Fintype Y] [DecidableEq P] (flat : P → (E → X) → Prop) (var : Y → Finset E)
    (con : Y → Finset P) (x : E → X → X → ℝ) (γ : P → ℝ) (r : ℕ) (y : Y) (s : ℕ → E → X) : ℝ :=
  ∏ j ∈ range r, ((∏ e ∈ var y, stepFactor x (s j) (s (j + 1)) e ^ (varCount var e : ℝ)⁻¹) *
    ∏ p ∈ con y, (conFactor flat γ (s j) p * conFactor flat γ (s (j + 1)) p) ^
      (2 * varCount con p : ℝ)⁻¹)

open scoped Classical in
omit [DecidableEq E] in
theorem stepFactor_congr {x : E → X → X → ℝ} {U U' V V' : E → X} {e f : E}
    (h0 : x e (U e) (U' e) = x f (V f) (V' f))
    (h : U' e = U e ↔ V' f = V f) : stepFactor x U U' e = stepFactor x V V' f :=
  congrArg₂ (· + ·) h0 (if_congr h rfl rfl)

open scoped Classical in
omit [DecidableEq E] in
theorem conFactor_congr {γ : P → ℝ} {U V : E → X} {p p' : P} (h0 : γ p = γ p')
    (h : flat p U ↔ flat p' V) : conFactor flat γ U p = conFactor flat γ V p' :=
  if_congr h h0 rfl

theorem stepFactor_nonneg {x : E → X → X → ℝ} (hx : ∀ e a b, 0 ≤ x e a b) (U U' : E → X) (e : E) :
    0 ≤ stepFactor x U U' e := by
  have := hx e (U e) (U' e)
  unfold stepFactor
  split_ifs <;> positivity

theorem conFactor_nonneg {γ : P → ℝ} (hγ : ∀ p, 0 ≤ γ p) (U : E → X) (p : P) :
    0 ≤ conFactor flat γ U p := by
  unfold conFactor
  split_ifs
  exacts [hγ p, zero_le_one]

/-- A product over the cells with equal parts for each of them. -/
theorem prod_cells_rpow {ι : Type*} [Fintype Y] [Fintype ι] [DecidableEq ι] (v : Y → Finset ι)
    (hv : ∀ i, ∃ y, i ∈ v y) {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i) :
    ∏ y, ∏ i ∈ v y, f i ^ (varCount v i : ℝ)⁻¹ = ∏ i, f i := by
  classical
  rw [prod_comm' (t' := univ) (s' := fun i ↦ univ.filter fun y ↦ i ∈ v y) (by simp)]
  refine prod_congr rfl fun i _ ↦ ?_
  have h1 : varCount v i ≠ 0 := by
    obtain ⟨y, hy⟩ := hv i
    exact (card_pos.2 ⟨y, mem_filter.2 ⟨mem_univ _, hy⟩⟩).ne'
  rw [prod_const, ← Real.rpow_natCast, ← Real.rpow_mul (hf i)]
  have h2 : ((#(univ.filter fun y ↦ i ∈ v y) : ℕ) : ℝ) = varCount v i := by
    unfold varCount
    congr!
  rw [h2, inv_mul_cancel₀ (Nat.cast_ne_zero.2 h1), Real.rpow_one]

/-- The product of the weights of all cells in one slab. -/
theorem prod_cellWeight_space [Fintype Y] [DecidableEq P] [Fintype E] [Fintype P]
    (hvar : ∀ e, ∃ y, e ∈ var y) (hcon : ∀ p, ∃ y, p ∈ con y) {x : E → X → X → ℝ}
    (hx : ∀ e a b, 0 ≤ x e a b) {γ : P → ℝ} (hγ : ∀ p, 0 ≤ γ p) (r : ℕ) (s : ℕ → E → X) :
    ∏ y, cellWeight flat var con x γ r y s = ∏ j ∈ range r,
      ((∏ e, stepFactor x (s j) (s (j + 1)) e) *
        (√(∏ p, conFactor flat γ (s j) p) * √(∏ p, conFactor flat γ (s (j + 1)) p))) := by
  simp only [cellWeight]
  rw [prod_comm]
  refine prod_congr rfl fun j _ ↦ ?_
  have hg := conFactor_nonneg (flat := flat) hγ
  rw [prod_mul_distrib, prod_cells_rpow var hvar fun e ↦ stepFactor_nonneg hx _ _ e]
  congr 1
  rw [← Real.sqrt_mul (prod_nonneg fun p _ ↦ hg _ p), ← prod_mul_distrib]
  have h1 : ∀ p, 0 ≤ conFactor flat γ (s j) p * conFactor flat γ (s (j + 1)) p := fun p ↦
    mul_nonneg (hg _ p) (hg _ p)
  have h2 : ∀ (a : ℝ) (n : ℕ), 0 ≤ a → a ^ (2 * n : ℝ)⁻¹ = √a ^ (n : ℝ)⁻¹ := fun a n ha ↦ by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul ha, mul_inv]
    norm_num
  simp only [h2 _ _ (h1 _)]
  rw [prod_cells_rpow con hcon fun p ↦ Real.sqrt_nonneg _, Real.sqrt_prod]
  exact fun p _ ↦ h1 p

/-- **The weight of a cell is invariant under a reflection.** -/
theorem Reflection.cellWeight_act [Fintype Y] [DecidableEq P]
    (ρ : Reflection bd flat var con kinds) {x : E → X → X → ℝ}
    (hx : ∀ e a b, x (ρ.move e) (ρ.value (ρ.move e) a) (ρ.value (ρ.move e) b) = x e a b) {γ : P → ℝ}
    (hγ : ∀ p, γ (ρ.cons p) = γ p) (r : ℕ) (y : Y) (s : ℕ → E → X) :
    cellWeight flat var con x γ r (ρ.cell y) (fun j ↦ act ρ.move ρ.value (s j)) =
      cellWeight flat var con x γ r y s := by
  classical
  have hcell : Involutive ρ.cell := ρ.cell_cell
  have hvar : ∀ y e, ρ.move e ∈ var (ρ.cell y) ↔ e ∈ var y := fun y e ↦
    ⟨fun h ↦ by have := ρ.var_mem _ _ h; rwa [ρ.move_move, ρ.cell_cell] at this, ρ.var_mem y e⟩
  have hcon : ∀ y p, ρ.cons p ∈ con (ρ.cell y) ↔ p ∈ con y := fun y p ↦
    ⟨fun h ↦ by have := ρ.con_mem _ _ h; rwa [ρ.cons_cons, ρ.cell_cell] at this, ρ.con_mem y p⟩
  have h1 : ∀ e, varCount var (ρ.move e) = varCount var e := fun e ↦ by
    refine card_nbij' ρ.cell ρ.cell (fun y hy ↦ ?_) (fun y hy ↦ ?_) (fun y _ ↦ hcell y)
      fun y _ ↦ hcell y
    · refine mem_filter.2 ⟨mem_univ _, (hvar _ _).1 ?_⟩
      rw [hcell y]
      exact (mem_filter.1 hy).2
    · exact mem_filter.2 ⟨mem_univ _, (hvar _ _).2 (mem_filter.1 hy).2⟩
  have h2 : ∀ p, varCount con (ρ.cons p) = varCount con p := fun p ↦ by
    refine card_nbij' ρ.cell ρ.cell (fun y hy ↦ ?_) (fun y hy ↦ ?_) (fun y _ ↦ hcell y)
      fun y _ ↦ hcell y
    · refine mem_filter.2 ⟨mem_univ _, (hcon _ _).1 ?_⟩
      rw [hcell y]
      exact (mem_filter.1 hy).2
    · exact mem_filter.2 ⟨mem_univ _, (hcon _ _).2 (mem_filter.1 hy).2⟩
  have h3 : ∀ (U U' : E → X) e, stepFactor x (act ρ.move ρ.value U) (act ρ.move ρ.value U')
      (ρ.move e) = stepFactor x U U' e := fun U U' e ↦ by
    have h4 : act ρ.move ρ.value U' (ρ.move e) = act ρ.move ρ.value U (ρ.move e) ↔ U' e = U e := by
      simp only [act, ρ.move_move, (ρ.value_injective _).eq_iff]
    refine stepFactor_congr ?_ h4
    simp only [act, ρ.move_move, hx]
  have h4 : ∀ (U : E → X) p, conFactor flat γ (act ρ.move ρ.value U) (ρ.cons p) =
      conFactor flat γ U p := fun U p ↦ conFactor_congr (hγ p) (ρ.flat_act p U)
  refine prod_congr rfl fun j _ ↦ congrArg₂ (· * ·) ?_ ?_
  · refine (prod_bij' (fun e _ ↦ ρ.move e) (fun e _ ↦ ρ.move e) (fun e he ↦ (hvar y e).2 he)
      (fun e he ↦ ?_) (fun e _ ↦ ρ.move_move e) (fun e _ ↦ ρ.move_move e) fun e _ ↦ ?_).symm
    · rw [← hvar, ρ.move_move]
      exact he
    · rw [h1, h3]
  · refine (prod_bij' (fun p _ ↦ ρ.cons p) (fun p _ ↦ ρ.cons p) (fun p hp ↦ (hcon y p).2 hp)
      (fun p hp ↦ ?_) (fun p _ ↦ ρ.cons_cons p) (fun p _ ↦ ρ.cons_cons p) fun p _ ↦ ?_).symm
    · rw [← hcon, ρ.cons_cons]
      exact hp
    · rw [h2, h4, h4]

theorem cellWeight_reverse [Fintype Y] [DecidableEq P] {x : E → X → X → ℝ}
    (hx : ∀ e a b, x e a b = x e b a) (γ : P → ℝ) (r : ℕ) (y : Y) (s : ℕ → E → X) :
    cellWeight flat var con x γ r y (fun j ↦ s (r - j)) =
      cellWeight flat var con x γ r y s := by
  have h1 : ∀ U U' : E → X, ∀ e, stepFactor x U U' e = stepFactor x U' U e := fun U U' e ↦ by
    exact stepFactor_congr (hx _ _ _) eq_comm
  unfold cellWeight
  rw [← prod_range_reflect]
  refine prod_congr rfl fun j hj ↦ ?_
  have hj := mem_range.1 hj
  dsimp only
  rw [show r - (r - 1 - j) = j + 1 by omega, show r - (r - 1 - j + 1) = j by omega]
  simp only [h1 (s (j + 1)), mul_comm (conFactor flat γ (s (j + 1)) _)]

/-- The weight of a cell depends on its variables only. -/
theorem cellWeight_congr [Fintype Y] [DecidableEq P] (hcon : ∀ y, ∀ p ∈ con y, bd p ⊆ var y)
    (hflat : ∀ p g g', (∀ e ∈ bd p, g e = g' e) → flat p g → flat p g') (x : E → X → X → ℝ)
    (γ : P → ℝ) {r : ℕ} {y : Y} {s s' : ℕ → E → X} (h : ∀ e ∈ var y, ∀ j ≤ r, s j e = s' j e) :
    cellWeight flat var con x γ r y s = cellWeight flat var con x γ r y s' := by
  refine prod_congr rfl fun j hj ↦ ?_
  have hj := mem_range.1 hj
  have h1 : ∀ i ≤ r, ∀ p ∈ con y, conFactor flat γ (s i) p = conFactor flat γ (s' i) p :=
    fun i hi p hp ↦ by
      have h2 : flat p (s i) ↔ flat p (s' i) :=
        ⟨hflat p _ _ fun e he ↦ h e (hcon y p hp he) i hi,
          hflat p _ _ fun e he ↦ (h e (hcon y p hp he) i hi).symm⟩
      exact conFactor_congr rfl h2
  refine congrArg₂ (· * ·) (prod_congr rfl fun e he ↦ ?_) (prod_congr rfl fun p hp ↦ ?_)
  · rw [stepFactor_congr (V := s' j) (V' := s' (j + 1))
      (by rw [h e he j hj.le, h e he (j + 1) hj]) (by rw [h e he j hj.le, h e he (j + 1) hj])]
  · rw [h1 j hj.le p hp, h1 (j + 1) hj p hp]

theorem cellWeight_nonneg [Fintype Y] [DecidableEq P] {x : E → X → X → ℝ}
    (hx : ∀ e a b, 0 ≤ x e a b) {γ : P → ℝ} (hγ : ∀ p, 0 ≤ γ p) (r : ℕ) (y : Y) (s : ℕ → E → X) :
    0 ≤ cellWeight flat var con x γ r y s :=
  prod_nonneg fun _ _ ↦ mul_nonneg
    (prod_nonneg fun e _ ↦ Real.rpow_nonneg (stepFactor_nonneg hx _ _ e) _)
    (prod_nonneg fun p _ ↦ Real.rpow_nonneg
      (mul_nonneg (conFactor_nonneg hγ _ p) (conFactor_nonneg hγ _ p)) _)

end Single

/-! ### Cells on a torus -/

/-- The half lengths of the torus of the cells in the slabs: `m` in the direction of time. -/
def lengths {I : Type*} (ℓ m : ℕ) : Option I → ℕ
  | none => m
  | some _ => ℓ

instance {I : Type*} (ℓ m : ℕ) [NeZero ℓ] [NeZero m] (i : Option I) : NeZero (lengths ℓ m i) := by
  cases i
  exacts [inferInstanceAs (NeZero m), inferInstanceAs (NeZero ℓ)]

variable {I : Type*} [DecidableEq I] {ℓ m : ℕ} [NeZero ℓ] [NeZero m]

/-- A cell in space and a slab. -/
abbrev SpaceTime (I : Type*) (ℓ m : ℕ) : Type _ := (i : Option I) → ZMod (2 * lengths ℓ m i)

/-- The cell in space. -/
def space (b : SpaceTime I ℓ m) (i : I) : ZMod (2 * ℓ) := b (some i)

omit [NeZero ℓ] [NeZero m] in
theorem space_reflectAt_some (i : I) (c : ZMod (2 * ℓ)) (b : SpaceTime I ℓ m) :
    space (reflectAt (ℓ := lengths ℓ m) (some i) c b) =
      reflectAt (ℓ := fun _ : I ↦ ℓ) i c (space b) := funext fun j ↦ by
  change update b (some i) _ (some j) = update (space b) i _ j
  by_cases h : j = i
  · subst h
    rw [update_self, update_self]
    rfl
  · rw [update_of_ne h, update_of_ne fun h1 ↦ h (Option.some_injective _ h1)]
    rfl

omit [NeZero ℓ] [NeZero m] in
theorem space_reflectAt_none (c : ZMod (2 * lengths (I := I) ℓ m none)) (b : SpaceTime I ℓ m) :
    space (reflectAt (ℓ := lengths ℓ m) none c b) = space b := funext fun j ↦ by
  have h := update_of_ne (Option.some_ne_none j) (reflect c (b none)) b
  exact h

variable [DecidableEq E]

/-- **Cells on the torus `(ℤ/2ℓ)^I` with all reflections.** -/
structure System (I : Type*) [DecidableEq I] (ℓ : ℕ) [NeZero ℓ] (bd : P → Finset E)
    (flat : P → (E → X) → Prop) (var : (I → ZMod (2 * ℓ)) → Finset E)
    (con : (I → ZMod (2 * ℓ)) → Finset P) (kinds : (I → ZMod (2 * ℓ)) → Finset E → Prop)
    (x : E → X → X → ℝ) (γ : P → ℝ) where
  /-- The reflections. -/
  refl : I → ZMod (2 * ℓ) → Reflection bd flat var con kinds
  cell_eq : ∀ i c b, (refl i c).cell b = reflectAt (ℓ := fun _ ↦ ℓ) i c b
  /-- A variable that is seen from both sides of a plane is fixed, with its values. -/
  plane : ∀ i c b b' e, e ∈ var b → e ∈ var b' → IsRight c (b i) → ¬ IsRight c (b' i) →
    (refl i c).move e = e ∧ ∀ a, (refl i c).value e a = a
  rate_move : ∀ i c e a b, x ((refl i c).move e) ((refl i c).value ((refl i c).move e) a)
    ((refl i c).value ((refl i c).move e) b) = x e a b
  /-- The direction of time. -/
  rate_symm : ∀ e a b, x e a b = x e b a
  weight_cons : ∀ i c p, γ ((refl i c).cons p) = γ p
  rate_nonneg : ∀ e a b, 0 ≤ x e a b
  weight_nonneg : ∀ p, 0 ≤ γ p
  bd_subset : ∀ y, ∀ p ∈ con y, bd p ⊆ var y
  flat_congr : ∀ p g g', (∀ e ∈ bd p, g e = g' e) → flat p g → flat p g'
  exists_var : ∀ e, ∃ y, e ∈ var y
  exists_con : ∀ p, ∃ y, p ∈ con y

namespace System

variable {bd : P → Finset E} {flat : P → (E → X) → Prop} {var : (I → ZMod (2 * ℓ)) → Finset E}
  {con : (I → ZMod (2 * ℓ)) → Finset P} {kinds : (I → ZMod (2 * ℓ)) → Finset E → Prop}
  {x : E → X → X → ℝ} {γ : P → ℝ} (𝒮 : System I ℓ bd flat var con kinds x γ)

theorem cell_space (i : I) (c : ZMod (2 * lengths ℓ m (some i))) (b : SpaceTime I ℓ m) :
    (𝒮.refl i c).cell (space b) = space (reflectAt (ℓ := lengths ℓ m) (some i) c b) :=
  (𝒮.cell_eq i c (space b)).trans (space_reflectAt_some i c b).symm

/-- **The cells in the slabs as a geometry**, with `2 m` slabs. -/
def geometry (m : ℕ) [NeZero m] : SlabChessboard.Geometry (lengths (I := I) ℓ m) E X where
  t := none
  side b := var (space b)
  slot _ := false
  move
    | none, _ => id
    | some i, c => (𝒮.refl i c).move
  value
    | none, _ => fun _ a ↦ a
    | some i, c => (𝒮.refl i c).value
  side_time c b := congrArg var (space_reflectAt_none c b)
  move_move i c e hi := by
    cases i with
    | none => exact absurd rfl hi
    | some i => exact (𝒮.refl i c).move_move e
  value_value i c e y hi := by
    cases i with
    | none => exact absurd rfl hi
    | some i => exact (𝒮.refl i c).value_value e y
  slot_move _ _ _ _ := rfl
  side_move i c b e hi he := by
    cases i with
    | none => exact absurd rfl hi
    | some i =>
      have h1 := (𝒮.refl i c).var_mem _ e he
      exact 𝒮.cell_space i c b ▸ h1
  plane i c b b' e hi he he' h h' := by
    cases i with
    | none => exact absurd rfl hi
    | some i => exact 𝒮.plane i c _ _ e he he' h h'

theorem isInvariant_bad (r : ℕ) : (𝒮.geometry m).IsInvariant r
    fun b s ↦ IsBad bd flat var con kinds r (space b) s where
  congr b s s' h := propext
    ⟨isBad_of_eq 𝒮.bd_subset 𝒮.flat_congr h,
      isBad_of_eq 𝒮.bd_subset 𝒮.flat_congr fun e he j hj ↦ (h e he j hj).symm⟩
  time c b s := by
    have h1 : space (reflectAt (𝒮.geometry m).t c b) = space b := space_reflectAt_none c b
    rw [h1]
    refine propext ⟨isBad_reverse_of, fun h ↦ isBad_reverse_of ?_⟩
    refine isBad_of_eq 𝒮.bd_subset 𝒮.flat_congr (fun e _ j hj ↦ ?_) h
    change s j e = s (r - (r - j)) e
    rw [Nat.sub_sub_self hj]
  space i c b s hi := by
    cases i with
    | none => exact absurd rfl hi
    | some i =>
      have h1 := (𝒮.refl i c).isBad_act (r := r) (y := space b) (s := s)
      rw [𝒮.cell_space i c b] at h1
      exact propext h1

theorem isInvariant_weight [Fintype I] [DecidableEq P] (r : ℕ) : (𝒮.geometry m).IsInvariant r
    fun b s ↦ cellWeight flat var con x γ r (space b) s where
  congr b s s' h := cellWeight_congr 𝒮.bd_subset 𝒮.flat_congr x γ h
  time c b s := by
    have h1 : space (reflectAt (𝒮.geometry m).t c b) = space b := space_reflectAt_none c b
    rw [h1]
    exact cellWeight_reverse 𝒮.rate_symm γ r (space b) s
  space i c b s hi := by
    cases i with
    | none => exact absurd rfl hi
    | some i =>
      have h1 := (𝒮.refl i c).cellWeight_act (𝒮.rate_move i c) (𝒮.weight_cons i c) r (space b) s
      rw [𝒮.cell_space i c b] at h1
      exact h1

end System

end LGT.ReflectedCells

end
