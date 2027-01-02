/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CellChessboard
import LGTLean.Examples.MatterCells

/-!
# Reflection positivity for links and matter variables

The closed histories of the links and matter variables of `LGTLean/Examples/MatterCells.lean` on the
`L × L` torus, `L = 2 ℓ`. A cell has the factor `LGT.MatterCells.cellFactor`: every variable gives a
root of its factor to each of the plaquettes that contain it, two for a link and four for a vertex,
and every constraint at a time to each of the two steps, and to each of its plaquettes. For the
symbol `true` the cell has to be bad (`LGT.MatterCells.IsBad`).

`LGT.MatterCells.isReflective`: **these factors are reflection positive** in the sense of
`LGT.CellChessboard.IsReflective`, for every finite group `G`. The planes of the reflections in
space contain links and vertices; a link that is reversed gets the inverse value, and the matter
variables are carried along.

Without the matter variables, that is with the projections on gauge invariance at the vertices,
which change four links at once, this is not visible.
-/

open LGT.SquareTorus (plaquetteLinks)
open Finset Function ReflectionMaximum

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

noncomputable section

namespace LGT.MatterCells

open GroupElement HistoryCells CellChessboard

/-! ### Bad cells in a slab -/

section Cells

variable {G : Type*} [Group G] {L : ℕ}

/-- **The cell is bad** in the slab with the configurations `s 0, …, s r`: it is not good of any of
the three kinds. -/
def IsBad (r : ℕ) (p : ZMod L × ZMod L) (s : ℕ → Var L → G) : Prop :=
  ∀ O, Kind p O → ¬ LinkHistory.IsGoodCell bd Sat var con s p O 0 r

theorem Kind.subset {p : ZMod L × ZMod L} {O : Finset (Var L)} (h : Kind p O) : O ⊆ var p := by
  rcases h with rfl | rfl | rfl
  exacts [empty_subset _, subset_union_left, subset_rfl]

theorem sat_iff {c : Con L} {U U' : Var L → G} (h : ∀ x ∈ bd c, U x = U' x) :
    Sat c U ↔ Sat c U' := ⟨sat_congr c U U' h, sat_congr c U' U fun x hx ↦ (h x hx).symm⟩

theorem isGoodCell_congr {r : ℕ} {p : ZMod L × ZMod L} {O : Finset (Var L)} (hO : O ⊆ var p)
    {s s' : ℕ → Var L → G} (H : ∀ j ≤ r, ∀ x ∈ var p, s j x = s' j x) :
    LinkHistory.IsGoodCell bd Sat var con s p O 0 r ↔
      LinkHistory.IsGoodCell bd Sat var con s' p O 0 r := by
  refine and_congr (forall_congr' fun t ↦ forall_congr' fun _ ↦ forall_congr' fun ht ↦
    and_congr (forall₂_congr fun e he ↦ ?_) (forall₂_congr fun c hc ↦ ?_))
      (forall₂_congr fun e he ↦ forall_congr' fun _ ↦ ?_)
  · rw [H t ht e (hO he), H 0 (Nat.zero_le r) e (hO he)]
  · rw [sat_iff fun x hx ↦ H t ht x (bd_subset_var p c hc hx)]
  · rw [H r le_rfl e he, H 0 (Nat.zero_le r) e he]

theorem isBad_congr {r : ℕ} {p : ZMod L × ZMod L} {s s' : ℕ → Var L → G}
    (H : ∀ j ≤ r, ∀ x ∈ var p, s j x = s' j x) : IsBad r p s ↔ IsBad r p s' :=
  forall_congr' fun _ ↦ forall_congr' fun hO ↦ not_congr (isGoodCell_congr hO.subset H)

theorem isGoodCell_reverse {r : ℕ} {p : ZMod L × ZMod L} {O : Finset (Var L)}
    {s : ℕ → Var L → G} (h : LinkHistory.IsGoodCell bd Sat var con s p O 0 r) :
    LinkHistory.IsGoodCell bd Sat var con (fun j ↦ s (r - j)) p O 0 r := by
  refine ⟨fun t _ ht ↦ ⟨fun e he ↦ ?_, (h.1 (r - t) (Nat.zero_le _) (Nat.sub_le _ _)).2⟩,
    fun e he heO ↦ ?_⟩
  · dsimp only
    rw [(h.1 (r - t) (Nat.zero_le _) (Nat.sub_le _ _)).1 e he,
      (h.1 (r - 0) (Nat.zero_le _) (Nat.sub_le _ _)).1 e he]
  · dsimp only
    rw [Nat.sub_self, Nat.sub_zero]
    exact (h.2 e he heO).symm

theorem isBad_reverse (r : ℕ) (p : ZMod L × ZMod L) (s : ℕ → Var L → G) :
    IsBad r p (fun j ↦ s (r - j)) ↔ IsBad r p s := by
  refine forall_congr' fun O ↦ forall_congr' fun hO ↦ not_congr ⟨fun h ↦ ?_, isGoodCell_reverse⟩
  refine (isGoodCell_congr hO.subset fun j hj x _ ↦ ?_).1 (isGoodCell_reverse h)
  rw [Nat.sub_sub_self hj]

/-! ### The factor of a cell -/

variable [DecidableEq G]

open scoped Classical in
/-- The factor of the constraints of a plaquette at a time, for one step: `b` if it is flat and `n`
for each aligned link. -/
def timeFactor (b n : ℝ) (p : ZMod L × ZMod L) (U : Var L → G) : ℝ :=
  (if Flat p (fun e ↦ U (.inl e)) then b else 1) *
    ∏ e ∈ plaquetteLinks p, if Aligned e U then n else 1

/-- The factor of one step in time at a plaquette, with the rates `x` of the links and `y` of the
vertices. -/
def stepFactor (x y b n : ℝ) (p : ZMod L × ZMod L) (U U' : Var L → G) : ℝ :=
  (∏ e ∈ plaquetteLinks p, √(x + if U' (.inl e) = U (.inl e) then 1 else 0)) *
    (∏ v ∈ corners p, √√(y + if U' (.inr v) = U (.inr v) then 1 else 0)) *
      (timeFactor b n p U * timeFactor b n p U')

theorem timeFactor_nonneg {b n : ℝ} (hb : 0 ≤ b) (hn : 0 ≤ n) (p : ZMod L × ZMod L)
    (U : Var L → G) : 0 ≤ timeFactor b n p U := by
  refine mul_nonneg ?_ (prod_nonneg fun e _ ↦ ?_) <;> split_ifs <;> positivity

theorem stepFactor_nonneg {b n : ℝ} (hb : 0 ≤ b) (hn : 0 ≤ n) (x y : ℝ) (p : ZMod L × ZMod L)
    (U U' : Var L → G) : 0 ≤ stepFactor x y b n p U U' :=
  mul_nonneg (mul_nonneg (prod_nonneg fun _ _ ↦ Real.sqrt_nonneg _)
    (prod_nonneg fun _ _ ↦ Real.sqrt_nonneg _))
      (mul_nonneg (timeFactor_nonneg hb hn _ _) (timeFactor_nonneg hb hn _ _))

theorem stepFactor_comm (x y b n : ℝ) (p : ZMod L × ZMod L) (U U' : Var L → G) :
    stepFactor x y b n p U' U = stepFactor x y b n p U U' := by
  unfold stepFactor
  rw [mul_comm (timeFactor b n p U')]
  refine congrArg₂ (· * ·) (congrArg₂ (· * ·) (prod_congr rfl fun e _ ↦ ?_)
    (prod_congr rfl fun v _ ↦ ?_)) rfl
  · simp only [@eq_comm G (U (.inl e))]
  · simp only [@eq_comm G (U (.inr v))]

theorem timeFactor_congr (b n : ℝ) {p : ZMod L × ZMod L} {U U' : Var L → G}
    (h : ∀ x ∈ var p, U x = U' x) : timeFactor b n p U = timeFactor b n p U' := by
  classical
  have h1 : Flat p (fun e ↦ U (.inl e)) ↔ Flat p (fun e ↦ U' (.inl e)) :=
    flat_congr fun e he ↦ h _ (inl_mem_var.2 he)
  have h2 : ∀ e ∈ plaquetteLinks p, Aligned e U ↔ Aligned e U' := fun e he ↦
    sat_iff (c := .inr e) fun x hx ↦ h x (bd_subset_var p _ (by simp [con, he]) hx)
  unfold timeFactor
  simp only [h1]
  congr 1
  exact prod_congr rfl fun e he ↦ by simp only [h2 e he]

open scoped Classical in
/-- **The factor of a cell.** For the symbol `true` the cell has to be bad. -/
def cellFactor (r : ℕ) (x y b n : ℝ) (p : ZMod L × ZMod L) (v : Bool) (s : ℕ → Var L → G) : ℝ :=
  (if v = true → IsBad r p s then 1 else 0) *
    ∏ j ∈ range r, stepFactor x y b n p (s j) (s (j + 1))

theorem cellFactor_congr (r : ℕ) (x y b n : ℝ) (p : ZMod L × ZMod L) (v : Bool)
    (s s' : ℕ → Var L → G) (h : ∀ j ≤ r, ∀ x ∈ var p, s j x = s' j x) :
    cellFactor r x y b n p v s = cellFactor r x y b n p v s' := by
  classical
  unfold cellFactor
  simp only [isBad_congr h]
  congr 1
  refine prod_congr rfl fun j hj ↦ ?_
  have hj' := mem_range.1 hj
  unfold stepFactor
  rw [timeFactor_congr b n (h j hj'.le), timeFactor_congr b n (h (j + 1) hj')]
  congr 2
  · exact prod_congr rfl fun e he ↦ by
      rw [h j hj'.le _ (inl_mem_var.2 he), h (j + 1) hj' _ (inl_mem_var.2 he)]
  · exact prod_congr rfl fun u hu ↦ by
      rw [h j hj'.le _ (inr_mem_var.2 hu), h (j + 1) hj' _ (inr_mem_var.2 hu)]

theorem cellFactor_reverse (r : ℕ) (x y b n : ℝ) (p : ZMod L × ZMod L) (v : Bool)
    (s : ℕ → Var L → G) :
    cellFactor r x y b n p v (fun j ↦ s (r - j)) = cellFactor r x y b n p v s := by
  classical
  unfold cellFactor
  congr 1
  · simp only [isBad_reverse r p s]
  · rw [← prod_range_reflect]
    refine prod_congr rfl fun j hj ↦ ?_
    have hj' := mem_range.1 hj
    rw [stepFactor_comm]
    dsimp only
    rw [show r - (r - 1 - j + 1) = j by omega, show r - (r - 1 - j) = j + 1 by omega]

/-! ### Reflections in space -/

/-- A reflection of the lattice: `θ` on the links, `κ` on the vertices, `ρ` on the plaquettes, and
`τ` inverts the values of the links that are reversed. -/
structure IsLatticeReflection (θ : (ZMod L × ZMod L) × Bool → (ZMod L × ZMod L) × Bool)
    (κ ρ : ZMod L × ZMod L → ZMod L × ZMod L) (τ : (ZMod L × ZMod L) × Bool → G → G) : Prop where
  space : IsSpaceReflection θ ρ τ
  vertex : ∀ v, κ (κ v) = v
  corner : ∀ p v, v ∈ corners p → κ v ∈ corners (ρ p)
  aligned : ∀ e (U : Var L → G),
    τ (θ e) (U (.inl (θ (θ e)))) * U (.inr (κ (target (θ e)))) = U (.inr (κ (θ e).1)) ↔ Aligned e U
  ends : ∀ e, (κ (θ e).1 = e.1 ∧ κ (target (θ e)) = target e) ∨
    (κ (θ e).1 = target e ∧ κ (target (θ e)) = e.1)

variable {θ : (ZMod L × ZMod L) × Bool → (ZMod L × ZMod L) × Bool}
  {κ ρ : ZMod L × ZMod L → ZMod L × ZMod L} {τ : (ZMod L × ZMod L) × Bool → G → G}

/-- The reflection of the variables. -/
def varMap (θ : (ZMod L × ZMod L) × Bool → (ZMod L × ZMod L) × Bool)
    (κ : ZMod L × ZMod L → ZMod L × ZMod L) : Var L → Var L := Sum.map θ κ

/-- The reflection of the constraints. -/
def conMap (θ : (ZMod L × ZMod L) × Bool → (ZMod L × ZMod L) × Bool)
    (ρ : ZMod L × ZMod L → ZMod L × ZMod L) : Con L → Con L := Sum.map ρ θ

/-- The reflection of the values. -/
def valMap (τ : (ZMod L × ZMod L) × Bool → G → G) : Var L → G → G := Sum.elim τ fun _ a ↦ a

/-- The reflected configuration. -/
def refl (θ : (ZMod L × ZMod L) × Bool → (ZMod L × ZMod L) × Bool)
    (κ : ZMod L × ZMod L → ZMod L × ZMod L) (τ : (ZMod L × ZMod L) × Bool → G → G)
    (U : Var L → G) (x : Var L) : G := valMap τ x (U (varMap θ κ x))

section Reflect

variable (H : IsLatticeReflection θ κ ρ τ)
include H

theorem varMap_varMap (x : Var L) : varMap θ κ (varMap θ κ x) = x := by
  rcases x with e | v
  · exact congrArg Sum.inl (H.space.link e)
  · exact congrArg Sum.inr (H.vertex v)

theorem conMap_conMap (c : Con L) : conMap θ ρ (conMap θ ρ c) = c := by
  rcases c with p | e
  · exact congrArg Sum.inl (H.space.plaq p)
  · exact congrArg Sum.inr (H.space.link e)

theorem varMap_mem_links {p : ZMod L × ZMod L} {x : Var L} (hx : x ∈ links p) :
    varMap θ κ x ∈ links (ρ p) := by
  rcases x with e | v
  · exact inl_mem_links.2 (H.space.side p e (inl_mem_links.1 hx))
  · exact absurd hx inr_notMem_links

theorem varMap_mem_var {p : ZMod L × ZMod L} {x : Var L} (hx : x ∈ var p) :
    varMap θ κ x ∈ var (ρ p) := by
  rcases x with e | v
  · exact inl_mem_var.2 (H.space.side p e (inl_mem_var.1 hx))
  · exact inr_mem_var.2 (H.corner p v (inr_mem_var.1 hx))

theorem conMap_mem {p : ZMod L × ZMod L} {c : Con L} (hc : c ∈ con p) :
    conMap θ ρ c ∈ con (ρ p) := by
  rcases c with p' | e
  · have : p' = p := by simpa [con] using hc
    subst this
    exact mem_insert_self _ _
  · have : e ∈ plaquetteLinks p := by simpa [con] using hc
    exact mem_insert_of_mem (mem_map.2 ⟨θ e, H.space.side p e this, rfl⟩)

theorem varMap_mem_bd {c : Con L} {x : Var L} (hx : x ∈ bd c) :
    varMap θ κ x ∈ bd (conMap θ ρ c) := by
  rcases c with p | e
  · exact varMap_mem_links H hx
  · have h1 := H.ends (θ e)
    rw [H.space.link] at h1
    change varMap θ κ x ∈ ({.inl (θ e), .inr (θ e).1, .inr (target (θ e))} : Finset (Var L))
    simp only [bd, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · simp [varMap]
    · rcases h1 with ⟨h1, -⟩ | ⟨h1, -⟩ <;> simp [varMap, h1]
    · rcases h1 with ⟨-, h1⟩ | ⟨-, h1⟩ <;> simp [varMap, h1]

theorem flat_refl (p : ZMod L × ZMod L) (U : Var L → G) :
    Flat (ρ p) (fun e ↦ refl θ κ τ U (.inl e)) ↔ Flat p (fun e ↦ U (.inl e)) :=
  H.space.flat p fun e ↦ U (.inl e)

theorem aligned_refl (e : (ZMod L × ZMod L) × Bool) (U : Var L → G) :
    Aligned (θ e) (refl θ κ τ U) ↔ Aligned e U := H.aligned e U

theorem sat_refl (c : Con L) (U : Var L → G) : Sat (conMap θ ρ c) (refl θ κ τ U) ↔ Sat c U := by
  rcases c with p | e
  · exact flat_refl H p U
  · exact aligned_refl H e U

theorem valMap_injective (x : Var L) : Injective (valMap τ x) := by
  rcases x with e | v
  · exact H.space.inj e
  · exact injective_id

/-- The reflection of a good cell. -/
theorem isGoodCell_refl {r : ℕ} {p : ZMod L × ZMod L} {O O' : Finset (Var L)}
    (hO : ∀ x, x ∈ O' ↔ varMap θ κ x ∈ O) {s : ℕ → Var L → G}
    (h : LinkHistory.IsGoodCell bd Sat var con s p O 0 r) :
    LinkHistory.IsGoodCell bd Sat var con (fun j ↦ refl θ κ τ (s j)) (ρ p) O' 0 r := by
  refine ⟨fun t h0 ht ↦ ⟨fun x hx ↦ ?_, fun c hc ↦ ?_⟩, fun x hx hxO h1 ↦ ?_⟩
  · exact congrArg (valMap τ x) ((h.1 t h0 ht).1 _ ((hO x).1 hx))
  · have h2 := conMap_mem H hc
    rw [H.space.plaq] at h2
    have h3 := sat_refl H (conMap θ ρ c) (s t)
    rw [conMap_conMap H] at h3
    rw [h3, (h.1 t h0 ht).2 _ h2]
    constructor
    · exact fun h4 x hx ↦ (hO x).2 (h4 (varMap_mem_bd H hx))
    · intro h4 x hx
      have h5 := varMap_mem_bd H hx
      rw [conMap_conMap H] at h5
      have h6 := (hO _).1 (h4 h5)
      rwa [varMap_varMap H] at h6
  · have h2 := varMap_mem_var H hx
    rw [H.space.plaq] at h2
    exact h.2 _ h2 (fun h3 ↦ hxO ((hO x).2 h3)) (valMap_injective H x h1)

theorem isBad_refl_of {r : ℕ} {p : ZMod L × ZMod L} {s : ℕ → Var L → G}
    (h : IsBad r (ρ p) fun j ↦ refl θ κ τ (s j)) : IsBad r p s := by
  have hl : ∀ x, x ∈ links (ρ p) ↔ varMap θ κ x ∈ links p := fun x ↦
    ⟨fun hx ↦ by have := varMap_mem_links H hx; rwa [H.space.plaq] at this,
      fun hx ↦ by have := varMap_mem_links H hx; rwa [varMap_varMap H] at this⟩
  have hv : ∀ x, x ∈ var (ρ p) ↔ varMap θ κ x ∈ var p := fun x ↦
    ⟨fun hx ↦ by have := varMap_mem_var H hx; rwa [H.space.plaq] at this,
      fun hx ↦ by have := varMap_mem_var H hx; rwa [varMap_varMap H] at this⟩
  rintro O (rfl | rfl | rfl) hg
  · exact h ∅ (.inl rfl) (isGoodCell_refl H (by simp) hg)
  · exact h (links (ρ p)) (.inr (.inl rfl)) (isGoodCell_refl H hl hg)
  · exact h (var (ρ p)) (.inr (.inr rfl)) (isGoodCell_refl H hv hg)

omit [DecidableEq G] in
theorem valMap_valMap (hτ : ∀ e a, τ e (τ e a) = a) (x : Var L) (a : G) :
    valMap τ x (valMap τ (varMap θ κ x) a) = a := by
  rcases x with e | v
  · change τ e (τ (θ e) a) = a
    rw [H.space.type, hτ]
  · rfl

theorem isBad_refl (hτ : ∀ e a, τ e (τ e a) = a) {r : ℕ} {p : ZMod L × ZMod L}
    {s : ℕ → Var L → G} : IsBad r (ρ p) (fun j ↦ refl θ κ τ (s j)) ↔ IsBad r p s := by
  refine ⟨isBad_refl_of H, fun h ↦ isBad_refl_of H ?_⟩
  have h1 : (fun j ↦ refl θ κ τ (refl θ κ τ (s j))) = s := by
    funext j x
    simp only [refl]
    rw [valMap_valMap H hτ, varMap_varMap H]
  rw [h1, H.space.plaq]
  exact h

/-- **The factor of a cell is invariant under the reflections in space.** -/
theorem cellFactor_refl (hτ : ∀ e a, τ e (τ e a) = a) (r : ℕ) (x y b n : ℝ)
    (p : ZMod L × ZMod L) (v : Bool) (s : ℕ → Var L → G) :
    cellFactor r x y b n (ρ p) v (fun j ↦ refl θ κ τ (s j)) = cellFactor r x y b n p v s := by
  classical
  have hside : ∀ e, e ∈ plaquetteLinks (ρ p) → θ e ∈ plaquetteLinks p := fun e he ↦ by
    have := H.space.side _ _ he
    rwa [H.space.plaq] at this
  have hcorn : ∀ u, u ∈ corners (ρ p) → κ u ∈ corners p := fun u hu ↦ by
    have := H.corner _ _ hu
    rwa [H.space.plaq] at this
  have h1 : ∀ U : Var L → G, timeFactor b n (ρ p) (refl θ κ τ U) = timeFactor b n p U := fun U ↦ by
    unfold timeFactor
    simp only [flat_refl H]
    congr 1
    refine prod_bij' (fun e _ ↦ θ e) (fun e _ ↦ θ e) hside (H.space.side p)
      (fun e _ ↦ H.space.link e) (fun e _ ↦ H.space.link e) fun e _ ↦ ?_
    have h2 := aligned_refl H (θ e) U
    rw [H.space.link] at h2
    simp only [h2]
  have h2 : ∀ U U' : Var L → G, stepFactor x y b n (ρ p) (refl θ κ τ U) (refl θ κ τ U') =
      stepFactor x y b n p U U' := fun U U' ↦ by
    unfold stepFactor
    rw [h1, h1]
    congr 2
    · refine prod_bij' (fun e _ ↦ θ e) (fun e _ ↦ θ e) hside (H.space.side p)
        (fun e _ ↦ H.space.link e) (fun e _ ↦ H.space.link e) fun e _ ↦ ?_
      have h3 : refl θ κ τ U' (.inl e) = refl θ κ τ U (.inl e) ↔
          U' (.inl (θ e)) = U (.inl (θ e)) := (H.space.inj e).eq_iff
      simp only [h3]
    · exact prod_bij' (fun u _ ↦ κ u) (fun u _ ↦ κ u) hcorn (H.corner p)
        (fun u _ ↦ H.vertex u) (fun u _ ↦ H.vertex u) fun u _ ↦ rfl
  unfold cellFactor
  simp only [isBad_refl H hτ, h2]

end Reflect

/-- The reflection of the vertices in the first direction. -/
def vertexX (c : ZMod L) (v : ZMod L × ZMod L) : ZMod L × ZMod L := (2 * (c + 1) - v.1, v.2)

/-- The reflection of the vertices in the second direction. -/
def vertexY (c : ZMod L) (v : ZMod L × ZMod L) : ZMod L × ZMod L := (v.1, 2 * (c + 1) - v.2)

theorem isLatticeReflection_x (c : ZMod L) : IsLatticeReflection (G := G) (linkX c) (vertexX c)
    (fun p ↦ (2 * c + 1 - p.1, p.2)) fun e a ↦ if e.2 then a else a⁻¹ where
  space := isSpaceReflection_x c
  vertex v := by simp [vertexX]
  corner p v hv := by
    have e1 : ∀ m : ZMod L, 2 * (c + 1) - m = 2 * c + 1 - m + 1 := fun m ↦ by ring
    have e2 : ∀ m : ZMod L, 2 * (c + 1) - (m + 1) = 2 * c + 1 - m := fun m ↦ by ring
    rw [mem_corners] at hv ⊢
    rcases hv with rfl | rfl | rfl | rfl
    · right; left; simp [vertexX, e1]
    · left; simp [vertexX, e2]
    · right; right; right; simp [vertexX, e2]
    · right; right; left; simp [vertexX, e1]
  aligned e U := by
    have e2 : ∀ m : ZMod L, 2 * (c + 1) - (2 * c + 1 - m + 1) = m := fun m ↦ by ring
    have e3 : ∀ m : ZMod L, 2 * (c + 1) - (2 * c + 1 - m) = m + 1 := fun m ↦ by ring
    obtain ⟨⟨m, k⟩, _ | _⟩ := e
    · simp only [linkX, Bool.false_eq_true, ite_false, sub_sub_cancel, target, vertexX, e2, e3,
        Aligned]
      rw [inv_mul_eq_iff_eq_mul]
      exact eq_comm
    · simp only [linkX, ite_true, sub_sub_cancel, target, vertexX, Aligned]
  ends e := by
    have e2 : ∀ m : ZMod L, 2 * (c + 1) - (2 * c + 1 - m + 1) = m := fun m ↦ by ring
    have e3 : ∀ m : ZMod L, 2 * (c + 1) - (2 * c + 1 - m) = m + 1 := fun m ↦ by ring
    obtain ⟨⟨m, k⟩, _ | _⟩ := e
    · right; simp [linkX, target, vertexX, e2, e3]
    · left; simp [linkX, target, vertexX]

theorem isLatticeReflection_y (c : ZMod L) : IsLatticeReflection (G := G) (linkY c) (vertexY c)
    (fun p ↦ (p.1, 2 * c + 1 - p.2)) fun e a ↦ if e.2 then a⁻¹ else a where
  space := isSpaceReflection_y c
  vertex v := by simp [vertexY]
  corner p v hv := by
    have e1 : ∀ m : ZMod L, 2 * (c + 1) - m = 2 * c + 1 - m + 1 := fun m ↦ by ring
    have e2 : ∀ m : ZMod L, 2 * (c + 1) - (m + 1) = 2 * c + 1 - m := fun m ↦ by ring
    rw [mem_corners] at hv ⊢
    rcases hv with rfl | rfl | rfl | rfl
    · right; right; right; simp [vertexY, e1]
    · right; right; left; simp [vertexY, e1]
    · right; left; simp [vertexY, e2]
    · left; simp [vertexY, e2]
  aligned e U := by
    have e2 : ∀ m : ZMod L, 2 * (c + 1) - (2 * c + 1 - m + 1) = m := fun m ↦ by ring
    have e3 : ∀ m : ZMod L, 2 * (c + 1) - (2 * c + 1 - m) = m + 1 := fun m ↦ by ring
    obtain ⟨⟨m, k⟩, _ | _⟩ := e
    · simp only [linkY, Bool.false_eq_true, ite_false, sub_sub_cancel, target, vertexY, Aligned]
    · simp only [linkY, ite_true, sub_sub_cancel, target, vertexY, e2, e3, Aligned]
      rw [inv_mul_eq_iff_eq_mul]
      exact eq_comm
  ends e := by
    have e2 : ∀ m : ZMod L, 2 * (c + 1) - (2 * c + 1 - m + 1) = m := fun m ↦ by ring
    have e3 : ∀ m : ZMod L, 2 * (c + 1) - (2 * c + 1 - m) = m + 1 := fun m ↦ by ring
    obtain ⟨⟨m, k⟩, _ | _⟩ := e
    · left; simp [linkY, target, vertexY]
    · right; simp [linkY, target, vertexY, e2, e3]

end Cells

/-! ### Reflection positivity -/

section Positivity

variable {G : Type*} [Group G] [DecidableEq G] {ℓ : ℕ} [NeZero ℓ]

/-- A coordinate that belongs to cells on both sides is fixed. -/
theorem fixed_of_sides {c a a' : ZMod (2 * ℓ)} (ha : IsRight c a) (ha' : ¬ IsRight c a')
    (m : ZMod (2 * ℓ)) (h1 : m = a ∨ m = a + 1) (h2 : m = a' ∨ m = a' + 1) :
    2 * (c + 1) - m = m := two_mul_eq_of_straddle fun h ↦ by
  rcases h1 with rfl | rfl <;> rcases h2 with h2 | h2
  · exact ha' (h2 ▸ ha)
  · rw [h2, add_sub_cancel_right] at h
    exact ha' (h.1 (h2 ▸ ha))
  · rw [add_sub_cancel_right] at h
    exact ha' (h2 ▸ h.2 ha)
  · exact ha' (add_right_cancel h2 ▸ ha)

/-- **Factors that are invariant under the reflections of the lattice are reflection positive.** -/
theorem isReflective_of {r : ℕ}
    {F : ZMod (2 * ℓ) × ZMod (2 * ℓ) → Bool → (ℕ → Var (2 * ℓ) → G) → ℝ}
    (h0 : ∀ p v s, 0 ≤ F p v s)
    (hcongr : ∀ p v s s', (∀ j ≤ r, ∀ e ∈ var p, s j e = s' j e) → F p v s = F p v s')
    (hrev : ∀ p v s, F p v (fun j ↦ s (r - j)) = F p v s)
    (hF : ∀ {θ κ ρ τ}, IsLatticeReflection (G := G) θ κ ρ τ → (∀ e a, τ e (τ e a) = a) →
      ∀ p v s, F (ρ p) v (fun j ↦ refl θ κ τ (s j)) = F p v s) :
    IsReflective (ℓ := ℓ) (X := G) r var F where
  nonneg := h0
  congr := hcongr
  reverse := hrev
  first c := by
    have hτ : ∀ (e : (ZMod (2 * ℓ) × ZMod (2 * ℓ)) × Bool) (a : G),
        (fun a : G ↦ if e.2 then a else a⁻¹) ((fun a : G ↦ if e.2 then a else a⁻¹) a) = a :=
      fun e a ↦ by dsimp only; split_ifs <;> simp
    have H := isLatticeReflection_x (G := G) c
    refine ⟨varMap (linkX c) (vertexX c), valMap fun e a ↦ if e.2 then a else a⁻¹,
      varMap_varMap H, valMap_valMap H hτ, fun p x hx ↦ varMap_mem_var H hx,
      fun p v s ↦ hF H hτ p v s, ?_⟩
    rintro x ⟨p₁, p₂⟩ ⟨p₁', p₂'⟩ hx hx' hp hp'
    rcases x with ⟨⟨m, k⟩, _ | _⟩ | ⟨m, k⟩
    · rw [inl_mem_var, mem_sideSet] at hx hx'
      simp only [Prod.mk.injEq, and_true, and_false, or_false, false_or,
        Bool.false_eq_true] at hx hx'
      exfalso
      refine hp' ?_
      have h1 : m = p₁ := by rcases hx with h | h <;> exact h.1
      have h2 : m = p₁' := by rcases hx' with h | h <;> exact h.1
      rwa [← h2, h1]
    · rw [inl_mem_var, mem_sideSet] at hx hx'
      simp only [Prod.mk.injEq, and_true, and_false, false_or, reduceCtorEq] at hx hx'
      have h1 := fixed_of_sides hp hp' m (hx.symm.imp And.left And.left)
        (hx'.symm.imp And.left And.left)
      exact ⟨by simp only [varMap, Sum.map_inl, linkX, ite_true, h1], fun a ↦ rfl⟩
    · rw [inr_mem_var, mem_corners] at hx hx'
      have h0 : ∀ p : ZMod (2 * ℓ) × ZMod (2 * ℓ), ((m, k) = p ∨ (m, k) = (p.1 + 1, p.2) ∨
          (m, k) = (p.1 + 1, p.2 + 1) ∨ (m, k) = (p.1, p.2 + 1)) → m = p.1 ∨ m = p.1 + 1 := by
        rintro p (h | h | h | h)
        exacts [.inl (congrArg Prod.fst h), .inr (congrArg Prod.fst h),
          .inr (congrArg Prod.fst h), .inl (congrArg Prod.fst h)]
      have h1 := fixed_of_sides hp hp' m (h0 _ hx) (h0 _ hx')
      exact ⟨by simp only [varMap, Sum.map_inr, vertexX, h1], fun a ↦ rfl⟩
  second c := by
    have hτ : ∀ (e : (ZMod (2 * ℓ) × ZMod (2 * ℓ)) × Bool) (a : G),
        (fun a : G ↦ if e.2 then a⁻¹ else a) ((fun a : G ↦ if e.2 then a⁻¹ else a) a) = a :=
      fun e a ↦ by dsimp only; split_ifs <;> simp
    have H := isLatticeReflection_y (G := G) c
    refine ⟨varMap (linkY c) (vertexY c), valMap fun e a ↦ if e.2 then a⁻¹ else a,
      varMap_varMap H, valMap_valMap H hτ, fun p x hx ↦ varMap_mem_var H hx,
      fun p v s ↦ hF H hτ p v s, ?_⟩
    rintro x ⟨p₁, p₂⟩ ⟨p₁', p₂'⟩ hx hx' hp hp'
    rcases x with ⟨⟨m, k⟩, _ | _⟩ | ⟨m, k⟩
    · rw [inl_mem_var, mem_sideSet] at hx hx'
      simp only [Prod.mk.injEq, and_true, and_false, or_false, false_or,
        Bool.false_eq_true] at hx hx'
      have h1 := fixed_of_sides hp hp' k (hx.imp And.right And.right)
        (hx'.imp And.right And.right)
      exact ⟨by simp only [varMap, Sum.map_inl, linkY, Bool.false_eq_true, ite_false, h1],
        fun a ↦ rfl⟩
    · rw [inl_mem_var, mem_sideSet] at hx hx'
      simp only [Prod.mk.injEq, and_true, and_false, false_or, reduceCtorEq] at hx hx'
      exfalso
      refine hp' ?_
      have h1 : k = p₂ := by rcases hx with h | h <;> exact h.2
      have h2 : k = p₂' := by rcases hx' with h | h <;> exact h.2
      rwa [← h2, h1]
    · rw [inr_mem_var, mem_corners] at hx hx'
      have h0 : ∀ p : ZMod (2 * ℓ) × ZMod (2 * ℓ), ((m, k) = p ∨ (m, k) = (p.1 + 1, p.2) ∨
          (m, k) = (p.1 + 1, p.2 + 1) ∨ (m, k) = (p.1, p.2 + 1)) → k = p.2 ∨ k = p.2 + 1 := by
        rintro p (h | h | h | h)
        exacts [.inl (congrArg Prod.snd h), .inl (congrArg Prod.snd h),
          .inr (congrArg Prod.snd h), .inr (congrArg Prod.snd h)]
      have h1 := fixed_of_sides hp hp' k (h0 _ hx) (h0 _ hx')
      exact ⟨by simp only [varMap, Sum.map_inr, vertexY, h1], fun a ↦ rfl⟩

/-- **The factors of the cells are reflection positive.** -/
theorem isReflective (r : ℕ) (x y : ℝ) {b n : ℝ} (hb : 0 ≤ b) (hn : 0 ≤ n) :
    IsReflective (ℓ := ℓ) (X := G) r var (cellFactor (G := G) r x y b n) :=
  isReflective_of (fun p v s ↦ mul_nonneg (by split_ifs <;> norm_num)
    (prod_nonneg fun j _ ↦ stepFactor_nonneg hb hn x y _ _ _)) (cellFactor_congr r x y b n)
      (cellFactor_reverse r x y b n) fun H hτ ↦ cellFactor_refl H hτ r x y b n

end Positivity

end LGT.MatterCells

end
