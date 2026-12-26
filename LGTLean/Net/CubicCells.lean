/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.BoxMeans
import Mathlib.Data.ZMod.Basic

/-!
# Links and plaquettes of a box and of a torus in three dimensions

Directions are elements of `Fin 3`. A link `(x, i)` joins `x` and `x + e_i`. A plaquette is given by
a corner `x` and its *normal* direction `k`; it spans the directions `k + 1` and `k + 2` and has the
links `(x, k+1)`, `(x + e_{k+1}, k+2)`, `(x + e_{k+2}, k+1)`, `(x, k+2)`. So the plaquette `(x, k)`
is between the cubes with the corners `x - e_k` and `x`.

* `LGT.CubicCells.BoxVertex n`, `BoxLink n`, `BoxPlaq n` — the cells of the closed box
  `[0, n_0] × [0, n_1] × [0, n_2]`, `LGT.CubicCells.boxSet` the sets of links of its plaquettes and
  single links.
* `LGT.CubicCells.TorusVertex N`, `LGT.CubicCells.torusSet` — the same for the torus with the
  sides `N`.
* `LGT.CubicCells.isBox` — a box with `n_j + 1 ≤ N_j` is contained in the torus, at any place.
* `LGT.CubicCells.torus_mean_mem_Icc` — the mean of a link in the torus is between the means in
  the box with free links and with the links of the boundary fixed.

This file mentions no gauge theory; it belongs in QICLean.
-/

open Finset LGT.Ising LGT.SpinClusters

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.CubicCells

/-! ### The box -/

/-- The vertices of the box. -/
abbrev BoxVertex (n : Fin 3 → ℕ) := (j : Fin 3) → Fin (n j + 1)

/-- The links of the closed box. -/
abbrev BoxLink (n : Fin 3 → ℕ) := {l : BoxVertex n × Fin 3 // (l.1 l.2 : ℕ) < n l.2}

/-- The plaquettes of the closed box. -/
abbrev BoxPlaq (n : Fin 3 → ℕ) := {p : BoxVertex n × Fin 3 //
  (p.1 (p.2 + 1) : ℕ) < n (p.2 + 1) ∧ (p.1 (p.2 + 2) : ℕ) < n (p.2 + 2)}

variable {n : Fin 3 → ℕ}

/-- The neighbour `x + e_i`. -/
def boxShift (x : BoxVertex n) (i : Fin 3) (h : (x i : ℕ) < n i) : BoxVertex n :=
  Function.update x i ⟨x i + 1, Nat.succ_lt_succ h⟩

theorem fin_ne (k : Fin 3) : k + 1 ≠ k ∧ k + 2 ≠ k ∧ k + 1 ≠ k + 2 := by
  revert k
  decide

theorem fin_cases_of (k j : Fin 3) : j = k ∨ j = k + 1 ∨ j = k + 2 := by
  revert k j
  decide

/-- The first link of a plaquette, `(x, k + 1)`. -/
def plaqLinkA (p : BoxPlaq n) : BoxLink n := ⟨(p.val.1, p.val.2 + 1), p.property.1⟩

/-- The second link of a plaquette, `(x + e_{k+1}, k + 2)`. -/
def plaqLinkB (p : BoxPlaq n) : BoxLink n :=
  ⟨(boxShift p.val.1 (p.val.2 + 1) p.property.1, p.val.2 + 2), by
    dsimp only
    rw [boxShift, Function.update_of_ne (fin_ne p.val.2).2.2.symm]
    exact p.property.2⟩

/-- The third link of a plaquette, `(x + e_{k+2}, k + 1)`. -/
def plaqLinkC (p : BoxPlaq n) : BoxLink n :=
  ⟨(boxShift p.val.1 (p.val.2 + 2) p.property.2, p.val.2 + 1), by
    dsimp only
    rw [boxShift, Function.update_of_ne (fin_ne p.val.2).2.2]
    exact p.property.1⟩

/-- The fourth link of a plaquette, `(x, k + 2)`. -/
def plaqLinkD (p : BoxPlaq n) : BoxLink n := ⟨(p.val.1, p.val.2 + 2), p.property.2⟩

/-- The sets of links of the plaquettes and of the single links. -/
def boxSet (n : Fin 3 → ℕ) : BoxPlaq n ⊕ BoxLink n → Finset (BoxLink n)
  | .inl p => {plaqLinkA p, plaqLinkB p, plaqLinkC p, plaqLinkD p}
  | .inr l => {l}

/-- The links in the boundary of the box. -/
def IsBoundary (l : BoxLink n) : Prop :=
  ∃ j, j ≠ l.val.2 ∧ ((l.val.1 j : ℕ) = 0 ∨ (l.val.1 j : ℕ) = n j)

instance (l : BoxLink n) : Decidable (IsBoundary l) := by
  unfold IsBoundary
  infer_instance

/-! ### The torus -/

/-- The vertices of the torus. -/
abbrev TorusVertex (N : Fin 3 → ℕ) := (j : Fin 3) → ZMod (N j)

/-- The links of the torus. -/
abbrev TorusLink (N : Fin 3 → ℕ) := TorusVertex N × Fin 3

variable {N : Fin 3 → ℕ}

/-- The neighbour `x + e_i`. -/
def torusShift (x : TorusVertex N) (i : Fin 3) : TorusVertex N := Function.update x i (x i + 1)

/-- The sets of links of the plaquettes and of the single links. -/
def torusSet (N : Fin 3 → ℕ) :
    (TorusVertex N × Fin 3) ⊕ TorusLink N → Finset (TorusLink N)
  | .inl p => {(p.1, p.2 + 1), (torusShift p.1 (p.2 + 1), p.2 + 2),
      (torusShift p.1 (p.2 + 2), p.2 + 1), (p.1, p.2 + 2)}
  | .inr l => {l}

/-! ### A box in a torus -/

/-- The place of a vertex of the box in the torus. -/
def place (o : TorusVertex N) (x : BoxVertex n) : TorusVertex N := fun j ↦ o j + (x j : ℕ)

theorem place_boxShift (o : TorusVertex N) (x : BoxVertex n) (i : Fin 3) (h : (x i : ℕ) < n i) :
    place o (boxShift x i h) = torusShift (place o x) i := by
  funext j
  by_cases hj : j = i
  · subst hj
    simp only [place, boxShift, torusShift, Function.update_self]
    push_cast
    ring
  · simp only [place, boxShift, torusShift, Function.update_of_ne hj]

theorem place_injective (hn : ∀ j, n j + 1 ≤ N j) (o : TorusVertex N) :
    Function.Injective (place (n := n) o) := fun x y h ↦ by
  funext j
  have h1 := congrFun h j
  simp only [place, add_right_inj] at h1
  have h2 := (ZMod.natCast_eq_natCast_iff' _ _ _).1 h1
  rw [Nat.mod_eq_of_lt ((x j).isLt.trans_le (hn j)),
    Nat.mod_eq_of_lt ((y j).isLt.trans_le (hn j))] at h2
  exact Fin.ext h2

/-- The links of the box in the torus. -/
def linkPlace (hn : ∀ j, n j + 1 ≤ N j) (o : TorusVertex N) : BoxLink n ↪ TorusLink N where
  toFun l := (place o l.val.1, l.val.2)
  inj' _ _ h := Subtype.ext (Prod.ext (place_injective hn o (Prod.ext_iff.1 h).1)
    (Prod.ext_iff.1 h).2)

/-- The plaquettes and links of the box in the torus. -/
def cellPlace (hn : ∀ j, n j + 1 ≤ N j) (o : TorusVertex N) :
    BoxPlaq n ⊕ BoxLink n ↪ (TorusVertex N × Fin 3) ⊕ TorusLink N where
  toFun := Sum.map (fun p ↦ (place o p.val.1, p.val.2)) (linkPlace hn o)
  inj' := Function.Injective.sumMap (fun _ _ h ↦ Subtype.ext
    (Prod.ext (place_injective hn o (Prod.ext_iff.1 h).1) (Prod.ext_iff.1 h).2))
      (linkPlace hn o).injective

/-- **A box in the torus.** -/
theorem isBox (hn : ∀ j, n j + 1 ≤ N j) (o : TorusVertex N) :
    IsBox (boxSet n) (torusSet N) (linkPlace hn o) (cellPlace hn o) := by
  refine ⟨fun e ↦ ?_⟩
  rcases e with p | l
  · change ({_, _, _, _} : Finset (TorusLink N)) = (({_, _, _, _} : Finset (BoxLink n))).map _
    simp only [map_insert, map_singleton]
    have hB : linkPlace hn o (plaqLinkB p) =
        (torusShift (place o p.val.1) (p.val.2 + 1), p.val.2 + 2) :=
      Prod.ext (place_boxShift o _ _ p.property.1) rfl
    have hC : linkPlace hn o (plaqLinkC p) =
        (torusShift (place o p.val.1) (p.val.2 + 2), p.val.2 + 1) :=
      Prod.ext (place_boxShift o _ _ p.property.2) rfl
    rw [hB, hC]
    rfl
  · change ({_} : Finset (TorusLink N)) = ({_} : Finset (BoxLink n)).map _
    rw [map_singleton]

/-- The neighbour `x - e_i` in the box. -/
theorem exists_boxShift_eq (x : BoxVertex n) (i : Fin 3) (h : (x i : ℕ) ≠ 0) :
    ∃ (y : BoxVertex n) (hy : (y i : ℕ) < n i), boxShift y i hy = x ∧ ∀ j ≠ i, y j = x j := by
  have h1 := (x i).isLt
  refine ⟨Function.update x i ⟨x i - 1, by omega⟩, ?_, ?_, fun j hj ↦ Function.update_of_ne hj _ _⟩
  · rw [Function.update_self]
    dsimp only
    omega
  · funext j
    by_cases hj : j = i
    · subst hj
      rw [boxShift, Function.update_self]
      refine Fin.ext ?_
      dsimp only
      rw [Function.update_self]
      dsimp only
      omega
    · rw [boxShift, Function.update_of_ne hj, Function.update_of_ne hj]

theorem torusShift_injective (i : Fin 3) :
    Function.Injective fun x : TorusVertex N ↦ torusShift x i := fun x y h ↦ by
  funext j
  have h1 := congrFun h j
  by_cases hj : j = i
  · subst hj
    simpa only [torusShift, Function.update_self, add_left_inj] using h1
  · simpa only [torusShift, Function.update_of_ne hj] using h1

/-- **A plaquette of the torus with a link in the interior of the box is a plaquette of the box.**
-/
theorem isBoundary_of_mem (hn : ∀ j, n j + 1 ≤ N j) (o : TorusVertex N)
    (p : TorusVertex N × Fin 3) (hp : ∀ e', cellPlace hn o e' ≠ .inl p) (l : BoxLink n)
    (hl : linkPlace hn o l ∈ torusSet N (.inl p)) : IsBoundary l := by
  by_contra hint
  obtain ⟨⟨x, i⟩, hx⟩ := l
  obtain ⟨y, k⟩ := p
  have hint' : ∀ j, j ≠ i → (x j : ℕ) ≠ 0 ∧ (x j : ℕ) ≠ n j := fun j hj ↦
    ⟨fun h ↦ hint ⟨j, hj, .inl h⟩, fun h ↦ hint ⟨j, hj, .inr h⟩⟩
  have hlt : ∀ j, (x j : ℕ) < n j := fun j ↦ by
    by_cases hj : j = i
    · rw [hj]; exact hx
    · have h1 := (hint' j hj).2
      have h2 := (x j).isLt
      omega
  obtain ⟨-, -, hk⟩ := fin_ne k
  -- a plaquette with a corner in the box
  have key : ∀ z : BoxVertex n, (z (k + 1) : ℕ) < n (k + 1) → (z (k + 2) : ℕ) < n (k + 2) →
      place o z ≠ y := fun z h1 h2 h ↦ hp (.inl ⟨(z, k), h1, h2⟩) (congrArg Sum.inl
        (Prod.ext h rfl))
  have hmem : ((place o x, i) : TorusLink N) ∈ ({(y, k + 1), (torusShift y (k + 1), k + 2),
      (torusShift y (k + 2), k + 1), (y, k + 2)} : Finset (TorusLink N)) := hl
  simp only [mem_insert, mem_singleton, Prod.mk.injEq] at hmem
  rcases hmem with ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩
  · exact key x (hlt _) (hlt _) h
  · obtain ⟨z, hz, hzx, hzj⟩ := exists_boxShift_eq x (k + 1) (hint' _ hk).1
    refine key z hz (by rw [hzj _ hk.symm]; exact hlt _) ?_
    rw [← hzx, place_boxShift] at h
    exact torusShift_injective _ h
  · obtain ⟨z, hz, hzx, hzj⟩ := exists_boxShift_eq x (k + 2) (hint' _ hk.symm).1
    refine key z (by rw [hzj _ hk]; exact hlt _) hz ?_
    rw [← hzx, place_boxShift] at h
    exact torusShift_injective _ h
  · exact key x (hlt _) (hlt _) h

/-! ### Couplings that depend on the direction -/

/-- The couplings of the plaquettes, by the normal direction, and of the links. -/
def cellCoupling {P L : Type*} (tp tl : Fin 3 → ℝ) : (P × Fin 3) ⊕ (L × Fin 3) → ℝ
  | .inl p => tp p.2
  | .inr l => tl l.2

/-- The couplings in a box with free links. -/
def freeCoupling (n : Fin 3 → ℕ) (tp tl : Fin 3 → ℝ) : BoxPlaq n ⊕ BoxLink n → ℝ
  | .inl p => tp p.val.2
  | .inr l => tl l.val.2

/-- The couplings in a box with the links of the boundary fixed. -/
def fixedCoupling (n : Fin 3 → ℕ) (tp tl : Fin 3 → ℝ) : BoxPlaq n ⊕ BoxLink n → ℝ
  | .inl p => tp p.val.2
  | .inr l => if IsBoundary l then 1 else tl l.val.2

/-- **The sandwich.** The mean of a link in the torus is between the means in a box around it. -/
theorem torus_mean_mem_Icc [∀ j, NeZero (N j)] (hn : ∀ j, n j + 1 ≤ N j) (o : TorusVertex N)
    {tp tl : Fin 3 → ℝ} (hp : ∀ k, 0 ≤ tp k) (hp1 : ∀ k, tp k ≤ 1) (hl : ∀ i, 0 ≤ tl i)
    (hl1 : ∀ i, tl i ≤ 1) (l : BoxLink n) :
    coupledMean (torusSet N) (cellCoupling tp tl) (spin {linkPlace hn o l}) ∈
      Set.Icc (coupledMean (boxSet n) (freeCoupling n tp tl) (spin {l}))
        (coupledMean (boxSet n) (fixedCoupling n tp tl) (spin {l})) := by
  have h1 := (isBox hn o).coupledMean_mem_Icc (t := cellCoupling tp tl)
    (u' := fixedCoupling n tp tl) (fun e ↦ by rcases e with p | l; exacts [hp _, hl _])
    (fun e ↦ by rcases e with p | l; exacts [hp1 _, hl1 _])
    (fun e ↦ by
      rcases e with p | l
      · exact le_rfl
      · change tl l.val.2 ≤ if IsBoundary l then 1 else tl l.val.2
        split_ifs
        exacts [hl1 _, le_rfl])
    (fun e ↦ by
      rcases e with p | l
      · exact hp1 _
      · change (if IsBoundary l then 1 else tl l.val.2) ≤ 1
        split_ifs
        exacts [le_rfl, hl1 _])
    (fun v _ ↦ ⟨.inr v, rfl⟩) (fun e he v hv ↦ by
      refine ⟨.inr v, rfl, ite_eq_left ?_⟩
      rcases e with p | l
      · exact isBoundary_of_mem hn o p he v hv
      · exact (he (.inr v) (congrArg Sum.inr (mem_singleton.1 hv))).elim) {l}
  rw [map_singleton] at h1
  have h2 : (cellCoupling tp tl ∘ cellPlace hn o) = freeCoupling n tp tl :=
    funext fun e ↦ by rcases e with p | l <;> rfl
  rwa [h2] at h1

end LGT.CubicCells

end
