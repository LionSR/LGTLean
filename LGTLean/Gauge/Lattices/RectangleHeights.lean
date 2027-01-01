/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.DivergenceFree
import LGTLean.Gauge.Lattices.SquareRectangle

/-!
# Divergence-free fluxes on a rectangle are heights on the plaquettes

On the open square lattice of a rectangle a height `φ p` on every plaquette, with values in an
abelian group `X`, gives the flux `Σ_p (flow of p) φ p`, which on a link is the difference of the
heights on its two sides, the height outside the rectangle being zero. It is divergence free, and
every divergence-free flux is of this form for exactly one `φ` (`LGT.Rectangle.heightEquiv`). For
`X = ℤ_N` this is the change of variables of Wegner's duality of the `ℤ_N` gauge theory in the
flux basis: the divergence-free fluxes are the states that satisfy the Gauss law without charges.

## Main definitions

* `LGT.Rectangle.fromBelow`, `LGT.Rectangle.fromAbove` — the values on the two sides of a grid line.
* `LGT.Rectangle.heightFlux` — the flux of a height function.
* `LGT.Rectangle.heightEquiv` — heights are the divergence-free fluxes.

## Main results

* `LGT.Rectangle.heightFlux_inl`, `LGT.Rectangle.heightFlux_inr` — the flux on a link is the
  difference of the heights on its two sides.
* `LGT.Rectangle.heightFlux_injective`, `LGT.Rectangle.exists_heightFlux_eq` — the two halves of
  the bijection.
-/

noncomputable section

namespace LGT

namespace Rectangle

variable {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {m n : ℕ}

/-- The value of `f` in the interval above the grid point `b`, and zero for the last point. -/
def fromAbove (f : Fin n → X) (b : Fin (n + 1)) : X := ∑ j, if j.castSucc = b then f j else 0

/-- The value of `f` in the interval below the grid point `b`, and zero for the first point. -/
def fromBelow (f : Fin n → X) (b : Fin (n + 1)) : X := ∑ j, if j.succ = b then f j else 0

@[simp]
theorem fromAbove_castSucc (f : Fin n → X) (j : Fin n) : fromAbove f j.castSucc = f j := by
  simp [fromAbove, Fin.castSucc_inj]

@[simp]
theorem fromBelow_succ (f : Fin n → X) (j : Fin n) : fromBelow f j.succ = f j := by
  simp [fromBelow, Fin.succ_inj]

@[simp]
theorem fromBelow_zero (f : Fin n → X) : fromBelow f 0 = 0 :=
  Finset.sum_eq_zero fun j _ ↦ ite_eq_right (Fin.succ_ne_zero j)

/-- A map that preserves zero commutes with the values on the sides of a grid line. -/
theorem fromAbove_comp (g : X → Y) (hg : g 0 = 0) (f : Fin n → X) (b : Fin (n + 1)) :
    fromAbove (fun j ↦ g (f j)) b = g (fromAbove f b) := by
  refine Fin.lastCases ?_ (fun j ↦ ?_) b
  · have h : ∀ j : Fin n, j.castSucc ≠ Fin.last n := fun j ↦ (Fin.castSucc_lt_last j).ne
    simp [fromAbove, h, hg]
  · rw [fromAbove_castSucc, fromAbove_castSucc]

theorem fromBelow_comp (g : X → Y) (hg : g 0 = 0) (f : Fin n → X) (b : Fin (n + 1)) :
    fromBelow (fun j ↦ g (f j)) b = g (fromBelow f b) := by
  refine Fin.cases ?_ (fun j ↦ ?_) b
  · rw [fromBelow_zero, fromBelow_zero, hg]
  · rw [fromBelow_succ, fromBelow_succ]

/-- **The flux of a height function**: the sum over the plaquettes of the flow around the plaquette
times its height. -/
def heightFlux (φ : Fin m × Fin n → X) (e : (Fin m × Fin (n + 1)) ⊕ (Fin (m + 1) × Fin n)) : X :=
  ∑ p, (rectanglePlaquette p).flow e • φ p

theorem flow_rectanglePlaquette_inl (p : Fin m × Fin n) (i : Fin m) (b : Fin (n + 1)) :
    (rectanglePlaquette p).flow (Sum.inl (i, b)) =
      (if p.1 = i ∧ p.2.castSucc = b then 1 else 0) - if p.1 = i ∧ p.2.succ = b then 1 else 0 := by
  simp [rectanglePlaquette, Lattice.Path.flow, Pi.single_apply, eq_comm, sub_eq_add_neg]

theorem flow_rectanglePlaquette_inr (p : Fin m × Fin n) (a : Fin (m + 1)) (j : Fin n) :
    (rectanglePlaquette p).flow (Sum.inr (a, j)) =
      (if p.1.succ = a ∧ p.2 = j then 1 else 0) - if p.1.castSucc = a ∧ p.2 = j then 1 else 0 := by
  simp [rectanglePlaquette, Lattice.Path.flow, Pi.single_apply, eq_comm, sub_eq_add_neg]

/-- The flux on a horizontal link is the height above minus the height below. -/
theorem heightFlux_inl (φ : Fin m × Fin n → X) (i : Fin m) (b : Fin (n + 1)) :
    heightFlux φ (Sum.inl (i, b)) =
      fromAbove (fun j ↦ φ (i, j)) b - fromBelow (fun j ↦ φ (i, j)) b := by
  simp only [heightFlux, flow_rectanglePlaquette_inl, sub_smul, Finset.sum_sub_distrib, ite_smul,
    one_smul, zero_smul, ite_and, Fintype.sum_prod_type, fromAbove, fromBelow]
  congr 1 <;> rw [Finset.sum_eq_single i (fun i' _ h ↦ by simp [h]) (by simp)] <;> simp

/-- The flux on a vertical link is the height on the left minus the height on the right. -/
theorem heightFlux_inr (φ : Fin m × Fin n → X) (a : Fin (m + 1)) (j : Fin n) :
    heightFlux φ (Sum.inr (a, j)) =
      fromBelow (fun i ↦ φ (i, j)) a - fromAbove (fun i ↦ φ (i, j)) a := by
  simp only [heightFlux, flow_rectanglePlaquette_inr, sub_smul, Finset.sum_sub_distrib, ite_smul,
    one_smul, zero_smul, ite_and, Fintype.sum_prod_type, fromAbove, fromBelow]
  congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ ?_ <;> split_ifs <;> simp

theorem isDivergenceFree_heightFlux (φ : Fin m × Fin n → X) :
    (squareRectangle m n).IsDivergenceFree (heightFlux φ) := by
  intro v
  have h : heightFlux φ = ∑ p, fun e ↦ (rectanglePlaquette p).flow e • φ p := by
    funext e; rw [Finset.sum_apply]; rfl
  rw [h, Lattice.divergence_sum]
  exact Finset.sum_eq_zero fun p _ ↦ by
    rw [Lattice.divergence_zsmul_right, Lattice.Path.divergence_flow_loop, zero_smul]

/-- The divergence at a vertex of the rectangle. -/
theorem divergence_rectangle (l : (Fin m × Fin (n + 1)) ⊕ (Fin (m + 1) × Fin n) → X)
    (a : Fin (m + 1)) (b : Fin (n + 1)) :
    (squareRectangle m n).divergence l (a, b) =
      fromAbove (fun i ↦ l (Sum.inl (i, b))) a + fromAbove (fun j ↦ l (Sum.inr (a, j))) b -
        (fromBelow (fun i ↦ l (Sum.inl (i, b))) a + fromBelow (fun j ↦ l (Sum.inr (a, j))) b) := by
  simp only [Lattice.divergence, Fintype.sum_sum_type, Fintype.sum_prod_type, Prod.mk.injEq,
    ite_and, fromAbove, fromBelow]
  congr 2
  · exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp
  · rw [Finset.sum_eq_single a (fun i' _ h ↦ by simp [h]) (by simp)]; simp
  · exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp
  · rw [Finset.sum_eq_single a (fun i' _ h ↦ by simp [h]) (by simp)]; simp

theorem fromAbove_zero : fromAbove (fun _ : Fin n ↦ (0 : X)) = 0 := by
  funext b; simp [fromAbove]

theorem fromBelow_zero_fun : fromBelow (fun _ : Fin n ↦ (0 : X)) = 0 := by
  funext b; simp [fromBelow]

/-- A divergence-free flux that vanishes on all horizontal links except those of the last row
vanishes. -/
theorem eq_zero_of_isDivergenceFree {l : (Fin m × Fin (n + 1)) ⊕ (Fin (m + 1) × Fin n) → X}
    (hl : (squareRectangle m n).IsDivergenceFree l)
    (h0 : ∀ i j, l (Sum.inl (i, Fin.castSucc j)) = 0) : l = 0 := by
  have hv : ∀ a b, fromBelow (fun j ↦ l (Sum.inr (a, j))) b = 0 := by
    intro a b
    induction b using Fin.induction with
    | zero => rw [fromBelow_zero]
    | succ j ih =>
      have h := hl (a, j.castSucc)
      rw [divergence_rectangle] at h
      simp only [h0, fromAbove_zero, fromBelow_zero_fun, Pi.zero_apply, zero_add, ih, sub_zero,
        fromAbove_castSucc] at h
      rw [fromBelow_succ, h]
  have hr : ∀ a j, l (Sum.inr (a, j)) = 0 := fun a j ↦ by
    have h := hv a j.succ; rwa [fromBelow_succ] at h
  have hh : ∀ b a, fromBelow (fun i ↦ l (Sum.inl (i, b))) a = 0 := by
    intro b a
    induction a using Fin.induction with
    | zero => rw [fromBelow_zero]
    | succ i ih =>
      have h := hl (i.castSucc, b)
      rw [divergence_rectangle] at h
      simp only [hr, fromAbove_zero, fromBelow_zero_fun, Pi.zero_apply, add_zero, ih, sub_zero,
        fromAbove_castSucc] at h
      rw [fromBelow_succ, h]
  funext e
  rcases e with ⟨i, b⟩ | ⟨a, j⟩
  · have h := hh b i.succ; rwa [fromBelow_succ] at h
  · exact hr a j

theorem heightFlux_injective : Function.Injective (heightFlux (X := X) (m := m) (n := n)) := by
  intro φ ψ h
  have key : ∀ i b, fromBelow (fun j ↦ φ (i, j)) b = fromBelow (fun j ↦ ψ (i, j)) b := by
    intro i b
    induction b using Fin.induction with
    | zero => rw [fromBelow_zero, fromBelow_zero]
    | succ j ih =>
      have h1 := congrFun h (Sum.inl (i, j.castSucc))
      rw [heightFlux_inl, heightFlux_inl, ih, sub_left_inj, fromAbove_castSucc,
        fromAbove_castSucc] at h1
      rw [fromBelow_succ, fromBelow_succ, h1]
  funext p
  have h := key p.1 p.2.succ
  rwa [fromBelow_succ, fromBelow_succ] at h

/-- Every divergence-free flux comes from a height function. -/
theorem exists_heightFlux_eq {l : (Fin m × Fin (n + 1)) ⊕ (Fin (m + 1) × Fin n) → X}
    (hl : (squareRectangle m n).IsDivergenceFree l) : ∃ φ, heightFlux φ = l := by
  let S : Fin m → Fin (n + 1) → X := fun i b ↦
    ∑ j : Fin n, if j.castSucc < b then l (Sum.inl (i, j.castSucc)) else 0
  let φ : Fin m × Fin n → X := fun p ↦ S p.1 p.2.succ
  have hS0 : ∀ i, S i 0 = 0 := fun i ↦ Finset.sum_eq_zero fun j _ ↦
    ite_eq_right (Fin.not_lt_zero _)
  have hS : ∀ (i : Fin m) (j : Fin n), S i j.succ =
      S i j.castSucc + l (Sum.inl (i, j.castSucc)) := by
    intro i j
    have h1 : l (Sum.inl (i, j.castSucc)) =
        ∑ j' : Fin n, if j' = j then l (Sum.inl (i, j'.castSucc)) else 0 := by simp
    rw [h1, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j' _ ↦ ?_
    by_cases h2 : j' = j
    · subst h2; simp
    · have h3 : j'.castSucc < j.succ ↔ j'.castSucc < j.castSucc := by
        rw [Fin.castSucc_lt_succ_iff, Fin.castSucc_lt_castSucc_iff]
        exact ⟨fun h ↦ lt_of_le_of_ne h h2, le_of_lt⟩
      simp [h2, h3]
  have hφ : ∀ i b, fromBelow (fun j ↦ φ (i, j)) b = S i b := by
    intro i b
    refine Fin.cases ?_ (fun j ↦ ?_) b
    · rw [fromBelow_zero, hS0]
    · rw [fromBelow_succ]
  refine ⟨φ, ?_⟩
  have h := eq_zero_of_isDivergenceFree (l := heightFlux φ - l) (fun v ↦ by
    rw [Lattice.divergence_sub, isDivergenceFree_heightFlux φ v, hl v, sub_zero]) fun i j ↦ by
      rw [Pi.sub_apply, heightFlux_inl, fromAbove_castSucc, hφ]
      change S i j.succ - _ - _ = 0
      rw [hS]; abel
  exact sub_eq_zero.1 h

/-- **Heights on the plaquettes are the divergence-free fluxes** of the rectangle. -/
def heightEquiv (X : Type*) [AddCommGroup X] (m n : ℕ) :
    (Fin m × Fin n → X) ≃ {l // (squareRectangle m n).IsDivergenceFree (X := X) l} :=
  Equiv.ofBijective (fun φ ↦ ⟨heightFlux φ, isDivergenceFree_heightFlux φ⟩)
    ⟨fun _ _ h ↦ heightFlux_injective (congrArg Subtype.val h), fun l ↦ by
      obtain ⟨φ, hφ⟩ := exists_heightFlux_eq l.2
      exact ⟨φ, Subtype.ext hφ⟩⟩

theorem heightFlux_add_single (φ : Fin m × Fin n → X) (p : Fin m × Fin n) (u : X) :
    heightFlux (φ + Pi.single p u) =
      heightFlux φ + fun e ↦ (rectanglePlaquette p).flow e • u := by
  funext e
  simp only [heightFlux, Pi.add_apply, smul_add, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single p (fun q _ h ↦ by rw [Pi.single_eq_of_ne h, smul_zero]) (by simp),
    Pi.single_eq_same]

end Rectangle

end LGT

end
