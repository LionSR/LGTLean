/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingTwoTimes
import LGTLean.Examples.Z2Square.ClassicalModel
import LGTLean.Net.ClusterInsertion
import LGTLean.Net.CubicOscillation

/-!
# The toric code in two fields: local operators in the classical model

`O = Π_{e ∈ G} Z_e Π_{e ∈ F} X_e` as a matrix on the configurations of the links
(`LGT.Z2.localMatrix`). The toric code in two fields,
`H = κ Σ_e (1 - X_e) - b Σ_p W_p - J Σ_v A_v - s Σ_e Z_e` on the links of the `L × L` torus, is
the limit of small time steps of a classical model of spins `±1` on the links of a cubic lattice
in space and time; see `LGTLean/Examples/Z2Square/ClassicalModel.lean`. In this model with the
step `S = e^{D} e^{B}`, `D` diagonal and `B` the part with the flips, a factor `Z_e` is the spin
of a link in space, and a factor `X_e` between two time slices reverses the sign of the coupling
of the plaquette above `e`.

* `LGT.Z2.trace_insertions`: the trace of a product of steps with factors `Z_e` in some slices and
  flips `X_e` in some slabs is a sum over the spins with some couplings reversed.
* `LGT.Z2.mean_insertion_eq`: for two operators the quotient of the traces with and without the
  factors is, by `LGT.SpinClusters.mean_insertion`, a mean of the random clusters of a product of
  functions of single cells, `LGT.Z2.localInsertion`, whose mean absolute value is bounded uniformly
  in the time step (`LGT.Z2.mean_abs_localInsertion_le`).
* `LGT.Z2.mean_localInsertion_eq`: the case of two operators at the distance of `N` steps in a time
  of `2 N` steps.
* `LGT.Z2.variance_le`: in the limit of small time steps the variance of `O` and `Oᵀ` at two times
  in the state `e^{-2 T H}` is at most any bound for the covariance of the two insertions that
  holds for infinitely many time steps.

## Main definitions

* `LGT.Z2.localMatrix`, `LGT.Z2.stepMatrix`, `LGT.Z2.fineStep` — the operator `O`, one step of the
  transfer matrix, and the step `1/(m + 1)`.
* `LGT.Z2.slabCell`, `LGT.Z2.spaceCell` — the plaquette above a link and the link itself, as cells
  of the cubic lattice.
* `LGT.Z2.localInsertion` — the function of the random clusters that represents `O`.
-/

open Finset Matrix Filter LGT.Ising LGT.SpinClusters LGT.CubicCells
open scoped Topology Matrix.Norms.Operator

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.Z2

open GroupElement

variable {L : ℕ} [NeZero L]

local notation "𝒞" => (ZMod L × ZMod L) × Bool → ℤˣ

local notation "𝒢" => ZMod L × ZMod L → ℤˣ

/-! ### Operators -/

/-- The product of the signs of the links in `G`. -/
def signProduct (G : Finset ((ZMod L × ZMod L) × Bool)) (g : 𝒞) : ℝ := ∏ e ∈ G, sgnR (g e)

/-- The configuration that is `-1` on `F`. -/
def flipOn (F : Finset ((ZMod L × ZMod L) × Bool)) : 𝒞 := fun e ↦ if e ∈ F then -1 else 1

/-- **The operator** `Π_{e ∈ G} Z_e Π_{e ∈ F} X_e`. -/
def localMatrix (G F : Finset ((ZMod L × ZMod L) × Bool)) : Matrix 𝒞 𝒞 ℝ :=
  diagonal (signProduct G) * flipMatrix (flipOn F)

theorem signProduct_empty : signProduct (L := L) ∅ = fun _ ↦ 1 := funext fun _ ↦ prod_empty

theorem flipOn_empty : flipOn (L := L) ∅ = 1 := rfl

/-! ### The cells -/

variable {n : ℕ}

/-- The plaquette above the link `e` in the slab after the time `z`. -/
def slabCell (z : Fin (n + 1)) (e : (ZMod L × ZMod L) × Bool) :
    (TorusVertex (timeSides L n) × Fin 3) ⊕ TorusLink (timeSides L n) :=
  .inl (atTime e.1 z, if e.2 then 0 else 1)

/-- The link `e` in space at the time `z`. -/
def spaceCell (z : Fin (n + 1)) (e : (ZMod L × ZMod L) × Bool) :
    (TorusVertex (timeSides L n) × Fin 3) ⊕ TorusLink (timeSides L n) :=
  .inr (atTime e.1 z, linkDirection e.2)

/-- A vertex of the space-time torus determines its position in space and its time. -/
theorem atTime_injective {v v' : ZMod L × ZMod L} {z z' : Fin (n + 1)}
    (h : atTime v z = atTime v' z') : v = v' ∧ z = z' :=
  ⟨Prod.ext (congrFun h 0) (congrFun h 1), congrFun h 2⟩

theorem slabCell_injective {z z' : Fin (n + 1)} {e e' : (ZMod L × ZMod L) × Bool}
    (h : slabCell z e = slabCell z' e') : z = z' ∧ e = e' := by
  obtain ⟨h1, h2⟩ := Prod.mk.inj (Sum.inl_injective h)
  obtain ⟨h3, h4⟩ := atTime_injective h1
  refine ⟨h4, Prod.ext h3 ?_⟩
  revert h2
  cases e.2 <;> cases e'.2 <;> simp

theorem spaceCell_injective {z z' : Fin (n + 1)} {e e' : (ZMod L × ZMod L) × Bool}
    (h : spaceCell z e = spaceCell z' e') : z = z' ∧ e = e' := by
  obtain ⟨h1, h2⟩ := Prod.mk.inj (Sum.inr_injective h)
  obtain ⟨h3, h4⟩ := atTime_injective h1
  refine ⟨h4, Prod.ext h3 ?_⟩
  revert h2
  cases e.2 <;> cases e'.2 <;> simp [linkDirection]

/-- The spin of a link in space at the time `z`. -/
theorem spin_spaceCell (z : Fin (n + 1)) (e : (ZMod L × ZMod L) × Bool)
    (σ : TorusLink (timeSides L n) → ℤˣ) :
    spin (torusSet (timeSides L n) (spaceCell z e)) σ = sgnR (spacePart σ z e) := by
  rw [spaceCell, torusSet, spin, prod_singleton]
  rfl

/-- The product of the spins around the plaquette above the link `e` in the slab after the time
`z`. -/
theorem spin_slabCell (hL : 1 < L) (hn : 0 < n) (z : Fin (n + 1))
    (e : (ZMod L × ZMod L) × Bool) (σ : TorusLink (timeSides L n) → ℤˣ) :
    spin (torusSet (timeSides L n) (slabCell z e)) σ =
      sgnR (gaugeAct (Λ := squareTorus L) (timePart σ z) (spacePart σ z) e *
        spacePart σ (z + 1) e) := by
  have hN := one_lt_timeSides (n := n) hL hn
  obtain ⟨v, d⟩ := e
  cases d
  · rw [show slabCell z (v, false) = .inl (atTime v z, 1) from rfl, spin_plaquette hN]
    change sgnR (σ (atTime v z, 2)) * sgnR (σ (torusShift (atTime v z) 2, 0)) *
      sgnR (σ (torusShift (atTime v z) 0, 2)) * sgnR (σ (atTime v z, 0)) = _
    rw [torusShift_zero, torusShift_two, gaugeAct, sgnR_mul, sgnR_mul, sgnR_mul,
      Int.units_inv_eq_self]
    change _ = sgnR (σ (atTime v z, 2)) * sgnR (σ (atTime v z, 0)) *
      sgnR (σ (atTime (v.1 + 1, v.2) z, 2)) * sgnR (σ (atTime v (z + 1), 0))
    ring
  · rw [show slabCell z (v, true) = .inl (atTime v z, 0) from rfl, spin_plaquette hN]
    change sgnR (σ (atTime v z, 1)) * sgnR (σ (torusShift (atTime v z) 1, 2)) *
      sgnR (σ (torusShift (atTime v z) 2, 1)) * sgnR (σ (atTime v z, 2)) = _
    rw [torusShift_one, torusShift_two, gaugeAct, sgnR_mul, sgnR_mul, sgnR_mul,
      Int.units_inv_eq_self]
    change _ = sgnR (σ (atTime v z, 2)) * sgnR (σ (atTime v z, 1)) *
      sgnR (σ (atTime (v.1, v.2 + 1) z, 2)) * sgnR (σ (atTime v (z + 1), 1))
    ring

/-! ### The trace with insertions -/

/-- One step of the transfer matrix. -/
def stepMatrix (L : ℕ) [NeZero L] (κ b J s : ℝ) :
    Matrix ((ZMod L × ZMod L) × Bool → ℤˣ) ((ZMod L × ZMod L) × Bool → ℤˣ) ℝ :=
  NormedSpace.exp (diagonal (diagonalPart b s)) * NormedSpace.exp (flipPart κ J)

/-- A flip after a step. -/
theorem stepMatrix_mul_flip_apply (κ b J s : ℝ) (c g g' : 𝒞) :
    (stepMatrix L κ b J s * flipMatrix c) g g' =
      stepConstant L κ b J s * ∑ k, stepWeight κ b J s g (g' * c) k := by
  rw [Matrix.mul_apply, sum_eq_single (g' * c)]
  · rw [flipMatrix_apply, ite_eq_left (by
      rw [mul_assoc, show c * c = 1 from funext fun _ ↦ Int.units_mul_self _, mul_one]), mul_one]
    exact step_apply κ b J s g _
  · intro h _ hh
    rw [flipMatrix_apply, ite_eq_right fun h1 ↦ hh (by
      rw [h1, mul_assoc, show c * c = 1 from funext fun _ ↦ Int.units_mul_self _, mul_one]),
      mul_zero]
  · exact fun h ↦ (h (mem_univ _)).elim

/-- The factor `(1 - t x)/(1 + t x)` by which a weight changes if its coupling `t` to the spin `x`
is reversed. -/
def reversal (t x : ℝ) : ℝ := (1 - t * x) / (1 + t * x)

/-- A flip of the links in `F` after a step multiplies its weight by the factors `reversal` of the
plaquettes above these links. -/
theorem stepWeight_mul_flip {κ b J s : ℝ} (hκ : 0 < κ) (g g' : 𝒞) (k : 𝒢)
    (F : Finset ((ZMod L × ZMod L) × Bool)) :
    stepWeight κ b J s g (g' * flipOn F) k = stepWeight κ b J s g g' k *
      ∏ e ∈ F, reversal (Real.exp (-(2 * κ)))
        (sgnR (gaugeAct (Λ := squareTorus L) k g e * g' e)) := by
  set t := Real.exp (-(2 * κ)) with ht
  have ht0 : 0 < t := Real.exp_pos _
  have ht1 : t < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have h1 : ∀ e, 1 + t * sgnR (gaugeAct (Λ := squareTorus L) k g e * (g' * flipOn F) e) =
      (1 + t * sgnR (gaugeAct (Λ := squareTorus L) k g e * g' e)) * if e ∈ F then
        reversal t (sgnR (gaugeAct (Λ := squareTorus L) k g e * g' e)) else 1 := fun e ↦ by
    rw [Pi.mul_apply, ← mul_assoc, sgnR_mul _ (flipOn F e), flipOn]
    set x := sgnR (gaugeAct (Λ := squareTorus L) k g e * g' e) with hx
    split_ifs with he
    · have h2 : 1 + t * x ≠ 0 := by
        rcases sgnR_eq (gaugeAct (Λ := squareTorus L) k g e * g' e) with h | h <;>
          rw [hx, h] <;> linarith
      rw [reversal, mul_div_cancel₀ _ h2]
      simp [sgnR]
      ring
    · simp [sgnR]
  rw [stepWeight, stepWeight, ← ht, prod_congr rfl fun e _ ↦ h1 e, prod_mul_distrib, prod_ite_mem,
    univ_inter]
  ring

/-- **The trace of a product of steps with insertions**: factors `Z_e`, `e ∈ G z`, in the slice `z`
and flips `X_e`, `e ∈ F z`, in the slab after it. -/
theorem trace_insertions (hL : 1 < L) (hn : 0 < n) {κ : ℝ} (hκ : 0 < κ) (b J s : ℝ)
    (G F : ℕ → Finset ((ZMod L × ZMod L) × Bool)) :
    ((List.range (n + 1)).map fun i ↦ diagonal (signProduct (G i)) *
      (stepMatrix L κ b J s * flipMatrix (flipOn (F i)))).prod.trace =
        stepConstant L κ b J s ^ (n + 1) * ∑ σ, (∏ z : Fin (n + 1), ∏ e ∈ G z,
          spin (torusSet (timeSides L n) (spaceCell z e)) σ) *
            ((∏ z : Fin (n + 1), ∏ e ∈ F z, reversal (Real.exp (-(2 * κ)))
              (spin (torusSet (timeSides L n) (slabCell z e)) σ)) *
                coupledWeight (torusSet (timeSides L n))
                  (cellCoupling (plaqCoupling κ b) (linkCoupling J s)) σ) := by
  rw [trace_prod_range]
  have h1 : ∀ (i : ℕ) (g g' : 𝒞), (diagonal (signProduct (G i)) *
      (stepMatrix L κ b J s * flipMatrix (flipOn (F i)))) g g' =
        signProduct (G i) g * (stepConstant L κ b J s *
          ∑ k, stepWeight κ b J s g (g' * flipOn (F i)) k) := fun i g g' ↦ by
    rw [diagonal_mul, stepMatrix_mul_flip_apply]
  simp only [h1]
  rw [← Equiv.sum_comp (pathEquiv L n).symm, Fintype.sum_prod_type, mul_sum]
  refine sum_congr rfl fun u _ ↦ ?_
  rw [prod_mul_distrib, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, prod_univ_sum,
    Fintype.piFinset_univ, mul_left_comm, mul_sum]
  congr 1
  refine sum_congr rfl fun k _ ↦ ?_
  have h2 := (pathEquiv L n).apply_symm_apply (u, k)
  have h3 : spacePart ((pathEquiv L n).symm (u, k)) = u := congrArg Prod.fst h2
  have h4 : timePart ((pathEquiv L n).symm (u, k)) = k := congrArg Prod.snd h2
  simp only [spin_spaceCell, spin_slabCell hL hn, coupledWeight_eq_prod_step hL hn, h3, h4,
    stepWeight_mul_flip hκ, prod_mul_distrib]
  rw [mul_comm (∏ z : Fin (n + 1), stepWeight κ b J s (u z) (u (z + 1)) (k z))]
  rfl

/-! ### Two operators -/

/-- A product of `a + b + 3` factors that are equal to `S` except at three places. -/
theorem prod_range_word {M : Type*} [Monoid M] (P Q R S : M) (a b : ℕ) {A : ℕ → M} (h0 : A 0 = P)
    (h1 : A (a + 1) = Q) (h2 : A (a + 2) = R) (h : ∀ i, i ≠ 0 → i ≠ a + 1 → i ≠ a + 2 → A i = S) :
    ((List.range (a + b + 3)).map A).prod = P * S ^ a * Q * R * S ^ b := by
  have h3 : ((List.range (a + 1)).map A).prod = P * S ^ a := by
    rw [List.range_succ_eq_map, List.map_cons, List.prod_cons, List.map_map, h0]
    congr 1
    rw [List.map_congr_left (g := fun _ ↦ S) fun i hi ↦ ?_, List.map_const', List.prod_replicate,
      List.length_range]
    have := List.mem_range.1 hi
    exact h (i + 1) (by omega) (by omega) (by omega)
  have h4 : ((List.range b).map (A ∘ fun x ↦ a + 1 + 1 + 1 + x)).prod = S ^ b := by
    rw [List.map_congr_left (g := fun _ ↦ S) fun i hi ↦ ?_, List.map_const', List.prod_replicate,
      List.length_range]
    exact h (a + 1 + 1 + 1 + i) (by omega) (by omega) (by omega)
  rw [show a + b + 3 = a + 1 + 1 + 1 + b by omega, List.range_add, List.map_append,
    List.prod_append, List.map_map, h4, List.range_succ, List.map_append, List.prod_append,
    List.range_succ, List.map_append, List.prod_append, h3]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  rw [h1, h2]

/-- **Two local operators in the transfer matrix**: `Π_{G₀} Z` in the slice `0`, `Π_{F₀} X` in the
slab after it, `Π_{F₁} X` in the slab after the time `a + 1` and `Π_{G₁} Z` in the slice `a + 2`. -/
def wordMatrix (S : Matrix 𝒞 𝒞 ℝ) (G₀ F₀ G₁ F₁ : Finset ((ZMod L × ZMod L) × Bool)) (a b : ℕ) :
    Matrix 𝒞 𝒞 ℝ :=
  (diagonal (signProduct G₀) * (S * flipMatrix (flipOn F₀))) * S ^ a *
    (S * flipMatrix (flipOn F₁)) * (diagonal (signProduct G₁) * S) * S ^ b

/-- The links of the two operators. -/
def signCells (G₀ G₁ : Finset ((ZMod L × ZMod L) × Bool)) (z z' : Fin (n + 1)) :
    Finset ((TorusVertex (timeSides L n) × Fin 3) ⊕ TorusLink (timeSides L n)) :=
  G₀.image (spaceCell z) ∪ G₁.image (spaceCell z')

/-- The plaquettes of the flips of the two operators. -/
def flipCells (F₀ F₁ : Finset ((ZMod L × ZMod L) × Bool)) (z z' : Fin (n + 1)) :
    Finset ((TorusVertex (timeSides L n) × Fin 3) ⊕ TorusLink (timeSides L n)) :=
  F₀.image (slabCell z) ∪ F₁.image (slabCell z')

/-- A product over the links of two operators at different times factorizes. -/
theorem prod_signCells {G₀ G₁ : Finset ((ZMod L × ZMod L) × Bool)} {z z' : Fin (n + 1)}
    (h : z ≠ z') (f : (TorusVertex (timeSides L n) × Fin 3) ⊕ TorusLink (timeSides L n) → ℝ) :
    ∏ e ∈ signCells G₀ G₁ z z', f e =
      (∏ e ∈ G₀, f (spaceCell z e)) * ∏ e ∈ G₁, f (spaceCell z' e) := by
  rw [signCells, prod_union, prod_image fun _ _ _ _ h' ↦ (spaceCell_injective h').2,
    prod_image fun _ _ _ _ h' ↦ (spaceCell_injective h').2]
  refine disjoint_left.2 fun x hx hx' ↦ ?_
  obtain ⟨e, -, rfl⟩ := mem_image.1 hx
  obtain ⟨e', -, h'⟩ := mem_image.1 hx'
  exact h (spaceCell_injective h').1.symm

/-- A product over the plaquettes of the flips of two operators at different times factorizes. -/
theorem prod_flipCells {F₀ F₁ : Finset ((ZMod L × ZMod L) × Bool)} {z z' : Fin (n + 1)}
    (h : z ≠ z') (f : (TorusVertex (timeSides L n) × Fin 3) ⊕ TorusLink (timeSides L n) → ℝ) :
    ∏ e ∈ flipCells F₀ F₁ z z', f e =
      (∏ e ∈ F₀, f (slabCell z e)) * ∏ e ∈ F₁, f (slabCell z' e) := by
  rw [flipCells, prod_union, prod_image fun _ _ _ _ h' ↦ (slabCell_injective h').2,
    prod_image fun _ _ _ _ h' ↦ (slabCell_injective h').2]
  refine disjoint_left.2 fun x hx hx' ↦ ?_
  obtain ⟨e, -, rfl⟩ := mem_image.1 hx
  obtain ⟨e', -, h'⟩ := mem_image.1 hx'
  exact h (slabCell_injective h').1.symm

theorem disjoint_signCells_flipCells (G₀ G₁ F₀ F₁ : Finset ((ZMod L × ZMod L) × Bool))
    (z z' y y' : Fin (n + 1)) : Disjoint (signCells G₀ G₁ z z') (flipCells F₀ F₁ y y') := by
  refine disjoint_left.2 fun x hx hx' ↦ ?_
  simp only [signCells, flipCells, mem_union, mem_image] at hx hx'
  rcases hx with ⟨e, -, rfl⟩ | ⟨e, -, rfl⟩ <;> rcases hx' with ⟨e', -, h⟩ | ⟨e', -, h⟩ <;>
    simp [spaceCell, slabCell] at h

/-- **Two local operators as a mean of the random clusters.** -/
theorem mean_insertion_eq (hL : 1 < L) {κ b J s : ℝ} (hκ : 0 < κ) (hb : 0 ≤ b) (hJ : 0 ≤ J)
    (hs : 0 < s) (G₀ F₀ G₁ F₁ : Finset ((ZMod L × ZMod L) × Bool)) (a r : ℕ) :
    SpinClusters.mean (torusSet (timeSides L (a + r + 2)))
      (couplingProb (cellCoupling (plaqCoupling κ b) (linkCoupling J s)))
        (insertion (cellCoupling (plaqCoupling κ b) (linkCoupling J s))
          (signCells G₀ G₁ 0 ⟨a + 2, by omega⟩) (flipCells F₀ F₁ 0 ⟨a + 1, by omega⟩)) =
      (wordMatrix (stepMatrix L κ b J s) G₀ F₀ G₁ F₁ a r).trace /
        (stepMatrix L κ b J s ^ (a + r + 3)).trace := by
  set n := a + r + 2 with hn
  set t : (TorusVertex (timeSides L n) × Fin 3) ⊕ TorusLink (timeSides L n) → ℝ :=
    cellCoupling (plaqCoupling κ b) (linkCoupling J s) with ht
  have hn0 : 0 < n := by omega
  have ht0 : ∀ e, 0 ≤ t e := by
    rintro (⟨x, k⟩ | ⟨x, i⟩)
    exacts [(plaqCoupling_mem hκ.le hb k).1, (linkCoupling_mem hJ hs.le i).1]
  have h1t : Real.exp (-(2 * κ)) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hslab : ∀ (z : Fin (n + 1)) (e : (ZMod L × ZMod L) × Bool),
      t (slabCell z e) = Real.exp (-(2 * κ)) := fun z ⟨v, d⟩ ↦ by cases d <;> rfl
  have hspace : ∀ (z : Fin (n + 1)) (e : (ZMod L × ZMod L) × Bool),
      t (spaceCell z e) = Real.tanh s := fun z ⟨v, d⟩ ↦ by cases d <;> rfl
  have hsign : ∀ e ∈ signCells G₀ G₁ 0 (⟨a + 2, by omega⟩ : Fin (n + 1)), 0 < t e := fun x hx ↦ by
    rcases mem_union.1 hx with hx | hx <;> obtain ⟨e, -, rfl⟩ := mem_image.1 hx <;> rw [hspace] <;>
      exact GroupElement.tanh_pos hs
  have hflip : ∀ e ∈ flipCells F₀ F₁ 0 (⟨a + 1, by omega⟩ : Fin (n + 1)), t e < 1 := fun x hx ↦ by
    rcases mem_union.1 hx with hx | hx <;> obtain ⟨e, -, rfl⟩ := mem_image.1 hx <;> rwa [hslab]
  have hz1 : (0 : Fin (n + 1)) ≠ ⟨a + 1, by omega⟩ := fun h ↦ by
    have := congrArg Fin.val h
    simp at this
  have hz2 : (0 : Fin (n + 1)) ≠ ⟨a + 2, by omega⟩ := fun h ↦ by
    have := congrArg Fin.val h
    simp at this
  have hmean := mean_insertion (S := torusSet (timeSides L n)) ht0 hsign hflip
    (disjoint_signCells_flipCells _ _ _ _ _ _ _ _)
  refine hmean.trans ?_
  -- the numerator
  set S := stepMatrix L κ b J s with hS
  let G : ℕ → Finset ((ZMod L × ZMod L) × Bool) := fun i ↦
    if i = 0 then G₀ else if i = a + 2 then G₁ else ∅
  let F : ℕ → Finset ((ZMod L × ZMod L) × Bool) := fun i ↦
    if i = 0 then F₀ else if i = a + 1 then F₁ else ∅
  have hG : ∀ i, i ≠ 0 → i ≠ a + 2 → G i = ∅ := fun i h h' ↦ by simp [G, h, h']
  have hF : ∀ i, i ≠ 0 → i ≠ a + 1 → F i = ∅ := fun i h h' ↦ by simp [F, h, h']
  have hd1 : (diagonal (signProduct (L := L) ∅) : Matrix 𝒞 𝒞 ℝ) = 1 := by
    rw [signProduct_empty]
    exact diagonal_one
  have hf1 : flipMatrix (flipOn (L := L) ∅) = 1 := by rw [flipOn_empty, map_one]
  have h1 := trace_insertions (L := L) hL hn0 hκ b J s G F
  have hw : ((List.range (n + 1)).map fun i ↦ diagonal (signProduct (G i)) *
      (S * flipMatrix (flipOn (F i)))).prod = wordMatrix S G₀ F₀ G₁ F₁ a r :=
    prod_range_word (diagonal (signProduct G₀) * (S * flipMatrix (flipOn F₀)))
      (S * flipMatrix (flipOn F₁)) (diagonal (signProduct G₁) * S) S a r (by simp [G, F])
        (by simp [G, F, hd1]) (by simp [G, F, hf1]) fun i h h' h'' ↦ by
          rw [hG i h h'', hF i h h', hd1, hf1, Matrix.one_mul, Matrix.mul_one]
  rw [← hS, hw] at h1
  -- the denominator
  have h2 := trace_step_pow (L := L) hL hn0 κ b J s fun _ ↦ 1
  have h3 : (diagonal fun _ ↦ 1 : Matrix 𝒞 𝒞 ℝ) = 1 := diagonal_one
  rw [h3, Matrix.one_mul] at h2
  simp only [one_mul] at h2
  have h4 : ∀ f : Fin (n + 1) → ℝ, ∀ i₁ : Fin (n + 1), 0 ≠ i₁ → (∀ z, z ≠ 0 → z ≠ i₁ → f z = 1) →
      ∏ z, f z = f 0 * f i₁ := fun f i₁ hi hf ↦ by
    rw [← prod_subset (subset_univ {0, i₁}) fun z _ hz ↦ hf z (fun h ↦ hz (by simp [h]))
      fun h ↦ hz (by simp [h]), prod_pair hi]
  have h5 : ∀ σ : TorusLink (timeSides L n) → ℤˣ,
      ∏ z : Fin (n + 1), ∏ e ∈ G z, spin (torusSet (timeSides L n) (spaceCell z e)) σ =
        ∏ e ∈ signCells G₀ G₁ 0 (⟨a + 2, by omega⟩ : Fin (n + 1)),
          spin (torusSet (timeSides L n) e) σ := fun σ ↦ by
    rw [prod_signCells hz2 fun e ↦ spin (torusSet (timeSides L n) e) σ,
      h4 _ ⟨a + 2, by omega⟩ hz2 fun z hz hz' ↦ by
        rw [hG z (fun h ↦ hz (Fin.ext h)) fun h ↦ hz' (Fin.ext h), prod_empty]]
    simp [G]
  have h6 : ∀ σ : TorusLink (timeSides L n) → ℤˣ,
      ∏ z : Fin (n + 1), ∏ e ∈ F z, reversal (Real.exp (-(2 * κ)))
        (spin (torusSet (timeSides L n) (slabCell z e)) σ) =
        ∏ e ∈ flipCells F₀ F₁ 0 (⟨a + 1, by omega⟩ : Fin (n + 1)),
          (1 - t e * spin (torusSet (timeSides L n) e) σ) /
            (1 + t e * spin (torusSet (timeSides L n) e) σ) := fun σ ↦ by
    rw [prod_flipCells hz1 fun e ↦ (1 - t e * spin (torusSet (timeSides L n) e) σ) /
      (1 + t e * spin (torusSet (timeSides L n) e) σ),
      h4 _ ⟨a + 1, by omega⟩ hz1 fun z hz hz' ↦ by
        rw [hF z (fun h ↦ hz (Fin.ext h)) fun h ↦ hz' (Fin.ext h), prod_empty]]
    simp only [hslab]
    simp [F, reversal]
  simp only [h5, h6] at h1
  change _ = _ / (S ^ (n + 1)).trace
  rw [h1, hS, stepMatrix, h2, mul_div_mul_left _ _ (pow_pos (stepConstant_pos _ _ _ _) _).ne']
  simp only [coupledWeight_reversed ht0 hflip]
  rfl

/-! ### The limit of small time steps -/

theorem transpose_flipMatrix (c : 𝒞) : (flipMatrix c)ᵀ = flipMatrix c := by
  ext g g'
  rw [transpose_apply, flipMatrix_apply, flipMatrix_apply]
  have hc : c * c = 1 := funext fun _ ↦ Int.units_mul_self _
  refine if_congr ⟨?_, ?_⟩ rfl rfl <;> rintro rfl <;> rw [mul_assoc, hc, mul_one]

/-- The transpose of `Π_{e ∈ G} Z_e Π_{e ∈ F} X_e` is `Π_{e ∈ F} X_e Π_{e ∈ G} Z_e`. -/
theorem transpose_localMatrix (G F : Finset ((ZMod L × ZMod L) × Bool)) :
    (localMatrix G F)ᵀ = flipMatrix (flipOn F) * diagonal (signProduct G) := by
  rw [localMatrix, transpose_mul, diagonal_transpose, transpose_flipMatrix]

/-- The transfer matrix with the time step `1/(m + 1)`. -/
def fineStep (L : ℕ) [NeZero L] (κ b J s : ℝ) (m : ℕ) :
    Matrix ((ZMod L × ZMod L) × Bool → ℤˣ) ((ZMod L × ZMod L) × Bool → ℤˣ) ℝ :=
  stepMatrix L (1 / ((m : ℝ) + 1) * κ) (1 / ((m : ℝ) + 1) * b) (1 / ((m : ℝ) + 1) * J)
    (1 / ((m : ℝ) + 1) * s)

/-- The step with time `1/(m + 1)` as a product of the exponentials of the diagonal part and of
the part with the flips. -/
theorem fineStep_eq (κ b J s : ℝ) (m : ℕ) : fineStep L κ b J s m =
    NormedSpace.exp ((1 / ((m : ℝ) + 1)) • (diagonal (diagonalPart b s) : Matrix 𝒞 𝒞 ℝ)) *
      NormedSpace.exp ((1 / ((m : ℝ) + 1)) • flipPart κ J) := by
  set δ : ℝ := 1 / ((m : ℝ) + 1)
  have h1 : δ • (diagonal (diagonalPart b s) : Matrix 𝒞 𝒞 ℝ) =
      diagonal (diagonalPart (δ * b) (δ * s)) := by
    rw [← diagonal_smul]
    congr 1
    funext g
    simp only [Pi.smul_apply, diagonalPart, smul_eq_mul]
    ring
  have h2 : δ • flipPart (L := L) κ J = flipPart (δ * κ) (δ * J) := by
    rw [flipPart, flipPart, smul_add, smul_smul, smul_smul]
  rw [h1, h2]
  rfl

/-- One step tends to the identity. -/
theorem tendsto_fineStep (κ b J s : ℝ) :
    Tendsto (fun m ↦ fineStep L κ b J s m) atTop (𝓝 1) := by
  have h0 : Tendsto (fun m : ℕ ↦ 1 / ((m : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have h1 : ∀ A : Matrix 𝒞 𝒞 ℝ, Tendsto (fun m : ℕ ↦ NormedSpace.exp ((1 / ((m : ℝ) + 1)) • A))
      atTop (𝓝 1) := fun A ↦ by
    have h2 := ((NormedSpace.exp_continuous (𝔸 := Matrix 𝒞 𝒞 ℝ)).tendsto _).comp
      (h0.smul_const A)
    rwa [zero_smul, NormedSpace.exp_zero] at h2
  have h2 := (h1 (diagonal (diagonalPart b s))).mul (h1 (flipPart κ J))
  rw [mul_one] at h2
  exact h2.congr fun m ↦ (fineStep_eq κ b J s m).symm

/-- The product of the `T (m + 1)` steps of the time `T` tends to the exponential of `-T H`, up to a
constant in `H`. -/
theorem tendsto_fineStep_pow (κ b J s : ℝ) (T : ℕ) :
    Tendsto (fun m ↦ fineStep L κ b J s m ^ (T * (m + 1))) atTop
      (𝓝 (NormedSpace.exp ((T : ℝ) • (diagonal (diagonalPart b s) + flipPart (L := L) κ J)))) := by
  have h1 := (tendsto_trotter_real (diagonal (diagonalPart b s)) (flipPart (L := L) κ J)).pow T
  have h2 : NormedSpace.exp (diagonal (diagonalPart b s) + flipPart (L := L) κ J) ^ T =
      NormedSpace.exp ((T : ℝ) • (diagonal (diagonalPart b s) + flipPart (L := L) κ J)) := by
    rw [← Matrix.exp_nsmul, Nat.cast_smul_eq_nsmul]
  rw [h2] at h1
  exact h1.congr fun m ↦ by rw [← pow_mul, mul_comm, fineStep_eq]

/-- The limit is the same for `T (m + 1) - j` steps, `j` fixed and `T > 0`. -/
theorem tendsto_fineStep_pow_sub (κ b J s : ℝ) {T : ℕ} (hT : 0 < T) (j : ℕ) :
    Tendsto (fun m ↦ fineStep L κ b J s m ^ (T * (m + 1) - j)) atTop
      (𝓝 (NormedSpace.exp ((T : ℝ) • (diagonal (diagonalPart b s) + flipPart (L := L) κ J)))) := by
  -- the inverse of a step
  set A : Matrix 𝒞 𝒞 ℝ := diagonal (diagonalPart b s)
  set B : Matrix 𝒞 𝒞 ℝ := flipPart κ J
  set R : ℕ → Matrix 𝒞 𝒞 ℝ := fun m ↦ NormedSpace.exp (-((1 / ((m : ℝ) + 1)) • B)) *
    NormedSpace.exp (-((1 / ((m : ℝ) + 1)) • A)) with hR
  have hinv : ∀ X : Matrix 𝒞 𝒞 ℝ, NormedSpace.exp X * NormedSpace.exp (-X) = 1 := fun X ↦ by
    rw [← Matrix.exp_add_of_commute _ _ (Commute.neg_right (Commute.refl X)), add_neg_cancel,
      NormedSpace.exp_zero]
  have hSR : ∀ m, fineStep L κ b J s m * R m = 1 := fun m ↦ by
    rw [fineStep_eq, hR]
    dsimp only
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (NormedSpace.exp ((1 / ((m : ℝ) + 1)) • B)), hinv,
      Matrix.one_mul, hinv]
  have h0 : Tendsto (fun m : ℕ ↦ 1 / ((m : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have h1 : ∀ X : Matrix 𝒞 𝒞 ℝ, Tendsto (fun m : ℕ ↦
      NormedSpace.exp (-((1 / ((m : ℝ) + 1)) • X))) atTop (𝓝 1) := fun X ↦ by
    have h2 := ((NormedSpace.exp_continuous (𝔸 := Matrix 𝒞 𝒞 ℝ)).tendsto _).comp
      (h0.smul_const X).neg
    rwa [zero_smul, neg_zero, NormedSpace.exp_zero] at h2
  have hRlim : Tendsto (fun m ↦ R m ^ j) atTop (𝓝 1) := by
    have h2 := ((h1 B).mul (h1 A)).pow j
    rwa [mul_one, one_pow] at h2
  have h2 := (tendsto_fineStep_pow (L := L) κ b J s T).mul hRlim
  rw [mul_one] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop j] with m hm
  have h3 : j ≤ T * (m + 1) := by nlinarith
  have h4 : ∀ i, fineStep L κ b J s m ^ i * R m ^ i = 1 := fun i ↦ by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ, pow_succ', mul_assoc, ← mul_assoc _ (R m) (R m ^ i), hSR, one_mul, ih]
  conv_lhs => rw [← Nat.sub_add_cancel h3, pow_add, mul_assoc, h4, mul_one]

/-- **The limit of two local operators at the distance `T`** in the time `2 T`. -/
theorem tendsto_trace_word (κ b J s : ℝ) {T : ℕ} (hT : 0 < T)
    (G₀ F₀ G₁ F₁ : Finset ((ZMod L × ZMod L) × Bool)) :
    Tendsto (fun m ↦ (wordMatrix (fineStep L κ b J s m) G₀ F₀ G₁ F₁ (T * (m + 1) - 2)
        (T * (m + 1) - 1)).trace / (fineStep L κ b J s m ^ (2 * T * (m + 1))).trace) atTop
      (𝓝 ((localMatrix G₀ F₀ * NormedSpace.exp ((T : ℝ) •
          (chargedMatrix (L := L) κ b J + s • ∑ e, linkZMatrix e)) * (localMatrix G₁ F₁)ᵀ *
        NormedSpace.exp ((T : ℝ) • (chargedMatrix (L := L) κ b J + s • ∑ e, linkZMatrix e))).trace /
        (NormedSpace.exp ((T : ℝ) • (chargedMatrix (L := L) κ b J + s • ∑ e, linkZMatrix e)) *
          NormedSpace.exp ((T : ℝ) •
            (chargedMatrix (L := L) κ b J + s • ∑ e, linkZMatrix e))).trace)) := by
  set A : Matrix 𝒞 𝒞 ℝ := diagonal (diagonalPart b s) with hA
  set B : Matrix 𝒞 𝒞 ℝ := flipPart κ J with hB
  set E := NormedSpace.exp ((T : ℝ) • (A + B)) with hE
  set M := chargedMatrix (L := L) κ b J + s • ∑ e, linkZMatrix e with hM
  -- the constant in the exponent cancels
  set c := κ * Fintype.card ((ZMod L × ZMod L) × Bool) with hc
  have hexp : NormedSpace.exp ((T : ℝ) • M) = Real.exp (-(T * c)) • E := by
    have h1 : NormedSpace.exp ((-(T * c)) • (1 : Matrix 𝒞 𝒞 ℝ)) = Real.exp (-(T * c)) • 1 := by
      rw [smul_one_eq_diagonal, Matrix.exp_diagonal, smul_one_eq_diagonal]
      congr 1
      funext i
      rw [Pi.coe_exp, Real.exp_eq_exp_ℝ]
    rw [hM, chargedMatrix_add_eq, show (T : ℝ) • (A + B - c • (1 : Matrix 𝒞 𝒞 ℝ)) =
      (T : ℝ) • (A + B) + (-(T * c)) • (1 : Matrix 𝒞 𝒞 ℝ) by module,
      Matrix.exp_add_of_commute _ _ ((Commute.one_right _).smul_right _), h1, mul_smul_comm,
      mul_one]
  have hMh : M.IsHermitian := TraceSpectrum.isHermitian_perturbed (isHermitian_chargedMatrix κ b J)
    isHermitian_sum_linkZMatrix s
  have hZM : (NormedSpace.exp ((T : ℝ) • M) * NormedSpace.exp ((T : ℝ) • M)).trace ≠ 0 := by
    rw [← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← add_smul]
    exact (hMh.smul (IsSelfAdjoint.all ((T : ℝ) + T))).trace_exp_pos.ne'
  have hZE : (E * E).trace ≠ 0 := fun h ↦ hZM (by
    rw [hexp, smul_mul_smul_comm, trace_smul, h, smul_zero])
  have h1 : (localMatrix G₀ F₀ * NormedSpace.exp ((T : ℝ) • M) * (localMatrix G₁ F₁)ᵀ *
      NormedSpace.exp ((T : ℝ) • M)).trace /
        (NormedSpace.exp ((T : ℝ) • M) * NormedSpace.exp ((T : ℝ) • M)).trace =
      (localMatrix G₀ F₀ * E * (localMatrix G₁ F₁)ᵀ * E).trace / (E * E).trace := by
    rw [hexp]
    have hw : Real.exp (-(T * c)) ≠ 0 := (Real.exp_pos _).ne'
    generalize Real.exp (-(T * c)) = w at hw
    simp only [mul_smul_comm, smul_mul_assoc, trace_smul, smul_eq_mul]
    rw [mul_div_mul_left _ _ hw, mul_div_mul_left _ _ hw]
  rw [h1, transpose_localMatrix]
  have hS := tendsto_fineStep (L := L) κ b J s
  have hP := fun j ↦ tendsto_fineStep_pow_sub (L := L) κ b J s hT j
  have h2T : 0 < 2 * T := by omega
  have hden := tendsto_fineStep_pow (L := L) κ b J s (2 * T)
  have hEE : NormedSpace.exp (((2 * T : ℕ) : ℝ) • (A + B)) = E * E := by
    rw [hE, ← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← add_smul]
    congr 2
    push_cast
    ring
  rw [← hA, ← hB, hEE] at hden
  have hword := (((((hS.mul_const (flipMatrix (flipOn F₀))).const_mul
    (diagonal (signProduct G₀))).mul (hP 2)).mul (hS.mul_const (flipMatrix (flipOn F₁)))).mul
      (hS.const_mul (diagonal (signProduct G₁)))).mul (hP 1)
  have hc2 : Continuous fun M : Matrix 𝒞 𝒞 ℝ ↦ M.trace := continuous_id.matrix_trace
  have hnum := (hc2.tendsto _).comp hword
  refine Tendsto.div (hnum.mono_right (congrArg 𝓝 ?_).le) ((hc2.tendsto _).comp hden) hZE
  rw [one_mul, one_mul, mul_one, localMatrix]
  simp only [mul_assoc]
  rfl

/-! ### The variance -/

/-- **One local operator as a function of cells**: factors `Z_e`, `e ∈ G`, at the time `z` and
flips `X_e`, `e ∈ F`, in the slab after the time `y`. -/
def localInsertion (t : (TorusVertex (timeSides L n) × Fin 3) ⊕ TorusLink (timeSides L n) → ℝ)
    (G F : Finset ((ZMod L × ZMod L) × Bool)) (z y : Fin (n + 1)) :
    Finset ((TorusVertex (timeSides L n) × Fin 3) ⊕ TorusLink (timeSides L n)) → ℝ :=
  insertion t (G.image (spaceCell z)) (F.image (slabCell y))

/-- The function that represents two operators at different times is the product of the two
functions `localInsertion`. -/
theorem insertion_eq_mul
    (t : (TorusVertex (timeSides L n) × Fin 3) ⊕ TorusLink (timeSides L n) → ℝ)
    (G₀ F₀ G₁ F₁ : Finset ((ZMod L × ZMod L) × Bool)) {z z' y y' : Fin (n + 1)} (hz : z ≠ z')
    (hy : y ≠ y') (O : Finset ((TorusVertex (timeSides L n) × Fin 3) ⊕ TorusLink (timeSides L n))) :
    insertion t (signCells G₀ G₁ z z') (flipCells F₀ F₁ y y') O =
      localInsertion t G₀ F₀ z y O * localInsertion t G₁ F₁ z' y' O := by
  rw [insertion, prod_signCells hz fun e ↦ openFactor t e O,
    prod_flipCells hy fun e ↦ closedFactor t e O, localInsertion, localInsertion, insertion,
    insertion, prod_image fun _ _ _ _ h' ↦ (spaceCell_injective h').2,
    prod_image fun _ _ _ _ h' ↦ (spaceCell_injective h').2,
    prod_image fun _ _ _ _ h' ↦ (slabCell_injective h').2,
    prod_image fun _ _ _ _ h' ↦ (slabCell_injective h').2]
  ring

theorem localInsertion_empty
    (t : (TorusVertex (timeSides L n) × Fin 3) ⊕ TorusLink (timeSides L n) → ℝ)
    (z y : Fin (n + 1)) : localInsertion t ∅ ∅ z y = fun _ ↦ 1 := funext fun O ↦ by
  simp [localInsertion, insertion]

/-- The couplings with the time step `1/(m + 1)` on the torus. -/
def gridCoupling (L n : ℕ) (κ b J s : ℝ) (m : ℕ) :
    (TorusVertex (timeSides L n) × Fin 3) ⊕ TorusLink (timeSides L n) → ℝ :=
  cellCoupling (plaqCoupling (1 / ((m : ℝ) + 1) * κ) (1 / ((m : ℝ) + 1) * b))
    (linkCoupling (1 / ((m : ℝ) + 1) * J) (1 / ((m : ℝ) + 1) * s))

/-- **Two local operators at the distance of `N` steps in a time of `2 N` steps.** -/
theorem mean_localInsertion_eq (hL : 1 < L) {κ b J s : ℝ} (hκ : 0 < κ) (hb : 0 ≤ b) (hJ : 0 ≤ J)
    (hs : 0 < s) (G₀ F₀ G₁ F₁ : Finset ((ZMod L × ZMod L) × Bool)) (m : ℕ) {N : ℕ} (hN : 2 ≤ N)
    (hn : n + 1 = 2 * N) :
    SpinClusters.mean (torusSet (timeSides L n)) (couplingProb (gridCoupling L n κ b J s m))
      (fun O ↦ localInsertion (gridCoupling L n κ b J s m) G₀ F₀ 0 0 O *
        localInsertion (gridCoupling L n κ b J s m) G₁ F₁ ⟨N, by omega⟩ ⟨N - 1, by omega⟩ O) =
      (wordMatrix (fineStep L κ b J s m) G₀ F₀ G₁ F₁ (N - 2) (N - 1)).trace /
        (fineStep L κ b J s m ^ (2 * N)).trace := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' hN
  obtain rfl : n = a + (a + 1) + 2 := by omega
  have hm : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
  have h1 := mean_insertion_eq (L := L) hL (mul_pos hm hκ) (mul_nonneg hm.le hb)
    (mul_nonneg hm.le hJ) (mul_pos hm hs) G₀ F₀ G₁ F₁ a (a + 1)
  have hz : (0 : Fin (a + (a + 1) + 2 + 1)) ≠ ⟨a + 2, by omega⟩ := fun h ↦ by
    have := congrArg Fin.val h
    simp at this
  have hy : (0 : Fin (a + (a + 1) + 2 + 1)) ≠ ⟨a + 1, by omega⟩ := fun h ↦ by
    have := congrArg Fin.val h
    simp at this
  have h2 := funext fun O ↦ insertion_eq_mul (gridCoupling L (a + (a + 1) + 2) κ b J s m)
    G₀ F₀ G₁ F₁ hz hy O
  rw [gridCoupling] at h2
  rw [h2] at h1
  rw [show 2 * (a + 2) = a + (a + 1) + 3 by ring]
  exact h1

/-- **The variance of a local operator at two times** is at most every number that bounds, for
infinitely many time steps, the covariance of the two insertions in the random clusters. -/
theorem variance_le (hL : 1 < L) {κ b J s : ℝ} (hκ : 0 < κ) (hb : 0 ≤ b) (hJ : 0 ≤ J)
    (hs : 0 < s) (G F : Finset ((ZMod L × ZMod L) × Bool)) {T : ℕ} (hT : 0 < T) {ε : ℝ}
    (h : ∃ᶠ m : ℕ in atTop, ∀ (n : ℕ) (hn : n + 1 = 2 * (T * (m + 1))) (_ : 0 < T * (m + 1)),
      SpinClusters.mean (torusSet (timeSides L n)) (couplingProb (gridCoupling L n κ b J s m))
        (fun O ↦ localInsertion (gridCoupling L n κ b J s m) G F 0 0 O *
          localInsertion (gridCoupling L n κ b J s m) G F ⟨T * (m + 1), by omega⟩
            ⟨T * (m + 1) - 1, by omega⟩ O) -
      SpinClusters.mean (torusSet (timeSides L n)) (couplingProb (gridCoupling L n κ b J s m))
          (localInsertion (gridCoupling L n κ b J s m) G F 0 0) *
        SpinClusters.mean (torusSet (timeSides L n)) (couplingProb (gridCoupling L n κ b J s m))
          (localInsertion (gridCoupling L n κ b J s m) G F ⟨T * (m + 1), by omega⟩
            ⟨T * (m + 1) - 1, by omega⟩) ≤ ε) :
    (localMatrix G F * NormedSpace.exp ((T : ℝ) •
          (chargedMatrix (L := L) κ b J + s • ∑ e, linkZMatrix e)) * (localMatrix G F)ᵀ *
        NormedSpace.exp ((T : ℝ) • (chargedMatrix (L := L) κ b J + s • ∑ e, linkZMatrix e))).trace /
        (NormedSpace.exp ((T : ℝ) • (chargedMatrix (L := L) κ b J + s • ∑ e, linkZMatrix e)) *
          NormedSpace.exp ((T : ℝ) •
            (chargedMatrix (L := L) κ b J + s • ∑ e, linkZMatrix e))).trace -
      ((localMatrix G F * (NormedSpace.exp ((T : ℝ) •
          (chargedMatrix (L := L) κ b J + s • ∑ e, linkZMatrix e)) *
        NormedSpace.exp ((T : ℝ) •
          (chargedMatrix (L := L) κ b J + s • ∑ e, linkZMatrix e)))).trace /
        (NormedSpace.exp ((T : ℝ) • (chargedMatrix (L := L) κ b J + s • ∑ e, linkZMatrix e)) *
          NormedSpace.exp ((T : ℝ) •
            (chargedMatrix (L := L) κ b J + s • ∑ e, linkZMatrix e))).trace) ^ 2 ≤ ε := by
  set M := chargedMatrix (L := L) κ b J + s • ∑ e, linkZMatrix e with hM
  set E := NormedSpace.exp ((T : ℝ) • M) with hE
  have h1 : localMatrix (L := L) ∅ ∅ = 1 := by
    rw [localMatrix, signProduct_empty, flipOn_empty, map_one, mul_one]
    exact diagonal_one
  have hMt : Mᵀ = M := by
    have h2 : M.IsHermitian := TraceSpectrum.isHermitian_perturbed (isHermitian_chargedMatrix κ b J)
      isHermitian_sum_linkZMatrix s
    rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at h2
  have hEt : Eᵀ = E := by rw [hE, ← Matrix.exp_transpose, transpose_smul, hMt]
  have l1 := tendsto_trace_word (L := L) κ b J s hT G F G F
  have l2 := tendsto_trace_word (L := L) κ b J s hT G F ∅ ∅
  have l3 := tendsto_trace_word (L := L) κ b J s hT ∅ ∅ G F
  rw [← hM, ← hE] at l1 l2 l3
  rw [h1, transpose_one, mul_one, mul_assoc] at l2
  rw [h1, one_mul, show (E * (localMatrix G F)ᵀ * E).trace = (localMatrix G F * (E * E)).trace by
    rw [← trace_transpose, transpose_mul, transpose_mul, transpose_transpose, hEt, trace_mul_comm,
      mul_assoc]] at l3
  rw [sq]
  refine le_of_tendsto_of_frequently (l1.sub (l2.mul l3)) ?_
  refine (h.and_eventually (eventually_ge_atTop 1)).mono fun m ⟨hm, hm1⟩ ↦ ?_
  have hN : 2 ≤ T * (m + 1) := by nlinarith
  have hn : 2 * (T * (m + 1)) - 1 + 1 = 2 * (T * (m + 1)) := by omega
  have h2 := hm _ hn (by omega)
  have e1 := mean_localInsertion_eq hL hκ hb hJ hs G F G F m hN hn
  have e2 := mean_localInsertion_eq hL hκ hb hJ hs G F ∅ ∅ m hN hn
  have e3 := mean_localInsertion_eq hL hκ hb hJ hs ∅ ∅ G F m hN hn
  simp only [localInsertion_empty, mul_one, one_mul] at e2 e3
  rw [e1, e2, e3] at h2
  simpa only [← mul_assoc] using h2

/-! ### The size of the insertions -/

/-- **The mean absolute value of a local insertion** is at most `3` to the power of the number of
factors, for every law that has the couplings of the model at the cells of the insertion. -/
theorem mean_abs_localInsertion_le {κ b J s : ℝ} (hκ : 0 < κ) (hb : 0 ≤ b) (hJ : 0 ≤ J)
    (hs : 0 < s) (m : ℕ) (G F : Finset ((ZMod L × ZMod L) × Bool)) (z y : Fin (n + 1))
    {p : (TorusVertex (timeSides L n) × Fin 3) ⊕ TorusLink (timeSides L n) → ℝ}
    (hp : ∀ e, 0 ≤ p e) (hp1 : ∀ e, p e ≤ 1)
    (hpG : ∀ e ∈ G, p (spaceCell z e) = couplingProb (gridCoupling L n κ b J s m) (spaceCell z e))
    (hpF : ∀ e ∈ F, p (slabCell y e) = couplingProb (gridCoupling L n κ b J s m) (slabCell y e)) :
    SpinClusters.mean (torusSet (timeSides L n)) p
      (fun O ↦ |localInsertion (gridCoupling L n κ b J s m) G F z y O|) ≤
        3 ^ (G.card + F.card) := by
  have hm : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
  set t := gridCoupling L n κ b J s m with ht
  have ht0 : ∀ e, 0 ≤ t e ∧ t e ≤ 1 := by
    rintro (⟨x, k⟩ | ⟨x, i⟩)
    exacts [plaqCoupling_mem (mul_nonneg hm.le hκ.le) (mul_nonneg hm.le hb) k,
      linkCoupling_mem (mul_nonneg hm.le hJ) (mul_nonneg hm.le hs.le) i]
  have hslab : ∀ e : (ZMod L × ZMod L) × Bool,
      t (slabCell y e) = Real.exp (-(2 * (1 / ((m : ℝ) + 1) * κ))) := fun ⟨v, d⟩ ↦ by
    cases d <;> rfl
  have hspace : ∀ e : (ZMod L × ZMod L) × Bool,
      t (spaceCell z e) = Real.tanh (1 / ((m : ℝ) + 1) * s) := fun ⟨v, d⟩ ↦ by cases d <;> rfl
  have h1 := mean_abs_insertion_le (S := torusSet (timeSides L n)) (t := t) hp hp1
    (I := G.image (spaceCell z)) (I' := F.image (slabCell y)) (by
      have := disjoint_signCells_flipCells (n := n) G ∅ F ∅ z z y y
      simpa [signCells, flipCells] using this) (fun e _ ↦ ht0 e) (fun x hx ↦ by
      rcases mem_union.1 hx with hx | hx <;> obtain ⟨e, he, rfl⟩ := mem_image.1 hx
      exacts [hpG e he, hpF e he]) (fun x hx ↦ by
      obtain ⟨e, -, rfl⟩ := mem_image.1 hx
      rw [hspace]
      exact GroupElement.tanh_pos (mul_pos hm hs)) fun x hx ↦ by
      obtain ⟨e, -, rfl⟩ := mem_image.1 hx
      rw [hslab]
      exact Real.exp_lt_one_iff.2 (by linarith [mul_pos hm hκ])
  rwa [card_image_of_injective _ fun _ _ h ↦ (spaceCell_injective h).2,
    card_image_of_injective _ fun _ _ h ↦ (slabCell_injective h).2] at h1

/-- A local insertion depends on its cells only. -/
theorem localInsertion_congr
    (t : (TorusVertex (timeSides L n) × Fin 3) ⊕ TorusLink (timeSides L n) → ℝ)
    {G F : Finset ((ZMod L × ZMod L) × Bool)} {z y : Fin (n + 1)}
    {O O' : Finset ((TorusVertex (timeSides L n) × Fin 3) ⊕ TorusLink (timeSides L n))}
    (hG : ∀ e ∈ G, spaceCell z e ∈ O ↔ spaceCell z e ∈ O')
    (hF : ∀ e ∈ F, slabCell y e ∈ O ↔ slabCell y e ∈ O') :
    localInsertion t G F z y O = localInsertion t G F z y O' := by
  rw [localInsertion, insertion, insertion]
  refine congrArg₂ _ (prod_congr rfl fun x hx ↦ ?_) (prod_congr rfl fun x hx ↦ ?_)
  · obtain ⟨e, he, rfl⟩ := mem_image.1 hx
    exact if_congr (hG e he) rfl rfl
  · obtain ⟨e, he, rfl⟩ := mem_image.1 hx
    exact if_congr (hF e he) rfl rfl

end LGT.Z2

end
