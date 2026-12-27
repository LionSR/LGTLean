/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.AbelianClusterTraces
import LGTLean.Examples.IsingTwoTimes
import LGTLean.Net.TorusInsertion

/-!
# Traces with local operators as means of insertions in random clusters

`G` is a finite abelian group, on the links of the `L × L` torus. A character `u_e` and an element
`f_e` for every link give the operator `X(u, f)`: the shift of the configuration by `f` and then the
multiplication with `Π_e u_e(g_e)` (`LGT.AbelianFields.insMatrix`).

* `LGT.AbelianFields.trace_insertions`: **the trace of a product of such operators and time steps,
  divided by the trace without them, is the mean of one insertion in the sense of
  `LGTLean/Net/ShellInsertion.lean`**, in the random clusters of the Hamiltonian. The characters
  multiply the configurations (`LGT.AbelianFields.pathChar`), and the shifts change the conditions
  at the plaquettes and links of their time step (`LGT.AbelianFields.shiftCond`).
-/

open Finset Matrix Filter Topology
open scoped Matrix.Norms.Operator

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.AbelianFields

open AbelianDuality AbelianPotts GroupElement PottsTrace Z2

variable {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G] {L : ℕ} [NeZero L] {n : ℕ}

local notation "𝓛" => CubicCells.TorusLink (timeSides L n)

/-! ### The operators -/

/-- The product of the characters `u_e` of the links. -/
def linkPhase (u : TorusLink L L → Dual G) (g : TorusLink L L → G) : ℂ := ∏ e, chr (u e) (g e)

theorem linkPhase_mul (u : TorusLink L L → Dual G) (g g' : TorusLink L L → G) :
    linkPhase u (g * g') = linkPhase u g * linkPhase u g' := by
  simp only [linkPhase, Pi.mul_apply, chr_mul, prod_mul_distrib]

theorem linkPhase_one (g : TorusLink L L → G) : linkPhase (1 : TorusLink L L → Dual G) g = 1 := by
  simp [linkPhase]

/-- **The operator `X(u, f)`**: a shift and a character. -/
def insMatrix (u : TorusLink L L → Dual G) (f : TorusLink L L → G) :
    Matrix (TorusLink L L → G) (TorusLink L L → G) ℂ :=
  .of fun g g' ↦ if g' = g * f then linkPhase u g else 0

theorem insMatrix_one : insMatrix (L := L) (G := G) 1 1 = 1 := by
  ext g g'
  simp only [insMatrix, of_apply, linkPhase_one, mul_one, Matrix.one_apply, eq_comm]

theorem insMatrix_mul_apply (u : TorusLink L L → Dual G) (f : TorusLink L L → G)
    (M : Matrix (TorusLink L L → G) (TorusLink L L → G) ℂ) (g g' : TorusLink L L → G) :
    (insMatrix u f * M) g g' = linkPhase u g * M (g * f) g' := by
  rw [Matrix.mul_apply]
  simp only [insMatrix, of_apply, ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]

/-! ### The insertion -/

/-- The time of a vertex. -/
def timeOf (x : CubicCells.TorusVertex (timeSides L n)) : Fin (n + 1) := x 2

/-- A configuration of space, placed at the time `z`. -/
def sliceLift (z : Fin (n + 1)) (f : TorusLink L L → G) : 𝓛 → Additive G := fun l ↦
  if timeOf l.1 = z then match l with
    | (x, 0) => .ofMul (f ((x 0, x 1), false))
    | (x, 1) => .ofMul (f ((x 0, x 1), true))
    | (_, 2) => 0
  else 0

theorem spacePart_add_sliceLift (σ : 𝓛 → Additive G) (z z' : Fin (n + 1))
    (f : TorusLink L L → G) : spacePart' (σ + sliceLift z f) z' =
      if z' = z then spacePart' σ z' * f else spacePart' σ z' := by
  funext ⟨v, d⟩
  by_cases h : z' = z
  · rw [ite_eq_left h]
    have ht : timeOf (atTime v z' : CubicCells.TorusVertex (timeSides L n)) = z := h
    cases d
    · change (σ (atTime v z', 0) + (if timeOf (L := L) (n := n) (atTime v z') = z then
        Additive.ofMul (f (v, false)) else 0)).toMul = _
      rw [ite_eq_left ht]
      rfl
    · change (σ (atTime v z', 1) + (if timeOf (L := L) (n := n) (atTime v z') = z then
        Additive.ofMul (f (v, true)) else 0)).toMul = _
      rw [ite_eq_left ht]
      rfl
  · rw [ite_eq_right h]
    have h2 : ∀ i, sliceLift z f (atTime v z', i) = 0 := fun i ↦ ite_eq_right h
    simp only [spacePart', Pi.add_apply, h2, add_zero]

theorem timePart_add_sliceLift (σ : 𝓛 → Additive G) (z z' : Fin (n + 1))
    (f : TorusLink L L → G) : timePart' (σ + sliceLift z f) z' = timePart' σ z' := by
  funext v
  have h1 : sliceLift z f (atTime v z', 2) = 0 := by
    unfold sliceLift
    split_ifs <;> rfl
  simp only [timePart', Pi.add_apply, h1, add_zero]

/-- The time of a plaquette or a link. -/
def cellTime : (CubicCells.TorusVertex (timeSides L n) × Fin 3) ⊕ 𝓛 → Fin (n + 1)
  | .inl p => timeOf p.1
  | .inr l => timeOf l.1

/-- **The changed conditions** for the shifts `s z` at the times `z`. -/
def shiftCond (s : ℕ → TorusLink L L → G)
    (c : (CubicCells.TorusVertex (timeSides L n) × Fin 3) ⊕ 𝓛) : Additive G :=
  -CubicCells.torusHom (timeSides L n) (Additive G) c
    (sliceLift (cellTime c) (s (cellTime c : Fin (n + 1))))

theorem torusHom_eq_shiftCond_iff (s : ℕ → TorusLink L L → G) (σ : 𝓛 → Additive G)
    (c : (CubicCells.TorusVertex (timeSides L n) × Fin 3) ⊕ 𝓛) :
    CubicCells.torusHom (timeSides L n) (Additive G) c σ = shiftCond s c ↔
      σ + sliceLift (cellTime c) (s (cellTime c : Fin (n + 1))) ∈
        CubicCells.torusConstraint (Additive G) c := by
  rw [← CubicCells.torusHom_eq_zero_iff, map_add, shiftCond, eq_neg_iff_add_eq_zero]

variable (L n) in
/-- **The character of the configurations** for the characters `u z` at the times `z`. -/
def pathChar (u : ℕ → TorusLink L L → Dual G) : AddChar (𝓛 → Additive G) ℂ where
  toFun σ := ∏ z : Fin (n + 1), linkPhase (u z) (spacePart' σ z)
  map_zero_eq_one' := prod_eq_one fun z _ ↦ by
    have : spacePart' (0 : 𝓛 → Additive G) z = 1 := rfl
    simp [this, linkPhase]
  map_add_eq_mul' σ σ' := by
    rw [← prod_mul_distrib]
    exact prod_congr rfl fun z _ ↦ linkPhase_mul (u z) (spacePart' σ z) (spacePart' σ' z)

theorem pathChar_apply (u : ℕ → TorusLink L L → Dual G) (σ : 𝓛 → Additive G) :
    pathChar L n u σ = ∏ z : Fin (n + 1), linkPhase (u z) (spacePart' σ z) := rfl

open scoped Classical in
/-- **One product over the plaquettes and links**, with changed conditions. -/
theorem prod_cellFactor_shift (hn : 0 < n) (a b J h : ℝ) (s : ℕ → TorusLink L L → G)
    (σ : 𝓛 → Additive G) :
    ∏ c, cellFactor (L := L) (n := n) (Fintype.card G) a b J h
      (if CubicCells.torusHom (timeSides L n) (Additive G) c σ = shiftCond s c then 1 else 0) c =
        ∏ z : Fin (n + 1), stepDiagonal b h (spacePart' σ z * s z) *
          (siteKernel (ZMod L × ZMod L) G J 1 (timePart' σ z) * siteKernel (TorusLink L L) G a
            (gaugeAct (Λ := rectangularTorus L L) (timePart' σ z) (spacePart' σ z * s z))
              (spacePart' σ (z + 1))) := by
  rw [prod_cells_eq]
  refine prod_congr rfl fun z _ ↦ ?_
  have hz : z + 1 ≠ z := fun h1 ↦ by
    have h2 := Fin.one_eq_zero_iff.1 (add_eq_left.1 h1)
    omega
  have h1 := prod_step_cellFactor a b J h (σ + sliceLift z (s z)) z
  rw [spacePart_add_sliceLift, spacePart_add_sliceLift, timePart_add_sliceLift, ite_eq_left rfl,
    ite_eq_right hz] at h1
  rw [← h1]
  refine prod_congr rfl fun v _ ↦ ?_
  congr 1
  · refine prod_congr rfl fun i _ ↦ ?_
    congr 1
    exact if_congr (torusHom_eq_shiftCond_iff s σ (.inl (atTime v z, i))) rfl rfl
  · refine prod_congr rfl fun i _ ↦ ?_
    congr 1
    exact if_congr (torusHom_eq_shiftCond_iff s σ (.inr (atTime v z, i))) rfl rfl

/-- A step with complex entries. -/
def stepC (G : Type*) [CommGroup G] [Fintype G] [DecidableEq G] (L : ℕ) [NeZero L]
    (a b J h : ℝ) : Matrix (TorusLink L L → G) (TorusLink L L → G) ℂ :=
  (stepMatrix G L a b J h).map ((↑) : ℝ → ℂ)

/-- The product of the operators and the steps, in the order of the time. -/
def insProduct (u : ℕ → TorusLink L L → Dual G) (s : ℕ → TorusLink L L → G)
    (S : Matrix (TorusLink L L → G) (TorusLink L L → G) ℂ) (n : ℕ) :
    Matrix (TorusLink L L → G) (TorusLink L L → G) ℂ :=
  ((List.range (n + 1)).map fun i ↦ insMatrix (u i) (s i) * S).prod

open scoped Classical in
theorem trace_insProduct {a b J h r : ℝ} (hn : 0 < n) (ha : 0 < a) (hb : 0 < b) (hJ : 0 < J)
    (hh : 0 ≤ h) (hr : 0 < r) (u : ℕ → TorusLink L L → Dual G) (s : ℕ → TorusLink L L → G) :
    ((∏ c, cellConst (L := L) (n := n) (Fintype.card G) a b J h r c : ℝ) : ℂ) *
      (insProduct u s (stepC G L (a / r) (b / r) (J / r) (h / r)) n).trace =
        ∑ σ : 𝓛 → Additive G, pathChar L n u σ *
          ∏ c, (((if CubicCells.torusHom (timeSides L n) (Additive G) c σ = shiftCond s c then
            torusProb (Fintype.card G) a b J h r c else 0) +
              (1 - torusProb (Fintype.card G) a b J h r c) : ℝ) : ℂ) := by
  have hq : (0 : ℝ) < Fintype.card G := Nat.cast_pos.2 Fintype.card_pos
  have h1 : ∀ σ : 𝓛 → Additive G, ∏ c, ((if CubicCells.torusHom (timeSides L n) (Additive G) c σ =
      shiftCond s c then torusProb (Fintype.card G) a b J h r c else 0) +
        (1 - torusProb (Fintype.card G) a b J h r c)) =
      (∏ c, cellConst (L := L) (n := n) (Fintype.card G) a b J h r c) *
        ∏ z : Fin (n + 1), stepDiagonal (b / r) (h / r) (spacePart' σ z * s z) *
          (siteKernel (ZMod L × ZMod L) G (J / r) 1 (timePart' σ z) *
            siteKernel (TorusLink L L) G (a / r)
              (gaugeAct (Λ := rectangularTorus L L) (timePart' σ z) (spacePart' σ z * s z))
                (spacePart' σ (z + 1))) := fun σ ↦ by
    rw [← prod_cellFactor_shift hn, ← prod_mul_distrib]
    exact prod_congr rfl fun c _ ↦ weight_eq_cellFactor hq ha hb hJ hh hr _ c
  simp only [← Complex.ofReal_prod, h1]
  rw [insProduct, Ising.trace_prod_range, ← Equiv.sum_comp (groupPathEquiv G L n).symm,
    Fintype.sum_prod_type, mul_sum]
  refine sum_congr rfl fun g _ ↦ ?_
  have h2 : ∀ i : Fin (n + 1), (insMatrix (u i) (s i) *
      stepC G L (a / r) (b / r) (J / r) (h / r)) (g i) (g (i + 1)) =
        ∑ k : ZMod L × ZMod L → G, linkPhase (u i) (g i) *
          ((stepDiagonal (b / r) (h / r) (g i * s i) * (siteKernel (ZMod L × ZMod L) G (J / r) 1 k *
            siteKernel (TorusLink L L) G (a / r)
              (gaugeAct (Λ := rectangularTorus L L) k (g i * s i)) (g (i + 1))) : ℝ) : ℂ) :=
    fun i ↦ by
      rw [insMatrix_mul_apply, stepC, Matrix.map_apply, stepMatrix_apply, Complex.ofReal_sum,
        mul_sum]
  simp only [h2]
  rw [prod_univ_sum, Fintype.piFinset_univ, mul_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  have h3 := (groupPathEquiv G L n).apply_symm_apply (g, k)
  have h4 : spacePart' ((groupPathEquiv G L n).symm (g, k)) = g := congrArg Prod.fst h3
  have h5 : timePart' ((groupPathEquiv G L n).symm (g, k)) = k := congrArg Prod.snd h3
  rw [pathChar_apply, h4, h5, prod_mul_distrib, Complex.ofReal_mul, Complex.ofReal_prod univ fun z :
    Fin (n + 1) ↦ stepDiagonal (b / r) (h / r) (g z * s z) * _]
  ring

/-- **Traces with local operators are means of insertions.** -/
theorem trace_insertions {a b J h r : ℝ} (hn : 0 < n) (ha : 0 < a) (hb : 0 < b) (hJ : 0 < J)
    (hh : 0 ≤ h) (hr : 0 < r) (u : ℕ → TorusLink L L → Dual G) (s : ℕ → TorusLink L L → G) :
    (insProduct u s (stepC G L (a / r) (b / r) (J / r) (h / r)) n).trace /
      (stepC G L (a / r) (b / r) (J / r) (h / r) ^ (n + 1)).trace =
    GroupClusters.cmean (CubicCells.torusFactor (timeSides L n) (Additive G))
      (torusProb (Fintype.card G) a b J h r)
        (GroupClusters.ins (CubicCells.torusHom (timeSides L n) (Additive G)) (shiftCond s)
          (pathChar L n u)) := by
  classical
  have hq : (0 : ℝ) < Fintype.card G := Nat.cast_pos.2 Fintype.card_pos
  have hC : ((∏ c, cellConst (L := L) (n := n) (Fintype.card G) a b J h r c : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2
      (prod_ne_zero_iff.2 fun c _ ↦ (cellConst_pos hq ha hb hJ hh hr c).ne')
  have hf : GroupClusters.countFactor (GroupClusters.kernels
      (CubicCells.torusHom (timeSides L n) (Additive G))) =
        CubicCells.torusFactor (timeSides L n) (Additive G) := by
    rw [CubicCells.kernels_torusHom]; rfl
  have key : ∀ (u : ℕ → TorusLink L L → Dual G) (s : ℕ → TorusLink L L → G),
      ((∏ c, cellConst (L := L) (n := n) (Fintype.card G) a b J h r c : ℝ) : ℂ) *
        (insProduct u s (stepC G L (a / r) (b / r) (J / r) (h / r)) n).trace =
      ∑ O, GroupClusters.ins (CubicCells.torusHom (timeSides L n) (Additive G)) (shiftCond s)
        (pathChar L n u) O * (FactorClusters.weight (CubicCells.torusFactor (timeSides L n)
          (Additive G)) (torusProb (Fintype.card G) a b J h r) O : ℂ) := fun u s ↦ by
    have h1 := GroupClusters.sum_ins_eq (r := CubicCells.torusHom (timeSides L n) (Additive G))
      (φ := shiftCond s) (χ := pathChar L n u) (torusProb (Fintype.card G) a b J h r)
    rw [hf] at h1
    rw [trace_insProduct hn ha hb hJ hh hr, ← h1]
    refine sum_congr rfl fun σ _ ↦ ?_
    congr 1
    refine prod_congr rfl fun c _ ↦ ?_
    congr 3
  have h1 : insProduct (1 : ℕ → TorusLink L L → Dual G) (1 : ℕ → TorusLink L L → G)
      (stepC G L (a / r) (b / r) (J / r) (h / r)) n =
        stepC G L (a / r) (b / r) (J / r) (h / r) ^ (n + 1) := by
    simp only [insProduct, Pi.one_apply, insMatrix_one, Matrix.one_mul]
    rw [List.map_const', List.prod_replicate, List.length_range]
  have hs1 : shiftCond (L := L) (n := n) (1 : ℕ → TorusLink L L → G) = 0 := by
    funext c
    have h2 : sliceLift (L := L) (cellTime c) (1 : TorusLink L L → G) = 0 := by
      funext ⟨x, i⟩
      unfold sliceLift
      split_ifs
      · fin_cases i <;> rfl
      · rfl
    simp only [shiftCond, Pi.one_apply, h2, map_zero, neg_zero, Pi.zero_apply]
  have hu1 : pathChar L n (1 : ℕ → TorusLink L L → Dual G) = 1 := by
    ext σ
    rw [pathChar_apply]
    simp only [Pi.one_apply, linkPhase_one, prod_const_one]
    rfl
  have h3 := key 1 1
  rw [h1, hs1, hu1] at h3
  have h4 : ∀ O, GroupClusters.ins (CubicCells.torusHom (timeSides L n) (Additive G)) 0 1 O = 1 :=
    fun O ↦ by
      refine (GroupClusters.ins_eq (φ := 0) (σ₀ := 0) fun e _ ↦ map_zero _).trans ?_
      exact ite_eq_left fun δ _ ↦ rfl
  simp only [h4, one_mul] at h3
  rw [← mul_div_mul_left _ _ hC, key, h3, GroupClusters.cmean, Complex.ofReal_sum]

end LGT.AbelianFields

end
