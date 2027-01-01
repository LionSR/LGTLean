/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.States.GroundStatePEPS.Grid
import LGTLean.States.GroundStatePEPS.LocalConstraint
import TNLean.PEPS.Tensor.SquareLattice.Basic

/-!
# Projected entangled pair states of variables on a grid, with a local constraint

Finitely many variables with values in a finite set `B` are placed at the vertices of the square
`{0, …, L - 1}²`, at most `k` at a vertex, by an injection `pos`: the links of a lattice gauge
theory at the vertices where they start, or the links and the matter.

* `LGT.GroundStatePEPS.IsGridPEPS`: a state of the variables is a projected entangled pair state for
  this placement, with the edges of the square as bonds; the places without a variable are in a
  fixed state.
* `LGT.GroundStatePEPS.IsLocalConstraint`: a condition on the variables is local if it can be
  checked vertex by vertex with labels on the edges, each determined by the variables at one end.
  Gauss' law is such a condition, with the electric flux as the label.
* `LGT.GroundStatePEPS.exists_isGridPEPS_of_constraint`: if a state that satisfies the condition is
  approximated by projected entangled pair states up to a phase, it is approximated by one that
  satisfies it exactly, with twice the error and `m` times the bond dimension, `m` the number of
  labels.
* `LGT.GroundStatePEPS.HasGridRange`,
  `LGT.GroundStatePEPS.isRangeSquareGroundState_of_card_le`: a Hamiltonian of the variables with
  terms of finite range as a Hamiltonian of the vertices of the square.

The statements mention no gauge theory; the file moves to TNLean.
-/

open Finset ManyBody TNLean.PEPS TNLean.PEPS.Approximation
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace LGT

namespace GroundStatePEPS

/-! ### The restriction of an approximation -/

open Classical in
/-- The norm of the restriction of a vector to a set of configurations. -/
theorem norm_restrict_le {X : Type*} [Fintype X] (Q : X → Prop) (u : EuclideanSpace ℂ X) :
    ‖(WithLp.toLp 2 fun x ↦ if Q x then u x else 0 : EuclideanSpace ℂ X)‖ ≤ ‖u‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt (sum_le_sum fun x _ ↦ ?_)
  change ‖if Q x then u x else 0‖ ^ 2 ≤ _
  split_ifs
  · exact le_rfl
  · rw [norm_zero, zero_pow two_ne_zero]
    positivity

/-- **The projection of an approximation to a set of configurations.** If a unit vector `Ω`
vanishes outside the set `Q` and the vector `u`, normalized and up to a phase, is within `δ ≤ 1/2`
of it, then a multiple of the restriction of `u` to `Q` is a unit vector within `2 δ` of `Ω`. -/
theorem exists_restrict_norm_sub_le {X : Type*} [Fintype X] (Q : X → Prop)
    {Ω u : EuclideanSpace ℂ X} (hΩ : ‖Ω‖ = 1) (hQ : ∀ x, Ω x ≠ 0 → Q x) (hu : u ≠ 0) {δ θ : ℝ}
    (hδ : δ ≤ 1 / 2)
    (h : ‖(((‖u‖⁻¹ : ℝ) : ℂ)) • u - Complex.exp ((θ : ℂ) * Complex.I) • Ω‖ ≤ δ) :
    ∃ (r : ℂ) (ψ : EuclideanSpace ℂ X), ‖ψ‖ = 1 ∧ ‖ψ - Ω‖ ≤ 2 * δ ∧
      (∀ x, Q x → ψ x = r * u x) ∧ ∀ x, ¬Q x → ψ x = 0 := by
  classical
  let P : EuclideanSpace ℂ X → EuclideanSpace ℂ X :=
    fun u ↦ WithLp.toLp 2 fun c ↦ if Q c then u c else 0
  have hPΩ : P Ω = Ω := by
    ext c
    refine ite_eq_left_iff.2 fun h1 ↦ ?_
    by_contra h2
    exact h1 (hQ c (Ne.symm h2))
  have hPsub (u w) : P (u - w) = P u - P w := by
    ext c
    change (if Q c then u c - w c else 0) = (if Q c then u c else 0) - if Q c then w c else 0
    split_ifs
    exacts [rfl, (sub_zero _).symm]
  have hP (u) : ‖P u‖ ≤ ‖u‖ := norm_restrict_le Q u
  set a : ℂ := Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) * ((‖u‖⁻¹ : ℝ) : ℂ) with ha
  set φ := a • u with hφ
  have h1 : ‖φ - Ω‖ ≤ δ := by
    refine le_trans (le_of_eq ?_) h
    have h2 : φ - Ω = Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) •
        ((((‖u‖⁻¹ : ℝ) : ℂ)) • u - Complex.exp ((θ : ℂ) * Complex.I) • Ω) := by
      rw [smul_sub, smul_smul, smul_smul, ← Complex.exp_add, hφ, ha]
      push_cast
      rw [show -(θ : ℂ) * Complex.I + θ * Complex.I = 0 by ring, Complex.exp_zero, one_smul]
    rw [h2, norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have h2 : ‖φ‖ = 1 := by
    rw [hφ, norm_smul, ha, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
      norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hu)]
  have h3 : ‖P φ - Ω‖ ≤ δ := by
    have h4 := (hP (φ - Ω)).trans h1
    rwa [hPsub, hPΩ] at h4
  have h5 : ‖P φ‖ ≤ 1 := (hP φ).trans_eq h2
  have h6 : 1 - δ ≤ ‖P φ‖ := by
    have := norm_sub_norm_le Ω (P φ)
    rw [norm_sub_rev, hΩ] at this
    linarith
  have h7 : 0 < ‖P φ‖ := by linarith
  set b : ℂ := ((‖P φ‖⁻¹ : ℝ) : ℂ) with hb
  refine ⟨b * a, b • P φ, ?_, ?_, fun c hc ↦ ?_, fun c hc ↦ ?_⟩
  · rw [norm_smul, hb, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ h7.ne']
  · -- normalization changes the vector by at most `δ`
    have h10 : ‖b • P φ - P φ‖ ≤ δ := by
      have h11 : b • P φ - P φ = (b - 1) • P φ := by rw [sub_smul, one_smul]
      rw [h11, norm_smul, hb, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_of_nonneg (sub_nonneg.2 ((one_le_inv₀ h7).2 h5)), sub_mul,
        inv_mul_cancel₀ h7.ne', one_mul]
      linarith
    have h12 := norm_add_le (b • P φ - P φ) (P φ - Ω)
    rw [sub_add_sub_cancel] at h12
    linarith
  · exact (congrArg (b * ·) (ite_eq_left hc)).trans (mul_assoc _ _ _).symm
  · exact (congrArg (b * ·) (ite_eq_right hc)).trans (mul_zero b)

/-! ### States of variables on a grid -/

variable {L k q : ℕ} {I B : Type*} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B]

/-- **A state of variables on a grid that is a projected entangled pair state** of bond dimension at
most `D`: the variables sit at the vertices of the square as given by `pos` (`σ` numbers the values
of the `k` places at a vertex, and the value is `b₀` where there is no variable), the bonds are the
edges of the square. -/
def IsGridPEPS (pos : I ↪ SquareLatticeVertex L L × Fin k) (b₀ : B) (D : ℝ)
    (Ψ : EuclideanSpace ℂ (I → B)) : Prop :=
  ∃ (q : ℕ) (σ : Fin q ≃ (Fin k → B)) (A : Tensor (squareLatticeGraph L L) q),
    (∀ e, 0 < A.bondDim e ∧ (A.bondDim e : ℝ) ≤ D) ∧
      ∀ c, stateCoeff A c = gridState pos σ b₀ Ψ c

/-- **A condition on the variables that is local on the grid**: it can be checked at every vertex
from the variables of the vertex and from one label with `m` values on each of its edges, a function
of the variables at the first end of the edge. -/
def IsLocalConstraint (pos : I ↪ SquareLatticeVertex L L × Fin k) (b₀ : B) (m : ℕ)
    (Q : (I → B) → Prop) : Prop :=
  ∃ (f : Edge (squareLatticeGraph L L) → (Fin k → B) → Fin m)
    (P : (v : SquareLatticeVertex L L) →
      (IncidentEdge (squareLatticeGraph L L) v → Fin m) → (Fin k → B) → Prop),
    ∀ x : SquareLatticeVertex L L → Fin k → B, (∀ s : Dummy pos, x s.1.1 s.1.2 = b₀) →
      ((∀ v, P v (fun ie ↦ f ie.1 (x ie.1.1.1)) (x v)) ↔ Q fun i ↦ x (pos i).1 (pos i).2)

/-- **The projection of a projected entangled pair state to a local constraint.** Let `Ω` be a unit
vector supported on the configurations with the property `Q`, a local constraint with `m` labels,
and let it have an approximation by a projected entangled pair state of bond dimension `C L^c` with
the error `1/L`. Then there is a unit vector within `2/L` of `Ω` that is supported on `Q` and is a
projected entangled pair state of bond dimension `m C L^c`. -/
theorem exists_isGridPEPS_of_constraint {pos : I ↪ SquareLatticeVertex L L × Fin k} {b₀ : B}
    {m : ℕ} {Q : (I → B) → Prop} (hQ : IsLocalConstraint pos b₀ m Q) (hm : 0 < m) (hL : 2 ≤ L)
    (σ : Fin q ≃ (Fin k → B)) {C c : ℝ} {Ω : EuclideanSpace ℂ (I → B)} (hΩ : ‖Ω‖ = 1)
    (hs : ∀ l, Ω l ≠ 0 → Q l) (h : HasPEPSApproximation C c L q (gridState pos σ b₀ Ω)) :
    ∃ Ψ : EuclideanSpace ℂ (I → B), ‖Ψ‖ = 1 ∧ ‖Ψ - Ω‖ ≤ 2 / L ∧ (∀ l, Ψ l ≠ 0 → Q l) ∧
      IsGridPEPS pos b₀ (C * (L : ℝ) ^ c * m) Ψ := by
  classical
  obtain ⟨A, hA0, hA, hne, θ, hθ⟩ := h
  obtain ⟨f, P, hP⟩ := hQ
  -- the local form of the constraint on the grid
  let P' : (v : SquareLatticeVertex L L) →
      (IncidentEdge (squareLatticeGraph L L) v → Fin m) → Fin q → Prop := fun v μ p ↦
    (∀ a, (¬∃ i, pos i = (v, a)) → σ p a = b₀) ∧ P v μ (σ p)
  let Q' : Config (Qudits (SquareLatticeVertex L L) q) → Prop := fun c ↦
    ∀ v, P' v (fun ie ↦ edgeLabel (fun e p ↦ f e (σ p)) c ie.1) (c v)
  have hQ' (c) : Q' c ↔ ((gridEquiv pos σ c).2 = fun _ ↦ b₀) ∧ Q (gridEquiv pos σ c).1 := by
    have h1 : (∀ v a, (¬∃ i, pos i = (v, a)) → σ (c v) a = b₀) ↔
        ((gridEquiv pos σ c).2 = fun _ ↦ b₀) :=
      ⟨fun h ↦ funext fun s ↦ h s.1.1 s.1.2 s.2, fun h v a ha ↦ congrFun h ⟨(v, a), ha⟩⟩
    refine forall_and.trans ((and_congr h1 Iff.rfl).trans (and_congr_right fun h2 ↦ ?_))
    exact hP (fun v ↦ σ (c v)) fun s ↦ congrFun h2 s
  have hQ1 (c) (hc : gridState pos σ b₀ Ω c ≠ 0) : Q' c := by
    obtain ⟨h1, h2⟩ := (gridState_ne_zero_iff _ _ _ _ _).1 hc
    exact (hQ' c).2 ⟨h2, hs _ h1⟩
  have hL2 : (L : ℝ)⁻¹ ≤ 1 / 2 := by
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le two_pos (by exact_mod_cast hL)
  obtain ⟨r, ψ, h8, h9, h10, h10'⟩ := exists_restrict_norm_sub_le Q'
    ((norm_gridState _ _ _ _).trans hΩ) hQ1 hne hL2 hθ
  have h11 (c) (hc : ψ c ≠ 0) : Q' c := by
    by_contra h12
    exact hc (h10' c h12)
  -- the state of the variables
  obtain ⟨Ψ, hΨ, h12⟩ := exists_gridState_eq pos σ b₀ (ψ := ψ) fun c hc ↦
    ((hQ' c).1 (h11 c hc)).1
  refine ⟨Ψ, ?_, ?_, fun l hl ↦ ?_, ?_⟩
  · exact (norm_gridState pos σ b₀ Ψ).symm.trans ((congrArg _ h12).trans h8)
  · rw [← norm_gridState pos σ b₀, gridState_sub, h12, div_eq_mul_inv]
    exact h9
  · rw [hΨ] at hl
    have := ((hQ' _).1 (h11 _ hl)).2
    rwa [Equiv.apply_symm_apply] at this
  · have hL1 : 0 < L := by omega
    let v₀ : SquareLatticeVertex L L := (⟨0, hL1⟩, ⟨0, hL1⟩)
    refine ⟨q, σ, A.constrain (fun e p ↦ f e (σ p)) fun v μ p ↦ (if v = v₀ then r else 1) *
      if P' v μ p then 1 else 0, fun e ↦ ⟨Nat.mul_pos (hA0 e) hm, ?_⟩, fun c ↦ ?_⟩
    · change ((A.bondDim e * m : ℕ) : ℝ) ≤ _
      rw [Nat.cast_mul]
      exact mul_le_mul_of_nonneg_right (hA e) (Nat.cast_nonneg _)
    · rw [stateCoeff_constrain, h12, prod_mul_distrib, prod_ite_eq' univ v₀, prod_ite_zero]
      simp only [mem_univ, ite_true, prod_const_one, forall_true_left]
      by_cases hc : Q' c
      · rw [h10 c hc, ite_eq_left hc, mul_one, mul_comm]
        rfl
      · rw [h10' c hc, ite_eq_right hc, mul_zero, mul_zero]

/-! ### Hamiltonians on the grid -/

/-- **The range of a set of variables on the grid** is at most `R`: the set is not empty, and any
two of its variables sit at vertices with distance at most `R`. -/
def HasGridRange (pos : I ↪ SquareLatticeVertex L L × Fin k) (R : ℕ) (T : Finset I) : Prop :=
  IsAdmissibleSupport (rectangularDomain L L) R
    ((T.image fun i ↦ (pos i).1).map (rectangleSiteEquiv L L).toEmbedding)

/-- Variables within `r` steps of one vertex have the range `2 r`. -/
theorem hasGridRange_of_walk {pos : I ↪ SquareLatticeVertex L L × Fin k} {T : Finset I}
    (hT : T.Nonempty) {v : SquareLatticeVertex L L} {r : ℕ}
    (hv : ∀ i ∈ T, ∃ p : (squareLatticeGraph L L).Walk (pos i).1 v, p.length ≤ r) :
    HasGridRange pos (2 * r) T := by
  refine ⟨(hT.image _).map, fun x hx y hy ↦ ?_⟩
  obtain ⟨_, ha, rfl⟩ := mem_map.1 hx
  obtain ⟨_, hb, rfl⟩ := mem_map.1 hy
  obtain ⟨a, ha', rfl⟩ := mem_image.1 ha
  obtain ⟨b, hb', rfl⟩ := mem_image.1 hb
  obtain ⟨p, hp⟩ := hv a ha'
  obtain ⟨p', hp'⟩ := hv b hb'
  refine ⟨((p.append p'.reverse).map (rectangleGraphIso L L).toHom), ?_⟩
  refine ((SimpleGraph.Walk.length_map _ _).trans ((SimpleGraph.Walk.length_append _ _).trans
    (congrArg _ (SimpleGraph.Walk.length_reverse _)))).trans_le ?_
  rw [two_mul]
  exact Nat.add_le_add hp hp'

/-- **The ground state of a gapped Hamiltonian of the variables** on the grid, for a Hamiltonian
whose terms have the range `R` on the grid and with every variable in at most `n` of them. -/
theorem isRangeSquareGroundState_of_card_le {K : Type*} [Fintype K] {S : K → Finset I}
    (pos : I ↪ SquareLatticeVertex L L × Fin k) (σ : Fin q ≃ (Fin k → B)) (b₀ : B)
    (Φ : Interaction (fun _ : I ↦ B) S) {n R : ℕ}
    (hR : ∀ j, HasGridRange pos R (S j))
    (hn : ∀ i, (univ.filter fun j ↦ i ∈ S j).card ≤ n) (hh : ∀ j, (Φ.term j).IsHermitian) {J : ℝ}
    (hJ0 : 0 ≤ J) (hJ : ∀ j, ‖Φ.term j‖ ≤ J) {E₀ Δ : ℝ} (hΔ : 0 < Δ)
    {Ω : EuclideanSpace ℂ (I → B)} (hΩ : ‖Ω‖ = 1) (hgap : IsGapped Φ.hamiltonian E₀ Δ)
    (hspan : groundSpace Φ.hamiltonian E₀ = Submodule.span ℂ {Ω}) :
    IsRangeSquareGroundState q R (((k * n + k : ℕ) : ℝ) * (J + Δ)) Δ L
      (gridState pos σ b₀ Ω) := by
  classical
  refine isRangeSquareGroundState_gridState pos σ Φ hh hJ0 hJ (fun v ↦ ?_) hR hΔ hΩ hgap hspan b₀
  have h1 : (univ.filter fun j ↦ v ∈ (S j).image fun i ↦ (pos i).1) ⊆
      univ.biUnion fun a : Fin k ↦ univ.filter fun j ↦ ∃ i ∈ S j, pos i = (v, a) :=
    fun j hj ↦ by
      obtain ⟨i, hi, h2⟩ := mem_image.1 (mem_filter.1 hj).2
      exact mem_biUnion.2 ⟨(pos i).2, mem_univ _, mem_filter.2 ⟨mem_univ _, i, hi,
        Prod.ext h2 rfl⟩⟩
  refine (card_le_card h1).trans (card_biUnion_le.trans ((sum_le_card_nsmul _ _ n fun a _ ↦
    ?_).trans_eq (by simp)))
  by_cases h2 : ∃ i, pos i = (v, a)
  · obtain ⟨i, hi⟩ := h2
    refine (card_le_card fun j hj ↦ ?_).trans (hn i)
    obtain ⟨i', hi', h3⟩ := (mem_filter.1 hj).2
    rw [pos.injective (h3.trans hi.symm)] at hi'
    exact mem_filter.2 ⟨mem_univ _, hi'⟩
  · rw [filter_eq_empty_iff.2 fun j _ ⟨i, _, hi⟩ ↦ h2 ⟨i, hi⟩]
    exact Nat.zero_le _

end GroundStatePEPS

end LGT
