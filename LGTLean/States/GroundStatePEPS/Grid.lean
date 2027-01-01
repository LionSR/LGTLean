/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import QICLean.Analysis.Norm.L2OpNormReindex
import QICLean.Analysis.Norm.RootChannel
import QICLean.ManyBody.Hamiltonian.KroneckerSum
import QICLean.ManyBody.Sites.Relabel
import TNLean.PEPS.AreaLaw.RangeSquareGroundState

/-!
# Variables at the vertices of a square grid

Let `I` be a finite set of variables with values in a finite set `B`, and let every variable have a
place, one of `k` places at a vertex of the `L × L` grid. The variables at one vertex are together
one variable with `q = |B|^k` values; places without a variable, as at the boundary of the grid, are
kept at a fixed value `b₀` by an energy `Δ` for any other value.

A Hamiltonian `Σ_j h_j` of the variables with a unique ground state `Ω` and a gap `Δ` so becomes a
Hamiltonian on the grid with a unique ground state, `Ω` with the value `b₀` at the empty places
(`LGT.GroundStatePEPS.gridState`), and the same gap. If the supports of the `h_j` have diameter at
most `R` on the grid, `‖h_j‖ ≤ J`, and every vertex is in the supports of at most `n` of them, then
the terms of the Hamiltonian on the grid have range `R` and norm at most `(n + k)(J + Δ)`
(`LGT.GroundStatePEPS.isRangeSquareGroundState_gridState`): this is the hypothesis of the theorems
of TNLean on ground states of square lattices, `TNLean.PEPS.Approximation.IsRangeSquareGroundState`.

The statements mention no gauge theory; the file moves to TNLean.
-/

open Finset ManyBody Matrix
open scoped Matrix.Norms.L2Operator Kronecker

noncomputable section

namespace LGT

namespace GroundStatePEPS

/-! ### Interactions with several terms on a support -/

section Regroup

variable {V K : Type*} [Fintype V] [DecidableEq V] [Fintype K] {X : V → Type*}
  [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]

/-- **Local terms as an interaction with one term for each support**: the terms with the same
support are added. -/
theorem exists_interaction_of_terms {P : Finset V → Prop} [Fintype {D // P D}]
    {h : K → Matrix (Config X) (Config X) ℂ} {S : K → Finset V}
    (hS : ∀ j, h j ∈ supportedOperators X (S j)) (hP : ∀ j, P (S j)) (hne : ∀ D, P D → D.Nonempty)
    (hh : ∀ j, (h j).IsHermitian) {J : ℝ} (hJ0 : 0 ≤ J) (hJ : ∀ j, ‖h j‖ ≤ J) {n : ℕ}
    (hn : ∀ v, (univ.filter fun j ↦ v ∈ S j).card ≤ n) :
    ∃ Φ : Interaction X (fun D : {D // P D} ↦ D.1), (∀ D, (Φ.term D).IsHermitian) ∧
      (∀ D, ‖Φ.term D‖ ≤ n * J) ∧ Φ.hamiltonian = ∑ j, h j := by
  classical
  refine ⟨⟨fun D ↦ ∑ j with S j = D.1, h j, fun D ↦ sum_mem fun j hj ↦ ?_⟩, fun D ↦ ?_, fun D ↦ ?_,
    ?_⟩
  · exact (mem_filter.1 hj).2 ▸ hS j
  · exact Matrix.isHermitian_sum _ fun j _ ↦ hh j
  · obtain ⟨v, hv⟩ := hne D.1 D.2
    refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ J fun j _ ↦ hJ j).trans ?_)
    rw [nsmul_eq_mul]
    have h1 : (univ.filter fun j ↦ S j = D.1).card ≤ n :=
      (card_le_card fun j hj ↦ mem_filter.2 ⟨mem_univ j, (mem_filter.1 hj).2 ▸ hv⟩).trans (hn v)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h1) hJ0
  · rw [LocalInteraction.hamiltonian]
    simp only [sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [sum_eq_single (⟨S j, hP j⟩ : {D // P D}) (fun D _ hD ↦ ite_eq_right fun h1 ↦
      hD (Subtype.ext h1.symm)) (by simp)]
    exact ite_eq_left rfl

end Regroup

/-! ### Variables at the vertices of a grid -/

section Grid

variable {L k q : ℕ} {I B : Type*}

/-- The places `(v, a)`, `a < k`, of the grid that carry no variable. -/
abbrev Dummy (pos : I ↪ SquareLatticeVertex L L × Fin k) : Type := {s // ¬∃ i, pos i = s}

variable [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B]

/-- **The configurations of the grid** with `q = |B|^k` levels at every vertex are those of the
variables `i`, which sit at the vertices `(pos i).1`, and of the places without a variable. -/
def gridEquiv (pos : I ↪ SquareLatticeVertex L L × Fin k) (σ : Fin q ≃ (Fin k → B)) :
    Config (Qudits (SquareLatticeVertex L L) q) ≃ (I → B) × (Dummy pos → B) where
  toFun c := (fun i ↦ σ (c (pos i).1) (pos i).2, fun s ↦ σ (c s.1.1) s.1.2)
  invFun p v := σ.symm fun a ↦ if h : ∃ i, pos i = (v, a) then p.1 h.choose else p.2 ⟨(v, a), h⟩
  left_inv c := by
    funext v
    rw [Equiv.symm_apply_eq]
    funext a
    split_ifs with h
    · change σ (c (pos h.choose).1) (pos h.choose).2 = _
      rw [h.choose_spec]
    · rfl
  right_inv p := by
    refine Prod.ext (funext fun i ↦ ?_) (funext fun s ↦ ?_)
    · have h : ∃ i', pos i' = ((pos i).1, (pos i).2) := ⟨i, rfl⟩
      simp only [Equiv.apply_symm_apply]
      rw [dite_eq_left h]
      exact congrArg p.1 (pos.injective h.choose_spec)
    · simp only [Equiv.apply_symm_apply]
      exact dite_eq_right s.2

variable (pos : I ↪ SquareLatticeVertex L L × Fin k) (σ : Fin q ≃ (Fin k → B))

/-- An operator on the variables as an operator on the grid. -/
def gridOp (A : Matrix (I → B) (I → B) ℂ) :
    Matrix (Config (Qudits (SquareLatticeVertex L L) q))
      (Config (Qudits (SquareLatticeVertex L L) q)) ℂ :=
  (A ⊗ₖ (1 : Matrix (Dummy pos → B) (Dummy pos → B) ℂ)).submatrix (gridEquiv pos σ)
    (gridEquiv pos σ)

/-- **An operator on the variables is local on the grid**, at the vertices of its variables. -/
theorem gridOp_mem {S : Finset I} {A : Matrix (I → B) (I → B) ℂ}
    (hA : A ∈ supportedOperators (fun _ : I ↦ B) S) :
    gridOp pos σ A ∈ supportedOperators (Qudits (SquareLatticeVertex L L) q)
      (S.image fun i ↦ (pos i).1) := by
  have h0 (c c' : Config (Qudits (SquareLatticeVertex L L) q)) : gridOp pos σ A c c' =
      A (gridEquiv pos σ c).1 (gridEquiv pos σ c').1 *
        if (gridEquiv pos σ c).2 = (gridEquiv pos σ c').2 then 1 else 0 := by
    rw [gridOp, submatrix_apply, kroneckerMap_apply, Matrix.one_apply]
  have h1 {i : I} {v : SquareLatticeVertex L L} (h : (pos i).1 = v)
      (hv : v ∉ S.image fun i ↦ (pos i).1) : i ∉ S := fun h2 ↦ hv (mem_image.2 ⟨i, h2, h⟩)
  refine ⟨fun c c' ⟨v, hv, hne⟩ ↦ ?_, fun c c' c₁ c₁' hc hc' hr hr' ↦ ?_⟩
  · obtain ⟨a, ha⟩ := Function.ne_iff.1 (σ.injective.ne hne)
    rw [h0]
    by_cases h : ∃ i, pos i = (v, a)
    · obtain ⟨i, hi⟩ := h
      rw [apply_eq_zero_of_mem_supportedOperators hA (h1 (congrArg Prod.fst hi) hv) (by
        change σ (c (pos i).1) (pos i).2 ≠ σ (c' (pos i).1) (pos i).2
        rwa [hi]), zero_mul]
    · rw [ite_eq_right fun h2 ↦ ha (congrFun h2 ⟨(v, a), h⟩), mul_zero]
  · rw [h0, h0]
    congr 1
    · refine IsSupportedOn.apply_eq hA (fun i hi ↦ ?_) (fun i hi ↦ ?_) fun i hi ↦ ?_
      · exact congrArg (fun p ↦ σ p (pos i).2) (hc _ (mem_image_of_mem _ hi))
      · exact congrArg (fun p ↦ σ p (pos i).2) (hc' _ (mem_image_of_mem _ hi))
      · change σ (c (pos i).1) (pos i).2 = σ (c' (pos i).1) (pos i).2 ↔
          σ (c₁ (pos i).1) (pos i).2 = σ (c₁' (pos i).1) (pos i).2
        by_cases h : (pos i).1 ∈ S.image fun i ↦ (pos i).1
        · rw [hc _ h, hc' _ h]
        · rw [hr _ h, hr' _ h]
          simp only
    · refine if_congr ?_ rfl rfl
      rw [funext_iff, funext_iff]
      refine forall_congr' fun s ↦ ?_
      change σ (c s.1.1) s.1.2 = σ (c' s.1.1) s.1.2 ↔ σ (c₁ s.1.1) s.1.2 = σ (c₁' s.1.1) s.1.2
      by_cases h : s.1.1 ∈ S.image fun i ↦ (pos i).1
      · rw [hc _ h, hc' _ h]
      · rw [hr _ h, hr' _ h]
        simp only

omit [DecidableEq I] [Fintype B] in
theorem isHermitian_gridOp {A : Matrix (I → B) (I → B) ℂ} (hA : A.IsHermitian) :
    (gridOp pos σ A).IsHermitian :=
  (hA.kronecker_one (κ := Dummy pos → B)).submatrix _

theorem norm_gridOp_le (A : Matrix (I → B) (I → B) ℂ) : ‖gridOp pos σ A‖ ≤ ‖A‖ := by
  have h1 : gridOp pos σ A = reindex (gridEquiv pos σ).symm (gridEquiv pos σ).symm
      (A ⊗ₖ (1 : Matrix (Dummy pos → B) (Dummy pos → B) ℂ)) := by
    rw [gridOp, reindex_apply, Equiv.symm_symm]
  rw [h1]
  exact (l2_opNorm_reindex _ _ _).trans_le (l2_opNorm_kronecker_one_le A)

/-! ### The places without a variable -/

/-- The energy `Δ` of a place `s` without a variable, if its value is not `b₀`, on the grid. -/
def dummyTerm (b₀ : B) (Δ : ℝ) (s : Dummy pos) :
    Matrix (Config (Qudits (SquareLatticeVertex L L) q))
      (Config (Qudits (SquareLatticeVertex L L) q)) ℂ :=
  diagonal fun c ↦ ((if σ (c s.1.1) s.1.2 = b₀ then 0 else Δ : ℝ) : ℂ)

/-- The energy of the places without a variable. -/
def dummyEnergy (b₀ : B) (Δ : ℝ) : Matrix (Dummy pos → B) (Dummy pos → B) ℂ :=
  diagonal fun m ↦ ((∑ s, if m s = b₀ then 0 else Δ : ℝ) : ℂ)

omit [Fintype I] [DecidableEq I] [Fintype B] in
theorem dummyTerm_mem (b₀ : B) (Δ : ℝ) (s : Dummy pos) :
    dummyTerm pos σ b₀ Δ s ∈
      supportedOperators (Qudits (SquareLatticeVertex L L) q) {s.1.1} :=
  diagonal_mem_supportedOperators fun c c' h ↦ by rw [h _ (mem_singleton_self _)]

omit [Fintype I] [DecidableEq I] [Fintype B] in
theorem isHermitian_dummyTerm (b₀ : B) (Δ : ℝ) (s : Dummy pos) :
    (dummyTerm pos σ b₀ Δ s).IsHermitian :=
  isHermitian_diagonal_iff.2 fun _ ↦ Complex.conj_ofReal _

omit [Fintype I] [DecidableEq I] [Fintype B] in
theorem norm_dummyTerm_le (b₀ : B) {Δ : ℝ} (hΔ : 0 ≤ Δ) (s : Dummy pos) :
    ‖dummyTerm pos σ b₀ Δ s‖ ≤ Δ := by
  rw [dummyTerm, l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg hΔ).2 fun c ↦ ?_
  rw [Complex.norm_real, Real.norm_eq_abs]
  split_ifs
  · rwa [abs_zero]
  · exact (abs_of_nonneg hΔ).le

omit [DecidableEq I] [Fintype B] in
theorem sum_dummyTerm (b₀ : B) (Δ : ℝ) : ∑ s, dummyTerm pos σ b₀ Δ s =
    ((1 : Matrix (I → B) (I → B) ℂ) ⊗ₖ dummyEnergy pos b₀ Δ).submatrix (gridEquiv pos σ)
      (gridEquiv pos σ) := by
  ext c c'
  rw [Matrix.sum_apply, submatrix_apply, kroneckerMap_apply, Matrix.one_apply, dummyEnergy,
    diagonal_apply]
  simp only [dummyTerm, diagonal_apply]
  by_cases h : c = c'
  · subst h
    simp only [ite_true, one_mul]
    push_cast
    rfl
  · have h1 : gridEquiv pos σ c ≠ gridEquiv pos σ c' := (gridEquiv pos σ).injective.ne h
    simp only [h, ite_false, sum_const_zero]
    by_cases h2 : (gridEquiv pos σ c).1 = (gridEquiv pos σ c').1
    · rw [ite_eq_right fun h3 ↦ h1 (Prod.ext h2 h3), mul_zero]
    · rw [ite_eq_right h2, zero_mul]

omit [DecidableEq I] in
/-- The state in which the places without a variable have the value `b₀` is the unique ground state
of their energy, with the gap `Δ`. -/
theorem isGapped_dummyEnergy (b₀ : B) {Δ : ℝ} (hΔ : 0 < Δ) :
    IsGapped (dummyEnergy pos b₀ Δ) 0 Δ ∧ groundSpace (dummyEnergy pos b₀ Δ) 0 =
      Submodule.span ℂ {EuclideanSpace.single (fun _ ↦ b₀) 1} := by
  have h0 (m : Dummy pos → B) (hm : m ≠ fun _ ↦ b₀) :
      Δ ≤ ∑ s, if m s = b₀ then 0 else Δ := by
    obtain ⟨s, hs⟩ := Function.ne_iff.1 hm
    refine le_trans (le_of_eq (ite_eq_right hs).symm)
      (single_le_sum (f := fun s ↦ if m s = b₀ then 0 else Δ) (fun s _ ↦ ?_) (mem_univ s))
    split_ifs
    exacts [le_rfl, hΔ.le]
  refine ⟨(isGapped_diagonal_iff _).2 ⟨⟨fun _ ↦ b₀, by simp⟩, fun m ↦ ?_⟩, ?_⟩
  · by_cases hm : m = fun _ ↦ b₀
    · exact Or.inl (by simp [hm])
    · exact Or.inr (by rw [zero_add]; exact h0 m hm)
  · ext ψ
    rw [dummyEnergy, mem_groundSpace_diagonal_iff, Submodule.mem_span_singleton]
    constructor
    · intro h
      refine ⟨ψ fun _ ↦ b₀, ?_⟩
      ext m
      by_cases hm : m = fun _ ↦ b₀
      · simp [hm]
      · rw [h m (Complex.ofReal_injective.ne (hΔ.trans_le (h0 m hm)).ne')]
        simp [hm]
    · rintro ⟨c, rfl⟩ m hm
      have : m ≠ fun _ ↦ b₀ := by
        rintro rfl
        exact hm (by simp)
      simp [this]

/-! ### Ground states on the grid -/

/-- **A state of the variables as a state on the grid**: the places without a variable have the
value `b₀`. -/
def gridState (b₀ : B) (Ω : EuclideanSpace ℂ (I → B)) :
    EuclideanSpace ℂ (Config (Qudits (SquareLatticeVertex L L) q)) :=
  WithLp.toLp 2 fun c ↦ Ω (gridEquiv pos σ c).1 *
    if (gridEquiv pos σ c).2 = fun _ ↦ b₀ then 1 else 0

/-- The state on the grid is supported on the configurations with the value `b₀` at the places
without a variable. -/
theorem gridState_ne_zero_iff (b₀ : B) (Ω : EuclideanSpace ℂ (I → B))
    (c : Config (Qudits (SquareLatticeVertex L L) q)) :
    gridState pos σ b₀ Ω c ≠ 0 ↔
      Ω (gridEquiv pos σ c).1 ≠ 0 ∧ (gridEquiv pos σ c).2 = fun _ ↦ b₀ := by
  change Ω (gridEquiv pos σ c).1 * (if (gridEquiv pos σ c).2 = fun _ ↦ b₀ then 1 else 0) ≠ 0 ↔ _
  rw [mul_ne_zero_iff, ne_eq (ite _ _ _), ite_eq_right_iff, Classical.not_imp]
  simp

theorem gridState_sub (b₀ : B) (Ω Ω' : EuclideanSpace ℂ (I → B)) :
    gridState pos σ b₀ (Ω - Ω') = gridState pos σ b₀ Ω - gridState pos σ b₀ Ω' := by
  ext c
  exact sub_mul _ _ _

/-- A state of the grid that vanishes unless the places without a variable have the value `b₀` is a
state of the variables. -/
theorem exists_gridState_eq (b₀ : B)
    {ψ : EuclideanSpace ℂ (Config (Qudits (SquareLatticeVertex L L) q))}
    (hψ : ∀ c, ψ c ≠ 0 → (gridEquiv pos σ c).2 = fun _ ↦ b₀) :
    ∃ Ω : EuclideanSpace ℂ (I → B),
      (∀ l, Ω l = ψ ((gridEquiv pos σ).symm (l, fun _ ↦ b₀))) ∧ gridState pos σ b₀ Ω = ψ := by
  refine ⟨WithLp.toLp 2 fun l ↦ ψ ((gridEquiv pos σ).symm (l, fun _ ↦ b₀)), fun _ ↦ rfl, ?_⟩
  ext c
  change ψ ((gridEquiv pos σ).symm ((gridEquiv pos σ c).1, fun _ ↦ b₀)) *
    (if (gridEquiv pos σ c).2 = fun _ ↦ b₀ then 1 else 0) = ψ c
  split_ifs with h
  · rw [← h, Prod.mk.eta, Equiv.symm_apply_apply, mul_one]
  · rw [mul_zero]
    by_contra h1
    exact h (hψ c (Ne.symm h1))

theorem norm_gridState (b₀ : B) (Ω : EuclideanSpace ℂ (I → B)) :
    ‖gridState pos σ b₀ Ω‖ = ‖Ω‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  rw [← (gridEquiv pos σ).symm.sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun l _ ↦ ?_
  rw [sum_eq_single (fun _ ↦ b₀) (fun m _ hm ↦ by simp [gridState, hm]) (by simp)]
  simp [gridState]

set_option maxHeartbeats 450000 in
-- The ground space calculation composes the site and grid reindexings.
/-- **The ground state on the grid.** Let `H = Σ_j h_j` be a Hamiltonian of the variables with the
unique ground state `Ω` and the gap `Δ`, with terms of norm at most `J`, each vertex in the supports
of at most `n` terms, and supports of diameter at most `R`. Then `Ω` on the grid is the unique
ground state of a Hamiltonian of range `R` with the gap `Δ` and terms of norm at most
`(n + k) (J + Δ)`. -/
theorem isRangeSquareGroundState_gridState {K : Type*} [Fintype K] {S : K → Finset I}
    (Φ : Interaction (fun _ : I ↦ B) S) (hh : ∀ j, (Φ.term j).IsHermitian) {J : ℝ} (hJ0 : 0 ≤ J)
    (hJ : ∀ j, ‖Φ.term j‖ ≤ J) {n R : ℕ}
    (hn : ∀ v, (univ.filter fun j ↦ v ∈ (S j).image fun i ↦ (pos i).1).card ≤ n)
    (hR : ∀ j, IsAdmissibleSupport (rectangularDomain L L) R
      (((S j).image fun i ↦ (pos i).1).map (rectangleSiteEquiv L L).toEmbedding))
    {E₀ Δ : ℝ} (hΔ : 0 < Δ) {Ω : EuclideanSpace ℂ (I → B)} (hΩ : ‖Ω‖ = 1)
    (hgap : IsGapped Φ.hamiltonian E₀ Δ)
    (hspan : groundSpace Φ.hamiltonian E₀ = Submodule.span ℂ {Ω}) (b₀ : B) :
    TNLean.PEPS.Approximation.IsRangeSquareGroundState q R (((n + k : ℕ) : ℝ) * (J + Δ)) Δ L
      (gridState pos σ b₀ Ω) := by
  classical
  set W := rectangleConfigurationEquiv L L q with hW
  -- the terms on the grid
  let h : K ⊕ Dummy pos → Matrix (Config (Qudits (SquareLatticeVertex L L) q))
      (Config (Qudits (SquareLatticeVertex L L) q)) ℂ :=
    Sum.elim (fun j ↦ gridOp pos σ (Φ.term j)) (dummyTerm pos σ b₀ Δ)
  let T : K ⊕ Dummy pos → Finset (SquareLatticeVertex L L) :=
    Sum.elim (fun j ↦ (S j).image fun i ↦ (pos i).1) fun s ↦ {s.1.1}
  have hT (j) : h j ∈ supportedOperators (Qudits (SquareLatticeVertex L L) q) (T j) := by
    rcases j with j | s
    · exact gridOp_mem pos σ (Φ.mem j)
    · exact dummyTerm_mem pos σ b₀ Δ s
  have hh' (j) : (h j).IsHermitian := by
    rcases j with j | s
    · exact isHermitian_gridOp pos σ (hh j)
    · exact isHermitian_dummyTerm pos σ b₀ Δ s
  have hJ' (j) : ‖h j‖ ≤ J + Δ := by
    rcases j with j | s
    · exact (norm_gridOp_le pos σ _).trans ((hJ j).trans (le_add_of_nonneg_right hΔ.le))
    · exact (norm_dummyTerm_le pos σ b₀ hΔ.le s).trans (le_add_of_nonneg_left hJ0)
  have hn' (v) : (univ.filter fun j ↦ v ∈ T j).card ≤ n + k := by
    rw [card_filter, Fintype.sum_sum_type, ← card_filter, ← card_filter]
    refine add_le_add (hn v) ?_
    refine (card_le_card_of_injOn (fun s : Dummy pos ↦ s.1.2) (fun _ _ ↦ mem_univ _)
      fun s hs s' hs' h1 ↦ ?_).trans_eq (card_fin k)
    have h2 : v = s.1.1 := mem_singleton.1 (mem_filter.1 hs).2
    have h3 : v = s'.1.1 := mem_singleton.1 (mem_filter.1 hs').2
    exact Subtype.ext (Prod.ext (h2.symm.trans h3) h1)
  -- the terms in the plane
  have hT' (j) : reindex W W (h j) ∈ supportedOperators (fun _ : ↥(rectangularDomain L L) ↦ Fin q)
      ((T j).map (rectangleSiteEquiv L L).toEmbedding) := by
    have h1 := reindex_siteConfigurationEquiv_mem_supportedOperators
      (X' := fun _ : ↥(rectangularDomain L L) ↦ Fin q) (rectangleSiteEquiv L L)
      (fun _ ↦ Equiv.refl (Fin q)) (D' := (T j).map (rectangleSiteEquiv L L).toEmbedding)
      (fun v ↦ (mem_map_equiv.trans (by rw [Equiv.symm_apply_apply])).symm) (hT j)
    rwa [siteConfigurationEquiv_rectangleSiteEquiv] at h1
  have hR' (j) : IsAdmissibleSupport (rectangularDomain L L) R
      ((T j).map (rectangleSiteEquiv L L).toEmbedding) := by
    rcases j with j | s
    · exact hR j
    · rw [show T (Sum.inr s) = {s.1.1} from rfl, map_singleton]
      exact isAdmissibleSupport_singleton _ _ _
  obtain ⟨H, h1, h2, h3⟩ := exists_interaction_of_terms
    (X := fun _ : ↥(rectangularDomain L L) ↦ Fin q)
    (P := IsAdmissibleSupport (rectangularDomain L L) R) (h := fun j ↦ reindex W W (h j))
    (S := fun j ↦ (T j).map (rectangleSiteEquiv L L).toEmbedding) hT' hR'
    (fun D hD ↦ hD.1) (fun j ↦ (hh' j).submatrix _) (add_nonneg hJ0 hΔ.le)
    (fun j ↦ (l2_opNorm_reindex _ _ _).trans_le (hJ' j)) (n := n + k) fun v ↦ by
      refine (card_le_card fun j hj ↦ ?_).trans (hn' ((rectangleSiteEquiv L L).symm v))
      exact mem_filter.2 ⟨mem_univ j, mem_map_equiv.1 (mem_filter.1 hj).2⟩
  -- the Hamiltonian
  have h4 : H.hamiltonian = reindex W W ((Φ.hamiltonian ⊗ₖ
      (1 : Matrix (Dummy pos → B) (Dummy pos → B) ℂ) +
        (1 : Matrix (I → B) (I → B) ℂ) ⊗ₖ dummyEnergy pos b₀ Δ).submatrix (gridEquiv pos σ)
          (gridEquiv pos σ)) := by
    have h5 : ∑ j, h j = (Φ.hamiltonian ⊗ₖ (1 : Matrix (Dummy pos → B) (Dummy pos → B) ℂ) +
        (1 : Matrix (I → B) (I → B) ℂ) ⊗ₖ dummyEnergy pos b₀ Δ).submatrix (gridEquiv pos σ)
          (gridEquiv pos σ) := by
      rw [Fintype.sum_sum_type, submatrix_add, Pi.add_apply, Pi.add_apply, ← sum_dummyTerm]
      congr 1
      ext c c'
      simp only [h, Sum.elim_inl, Matrix.sum_apply, gridOp, submatrix_apply, kroneckerMap_apply,
        LocalInteraction.hamiltonian, sum_mul]
    rw [h3, ← h5]
    exact (map_sum (reindexLinearEquiv ℂ ℂ W W) h univ).symm
  have h6 : (dummyEnergy pos b₀ Δ).IsHermitian :=
    isHermitian_diagonal_iff.2 fun _ ↦ Complex.conj_ofReal _
  have h7 : Φ.hamiltonian.IsHermitian := Matrix.isHermitian_sum _ fun j _ ↦ hh j
  obtain ⟨h8, h9⟩ := isGapped_dummyEnergy pos b₀ hΔ
  refine ⟨H, h1, h2, E₀, ?_, ?_, ?_⟩
  · rw [norm_rectangleAreaLawState, norm_gridState, hΩ]
  · rw [h4, isGapped_reindex_iff, isGapped_submatrix_iff]
    have := hgap.kronecker_add h7 h6 h8 (Or.inl hΔ.le)
    rwa [add_zero, min_self] at this
  · have h10 := groundSpace_kronecker_add_eq_span h7 h6 hgap h8 hΔ.le hΔ.le hspan h9
    rw [add_zero] at h10
    rw [h4, groundSpace_reindex_eq_span W (groundSpace_submatrix_eq_span _ h10)]
    congr 2
    refine congrArg _ ?_
    ext c
    simp [gridState]

end Grid

end GroundStatePEPS

end LGT
