/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.BoseMatter.SelfAdjoint
import LGTLean.Models.ChargedScalar.StrongCoupling

/-!
# The Hamiltonian with a charged scalar field is essentially self-adjoint

The Hamiltonian of the abelian gauge theory with a charged scalar field `φ = a + b†` at every vertex
of a finite lattice,

`H = Σ_e f_e(E_e) + Σ_v W_v(n^a_v, n^b_v) + Σ_v r_v (a†_v b†_v + b_v a_v)
  + Σ_p (β_p W_p + h.c.) + Σ_e (t_e φ†_{src e} U_e φ_{dst e} + h.c.)`,

is essentially self-adjoint on the finite combinations of the states with definite occupations and
fluxes, for all real electric energies `f_e` and on-site energies `W_v`, all real `r_v` and all
complex `t_e` and `β_p` (`LGT.ChargedScalar.isSelfAdjoint_closure_hermitianHamiltonian`). There is
no condition on the sizes of the couplings. In particular a mass term `M φ†_v φ_v`, for which
`W_v(m, n) = M (m + n + 1)` and `r_v = M`, is included, for every real `M`. The energies may be
unbounded from below.

If `2 Σ_e |t_e| + Σ_v |r_v| < μ` for the growth rate `μ` of the on-site energies, then the domain of
the closure is that of the electric and on-site energies
(`LGT.ChargedScalar.hilbertHamiltonian_eq_closure`). Without this condition the domain is not
determined here.

A term `(φ†_v φ_v)²` is not covered, since the part of it that changes the occupations is quadratic
in them; for such terms with coefficients `λ_v ≥ 0` see `LGTLean/Models/ChargedScalar/Quartic.lean`,
where the Hamiltonian has to be bounded from below. The lattice is finite and fixed.

*Proof.* The hopping, pair and magnetic terms have at most two creation and annihilation operators,
so that `LGT.BoseMatter.isSelfAdjoint_closure_fock` applies. The statements are not taken from a
source; for the Hamiltonian see `LGTLean/Models/ChargedScalar/Defs.lean`.
-/

open scoped lp
open ManyBody

noncomputable section

namespace LGT

namespace ChargedScalar

open AbelianFlux PureFlux BoseMatter

variable {G : Type*} [Group G] {F : Type*} [AddCommGroup F]
  (χ : Multiplicative F →* G →* ℂˣ) (u : F) {c : G →* ℂˣ} (hc : χ (Multiplicative.ofAdd u) = c)
  {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] (Λ : Lattice V E)
  (s : V → ℤ) {P : Type*} [Fintype P] (plaq : P → Σ x : V, Λ.Path x x) (β : P → ℂ)
  (f : E → F → ℝ) (W : V → ℕ → ℕ → ℝ) (r : V → ℝ) (t : E → ℂ)

omit [DecidableEq V] in
theorem occ_le_totalOcc (n : V → Bool → ℕ) (v : V) : Boson.level (n v) ≤ totalOcc n := by
  have h := sum_le_totalOcc n v
  rwa [Fintype.sum_bool] at h

theorem upSq_le (σ : Bool) (n : Bool → ℕ) : upSq σ n ≤ Boson.level n + 1 := by
  have h1 : (0 : ℝ) ≤ n true := Nat.cast_nonneg _
  have h2 : (0 : ℝ) ≤ n false := Nat.cast_nonneg _
  cases σ <;> simp only [upSq, Boson.level] <;> linarith

theorem downSq_le (σ : Bool) (n : Bool → ℕ) : downSq σ n ≤ Boson.level n + 1 := by
  have h1 : (0 : ℝ) ≤ n true := Nat.cast_nonneg _
  have h2 : (0 : ℝ) ≤ n false := Nat.cast_nonneg _
  cases σ <;> simp only [downSq, Boson.level] <;> linarith

omit [Fintype E] in
/-- A monomial of a link changes the number of particles and antiparticles by at most `2`. -/
theorem abs_totalOcc_hopCfg_sub_le {e : E} (he : Λ.src e ≠ Λ.dst e) {j : Bool × Bool × Bool}
    {q : Config Bool F V E} (h : hopAmp Λ e j q ≠ 0) :
    |totalOcc (hopCfg u Λ e j q).1 - totalOcc q.1| ≤ 2 := by
  have h1 := occ_up (right_ne_zero_of_mul h)
  have h2 := occ_down (left_ne_zero_of_mul h)
  have h3 : totalOcc (hopCfg u Λ e j q).1 - totalOcc q.1 = sgn j.2.1 - sgn j.2.2 := by
    rw [hopCfg, totalOcc_update, totalOcc_update,
      Function.update_of_ne (headVertex_ne Λ he j.1)]
    simp only [Fintype.sum_bool]
    unfold Boson.level at h1 h2
    linarith
  rw [h3]
  obtain ⟨d, σ, τ⟩ := j
  cases σ <;> cases τ <;> norm_num [sgn]

/-! ### The monomial terms of the Hamiltonian -/

section Flow

/-- One operator of each adjoint pair: the four monomials of a link in one orientation, the creation
of a pair at a vertex and the closed path `plaq p`, with their couplings. -/
def flowOp : (E × Bool × Bool) ⊕ (V ⊕ P) → Module.End ℂ (StateSpace Bool F V E) :=
  Sum.elim (fun j ↦ orient (t j.1) true • hopTerm χ u hc Λ s j.1 (true, j.2))
    (Sum.elim (fun v ↦ (r v : ℂ) •
        (system χ u hc Λ s).matterEmb v (Boson.cr true * Boson.cr false))
      fun p ↦ β p • (system χ u hc Λ s).wilsonLoop (plaq p).2)

/-- The adjoints of `LGT.ChargedScalar.flowOp`. -/
def flowOpAdj : (E × Bool × Bool) ⊕ (V ⊕ P) → Module.End ℂ (StateSpace Bool F V E) :=
  Sum.elim (fun j ↦ orient (t j.1) false • hopTerm χ u hc Λ s j.1 (false, j.2.2, j.2.1))
    (Sum.elim (fun v ↦ star (r v : ℂ) •
        (system χ u hc Λ s).matterEmb v (Boson.an false * Boson.an true))
      fun p ↦ star (β p) • (system χ u hc Λ s).wilsonLoop (plaq p).2.reverse)

/-- The coefficients of `LGT.ChargedScalar.flowOp`. -/
def flowAmp : (E × Bool × Bool) ⊕ (V ⊕ P) → Config Bool F V E → ℂ :=
  Sum.elim (fun j q ↦ orient (t j.1) true * hopAmp Λ j.1 (true, j.2) q)
    (Sum.elim (fun v q ↦ (r v : ℂ) * (Boson.sq (q.1 v false + 1) * Boson.sq (q.1 v true + 1)))
      fun p _ ↦ β p * 1)

/-- The coefficients of `LGT.ChargedScalar.flowOpAdj`. -/
def flowAmpAdj : (E × Bool × Bool) ⊕ (V ⊕ P) → Config Bool F V E → ℂ :=
  Sum.elim (fun j q ↦ orient (t j.1) false * hopAmp Λ j.1 (false, j.2.2, j.2.1) q)
    (Sum.elim (fun v q ↦ star (r v : ℂ) * (Boson.sq (q.1 v true) * Boson.sq (q.1 v false)))
      fun p _ ↦ star (β p) * 1)

/-- The configuration after `LGT.ChargedScalar.flowOp`. -/
def flowCfg : (E × Bool × Bool) ⊕ (V ⊕ P) → Config Bool F V E → Config Bool F V E :=
  Sum.elim (fun j ↦ hopCfg u Λ j.1 (true, j.2))
    (Sum.elim
      (fun v q ↦ (Function.update q.1 v (q.1 v + Boson.e false + Boson.e true), q.2))
      fun p q ↦ (q.1, fun e ↦ q.2 e + (plaq p).2.flow e • u))

/-- The configuration after `LGT.ChargedScalar.flowOpAdj`. -/
def flowCfgAdj : (E × Bool × Bool) ⊕ (V ⊕ P) → Config Bool F V E → Config Bool F V E :=
  Sum.elim (fun j ↦ hopCfg u Λ j.1 (false, j.2.2, j.2.1))
    (Sum.elim
      (fun v q ↦ (Function.update q.1 v (q.1 v - Boson.e true - Boson.e false), q.2))
      fun p q ↦ (q.1, fun e ↦ q.2 e - (plaq p).2.flow e • u))

omit [Fintype V] [Fintype E] [Fintype P] in
/-- **The hopping, pair and magnetic terms are adjoint pairs of monomial operators.** -/
theorem isAdjointPair_flowOp [Finite V] [Finite E] (hloop : ∀ e, Λ.src e ≠ Λ.dst e) :
    ∀ j : (E × Bool × Bool) ⊕ (V ⊕ P), IsAdjointPair (configBasis Bool F V E)
      (flowOp χ u hc Λ s plaq β r t j) (flowOpAdj χ u hc Λ s plaq β r t j) (flowAmp Λ β r t j)
      (flowAmpAdj Λ β r t j) (flowCfg u Λ plaq j) (flowCfgAdj u Λ plaq j)
  | .inl (e, σ, τ) => isAdjointPair_orient_hopTerm χ u hc Λ s (hloop e) (t e) (true, σ, τ)
  | .inr (.inl v) => isAdjointPair_matterEmb_pair χ u hc Λ s v (r v : ℂ)
  | .inr (.inr p) => (isAdjointPair_wilsonLoop χ u hc Λ (fun v ↦ matter c (s v)) (plaq p).2).smul
      (β p)

/-- **The Hamiltonian is a diagonal operator plus adjoint pairs of monomial operators.** -/
theorem hermitianHamiltonian_eq_flowOp :
    hermitianHamiltonian χ u hc Λ s plaq β f W r t =
      diagonalEnd (configBasis Bool F V E) (fun q ↦ (diagEnergy f W q : ℂ)) +
        ∑ j, (flowOp χ u hc Λ s plaq β r t j + flowOpAdj χ u hc Λ s plaq β r t j) := by
  rw [hermitianHamiltonian_eq]
  refine congrArg _ ?_
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type fun j ↦
    flowOp χ u hc Λ s plaq β r t j + flowOpAdj χ u hc Λ s plaq β r t j]
  refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun j _ ↦ by rcases j with v | p <;> rfl)
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  simp only [flowTerms, flowOp, flowOpAdj, Sum.elim_inl, Fintype.sum_prod_type, Fintype.sum_bool]
  abel

end Flow

/-- **The off-diagonal elements of the Hamiltonian grow at most linearly** in the occupations. -/
theorem hasGrowth_hermitianHamiltonian (hloop : ∀ e, Λ.src e ≠ Λ.dst e) :
    HasGrowth (configBasis Bool F V E) (fun q e ↦ AddCommGroup.cyclicCoset u (q.2 e))
      (fockWeight u) 1 (hermitianHamiltonian χ u hc Λ s plaq β f W r t) := by
  rw [hermitianHamiltonian_eq_flowOp]
  refine hasGrowth_fock u (diagEnergy f W) (isAdjointPair_flowOp χ u hc Λ s plaq β r t hloop)
    (m := Sum.elim (fun j ↦ Pi.single j.1 1) (Sum.elim (fun _ ↦ 0) fun p ↦ (plaq p).2.flow)) ?_
    (d := fun _ ↦ 2) ?_
    (c := Sum.elim (fun j ↦ ‖t j.1‖) (Sum.elim (fun v ↦ ‖(r v : ℂ)‖) fun p ↦ ‖β p‖)) ?_
  · rintro (⟨e, σ, τ⟩ | v | p) q -
    · exact update_add_eq u q.2 e
    · simp [flowCfg]
    · rfl
  · rintro (⟨e, σ, τ⟩ | v | p) q hq
    · exact abs_totalOcc_hopCfg_sub_le u Λ (hloop e) (right_ne_zero_of_mul hq)
    · refine le_of_eq ?_
      simp only [flowCfg, Sum.elim_inr, Sum.elim_inl, totalOcc_update, Fintype.sum_bool,
        Pi.add_apply]
      simp [Boson.e]
      ring_nf
      norm_num
    · simp [flowCfg]
  · rintro (⟨e, σ, τ⟩ | v | p) q <;> rw [pow_one]
    · rw [flowAmp, Sum.elim_inl, Sum.elim_inl, norm_mul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      refine (norm_hopAmp_le Λ e (true, σ, τ) q).trans ?_
      have h1 := upSq_le σ (q.1 (headVertex Λ e true))
      have h2 := downSq_le τ (q.1 (headVertex Λ e !true))
      have h3 := occ_le_totalOcc q.1 (headVertex Λ e true)
      have h4 := occ_le_totalOcc q.1 (headVertex Λ e !true)
      simp only at h1 h2 h3 h4 ⊢
      linarith
    · rw [flowAmp, Sum.elim_inr, Sum.elim_inl, Sum.elim_inr, Sum.elim_inl, norm_mul, norm_mul,
        norm_bosonSq, norm_bosonSq]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      have h1 := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (q.1 v false + 1))
      have h2 := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (q.1 v true + 1))
      have h3 := occ_le_totalOcc q.1 v
      unfold Boson.level at h3
      push_cast at h1 h2 ⊢
      nlinarith [sq_nonneg (√((q.1 v false : ℝ) + 1) - √((q.1 v true : ℝ) + 1)),
        (Nat.cast_nonneg (q.1 v false) : (0 : ℝ) ≤ _), (Nat.cast_nonneg (q.1 v true) : (0 : ℝ) ≤ _)]
    · simp only [flowAmp, Sum.elim_inr, mul_one]
      exact le_mul_of_one_le_right (norm_nonneg _) (by linarith [totalOcc_nonneg q.1])

/-- **The Hamiltonian with a charged scalar field is essentially self-adjoint** on the finite
combinations of the product states, for all real electric energies `f`, on-site energies `W` and
pair amplitudes `r`, all complex hopping amplitudes `t` and magnetic couplings `β`, any flux group
and any finite lattice without links from a vertex to itself. A mass term `M φ†φ` is included. -/
theorem isSelfAdjoint_closure_hermitianHamiltonian (hloop : ∀ e, Λ.src e ≠ Λ.dst e) :
    IsSelfAdjoint (operatorOn (toL2 (configBasis Bool F V E))
      (hermitianHamiltonian χ u hc Λ s plaq β f W r t)).closure :=
  (hasGrowth_hermitianHamiltonian χ u hc Λ s plaq β f W r t hloop).isSelfAdjoint_closure
    (one_le_fockWeight u) (finite_fockWeight_le u)

variable {f W} {μ : ℝ}

/-- **The domain of the closure.** If `2 Σ_e |t_e| + Σ_v |r_v|` is less than the growth rate `μ` of
the on-site energies, then the closure of the Hamiltonian is the operator
`LGT.ChargedScalar.hilbertHamiltonian`, whose domain is that of the electric and on-site
energies. -/
theorem hilbertHamiltonian_eq_closure (hloop : ∀ e, Λ.src e ≠ Λ.dst e)
    (hf : ∀ e l, f e 0 ≤ f e l) (hμ : 0 < μ)
    (hW : ∀ v (m n : ℕ), W v 0 0 + μ * (m + n) ≤ W v m n)
    (ht : 2 * ∑ e, ‖t e‖ + ∑ v, |r v| < μ) :
    hilbertHamiltonian χ u hc Λ s plaq β f W r t =
      (operatorOn (toL2 (configBasis Bool F V E))
        (hermitianHamiltonian χ u hc Λ s plaq β f W r t)).closure :=
  eq_closure_operatorOn
    (isSelfAdjoint_closure_hermitianHamiltonian χ u hc Λ s plaq β f W r t hloop) (denseRange_toL2 _)
    (isSelfAdjoint_hilbertHamiltonian χ u hc Λ s plaq β r t hf hμ hW hloop ht)
    (toL2_mem_graph_hilbertHamiltonian χ u hc Λ s plaq β r t hf hμ hW hloop)

end ChargedScalar

end LGT

end
