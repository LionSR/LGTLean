/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.FiniteGroupTransition
import LGTLean.Net.TwistedComparison
import LGTLean.Realization.FiniteFourier
import LGTLean.Realization.HypercubicWindings

/-!
# Deconfinement at high temperature for a finite gauge group, with the magnetic term

The Kogut–Susskind Hamiltonian of a **finite** gauge group `G` on the torus `(ℤ/L)^d`, `d ≥ 2`, with
the link space `ℂ[G]`,

`H = a Σ_e h_e + β Σ_p (tr U_p + h.c.)`, `h = Σ_g w(g) (1 - Θ_g)`, `a ≥ 0`, `β ≤ 0`,

with a class function `w ≥ 0`, `w(g⁻¹) = w(g)`, and the trace in an **irreducible** unitary
representation `D` of dimension `N`. For every `ε > 0` there are `s₀ > 0` and `L₀` such that at
every temperature `T` with `a / T ≤ s₀` and `|β| / T ≤ s₀`, for `L ≥ L₀`, `4 ∣ L`, and ALL `x ≠ y`,

`Σ_j e^{-ω_j / T} ≥ N² (1 - ε) Σ_i e^{-ω'_i / T}`,

where `ω'_i` are the energies of the gauge-invariant states and `ω_j` those with a static charge `D`
at `x` and the conjugate one at `y`
(`LGT.GroupElement.exists_magnetic_deconfinement_of_isIrreducible`). It is enough that the central
elements act by numbers (`LGT.GroupElement.exists_magnetic_deconfinement_finite`). The two families
of eigenvectors exist (`LGT.GroupElement.exists_isFixedEigenbasis_kogutSusskind`). There is no
condition on the determinant of `D`.

*Proof.* The partition functions are means over the gauge transformations of the weight
`tr (e^{-H/T} Γ(g))` (`LGT.GroupElement.sum_exp_eq_sum_twisted`), which is reflection positive and
close to the one without the magnetic term, per vertex (`LGTLean/Net/TwistedComparison.lean`).

**Scope.** The temperature is high in units of the lattice couplings. For low temperature with the
magnetic term see `LGTLean/Examples/FiniteGroupStringTension.lean`. The electric energies are those
of `LGTLean/Examples/FiniteGroupTransition.lean`; `k²` on `ℤ_N`, `N ≥ 4`, is not among them.
-/

open ManyBody Matrix Finset MeasureTheory LGT.YangMills
open scoped TensorProduct Kronecker

noncomputable section

namespace LGT

namespace GroupElement

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {n : Type*} [Fintype n] [DecidableEq n]
  {V E P : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype P]
  {MM : V → Type*} [∀ v, AddCommGroup (MM v)] [∀ v, Module ℂ (MM v)]
  {κM : V → Type*} [∀ v, Fintype (κM v)] [∀ v, DecidableEq (κM v)]
  {Λ : Lattice V E} {D : G →* Matrix n n ℂ} {matter : ∀ v, Matter D (Module.End ℂ (MM v))}
  {bM : ∀ v, Module.Basis (κM v) ℂ (MM v)}

/-- **The Kogut–Susskind Hamiltonian** `a Σ_e h_e + β Σ_p (tr U_p + h.c.)`, `h = Σ_g c(g) Θ_g`. -/
def ksHamiltonian (Λ : Lattice V E) (matter : ∀ v, Matter D (Module.End ℂ (MM v))) (c : G → ℝ)
    (a β : ℝ) (plaq : P → Σ x : V, Λ.Path x x) :
    Module.End ℂ ((⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, (G →₀ ℂ))) :=
  electricHamiltonian Λ matter c a + (β : ℂ) • ∑ p, ((groupSystem Λ matter).wilsonLoop (plaq p).2 +
    (groupSystem Λ matter).wilsonLoop (plaq p).2.reverse)

/-! ### The magnetic term is diagonal -/

omit [Fintype G] [DecidableEq G] [∀ v, Fintype (κM v)] [∀ v, DecidableEq (κM v)] in
theorem linkEmb_diagEnd_groupBasis (e : E) (f : G → ℂ) (q : (∀ v, κM v) × (E → G)) :
    (groupSystem Λ matter).linkEmb e (diagEnd f) (groupBasis bM q) =
      f (q.2 e) • groupBasis bM q := by
  have h0 := GaugeSystem.tensor_linkEmb_tprod_of_eq_smul Λ
    (fun _ : E ↦ gaugeLink (𝕜 := ℂ) D) matter e (diagEnd f) (fun v ↦ bM v (q.1 v))
    (fun e ↦ (Finsupp.basisSingleOne (R := ℂ) (q.2 e) : G →₀ ℂ)) (c := f (q.2 e)) (by
      rw [Finsupp.coe_basisSingleOne, diagEnd_single, mul_one, Finsupp.smul_single, smul_eq_mul,
        mul_one])
  rw [productBasis_apply]
  exact h0

omit [Fintype G] [DecidableEq G] [∀ v, Fintype (κM v)] [∀ v, DecidableEq (κM v)] in
/-- The Wilson lines are diagonal in the basis of the group elements. -/
theorem wilsonLine_groupBasis : ∀ {x y : V} (p : Λ.Path x y) (m m' : n)
    (q : (∀ v, κM v) × (E → G)),
    (groupSystem Λ matter).wilsonLine p m m' (groupBasis bM q) =
      D (p.holonomy q.2) m m' • groupBasis bM q
  | _, _, .nil _, m, m', q => by
    by_cases h : m = m'
    · subst h
      simp [Lattice.Path.holonomy]
    · simp [Lattice.Path.holonomy, Matrix.one_apply_ne h]
  | _, _, .forward e p, m, m', q => by
    rw [GaugeSystem.wilsonLine_forward, Matrix.mul_apply, LinearMap.sum_apply,
      Lattice.Path.holonomy, map_mul, Matrix.mul_apply, Finset.sum_smul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_apply_eq_comp, wilsonLine_groupBasis p, map_smul]
    change D (p.holonomy q.2) k m' • (groupSystem Λ matter).linkEmb e (diagEnd fun h ↦ D h m k)
      (groupBasis bM q) = _
    rw [linkEmb_diagEnd_groupBasis, smul_smul, mul_comm]
  | _, _, .backward e p, m, m', q => by
    rw [GaugeSystem.wilsonLine_backward, Matrix.mul_apply, LinearMap.sum_apply,
      Lattice.Path.holonomy, map_mul, Matrix.mul_apply, Finset.sum_smul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_apply_eq_comp, wilsonLine_groupBasis p, map_smul]
    change D (p.holonomy q.2) k m' • (groupSystem Λ matter).linkEmb e
      (diagEnd fun h ↦ D h⁻¹ m k) (groupBasis bM q) = _
    rw [linkEmb_diagEnd_groupBasis, smul_smul, mul_comm]

/-- The magnetic energy of a configuration, `Σ_p 2 Re tr D(U_p)`. -/
def plaquetteSum (D : G →* Matrix n n ℂ) (plaq : P → Σ x : V, Λ.Path x x) (U : E → G) : ℝ :=
  ∑ p, 2 * (D ((plaq p).2.holonomy U)).trace.re

theorem toMatrix_wilsonLoop_add (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ) {x : V}
    (p : Λ.Path x x) :
    LinearMap.toMatrix (groupBasis bM) (groupBasis bM) ((groupSystem Λ matter).wilsonLoop p +
      (groupSystem Λ matter).wilsonLoop p.reverse) =
        1 ⊗ₖ diagonal fun U ↦ ((2 * (D (p.holonomy U)).trace.re : ℝ) : ℂ) := by
  have h1 : ∀ (p : Λ.Path x x) (q : (∀ v, κM v) × (E → G)),
      (groupSystem Λ matter).wilsonLoop p (groupBasis bM q) =
        (D (p.holonomy q.2)).trace • groupBasis bM q := fun p q ↦ by
    rw [GaugeSystem.wilsonLoop, Matrix.trace, LinearMap.sum_apply, Matrix.trace, Finset.sum_smul]
    exact Finset.sum_congr rfl fun m _ ↦ wilsonLine_groupBasis p m m q
  ext q' q
  rw [LinearMap.toMatrix_apply, LinearMap.add_apply, h1, h1, ← add_smul, map_smul,
    Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul,
    Lattice.Path.holonomy_reverse, GroupFold.map_inv_eq_conjTranspose hU, trace_conjTranspose,
    Complex.star_def, Complex.add_conj, ← diagonal_one, diagonal_kronecker_diagonal,
    diagonal_apply]
  by_cases h : q = q'
  · subst h
    simp
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h), mul_zero]

/-- **The matrix of the Hamiltonian.** -/
theorem toMatrix_ksHamiltonian (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ) (c : G → ℝ)
    (a β β₀ : ℝ) (plaq : P → Σ x : V, Λ.Path x x) :
    -((β₀ : ℂ) • LinearMap.toMatrix (groupBasis bM) (groupBasis bM)
      (ksHamiltonian Λ matter c a β plaq)) =
        1 ⊗ₖ GroupFold.energy c (β₀ * a) fun U ↦ -(β₀ * β) * plaquetteSum D plaq U := by
  have h1 : LinearMap.toMatrix (groupBasis bM) (groupBasis bM) (electricHamiltonian Λ matter c a) =
      1 ⊗ₖ ((a : ℂ) • ∑ e : E, oneSite e (convolutionMatrix fun g ↦ (c g : ℂ))) := by
    rw [electricHamiltonian, map_sum]
    simp only [map_smul, toMatrix_linkEmb, toMatrix_electric]
    ext p q
    simp only [Matrix.sum_apply, Matrix.smul_apply, kroneckerMap_apply, smul_eq_mul, mul_sum]
    exact sum_congr rfl fun e _ ↦ by ring
  have h2 : LinearMap.toMatrix (groupBasis bM) (groupBasis bM)
      (∑ p, ((groupSystem Λ matter).wilsonLoop (plaq p).2 +
        (groupSystem Λ matter).wilsonLoop (plaq p).2.reverse)) =
          1 ⊗ₖ diagonal fun U ↦ (plaquetteSum D plaq U : ℂ) := by
    rw [map_sum]
    simp only [toMatrix_wilsonLoop_add hU]
    ext p q
    simp only [Matrix.sum_apply, kroneckerMap_apply, diagonal_apply, ← mul_sum, plaquetteSum]
    split_ifs <;> simp [Finset.mul_sum]
  rw [ksHamiltonian, map_add, map_smul, h1, h2, GroupFold.energy]
  ext p q
  simp only [Matrix.neg_apply, Matrix.smul_apply, Matrix.add_apply, kroneckerMap_apply,
    diagonal_apply, smul_eq_mul]
  split_ifs <;> push_cast <;> ring

/-! ### The partition functions -/

omit [Fintype V] in
theorem pull_act_eq (g : V → G) : GroupFold.pull (GroupFold.act Λ.src Λ.dst g) =
    piKronecker fun e ↦ linkShift (g (Λ.src e)) (g (Λ.dst e)) := by
  ext U U'
  rw [piKronecker_apply, GroupFold.pull, of_apply]
  simp only [linkShift, of_apply, Fintype.prod_boole]
  refine if_congr ?_ rfl rfl
  rw [funext_iff]
  refine forall_congr' fun e ↦ ?_
  rw [GroupFold.act]
  constructor
  · intro h
    rw [← h]
    group
  · intro h
    rw [h]
    group

/-- **The trace of the Gibbs operator with a gauge transformation.** -/
theorem trace_exp_ksHamiltonian (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ) (c : G → ℝ)
    (a β β₀ : ℝ) (plaq : P → Σ x : V, Λ.Path x x) (g : V → G) :
    (NormedSpace.exp (-((β₀ : ℂ) • LinearMap.toMatrix (groupBasis bM) (groupBasis bM)
      (ksHamiltonian Λ matter c a β plaq))) *
        LinearMap.toMatrix (groupBasis bM) (groupBasis bM) (gaugeHom Λ matter g)).trace =
      (YangMills.chargeMatrix bM matter g).trace * GroupFold.twisted Λ.src Λ.dst c (β₀ * a)
        (fun U ↦ -(β₀ * β) * plaquetteSum D plaq U) g := by
  rw [toMatrix_ksHamiltonian hU, exp_one_kronecker, toMatrix_gauge, ← mul_kronecker_mul,
    trace_kronecker, Matrix.one_mul, GroupFold.twisted, pull_act_eq]

/-- The Hamiltonian commutes with the gauge transformations. -/
theorem commute_gaugeHom_ksHamiltonian {c : G → ℝ} (hc : ClassHeat.IsReal c) (a β : ℝ)
    (plaq : P → Σ x : V, Λ.Path x x) (g : V → G) :
    Commute (gaugeHom Λ matter g) (ksHamiltonian Λ matter c a β plaq) :=
  (commute_gaugeHom_electricHamiltonian hc a g).add_right <| Commute.smul_right
    (Commute.sum_right _ _ _ fun p _ ↦
      (commute_of_conjAlgEquiv_apply_eq (𝕜 := ℂ)
        ((groupSystem Λ matter).conj_gauge_wilsonLoop g (plaq p).2)).add_right
      (commute_of_conjAlgEquiv_apply_eq (𝕜 := ℂ)
        ((groupSystem Λ matter).conj_gauge_wilsonLoop g (plaq p).2.reverse))) _

/-- The Hamiltonian is symmetric. -/
theorem basisInner_ksHamiltonian (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ) {c : G → ℝ}
    (hc : ClassHeat.IsReal c) (a β : ℝ) (plaq : P → Σ x : V, Λ.Path x x)
    (x y : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, (G →₀ ℂ))) :
    basisInner (groupBasis bM) (ksHamiltonian Λ matter c a β plaq x) y =
      basisInner (groupBasis bM) x (ksHamiltonian Λ matter c a β plaq y) := by
  have h1 : ∀ p, ∀ x y, basisInner (groupBasis bM) (((groupSystem Λ matter).wilsonLoop (plaq p).2 +
      (groupSystem Λ matter).wilsonLoop (plaq p).2.reverse) x) y =
        basisInner (groupBasis bM) x (((groupSystem Λ matter).wilsonLoop (plaq p).2 +
          (groupSystem Λ matter).wilsonLoop (plaq p).2.reverse) y) := fun p x y ↦ by
    set X := LinearMap.toMatrix (groupBasis bM) (groupBasis bM)
      ((groupSystem Λ matter).wilsonLoop (plaq p).2 +
        (groupSystem Λ matter).wilsonLoop (plaq p).2.reverse) with hX
    have h2 : Xᴴ = X := by
      rw [hX, toMatrix_wilsonLoop_add hU, conjTranspose_kronecker, conjTranspose_one,
        diagonal_conjTranspose]
      congr 2
      funext U
      exact Complex.conj_ofReal _
    have h3 : ∀ x y : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, (G →₀ ℂ)),
        basisInner (groupBasis bM) x y =
          star ⇑((groupBasis bM).repr x) ⬝ᵥ ⇑((groupBasis bM).repr y) := fun x y ↦ by
      rw [basisInner_eq_sum _ (Finset.subset_univ _)]
      rfl
    rw [h3, h3, ← LinearMap.toMatrix_mulVec_repr (groupBasis bM) (groupBasis bM),
      ← LinearMap.toMatrix_mulVec_repr (groupBasis bM) (groupBasis bM), ← hX, star_mulVec,
      ← dotProduct_mulVec, h2]
  rw [ksHamiltonian, LinearMap.add_apply, LinearMap.add_apply, map_add, map_add,
    LinearMap.add_apply, basisInner_electricHamiltonian hc, LinearMap.smul_apply,
    LinearMap.smul_apply, map_smulₛₗ, LinearMap.smul_apply, map_smul, LinearMap.sum_apply,
    LinearMap.sum_apply, map_sum, map_sum, LinearMap.sum_apply, Complex.conj_ofReal]
  simp only [h1]

/-- **The gauge-invariant states have an orthonormal basis of eigenvectors of the Hamiltonian.** -/
theorem exists_isFixedEigenbasis_kogutSusskind (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ)
    {c : G → ℝ} (hc : ClassHeat.IsReal c) (a β : ℝ) (plaq : P → Σ x : V, Λ.Path x x)
    (hM : ∀ v g x y, basisInner (bM v) (((matter v).charge g : Module.End ℂ (MM v)) x)
      (((matter v).charge g : Module.End ℂ (MM v)) y) = basisInner (bM v) x y) :
    ∃ (J : Finset ((∀ v, κM v) × (E → G)))
      (φ : J → (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, (G →₀ ℂ))) (ω : J → ℝ),
      IsFixedEigenbasis (groupBasis bM) (gaugeHom Λ matter) (ksHamiltonian Λ matter c a β plaq)
        φ ω :=
  exists_isFixedEigenbasis (basisInner_gaugeHom hM) (basisInner_ksHamiltonian hU hc a β plaq)
    (commute_gaugeHom_ksHamiltonian hc a β plaq)

/-- **The partition function of the gauge-invariant states with static charges.** -/
theorem sum_exp_eq_sum_twisted (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ) (c : G → ℝ)
    (a β β₀ : ℝ) (plaq : P → Σ x : V, Λ.Path x x)
    (hM : ∀ v g x y, basisInner (bM v) (((matter v).charge g : Module.End ℂ (MM v)) x)
      (((matter v).charge g : Module.End ℂ (MM v)) y) = basisInner (bM v) x y)
    {J : Type*} [Fintype J] {φ : J → (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, (G →₀ ℂ))} {ω : J → ℝ}
    (hφ : IsFixedEigenbasis (groupBasis bM) (gaugeHom Λ matter)
      (ksHamiltonian Λ matter c a β plaq) φ ω) :
    ∑ j, (Real.exp (-(β₀ * ω j)) : ℂ) = (Fintype.card (V → G) : ℂ)⁻¹ * ∑ g : V → G,
      (∏ v, ∑ k, (bM v).repr (((matter v).charge (g v) : Module.End ℂ (MM v)) (bM v k)) k) *
        GroupFold.twisted Λ.src Λ.dst c (β₀ * a)
          (fun U ↦ -(β₀ * β) * plaquetteSum D plaq U) g := by
  rw [hφ.sum_exp (basisInner_gaugeHom hM) β₀]
  simp only [trace_exp_ksHamiltonian hU, YangMills.trace_chargeMatrix]

/-! ### Deconfinement -/

/-- A symmetric sum over the ordered pairs of directions. -/
theorem sum_ordered_pairs {d : ℕ} (F : Fin d → Fin d → ℝ) (hF : ∀ j k, F j k = F k j) :
    ∑ j, ∑ k, (if j = k then 0 else F j k) =
      ∑ q : {μν : Fin d × Fin d // μν.1 < μν.2}, 2 * F q.val.1 q.val.2 := by
  have h2 : ∑ j, ∑ k, (if j = k then 0 else F j k) =
      ∑ q : Fin d × Fin d, ((if q.1 < q.2 then F q.1 q.2 else 0) +
        if q.2 < q.1 then F q.2 q.1 else 0) := by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun j _ ↦ sum_congr rfl fun k _ ↦ ?_
    rcases lt_trichotomy j k with h | h | h
    · simp [h, h.ne, h.not_gt]
    · simp [h]
    · simp [h, h.ne', h.not_gt, hF j k]
  have h3 : ∑ q : Fin d × Fin d, (if q.2 < q.1 then F q.2 q.1 else 0) =
      ∑ q : Fin d × Fin d, if q.1 < q.2 then F q.1 q.2 else 0 :=
    Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun q ↦ rfl
  rw [h2, sum_add_distrib, h3, ← two_mul, ← mul_sum]
  congr 1
  rw [← sum_filter]
  exact sum_subtype _ (fun q : Fin d × Fin d ↦ by simp) fun q : Fin d × Fin d ↦ F q.1 q.2

omit [Fintype G] [DecidableEq G] in
/-- The sum over the squares with ordered pairs of directions is that over the plaquettes. -/
theorem plaquetteSum_hypercubic {d L : ℕ} [NeZero L] (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ)
    (U : (Fin d → ZMod L) × Fin d → G) :
    plaquetteSum D (QuantumDouble.hypercubicPlaquettes L d) U = GroupFold.squareSum D U := by
  have h1 : ∀ p : (Fin d → ZMod L) × {μν : Fin d × Fin d // μν.1 < μν.2},
      (D ((QuantumDouble.hypercubicPlaquettes L d p).2.holonomy U)).trace.re =
        GroupFold.square D U p.1 p.2.val.1 p.2.val.2 := fun p ↦ by
    refine congrArg (fun g ↦ (D g).trace.re) ?_
    exact holonomy_hypercubicPlaquette U p.1 p.2.val.1 p.2.val.2
  simp only [plaquetteSum, h1]
  rw [Fintype.sum_prod_type, GroupFold.squareSum]
  exact sum_congr rfl fun x _ ↦
    (sum_ordered_pairs (GroupFold.square D U x) fun j k ↦ GroupFold.square_comm hU U x j k).symm

/-- **Deconfinement at high temperature for the Kogut–Susskind Hamiltonian of a finite gauge
group.** Let `h = Σ_g w(g) (1 - Θ_g)` with a class function `w ≥ 0`, `w(g⁻¹) = w(g)`, let `D` be a
unitary representation of dimension `N` in which the central elements act by numbers, for example an
irreducible one, and let `d ≥ 2` and `ε > 0`. There are `s₀ > 0` and `L₀`
such that the following holds for `H = a Σ_e h_e + β Σ_p (tr U_p + h.c.)`, `β₀ a ≥ 0`, `β₀ β ≤ 0`,
on `(ℤ/L)^d`, `L ≥ L₀`, `4 ∣ L`, with `β₀ a ≤ s₀`, `β₀ |β| ≤ s₀`, and ALL `x ≠ y`:
`Σ_j e^{-β₀ ω_j} ≥ N² (1 - ε) Σ_i e^{-β₀ ω₀_i}`, and the second sum is positive, for the energies
`ω_j` of the gauge-invariant states with a static charge `D` at `x` and the conjugate one at `y`,
and `ω₀_i` of those without charges. -/
theorem exists_magnetic_deconfinement_finite {w : G → ℝ} (hw : ClassHeat.IsLaplaceWeight w)
    (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ)
    (hcen : ∀ z ∈ Subgroup.center G, ∃ ζ : ℂ, D z = ζ • 1) {d : ℕ} (hd : 2 ≤ d) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L → 4 ∣ L →
      ∀ {a β β₀ : ℝ}, 0 ≤ β₀ * a → β₀ * a ≤ s₀ → β₀ * β ≤ 0 → -(β₀ * β) ≤ s₀ →
      ∀ {x y : Fin d → ZMod L}, x ≠ y → ∀ {J₀ J : Type*} [Fintype J₀] [Fintype J]
        {φ₀ : J₀ → (⨂[ℂ] _ : Fin d → ZMod L, ℂ) ⊗[ℂ]
          (⨂[ℂ] _ : (Fin d → ZMod L) × Fin d, (G →₀ ℂ))}
        {φ : J → (⨂[ℂ] v, ((pairColour x y v).Index n → ℂ)) ⊗[ℂ]
          (⨂[ℂ] _ : (Fin d → ZMod L) × Fin d, (G →₀ ℂ))} {ω₀ : J₀ → ℝ} {ω : J → ℝ},
        IsFixedEigenbasis (groupBasis (noMatterBasis _))
          (gaugeHom (hypercubicTorus L d) (noMatter _ D))
          (ksHamiltonian (hypercubicTorus L d) (noMatter _ D) (ClassHeat.laplace w) a β
            (QuantumDouble.hypercubicPlaquettes L d)) φ₀ ω₀ →
        IsFixedEigenbasis (groupBasis fun v ↦ Pi.basisFun ℂ ((pairColour x y v).Index n))
          (gaugeHom (hypercubicTorus L d) (quarkPair D x y))
          (ksHamiltonian (hypercubicTorus L d) (quarkPair D x y) (ClassHeat.laplace w) a β
            (QuantumDouble.hypercubicPlaquettes L d)) φ ω →
          0 < ∑ i, Real.exp (-(β₀ * ω₀ i)) ∧
          (Fintype.card n : ℝ) ^ 2 * (1 - ε) * ∑ i, Real.exp (-(β₀ * ω₀ i)) ≤
            ∑ j, Real.exp (-(β₀ * ω j)) := by
  classical
  let _ : MeasurableSpace G := ⊤
  have : MeasurableSingletonClass G := ⟨fun _ ↦ trivial⟩
  have hc := ClassHeat.isReal_laplace hw
  obtain ⟨s₀, hs₀, L₀, h⟩ := GroupFold.exists_twisted_order hc (ClassHeat.laplace_nonpos hw) hU hd
    (half_pos hε)
  refine ⟨s₀, hs₀, L₀, fun L _ hL h4 a β β₀ hs hss hb hbs x y hxy J₀ J _ _ φ₀ φ ω₀ ω h₀ hφ ↦ ?_⟩
  obtain ⟨col, hcol⟩ := exists_twoColouring (d := d) ((by norm_num : 2 ∣ 4).trans h4)
  obtain ⟨W, hWe, hW0, h1, h2⟩ := h (β₀ * a) (-(β₀ * β)) hs hss (neg_nonneg.2 hb) hbs L hL h4 hcol
    x y
  have hWe' : ∀ g, GroupFold.twisted (hypercubicTorus L d).src (hypercubicTorus L d).dst
      (ClassHeat.laplace w) (β₀ * a) (fun U ↦ -(β₀ * β) *
        plaquetteSum D (QuantumDouble.hypercubicPlaquettes L d) U) g = W g := fun g ↦ by
    simp only [plaquetteSum_hypercubic hU]
    exact hWe g
  set q : ℝ := (Fintype.card ((Fin d → ZMod L) → G) : ℝ)⁻¹ with hq
  have hq0 : 0 < q := inv_pos.2 (Nat.cast_pos.2 Fintype.card_pos)
  have hqc : (Fintype.card ((Fin d → ZMod L) → G) : ℂ)⁻¹ = (q : ℂ) := by
    rw [hq]
    push_cast
    rfl
  -- the states without charges
  have hZ : ∑ i, Real.exp (-(β₀ * ω₀ i)) = q * ∑ g, W g := by
    have h3 := sum_exp_eq_sum_twisted (matter := noMatter _ D) (bM := noMatterBasis _) hU
      (ClassHeat.laplace w) a β β₀ (QuantumDouble.hypercubicPlaquettes L d) (fun _ _ _ _ ↦ rfl) h₀
    have h5 : ∀ (v : Fin d → ZMod L) (g : G) (k : Unit), (noMatterBasis _ v).repr
        (((noMatter _ D v).charge g : Module.End ℂ ℂ) (noMatterBasis _ v k)) k = 1 :=
      fun v g k ↦ by
        change (noMatterBasis _ v).repr (noMatterBasis _ v k) k = 1
        rw [Module.Basis.repr_self, Finsupp.single_eq_same]
    simp only [h5, univ_unique, sum_const, card_singleton, one_smul, prod_const_one, one_mul, hWe',
      hqc] at h3
    exact_mod_cast h3
  -- the pair
  set N : ℝ := (Fintype.card n : ℝ) with hN
  have hpair : ∑ j, Real.exp (-(β₀ * ω j)) =
      q * ∑ g, ((D (g x)).trace * star (D (g y)).trace).re * W g := by
    have h3 := sum_exp_eq_sum_twisted (matter := quarkPair D x y)
      (bM := fun v ↦ Pi.basisFun ℂ ((pairColour x y v).Index n)) hU (ClassHeat.laplace w) a β β₀
      (QuantumDouble.hypercubicPlaquettes L d)
      (fun v g ↦ basisInner_static_charge (fun g ↦ staticColour_hom_mem_unitaryGroup hU g _) g) hφ
    simp only [prod_trace_quarkPair hU hxy, hWe', hqc] at h3
    rw [← Complex.ofReal_sum] at h3
    have h5 := congrArg Complex.re h3
    rw [Complex.ofReal_re, Complex.re_ofReal_mul, Complex.re_sum] at h5
    simpa only [Complex.re_mul_ofReal] using h5
  rw [hZ, hpair]
  exact ⟨mul_pos hq0 h1, le_mul_sum_trace hU hcen hq0.le hW0 h2⟩

/-- **Deconfinement at high temperature for the Kogut–Susskind Hamiltonian of a finite gauge
group**, for an irreducible representation. Let `h = Σ_g w(g) (1 - Θ_g)` with a class function
`w ≥ 0`, `w(g⁻¹) = w(g)`, let `D` be an irreducible unitary representation of dimension `N`,
`d ≥ 2` and `ε > 0`. There are `s₀ > 0` and `L₀` such that the following holds for
`H = a Σ_e h_e + β Σ_p (tr U_p + h.c.)`, `β₀ a ≥ 0`, `β₀ β ≤ 0`, on `(ℤ/L)^d`, `L ≥ L₀`, `4 ∣ L`,
with `β₀ a ≤ s₀`, `β₀ |β| ≤ s₀`, and ALL `x ≠ y`: `Σ_j e^{-β₀ ω_j} ≥ N² (1 - ε) Σ_i e^{-β₀ ω₀_i}`,
and the second sum is positive, for the energies `ω_j` of the gauge-invariant states with a static
charge `D` at `x` and the conjugate one at `y`, and `ω₀_i` of those without charges. -/
theorem exists_magnetic_deconfinement_of_isIrreducible {w : G → ℝ}
    (hw : ClassHeat.IsLaplaceWeight w) (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ)
    [(Matrix.mulVecRepresentation D).IsIrreducible] {d : ℕ} (hd : 2 ≤ d) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L → 4 ∣ L →
      ∀ {a β β₀ : ℝ}, 0 ≤ β₀ * a → β₀ * a ≤ s₀ → β₀ * β ≤ 0 → -(β₀ * β) ≤ s₀ →
      ∀ {x y : Fin d → ZMod L}, x ≠ y → ∀ {J₀ J : Type*} [Fintype J₀] [Fintype J]
        {φ₀ : J₀ → (⨂[ℂ] _ : Fin d → ZMod L, ℂ) ⊗[ℂ]
          (⨂[ℂ] _ : (Fin d → ZMod L) × Fin d, (G →₀ ℂ))}
        {φ : J → (⨂[ℂ] v, ((pairColour x y v).Index n → ℂ)) ⊗[ℂ]
          (⨂[ℂ] _ : (Fin d → ZMod L) × Fin d, (G →₀ ℂ))} {ω₀ : J₀ → ℝ} {ω : J → ℝ},
        IsFixedEigenbasis (groupBasis (noMatterBasis _))
          (gaugeHom (hypercubicTorus L d) (noMatter _ D))
          (ksHamiltonian (hypercubicTorus L d) (noMatter _ D) (ClassHeat.laplace w) a β
            (QuantumDouble.hypercubicPlaquettes L d)) φ₀ ω₀ →
        IsFixedEigenbasis (groupBasis fun v ↦ Pi.basisFun ℂ ((pairColour x y v).Index n))
          (gaugeHom (hypercubicTorus L d) (quarkPair D x y))
          (ksHamiltonian (hypercubicTorus L d) (quarkPair D x y) (ClassHeat.laplace w) a β
            (QuantumDouble.hypercubicPlaquettes L d)) φ ω →
          0 < ∑ i, Real.exp (-(β₀ * ω₀ i)) ∧
          (Fintype.card n : ℝ) ^ 2 * (1 - ε) * ∑ i, Real.exp (-(β₀ * ω₀ i)) ≤
            ∑ j, Real.exp (-(β₀ * ω j)) :=
  exists_magnetic_deconfinement_finite hw hU (fun _ hz ↦ RepBasis.exists_eq_smul_one_of_mem_center D
    hz) hd hε

end GroupElement

end LGT

end
