/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.FluxMatter.FermionicInvariantOperators
import LGTLean.Models.FluxMatter.ProtectedSimulation
import LGTLean.Reduction.Digital.RotatedLocalObservable

/-!
# Digital simulation of `U(1)` lattice gauge theory with interlaced gauge transformations

The Kogut–Susskind Hamiltonian with fermions, integer fluxes without a bound, electric energies
`f_e(l)`, masses `μ_v`, hopping amplitudes `t_e`, plaquettes `β_p` and local terms `W_j` that need
not be gauge invariant is simulated by a product formula of any order over any grouping of the
terms, for a cutoff `|l_e - ℓ_e| ≤ r L` of the fluxes. After every step the gauge transformation
`R = e^{(2πi / M₀) Σ_v a_v G_v}` is applied.

* `LGT.FluxMatter.exists_protecting_angles`: there are integers `1 ≤ a_v ≤ (2 g r + 2)^{n-1}` such
  that every matrix element of a term `W_j` that changes a Gauss law changes `Σ_v a_v G_v` by an
  integer that is not a multiple of `M₀ = (2 g r + 2)^n`.
* `LGT.FluxMatter.norm_rotated_formula_pow_sub_starProjection_le`: for a state with `G_v = n₀` the
  part of the simulated state with `G_v ≠ n₀` has norm at most
  `(τ / N) (M₀ + 2 γ + τ γ (M₀ + 3 γ) z (S' + 6 S)) (Σ_{j : v ∈ T_j} δ_j) ‖x‖`.
* `LGT.FluxMatter.norm_inner_sub_inner_rotated_formula_pow_le`: if every matrix element of a `W_j`
  changes a Gauss law, `N M₀` steps simulate a local observable in the theory without the `W_j` up
  to `4 γ² z (S + S') (τ² / N) e^{8zSγ|τ|} |X| S ‖O‖ ‖x‖²`, for observables `O` localized in `X`,
  gauge invariant or not.
* `LGT.FluxMatter.norm_inner_sub_inner_rotated_formula_pow_le_of_le`: the same for the theory
  without a cutoff, with the truncation error of a local observable added. The cutoff does not
  depend on the number of links.
* `LGT.FluxMatter.commute_hopLoopTerms_gaussOp`: the hopping terms and the plaquettes commute with
  the Gauss laws.

Here `z` bounds the number of vertices of a term, `δ_j ≥ ‖W_j‖`, `r` the change of a flux under a
`W_j`, `g` the number of links at a vertex, `n` the number of vertices in a ball of radius `z - 1`,
`S` the norms of the terms at a vertex and `S'` the changes of the electric and the mass terms at a
vertex under one term within the cutoff. The number of vertices and the size of the `a_v` do not
enter, nor does the order of the formula except in the condition that it is at least one,
and there is no penalty in the Hamiltonian, so that no strength of a penalty enters either.

The cutoff enters through `S'` only, which contains the largest change `d_e` of the electric energy
of a link when its flux changes by at most `r` within the cutoff: at most `2 κ r² L` for
`f_e(l) = κ l²` and `ℓ_e = 0`. In this bound it cannot be avoided for such an energy, since the
commutator of `l²` with a term that changes the flux is unbounded.

*Sources.* The interlaced gauge transformations are those of Tran, Su, Carney and Taylor,
arXiv:2006.16248, `main-arxiv.tex`, lines 722–850. The bound is not in the source.
-/

open Finset ManyBody ProductFormula
open scoped lp InnerProductSpace

noncomputable section

namespace LGT

namespace FluxMatter

open AbelianFlux HardCoreBoson GaugeSystem

variable {G : Type*} [Group G] (c : G →* ℂˣ) {V E : Type*} [LinearOrder V] [Fintype V] [Fintype E]
  [DecidableEq E] (Λ : Lattice V E) (s : V → ℤ)

/-- The hopping terms and the plaquettes commute with the Gauss laws. -/
theorem commute_hopLoopTerms_gaussOp (hloop : ∀ e, Λ.src e ≠ Λ.dst e) {P : Type*}
    (plaq : P → Σ x : V, Λ.Path x x) (β : P → ℂ) (t : E → ℂ) (i : E ⊕ P) (v : V) :
    Commute (hopLoopTerms c Λ s plaq β t i) (gaussOp c Λ s v) := by
  have hhop : ∀ {x y : V} (p : Λ.Path x y), x ≠ y →
      Commute ((system (integerPairing c) 1 (integerPairing_one c) Λ s).fermionHopping
        (fun _ ↦ parity ℂ) p) (gaussOp c Λ s v) := fun {x y} p hxy ↦
    commute_gaussOp_of_mem_closure_fermion c Λ s
      (Submonoid.subset_closure (Or.inr ⟨x, y, p, hxy, rfl⟩)) v
  have hloop' : ∀ {x : V} (p : Λ.Path x x),
      Commute ((system (integerPairing c) 1 (integerPairing_one c) Λ s).wilsonLoop p)
        (gaussOp c Λ s v) := fun {x} p ↦
    commute_gaussOp_of_mem_closure_fermion c Λ s (Submonoid.subset_closure (Or.inl ⟨x, p, rfl⟩)) v
  rcases i with e | p
  · exact ((hhop _ (hloop e)).smul_left _).add_left ((hhop _ (hloop e).symm).smul_left _)
  · exact ((hloop' _).smul_left _).add_left ((hloop' _).smul_left _)

/-- **Angles that protect every local perturbation of the `U(1)` theory.** On a lattice with at most
`g` links at a vertex, let the balls of radius `z - 1` of the graph `Γ` have at most `n` vertices.
There are integers `1 ≤ a_v ≤ (2 g r + 2)^{n - 1}` such that every matrix element that changes a
Gauss law, of a local term on a connected set of at most `z` vertices that changes a flux by at most
`r`, changes `Σ_v a_v G_v` by an integer that is not a multiple of `(2 g r + 2)^n`. -/
theorem exists_protecting_angles (hloop : ∀ e, Λ.src e ≠ Λ.dst e) (Γ : SimpleGraph V) {z n g : ℕ}
    (hn : ∀ x, #(graphBall Γ x (z - 1)) ≤ n) (hg : ∀ x, #{e | x ∈ Λ.linkEnds e} ≤ g) (r : ℕ) :
    ∃ a : V → ℤ, (∀ v, 1 ≤ a v ∧ a v ≤ (2 * g * r + 2) ^ (n - 1)) ∧
      ∀ {J : Type*} {T : J → Finset V} {W : J → Module.End ℂ (StateSpace ℂ ℤ V E)} {δ : J → ℝ},
        IsPerturbation c Λ s T W δ r → ∀ j, IsConnectedIn Γ (T j) → #(T j) ≤ z →
        ∀ q q', (configBasis ℤ V E).repr (W j (configBasis ℤ V E q)) q' ≠ 0 →
        ∀ v, gaussValue Λ s v q' ≠ gaussValue Λ s v q →
          ¬(((2 * g * r + 2) ^ n : ℕ) : ℤ) ∣
            ∑ u, a u * (gaussValue Λ s u q' - gaussValue Λ s u q) := by
  classical
  obtain ⟨a, ha, key⟩ := exists_rotation_angles
    (fun v ↦ gaussLaw_mem_vertexNet (S := system (integerPairing c) 1 (integerPairing_one c) Λ s)
      (fun _ ↦ parity_mul_self) (isGaussLaw_gaussOp c Λ s) v)
    (gaussOp_configBasis c Λ s) Γ hn (2 * g * r + 1)
  refine ⟨a, fun v ↦ by
    have := ha v
    push_cast at this
    rwa [add_assoc] at this, fun hW j hT hTz q q' hj v hne ↦
      key (hW.mem j) hT hTz q q' hj (fun u ↦ ?_) v hne⟩
  have h1 := abs_gaussValue_sub_le Λ s hloop (hg u) (ℓ := q.2) (w := r) (q := q') (q' := q)
    (fun e ↦ hW.flux_le j e q q' hj) (fun e ↦ by simp)
  push_cast
  exact h1

section Simulation

variable {c Λ s} {P J K : Type*} [Fintype P] [DecidableEq P] [Fintype J] [Fintype K] [DecidableEq K]
  {plaq : P → Σ x : V, Λ.Path x x} {β : P → ℂ} {f : E → ℤ → ℝ} {μ : V → ℝ} {t : E → ℂ}
  {T : J → Finset V} {W : J → Module.End ℂ (StateSpace ℂ ℤ V E)} {δ : J → ℝ} {ℓ : E → ℤ}
  {L r : ℕ} {d : E → ℝ}

omit [Fintype P] [DecidableEq P] [Fintype J] in
/-- The terms are bounded within the cutoff. -/
private theorem exists_windowTerms [Finite P] [Finite J] (hloop : ∀ e, Λ.src e ≠ Λ.dst e)
    (hflow : ∀ p e, |(plaq p).2.flow e| ≤ 1) (hW : IsPerturbation c Λ s T W δ r) (hr : 0 < r) :
    ∃ ε, WindowTerms (gaussNet c Λ s) (configBasis ℤ V E)
      (fun q ↦ ∀ e, fluxHeight r (ℓ e) (q.2 e) ≤ L) (Sum.elim Λ.linkEnds fun v ↦ {v})
      (siteTerms c Λ s f μ)
      (Sum.elim (fun e q ↦ f e (q.2 e)) fun v q ↦ if q.1 v then μ v else 0) ε
      (Sum.elim (Sum.elim Λ.linkEnds fun p ↦ (plaq p).2.vertices) T)
      (Sum.elim (hopLoopTerms c Λ s plaq β t) W)
      (Sum.elim (Sum.elim (fun e ↦ ‖t e‖) fun p ↦ 2 * ‖β p‖) δ) := by
  classical
  have := Fintype.ofFinite P
  have := Fintype.ofFinite J
  have hT : ∀ j, IsConnectedIn (⊤ : SimpleGraph V) (T j) := fun j ↦ by
    rw [IsConnectedIn, SimpleGraph.induce_top]
    exact SimpleGraph.preconnected_top
  -- the electric energies are bounded within the cutoff
  have hfb : ∀ e, ∃ B : ℝ, 0 ≤ B ∧ ∀ l : ℤ, |l - ℓ e| ≤ (r * L : ℕ) → |f e l| ≤ B := fun e ↦ by
    obtain ⟨B, hB⟩ := ((Set.finite_Icc (ℓ e - (r * L : ℕ)) (ℓ e + (r * L : ℕ))).image
      fun l ↦ |f e l|).bddAbove
    refine ⟨max B 0, le_max_right _ _, fun l hl ↦ (hB ⟨l, ?_, rfl⟩).trans (le_max_left _ _)⟩
    have := abs_le.1 hl
    exact ⟨by linarith, by linarith⟩
  choose ε hε0 hε using hfb
  -- the assumptions of the protection, with bounds that will not enter
  let F : V → ℝ := fun x ↦ ∑ e with x ∈ Λ.linkEnds e, Real.exp (0 * 2) * (ε e + ‖t e‖) +
    Real.exp 0 * |μ x| +
    ∑ p with x ∈ (plaq p).2.vertices, Real.exp (0 * #(plaq p).2.vertices) * (2 * ‖β p‖) +
    ∑ j with x ∈ T j, Real.exp (0 * #(T j)) * δ j
  let F' : E → ℝ := fun e ↦ ‖t e‖ + 2 * ∑ p with (plaq p).2.flow e ≠ 0, ‖β p‖ +
    ∑ j with Λ.linkEnds e ⊆ T j, δ j
  have hF : ∀ x, 0 ≤ F x := fun x ↦ by
    have h1 : 0 ≤ ∑ e with x ∈ Λ.linkEnds e, Real.exp (0 * 2) * (ε e + ‖t e‖) :=
      sum_nonneg fun e _ ↦ mul_nonneg (Real.exp_nonneg _) (add_nonneg (hε0 e) (norm_nonneg _))
    have h2 : 0 ≤ ∑ j with x ∈ T j, Real.exp (0 * #(T j)) * δ j :=
      sum_nonneg fun j _ ↦ mul_nonneg (Real.exp_nonneg _) (hW.nonneg j)
    positivity
  have hF' : ∀ e, 0 ≤ F' e := fun e ↦ by
    have h2 : 0 ≤ ∑ j with Λ.linkEnds e ⊆ T j, δ j := sum_nonneg fun j _ ↦ hW.nonneg j
    positivity
  have hH : IsProtectable c Λ s ⊤ plaq β f μ t T W δ r ℓ (r * L) ε 0 (∑ x, F x) (∑ e, F' e) :=
    { flow_le := hflow
      perturbation := hW
      connected := hT
      electric_nonneg := hε0
      electric_le := fun e ↦ ⟨0, fun l hl ↦ by rw [sub_zero]; exact hε e l hl⟩
      strength_le := fun x ↦ single_le_sum (f := F) (fun x _ ↦ hF x) (mem_univ x)
      change_le := fun e ↦ single_le_sum (f := F') (fun e _ ↦ hF' e) (mem_univ e) }
  exact ⟨_, hH.windowTerms hloop fun q hq e ↦ by
    have := (fluxHeight_le_iff hr).mp (hq e)
    exact_mod_cast this⟩

omit [Fintype P] [DecidableEq P] [Fintype J] in
private theorem abs_flux_sub_le [Finite P] (hloop : ∀ e, Λ.src e ≠ Λ.dst e)
    (hflow : ∀ p e, |(plaq p).2.flow e| ≤ 1) (hW : IsPerturbation c Λ s T W δ r) (hr : 0 < r)
    (i : (E ⊕ P) ⊕ J) (q q' : Config ℤ V E) (hq : (configBasis ℤ V E).repr
      (Sum.elim (hopLoopTerms c Λ s plaq β t) W i (configBasis ℤ V E q)) q' ≠ 0) (e : E) :
    |q'.2 e - q.2 e| ≤ r := by
  classical
  have := Fintype.ofFinite P
  rcases i with i | j
  · have h1 := isHeight_flux (integerPairing c) 1 (integerPairing_one c) Λ s plaq β t
      (fun e ↦ isAdjointPair_hopping_fermion _ 1 (integerPairing_one c) Λ s e (hloop e))
      (η := fluxHeight 1 (q.2 e)) (fun l ↦ fluxHeight_le_add_one one_pos (by simp))
      (fun l ↦ fluxHeight_le_add_one one_pos (by simp)) hflow e
    have h2 : fluxHeight 1 (q.2 e) (q'.2 e) ≤ fluxHeight 1 (q.2 e) (q.2 e) + 1 := by
      by_cases hi : i ∈ termsAt Λ plaq e
      · exact h1.le_of_mem i hi q q' hq
      · exact (h1.le_of_notMem i hi q q' hq).trans (Nat.le_succ _)
    have h3 : fluxHeight 1 (q.2 e) (q.2 e) = 0 := by simp [fluxHeight]
    rw [h3, zero_add, fluxHeight_le_iff one_pos] at h2
    have h4 : (1 : ℤ) ≤ r := by exact_mod_cast hr
    exact h2.trans (by simpa using h4)
  · exact hW.flux_le j e q q' hq

omit [LinearOrder V] [Fintype V] [Fintype E] [DecidableEq E] in
private theorem energyChange_nonneg (hd : ∀ e l l', |l - ℓ e| ≤ (r * L : ℕ) →
    |l' - ℓ e| ≤ (r * L : ℕ) → |l - l'| ≤ r → |f e l - f e l'| ≤ d e) :
    ∀ i, 0 ≤ (Sum.elim d fun v ↦ |μ v| : E ⊕ V → ℝ) i := by
  rintro (e | v)
  · exact (abs_nonneg _).trans (hd e (ℓ e) (ℓ e)
      (by rw [sub_self, abs_zero]; positivity) (by rw [sub_self, abs_zero]; positivity) (by simp))
  · exact abs_nonneg _

omit [DecidableEq P] in
private theorem energyChange_le (hloop : ∀ e, Λ.src e ≠ Λ.dst e)
    (hflow : ∀ p e, |(plaq p).2.flow e| ≤ 1) (hW : IsPerturbation c Λ s T W δ r) (hr : 0 < r)
    (hd : ∀ e l l', |l - ℓ e| ≤ (r * L : ℕ) → |l' - ℓ e| ≤ (r * L : ℕ) → |l - l'| ≤ r →
      |f e l - f e l'| ≤ d e) :
    ∀ i, ∀ j ∈ ({j | (Sum.elim Λ.linkEnds fun v ↦ {v} : E ⊕ V → Finset V) i ⊆
        Sum.elim (Sum.elim Λ.linkEnds fun p ↦ (plaq p).2.vertices) T j} : Finset ((E ⊕ P) ⊕ J)),
      ∀ q q' : Config ℤ V E, (∀ e, fluxHeight r (ℓ e) (q.2 e) ≤ L) →
        (∀ e, fluxHeight r (ℓ e) (q'.2 e) ≤ L) → (configBasis ℤ V E).repr
          (Sum.elim (hopLoopTerms c Λ s plaq β t) W j (configBasis ℤ V E q')) q ≠ 0 →
      |(Sum.elim (fun e q ↦ f e (q.2 e)) fun v q ↦ if q.1 v then μ v else 0 :
          E ⊕ V → Config ℤ V E → ℝ) i q -
        (Sum.elim (fun e q ↦ f e (q.2 e)) fun v q ↦ if q.1 v then μ v else 0 :
          E ⊕ V → Config ℤ V E → ℝ) i q'| ≤ (Sum.elim d fun v ↦ |μ v| : E ⊕ V → ℝ) i := by
  have hwin : ∀ q : Config ℤ V E, (∀ e, fluxHeight r (ℓ e) (q.2 e) ≤ L) → ∀ e,
      |q.2 e - ℓ e| ≤ (r * L : ℕ) := fun q hq e ↦ by
    have := (fluxHeight_le_iff hr).mp (hq e)
    exact_mod_cast this
  rintro (e | u) i _ q q' hq hq' hj
  · exact hd e _ _ (hwin q hq e) (hwin q' hq' e) (abs_flux_sub_le hloop hflow hW hr i q' q hj e)
  · change |(if q.1 u then μ u else 0) - if q'.1 u then μ u else 0| ≤ |μ u|
    split_ifs <;> simp

omit [DecidableEq E] in
private theorem sum_energyChange_le {S' : ℝ}
    (hS' : ∀ x, ∑ e with x ∈ Λ.linkEnds e, d e + |μ x| ≤ S') (x : V) :
    ∑ i with x ∈ (Sum.elim Λ.linkEnds fun v ↦ {v} : E ⊕ V → Finset V) i,
      (Sum.elim d fun v ↦ |μ v| : E ⊕ V → ℝ) i ≤ S' := by
  refine le_of_eq_of_le ?_ (hS' x)
  have h1 : ∑ v, (if x ∈ ({v} : Finset V) then |μ v| else 0) = |μ x| := by simp
  simp only [sum_filter, Fintype.sum_sum_type]
  exact congrArg (_ + ·) h1

omit [Fintype V] [DecidableEq E] [DecidableEq P] in
private theorem sum_strength_le {S : ℝ} (hS : ∀ x, ∑ e with x ∈ Λ.linkEnds e, ‖t e‖ +
    ∑ p with x ∈ (plaq p).2.vertices, 2 * ‖β p‖ + ∑ j with x ∈ T j, δ j ≤ S) (x : V) :
    ∑ i with x ∈ Sum.elim (Sum.elim Λ.linkEnds fun p ↦ (plaq p).2.vertices) T i,
      Sum.elim (Sum.elim (fun e ↦ ‖t e‖) fun p ↦ 2 * ‖β p‖) δ i ≤ S := by
  refine le_of_eq_of_le ?_ (hS x)
  simp only [sum_filter, Fintype.sum_sum_type]
  rfl

variable (hloop : ∀ e, Λ.src e ≠ Λ.dst e) (hflow : ∀ p e, |(plaq p).2.flow e| ≤ 1)
  (hW : IsPerturbation c Λ s T W δ r) (hr : 0 < r)
  (hd : ∀ e l l', |l - ℓ e| ≤ (r * L : ℕ) → |l' - ℓ e| ≤ (r * L : ℕ) → |l - l'| ≤ r →
    |f e l - f e l'| ≤ d e) {S S' : ℝ}
  (hS : ∀ x, ∑ e with x ∈ Λ.linkEnds e, ‖t e‖ + ∑ p with x ∈ (plaq p).2.vertices, 2 * ‖β p‖ +
    ∑ j with x ∈ T j, δ j ≤ S)
  (hS' : ∀ x, ∑ e with x ∈ Λ.linkEnds e, d e + |μ x| ≤ S')
  [∀ i, DecidablePred fun q : Config ℤ V E ↦
    ∀ e, i ∈ (termsAt Λ plaq e).disjSum ({j | Λ.linkEnds e ⊆ T j} : Finset J) →
      fluxHeight r (ℓ e) (q.2 e) ≤ L]
  {Y : K → UnitaryFlow ℓ²(Config ℤ V E, ℂ)} (grpD : E ⊕ V → K) (grp : (E ⊕ P) ⊕ J → K)
  (hY : ∀ κ, IsGeneratedBy (configBasis ℤ V E) (Y κ)
    (∑ i with grpD i = κ, siteTerms c Λ s f μ i +
      ∑ i with grp i = κ, ChargeTerms.truncatedTerm (configBasis ℤ V E)
        (Sum.elim (hopLoopTerms c Λ s plaq β t) W) (fun e q ↦ fluxHeight r (ℓ e) (q.2 e))
        (fun e ↦ (termsAt Λ plaq e).disjSum {j | Λ.linkEnds e ⊆ T j}) L i))
  {l : List (ℝ × K)} {γ : ℝ} (hγ : 0 ≤ γ) (hl : ∀ κ, weight l κ ≤ γ) {p : ℕ} (hp : 1 ≤ p)
  (hSp : ∀ A : K → ℓ²(Config ℤ V E, ℂ) →L[ℂ] ℓ²(Config ℤ V E, ℂ),
    IsOrder (productFormula A l) (∑ κ, A κ) p)
  {a : V → ℤ} {M₀ : ℕ} (hM₀ : 0 < M₀)
include hloop hflow hW hr hd hS hS' hY hγ hl hp hSp hM₀

/-- **The Gauss law at a vertex in a digital simulation of the `U(1)` theory with interlaced gauge
transformations.** The Hamiltonian has electric energies `f_e(l_e)`, bounded or not, masses `μ_v`,
hopping and plaquette terms and local terms `W_j` with `‖W_j‖ ≤ δ_j` that need not be gauge
invariant and change a flux by at most `r`. It is simulated with the cutoff `|l_e - ℓ_e| ≤ r L`, by
a product formula `𝒮` of any order `p ≥ 1` over any grouping of the terms with the weights at most
`γ`, followed by `R = e^{(2πi / M₀) Σ_u a_u G_u}` after every step. At every vertex let the norms
of the hopping terms, the plaquettes and the `W_j` have the sum at most `S`, and the changes of the
electric energies and the masses under one term within the cutoff the sum at most `S'`. Let the
`W_j` at `v` have at most `z` vertices, and let every matrix element of them that changes `G_v`
change `Σ_u a_u G_u` by an integer that is not a multiple of `M₀`
(`LGT.FluxMatter.exists_protecting_angles`). For a state `x` with `G_v = n₀`, the part of
`(R 𝒮(τ/N))^N x` with `G_v ≠ n₀` has norm at most
`(τ / N) (M₀ + 2 γ + τ γ (M₀ + 3 γ) z (S' + 6 S)) (Σ_{j : v ∈ T_j} δ_j) ‖x‖`. -/
theorem norm_rotated_formula_pow_sub_starProjection_le (v : V)
    (ha : ∀ j, v ∈ T j → ∀ q q', (configBasis ℤ V E).repr (W j (configBasis ℤ V E q)) q' ≠ 0 →
      gaussValue Λ s v q' ≠ gaussValue Λ s v q →
        ¬(M₀ : ℤ) ∣ ∑ u, a u * (gaussValue Λ s u q' - gaussValue Λ s u q))
    {z : ℕ} (hz : ∀ j, v ∈ T j → #(T j) ≤ z) {n₀ : ℤ} {x : ℓ²(Config ℤ V E, ℂ)}
    (hx : ∀ e, x ∈ cutoffSpace fun q ↦ |q.2 e - ℓ e| ≤ (r * L : ℕ))
    (hxv : x ∈ cutoffSpace (fun q ↦ gaussValue Λ s v q = n₀))
    {τ : ℝ} (hτ : 0 ≤ τ) {N : ℕ} (hN : 0 < N) :
    ‖((chargeRotation (2 * Real.pi / M₀) (fun q ↦ ∑ u, a u * gaussValue Λ s u q) *
          UnitaryFlow.formula Y l (τ / N)) ^ N) x -
        (cutoffSpace fun q ↦ gaussValue Λ s v q = n₀).starProjection
          (((chargeRotation (2 * Real.pi / M₀) (fun q ↦ ∑ u, a u * gaussValue Λ s u q) *
            UnitaryFlow.formula Y l (τ / N)) ^ N) x)‖ ≤
      τ / N * (M₀ + 2 * γ + τ * (γ * (M₀ + 3 * γ) * (z * (S' + 6 * S)))) *
        (∑ j with v ∈ T j, δ j) * ‖x‖ := by
  classical
  obtain ⟨ε, hWT⟩ := exists_windowTerms (f := f) (μ := μ) (β := β) (t := t) (ℓ := ℓ) (L := L)
    hloop hflow hW hr
  have h := hWT.norm_rotated_formula_pow_sub_starProjection_le
    (fun v ↦ gaussLaw_mem_vertexNet (S := system (integerPairing c) 1 (integerPairing_one c) Λ s)
      (fun _ ↦ parity_mul_self) (isGaussLaw_gaussOp c Λ s) v)
    (gaussOp_configBasis c Λ s) (nonempty_siteSupport Λ) (energy_eq_of_not_subset rfl hWT)
    (fun i j hj ↦ (mem_filter.1 hj).2)
    (fun e ↦ ⟨_, mem_insert_self _ _⟩) (hW.isHeight hloop hflow hr ℓ)
    (linkEnds_subset_termSupport Λ) (energyChange_nonneg hd) (energyChange_le hloop hflow hW hr hd)
    (J := S' + 6 * S) (fun x ↦ add_le_add (sum_energyChange_le hS' x)
      (mul_le_mul_of_nonneg_left (sum_strength_le hS x) (by norm_num)))
    grpD grp hY hγ hl hp hSp (a := a) hM₀ v
    (t₀ := ({j | v ∈ T j} : Finset J).map ⟨Sum.inr, Sum.inr_injective⟩) (z := z) ?_ ?_ ?_ ?_ hτ hN
    (x := x) (fun e q hq ↦ hx e q fun h0 ↦ hq ((fluxHeight_le_iff hr).mpr (by exact_mod_cast h0)))
    hxv
  · rw [sum_map] at h
    exact h
  · intro i hi
    obtain ⟨j, hj, rfl⟩ := mem_map.1 hi
    exact hz j (mem_filter.1 hj).2
  · intro i hi
    obtain ⟨j, hj, rfl⟩ := mem_map.1 hi
    exact (mem_filter.1 hj).2
  · -- the other terms commute with the Gauss law
    rintro (i | j) hi
    · exact commute_hopLoopTerms_gaussOp c Λ s hloop plaq β t i v
    · have hv : v ∉ T j := fun hv ↦ hi (mem_map.2 ⟨j, mem_filter.2 ⟨mem_univ _, hv⟩, rfl⟩)
      exact (gaussNet c Λ s).commute_of_disjoint (disjoint_singleton_right.2 hv) (hW.mem j)
        (gaussLaw_mem_vertexNet (S := system (integerPairing c) 1 (integerPairing_one c) Λ s)
          (fun _ ↦ parity_mul_self) (isGaussLaw_gaussOp c Λ s) v)
  · intro i hi q q' _ _ hj hne
    obtain ⟨j, hj', rfl⟩ := mem_map.1 hi
    exact ha j (mem_filter.1 hj').2 q q' hj hne

/-- **Local observables in a digital simulation of the `U(1)` theory with interlaced gauge
transformations.** In the situation of
`LGT.FluxMatter.norm_rotated_formula_pow_sub_starProjection_le` let every matrix element of every
`W_j` change `Σ_u a_u G_u` by an integer that is not a multiple of `M₀`, and let all terms have at
most `z` vertices. Let `U₀` be the evolution of the gauge-invariant theory, without the `W_j`, with
the same cutoff. Let `O` be a bounded operator localized in a set `X` of vertices, gauge invariant
or not. For `N ≥ 8 z S γ |τ|` and `y = (R 𝒮(τ/(N M₀)))^{N M₀} x`,
`|⟨U₀(τ)x, O U₀(τ)x⟩ - ⟨y, O y⟩| ≤ 4 γ² z (S + S') (τ² / N) e^{8zSγ|τ|} |X| S ‖O‖ ‖x‖²`, for any
number of vertices. -/
theorem norm_inner_sub_inner_rotated_formula_pow_le
    (ha : ∀ j q q', (configBasis ℤ V E).repr (W j (configBasis ℤ V E q)) q' ≠ 0 →
      ¬(M₀ : ℤ) ∣ ∑ u, a u * (gaussValue Λ s u q' - gaussValue Λ s u q)) {z : ℕ} (hz2 : 2 ≤ z)
    (hzp : ∀ p, #(plaq p).2.vertices ≤ z) (hz : ∀ j, #(T j) ≤ z)
    {U₀ : UnitaryFlow ℓ²(Config ℤ V E, ℂ)} (hU₀ : IsGeneratedBy (configBasis ℤ V E) U₀
      (∑ i, siteTerms c Λ s f μ i + ∑ i, ChargeTerms.truncatedTerm (configBasis ℤ V E)
        (Sum.elim (hopLoopTerms c Λ s plaq β t) W) (fun e q ↦ fluxHeight r (ℓ e) (q.2 e))
        (fun e ↦ (termsAt Λ plaq e).disjSum {j | Λ.linkEnds e ⊆ T j}) L (.inl i)))
    {X : Finset V} {O : Module.End ℂ (StateSpace ℂ ℤ V E)} (hO : O ∈ (gaussNet c Λ s).region X)
    {C : ℝ} (hOC : IsL2Bounded (configBasis ℤ V E) O C) {x : ℓ²(Config ℤ V E, ℂ)}
    (hx : ∀ e, x ∈ cutoffSpace fun q ↦ |q.2 e - ℓ e| ≤ (r * L : ℕ)) {τ : ℝ} {N : ℕ} (hN : 0 < N)
    (hN' : 8 * (z * S) * γ * |τ| ≤ N) :
    ‖⟪U₀ τ x, extendL2 (configBasis ℤ V E) O (U₀ τ x)⟫_ℂ -
        ⟪((chargeRotation (2 * Real.pi / M₀) (fun q ↦ ∑ u, a u * gaussValue Λ s u q) *
            UnitaryFlow.formula Y l (τ / (N * M₀ : ℕ))) ^ (N * M₀)) x,
          extendL2 (configBasis ℤ V E) O (((chargeRotation (2 * Real.pi / M₀)
            (fun q ↦ ∑ u, a u * gaussValue Λ s u q) *
              UnitaryFlow.formula Y l (τ / (N * M₀ : ℕ))) ^ (N * M₀)) x)⟫_ℂ‖ ≤
      4 * γ ^ 2 * (z * (S + S')) * (τ ^ 2 / N) * Real.exp (8 * (z * S) * γ * |τ|) *
        (#X * S) * ‖extendL2 (configBasis ℤ V E) O‖ * ‖x‖ ^ 2 := by
  classical
  obtain ⟨ε, hWT⟩ := exists_windowTerms (f := f) (μ := μ) (β := β) (t := t) (ℓ := ℓ) (L := L)
    hloop hflow hW hr
  have aux : (∀ i, 0 ≤ Sum.elim (Sum.elim (fun e ↦ ‖t e‖) fun p ↦ 2 * ‖β p‖) δ i) →
      (∀ i, 0 ≤ (Sum.elim d fun v ↦ |μ v| : E ⊕ V → ℝ) i) → ∀ S S' : ℝ, 0 ≤ S → 0 ≤ S' →
      (∀ x, ∑ e with x ∈ Λ.linkEnds e, ‖t e‖ + ∑ p with x ∈ (plaq p).2.vertices, 2 * ‖β p‖ +
        ∑ j with x ∈ T j, δ j ≤ S) → (∀ x, ∑ e with x ∈ Λ.linkEnds e, d e + |μ x| ≤ S') →
      8 * (z * S) * γ * |τ| ≤ N →
      ‖⟪U₀ τ x, extendL2 (configBasis ℤ V E) O (U₀ τ x)⟫_ℂ -
        ⟪((chargeRotation (2 * Real.pi / M₀) (fun q ↦ ∑ u, a u * gaussValue Λ s u q) *
            UnitaryFlow.formula Y l (τ / (N * M₀ : ℕ))) ^ (N * M₀)) x,
          extendL2 (configBasis ℤ V E) O (((chargeRotation (2 * Real.pi / M₀)
            (fun q ↦ ∑ u, a u * gaussValue Λ s u q) *
              UnitaryFlow.formula Y l (τ / (N * M₀ : ℕ))) ^ (N * M₀)) x)⟫_ℂ‖ ≤
      4 * γ ^ 2 * (z * (S + S')) * (τ ^ 2 / N) * Real.exp (8 * (z * S) * γ * |τ|) *
        (#X * S) * ‖extendL2 (configBasis ℤ V E) O‖ * ‖x‖ ^ 2 := by
    intro hc0 hd0 S S' hS0 hS0' hS hS' hN'
    have h := hWT.norm_inner_sub_inner_rotated_formula_pow_le
      (fun v ↦ gaussLaw_mem_vertexNet (S := system (integerPairing c) 1 (integerPairing_one c) Λ s)
        (fun _ ↦ parity_mul_self) (isGaussLaw_gaussOp c Λ s) v)
      (gaussOp_configBasis c Λ s) (nonempty_siteSupport Λ) (energy_eq_of_not_subset rfl hWT)
      (fun i j hj ↦ (mem_filter.1 hj).2) (isLocalHeight_flux c Λ s r ℓ)
      (hW.isHeight hloop hflow hr ℓ) (linkEnds_subset_termSupport Λ) hd0
      (energyChange_le hloop hflow hW hr hd) hS0 hS0' (sum_strength_le hS) (sum_energyChange_le hS')
      (z := z) ?_ grpD grp (t₀ := univ.map ⟨Sum.inr, Sum.inr_injective⟩) hY (U₀ := U₀) ?_ hγ hl hp
      hSp (a := a) hM₀ ?_ ?_ hO hOC hN hN' (x := x)
      (fun e q hq ↦ hx e q fun h0 ↦ hq ((fluxHeight_le_iff hr).mpr (by exact_mod_cast h0)))
    · refine h.trans ?_
      have h1 : ∑ i with
            ¬Disjoint (Sum.elim (Sum.elim Λ.linkEnds fun p ↦ (plaq p).2.vertices) T i) X,
          Sum.elim (Sum.elim (fun e ↦ ‖t e‖) fun p ↦ 2 * ‖β p‖) δ i ≤ #X * S := by
        refine (sum_meeting_le hc0 X).trans ((sum_le_sum fun x _ ↦ sum_strength_le hS x).trans ?_)
        rw [sum_const, nsmul_eq_mul]
      gcongr
    · rintro ((e | p) | j)
      exacts [(card_le_two (a := Λ.src e) (b := Λ.dst e)).trans hz2, hzp p, hz j]
    · convert hU₀ using 2
      rw [sum_filter, Fintype.sum_sum_type]
      simp
    · rintro (i | j) hi u
      · exact commute_hopLoopTerms_gaussOp c Λ s hloop plaq β t i u
      · exact absurd (mem_map_of_mem _ (mem_univ j)) hi
    · intro i hi q q' _ _ hj
      obtain ⟨j, -, rfl⟩ := mem_map.1 hi
      exact ha j q q' hj
  have hd0 := energyChange_nonneg (V := V) (μ := μ) hd
  have hc0 : ∀ i, 0 ≤ Sum.elim (Sum.elim (fun e ↦ ‖t e‖) fun p ↦ 2 * ‖β p‖) δ i := hWT.nonneg
  rcases isEmpty_or_nonempty V with hV | ⟨⟨v₀⟩⟩
  · -- a lattice without vertices
    have hX : #X = 0 := by simp [Finset.eq_empty_of_isEmpty X]
    simpa [hX] using aux hc0 hd0 0 0 le_rfl le_rfl (fun x ↦ isEmptyElim x)
      (fun x ↦ isEmptyElim x) (by simp)
  · exact aux hc0 hd0 S S' ((sum_nonneg fun i _ ↦ hc0 i).trans (sum_strength_le hS v₀))
      ((sum_nonneg fun i _ ↦ hd0 i).trans (sum_energyChange_le hS' v₀)) hS hS' hN'

/-- **The total error of a local observable in a digital simulation of the `U(1)` theory with
unbounded flux and interlaced gauge transformations.** In the situation of
`LGT.FluxMatter.norm_inner_sub_inner_rotated_formula_pow_le` with the cutoff `L = k + m`, let `U`
be the evolution generated by the gauge-invariant Kogut–Susskind Hamiltonian without a cutoff and
without the `W_j`. Let at most `g` links end at a vertex, let the terms that change the flux of one
link have total norm at most `χ`, and let `D` be a distance of the terms from `X`. Let `x` be a
state with `|E_e - ℓ_e| ≤ r k` on every link. If

* `ρ ≥ 2(1 + e) z S|τ| + log(8 (Σ_{i near X} c_i) |τ| / ε)`;
* `m ≥ e² χ|τ|` and `m ≥ log(8 √(z g) (Σ_{D_i < ρ} c_i) |τ| / ε)`,

then `|⟨U(τ)x, O U(τ)x⟩ - ⟨y, O y⟩| ≤
  (ε + 4 γ² z (S + S') (τ² / N) e^{8zSγ|τ|} Σ_{i near X} c_i) ‖O‖ ‖x‖²`: the three errors, of the
cutoff, the product formula and the violation of the Gauss laws, do not depend on the number of
links. -/
theorem norm_inner_sub_inner_rotated_formula_pow_le_of_le [Nonempty V] {k m : ℕ} (hL : L = k + m)
    (ha : ∀ j q q', (configBasis ℤ V E).repr (W j (configBasis ℤ V E q)) q' ≠ 0 →
      ¬(M₀ : ℤ) ∣ ∑ u, a u * (gaussValue Λ s u q' - gaussValue Λ s u q)) {z g : ℕ}
    (hz : ∀ i, #(termSupport Λ plaq T i) ≤ z) (hg : ∀ x, #{e | x ∈ Λ.linkEnds e} ≤ g)
    {U : UnitaryFlow ℓ²(Config ℤ V E, ℂ)} (hU : IsGeneratedBy (configBasis ℤ V E) U
      (hermitianFermionicHamiltonian (integerPairing c) 1 (integerPairing_one c) Λ s plaq β f μ t))
    {χ : ℝ} (hχ0 : 0 ≤ χ) (hχ : ∀ e, ‖t e‖ + 2 * ∑ p with (plaq p).2.flow e ≠ 0, ‖β p‖ +
      ∑ j with Λ.linkEnds e ⊆ T j, δ j ≤ χ)
    {X : Finset V} {D : (E ⊕ P) ⊕ J → ℕ} (hD : ∀ i i',
      ¬Disjoint (termSupport Λ plaq T i) (termSupport Λ plaq T i') → D i' ≤ D i + 1)
    (hD₀ : ∀ i, ¬Disjoint (termSupport Λ plaq T i) X → D i = 0)
    {O : Module.End ℂ (StateSpace ℂ ℤ V E)} (hO : O ∈ (gaussNet c Λ s).region X)
    {C : ℝ} (hOC : IsL2Bounded (configBasis ℤ V E) O C) {x : ℓ²(Config ℤ V E, ℂ)}
    (hx : ∀ e, x ∈ cutoffSpace fun q ↦ |q.2 e - ℓ e| ≤ (r * k : ℕ)) {τ : ℝ} {N : ℕ} (hN : 0 < N)
    (hN' : 8 * (z * S) * γ * |τ| ≤ N) {ρ : ℕ} {ε : ℝ} (hε : 0 < ε)
    (hρ : 2 * (1 + Real.exp 1) * (z * S) * |τ| + Real.log (8 *
      (∑ i with ¬Disjoint (termSupport Λ plaq T i) X, Sum.elim (termBound β t) δ i) * |τ| / ε) ≤ ρ)
    (hm : Real.exp 2 * (χ * |τ|) ≤ m)
    (hm' : Real.log (8 * √(z * g : ℕ) * (∑ i with D i < ρ, Sum.elim (termBound β t) δ i) * |τ| /
      ε) ≤ m) :
    ‖⟪U τ x, extendL2 (configBasis ℤ V E) O (U τ x)⟫_ℂ -
        ⟪((chargeRotation (2 * Real.pi / M₀) (fun q ↦ ∑ u, a u * gaussValue Λ s u q) *
            UnitaryFlow.formula Y l (τ / (N * M₀ : ℕ))) ^ (N * M₀)) x,
          extendL2 (configBasis ℤ V E) O (((chargeRotation (2 * Real.pi / M₀)
            (fun q ↦ ∑ u, a u * gaussValue Λ s u q) *
              UnitaryFlow.formula Y l (τ / (N * M₀ : ℕ))) ^ (N * M₀)) x)⟫_ℂ‖ ≤
      (ε + 4 * γ ^ 2 * (z * (S + S')) * (τ ^ 2 / N) * Real.exp (8 * (z * S) * γ * |τ|) *
        ∑ i with ¬Disjoint (termSupport Λ plaq T i) X, Sum.elim (termBound β t) δ i) *
          ‖extendL2 (configBasis ℤ V E) O‖ * ‖x‖ ^ 2 := by
  classical
  obtain ⟨ε', hWT⟩ := exists_windowTerms (f := f) (μ := μ) (β := β) (t := t) (ℓ := ℓ) (L := L)
    hloop hflow hW hr
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hd0 := energyChange_nonneg (V := V) (μ := μ) hd
  refine hWT.norm_inner_sub_inner_rotated_formula_pow_le_of_le hL
    (fun v ↦ gaussLaw_mem_vertexNet (S := system (integerPairing c) 1 (integerPairing_one c) Λ s)
      (fun _ ↦ parity_mul_self) (isGaussLaw_gaussOp c Λ s) v)
    (gaussOp_configBasis c Λ s) (nonempty_siteSupport Λ) (energy_eq_of_not_subset rfl hWT)
    (fun i j hj ↦ (mem_filter.1 hj).2) (isLocalHeight_flux c Λ s r ℓ)
    (hW.isHeight hloop hflow hr ℓ) (linkEnds_subset_termSupport Λ) hd0
    (energyChange_le hloop hflow hW hr hd)
    ((sum_nonneg fun i _ ↦ hWT.nonneg i).trans (sum_strength_le hS v₀))
    ((sum_nonneg fun i _ ↦ hd0 i).trans (sum_energyChange_le hS' v₀))
    (sum_strength_le hS) (sum_energyChange_le hS')
    hz grpD grp (t₀ := univ.map ⟨Sum.inr, Sum.inr_injective⟩) hY ?_ hχ0 (fun e ↦ ?_)
    (fun i ↦ ncard_links_le Λ hg (hz i)) hγ hl hp
    hSp (a := a) hM₀ ?_ ?_ hO hOC hD hD₀ hN hN' (x := x)
    (fun e q hq ↦ hx e q fun h0 ↦ hq ((fluxHeight_le_iff hr).mpr (by exact_mod_cast h0)))
    hε hρ hm hm'
  · rw [hermitianFermionicHamiltonian_eq_sum] at hU
    convert hU using 2
    rw [sum_filter, Fintype.sum_sum_type]
    simp
  · rw [sum_disjSum]
    exact (congrArg (· + _) (sum_termsAt Λ plaq β t e)).trans_le (hχ e)
  · rintro (i | j) hi u
    · exact commute_hopLoopTerms_gaussOp c Λ s hloop plaq β t i u
    · exact absurd (mem_map_of_mem _ (mem_univ j)) hi
  · intro i hi q q' _ _ hj
    obtain ⟨j, -, rfl⟩ := mem_map.1 hi
    exact ha j q q' hj

end Simulation

end FluxMatter

end LGT

end
