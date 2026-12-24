/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.FluxMatter.FermionicInvariantOperators
import LGTLean.Models.FluxMatter.GaussProtection
import LGTLean.Reduction.Digital.RotatedSimulation

/-!
# Digital simulation of `U(1)` lattice gauge theory with interlaced gauge transformations

The Kogut–Susskind Hamiltonian with fermions, integer fluxes without a bound, electric energies
`f_e(l)`, masses `μ_v`, hopping amplitudes `t_e`, plaquettes `β_p` and local terms `W_j` that need
not be gauge invariant is simulated by a product formula of any order over any grouping of the
terms, for a cutoff `|l_e - ℓ_e| ≤ r L` of the fluxes. After every step the gauge transformation
`R = e^{(2πi / M₀) Σ_v a_v G_v}` is applied.

* `LGT.FluxMatter.exists_rotated_simulation`: there are integers `1 ≤ a_v ≤ (2 g r + 2)^{n-1}` that
  protect the Gauss laws with `M₀ = (2 g r + 2)^n` against every such perturbation: for a state with
  `G_v = n₀` the part of the simulated state with `G_v ≠ n₀` has norm at most
  `(τ / N) (M₀ + 2 γ + τ γ (M₀ + 3 γ) z S) (Σ_{j : v ∈ T_j} δ_j) ‖x‖`.
* `LGT.FluxMatter.commute_hopLoopTerms_gaussOp`: the hopping terms and the plaquettes commute with
  the Gauss laws.

Here `z` bounds the number of vertices of a `W_j`, `δ_j ≥ ‖W_j‖`, `r` the change of a flux under a
`W_j`, `g` the number of links at a vertex and `n` the number of vertices in a ball of radius
`z - 1`. The number of vertices, the size of the `a_v` and the order of the formula do not enter,
and there is no penalty in the Hamiltonian, so that no strength of a penalty enters either.

The cutoff enters through `S` only, which contains the largest change `d_e` of the electric energy
of a link when its flux changes by at most `r` within the cutoff: at most `2 κ r² L` for
`f_e(l) = κ l²` and `ℓ_e = 0`. In this bound it cannot be avoided for such an energy, since the
commutator of `l²` with a term that changes the flux is unbounded.

*Sources.* The interlaced gauge transformations are those of Tran, Su, Carney and Taylor,
arXiv:2006.16248, `main-arxiv.tex`, lines 722–850. The bound is not in the source.
-/

open Finset ManyBody ProductFormula
open scoped lp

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

/-- **Digital simulation of `U(1)` lattice gauge theory with interlaced gauge transformations.** On
a lattice with at most `g` links at a vertex, whose links are edges of a graph `Γ` with at most `n`
vertices in a ball of radius `z - 1`, there are integers `1 ≤ a_v ≤ (2 g r + 2)^{n - 1}` with the
following property, where `M₀ = (2 g r + 2)^n`.

Let the Hamiltonian have the electric energies `f_e`, the masses `μ_v`, the hopping amplitudes
`t_e`, the plaquettes `β_p` and symmetric local terms `W_j`, `‖W_j‖ ≤ δ_j`, on connected sets `T_j`
of at most `z` vertices, that change a flux by at most `r` and need not be gauge invariant. Cut the
fluxes off at `|l_e - ℓ_e| ≤ r L`, let `d_e` bound the change of `f_e` under a change of the flux by
at most `r` within the cutoff, and let
`Σ_{e ∋ x} d_e + |μ_x| + 6 (Σ_{e ∋ x} ‖t_e‖ + Σ_{p ∋ x} 2 ‖β_p‖ + Σ_{j : x ∈ T_j} δ_j) ≤ S` at every
vertex. Let `𝒮` be a product formula of order `p ≥ 1` over any grouping of the terms, with the
weights at most `γ`, and `R = e^{(2πi / M₀) Σ_v a_v G_v}`. For a state `x` within the cutoff with
`G_v = n₀`, the part of `(R 𝒮(τ/N))^N x` with `G_v ≠ n₀` has norm at most
`(τ / N) (M₀ + 2 γ + τ γ (M₀ + 3 γ) z S) (Σ_{j : v ∈ T_j} δ_j) ‖x‖`. -/
theorem exists_rotated_simulation (Γ : SimpleGraph V) (hΓ : ∀ e, Γ.Adj (Λ.src e) (Λ.dst e))
    {z n g : ℕ} (hn : ∀ x, #(graphBall Γ x (z - 1)) ≤ n)
    (hg : ∀ x, #{e | x ∈ Λ.linkEnds e} ≤ g) {r : ℕ} (hr : 0 < r) :
    ∃ a : V → ℤ, (∀ v, 1 ≤ a v ∧ a v ≤ (2 * g * r + 2) ^ (n - 1)) ∧
      ∀ {P J K : Type*} [Fintype P] [DecidableEq P] [Fintype J] [Fintype K] [DecidableEq K]
        {plaq : P → Σ x : V, Λ.Path x x} {β : P → ℂ} {f : E → ℤ → ℝ} {μ : V → ℝ} {t : E → ℂ}
        {T : J → Finset V} {W : J → Module.End ℂ (StateSpace ℂ ℤ V E)} {δ : J → ℝ} {ℓ : E → ℤ}
        {L : ℕ} {d : E → ℝ}
        [∀ i, DecidablePred fun q : Config ℤ V E ↦
          ∀ e, i ∈ (termsAt Λ plaq e).disjSum ({j | Λ.linkEnds e ⊆ T j} : Finset J) →
            fluxHeight r (ℓ e) (q.2 e) ≤ L]
        {Y : K → UnitaryFlow ℓ²(Config ℤ V E, ℂ)} {l : List (ℝ × K)} {γ S : ℝ} {p : ℕ},
        (∀ p e, |(plaq p).2.flow e| ≤ 1) → IsPerturbation c Λ s T W δ r →
        (∀ j, IsConnectedIn Γ (T j)) → (∀ j, #(T j) ≤ z) →
        (∀ e l l', |l - ℓ e| ≤ (r * L : ℕ) → |l' - ℓ e| ≤ (r * L : ℕ) → |l - l'| ≤ r →
          |f e l - f e l'| ≤ d e) →
        (∀ x, ∑ e with x ∈ Λ.linkEnds e, d e + |μ x| + 6 * (∑ e with x ∈ Λ.linkEnds e, ‖t e‖ +
          ∑ p with x ∈ (plaq p).2.vertices, 2 * ‖β p‖ + ∑ j with x ∈ T j, δ j) ≤ S) →
        ∀ (grpD : E ⊕ V → K) (grp : (E ⊕ P) ⊕ J → K),
        (∀ κ, IsGeneratedBy (configBasis ℤ V E) (Y κ)
          (∑ i with grpD i = κ, siteTerms c Λ s f μ i +
            ∑ i with grp i = κ, ChargeTerms.truncatedTerm (configBasis ℤ V E)
              (Sum.elim (hopLoopTerms c Λ s plaq β t) W) (fun e q ↦ fluxHeight r (ℓ e) (q.2 e))
              (fun e ↦ (termsAt Λ plaq e).disjSum {j | Λ.linkEnds e ⊆ T j}) L i)) →
        0 ≤ γ → (∀ κ, weight l κ ≤ γ) → 1 ≤ p →
        (∀ A : K → ℓ²(Config ℤ V E, ℂ) →L[ℂ] ℓ²(Config ℤ V E, ℂ),
          IsOrder (productFormula A l) (∑ κ, A κ) p) →
        ∀ (v : V) {n₀ : ℤ} {x : ℓ²(Config ℤ V E, ℂ)},
        (∀ e, x ∈ cutoffSpace fun q ↦ |q.2 e - ℓ e| ≤ (r * L : ℕ)) →
        x ∈ cutoffSpace (fun q ↦ gaussValue Λ s v q = n₀) →
        ∀ {τ : ℝ}, 0 ≤ τ → ∀ {N : ℕ}, 0 < N →
        ‖((chargeRotation (2 * Real.pi / ((2 * g * r + 2) ^ n : ℕ))
              (fun q ↦ ∑ u, a u * gaussValue Λ s u q) * UnitaryFlow.formula Y l (τ / N)) ^ N) x -
            (cutoffSpace fun q ↦ gaussValue Λ s v q = n₀).starProjection
              (((chargeRotation (2 * Real.pi / ((2 * g * r + 2) ^ n : ℕ))
                (fun q ↦ ∑ u, a u * gaussValue Λ s u q) *
                  UnitaryFlow.formula Y l (τ / N)) ^ N) x)‖ ≤
          τ / N * (((2 * g * r + 2) ^ n : ℕ) + 2 * γ +
              τ * (γ * (((2 * g * r + 2) ^ n : ℕ) + 3 * γ) * (z * S))) *
            (∑ j with v ∈ T j, δ j) * ‖x‖ := by
  classical
  have hloop : ∀ e, Λ.src e ≠ Λ.dst e := fun e ↦ (hΓ e).ne
  obtain ⟨a, ha, key⟩ := exists_rotation_angles
    (fun v ↦ gaussLaw_mem_vertexNet (S := system (integerPairing c) 1 (integerPairing_one c) Λ s)
      (fun _ ↦ parity_mul_self) (isGaussLaw_gaussOp c Λ s) v)
    (gaussOp_configBasis c Λ s) Γ hn (2 * g * r + 1)
  refine ⟨a, fun v ↦ by
    have := ha v
    push_cast at this
    rwa [add_assoc] at this, ?_⟩
  intro P J K _ _ _ _ _ plaq β f μ t T W δ ℓ L d _ Y l γ S p hflow hW hT hTz hd hS grpD grp hY hγ
    hl hp hSp v n₀ x hx hxv τ hτ N hN
  have hwin : ∀ q : Config ℤ V E, (∀ e, fluxHeight r (ℓ e) (q.2 e) ≤ L) → ∀ e,
      |q.2 e - ℓ e| ≤ (r * L : ℕ) := fun q hq e ↦ by
    have := (fluxHeight_le_iff hr).mp (hq e)
    exact_mod_cast this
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
  have hH : IsProtectable c Λ s Γ plaq β f μ t T W δ r ℓ (r * L) ε 0 (∑ x, F x) (∑ e, F' e) :=
    { flow_le := hflow
      perturbation := hW
      connected := hT
      electric_nonneg := hε0
      electric_le := fun e ↦ ⟨0, fun l hl ↦ by rw [sub_zero]; exact hε e l hl⟩
      strength_le := fun x ↦ single_le_sum (f := F) (fun x _ ↦ hF x) (mem_univ x)
      change_le := fun e ↦ single_le_sum (f := F') (fun e _ ↦ hF' e) (mem_univ e) }
  have hWT := hH.windowTerms hloop hwin
  have hsub : ∀ e, ∀ i ∈ (termsAt Λ plaq e).disjSum ({j | Λ.linkEnds e ⊆ T j} : Finset J),
      Λ.linkEnds e ⊆ Sum.elim (Sum.elim Λ.linkEnds fun p ↦ (plaq p).2.vertices) T i := by
    rintro e ((e' | p') | j) hi
    · have : e' = e := by simpa [termsAt] using hi
      exact this ▸ subset_rfl
    · exact (plaq p').2.linkEnds_subset_vertices (by simpa [termsAt] using hi)
    · simpa using hi
  have hflux : ∀ i q q', (configBasis ℤ V E).repr (Sum.elim (hopLoopTerms c Λ s plaq β t) W i
      (configBasis ℤ V E q)) q' ≠ 0 → ∀ e, |q'.2 e - q.2 e| ≤ r := fun i q q' hq e ↦ by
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
  have hd0 : ∀ e, 0 ≤ d e := fun e ↦ (abs_nonneg _).trans (hd e (ℓ e) (ℓ e)
    (by rw [sub_self, abs_zero]; positivity) (by rw [sub_self, abs_zero]; positivity) (by simp))
  have h := hWT.norm_rotated_formula_pow_sub_starProjection_le
    (r := fun i ↦ {j | (Sum.elim Λ.linkEnds fun v ↦ {v} : E ⊕ V → Finset V) i ⊆
      Sum.elim (Sum.elim Λ.linkEnds fun p ↦ (plaq p).2.vertices) T j})
    (fun v ↦ gaussLaw_mem_vertexNet (S := system (integerPairing c) 1 (integerPairing_one c) Λ s)
      (fun _ ↦ parity_mul_self) (isGaussLaw_gaussOp c Λ s) v)
    (gaussOp_configBasis c Λ s) ?_ ?_ (fun i j hj ↦ (mem_filter.1 hj).2)
    (fun e ↦ ⟨_, mem_insert_self _ _⟩) (hW.isHeight hloop hflow hr ℓ) hsub
    (d := Sum.elim d fun v ↦ |μ v|) (by rintro (e | v); exacts [hd0 e, abs_nonneg _]) ?_
    (J := S) ?_ grpD grp hY hγ hl hp hSp (a := a) (M₀ := (2 * g * r + 2) ^ n) (by positivity) v
    (t₀ := ({j | v ∈ T j} : Finset J).map ⟨Sum.inr, Sum.inr_injective⟩) (z := z) ?_ ?_ ?_ ?_ hτ hN
    (x := x) (fun e q hq ↦ hx e q fun h0 ↦ hq ((fluxHeight_le_iff hr).mpr (by exact_mod_cast h0)))
    hxv
  · rw [sum_map] at h
    exact h
  · rintro (e | v)
    exacts [⟨_, mem_insert_self _ _⟩, singleton_nonempty v]
  · -- a term changes the energies of the links and the vertices in its support only
    rintro (e | u) i hi q j hj
    · exact congr_arg (f e) (flux_eq_of_not_subset c Λ s (hWT.mem i)
        (fun h ↦ hi (mem_filter.2 ⟨mem_univ _, h⟩)) hj)
    · have h1 := (gaussNet c Λ s).commute_of_disjoint
        (disjoint_singleton_right.2 fun h ↦ hi (mem_filter.2 ⟨mem_univ _,
          singleton_subset_iff.2 h⟩)) (hWT.mem i) (hWT.diag_mem (.inr u))
      exact_mod_cast Module.Basis.eq_of_commute_of_repr_ne_zero (hWT.diag_basis (.inr u)) h1 hj
  · -- the changes of the energies
    rintro (e | u) i _ q q' hq hq' hj
    · exact hd e _ _ (hwin q hq e) (hwin q' hq' e) (hflux i q' q hj e)
    · change |(if q.1 u then μ u else 0) - if q'.1 u then μ u else 0| ≤ |μ u|
      split_ifs <;> simp
  · -- the strength of the terms at a vertex
    intro x
    refine le_of_eq_of_le ?_ (hS x)
    have h1 : ∑ v, (if x ∈ ({v} : Finset V) then |μ v| else 0) = |μ x| := by simp
    simp only [sum_filter, Fintype.sum_sum_type]
    exact congrArg₂ (· + ·) (congrArg (_ + ·) h1) rfl
  · intro i hi
    obtain ⟨j, -, rfl⟩ := mem_map.1 hi
    exact hTz j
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
    obtain ⟨j, -, rfl⟩ := mem_map.1 hi
    refine key (hW.mem j) (hT j) (hTz j) q q' hj (fun u ↦ ?_) v hne
    have h1 := abs_gaussValue_sub_le Λ s hloop (hg u) (ℓ := q.2) (w := r) (q := q') (q' := q)
      (fun e ↦ hW.flux_le j e q q' hj) (fun e ↦ by simp)
    push_cast
    exact h1

end FluxMatter

end LGT

end
