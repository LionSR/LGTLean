/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.FluxMatter.GaussProtection
import LGTLean.Reduction.Digital.ProtectedSimulation

/-!
# Digital simulation of `U(1)` lattice gauge theory with violated and protected Gauss laws

Compact lattice QED with staggered fermions, with integer flux without bound and arbitrary electric
energies, and with a local perturbation `W` that need not be gauge invariant, is protected by the
linear penalty `λ Σ_v a_v Q_v` and simulated by `N` steps of a product formula of order `p` over any
grouping of the terms, with links cut off at a distance `r (k + m)` from a background flux. If the
Gauss law at the vertex `v` has the value `n₀` in the initial state, the part of the simulated state
with `Q_v ≠ n₀` has norm at most `(η² + ε)^{1/2}`, where `η` is the error of the protection and `ε`
that of cutoff and product formula (`LGT.FluxMatter.exists_linear_protection_formula`). At a given
size of the coefficients `a_v` the conditions of `ε` do not depend on the size of the lattice.

*Sources.* The protection is that of Halimeh, Lang, Mildenberger, Jiang and Hauke, arXiv:2007.00668,
lines 60–254; truncation and product formulas are treated in arXiv:2110.06942 and arXiv:1912.08854.
The combination is not in these sources.
-/

open Finset ManyBody ProductFormula
open scoped lp Nat

noncomputable section

namespace LGT

namespace FluxMatter

open AbelianFlux HardCoreBoson GaugeSystem

variable {G : Type*} [Group G] (c : G →* ℂˣ) {V E : Type*} [LinearOrder V] [Fintype V] [Fintype E]
  [DecidableEq E] (Λ : Lattice V E) (s : V → ℤ)

/-- The supports of the terms that change the configuration: the ends of a link, the vertices of a
plaquette, and the sets `T j` of the perturbation. -/
abbrev termSupport {P J : Type*} (plaq : P → Σ x : V, Λ.Path x x) (T : J → Finset V) :
    (E ⊕ P) ⊕ J → Finset V :=
  Sum.elim (Sum.elim Λ.linkEnds fun p ↦ (plaq p).2.vertices) T

/-- **Digital simulation of `U(1)` lattice gauge theory with a linear protection of the Gauss
laws.** Let the ends of every link be adjacent in the graph `Γ`, let its balls of radius `L - 1`
have at most `N₀` vertices, `L ≥ 1`, and let at most `g` links end at a vertex. For a background
flux `ℓ`, numbers `r ≥ 1`, `k` and `m` there are integers
`1 ≤ a_v ≤ B = (2 g r (k + m) + 2)^{N₀ - 1}` with the following property. Let
`H = λ Σ_v a_v Q_v + H₀ + Σ_j W_j` satisfy the assumptions of
`LGT.FluxMatter.exists_linear_protection`, let every term act on at most `z` vertices, and let `x`
be a state with `|E_e - ℓ_e| ≤ r k` on every link and `Q_v = n₀`. Cut the links off at
`|E_e - ℓ_e| ≤ r (k + m)`, let `𝒮` be a product formula of order `p` over any grouping of the terms,
and let `d` be a distance of the terms from `v`. If, with the bounds `c_i` of the terms,

* `R ≥ 2(1 + e) z S|τ| + log(16 ∑_{i ∋ v} c_i |τ| / ε)`;
* `m ≥ e² χ|τ|` and `m ≥ log(16 √(z g) ∑_{d_i < R} c_i |τ| / ε)`;
* `N ≥ 8 z S γ |τ|` and `N ≥ (2 C |τ|^{p+1} / ε)^{1/p}` with
  `C = 2 γ p! (2 z (|λ| B (2 g r (k + m) + 2) + 3 S) γ)^p e^{8zSγ|τ|} ∑_{i ∋ v} c_i`,

then the part of `𝒮(τ/N)^N x` with `Q_v ≠ n₀` has norm at most `(η² + ε)^{1/2} ‖x‖` with
`η = 2 ((λ₁ / λ) e^{κ₀ - κ'} + 10 |τ| S e^{-κ' (L + 1)}) + 2 ε_m(τ)`. -/
theorem exists_linear_protection_formula (Γ : SimpleGraph V)
    (hΓ : ∀ e, Γ.Adj (Λ.src e) (Λ.dst e)) {L N₀ g : ℕ} (hL : 1 ≤ L)
    (hN₀ : ∀ x, #(graphBall Γ x (L - 1)) ≤ N₀) (hg : ∀ x, #{e | x ∈ Λ.linkEnds e} ≤ g) (ℓ : E → ℤ)
    {r : ℕ} (hr : 0 < r) (k m : ℕ) :
    ∃ a : V → ℤ, (∀ v, 1 ≤ a v ∧ a v ≤ (2 * g * (r * (k + m) : ℕ) + 2) ^ (N₀ - 1)) ∧
      ∀ {P J K : Type*} [Fintype P] [DecidableEq P] [Fintype J] [Fintype K] [DecidableEq K]
        {plaq : P → Σ x : V, Λ.Path x x} {β : P → ℂ} {f : E → ℤ → ℝ} {μ : V → ℝ} {t : E → ℂ}
        {T : J → Finset V} {W : J → Module.End ℂ (StateSpace ℂ ℤ V E)} {δ : J → ℝ} {ε : E → ℝ}
        [∀ i, DecidablePred fun q : Config ℤ V E ↦
          ∀ e, i ∈ (termsAt Λ plaq e).disjSum ({j | Λ.linkEnds e ⊆ T j} : Finset J) →
            fluxHeight r (ℓ e) (q.2 e) ≤ k + m]
        {κ₀ κ' lam S χ : ℝ} {z : ℕ} {v : V} {d : (E ⊕ P) ⊕ J → ℕ}
        {Y : K → UnitaryFlow ℓ²(Config ℤ V E, ℂ)} {l : List (ℝ × K)} {γ : ℝ} {p : ℕ}
        {U : UnitaryFlow ℓ²(Config ℤ V E, ℂ)} {x : ℓ²(Config ℤ V E, ℂ)} {R N : ℕ} {τ : ℝ} {n₀ : ℤ}
        {ε' : ℝ},
        IsProtectable c Λ s Γ plaq β f μ t T W δ r ℓ (r * (k + m)) ε κ₀ S χ →
        (∀ i, #(termSupport Λ plaq T i) ≤ z) →
        (∀ i i', ¬Disjoint (termSupport Λ plaq T i) (termSupport Λ plaq T i') → d i' ≤ d i + 1) →
        (∀ i, v ∈ termSupport Λ plaq T i → d i = 0) →
        0 < lam → Real.log 2 ≤ 2 * κ' → κ' < κ₀ → 0 ≤ S → 0 ≤ χ →
        κ' * (L + 1) / Real.log 2 * energyScale S κ₀ κ' ≤ lam →
        IsGeneratedBy (configBasis ℤ V E) U (lam • ∑ v, (a v : ℝ) • gaussOp c Λ s v +
          (hermitianFermionicHamiltonian (integerPairing c) 1 (integerPairing_one c) Λ s
            plaq β f μ t + ∑ j, W j)) →
        ∀ (grpD : V ⊕ (E ⊕ V) → K) (grp : (E ⊕ P) ⊕ J → K),
        (∀ κ, IsGeneratedBy (configBasis ℤ V E) (Y κ)
          (∑ i with grpD i = κ,
              (Sum.elim (fun v ↦ lam • (a v : ℝ) • gaussOp c Λ s v) (siteTerms c Λ s f μ) :
                V ⊕ (E ⊕ V) → _) i +
            ∑ i with grp i = κ, ChargeTerms.truncatedTerm (configBasis ℤ V E)
              (Sum.elim (hopLoopTerms c Λ s plaq β t) W) (fun e q ↦ fluxHeight r (ℓ e) (q.2 e))
              (fun e ↦ (termsAt Λ plaq e).disjSum {j | Λ.linkEnds e ⊆ T j}) (k + m) i)) →
        0 ≤ γ → (∀ κ, weight l κ ≤ γ) → 1 ≤ p →
        (∀ A : K → ℓ²(Config ℤ V E, ℂ) →L[ℂ] ℓ²(Config ℤ V E, ℂ),
          IsOrder (productFormula A l) (∑ κ, A κ) p) →
        (∀ e, x ∈ cutoffSpace fun q ↦ |q.2 e - ℓ e| ≤ r * k) →
        x ∈ cutoffSpace (fun q ↦ gaussValue Λ s v q = n₀) →
        0 < N → 8 * (z * S) * γ * |τ| ≤ N → 0 < ε' →
        2 * (1 + Real.exp 1) * (z * S) * |τ| +
          Real.log (16 * (∑ i with v ∈ termSupport Λ plaq T i, Sum.elim (termBound β t) δ i) * |τ| /
            ε') ≤ R →
        Real.exp 2 * (χ * |τ|) ≤ m →
        Real.log (16 * √(z * g : ℕ) * (∑ i with d i < R, Sum.elim (termBound β t) δ i) * |τ| /
          ε') ≤ m →
        (2 * (2 * γ * p ! * (2 * (z * S + z * (|lam| *
            ((2 * g * (r * (k + m) : ℕ) + 2 : ℤ) : ℝ) ^ (N₀ - 1) *
              ((2 * g * (r * (k + m) : ℕ) + 2 : ℤ) : ℝ) + 2 * S)) * γ) ^ p *
          Real.exp (8 * (z * S) * γ * |τ|) *
            ∑ i with v ∈ termSupport Λ plaq T i, Sum.elim (termBound β t) δ i) *
              |τ| ^ (p + 1) / ε') ^ (1 / (p : ℝ)) ≤ N →
        ‖(UnitaryFlow.formula Y l (τ / N) ^ N) x -
            (cutoffSpace fun q ↦ gaussValue Λ s v q = n₀).starProjection
              ((UnitaryFlow.formula Y l (τ / N) ^ N) x)‖ ^ 2 ≤
          ((2 * (energyScale S κ₀ κ' / lam * Real.exp (κ₀ - κ') +
              10 * |τ| * S * Real.exp (-(κ' * (L + 1)))) +
            2 * truncationError (Fintype.card E) χ m τ) ^ 2 + ε') * ‖x‖ ^ 2 := by
  have hloop : ∀ e, Λ.src e ≠ Λ.dst e := fun e ↦ (hΓ e).ne
  have hwin : ∀ q : Config ℤ V E, (∀ e, fluxHeight r (ℓ e) (q.2 e) ≤ k + m) → ∀ e,
      |q.2 e - ℓ e| ≤ (r * (k + m) : ℕ) := fun q hq e ↦ by
    have := (fluxHeight_le_iff hr).mp (hq e)
    exact_mod_cast this
  obtain ⟨a, ha, key⟩ := WindowTerms.exists_linear_protection_formula (isLocalHeight_flux c Λ s r ℓ)
    (fun v ↦ gaussLaw_mem_vertexNet (S := system (integerPairing c) 1 (integerPairing_one c) Λ s)
      (fun _ ↦ parity_mul_self) (isGaussLaw_gaussOp c Λ s) v)
    (gaussOp_configBasis c Λ s) (k := k) (m := m) (w := 2 * g * (r * (k + m) : ℕ) + 2)
    (fun v q q' hq hq' ↦
      (abs_gaussValue_sub_le Λ s hloop (hg v) (hwin q hq) (hwin q' hq')).trans_lt (by lia))
    (by linarith [show (0 : ℤ) ≤ 2 * g * (r * (k + m) : ℕ) by positivity]) Γ hL hN₀
  refine ⟨a, ha, fun {P J K _ _ _ _ _ plaq β f μ t T W δ ε _ κ₀ κ' lam S χ z v d Y l γ p U x R N τ
    n₀ ε'} hH hz hd hd₀ hl hκ' hκ hS hχ hlam hU grpD grp hY hγ hwt hp hSp hx hxn hN hN' hε hR hm hm'
    hNε ↦ ?_⟩
  have hT := hH.windowTerms hloop hwin
  have hsub : ∀ e, ∀ i ∈ (termsAt Λ plaq e).disjSum ({j | Λ.linkEnds e ⊆ T j} : Finset J),
      Λ.linkEnds e ⊆ termSupport Λ plaq T i := by
    rintro e ((e' | p') | j) hi
    · have : e' = e := by simpa [termsAt] using hi
      exact this ▸ subset_rfl
    · exact (plaq p').2.linkEnds_subset_vertices (by simpa [termsAt] using hi)
    · simpa using hi
  refine key (U := U) (r := fun i ↦ {j | (Sum.elim Λ.linkEnds fun v ↦ {v} : E ⊕ V → Finset V) i ⊆
      termSupport Λ plaq T j}) hT ?_ (fun e ↦ ⟨_, mem_insert_self _ _⟩) hz
    (isConnectedIn_siteSupport Λ hΓ) (hH.isConnectedIn hΓ) ?_ (fun i j hj ↦ (mem_filter.1 hj).2)
    hsub hd hd₀ hl hκ' hκ hS (hH.sum_strength_le hloop) hlam
    (hH.perturbation.isHeight hloop hH.flow_le hr ℓ) hχ hH.sum_change_le ?_ ?_ grpD grp hY hγ hwt hp
    hSp (fun e q hq ↦ hx e q fun h0 ↦ hq ((fluxHeight_le_iff hr).mpr h0)) hxn hN hN' hε hR hm hm'
    hNε
  · rintro (e | v)
    exacts [⟨_, mem_insert_self _ _⟩, singleton_nonempty v]
  · -- a term changes the energies of the links and the vertices in its support only
    rintro (e | u) i hi q j hj
    · exact congr_arg (f e) (flux_eq_of_not_subset c Λ s (hT.mem i)
        (fun h ↦ hi (mem_filter.2 ⟨mem_univ _, h⟩)) hj)
    · have h1 := (gaussNet c Λ s).commute_of_disjoint
        (disjoint_singleton_right.2 fun h ↦ hi (mem_filter.2 ⟨mem_univ _,
          singleton_subset_iff.2 h⟩)) (hT.mem i) (hT.diag_mem (.inr u))
      exact_mod_cast Module.Basis.eq_of_commute_of_repr_ne_zero (hT.diag_basis (.inr u)) h1 hj
  · -- the links with both ends in the support of a term
    classical
    intro i
    rw [Set.ncard_eq_toFinset_card']
    calc _ ≤ #((termSupport Λ plaq T i).biUnion fun x ↦ {e | x ∈ Λ.linkEnds e}) := by
          refine card_le_card fun e he ↦ ?_
          have h1 := hsub e i (by simpa using he)
          exact mem_biUnion.2 ⟨Λ.src e, h1 (mem_insert_self _ _), by simp [Λ.mem_linkEnds]⟩
      _ ≤ #(termSupport Λ plaq T i) * g := card_biUnion_le_card_mul _ _ _ fun x _ ↦ hg x
      _ ≤ z * g := Nat.mul_le_mul_right _ (hz i)
  · rw [hermitianFermionicHamiltonian_eq_sum] at hU
    have h1 : ∑ i, Sum.elim (hopLoopTerms c Λ s plaq β t) W i =
        ∑ i, hopLoopTerms c Λ s plaq β t i + ∑ j, W j := Fintype.sum_sum_type _
    rwa [h1, ← add_assoc (∑ d, siteTerms c Λ s f μ d)]

end FluxMatter

end LGT

end
