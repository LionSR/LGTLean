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
linear penalty `λ Σ_v a_v Q_v`. Let the Gauss law at the vertex `v` have the value `n₀` in the
initial state, and let `η = 2 ((λ₁ / λ) e^{κ₀ - κ'} + 10 |τ| S e^{-κ' (L + 1)})`.

* *Digital simulation* (`LGT.FluxMatter.exists_linear_protection_formula`): `N` steps of a product
  formula of order `p` over any grouping of the terms, with links cut off at a distance `r K` from a
  background flux, give a state whose part with `Q_v ≠ n₀` has the squared norm at most `η² + ε`,
  where `ε` is the error of the product formula at `v`. Any cutoff `K` is allowed.
* *Without a cutoff* (`LGT.FluxMatter.exists_linear_protection_local`): the part with `Q_v ≠ n₀` of
  the exact evolution has the squared norm at most `η² + ε` for a number `ε` that does not depend on
  the number of links, in contrast to the truncation error of the state in
  `LGT.FluxMatter.exists_linear_protection`.

Neither the bounds nor the coefficients `a_v` depend on the size of the lattice.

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

omit [LinearOrder V] [Fintype V] [Fintype E] [DecidableEq E] in
/-- The supports of the electric and the mass terms are not empty. -/
theorem nonempty_siteSupport [DecidableEq V] :
    ∀ i, ((Sum.elim Λ.linkEnds fun v ↦ {v} : E ⊕ V → Finset V) i).Nonempty := by
  rintro (e | v)
  exacts [⟨_, mem_insert_self _ _⟩, singleton_nonempty v]

omit [Fintype V] [Fintype E] in
/-- A term raises the flux of a link only if its support contains the ends of the link. -/
theorem linkEnds_subset_termSupport {P J : Type*} [Fintype P] [DecidableEq P] [Fintype J]
    {plaq : P → Σ x : V, Λ.Path x x} {T : J → Finset V} :
    ∀ e, ∀ i ∈ (termsAt Λ plaq e).disjSum ({j | Λ.linkEnds e ⊆ T j} : Finset J),
      Λ.linkEnds e ⊆ termSupport Λ plaq T i := by
  rintro e ((e' | p') | j) hi
  · have : e' = e := by simpa [termsAt] using hi
    exact this ▸ subset_rfl
  · exact (plaq p').2.linkEnds_subset_vertices (by simpa [termsAt] using hi)
  · simpa using hi

omit [Fintype V] in
/-- A term on `z` vertices raises the fluxes of at most `z g` links. -/
theorem ncard_links_le {P J : Type*} [Fintype P] [DecidableEq P] [Fintype J]
    {plaq : P → Σ x : V, Λ.Path x x} {T : J → Finset V} {g z : ℕ}
    (hg : ∀ x, #{e | x ∈ Λ.linkEnds e} ≤ g) {i : (E ⊕ P) ⊕ J}
    (hz : #(termSupport Λ plaq T i) ≤ z) :
    {e | i ∈ (termsAt Λ plaq e).disjSum ({j | Λ.linkEnds e ⊆ T j} : Finset J)}.ncard ≤ z * g := by
  classical
  rw [Set.ncard_eq_toFinset_card']
  calc _ ≤ #((termSupport Λ plaq T i).biUnion fun x ↦ {e | x ∈ Λ.linkEnds e}) := by
        refine card_le_card fun e he ↦ ?_
        have h1 := linkEnds_subset_termSupport Λ e i (by simpa using he)
        exact mem_biUnion.2 ⟨Λ.src e, h1 (mem_insert_self _ _), by simp [Λ.mem_linkEnds]⟩
    _ ≤ #(termSupport Λ plaq T i) * g := card_biUnion_le_card_mul _ _ _ fun x _ ↦ hg x
    _ ≤ z * g := Nat.mul_le_mul_right _ hz

variable {c Λ s} in
/-- A term changes the energies of the links and the vertices in its support only. -/
theorem energy_eq_of_not_subset {P J : Type*} [Fintype P] [Fintype J] {f : E → ℤ → ℝ} {μ : V → ℝ}
    {ω : E ⊕ V → Config ℤ V E → ℝ}
    (hω : ω = Sum.elim (fun e q ↦ f e (q.2 e)) fun v q ↦ if q.1 v then μ v else 0)
    {ε : E ⊕ V → ℝ} {p : Config ℤ V E → Prop} {S' : (E ⊕ P) ⊕ J → Finset V}
    {T' : (E ⊕ P) ⊕ J → Module.End ℂ (StateSpace ℂ ℤ V E)} {c' : (E ⊕ P) ⊕ J → ℝ}
    (hWT : WindowTerms (gaussNet c Λ s) (configBasis ℤ V E) p
      (Sum.elim Λ.linkEnds fun v ↦ {v}) (siteTerms c Λ s f μ) ω ε S' T' c') :
    ∀ i, ∀ j ∉ ({j | (Sum.elim Λ.linkEnds fun v ↦ {v} : E ⊕ V → Finset V) i ⊆ S' j} : Finset _),
      ∀ q q', (configBasis ℤ V E).repr (T' j (configBasis ℤ V E q)) q' ≠ 0 → ω i q' = ω i q := by
  subst hω
  rintro (e | u) i hi q j hj
  · exact congr_arg (f e) (flux_eq_of_not_subset c Λ s (hWT.mem i)
      (fun h ↦ hi (mem_filter.2 ⟨mem_univ _, h⟩)) hj)
  · have h1 := (gaussNet c Λ s).commute_of_disjoint
      (disjoint_singleton_right.2 fun h ↦ hi (mem_filter.2 ⟨mem_univ _,
        singleton_subset_iff.2 h⟩)) (hWT.mem i) (hWT.diag_mem (.inr u))
    exact_mod_cast Module.Basis.eq_of_commute_of_repr_ne_zero (hWT.diag_basis (.inr u)) h1 hj

/-- **Digital simulation of `U(1)` lattice gauge theory with a linear protection of the Gauss
laws.** Let the ends of every link be adjacent in the graph `Γ`, let its balls of radius `L - 1`
have at most `N₀` vertices, `L ≥ 1`, and let at most `g` links end at a vertex. For a background
flux `ℓ`, numbers `r ≥ 1` and `K` there are integers `1 ≤ a_v ≤ B^{N₀ - 1}`, `B = 2 g r K + 2`, with
the following property. Let `H = λ Σ_v a_v Q_v + H₀ + Σ_j W_j` satisfy the assumptions of
`LGT.FluxMatter.exists_linear_protection` for the distance `r K` of the fluxes from the background,
let every term act on at most `z` vertices, and let `x` be a state with `|E_e - ℓ_e| ≤ r K` on every
link and `Q_v = n₀`. Cut the links off at `|E_e - ℓ_e| ≤ r K`, and let `𝒮` be a product formula of
order `p` over any grouping of the terms. For `N ≥ 8 z S γ |τ|` the part of `𝒮(τ/N)^N x` with
`Q_v ≠ n₀` has the squared norm at most `(η² + ε) ‖x‖²`, with the bounds `c_i` of the terms,
`η = 2 ((λ₁ / λ) e^{κ₀ - κ'} + 10 |τ| S e^{-κ' (L + 1)})` and
`ε = 2 γ p! (2 z (λ B^{N₀} + 3 S) γ)^p |τ|^{p+1}/N^p e^{8zSγ|τ|} ∑_{i ∋ v} c_i`. -/
theorem exists_linear_protection_formula (Γ : SimpleGraph V)
    (hΓ : ∀ e, Γ.Adj (Λ.src e) (Λ.dst e)) {L N₀ g : ℕ} (hL : 1 ≤ L)
    (hN₀ : ∀ x, #(graphBall Γ x (L - 1)) ≤ N₀) (hg : ∀ x, #{e | x ∈ Λ.linkEnds e} ≤ g) (ℓ : E → ℤ)
    {r : ℕ} (hr : 0 < r) (K₀ : ℕ) :
    ∃ a : V → ℤ, (∀ v, 1 ≤ a v ∧ a v ≤ (2 * g * (r * K₀ : ℕ) + 2) ^ (N₀ - 1)) ∧
      ∀ {P J K : Type*} [Fintype P] [DecidableEq P] [Fintype J] [Fintype K] [DecidableEq K]
        {plaq : P → Σ x : V, Λ.Path x x} {β : P → ℂ} {f : E → ℤ → ℝ} {μ : V → ℝ} {t : E → ℂ}
        {T : J → Finset V} {W : J → Module.End ℂ (StateSpace ℂ ℤ V E)} {δ : J → ℝ} {ε : E → ℝ}
        [∀ i, DecidablePred fun q : Config ℤ V E ↦
          ∀ e, i ∈ (termsAt Λ plaq e).disjSum ({j | Λ.linkEnds e ⊆ T j} : Finset J) →
            fluxHeight r (ℓ e) (q.2 e) ≤ K₀]
        {κ₀ κ' lam S χ : ℝ} {z : ℕ} {v : V}
        {Y : K → UnitaryFlow ℓ²(Config ℤ V E, ℂ)} {l : List (ℝ × K)} {γ : ℝ} {p : ℕ}
        {x : ℓ²(Config ℤ V E, ℂ)} {N : ℕ} {τ : ℝ} {n₀ : ℤ},
        IsProtectable c Λ s Γ plaq β f μ t T W δ r ℓ (r * K₀) ε κ₀ S χ →
        (∀ i, #(termSupport Λ plaq T i) ≤ z) →
        0 < lam → Real.log 2 ≤ 2 * κ' → κ' < κ₀ → 0 ≤ S →
        κ' * (L + 1) / Real.log 2 * energyScale S κ₀ κ' ≤ lam →
        ∀ (grpD : V ⊕ (E ⊕ V) → K) (grp : (E ⊕ P) ⊕ J → K),
        (∀ κ, IsGeneratedBy (configBasis ℤ V E) (Y κ)
          (∑ i with grpD i = κ,
              (Sum.elim (fun v ↦ lam • (a v : ℝ) • gaussOp c Λ s v) (siteTerms c Λ s f μ) :
                V ⊕ (E ⊕ V) → _) i +
            ∑ i with grp i = κ, ChargeTerms.truncatedTerm (configBasis ℤ V E)
              (Sum.elim (hopLoopTerms c Λ s plaq β t) W) (fun e q ↦ fluxHeight r (ℓ e) (q.2 e))
              (fun e ↦ (termsAt Λ plaq e).disjSum {j | Λ.linkEnds e ⊆ T j}) K₀ i)) →
        0 ≤ γ → (∀ κ, weight l κ ≤ γ) → 1 ≤ p →
        (∀ A : K → ℓ²(Config ℤ V E, ℂ) →L[ℂ] ℓ²(Config ℤ V E, ℂ),
          IsOrder (productFormula A l) (∑ κ, A κ) p) →
        (∀ e, x ∈ cutoffSpace fun q ↦ |q.2 e - ℓ e| ≤ r * K₀) →
        x ∈ cutoffSpace (fun q ↦ gaussValue Λ s v q = n₀) →
        0 < N → 8 * (z * S) * γ * |τ| ≤ N →
        ‖(UnitaryFlow.formula Y l (τ / N) ^ N) x -
            (cutoffSpace fun q ↦ gaussValue Λ s v q = n₀).starProjection
              ((UnitaryFlow.formula Y l (τ / N) ^ N) x)‖ ^ 2 ≤
          ((2 * (energyScale S κ₀ κ' / lam * Real.exp (κ₀ - κ') +
              10 * |τ| * S * Real.exp (-(κ' * (L + 1))))) ^ 2 +
            2 * γ * p ! *
              (2 * (z * (lam * ((2 * g * (r * K₀ : ℕ) + 2 : ℤ) : ℝ) ^ N₀ + 3 * S)) * γ) ^ p *
              (|τ| ^ (p + 1) / N ^ p) * Real.exp (8 * (z * S) * γ * |τ|) *
                ∑ i with v ∈ termSupport Λ plaq T i, Sum.elim (termBound β t) δ i) *
            ‖x‖ ^ 2 := by
  have hloop : ∀ e, Λ.src e ≠ Λ.dst e := fun e ↦ (hΓ e).ne
  have hwin : ∀ q : Config ℤ V E, (∀ e, fluxHeight r (ℓ e) (q.2 e) ≤ K₀) → ∀ e,
      |q.2 e - ℓ e| ≤ (r * K₀ : ℕ) := fun q hq e ↦ by
    have := (fluxHeight_le_iff hr).mp (hq e)
    exact_mod_cast this
  obtain ⟨a, ha, key⟩ := WindowTerms.exists_linear_protection_formula (isLocalHeight_flux c Λ s r ℓ)
    (fun v ↦ gaussLaw_mem_vertexNet (S := system (integerPairing c) 1 (integerPairing_one c) Λ s)
      (fun _ ↦ parity_mul_self) (isGaussLaw_gaussOp c Λ s) v)
    (gaussOp_configBasis c Λ s) (L := K₀) (w := 2 * g * (r * K₀ : ℕ) + 2)
    (fun v q q' hq hq' ↦
      (abs_gaussValue_sub_le Λ s hloop (hg v) (hwin q hq) (hwin q' hq')).trans_lt (by lia))
    (by linarith [show (0 : ℤ) ≤ 2 * g * (r * K₀ : ℕ) by positivity]) Γ hL hN₀
  refine ⟨a, ha, fun {P J K _ _ _ _ _ plaq β f μ t T W δ ε _ κ₀ κ' lam S χ z v Y l γ p x N τ
    n₀} hH hz hl hκ' hκ hS hlam grpD grp hY hγ hwt hp hSp hx hxn hN hN' ↦ ?_⟩
  have hT := hH.windowTerms hloop hwin
  exact key (r := fun i ↦ {j | (Sum.elim Λ.linkEnds fun v ↦ {v} : E ⊕ V → Finset V) i ⊆
      termSupport Λ plaq T j}) hT (nonempty_siteSupport Λ) hz
    (isConnectedIn_siteSupport Λ hΓ) (hH.isConnectedIn hΓ) (energy_eq_of_not_subset rfl hT)
    (fun i j hj ↦ (mem_filter.1 hj).2) (linkEnds_subset_termSupport Λ) hl hκ' hκ hS
    (hH.sum_strength_le hloop) hlam (hH.perturbation.isHeight hloop hH.flow_le hr ℓ) grpD grp hY hγ
    hwt hp hSp (fun e q hq ↦ hx e q fun h0 ↦ hq ((fluxHeight_le_iff hr).mpr h0)) hxn hN hN'

/-- **The linear protection of the Gauss law of `U(1)` with unbounded flux, independent of the
volume.** In the setting of `LGT.FluxMatter.exists_linear_protection`, with integers
`1 ≤ a_v ≤ (2 g r (k + m) + 2)^{N₀ - 1}`, let every term act on at most `z` vertices, let `d` be a
distance of the terms from `v`, and let `x` be a state with `|E_e - ℓ_e| ≤ r k` on every link and
`Q_v = n₀`. If, with the bounds `c_i` of the terms,

* `ρ ≥ 2(1 + e) z S|τ| + log(8 ∑_{i ∋ v} c_i |τ| / ε)`;
* `m ≥ e² χ|τ|` and `m ≥ log(8 √(z g) ∑_{d_i < ρ} c_i |τ| / ε)`,

then the part of `e^{-iτH} x` with `Q_v ≠ n₀` has norm at most `(η² + ε)^{1/2} ‖x‖` with
`η = 2 ((λ₁ / λ) e^{κ₀ - κ'} + 10 |τ| S e^{-κ' (L + 1)})`. The number of links does not enter the
bound, `m` or the `a_v`. -/
theorem exists_linear_protection_local (Γ : SimpleGraph V)
    (hΓ : ∀ e, Γ.Adj (Λ.src e) (Λ.dst e)) {L N₀ g : ℕ} (hL : 1 ≤ L)
    (hN₀ : ∀ x, #(graphBall Γ x (L - 1)) ≤ N₀) (hg : ∀ x, #{e | x ∈ Λ.linkEnds e} ≤ g) (ℓ : E → ℤ)
    {r : ℕ} (hr : 0 < r) (k m : ℕ) :
    ∃ a : V → ℤ, (∀ v, 1 ≤ a v ∧ a v ≤ (2 * g * (r * (k + m) : ℕ) + 2) ^ (N₀ - 1)) ∧
      ∀ {P J : Type*} [Fintype P] [Fintype J]
        {plaq : P → Σ x : V, Λ.Path x x} {β : P → ℂ} {f : E → ℤ → ℝ} {μ : V → ℝ} {t : E → ℂ}
        {T : J → Finset V} {W : J → Module.End ℂ (StateSpace ℂ ℤ V E)} {δ : J → ℝ} {ε : E → ℝ}
        {κ₀ κ' lam S χ : ℝ} {z : ℕ} {v : V} {d : (E ⊕ P) ⊕ J → ℕ}
        {U : UnitaryFlow ℓ²(Config ℤ V E, ℂ)} {x : ℓ²(Config ℤ V E, ℂ)} {ρ : ℕ} {τ : ℝ} {n₀ : ℤ}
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
        (∀ e, x ∈ cutoffSpace fun q ↦ |q.2 e - ℓ e| ≤ r * k) →
        x ∈ cutoffSpace (fun q ↦ gaussValue Λ s v q = n₀) → 0 < ε' →
        2 * (1 + Real.exp 1) * (z * S) * |τ| +
          Real.log (8 * (∑ i with v ∈ termSupport Λ plaq T i, Sum.elim (termBound β t) δ i) * |τ| /
            ε') ≤ ρ →
        Real.exp 2 * (χ * |τ|) ≤ m →
        Real.log (8 * √(z * g : ℕ) * (∑ i with d i < ρ, Sum.elim (termBound β t) δ i) * |τ| /
          ε') ≤ m →
        ‖U τ x - (cutoffSpace fun q ↦ gaussValue Λ s v q = n₀).starProjection (U τ x)‖ ^ 2 ≤
          ((2 * (energyScale S κ₀ κ' / lam * Real.exp (κ₀ - κ') +
              10 * |τ| * S * Real.exp (-(κ' * (L + 1))))) ^ 2 + ε') * ‖x‖ ^ 2 := by
  classical
  have hloop : ∀ e, Λ.src e ≠ Λ.dst e := fun e ↦ (hΓ e).ne
  have hwin : ∀ q : Config ℤ V E, (∀ e, fluxHeight r (ℓ e) (q.2 e) ≤ k + m) → ∀ e,
      |q.2 e - ℓ e| ≤ (r * (k + m) : ℕ) := fun q hq e ↦ by
    have := (fluxHeight_le_iff hr).mp (hq e)
    exact_mod_cast this
  obtain ⟨a, ha, key⟩ := WindowTerms.exists_linear_protection_local (isLocalHeight_flux c Λ s r ℓ)
    (fun v ↦ gaussLaw_mem_vertexNet (S := system (integerPairing c) 1 (integerPairing_one c) Λ s)
      (fun _ ↦ parity_mul_self) (isGaussLaw_gaussOp c Λ s) v)
    (gaussOp_configBasis c Λ s) (w := 2 * g * (r * (k + m) : ℕ) + 2)
    (fun v q q' hq hq' ↦
      (abs_gaussValue_sub_le Λ s hloop (hg v) (hwin q hq) (hwin q' hq')).trans_lt (by lia)) rfl
    (by linarith [show (0 : ℤ) ≤ 2 * g * (r * (k + m) : ℕ) by positivity]) Γ hL hN₀
  refine ⟨a, ha, fun {P J _ _ plaq β f μ t T W δ ε κ₀ κ' lam S χ z v d U x ρ τ n₀ ε'} hH hz hd hd₀
    hl hκ' hκ hS hχ hlam hU hx hxn hε hρ hm hm' ↦ ?_⟩
  have hT := hH.windowTerms hloop hwin
  refine key (U := U) (r := fun i ↦ {j | (Sum.elim Λ.linkEnds fun v ↦ {v} : E ⊕ V → Finset V) i ⊆
      termSupport Λ plaq T j}) hT (nonempty_siteSupport Λ) hz (isConnectedIn_siteSupport Λ hΓ)
    (hH.isConnectedIn hΓ) (energy_eq_of_not_subset rfl hT) (fun i j hj ↦ (mem_filter.1 hj).2)
    (linkEnds_subset_termSupport Λ) hd hd₀ hl hκ' hκ hS (hH.sum_strength_le hloop) hlam
    (hH.perturbation.isHeight hloop hH.flow_le hr ℓ) hχ hH.sum_change_le
    (fun i ↦ ncard_links_le Λ hg (hz i)) ?_
    (fun e q hq ↦ hx e q fun h0 ↦ hq ((fluxHeight_le_iff hr).mpr h0)) hxn hε hρ hm hm'
  · rw [hermitianFermionicHamiltonian_eq_sum] at hU
    have h1 : ∑ i, Sum.elim (hopLoopTerms c Λ s plaq β t) W i =
        ∑ i, hopLoopTerms c Λ s plaq β t i + ∑ j, W j := Fintype.sum_sum_type _
    rwa [h1, ← add_assoc (∑ d, siteTerms c Λ s f μ d)]

end FluxMatter

end LGT

end
