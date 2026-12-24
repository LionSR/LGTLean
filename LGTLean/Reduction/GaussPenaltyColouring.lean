/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.GaussPenaltyLattice
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The time of the linear protection as a function of the size of the coefficients

The linear protection `λ Σ_v c_v G_v` conserves the Gauss laws for a time that grows exponentially
with the number `R` of vertices of the regions on which the coefficients `c_v` separate the values
of the Gauss laws. The regions that occur are connected in the graph `Γ` of the interactions, so
coefficients from a colouring suffice (`LGT.exists_separates`): if every ball of radius `R - 1` has
at most `N` vertices, there are integer coefficients with `1 ≤ c_v ≤ m^{N - 1}`, where `m` bounds
the differences of the values of one Gauss law. With `J` the strength of the Hamiltonian at a
vertex and `λ₁ = 60 π e^{-κ'} J / (κ₀ - κ')`, for `λ ≥ κ' (R + 1) λ₁ / ln 2`,
```
‖τ_t(G_v) - G_v‖ ≤ 2 ‖G_v‖ ((λ₁ / λ) e^{κ₀ - κ'} + 10 J |t| e^{-κ' (R + 1)}) .
```
The number of vertices of the lattice does not enter. The largest coefficient `c_max = m^{N - 1}`
fixes the time `(10 J)⁻¹ e^{κ' (R + 1)}` up to which the Gauss laws are protected:

* on any graph of degree at most `g`, `N = (g + 1)^{R - 1}`, and the time is at least
  `(10 J)⁻¹ e^{κ'} N^{κ' / ln (g + 1)}`, `N = 1 + ln c_max / ln m`: it grows as a power of
  the logarithm of the largest coefficient
  (`IsGaussFamily.exists_linear_protection_of_degree_le`);
* on a lattice in `d` dimensions `N` grows like `R^d`, and the time grows as the exponential of
  the power `1 / d` of the logarithm of the largest coefficient
  (`LGT.FiniteGroupFermion.exists_linear_protection_hypercubic` for the hypercubic torus).

Source: Halimeh, Lang, Mildenberger, Jiang and Hauke, arXiv:2007.00668, `eq:c_j`, lines
256–262, where the coefficients are required to separate the value zero on the whole lattice, which
forces them to grow exponentially with its size (`LGT.two_pow_card_le_of_compliant`); that other
sequences can suffice for local errors is said there on the ground of numerical results (lines 191
and 338); see `docs/paper-gaps/hlmjh20_compliant_sequences.tex`.

## Main results

* `LGT.IsGaussFamily.exists_linear_protection` — for a bound `N` on the balls of radius `R - 1`.
* `LGT.IsGaussFamily.exists_linear_protection_of_degree_le` — for `N` colours on a graph of
  bounded degree.
* `LGT.GaugeSystem.KogutSusskind.exists_linear_protection`,
  `LGT.GaugeSystem.KogutSusskind.exists_linear_protection_of_degree` — the same for a
  Kogut–Susskind Hamiltonian with gauge-breaking terms, in terms of its couplings.
-/

open Finset NormedSpace

namespace LGT

open ManyBody ManyBody.Potential PeriodicAverage

namespace IsGaussFamily

variable {V : Type*} {A : Type*} [CStarAlgebra A] [Fintype V] [DecidableEq V] {𝔄 : LocalNet ℂ V A}
  {G : V → A} (hG : IsGaussFamily 𝔄 G) {m : ℤ} (hm1 : 1 ≤ m)
  (hm : ∀ u, ∀ μ ∈ spectrum ℝ (G u), ∀ ν ∈ spectrum ℝ (G u), |μ - ν| < m)
include hG hm1 hm

/-- **Linear protection with coefficients that do not depend on the number of vertices.** Let every
ball of radius `R - 1` of the graph `Γ` have at most `N` vertices, `R ≥ 1`, and let the values of
every `G_u` lie in an interval of length less than `m`. There are integer coefficients
`1 ≤ c_v ≤ m^{N - 1}` with the following property. For every self-adjoint Hamiltonian
`H = Σ_i h_i` whose terms are localized in sets `T_i` connected in `Γ`, with
`Σ_{i : v ∈ T_i} e^{κ₀ |T_i|} ‖h_i‖ ≤ J` at every vertex, for `ln 2 / 2 ≤ κ' < κ₀`, for all
`λ ≥ κ' (R + 1) λ₁ / ln 2` with `λ₁ = 60 π e^{-κ'} J / (κ₀ - κ')`, at every vertex `v` and for all
times `t`, for every `K` in the region `{v}` that commutes with all operators commuting with `G_v`,
`‖τ_t(K) - K‖ ≤ 2 ‖K‖ ((λ₁ / λ) e^{κ₀ - κ'} + 10 |t| J e^{-κ' (R + 1)})`. -/
theorem exists_linear_protection_of_commute (Γ : SimpleGraph V) {R N : ℕ} (hR : 1 ≤ R)
    (hN : ∀ x, #(graphBall Γ x (R - 1)) ≤ N) :
    ∃ c : V → ℤ, (∀ v, 1 ≤ c v ∧ c v ≤ m ^ (N - 1)) ∧
      ∀ {ι : Type*} [Fintype ι] {T : ι → Finset V} {h : ι → A} {κ₀ κ' lam J : ℝ},
        star (gather T h) = gather T h → (∀ i, h i ∈ 𝔄.region (T i)) →
        (∀ i, IsConnectedIn Γ (T i)) → 0 < lam → Real.log 2 ≤ 2 * κ' → κ' < κ₀ → 0 ≤ J →
        (∀ x, ∑ i with x ∈ T i, Real.exp (κ₀ * #(T i)) * ‖h i‖ ≤ J) →
        κ' * (R + 1) / Real.log 2 * energyScale J κ₀ κ' ≤ lam → ∀ {v : V} {K : A},
        K ∈ 𝔄.region {v} → (∀ X, Commute X (G v) → Commute X K) → ∀ t : ℝ,
        ‖flow (lam • ∑ u, (c u : ℝ) • G u + ∑ i, h i) t K - K‖ ≤
          2 * ‖K‖ * (energyScale J κ₀ κ' / lam * Real.exp (κ₀ - κ') +
            10 * |t| * J * Real.exp (-(κ' * (R + 1)))) := by
  obtain ⟨c, hc, hsep⟩ := exists_separates hG.hasIntegerSpectrum hm1 hm Γ hN
  refine ⟨c, hc, fun {ι _ T h κ₀ κ' lam J} hs hh hT hl hκ' hκ hJ0 hJ hlam v K hK hKG t ↦ ?_⟩
  have h2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hκ0 : 0 ≤ κ' := by linarith
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have h3 : 1 ≤ κ' * (R + 1) / Real.log 2 := by
    rw [one_le_div h2]
    nlinarith
  have hn : 0 < ⌊κ' * (R + 1) / Real.log 2⌋₊ := Nat.floor_pos.mpr h3
  have hE : 0 ≤ energyScale J κ₀ κ' := by
    have := sub_pos.mpr hκ
    rw [energyScale]
    positivity
  have h4 := hG.linear_protection_of_terms_of_commute hs hh hl hκ0 hκ hn hJ0 hJ
    ((mul_le_mul_of_nonneg_right (Nat.floor_le (zero_le_one.trans h3)) hE).trans hlam)
    ((le_div_iff₀ h2).mp (Nat.floor_le (zero_le_one.trans h3))) (P := IsConnectedIn Γ) hT
    (fun _ _ h1 h2 h ↦ h1.union h2 h) (fun Z hZ hv hZR ↦ hsep Z v hZ hv hZR) hK hKG t (R := R)
  refine h4.trans ?_
  have h5 := LocalSplitting.half_pow_floor_le (κ' * (R + 1) / Real.log 2)
  rw [mul_div_cancel₀ _ (Real.log_pos one_lt_two).ne'] at h5
  have h6 : 5 * |t| * (1 / 2) ^ ⌊κ' * (R + 1) / Real.log 2⌋₊ * J ≤
      10 * |t| * J * Real.exp (-(κ' * (R + 1))) := by
    have h7 := mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ 5 * |t| * J)
    linarith
  gcongr

/-- Linear protection with coefficients that do not depend on the number of vertices, for the Gauss
laws themselves. -/
theorem exists_linear_protection (Γ : SimpleGraph V) {R N : ℕ} (hR : 1 ≤ R)
    (hN : ∀ x, #(graphBall Γ x (R - 1)) ≤ N) :
    ∃ c : V → ℤ, (∀ v, 1 ≤ c v ∧ c v ≤ m ^ (N - 1)) ∧
      ∀ {ι : Type*} [Fintype ι] {T : ι → Finset V} {h : ι → A} {κ₀ κ' lam J : ℝ},
        star (gather T h) = gather T h → (∀ i, h i ∈ 𝔄.region (T i)) →
        (∀ i, IsConnectedIn Γ (T i)) → 0 < lam → Real.log 2 ≤ 2 * κ' → κ' < κ₀ → 0 ≤ J →
        (∀ x, ∑ i with x ∈ T i, Real.exp (κ₀ * #(T i)) * ‖h i‖ ≤ J) →
        κ' * (R + 1) / Real.log 2 * energyScale J κ₀ κ' ≤ lam → ∀ (v : V) (t : ℝ),
        ‖flow (lam • ∑ u, (c u : ℝ) • G u + ∑ i, h i) t (G v) - G v‖ ≤
          2 * ‖G v‖ * (energyScale J κ₀ κ' / lam * Real.exp (κ₀ - κ') +
            10 * |t| * J * Real.exp (-(κ' * (R + 1)))) := by
  obtain ⟨c, hc, h⟩ := hG.exists_linear_protection_of_commute hm1 hm Γ hR hN
  exact ⟨c, hc, fun hs hh hT hl hκ' hκ hJ0 hJ hlam v t ↦
    h hs hh hT hl hκ' hκ hJ0 hJ hlam (hG.mem_region v) (fun _ hX ↦ hX) t⟩

/-- **The protection time as a function of the largest coefficient**, on a graph of degree at most
`g ≥ 1`. For every number `N ≥ 1` of colours there are integer coefficients
`1 ≤ c_v ≤ c_max = m^{N - 1}` such that, for the Hamiltonians of `exists_linear_protection` and
all `λ ≥ κ' (2 + ln N / ln (g + 1)) λ₁ / ln 2`,
`‖τ_t(G_v) - G_v‖ ≤ 2 ‖G_v‖ ((λ₁ / λ) e^{κ₀ - κ'} + 10 |t| J e^{-κ'} N^{-κ' / ln (g + 1)})`:
the Gauss laws are protected up to the time `(10 J)⁻¹ e^{κ'} N^{κ' / ln (g + 1)}`, a power of
`N = 1 + ln c_max / ln m`. -/
theorem exists_linear_protection_of_degree_le (Γ : SimpleGraph V) [DecidableRel Γ.Adj] {g N : ℕ}
    (hg0 : 1 ≤ g) (hg : ∀ x, Γ.degree x ≤ g) (hN : 1 ≤ N) :
    ∃ c : V → ℤ, (∀ v, 1 ≤ c v ∧ c v ≤ m ^ (N - 1)) ∧
      ∀ {ι : Type*} [Fintype ι] {T : ι → Finset V} {h : ι → A} {κ₀ κ' lam J : ℝ},
        star (gather T h) = gather T h → (∀ i, h i ∈ 𝔄.region (T i)) →
        (∀ i, IsConnectedIn Γ (T i)) → 0 < lam → Real.log 2 ≤ 2 * κ' → κ' < κ₀ → 0 ≤ J →
        (∀ x, ∑ i with x ∈ T i, Real.exp (κ₀ * #(T i)) * ‖h i‖ ≤ J) →
        κ' * (2 + Real.log N / Real.log (g + 1)) / Real.log 2 * energyScale J κ₀ κ' ≤ lam →
        ∀ (v : V) (t : ℝ),
        ‖flow (lam • ∑ u, (c u : ℝ) • G u + ∑ i, h i) t (G v) - G v‖ ≤
          2 * ‖G v‖ * (energyScale J κ₀ κ' / lam * Real.exp (κ₀ - κ') +
            10 * |t| * J * (Real.exp (-κ') * (N : ℝ) ^ (-(κ' / Real.log (g + 1))))) := by
  have hlg : 0 < Real.log (g + 1) := Real.log_pos (by
    have : (1 : ℝ) ≤ g := by exact_mod_cast hg0
    linarith)
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  set L := Nat.log (g + 1) N with hL
  have h1 : (g + 1) ^ L ≤ N := Nat.pow_log_le_self _ (by lia)
  have h2 : N < (g + 1) ^ (L + 1) := Nat.lt_pow_succ_log_self (by lia) _
  have h1' : (L : ℝ) ≤ Real.log N / Real.log (g + 1) := by
    rw [le_div_iff₀ hlg, ← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast h1)
  have h2' : Real.log N / Real.log (g + 1) ≤ L + 1 := by
    rw [div_le_iff₀ hlg]
    have h3 : Real.log N ≤ Real.log ((g + 1 : ℝ) ^ (L + 1)) :=
      Real.log_le_log hN' (by exact_mod_cast h2.le)
    rw [Real.log_pow] at h3
    push_cast at h3
    exact h3
  obtain ⟨c, hc, h3⟩ := hG.exists_linear_protection hm1 hm Γ (R := L + 1) (N := N) (by lia)
    fun x ↦ (card_graphBall_le Γ g hg x _).trans (by simpa using h1)
  refine ⟨c, hc, fun {ι _ T h κ₀ κ' lam J} hs hh hT hl hκ' hκ hJ0 hJ hlam v t ↦ ?_⟩
  have h4 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hκ0 : 0 ≤ κ' := by linarith
  have hE : 0 ≤ energyScale J κ₀ κ' := by
    have := sub_pos.mpr hκ
    rw [energyScale]
    positivity
  refine (h3 hs hh hT hl hκ' hκ hJ0 hJ (le_trans ?_ hlam) v t).trans ?_
  · have h5 : ((L + 1 : ℕ) + 1 : ℝ) ≤ 2 + Real.log N / Real.log (g + 1) := by
      push_cast
      linarith
    gcongr
  · have h5 : Real.exp (-(κ' * ((L + 1 : ℕ) + 1))) ≤
        Real.exp (-κ') * (N : ℝ) ^ (-(κ' / Real.log (g + 1))) := by
      rw [Real.rpow_def_of_pos hN', ← Real.exp_add, Real.exp_le_exp]
      have h6 := mul_le_mul_of_nonneg_left h2' hκ0
      have h7 : Real.log N * -(κ' / Real.log (g + 1)) =
          -(κ' * (Real.log N / Real.log (g + 1))) := by ring
      rw [h7]
      push_cast
      linarith
    gcongr

end IsGaussFamily

namespace GaugeSystem.KogutSusskind

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {V E : Type*}
  {Λ : Lattice V E} {D : G →* Matrix n n ℂ} {AL : E → Type*} {AM : V → Type*}
  [∀ e, Ring (AL e)] [∀ e, Algebra ℂ (AL e)] [∀ v, Ring (AM v)] [∀ v, Algebra ℂ (AM v)]
  {𝒜 : Type*} [CStarAlgebra 𝒜] {S : GaugeSystem Λ D AL AM 𝒜} {τ : ∀ v, AM v} [LinearOrder V]
  [Fintype V] {P H : Type*} [Fintype P] [Fintype H] [Fintype E]
  {K : S.KogutSusskind P H} {h : E ⊕ V ⊕ P ⊕ H → 𝒜} {J : Type*} [Fintype J]
  {T : J → Finset V} {W : J → 𝒜} (B : K.TermBounds h T W)

/-- **The number of neighbours of a vertex** in the graph of the supports of the terms,
`g + p (s - 1) + q (ℓ - 1) + b (r - 1)`. -/
def TermBounds.neighbours : ℕ :=
  B.degree + B.plaquettes * (B.plaquetteSize - 1) + B.hops * (B.hopSize - 1) +
    B.breaking * (B.breakingSize - 1)

theorem TermBounds.degree_supportGraph_le (x : V) :
    (supportGraph (Sum.elim K.vertexSupport T)).degree x ≤ B.neighbours := by
  have hsub : (supportGraph (Sum.elim K.vertexSupport T)).neighborFinset x ⊆
      (supportGraph Λ.linkEnds).neighborFinset x ∪
        (supportGraph fun p ↦ (K.plaquette p).2.vertices).neighborFinset x ∪
        (supportGraph fun i ↦ (K.hop i).2.2.vertices).neighborFinset x ∪
        (supportGraph T).neighborFinset x := fun y hy ↦ by
    simp only [mem_union, SimpleGraph.mem_neighborFinset, supportGraph_adj] at hy ⊢
    obtain ⟨hne, (e | v | p | i) | j, hx, hy⟩ := hy
    · exact .inl (.inl (.inl ⟨hne, e, hx, hy⟩))
    · simp only [Sum.elim_inl, vertexSupport, mem_singleton] at hx hy
      exact absurd (hx.trans hy.symm) hne
    · exact .inl (.inl (.inr ⟨hne, p, hx, hy⟩))
    · exact .inl (.inr ⟨hne, i, hx, hy⟩)
    · exact .inr ⟨hne, j, hx, hy⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
  refine Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans
    (Nat.add_le_add ?_ ?_)) ?_)) ?_ <;> rw [SimpleGraph.card_neighborFinset_eq_degree]
  · simpa using ManyBody.degree_supportGraph_le Λ.linkEnds B.card_links Λ.card_linkEnds_le x
  · exact ManyBody.degree_supportGraph_le _ B.card_plaquettes B.card_plaquette x
  · exact ManyBody.degree_supportGraph_le _ B.card_hops B.card_hop x
  · exact ManyBody.degree_supportGraph_le _ B.card_breaking B.card_support x

variable (hτ : ∀ v, τ v * τ v = 1) {Q : V → 𝒜} (hQ : S.IsGaussLaw τ Q)
  (hsa : ∀ v, IsSelfAdjoint (Q v)) (hint : ∀ v, HasIntegerSpectrum (Q v)) {m : ℤ} (hm1 : 1 ≤ m)
  (hm : ∀ u, ∀ μ ∈ spectrum ℝ (Q u), ∀ ν ∈ spectrum ℝ (Q u), |μ - ν| < m)
  (hs : star (gather K.vertexSupport h) = gather K.vertexSupport h) (hW : ∀ j, IsSelfAdjoint (W j))
  (hh : ∀ i, h i ∈ (S.vertexNet hτ hQ).region (K.vertexSupport i))
  (hWT : ∀ j, W j ∈ (S.vertexNet hτ hQ).region (T j))
include hsa hint hm1 hm hs hW hh hWT

/-- **The linear protection of a lattice gauge theory with coefficients that do not depend on
the volume.** Let `Γ` be a graph on the vertices in which the supports of the terms of the
Kogut–Susskind Hamiltonian `H₀ = Σ_i h_i` and of the gauge-breaking terms `W_j` are connected, and
whose balls of radius `R - 1` have at most `N` vertices. There are integers `1 ≤ c_v ≤ m^{N - 1}`
such that, for `ln 2 / 2 ≤ κ' < κ₀` and `λ ≥ κ' (R + 1) λ₁ / ln 2`,
`λ₁ = 60 π e^{-κ'} J(κ₀) / (κ₀ - κ')`, the evolution of `λ Σ_v c_v Q_v + H₀ + Σ_j W_j` satisfies
`‖τ_t(Q_v) - Q_v‖ ≤ 2 ‖Q_v‖ ((λ₁ / λ) e^{κ₀ - κ'} + 10 |t| J(κ₀) e^{-κ' (R + 1)})`
at every vertex and for all times. -/
theorem exists_linear_protection (Γ : SimpleGraph V)
    (hΓ : ∀ i, IsConnectedIn Γ (K.vertexSupport i)) (hΓT : ∀ j, IsConnectedIn Γ (T j)) {R N : ℕ}
    (hR : 1 ≤ R) (hN : ∀ x, #(graphBall Γ x (R - 1)) ≤ N) :
    ∃ c : V → ℤ, (∀ v, 1 ≤ c v ∧ c v ≤ m ^ (N - 1)) ∧
      ∀ {κ₀ κ' lam : ℝ}, 0 < lam → Real.log 2 ≤ 2 * κ' → κ' < κ₀ →
        κ' * (R + 1) / Real.log 2 * energyScale (B.strength κ₀) κ₀ κ' ≤ lam → ∀ (v : V) (t : ℝ),
        ‖flow (lam • ∑ u, (c u : ℝ) • Q u + (∑ i, h i + ∑ j, W j)) t (Q v) - Q v‖ ≤
          2 * ‖Q v‖ * (energyScale (B.strength κ₀) κ₀ κ' / lam * Real.exp (κ₀ - κ') +
            10 * |t| * B.strength κ₀ * Real.exp (-(κ' * (R + 1)))) := by
  obtain ⟨c, hc, h1⟩ :=
    (hQ.isGaussFamily hτ hsa hint).exists_linear_protection hm1 hm Γ hR hN
  refine ⟨c, hc, fun {κ₀ κ' lam} hl hκ' hκ hlam v t ↦ ?_⟩
  have h2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h3 := h1 (star_gather_sumElim (T := T) hs hW)
    (by rintro (i | j); exacts [hh i, hWT j]) (by rintro (i | j); exacts [hΓ i, hΓT j]) hl hκ' hκ
    (B.strength_nonneg κ₀) (B.siteStrength_le (by linarith)) hlam v t
  simpa only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] using h3

/-- **The protection time of a lattice gauge theory as a function of the largest coefficient**, on
any lattice: with `z ≥ 1` a bound on the number `g + p (s - 1) + q (ℓ - 1) + b (r - 1)` of
neighbours of a vertex, for every `N ≥ 1` there are integers `1 ≤ c_v ≤ m^{N - 1}` such that, for
`ln 2 / 2 ≤ κ' < κ₀` and `λ ≥ κ' (2 + ln N / ln (z + 1)) λ₁ / ln 2`,
`‖τ_t(Q_v) - Q_v‖ ≤ 2 ‖Q_v‖ ((λ₁ / λ) e^{κ₀ - κ'} + 10 |t| J(κ₀) e^{-κ'} N^{-κ' / ln (z + 1)})`. -/
theorem exists_linear_protection_of_degree {z N : ℕ} (hz : 1 ≤ z) (hB : B.neighbours ≤ z)
    (hN : 1 ≤ N) :
    ∃ c : V → ℤ, (∀ v, 1 ≤ c v ∧ c v ≤ m ^ (N - 1)) ∧
      ∀ {κ₀ κ' lam : ℝ}, 0 < lam → Real.log 2 ≤ 2 * κ' → κ' < κ₀ →
        κ' * (2 + Real.log N / Real.log (z + 1)) / Real.log 2 *
          energyScale (B.strength κ₀) κ₀ κ' ≤ lam → ∀ (v : V) (t : ℝ),
        ‖flow (lam • ∑ u, (c u : ℝ) • Q u + (∑ i, h i + ∑ j, W j)) t (Q v) - Q v‖ ≤
          2 * ‖Q v‖ * (energyScale (B.strength κ₀) κ₀ κ' / lam * Real.exp (κ₀ - κ') +
            10 * |t| * B.strength κ₀ *
              (Real.exp (-κ') * (N : ℝ) ^ (-(κ' / Real.log (z + 1))))) := by
  obtain ⟨c, hc, h1⟩ :=
    (hQ.isGaussFamily hτ hsa hint).exists_linear_protection_of_degree_le hm1 hm
      (supportGraph (Sum.elim K.vertexSupport T)) hz
      (fun x ↦ (B.degree_supportGraph_le x).trans hB) hN
  refine ⟨c, hc, fun {κ₀ κ' lam} hl hκ' hκ hlam v t ↦ ?_⟩
  have h2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h3 := h1 (star_gather_sumElim (T := T) hs hW)
    (by rintro (i | j); exacts [hh i, hWT j]) (isConnectedIn_support _) hl hκ' hκ
    (B.strength_nonneg κ₀) (B.siteStrength_le (by linarith)) hlam v t
  simpa only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] using h3

end GaugeSystem.KogutSusskind

end LGT
