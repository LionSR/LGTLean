/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ProductFormula.LocalChargeOrder
import LGTLean.Reduction.Digital.UntruncatedLocalObservable
import LGTLean.Reduction.Digital.UntruncatedOrder

/-!
# Product formulas of any order for local observables in lattice gauge theory without a cutoff

Let `H = ∑_e F_e(l_e) + ∑_v F_v(n_v) + ∑_p (β_p tr W(p) + h.c.) + ∑_h (t_h ψ†_x W(h) ψ_y + h.c.)` be
the Hamiltonian of a lattice gauge theory with fermions on a finite lattice, with all values of the
flux and any gauge group, as in `LGTLean/Reduction/Digital/UntruncatedOrder.lean`. Let `𝒮` be a
product formula of any order `p ≥ 1` over the evolutions of `k` parts of the Hamiltonian, and let
`O` be a bounded observable that commutes with the terms outside `S₀` and with the energies that
they change, for example a function of the flux of a link, a Wilson loop or a meson.

If a ball of radius `r` in the graph of the terms around `S₀` has at most `C (1 + r)^d` elements,
and the state satisfies `‖|F_i'(q_i)|^p x‖ ≤ m^p ‖x‖` for the links and vertices `i` on the terms at
distance at most `ℓ` from `S₀`, the expectation values of `O` after `N` steps and after the exact
evolution differ by at most
(`LGT.GaugeSystem.IsUnitary.norm_inner_formula_pow_sub_untruncated_le`)

`2 ‖O‖ c₀ |S₀| ‖x‖²` times
`γ^{p+1}/(p+1) |T|^{p+1}/N^p 2 e p! (2 s (2 χ + 3 (m + 4 p (1 + γ χ |T|) σ)))^p (s q + 1)^p V_μ(ρ/μ)
+ (1 + γ) |T| e^{ρ - μ ℓ / 2} V_{μ/2}(0)`

with `ρ = 2 e^μ s χ (1 + k γ) |T|` and `V_μ(u) = C d! (2 + u)^d / (1 - e^{-μ})^{d+1}`. The first
term is the error of order `p`, polynomial in `|T|` of degree `2 p + 1 + d`. The second one
decreases exponentially in `ℓ` for `ℓ > 2 ρ / μ`: the state may have electric fields of any size
outside the light cone. No constant depends on the size of the lattice.
`LGT.GaugeSystem.IsUnitary.norm_inner_suzuki_pow_sub_untruncated_le` is the case of Suzuki's
formulas of order `2 j + 2`.

*Hypothesis (paths).* Closed paths and hopping paths use no link twice, and hopping paths
join different vertices, as in `LGTLean/Reduction/Digital/TruncatedSimulation.lean`.

*Sources.* Childs, Su, Tran, Wiebe and Zhu, arXiv:1912.08854, `theory.tex`,
`thm:trotter_error_comm_scaling`, and `app.tex`, `prop:pf-local-obs`, for bounded operators. Tong,
Albert, McClean, Preskill and Su, arXiv:2110.06942, `main_quantum.tex`, line 486, ask for bounds for
local observables that respect locality. The bounds without a cutoff are in neither.
-/

open Matrix ManyBody ProductFormula
open scoped lp InnerProductSpace Nat

noncomputable section

namespace LGT

namespace GaugeSystem

/-- The number of terms that meet a given term, for at most `q` terms at every link and vertex and
at most `s` links and vertices in every term. -/
theorem card_not_disjoint_termSites_le {V E : Type*} [DecidableEq V] [DecidableEq E]
    {Λ : Lattice V E} {P H : Type*} [Fintype P] [Fintype H] (plaq : P → Σ x : V, Λ.Path x x)
    (hop : H → Σ x y : V, Λ.Path x y) {s : ℕ} (hs : ∀ a, (termSites plaq hop a).card ≤ s) {q : ℕ}
    (hq : ∀ i, ({a | i ∈ termSites plaq hop a} : Finset (P ⊕ H)).card ≤ q) (a' : P ⊕ H) :
    ({a | ¬Disjoint (termSites plaq hop a) (termSites plaq hop a')} : Finset (P ⊕ H)).card ≤
      s * q := by
  classical
  refine (Finset.card_le_card (t := (termSites plaq hop a').biUnion fun i ↦
    ({a | i ∈ termSites plaq hop a} : Finset (P ⊕ H))) fun a ha ↦ ?_).trans
      ((Finset.card_biUnion_le_card_mul _ _ q fun i _ ↦ hq i).trans
        (Nat.mul_le_mul_right q (hs a')))
  obtain ⟨i, h1, h2⟩ := Finset.not_disjoint_iff.1 (Finset.mem_filter.1 ha).2
  exact Finset.mem_biUnion.2 ⟨i, h2, by simpa using h1⟩

/-- The number of loops and links at every link and vertex, for hopping terms along the links. -/
theorem card_filter_mem_termSites_linkPath_le {V E : Type*} [DecidableEq V] [DecidableEq E]
    [Fintype E] {Λ : Lattice V E} {P : Type*} [Fintype P] (plaq : P → Σ x : V, Λ.Path x x) {q : ℕ}
    (hqE : ∀ e, ({p | e ∈ (plaq p).2.linkList} : Finset P).card + 1 ≤ q)
    (hqV : ∀ v, ({e | Λ.src e = v ∨ Λ.dst e = v} : Finset E).card ≤ q) (i : E ⊕ V) :
    ({a | i ∈ termSites plaq Λ.linkPath a} : Finset (P ⊕ E)).card ≤ q := by
  have h1 := sum_fluxTermBound_linkPath_le (n := Unit) plaq (fun _ ↦ 1 / 2) (fun _ ↦ 1) (χ := q)
    (fun e ↦ ?_) (fun v ↦ ?_) i
  · have h2 : ∀ a : P ⊕ E, fluxTermBound Unit (fun _ : P ↦ (1 / 2 : ℂ)) (fun _ : E ↦ (1 : ℂ)) a
        = 1 := fun a ↦ by rcases a with p | e <;> simp [fluxTermBound]
    simp only [h2, Finset.sum_const, nsmul_eq_mul, mul_one] at h1
    exact_mod_cast h1
  · have h3 : ((({p | e ∈ (plaq p).2.linkList} : Finset P).card : ℝ)) + 1 ≤ q := by
      exact_mod_cast hqE e
    refine le_trans (le_of_eq ?_) h3
    simp [mul_comm]
  · have h3 : (({e | Λ.src e = v ∨ Λ.dst e = v} : Finset E).card : ℝ) ≤ q := by
      exact_mod_cast hqV v
    simpa using h3

namespace IsUnitary

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {V E : Type*}
  {Λ : Lattice V E} {D : G →* Matrix n n ℂ} {AL : E → Type*} {AM : V → Type*}
  [∀ e, Ring (AL e)] [∀ e, Algebra ℂ (AL e)] [∀ v, Ring (AM v)] [∀ v, Algebra ℂ (AM v)]
  {κ M : Type*} [AddCommGroup M] [Module ℂ M] {b : Module.Basis κ ℂ M}
  {S : GaugeSystem Λ D AL AM (Module.End ℂ M)} {τ : ∀ v, AM v}
  [LinearOrder V] [Fintype V] [DecidableEq E] [Fintype E] {P H : Type*} [Fintype P] [Fintype H]
  (h : S.IsUnitary τ b) {qE : E → κ → ℤ}
  (hqE : ∀ c : ℤ, S.IsFluxHeight b fun e k ↦ (qE e k - c).natAbs) {qV : V → κ → ℤ}
  (hqV : ∀ c : ℤ, S.IsSiteHeight τ b fun v k ↦ (qV v k - c).natAbs)
  (plaq : P → Σ x : V, Λ.Path x x) (β : P → ℂ) (hop : H → Σ x y : V, Λ.Path x y) (t : H → ℂ)
  (hplaq : ∀ p, (plaq p).2.linkList.Nodup) (hhop : ∀ p, (hop p).2.2.linkList.Nodup)
  (hne : ∀ p, (hop p).1 ≠ (hop p).2.1) {D₀ : E ⊕ V → Module.End ℂ M} {F : E ⊕ V → ℤ → ℝ}
  (hD : ∀ i k, D₀ i (b k) = (F i (Sum.elim qE qV i k) : ℂ) • b k)
  {σ : ℝ} (hσ : ∀ i l, |halfSecondDiff (F i) l| ≤ σ) (hσ0 : 0 ≤ σ)
  {χ : ℝ} (hχ0 : 0 ≤ χ) (hχ : ∀ i, ∑ a with i ∈ termSites plaq hop a, fluxTermBound n β t a ≤ χ)
  {s : ℕ} (hs : ∀ a, (termSites plaq hop a).card ≤ s)
  {q : ℕ} (hq : ∀ i, ({a | i ∈ termSites plaq hop a} : Finset (P ⊕ H)).card ≤ q)
  {c₀ : ℝ} (hc0 : 0 ≤ c₀) (hc₀ : ∀ a, fluxTermBound n β t a ≤ c₀)
  {K : Type*} [Fintype K] [DecidableEq K] (grpD : E ⊕ V → K) (grp : P ⊕ H → K)
  {W : K → UnitaryFlow ℓ²(κ, ℂ)}
  (hW : ∀ κ, IsGeneratedBy b (W κ) (∑ i with grpD i = κ, D₀ i +
    ∑ a with grp a = κ, fluxTerms S τ plaq β hop t a))
  {U : UnitaryFlow ℓ²(κ, ℂ)}
  (hU : IsGeneratedBy b U (∑ i, D₀ i + ∑ a, fluxTerms S τ plaq β hop t a))
  {S₀ : Finset (P ⊕ H)} {O : ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ)}
  (hO : ∀ a ∉ S₀, O ∈ Subalgebra.centralizer ℂ
    (influenceSet b (fluxTerms S τ plaq β hop t) (fun i k ↦ F i (Sum.elim qE qV i k))
      (fun i ↦ Finset.univ.filter fun a ↦ i ∈ termSites plaq hop a) a))
  {μ : ℝ} (hμ : 0 < μ) {C : ℝ} {d : ℕ}
  (hball : ∀ a ∈ S₀, ∀ R : ℕ,
    ((graphBall (termGraph plaq hop) a R).card : ℝ) ≤ C * (1 + R) ^ d)
include h hqE hqV hplaq hhop hne hD hσ hσ0 hχ0 hχ hs hq hc0 hc₀ hW hU hO hμ hball

/-- **The error of a product formula of any order in a local observable of lattice gauge theory
without a cutoff.** Let `𝒮` be a product formula of order `p ≥ 1` over any grouping of the electric
and mass energies and of the loop and hopping terms into `k` parts, with
`∑_{j : k_j = k} |a_j| ≤ γ` for every part, `γ ≥ 1`. Let the terms at every link and vertex be at
most `q` and have total norm at most `χ`, let every term have norm at most `c₀` and act on at most
`s` links and vertices, and let `σ` bound half the second differences of the energies.

Let the bounded observable `O` commute with the terms outside `S₀` and with the energies that they
change, let the balls of radius `r` around the terms of `S₀` have at most `C (1 + r)^d` elements,
and let `‖|F_i'(q_i)|^p x‖ ≤ m^p ‖x‖` for the links and vertices `i` on the terms at distance at
most `ℓ` from `S₀`. With `ρ = 2 e^μ s χ (1 + k γ) |T|` and
`V_μ(u) = C d! (2 + u)^d / (1 - e^{-μ})^{d+1}` the expectation values of `O` after `N` steps and
after the exact evolution differ by at most `2 ‖O‖ c₀ |S₀| ‖x‖²` times
`γ^{p+1}/(p+1) |T|^{p+1}/N^p 2 e p! (2 s (2 χ + 3 (m + 4 p (1 + γ χ |T|) σ)))^p (s q + 1)^p V_μ(ρ/μ)
+ (1 + γ) |T| e^{ρ - μ ℓ / 2} V_{μ/2}(0)`. -/
theorem norm_inner_formula_pow_sub_untruncated_le {l : List (ℝ × K)} {γ : ℝ} (hγ : 1 ≤ γ)
    (hl : ∀ k, weight l k ≤ γ) {p : ℕ} (hp : 1 ≤ p)
    (hS : ∀ A : K → ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ), IsOrder (productFormula A l) (∑ k, A k) p) (T : ℝ)
    {N : ℕ} (hN : 0 < N) {x : ℓ²(κ, ℂ)} {m : ℝ} (hm : 0 ≤ m) (ℓ : ℕ)
    (hx : ∀ i, (∃ a, i ∈ termSites plaq hop a ∧ ∃ a₀ ∈ S₀,
        (termGraph plaq hop).edist a₀ a ≤ ℓ) →
      MulNormLE (fun k ↦ |centralDiff (F i) (Sum.elim qE qV i k)| ^ p) (m ^ p * ‖x‖) x) :
    ‖⟪(UnitaryFlow.formula W l (T / N) ^ N) x, O ((UnitaryFlow.formula W l (T / N) ^ N) x)⟫_ℂ -
      ⟪U T x, O (U T x)⟫_ℂ‖ ≤
      2 * ‖O‖ * c₀ * S₀.card * (γ ^ (p + 1) / (p + 1) * (|T| ^ (p + 1) / N ^ p) *
        (2 * Real.exp 1 * p ! * (2 * s * (2 * χ + 3 * (m + 4 * p * (1 + γ * χ * |T|) * σ))) ^ p *
          ((s * q + 1) ^ p * coneVolume C μ d
            (2 * (Real.exp μ * (s * χ)) * ((1 + Fintype.card K * γ) * |T|) / μ))) +
        (1 + γ) * |T| * (Real.exp (2 * (Real.exp μ * (s * χ)) *
          ((1 + Fintype.card K * γ) * |T|) - μ * ℓ / 2) * coneVolume C (μ / 2) d 0)) *
            ‖x‖ ^ 2 := by
  classical
  have hc := h.chargeTerms (hqE 0) hqE hqV plaq β hop t hplaq hhop hne hD
  have hq' := integerCharges (τ := τ) hqE hqV plaq β hop t hplaq hhop hne F
  refine ((hq'.chargeSteps hσ).norm_inner_formula_pow_sub_le_volume hc.nonneg hc.bounded hc.symm
    hc.commute hc.notMem_energy grpD grp hD hW hU (g := s * χ)
    (fun a ↦ sum_not_disjoint_le plaq hop hc.nonneg hχ hχ0 hs a) hχ0 hχ
    (Γ := termGraph plaq hop) (fun a a' ha ↦ ?_)
    (card_not_disjoint_termSites_le plaq hop hs hq) (by positivity) hc₀ hc0 (L := s)
    (fun a ↦ by simpa using hs a) hO hμ (hasBallGrowth_of_graphBall hball) hγ hl hp hS T hN hm
    (fun _ ↦ le_rfl) hσ0 ℓ (fun i hi ↦ hx i ?_)).trans_eq ?_
  · by_cases haa : a' = a
    · exact .inl haa
    · exact .inr ⟨fun h1 ↦ haa h1.symm, .inl ha⟩
  · obtain ⟨a, ha, hi⟩ := hi
    exact ⟨a, by simpa using ha, hi⟩
  · push_cast
    ring_nf

/-- **The error of Suzuki's formulas in a local observable of lattice gauge theory without a
cutoff**: the bound of `LGT.GaugeSystem.IsUnitary.norm_inner_formula_pow_sub_untruncated_le` for the
formula of order `2 j + 2` over any number of parts in any order, for which `γ = (7/3)^j`. -/
theorem norm_inner_suzuki_pow_sub_untruncated_le {order : List K}
    (horder : order.Perm Finset.univ.toList) (j : ℕ) (T : ℝ) {N : ℕ} (hN : 0 < N) {x : ℓ²(κ, ℂ)}
    {m : ℝ} (hm : 0 ≤ m) (ℓ : ℕ)
    (hx : ∀ i, (∃ a, i ∈ termSites plaq hop a ∧ ∃ a₀ ∈ S₀,
        (termGraph plaq hop).edist a₀ a ≤ ℓ) →
      MulNormLE (fun k ↦ |centralDiff (F i) (Sum.elim qE qV i k)| ^ (2 * j + 2))
        (m ^ (2 * j + 2) * ‖x‖) x) :
    ‖⟪(UnitaryFlow.formula W (suzukiList order j) (T / N) ^ N) x,
        O ((UnitaryFlow.formula W (suzukiList order j) (T / N) ^ N) x)⟫_ℂ -
      ⟪U T x, O (U T x)⟫_ℂ‖ ≤
      2 * ‖O‖ * c₀ * S₀.card * (((7 / 3) ^ j) ^ (2 * j + 3) / (2 * j + 3) *
        (|T| ^ (2 * j + 3) / N ^ (2 * j + 2)) *
        (2 * Real.exp 1 * (2 * j + 2)! * (2 * s * (2 * χ + 3 * (m +
          8 * (j + 1) * (1 + (7 / 3) ^ j * χ * |T|) * σ))) ^ (2 * j + 2) *
          ((s * q + 1) ^ (2 * j + 2) * coneVolume C μ d
            (2 * (Real.exp μ * (s * χ)) * ((1 + Fintype.card K * (7 / 3) ^ j) * |T|) / μ))) +
        (1 + (7 / 3) ^ j) * |T| * (Real.exp (2 * (Real.exp μ * (s * χ)) *
          ((1 + Fintype.card K * (7 / 3) ^ j) * |T|) - μ * ℓ / 2) *
            coneVolume C (μ / 2) d 0)) * ‖x‖ ^ 2 := by
  have hcount : ∀ k, order.count k = 1 := fun k ↦ by
    rw [horder.count_eq, List.count_eq_one_of_mem (Finset.nodup_toList _)
      (Finset.mem_toList.mpr (Finset.mem_univ k))]
  have key := h.norm_inner_formula_pow_sub_untruncated_le hqE hqV plaq β hop t hplaq hhop hne hD hσ
    hσ0 hχ0 hχ hs hq hc0 hc₀ grpD grp hW hU hO hμ hball (γ := (7 / 3) ^ j)
    (one_le_pow₀ (by norm_num))
    (fun i ↦ by simpa [hcount i] using weight_suzukiList_le order j i) (p := 2 * j + 2) (by omega)
    (fun A ↦ by simpa only [gen_eq_sum A horder] using isOrder_suzukiList A order j) T hN hm ℓ hx
  have e1 : ((2 * j + 2 : ℕ) : ℝ) + 1 = 2 * j + 3 := by push_cast; ring
  have e2 : 4 * ((2 * j + 2 : ℕ) : ℝ) = 8 * (j + 1) := by push_cast; ring
  rw [e1, e2] at key
  exact key

end IsUnitary

end GaugeSystem

end LGT

end
