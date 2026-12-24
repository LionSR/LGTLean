/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ProductFormula.LocalChargeSteps
import LGTLean.Reduction.Digital.UntruncatedTrotter

/-!
# Trotter errors of local observables in lattice gauge theory without a cutoff

Let `H = D + ∑_p (β_p tr W(p) + h.c.) + ∑_h (t_h ψ†_x W(h) ψ_y + h.c.)` be the Hamiltonian of a
lattice gauge theory with fermions on a finite lattice, with all values of the flux, as in
`LGTLean/Reduction/Digital/UntruncatedTrotter.lean`. The error of a product formula over `D` and the
other terms in the norm grows with the number of links. For the expectation value of a bounded
observable `O` it does not: only the moments of the electric field on the links in the light cone of
`O` enter.

Let `S₀` be the terms that do not commute with `O` or change an energy that `O` changes, let `d` be
the distance of two terms, with terms at distance one if they have a common link or vertex, and let
the terms at every link and vertex have total norm at most `χ₀` and act on at most `s` links and
vertices each. For `μ ≥ 0` and `v = 2 e^μ s χ₀` the weight of the link or vertex `i` at time `T` is

`λ_i(T) = ∑_{a at i} c_a min (1, e^{v |T|} ∑_{a₀ ∈ S₀} e^{-μ d(a, a₀)})`.

For a state `x` in the domain of `D` the expectation values of `O` after `N` steps and after the
exact evolution differ by at most

* `‖O‖ ‖x‖ ∑_i λ_i(T) (‖F_i'(q_i) x‖ + σ_i (1 + 2 χ_i |T|) ‖x‖) T² / N` for the first-order formula
  (`LGT.GaugeSystem.IsUnitary.norm_inner_lieStep_iterate_sub_le`),
* `2 ‖O‖ ‖x‖ ∑_i λ_i(2T) m_i |T|³ / N²` for the symmetric formula, with `m_i` a combination of the
  first and second moments of `F_i'(q_i)`
  (`LGT.GaugeSystem.IsUnitary.norm_inner_strangStep_iterate_sub_le`).

If the moments are at most `m` and a ball of radius `r` in the graph of the terms has at most
`C (1 + r)^d` elements, the sums are at most a constant times
`|S₀| m C (2 + v |T| / μ)^d`, whatever the size of the lattice
(`LGT.GaugeSystem.IsUnitary.norm_inner_lieStep_iterate_sub_le_volume`,
`LGT.GaugeSystem.IsUnitary.norm_inner_strangStep_iterate_sub_le_volume`).

Examples of `O` are bounded functions of the flux of a link or of the occupation of a vertex, with
`S₀` the terms on it (`LGT.GaugeSystem.IsUnitary.charge_mem_centralizer`), and loops and hopping
terms, with `S₀` the terms that meet them (`LGT.GaugeSystem.IsUnitary.fluxTerms_mem_centralizer`).

**Scope restriction (paths):** closed paths and hopping paths use no link twice, and hopping paths
join different vertices, as in `LGTLean/Reduction/Digital/TruncatedSimulation.lean`.

*Sources.* Tong, Albert, McClean, Preskill and Su, arXiv:2110.06942, `main_quantum.tex`, line 486,
ask for bounds for local observables that respect locality. Childs, Su, Tran, Wiebe and Zhu,
arXiv:1912.08854, `local-observable.tex`, treat bounded Hamiltonians.
-/

open Matrix ManyBody ManyBody.UnitaryFlow
open scoped lp InnerProductSpace

noncomputable section

namespace LGT

namespace GaugeSystem

/-- **The graph of the loop and hopping terms**: two terms are neighbours if they have a common link
or vertex. -/
def termGraph {V E : Type*} [DecidableEq V] [DecidableEq E] {Λ : Lattice V E} {P H : Type*}
    (plaq : P → Σ x : V, Λ.Path x x) (hop : H → Σ x y : V, Λ.Path x y) : SimpleGraph (P ⊕ H) :=
  SimpleGraph.fromRel fun a a' ↦ ¬Disjoint (termSites plaq hop a) (termSites plaq hop a')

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

section Observables

include h hqE hqV hplaq hhop hne hD

omit [Fintype E] in
/-- **Loops and hopping terms as observables**: a term commutes with the terms without a common link
or vertex, and with the energies that these terms change. -/
theorem fluxTerms_mem_centralizer {a a' : P ⊕ H}
    (haa : Disjoint (termSites plaq hop a) (termSites plaq hop a')) :
    extendL2 b (fluxTerms S τ plaq β hop t a') ∈ Subalgebra.centralizer ℂ
      (influenceSet b (fluxTerms S τ plaq β hop t) (fun i k ↦ F i (Sum.elim qE qV i k))
        (fun i ↦ Finset.univ.filter fun a ↦ i ∈ termSites plaq hop a) a) :=
  have hc := h.chargeTerms (hqE 0) hqE hqV plaq β hop t hplaq hhop hne hD
  hc.extendL2_mem_centralizer_influenceSet (not_not.2 haa)

omit [Fintype E] in
/-- **Functions of a flux or an occupation as observables**: a bounded function of the flux of a
link, or of the occupation of a vertex, commutes with the terms that are not on it, and with the
energies that they change. -/
theorem charge_mem_centralizer {i : E ⊕ V} {w : ℤ → ℝ} {C : ℝ} (hC : 0 ≤ C) (hw : ∀ l, |w l| ≤ C)
    {a : P ⊕ H} (ha : i ∉ termSites plaq hop a) :
    extendL2 b (diagonalEnd b fun k ↦ (w (Sum.elim qE qV i k) : ℂ)) ∈ Subalgebra.centralizer ℂ
      (influenceSet b (fluxTerms S τ plaq β hop t) (fun i k ↦ F i (Sum.elim qE qV i k))
        (fun i ↦ Finset.univ.filter fun a ↦ i ∈ termSites plaq hop a) a) := by
  have hc := h.chargeTerms (hqE 0) hqE hqV plaq β hop t hplaq hhop hne hD
  exact diagonalEnd_mem_centralizer_influenceSet hC (fun k ↦ hw _) (hc.bounded a) fun k j hj ↦ by
    rw [(integerCharges (τ := τ) hqE hqV plaq β hop t hplaq hhop hne F).charge_eq i a
      (by simpa using ha) k j hj]

end Observables

variable {σ : E ⊕ V → ℝ} (hσ : ∀ i l, |halfSecondDiff (F i) l| ≤ σ i)
  (hE : ∀ e, BddBelow (Set.range (F (.inl e)))) {B : ℤ} (hV : ∀ v k, |qV v k| ≤ B)
  {χ : E ⊕ V → ℝ} (hχ : ∀ i, ∑ a with i ∈ termSites plaq hop a, fluxTermBound n β t a ≤ χ i)
  {U W : UnitaryFlow ℓ²(κ, ℂ)}
  (hU : IsGeneratedBy b U (∑ i, D₀ i + ∑ a, fluxTerms S τ plaq β hop t a))
  (hW : IsGeneratedBy b W (∑ a, fluxTerms S τ plaq β hop t a))
  {s : ℕ} (hs : ∀ a, (termSites plaq hop a).card ≤ s) {χ₀ : ℝ} (hχ₀ : ∀ i, χ i ≤ χ₀)
  (hχ0 : 0 ≤ χ₀) {S₀ : Finset (P ⊕ H)} {O : ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ)}
  (hO : ∀ a ∉ S₀, O ∈ Subalgebra.centralizer ℂ
    (influenceSet b (fluxTerms S τ plaq β hop t) (fun i k ↦ F i (Sum.elim qE qV i k))
      (fun i ↦ Finset.univ.filter fun a ↦ i ∈ termSites plaq hop a) a))

include h hqE hqV hplaq hhop hne hD hσ hE hV hχ hU hW hs hχ₀ hχ0 hO

section Moments

variable {μ : ℝ} (hμ : 0 ≤ μ)
include hμ

/-- **The first-order Trotter error of a local observable in lattice gauge theory without a
cutoff.** In the notation of `LGT.GaugeSystem.IsUnitary.norm_lieStep_iterate_sub_le`, let the
observable `O` commute with the terms outside `S₀` and with the energies that they change. For every
state `x` in the domain of the energies the expectation values of `O` after `N` steps and after the
exact evolution differ by at most
`‖O‖ ‖x‖ ∑_i λ_i (‖F_i'(q_i) x‖ + σ_i (1 + 2 χ_i |T|) ‖x‖) T² / N`, with `λ_i` the weight of the
link or vertex `i` in the light cone of `S₀`. -/
theorem norm_inner_lieStep_iterate_sub_le
    (x : (diagonalFlow fun k ↦ ∑ i, F i (Sum.elim qE qV i k)).generatorGraph) (T : ℝ) {N : ℕ}
    (hN : 0 < N) :
    ‖⟪(fun y ↦ diagonalFlow (fun k ↦ ∑ i, F i (Sum.elim qE qV i k)) (T / N)
          (W (T / N) y))^[N] x.val.1,
        O ((fun y ↦ diagonalFlow (fun k ↦ ∑ i, F i (Sum.elim qE qV i k)) (T / N)
          (W (T / N) y))^[N] x.val.1)⟫_ℂ - ⟪U T x.val.1, O (U T x.val.1)⟫_ℂ‖ ≤
      2 * ‖O‖ * ‖x.val.1‖ * (∑ i, coneWeight (fluxTermBound n β t)
          (fun i ↦ Finset.univ.filter fun a ↦ i ∈ termSites plaq hop a)
          (distWeight (termGraph plaq hop) μ S₀) (2 * (Real.exp μ * (s * χ₀)) * |T|) i *
        ChargeSteps.lieMoment b _ (fun i k ↦ centralDiff (F i) (Sum.elim qE qV i k)) σ χ x T i) *
          (|T| ^ 2 / N) := by
  have hc := h.chargeTerms (hqE 0) hqE hqV plaq β hop t hplaq hhop hne hD
  exact hc.norm_inner_lieStep_iterate_sub_le
    (integerCharges (τ := τ) hqE hqV plaq β hop t hplaq hhop hne F) hσ
    (by rintro (e | v); exacts [.inl (hE e), .inr ⟨B, hV v⟩]) hU hW hχ
    (sum_not_disjoint_le plaq hop hc.nonneg (fun i ↦ (hχ i).trans (hχ₀ i)) hχ0 hs)
    (by positivity) hμ hO x T hN

/-- **The second-order Trotter error of a local observable in lattice gauge theory without a
cutoff.** In the notation of `LGT.GaugeSystem.IsUnitary.norm_inner_lieStep_iterate_sub_le`, let the
sum of the `σ_i` over the links and vertices of a term be at most `σ₀`. For the symmetric formula
the expectation values differ by at most `2 ‖O‖ ‖x‖ ∑_i λ_i m_i |T|³ / N²`, with the weights at time
`2 |T|` and `m_i` the `ManyBody.ChargeSteps.strangMoment` for `L = s` and `g = 2 e^μ s χ₀`. -/
theorem norm_inner_strangStep_iterate_sub_le {σ₀ : ℝ}
    (hσ₀ : ∀ a, ∑ i ∈ termSites plaq hop a, σ i ≤ σ₀) (hσ0 : 0 ≤ σ₀)
    (x : (diagonalFlow fun k ↦ ∑ i, F i (Sum.elim qE qV i k)).generatorGraph) (T : ℝ) {N : ℕ}
    (hN : 0 < N) :
    ‖⟪(fun y ↦ diagonalFlow (fun k ↦ ∑ i, F i (Sum.elim qE qV i k)) (T / N / 2) (W (T / N)
          (diagonalFlow (fun k ↦ ∑ i, F i (Sum.elim qE qV i k)) (T / N / 2) y)))^[N] x.val.1,
        O ((fun y ↦ diagonalFlow (fun k ↦ ∑ i, F i (Sum.elim qE qV i k)) (T / N / 2) (W (T / N)
          (diagonalFlow (fun k ↦ ∑ i, F i (Sum.elim qE qV i k)) (T / N / 2) y)))^[N] x.val.1)⟫_ℂ -
      ⟪U T x.val.1, O (U T x.val.1)⟫_ℂ‖ ≤
      2 * ‖O‖ * ‖x.val.1‖ * (∑ i, coneWeight (fluxTermBound n β t)
          (fun i ↦ Finset.univ.filter fun a ↦ i ∈ termSites plaq hop a)
          (distWeight (termGraph plaq hop) μ S₀) (2 * (Real.exp μ * (s * χ₀)) * (2 * |T|)) i *
        ChargeSteps.strangMoment b _ (fun i k ↦ centralDiff (F i) (Sum.elim qE qV i k)) σ χ s σ₀
          (2 * (Real.exp μ * (s * χ₀))) x T i) * (|T| ^ 3 / N ^ 2) := by
  classical
  have hc := h.chargeTerms (hqE 0) hqE hqV plaq β hop t hplaq hhop hne hD
  exact hc.norm_inner_strangStep_iterate_sub_le
    (integerCharges (τ := τ) hqE hqV plaq β hop t hplaq hhop hne F) hσ
    (by rintro (e | v); exacts [.inl (hE e), .inr ⟨B, hV v⟩]) hU hW hχ
    (sum_not_disjoint_le plaq hop hc.nonneg (fun i ↦ (hχ i).trans (hχ₀ i)) hχ0 hs)
    (by positivity) hμ hO (fun a ↦ by simpa using hs a) (fun a ↦ by simpa using hσ₀ a) hσ0 x T hN

end Moments

section Volume

variable {μ : ℝ} (hμ : 0 < μ) {C : ℝ} {d : ℕ}
  (hball : ∀ a ∈ S₀, ∀ R : ℕ,
    ((graphBall (termGraph plaq hop) a R).card : ℝ) ≤ C * (1 + R) ^ d)
  {c₀ : ℝ} (hc₀ : ∀ a, fluxTermBound n β t a ≤ c₀) {m : ℝ} (hm : 0 ≤ m)
include hμ hball hc₀ hm

/-- **The first-order error of a local observable does not depend on the size of the lattice.** If
the moments `(‖F_i'(q_i) x‖ + σ_i (1 + 2 χ_i |T|) ‖x‖) / 2` are at most `m`, the terms have norm at
most `c₀`, and the balls of radius `r` around the terms of `S₀` have at most `C (1 + r)^d` elements,
the expectation values differ by at most
`2 ‖O‖ ‖x‖ c₀ s m |S₀| C d! (1 - e^{-μ})^{-(d+1)} (2 + 2 e^μ s χ₀ |T| / μ)^d T² / N`. -/
theorem norm_inner_lieStep_iterate_sub_le_volume
    (x : (diagonalFlow fun k ↦ ∑ i, F i (Sum.elim qE qV i k)).generatorGraph) (T : ℝ)
    (hx : ∀ i, ChargeSteps.lieMoment b _ (fun i k ↦ centralDiff (F i) (Sum.elim qE qV i k)) σ χ
      x T i ≤ m) {N : ℕ} (hN : 0 < N) :
    ‖⟪(fun y ↦ diagonalFlow (fun k ↦ ∑ i, F i (Sum.elim qE qV i k)) (T / N)
          (W (T / N) y))^[N] x.val.1,
        O ((fun y ↦ diagonalFlow (fun k ↦ ∑ i, F i (Sum.elim qE qV i k)) (T / N)
          (W (T / N) y))^[N] x.val.1)⟫_ℂ - ⟪U T x.val.1, O (U T x.val.1)⟫_ℂ‖ ≤
      2 * ‖O‖ * ‖x.val.1‖ * (c₀ * (s * m) *
        (S₀.card * coneVolume C μ d (2 * (Real.exp μ * (s * χ₀)) * |T| / μ))) *
          (|T| ^ 2 / N) := by
  classical
  refine (h.norm_inner_lieStep_iterate_sub_le hqE hqV plaq β hop t hplaq hhop hne hD hσ hE hV hχ hU
    hW hs hχ₀ hχ0 hO hμ.le x T hN).trans ?_
  gcongr
  exact sum_coneWeight_distWeight_mul_le hμ (hasBallGrowth_of_graphBall hball) (by positivity) hx hm
    (h.chargeTerms (hqE 0) hqE hqV plaq β hop t hplaq hhop hne hD).nonneg hc₀
    fun a ↦ by simpa using hs a

/-- **The second-order error of a local observable does not depend on the size of the lattice**, in
the notation of `LGT.GaugeSystem.IsUnitary.norm_inner_strangStep_iterate_sub_le` and
`LGT.GaugeSystem.IsUnitary.norm_inner_lieStep_iterate_sub_le_volume`, for moments `m_i ≤ m`. -/
theorem norm_inner_strangStep_iterate_sub_le_volume {σ₀ : ℝ}
    (hσ₀ : ∀ a, ∑ i ∈ termSites plaq hop a, σ i ≤ σ₀) (hσ0 : 0 ≤ σ₀)
    (x : (diagonalFlow fun k ↦ ∑ i, F i (Sum.elim qE qV i k)).generatorGraph) (T : ℝ)
    (hx : ∀ i, ChargeSteps.strangMoment b _ (fun i k ↦ centralDiff (F i) (Sum.elim qE qV i k)) σ χ
      s σ₀ (2 * (Real.exp μ * (s * χ₀))) x T i ≤ m) {N : ℕ} (hN : 0 < N) :
    ‖⟪(fun y ↦ diagonalFlow (fun k ↦ ∑ i, F i (Sum.elim qE qV i k)) (T / N / 2) (W (T / N)
          (diagonalFlow (fun k ↦ ∑ i, F i (Sum.elim qE qV i k)) (T / N / 2) y)))^[N] x.val.1,
        O ((fun y ↦ diagonalFlow (fun k ↦ ∑ i, F i (Sum.elim qE qV i k)) (T / N / 2) (W (T / N)
          (diagonalFlow (fun k ↦ ∑ i, F i (Sum.elim qE qV i k)) (T / N / 2) y)))^[N] x.val.1)⟫_ℂ -
      ⟪U T x.val.1, O (U T x.val.1)⟫_ℂ‖ ≤
      2 * ‖O‖ * ‖x.val.1‖ * (c₀ * (s * m) *
        (S₀.card * coneVolume C μ d (2 * (Real.exp μ * (s * χ₀)) * (2 * |T|) / μ))) *
          (|T| ^ 3 / N ^ 2) := by
  classical
  refine (h.norm_inner_strangStep_iterate_sub_le hqE hqV plaq β hop t hplaq hhop hne hD hσ hE hV hχ
    hU hW hs hχ₀ hχ0 hO hμ.le hσ₀ hσ0 x T hN).trans ?_
  gcongr
  exact sum_coneWeight_distWeight_mul_le hμ (hasBallGrowth_of_graphBall hball) (by positivity) hx hm
    (h.chargeTerms (hqE 0) hqE hqV plaq β hop t hplaq hhop hne hD).nonneg hc₀
    fun a ↦ by simpa using hs a

end Volume

end IsUnitary

end GaugeSystem

end LGT

end
