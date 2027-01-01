/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.RegisterGap
import LGTLean.Reduction.StrongCouplingLattice
import LGTLean.States.GroundStatePEPS.GaugeTheory
import TNLean.PEPS.Approximation.RangePolynomialPEPSClosedConstant

/-!
# Ground states of lattice gauge theories are gauge-invariant PEPS of polynomial bond dimension

Consider an abelian lattice gauge theory in 2+1 dimensions on the square `{0, …, L - 1}²`, with a
finite set `B` of electric fluxes on every link and a Hamiltonian with Hermitian terms of norm at
most `J` on the links, the plaquettes and the vertices.

**Theorem** (`LGT.GroundStatePEPS.exists_isLinkPEPS_of_isGapped`,
`LGT.GroundStatePEPS.exists_isLinkPEPS_of_physical_gap`). Let the Hamiltonian have a unique ground
state `Ω` with a gap of at least `Δ > 0`, among all states, or among the physical states if the
physical ground state has the lowest energy of all states. Then there is a normalized projected
entangled pair state `Ψ` with

* bond dimension at most `C L^c`, where `C` and `c` depend on `|B|`, `J`, `Δ` and the number of
  terms at a link only,
* `‖Ψ - Ω‖ ≤ 2 / L`,
* Gauss' law, satisfied exactly at every vertex, with the static charges of `Ω`.

The coupling is arbitrary; the gap is the only hypothesis on the phase. At strong coupling the gap
is proved, and nothing is assumed.

**Theorem** (`LGT.GroundStatePEPS.exists_isLinkPEPS_strongCoupling`). Let the electric energy of a
link vanish without flux and be at least `Δ` with flux, and let the plaquette operators have the
coefficient `-c` with `48 e c < Δ`. Then for every `L` the ground state is unique, with a gap of at
least `Δ - 8 e c`, and is within `2 / L` of a gauge-invariant projected entangled pair state of bond
dimension at most `C L^κ`, with constants that do not depend on `L`.

Both follow from a theorem on variables of any kind at the vertices of the square and a local
constraint in place of Gauss' law (`LGT.GroundStatePEPS.exists_isGridPEPS_of_isGapped`). It is also
used for theories with fermions, in `LGTLean/States/GroundStatePEPS/Fermions.lean`.

The gauge-invariant projected entangled pair states with electric fluxes on the bonds were
introduced as a variational class in arXiv:1407.1025 and arXiv:1511.08426, where they are motivated
by the area law. The theorems say that this class contains approximations of the ground states with
polynomially many parameters.

**What the proof uses.** The input is the theorem of TNLean on gapped ground states of square
lattices, `TNLean.PEPS.Approximation.rangePolynomialPEPSApproximation_explicit`, the formalization
of Theorem 1.1 of the manuscript "Polynomial PEPS approximation of gapped square-grid ground states"
(OpenAI, September 24, 2026) for terms of a finite range. The library's own part is the passage from
links to vertices, the exact form of Gauss' law, the reduction to a gap among the physical states,
and the gap at strong coupling.

**What is not claimed.** The constants `C` and `c` are explicit in TNLean but large, and they grow
with `|B|` and `J`: with a truncated electric field the bound is not uniform in the truncation. A
polynomial bond dimension does not make the contraction of the network efficient. The boundary is
open and the lattice spacing fixed.
-/

open Finset Matrix ManyBody TNLean.PEPS TNLean.PEPS.Approximation
open scoped ComplexConjugate InnerProductSpace Matrix.Norms.L2Operator

noncomputable section

namespace LGT

namespace GroundStatePEPS

universe u v

variable {B G : Type*} [Fintype B] [DecidableEq B] [Nontrivial B] [AddCommGroup G]

omit [DecidableEq B] in
/-- The dimension of the space of a vertex, which carries `k` variables. -/
theorem two_le_card_vertex {k : ℕ} (hk : 0 < k) : 2 ≤ Fintype.card (Fin k → B) := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  exact Fintype.one_lt_card

attribute [local irreducible] rangePEPSBondPrefactor rangePEPSBondExponent

/-- **The ground state of a gapped local Hamiltonian of variables on a grid that obeys a local
constraint** is approximated by a projected entangled pair state of polynomial bond dimension that
obeys the constraint exactly. The variables have the values `B`, at most `k` of them sit at a
vertex, the terms of the Hamiltonian have the range `R` and the norm at most `J`, every variable
occurs in at most `n` of them, the gap is at least `Δ`, and the constraint needs `m` labels on the
edges. The constants depend on these numbers only. -/
theorem exists_isGridPEPS_of_isGapped (b₀ : B) {k R m : ℕ} (hk : 0 < k) (hR : 1 ≤ R) (hm : 0 < m)
    (n : ℕ) {J Δ : ℝ} (hJ0 : 0 ≤ J) (hΔ : 0 < Δ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ L : ℕ, 2 ≤ L → ∀ (I : Type v) [Fintype I] [DecidableEq I]
      (pos : I ↪ SquareLatticeVertex L L × Fin k) (K : Type u) [Fintype K] (S : K → Finset I)
      (Φ : Interaction (fun _ : I ↦ B) S), (∀ j, HasGridRange pos R (S j)) →
      (∀ i, (univ.filter fun j ↦ i ∈ S j).card ≤ n) → (∀ j, (Φ.term j).IsHermitian) →
      (∀ j, ‖Φ.term j‖ ≤ J) → ∀ (E₀ : ℝ) (Ω : EuclideanSpace ℂ (I → B)),
      ‖Ω‖ = 1 → IsGapped Φ.hamiltonian E₀ Δ →
      groundSpace Φ.hamiltonian E₀ = Submodule.span ℂ {Ω} → ∀ Q : (I → B) → Prop,
      IsLocalConstraint pos b₀ m Q → (∀ l, Ω l ≠ 0 → Q l) →
      ∃ Ψ : EuclideanSpace ℂ (I → B), ‖Ψ‖ = 1 ∧ ‖Ψ - Ω‖ ≤ 2 / L ∧ (∀ l, Ψ l ≠ 0 → Q l) ∧
        IsGridPEPS pos b₀ (C * (L : ℝ) ^ c) Ψ := by
  set q := Fintype.card (Fin k → B) with hq
  set J' : ℝ := ((k * n + k : ℕ) : ℝ) * (J + Δ) with hJ'
  have hc : 0 < rangePEPSBondPrefactor q R J' Δ * (m : ℝ) :=
    mul_pos (rangePEPSBondPrefactor_pos q R J' Δ) (Nat.cast_pos.mpr hm)
  refine ⟨rangePEPSBondPrefactor q R J' Δ * m, rangePEPSBondExponent q R J' Δ,
    hc,
    rangePEPSBondExponent_pos q R J' Δ, ?_⟩
  intro L hL I _ _ pos K _ S Φ hS hn hh hJ E₀ Ω hΩ hgap hspan Q hQ hs
  have h1 := rangePolynomialPEPSApproximation_explicit (two_le_card_vertex hk) hR
    (mul_pos (by exact_mod_cast (by omega : 0 < k * n + k)) (by positivity)) hΔ L hL _
    (isRangeSquareGroundState_of_card_le pos (Fintype.equivFin _).symm b₀ Φ hS hn hh hJ0 hJ hΔ hΩ
      hgap hspan)
  obtain ⟨Ψ, h2, h3, h4, h5⟩ := exists_isGridPEPS_of_constraint hQ hm hL _ hΩ hs h1
  exact ⟨Ψ, h2, h3, h4, by rwa [mul_right_comm] at h5⟩

/-- **The ground state of a gapped gauge theory in 2+1 dimensions is a gauge-invariant projected
entangled pair state of polynomial bond dimension.** -/
theorem exists_isLinkPEPS_of_isGapped (b₀ : B) {val : B → G} (hb : val b₀ = 0) (n : ℕ) {J Δ : ℝ}
    (hJ0 : 0 ≤ J) (hΔ : 0 < Δ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ L : ℕ, 2 ≤ L → ∀ (K : Type u) [Fintype K]
      (S : K → Finset (HypercubicOpenLink L 2))
      (Φ : Interaction (fun _ : HypercubicOpenLink L 2 ↦ B) S), (∀ j, IsAround (S j)) →
      (∀ e, (univ.filter fun j ↦ e ∈ S j).card ≤ n) → (∀ j, (Φ.term j).IsHermitian) →
      (∀ j, ‖Φ.term j‖ ≤ J) → ∀ (E₀ : ℝ) (Ω : EuclideanSpace ℂ (HypercubicOpenLink L 2 → B)),
      ‖Ω‖ = 1 → IsGapped Φ.hamiltonian E₀ Δ →
      groundSpace Φ.hamiltonian E₀ = Submodule.span ℂ {Ω} → ∀ s : (Fin 2 → Fin L) → G,
      (∀ l, Ω l ≠ 0 → ∀ v, (hypercubicOpen L 2).divergence (fun e ↦ val (l e)) v = s v) →
      ∃ Ψ : EuclideanSpace ℂ (HypercubicOpenLink L 2 → B), ‖Ψ‖ = 1 ∧ ‖Ψ - Ω‖ ≤ 2 / L ∧
        (∀ l, Ψ l ≠ 0 → ∀ v, (hypercubicOpen L 2).divergence (fun e ↦ val (l e)) v = s v) ∧
          IsLinkPEPS b₀ (C * (L : ℝ) ^ c) Ψ := by
  obtain ⟨C, c, hC, hc, h⟩ := exists_isGridPEPS_of_isGapped.{u, 0} b₀ (k := 2) (R := 2) two_pos
    one_le_two (m := Fintype.card B) Fintype.card_pos n hJ0 hΔ
  exact ⟨C, c, hC, hc, fun L hL K _ S Φ hS hn hh hJ E₀ Ω hΩ hgap hspan s hs ↦
    h L hL _ (linkPos L) K S Φ (fun j ↦ (hS j).hasGridRange) hn hh hJ E₀ Ω hΩ hgap hspan _
      (isLocalConstraint_gauss hb s) hs⟩

/-- **A gap among the physical states is enough.** -/
theorem exists_isLinkPEPS_of_physical_gap (b₀ : B) {val : B → G} (hb : val b₀ = 0) (n : ℕ)
    {J Δ : ℝ} (hJ0 : 0 ≤ J) (hΔ : 0 < Δ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ L : ℕ, 2 ≤ L → ∀ (K : Type u) [Fintype K]
      (S : K → Finset (HypercubicOpenLink L 2))
      (Φ : Interaction (fun _ : HypercubicOpenLink L 2 ↦ B) S), (∀ j, IsAround (S j)) →
      (∀ e, (univ.filter fun j ↦ e ∈ S j).card ≤ n) → (∀ j, (Φ.term j).IsHermitian) →
      (∀ j, ‖Φ.term j‖ ≤ J) →
      (∀ l l', Φ.hamiltonian l l' ≠ 0 → (hypercubicOpen L 2).divergence (fun e ↦ val (l e)) =
        (hypercubicOpen L 2).divergence fun e ↦ val (l' e)) → ∀ E₀ : ℝ,
      (∀ u : EuclideanSpace ℂ (HypercubicOpenLink L 2 → B),
        E₀ * ‖u‖ ^ 2 ≤ (⟪u, toEuclideanLin Φ.hamiltonian u⟫_ℂ).re) →
      ∀ (s : (Fin 2 → Fin L) → G) (Ω : EuclideanSpace ℂ (HypercubicOpenLink L 2 → B)), ‖Ω‖ = 1 →
      (∀ l, Ω l ≠ 0 → (hypercubicOpen L 2).divergence (fun e ↦ val (l e)) = s) →
      toEuclideanLin Φ.hamiltonian Ω = (E₀ : ℂ) • Ω →
      (∀ u : EuclideanSpace ℂ (HypercubicOpenLink L 2 → B),
        (∀ l, u l ≠ 0 → (hypercubicOpen L 2).divergence (fun e ↦ val (l e)) = s) →
          ⟪Ω, u⟫_ℂ = 0 →
            (E₀ + Δ) * ‖u‖ ^ 2 ≤ (⟪u, toEuclideanLin Φ.hamiltonian u⟫_ℂ).re) →
      ∃ Ψ : EuclideanSpace ℂ (HypercubicOpenLink L 2 → B), ‖Ψ‖ = 1 ∧ ‖Ψ - Ω‖ ≤ 2 / L ∧
        (∀ l, Ψ l ≠ 0 → (hypercubicOpen L 2).divergence (fun e ↦ val (l e)) = s) ∧
          IsLinkPEPS b₀ (C * (L : ℝ) ^ c) Ψ := by
  classical
  obtain ⟨C, c, hC, hc, h⟩ := exists_isLinkPEPS_of_isGapped.{u} b₀ hb (n + 2) (add_nonneg hJ0 hΔ.le)
    hΔ
  refine ⟨C, c, hC, hc, fun L hL K _ S Φ hS hn hh hJ hG E₀ hE s Ω hΩ hs hΩE hgap ↦ ?_⟩
  obtain ⟨h1, h2⟩ := isGapped_penalizedInteraction Φ hh hG hΔ hE hΩ hs hΩE hgap
  have hS' : ∀ j, IsAround (Sum.elim S starLinks j) := Sum.rec hS (isAround_starLinks hL)
  have hn' (e) : (univ.filter fun j ↦ e ∈ Sum.elim S starLinks j).card ≤ n + 2 := by
    rw [card_filter, Fintype.sum_sum_type, ← card_filter, ← card_filter]
    exact Nat.add_le_add (hn e) (card_filter_starLinks_le e)
  obtain ⟨Ψ, h3, h4, h5, h6⟩ := h L hL _ _ (penalizedInteraction Φ val s Δ) hS' hn'
    (isHermitian_penalizedInteraction Φ hh val s Δ)
    (norm_penalizedInteraction_le Φ hJ0 hJ val s hΔ.le) E₀ Ω hΩ h1 h2 s fun l hl ↦
      congrFun (hs l hl)
  exact ⟨Ψ, h3, h4, fun l hl ↦ funext (h5 l hl), h6⟩

/-! ### Strong coupling -/

/-- The change of the fluxes by the plaquette operator of the square `p`: `u` around the square,
`u` the flux of the matter representation that the plaquette operator carries. -/
def squareShift (L : ℕ) (u : G) (p : HypercubicOpenSquare L 2) (e : HypercubicOpenLink L 2) : G :=
  (hypercubicOpenSquare p).2.flow e • u

omit [Fintype B] [DecidableEq B] [Nontrivial B] in
theorem divergence_squareShift {L : ℕ} (u : G) (p : HypercubicOpenSquare L 2) (v : Fin 2 → Fin L) :
    (hypercubicOpen L 2).divergence (squareShift L u p) v = 0 := by
  refine (Lattice.divergence_zsmul_right _ u v).trans ?_
  rw [Lattice.Path.divergence_flow_loop, zero_smul]

variable [DecidableEq G]

theorem filter_squareShift_ne_zero {L : ℕ} {u : G} (hu : u ≠ 0) (p : HypercubicOpenSquare L 2) :
    (univ.filter fun e ↦ squareShift L u p e ≠ 0) = squareLinks p := by
  refine filter_congr fun e _ ↦ not_congr ⟨fun h ↦ ?_, fun h ↦ by rw [squareShift, h, zero_smul]⟩
  have h1 := abs_le.1 (abs_flow_hypercubicOpenPlaquette_le p.1 e)
  change (hypercubicOpenPlaquette p.1).flow e = 0
  change (hypercubicOpenPlaquette p.1).flow e • u = 0 at h
  by_contra h2
  have h3 : (hypercubicOpenPlaquette p.1).flow e = 1 ∨
      (hypercubicOpenPlaquette p.1).flow e = -1 := by omega
  rcases h3 with h3 | h3
  · rw [h3, one_smul] at h
    exact hu h
  · rw [h3, neg_smul, one_smul, neg_eq_zero] at h
    exact hu h

theorem exists_isLinkPEPS_strongCoupling {R : Finset G} [Fact ((0 : G) ∈ R)] [Nontrivial R] {u : G}
    (hu : u ≠ 0) {φ : G → ℝ} {c Δ : ℝ} (hc : 0 ≤ c) (hφ0 : φ 0 = 0) (hφ : ∀ b ≠ 0, Δ ≤ φ b)
    (hΔ : 0 < Δ) (hsmall : 48 * Real.exp 1 * c < Δ) :
    ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ ∀ L : ℕ, 2 ≤ L →
      ∃ (E₀ : ℝ) (Ω : EuclideanSpace ℂ (HypercubicOpenLink L 2 → R)), ‖Ω‖ = 1 ∧
        IsGapped (FluxTail.registerInteraction R φ c (squareShift L u)).hamiltonian E₀
          (Δ - 8 * Real.exp 1 * c) ∧
        groundSpace (FluxTail.registerInteraction R φ c (squareShift L u)).hamiltonian E₀ =
          Submodule.span ℂ {Ω} ∧
        ∃ Ψ : EuclideanSpace ℂ (HypercubicOpenLink L 2 → R), ‖Ψ‖ = 1 ∧ ‖Ψ - Ω‖ ≤ 2 / L ∧
          (∀ l, Ψ l ≠ 0 → ∀ v, (hypercubicOpen L 2).divergence (fun e ↦ (l e : G)) v = 0) ∧
            IsLinkPEPS (0 : R) (C * (L : ℝ) ^ κ) Ψ := by
  classical
  -- the gap does not depend on the lattice
  have hcard (L : ℕ) (e : HypercubicOpenLink L 2) :
      (univ.filter fun p ↦ squareShift L u p e ≠ 0).card ≤ 2 := by
    refine (card_le_card fun p hp ↦ ?_).trans (card_filter_flow_hypercubicOpenSquare_le e)
    refine mem_filter.2 ⟨mem_univ _, fun h ↦ (mem_filter.1 hp).2 ?_⟩
    rw [squareShift, h, zero_smul]
  have hgap (L : ℕ) := FluxTail.exists_isGapped_registerInteraction (R := R)
    (w := squareShift L u) (n := 2) (k₀ := 4) hc hφ0 hφ hΔ (by norm_num)
    (fun p ↦ by rw [filter_squareShift_ne_zero hu]; exact card_filter_flow_square_le p) (hcard L)
    (by push_cast; linarith)
  have h8 : 4 * Real.exp 1 * ((2 : ℕ) : ℝ) * c = 8 * Real.exp 1 * c := by push_cast; ring
  simp only [h8] at hgap
  have hm0 := (hgap 0).1
  -- a bound of the terms
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ b ∈ R, |φ b| ≤ M :=
    ⟨∑ b ∈ R, |φ b|, fun b hb ↦ single_le_sum (f := fun b ↦ |φ b|) (fun _ _ ↦ abs_nonneg _) hb⟩
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 Fact.out)
  obtain ⟨C, κ, hC, hκ, h⟩ := exists_isLinkPEPS_of_isGapped (B := R) (0 : R)
    (val := fun b ↦ (b : G)) rfl 3 (J := M + 2 * c) (by positivity) hm0
  refine ⟨C, κ, hC, hκ, fun L hL ↦ ?_⟩
  obtain ⟨E₀, Ω, hΩ, hΩ0, h1, h2⟩ := (hgap L).2
  refine ⟨E₀, Ω, hΩ, h1, h2, h L hL _ _ (FluxTail.registerInteraction R φ c (squareShift L u)) ?_ ?_
    (FluxTail.isHermitian_registerInteraction φ c _) (FluxTail.norm_registerInteraction_le hc
      (fun b hb ↦ (hM b hb).trans (by linarith)) (by linarith) _) E₀ Ω hΩ h1 h2 0 fun l hl v ↦ ?_⟩
  · rintro (e | p)
    · exact isAround_singleton e
    · change IsAround (univ.filter fun e ↦ squareShift L u p e ≠ 0)
      rw [filter_squareShift_ne_zero hu]
      exact isAround_squareLinks p
  · intro e
    rw [card_filter, Fintype.sum_sum_type, ← card_filter, ← card_filter]
    refine (Nat.add_le_add (b := 1) (d := 2) (card_le_one.2 fun a ha b hb ↦ ?_) ?_).trans le_rfl
    · exact (mem_singleton.1 (mem_filter.1 ha).2).symm.trans
        (mem_singleton.1 (mem_filter.1 hb).2)
    · refine (card_le_card fun p hp ↦ ?_).trans (hcard L e)
      exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 (mem_filter.1 hp).2).2⟩
  · have h3 := eq_of_groundSpace_eq_span
      (χ := fun l ↦ (hypercubicOpen L 2).divergenceHom G (lift l))
      (fun l l' ↦ FluxTail.eq_of_hamiltonian_registerInteraction_ne_zero _ fun p ↦
        ((hypercubicOpen L 2).divergenceHom_eq_iff).2 (divergence_squareShift u p)) h2 hΩ0 hl
    rw [lift_zero, map_zero] at h3
    exact congrFun h3 v

end GroundStatePEPS

end LGT
