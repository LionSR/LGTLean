/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.HypercubicOpenSquareCount
import LGTLean.Models.FluxMatter.HypercubicOpen
import LGTLean.Reduction.RegisterGap
import LGTLean.States.ThermalState.FluxMatter

/-!
# Thermal states of abelian lattice gauge theories without matter are tensor networks

The Hamiltonian of a gauge theory without matter whose link spaces have the fluxes `R`, a finite
subset of a commutative group `G`, is in the flux basis

`H = Σ_e φ(l_e) - c Σ_p (T_p + T_p†)`,

where `T_p` adds the flux `u ∈ G` around the plaquette `p` and vanishes if this leads out of `R`
(`LGT.FluxTail.registerInteraction`). For `G = R = ℤ_N` this is `ℤ_N` gauge theory without any
truncation, for `G = ℤ` it is `U(1)` gauge theory with a bound of the fluxes. The states with the
static charges `q : V → G` obey Gauss' law `(div l)_v = q_v`.

**Theorem** (`LGT.ThermalState.exists_isNetworkOperator_registerInteraction`). For every coupling,
every `β ≥ 0` and `0 < ε ≤ 1` the thermal state `P e^{-βH} / Tr (P e^{-βH})` of the states with the
static charges `q` is within `ε` in trace norm of a density matrix on the same states which is a
tensor network on the lattice, of bond dimension at most `(C (1 + β) |V| / ε) ^ (C (1 + β))`. The
constant `C` depends on the energies `φ` on `R`, on `c`, on the number of the fluxes and on the
local geometry of the lattice, not on its size, on `β`, on `ε` or on the charges. No signs occur,
and nothing is assumed on a gap. For the open hypercubic lattice in `d` dimensions see
`LGT.ThermalState.exists_isNetworkOperator_registerInteraction_hypercubicOpen`.

The proof is that of `LGTLean/States/ThermalState/BoundedDegree.lean`; the statements for gauge
theories are the library's own.
-/

open Finset Matrix ManyBody TNLean.Network
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

noncomputable section

namespace LGT

namespace ThermalState

open FluxTail

variable {V E P G : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype P]
  [AddCommGroup G] [DecidableEq G] {Λ : Lattice V E} {plaq : P → Σ x : V, Λ.Path x x}
  {R : Finset G}

/-- The configurations of fluxes in `R` with the static charges `q`, by Gauss' law
`(div l)_v = q_v`. -/
def HasStaticCharge (Λ : Lattice V E) (q : V → G) (l : E → R) : Prop :=
  ∀ v, Λ.divergence (fun e ↦ (l e : G)) v = q v

open Classical in
/-- **The projection to the states with the static charges `q`.** -/
def staticChargeProjection (Λ : Lattice V E) (q : V → G) (R : Finset G) :
    Matrix (E → R) (E → R) ℂ :=
  diagonal fun l ↦ if HasStaticCharge Λ q l then 1 else 0

/-- **Gauss' law is a network**, with the values of the flux as the labels of the links. -/
theorem isNetworkOperator_staticChargeProjection (Λ : Lattice V E) (q : V → G) (R : Finset G) :
    IsNetworkOperator (X := fun _ : E ↦ R) Λ.src Λ.dst Λ.src (Fintype.card R)
      (staticChargeProjection Λ q R) := by
  classical
  refine isNetworkOperator_diagonal_of_forall (F := R) (fun e y ↦ y ⟨e, rfl⟩) (fun v y w ↦
    (∑ e, if h : Λ.src e = v then (y ⟨e, h⟩ : G) else 0) -
      ∑ e, (if h : Λ.dst e = v then (w ⟨e, h⟩ : G) else 0) = q v) _ fun l ↦ ?_
  refine forall_congr' fun v ↦ ?_
  rw [Lattice.divergence]
  refine iff_of_eq (congrArg₂ _ (congrArg₂ _ (sum_congr rfl fun e _ ↦ ?_)
    (sum_congr rfl fun e _ ↦ ?_)) rfl)
  · split_ifs <;> rfl
  · split_ifs <;> rfl

omit [Fintype V] [Fintype P] in
/-- The terms of the Hamiltonian conserve the static charges. -/
theorem commute_staticChargeProjection (φ : G → ℝ) (c : ℝ) (u : G) (q : V → G) (k : E ⊕ P) :
    Commute (staticChargeProjection Λ q R)
      ((registerInteraction R φ c fun p e ↦ (plaq p).2.flow e • u).term k) := by
  classical
  refine commute_diagonal_of_forall fun l l' h ↦ ?_
  rcases k with i | k
  · have h1 : l = l' := by
      by_contra h2
      exact h (diagonal_apply_ne _ h2)
    rw [h1]
  · have h1 (x : E → G) (v : V) :
        Λ.divergence (x + fun e ↦ (plaq k).2.flow e • u) v = Λ.divergence x v := by
      rw [Lattice.divergence_add, Lattice.divergence_zsmul_right, Lattice.Path.divergence_flow_loop,
        zero_smul, add_zero]
    have h2 : hopMatrix (R := R) (fun _ ↦ ((-c : ℝ) : ℂ)) (fun e ↦ (plaq k).2.flow e • u) l l' ≠
        0 := h
    rw [hopMatrix_apply] at h2
    refine forall_congr' fun v ↦ ?_
    change Λ.divergence (lift l) v = q v ↔ Λ.divergence (lift l') v = q v
    by_cases h3 : lift l' = lift l + fun e ↦ (plaq k).2.flow e • u
    · rw [h3, h1]
    · rw [ite_eq_right h3, zero_add] at h2
      rw [(ite_ne_right_iff.1 h2).1, h1]

/-- **The thermal state of an abelian gauge theory without matter is a gauge-invariant tensor
network at every coupling and temperature.** Let the energy of a flux be at most `J` in absolute
value on the nonempty register `R`, and `0 ≤ 2 c ≤ J`. Let the lattice have at most `z` links at
every vertex and at most `n` plaquettes that start at a vertex, each of length at most `b`, and let
some configuration have the static charges `q`. For every inverse temperature `β ≥ 0` and
`0 < ε ≤ 1` there is a density matrix `ρ` on the states with the static charges `q` within `ε` of
the thermal state on these states in trace norm, which is a tensor network on the lattice of bond
dimension at most `(C (1 + β) |V| / ε) ^ (C (1 + β))`, where the constant
`C = TNLean.Network.boundedDegreeConst z z (z + n) b #R J #R` does not depend on the size of the
lattice, on `q`, on `β` or on `ε`. -/
theorem exists_isNetworkOperator_registerInteraction [Nonempty V] (hR : R.Nonempty) {φ : G → ℝ}
    {J c : ℝ} (hφ : ∀ a ∈ R, |φ a| ≤ J) (hc : 0 ≤ c) (hcJ : 2 * c ≤ J) (u : G) {q : V → G}
    (hq : ∃ l : E → R, HasStaticCharge Λ q l) {z n b : ℕ}
    (hz : ∀ v, #{e | Λ.src e = v ∨ Λ.dst e = v} ≤ z) (hn : ∀ v, #{p | (plaq p).1 = v} ≤ n)
    (hb : ∀ p, (plaq p).2.length ≤ b) {β : ℝ} (hβ : 0 ≤ β) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ ρ : Matrix (E → R) (E → R) ℂ, ρ.PosSemidef ∧ ρ.trace = 1 ∧
      staticChargeProjection Λ q R * ρ = ρ ∧ ρ * staticChargeProjection Λ q R = ρ ∧
      rectangularTraceNorm (ρ - projectedGibbsState (staticChargeProjection Λ q R)
        (registerInteraction R φ c fun p e ↦ (plaq p).2.flow e • u).hamiltonian β) ≤ ε ∧
      IsNetworkOperator (X := fun _ : E ↦ R) Λ.src Λ.dst Λ.src
        ((boundedDegreeConst z z (z + n) b #R J #R * (1 + β) * Fintype.card V / ε) ^
          (boundedDegreeConst z z (z + n) b #R J #R * (1 + β))) ρ := by
  classical
  have hsrc (x : V) : #{e | Λ.src e = x} ≤ z :=
    (card_le_card fun e he ↦ mem_filter.2 ⟨mem_univ e, Or.inl (mem_filter.1 he).2⟩).trans (hz x)
  have hterms (x : V) : #{k | Sum.elim Λ.src (fun p ↦ (plaq p).1) k = x} ≤ z + n := by
    rw [card_filter, Fintype.sum_sum_type, ← card_filter, ← card_filter]
    exact add_le_add (hsrc x) (hn x)
  have hP0 : staticChargeProjection Λ q R ≠ 0 := by
    obtain ⟨l, hl⟩ := hq
    intro h
    have h1 := congrFun (congrFun h l) l
    rw [staticChargeProjection, diagonal_apply_eq, ite_eq_left hl] at h1
    exact one_ne_zero h1
  have hnet := isNetworkOperator_staticChargeProjection Λ q R
  rw [Fintype.card_coe] at hnet
  obtain ⟨ρ, h1, h2, h3, h4, h5, -, h6⟩ := exists_isNetworkOperator_projected_gibbs_of_edist_le
    (registerInteraction R φ c fun p e ↦ (plaq p).2.flow e • u)
    (isHermitian_registerInteraction φ c _) (J := J) (by linarith)
    (norm_registerInteraction_le hc hφ hcJ _) hz hsrc _ hterms (r := b) (by
      rintro (e | p) e' he
      · rw [mem_singleton.1 he]
        simp
      · have h7 : e' ∈ (plaq p).2.links := by
          by_contra h
          exact (mem_filter.1 he).2 (by
            rw [(plaq p).2.flow_eq_zero_of_notMem_links h, zero_smul])
        exact (edist_le_length_of_mem_links (plaq p).2 h7).1.trans (by exact_mod_cast hb p))
    (card_pos.2 hR) (fun _ ↦ (Fintype.card_coe R).le)
    (isOrthogonalProjection_diagonal (X := fun _ : E ↦ R) (HasStaticCharge Λ q)) hP0
    (commute_staticChargeProjection φ c u q) hnet hβ hε hε1
  exact ⟨ρ, h2, h3, h4, h5, h6, h1⟩

/-- **Thermal states of abelian gauge theories without matter on the open hypercubic lattice in `d`
dimensions.** For given energies `φ` of the fluxes in `R`, a given coefficient `c ≥ 0` of the
plaquette terms and a given flux `u`, there is a constant `C` such that on every lattice
`{0, …, L - 1}^d`, for all static charges `q` that occur, for every inverse temperature `β ≥ 0` and
every `0 < ε ≤ 1` the thermal state of the states with the static charges `q` is within `ε` in trace
norm of a density matrix on these states which is a tensor network on the lattice of bond dimension
at most `(C (1 + β) L^d / ε) ^ (C (1 + β))`. -/
theorem exists_isNetworkOperator_registerInteraction_hypercubicOpen (d : ℕ) {R : Finset G}
    (hR : R.Nonempty) (φ : G → ℝ) {c : ℝ} (hc : 0 ≤ c) (u : G) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, 0 < L → ∀ q : (Fin d → Fin L) → G,
      (∃ l : HypercubicOpenLink L d → R, HasStaticCharge (hypercubicOpen L d) q l) →
      ∀ β : ℝ, 0 ≤ β → ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ ρ : Matrix (HypercubicOpenLink L d → R) (HypercubicOpenLink L d → R) ℂ,
        ρ.PosSemidef ∧ ρ.trace = 1 ∧
        staticChargeProjection (hypercubicOpen L d) q R * ρ = ρ ∧
        ρ * staticChargeProjection (hypercubicOpen L d) q R = ρ ∧
        rectangularTraceNorm (ρ - projectedGibbsState
          (staticChargeProjection (hypercubicOpen L d) q R)
          (registerInteraction R φ c
            fun p e ↦ (hypercubicOpenSquare p).2.flow e • u).hamiltonian β) ≤ ε ∧
        IsNetworkOperator (X := fun _ : HypercubicOpenLink L d ↦ R) (hypercubicOpen L d).src
          (hypercubicOpen L d).dst (hypercubicOpen L d).src
          ((C * (1 + β) * (L : ℝ) ^ d / ε) ^ (C * (1 + β))) ρ := by
  have hJ0 : 0 ≤ ∑ a ∈ R, |φ a| := sum_nonneg fun _ _ ↦ abs_nonneg _
  refine ⟨boundedDegreeConst (2 * d) (2 * d) (2 * d + d ^ 2) 4 #R (∑ a ∈ R, |φ a| + 2 * c) #R,
    boundedDegreeConst_pos _ _ _ _ _ (by positivity) _, fun L hL q hq β hβ ε hε hε1 ↦ ?_⟩
  have : Nonempty (Fin d → Fin L) := ⟨fun _ ↦ ⟨0, hL⟩⟩
  have h1 : ((Fintype.card (Fin d → Fin L) : ℕ) : ℝ) = (L : ℝ) ^ d := by simp
  rw [← h1]
  exact exists_isNetworkOperator_registerInteraction hR (fun a ha ↦ (single_le_sum
    (f := fun a ↦ |φ a|) (fun _ _ ↦ abs_nonneg _) ha).trans (by linarith)) hc (by linarith) u hq
    card_star_hypercubicOpen_le FluxMatter.card_filter_fst_hypercubicOpenSquare_le
    (fun p ↦ (length_hypercubicOpenSquare p).le) hβ hε hε1

end ThermalState

end LGT
