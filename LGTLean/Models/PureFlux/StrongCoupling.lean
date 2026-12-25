/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.SquareTorusBridgeless
import LGTLean.Models.PureFlux.Leakage
import LGTLean.Net.SchriefferWolff.DiagonalOperator

/-!
# The strong-coupling expansion of the untruncated `U(1)` theory, with error bounds

The pure `U(1)` Kogut–Susskind Hamiltonian on an arbitrary finite lattice, without truncation of
the integer fluxes,

`H = (g² / 2) Σ_e E_e² + Σ_p (β_p W_p + h.c.)`,

is a self-adjoint operator on the square-summable functions of the fluxes, with the domain of the
electric energy (`LGT.PureFlux.hilbertHamiltonian`). The levels of the electric energy are
separated by at least `g² / 2`. Let `b = Σ_p |β_p|` and `20 b ≤ g²`. Then:

* for every level `c` of the electric energy, of any degeneracy, a unitary transforms `H` into the
  electric energy plus a bounded operator that preserves the level, and on the level this is
  `c + P V P - P V (H_E - c)⁻¹ (1 - P) V P` up to `500 b³ / g⁴`
  (`LGT.PureFlux.exists_effective_u1`);
* the state without flux continues to a nondegenerate ground state of `H`, separated from the other
  eigenvalues by a gap, with the energy
  `E = -Σ_p 4 |β_p|² / (g² n_p)` up to `500 b³ / g⁴`,
  where `n_p = Σ_e l_p(e)²` for the flux `l_p` of the loop `p`, the number of its links if it
  follows none twice (`LGT.PureFlux.exists_vacuum_u1`);
* on the periodic square lattice of side `L ≥ 2` with a uniform coupling `β` this is
  `E = -L² |β|² / g²` up to `500 (L² |β|)³ / g⁴` (`LGT.PureFlux.exists_vacuum_squareTorus`).

With the Kogut–Susskind magnetic coupling `β = -1 / (2 g²)` the energy per plaquette is
`-1 / (4 g⁶)`.

The condition and the error bound contain the total coupling `b`, which grows with the lattice; the
statement is for a fixed finite lattice and strong coupling.

*Source.* The strong-coupling expansion about the electric energy: Kogut and Susskind, Phys. Rev. D
11 (1975) 395; the strong-coupling vacuum in the notation used here: Zohar, Cirac and Reznik,
arXiv:1503.02312v2, lines 1077–1104. The effective Hamiltonian: Bravyi, DiVincenzo and Loss,
arXiv:1105.0675, `H1`, line 1003, for matrices. The error bounds are not in the sources.
-/

open scoped lp
open ManyBody

noncomputable section

namespace LGT

namespace PureFlux

open AbelianFlux

section Hilbert

variable {G : Type*} [Group G] {F : Type*} [AddCommGroup F]
  (χ : Multiplicative F →* G →* ℂˣ) (u : F) {c : G →* ℂˣ} (hc : χ (Multiplicative.ofAdd u) = c)
  {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] (Λ : Lattice V E)
  {P : Type*} [Fintype P] (plaq : P → Σ x : V, Λ.Path x x) (β : P → ℂ) (f : E → F → ℝ)

omit [Fintype V] in
/-- **The Hamiltonian of the pure theory on the Hilbert space** `ℓ²(E → F, ℂ)`, without a
truncation of the fluxes: the electric energy `Σ_e f_e(l_e)` with its maximal domain plus the
bounded magnetic terms. -/
def hilbertHamiltonian : ℓ²(E → F, ℂ) →ₗ.[ℂ] ℓ²(E → F, ℂ) :=
  (extendL2 (fluxBasis F E) (∑ p, loopTerm u Λ plaq β p) : ℓ²(E → F, ℂ) →ₗ[ℂ] ℓ²(E → F, ℂ)) +ᵥ
    diagonalOperator fun l ↦ ∑ e, f e (l e)

omit [DecidableEq V] [Fintype V] in
include hc in
/-- The Hamiltonian is self-adjoint on the domain of the electric energy. -/
theorem isSelfAdjoint_hilbertHamiltonian [Finite V] :
    IsSelfAdjoint (hilbertHamiltonian u Λ plaq β f) := by
  classical
  have := Fintype.ofFinite V
  exact (isDiagonalAddTerms χ u hc Λ plaq β f).isSelfAdjoint_vadd_diagonalOperator

/-- It extends the Kogut–Susskind Hamiltonian on the finitely supported functions. -/
theorem toL2_mem_graph_hilbertHamiltonian (x : (E → F) →₀ ℂ) :
    (toL2 (fluxBasis F E) x, toL2 (fluxBasis F E) (hermitianHamiltonian χ u hc Λ plaq β f x)) ∈
      (hilbertHamiltonian u Λ plaq β f).graph :=
  (isDiagonalAddTerms χ u hc Λ plaq β f).toL2_mem_graph x

end Hilbert

/-! ### Integer fluxes -/

variable {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] (Λ : Lattice V E)
  {P : Type*} [Fintype P] (plaq : P → Σ x : V, Λ.Path x x) (β : P → ℂ) {g2 : ℝ}

omit [DecidableEq E] in
/-- The electric energy `(g² / 2) Σ_e l_e²` of an integer flux. Here `g2` is `g²`. -/
def electricEnergy (g2 : ℝ) (l : E → ℤ) : ℝ :=
  ∑ e, g2 / 2 * (l e : ℝ) ^ 2

omit [DecidableEq E] in
theorem electricEnergy_eq (g2 : ℝ) (l : E → ℤ) :
    electricEnergy g2 l = g2 / 2 * ((∑ e, l e ^ 2 : ℤ) : ℝ) := by
  rw [electricEnergy, ← Finset.mul_sum]
  push_cast
  rfl

omit [DecidableEq E] in
/-- **The levels of the electric energy are separated by `g² / 2`.** -/
theorem half_le_abs_electricEnergy_sub (hg : 0 < g2) {l l' : E → ℤ}
    (h : electricEnergy g2 l ≠ electricEnergy g2 l') :
    g2 / 2 ≤ |electricEnergy g2 l - electricEnergy g2 l'| := by
  rw [electricEnergy_eq, electricEnergy_eq] at h ⊢
  rw [← mul_sub, abs_mul, abs_of_pos (half_pos hg)]
  refine le_mul_of_one_le_right (half_pos hg).le ?_
  have h1 : (∑ e, l e ^ 2) - ∑ e, l' e ^ 2 ≠ 0 := fun h2 ↦ h (by rw [sub_eq_zero.mp h2])
  exact_mod_cast Int.one_le_abs h1

omit [DecidableEq E] in
/-- A nonzero flux has electric energy at least `g² / 2`. -/
theorem half_le_electricEnergy (hg : 0 < g2) {l : E → ℤ} (hl : l ≠ 0) :
    g2 / 2 ≤ electricEnergy g2 l := by
  rw [electricEnergy_eq]
  refine le_mul_of_one_le_right (half_pos hg).le ?_
  obtain ⟨e, he⟩ := Function.ne_iff.mp hl
  have h1 : 0 < ∑ e, l e ^ 2 :=
    Finset.sum_pos' (fun e _ ↦ sq_nonneg _) ⟨e, Finset.mem_univ e, by
      have : l e ≠ 0 := he
      positivity⟩
  exact_mod_cast h1

/-- The untruncated Hamiltonian `(g² / 2) Σ_e E_e² + Σ_p (β_p W_p + h.c.)` of the pure `U(1)`
theory, with `g2 = g²`. -/
abbrev u1Hamiltonian (g2 : ℝ) : ℓ²(E → ℤ, ℂ) →ₗ.[ℂ] ℓ²(E → ℤ, ℂ) :=
  hilbertHamiltonian (1 : ℤ) Λ plaq β fun _ l ↦ g2 / 2 * (l : ℝ) ^ 2

private theorem isDiagonalAddTerms_u1 (g2 : ℝ) :
    IsDiagonalAddTerms (fluxBasis ℤ E) (hermitianHamiltonian (integerPairing (1 : Unit →* ℂˣ)) 1
      (integerPairing_one _) Λ plaq β fun _ l ↦ g2 / 2 * (l : ℝ) ^ 2)
      (electricEnergy g2) (loopTerm 1 Λ plaq β) fun p ↦ 2 * ‖β p‖ :=
  isDiagonalAddTerms _ _ _ Λ plaq β _

private theorem sum_bound (hβ : 20 * ∑ p, ‖β p‖ ≤ g2) :
    5 * ∑ p, 2 * ‖β p‖ ≤ g2 / 2 := by
  rw [← Finset.mul_sum]
  linarith

private theorem error_eq (hg : 0 < g2) :
    125 / 8 * (∑ p, 2 * ‖β p‖) ^ 3 / (g2 / 2) ^ 2 = 500 * (∑ p, ‖β p‖) ^ 3 / g2 ^ 2 := by
  rw [← Finset.mul_sum]
  field_simp
  ring

omit [DecidableEq V] [Fintype V] in
/-- **The effective Hamiltonian on a level of the electric energy**, to second order in the
magnetic terms and with an error bound, for the untruncated `U(1)` theory on any finite lattice:
for `20 Σ_p |β_p| ≤ g²` there are a unitary `U` and a bounded self-adjoint `B` that commutes with
the projection `P` onto the fluxes of electric energy `c`, such that `U H U* = H_E + B` including
the domains; the eigenvectors of `H` for eigenvalues `z` with
`|z - c| < g² / 2 - (13 / 4) Σ_p |β_p|` are those of `c + P B P` on the level, transported by `U`;
and `‖P B P - (P V P - P V (H_E - c)⁻¹ (1 - P) V P)‖ ≤ 500 (Σ_p |β_p|)³ / g⁴`, with `V` the magnetic
terms. -/
theorem exists_effective_u1 [Finite V] (hg : 0 < g2) (hβ : 20 * ∑ p, ‖β p‖ ≤ g2) (l₀ : E → ℤ) :
    ∃ U B : ℓ²(E → ℤ, ℂ) →L[ℂ] ℓ²(E → ℤ, ℂ), U ∈ unitary (ℓ²(E → ℤ, ℂ) →L[ℂ] ℓ²(E → ℤ, ℂ)) ∧
      IsSelfAdjoint B ∧
      Commute (cutoffSpace fun l ↦ electricEnergy g2 l = electricEnergy g2 l₀).starProjection B ∧
      (∀ x y, (U x, U y) ∈
          ((B : ℓ²(E → ℤ, ℂ) →ₗ[ℂ] ℓ²(E → ℤ, ℂ)) +ᵥ
            diagonalOperator (electricEnergy (E := E) g2)).graph ↔
        (x, y) ∈ (u1Hamiltonian Λ plaq β g2).graph) ∧
      (∀ z : ℂ, ‖z - electricEnergy g2 l₀‖ < g2 / 2 - 13 / 4 * ∑ p, ‖β p‖ → ∀ x,
        (x, z • x) ∈ (u1Hamiltonian Λ plaq β g2).graph ↔
          U x ∈ cutoffSpace (fun l ↦ electricEnergy g2 l = electricEnergy g2 l₀) ∧
            (electricEnergy g2 l₀ : ℂ) • U x + B (U x) = z • U x) ∧
      ‖(cutoffSpace fun l ↦ electricEnergy g2 l = electricEnergy g2 l₀).starProjection * B *
            (cutoffSpace fun l ↦ electricEnergy g2 l = electricEnergy g2 l₀).starProjection -
          ((cutoffSpace fun l ↦ electricEnergy g2 l = electricEnergy g2 l₀).starProjection *
              extendL2 (fluxBasis ℤ E) (∑ p, loopTerm 1 Λ plaq β p) *
              (cutoffSpace fun l ↦ electricEnergy g2 l = electricEnergy g2 l₀).starProjection -
            (cutoffSpace fun l ↦ electricEnergy g2 l = electricEnergy g2 l₀).starProjection *
              extendL2 (fluxBasis ℤ E) (∑ p, loopTerm 1 Λ plaq β p) *
              levelResolvent (electricEnergy g2) (electricEnergy g2 l₀) (g2 / 2) (half_pos hg)
                (fun _ h ↦ half_le_abs_electricEnergy_sub hg h) *
              extendL2 (fluxBasis ℤ E) (∑ p, loopTerm 1 Λ plaq β p) *
              (cutoffSpace fun l ↦ electricEnergy g2 l = electricEnergy g2 l₀).starProjection)‖ ≤
        500 * (∑ p, ‖β p‖) ^ 3 / g2 ^ 2 := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨U, B, h1, h2, -, h3, h4, h5, h6⟩ := (isDiagonalAddTerms_u1 Λ plaq β g2).exists_effective
    (half_pos hg) (fun _ h ↦ half_le_abs_electricEnergy_sub hg (l' := l₀) h) (sum_bound β hβ)
  refine ⟨U, B, h1, h2, h3, h4, fun z hz x ↦ h5 z (hz.trans_eq ?_) x,
    h6.trans_eq (error_eq β hg)⟩
  rw [← Finset.mul_sum]
  ring

omit [DecidableEq V] [Fintype V] in
/-- **The vacuum energy at strong coupling**, for the untruncated `U(1)` theory on any finite
lattice. Let the fluxes of the loops and their opposites be distinct and nonzero, and let
`20 Σ_p |β_p| ≤ g²`. Then `H` has a ground state, unique up to a factor, with energy
`E = -Σ_p 4 |β_p|² / (g² Σ_e l_p(e)²)` up to `500 (Σ_p |β_p|)³ / g⁴`, and every other eigenvalue is
at least `g² / 2 - (13 / 4) Σ_p |β_p|`. -/
theorem exists_vacuum_u1 [Finite V] (hg : 0 < g2) (hβ : 20 * ∑ p, ‖β p‖ ≤ g2)
    (hinj : Function.Injective
      (Sum.elim (fun p ↦ (plaq p).2.flow) fun p ↦ -(plaq p).2.flow : P ⊕ P → E → ℤ))
    (hne : ∀ p, (plaq p).2.flow ≠ 0) :
    ∃ (ε₀ : ℝ) (x₀ : ℓ²(E → ℤ, ℂ)), x₀ ≠ 0 ∧
      (x₀, (ε₀ : ℂ) • x₀) ∈ (u1Hamiltonian Λ plaq β g2).graph ∧
      ε₀ < g2 / 2 - 13 / 4 * ∑ p, ‖β p‖ ∧
      (∀ (z : ℂ) (x : ℓ²(E → ℤ, ℂ)), x ≠ 0 →
        (x, z • x) ∈ (u1Hamiltonian Λ plaq β g2).graph →
          z.im = 0 ∧ (z = ε₀ ∧ x ∈ Submodule.span ℂ {x₀} ∨
            g2 / 2 - 13 / 4 * ∑ p, ‖β p‖ ≤ z.re)) ∧
      |ε₀ + ∑ p, 4 * ‖β p‖ ^ 2 / (g2 * ((∑ e, (plaq p).2.flow e ^ 2 : ℤ) : ℝ))| ≤
        500 * (∑ p, ‖β p‖) ^ 3 / g2 ^ 2 := by
  classical
  have := Fintype.ofFinite V
  have hD := isDiagonalAddTerms_u1 Λ plaq β g2
  have h00 : electricEnergy g2 (0 : E → ℤ) = 0 := by simp [electricEnergy]
  have hthr : (0 : ℝ) + g2 / 2 - 13 / 8 * ∑ p, 2 * ‖β p‖ = g2 / 2 - 13 / 4 * ∑ p, ‖β p‖ := by
    rw [← Finset.mul_sum]
    ring
  set s : P ⊕ P → E → ℤ := Sum.elim (fun p ↦ (plaq p).2.flow) fun p ↦ -(plaq p).2.flow
  set a : P ⊕ P → ℂ := Sum.elim β fun p ↦ star (β p)
  have hvec : (∑ p, loopTerm 1 Λ plaq β p) (fluxBasis ℤ E 0) =
      ∑ q, a q • fluxBasis ℤ E (s q) := by
    rw [LinearMap.sum_apply, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [loopTerm, LinearMap.add_apply, LinearMap.smul_apply, Finsupp.coe_basisSingleOne,
      raise_single, lower_single, zero_add, zero_sub, smul_eq_mul, mul_one]
    rfl
  have key := hD.exists_groundState (k₀ := 0) (half_pos hg)
    (fun l hl ↦ by rw [h00, zero_add]; exact half_le_electricEnergy hg hl) (sum_bound β hβ) hvec
    hinj.injOn (by
      rintro (p | p) -
      · exact hne p
      · exact neg_ne_zero.mpr (hne p))
  rw [h00, hthr, error_eq β hg] at key
  obtain ⟨ε₀, x₀, h1, h2, h3, h4, h5⟩ := key
  refine ⟨ε₀, x₀, h1, h2, h3, h4, ?_⟩
  rw [zero_sub, sub_neg_eq_add, Fintype.sum_sum_type, ← Finset.sum_add_distrib] at h5
  convert h5 using 3
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have h6 : electricEnergy g2 (s (.inr p)) = electricEnergy g2 (s (.inl p)) := by
    rw [electricEnergy_eq, electricEnergy_eq]
    congr 3
    funext e
    exact neg_sq _
  have h7 : ‖a (.inr p)‖ = ‖β p‖ := norm_star _
  have h8 : ‖a (.inl p)‖ = ‖β p‖ := rfl
  have h9 : electricEnergy g2 (s (.inl p)) =
      g2 / 2 * ((∑ e, (plaq p).2.flow e ^ 2 : ℤ) : ℝ) := electricEnergy_eq _ _
  symm
  rw [h6, h7, h8, h9, sub_zero, ← two_mul]
  ring

/-! ### The periodic square lattice -/

private theorem flow_squarePlaquette {L : ℕ} (v : ZMod L × ZMod L) (e : (ZMod L × ZMod L) × Bool) :
    (squarePlaquette v).flow e = (if e = (v, false) then 1 else 0) +
      (if e = ((v.1 + 1, v.2), true) then 1 else 0) -
        (if e = ((v.1, v.2 + 1), false) then 1 else 0) - if e = (v, true) then 1 else 0 := by
  simp only [squarePlaquette, Lattice.Path.flow, Pi.add_apply, Pi.single_apply]
  simp [Pi.single_apply]
  ring

/-- The flux of a plaquette is `±1` on its four links. -/
theorem sum_flow_sq_squarePlaquette {L : ℕ} [NeZero L] (hL : 2 ≤ L) (v : ZMod L × ZMod L) :
    ∑ e, (squarePlaquette v).flow e ^ 2 = 4 := by
  rw [Lattice.Path.sum_flow_sq_eq_length _
    ((card_links_squarePlaquette hL v).trans (length_squarePlaquette v).symm),
    length_squarePlaquette]
  rfl

/-- **The fluxes of the plaquettes of the torus and their opposites are distinct.** -/
theorem injective_flow_squareTorusPlaquettes {L : ℕ} (hL : 2 ≤ L) :
    Function.Injective (Sum.elim (fun p ↦ (squareTorusPlaquettes L p).2.flow)
      fun p ↦ -(squareTorusPlaquettes L p).2.flow :
        (ZMod L × ZMod L) ⊕ (ZMod L × ZMod L) → (ZMod L × ZMod L) × Bool → ℤ) := by
  have : Fact (1 < L) := ⟨hL⟩
  have h1 : (1 : ZMod L) ≠ 0 := one_ne_zero
  -- the vertical links determine the plaquette
  have hv : ∀ v w : ZMod L × ZMod L, (squarePlaquette v).flow (w, true) =
      (if w = (v.1 + 1, v.2) then 1 else 0) - if w = v then 1 else 0 := fun v w ↦ by
    rw [flow_squarePlaquette]
    simp
  have hh : ∀ v w : ZMod L × ZMod L, (squarePlaquette v).flow (w, false) =
      (if w = v then 1 else 0) - if w = (v.1, v.2 + 1) then 1 else 0 := fun v w ↦ by
    rw [flow_squarePlaquette]
    simp
  have hne1 : ∀ v : ZMod L × ZMod L, v ≠ (v.1 + 1, v.2) := fun v h ↦
    h1 (by simpa using congrArg Prod.fst h)
  have hne2 : ∀ v : ZMod L × ZMod L, v ≠ (v.1, v.2 + 1) := fun v h ↦
    h1 (by simpa using congrArg Prod.snd h)
  have hsame : ∀ v w : ZMod L × ZMod L,
      (squarePlaquette v).flow = (squarePlaquette w).flow → v = w := by
    intro v w h
    have h2 := congrFun h (v, true)
    rw [hv, hv, ite_eq_right (hne1 v), ite_eq_left rfl] at h2
    by_contra h3
    rw [ite_eq_right h3] at h2
    split_ifs at h2 <;> omega
  have hopp : ∀ v w : ZMod L × ZMod L, (squarePlaquette v).flow ≠ -(squarePlaquette w).flow := by
    intro v w h
    have h2 := congrFun h (v, true)
    have h3 := congrFun h (v, false)
    rw [Pi.neg_apply, hv, hv, ite_eq_right (hne1 v), ite_eq_left rfl] at h2
    rw [Pi.neg_apply, hh, hh, ite_eq_right (hne2 v), ite_eq_left rfl] at h3
    have h4 : v = (w.1 + 1, w.2) := by
      by_contra h5
      rw [ite_eq_right h5] at h2
      split_ifs at h2 <;> omega
    have h5 : v = (w.1, w.2 + 1) := by
      by_contra h6
      rw [ite_eq_right h6] at h3
      split_ifs at h3 <;> omega
    exact h1 (by simpa using congrArg Prod.fst (h4.symm.trans h5))
  rintro (v | v) (w | w) h
  · exact congrArg _ (hsame v w h)
  · exact absurd h (hopp v w)
  · exact absurd h.symm (hopp w v)
  · exact congrArg _ (hsame v w (neg_injective h))

/-- **The vacuum energy of the untruncated `U(1)` theory on the periodic square lattice** of side
`L ≥ 2`, with the coupling `β` on every plaquette and `20 L² |β| ≤ g²`: the ground state is unique
up to a factor and has the energy `-L² |β|² / g²` up to `500 (L² |β|)³ / g⁴`. For the
Kogut–Susskind coupling `β = -1 / (2 g²)` this is `-1 / (4 g⁶)` per plaquette. -/
theorem exists_vacuum_squareTorus {L : ℕ} [NeZero L] (hL : 2 ≤ L) (hg : 0 < g2) (β : ℂ)
    (hβ : 20 * (L ^ 2 * ‖β‖) ≤ g2) :
    ∃ (ε₀ : ℝ) (x₀ : ℓ²((ZMod L × ZMod L) × Bool → ℤ, ℂ)), x₀ ≠ 0 ∧
      (x₀, (ε₀ : ℂ) • x₀) ∈
        (u1Hamiltonian (squareTorus L) (squareTorusPlaquettes L) (fun _ ↦ β) g2).graph ∧
      ε₀ < g2 / 2 - 13 / 4 * (L ^ 2 * ‖β‖) ∧
      (∀ (z : ℂ) (x : ℓ²((ZMod L × ZMod L) × Bool → ℤ, ℂ)), x ≠ 0 →
        (x, z • x) ∈
            (u1Hamiltonian (squareTorus L) (squareTorusPlaquettes L) (fun _ ↦ β) g2).graph →
          z.im = 0 ∧ (z = ε₀ ∧ x ∈ Submodule.span ℂ {x₀} ∨
            g2 / 2 - 13 / 4 * (L ^ 2 * ‖β‖) ≤ z.re)) ∧
      |ε₀ + L ^ 2 * (‖β‖ ^ 2 / g2)| ≤ 500 * (L ^ 2 * ‖β‖) ^ 3 / g2 ^ 2 := by
  have hsum : ∑ _p : ZMod L × ZMod L, ‖β‖ = L ^ 2 * ‖β‖ := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul]
    push_cast
    ring
  have hflow := sum_flow_sq_squarePlaquette hL
  have hne : ∀ v : ZMod L × ZMod L, (squarePlaquette v).flow ≠ 0 := fun v h ↦ by
    have h2 := hflow v
    rw [h] at h2
    simp at h2
  have key := exists_vacuum_u1 (squareTorus L) (squareTorusPlaquettes L) (fun _ ↦ β) hg
    (by rwa [hsum]) (injective_flow_squareTorusPlaquettes hL) hne
  rw [hsum] at key
  obtain ⟨ε₀, x₀, h2, h3, h4, h5, h6⟩ := key
  refine ⟨ε₀, x₀, h2, h3, h4, h5, ?_⟩
  convert h6 using 3
  have h7 : ∀ v : ZMod L × ZMod L, 4 * ‖β‖ ^ 2 /
      (g2 * ((∑ e, (squareTorusPlaquettes L v).2.flow e ^ 2 : ℤ) : ℝ)) = ‖β‖ ^ 2 / g2 := by
    intro v
    rw [hflow v]
    push_cast
    field_simp
  simp only [h7]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul]
  push_cast
  ring

end PureFlux

end LGT

end
