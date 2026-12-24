/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.PenaltyPlaquetteCQED
import LGTLean.Gauge.Lattices.SquareTorus
import LGTLean.Realization.AbelianFluxInvariantOperators

/-!
# Compact QED from the Gauss-law penalty on the whole torus

The proposal of arXiv:1503.02312 for compact QED with link condensates, in its quantum-rotor form,
on every face of the `L × L` torus and with no cutoff on the flux. An atom hops diagonally between
two neighbouring links `p`, `q`, those that meet at a corner of a face; in the rotor form the hop is
`κ₀ U_p U_q†` on the flux basis. There are two hops, inverse to each other, for each of the four
corners of each of the `L²` faces. A hop raises the sum Gauss law at one vertex of the face and
lowers it at the diagonally opposite one, so the penalty `λ Σ_v G_v²` costs `2λ`.

For `L ≥ 3` a pair of vertices is the diagonal of at most one face, and the pairs of hops that
restore the Gauss law are exactly

* a hop followed by its inverse, `8 L²` pairs, each the identity;
* the hops at two opposite corners of one face, in either order and for either pair of opposite
  corners: four pairs for the plaquette `□ = U₁ U₂† U₃ U₄†` of each face and four for `□†`.

These are the "four different second order processes" of the source. Hence
(`LGT.PenaltyPlaquette.effective_torus`), on every state that satisfies the sum Gauss law with
any static charges, the effective Hamiltonian of `λ Σ_v G_v² + D + V`, for `D` a function of the
fluxes such as the electric energy, is through second order

  `D - 4 κ₀² L² / λ - (2 κ₀² / λ) Σ_f (□_f + □_f†)`.

For even `L` the canonical transformation `eq:cantrans` of the source turns `□_f` into the
plaquette `U₁ U₂ U₃† U₄†` of compact QED or its inverse
(`LGT.PenaltyPlaquette.conj_stagger_plaquetteSum`), and the sum Gauss law into `div E = q`
(`LGT.PenaltyPlaquette.isGaugeInvariant_stagger_iff`): the effective theory is the
Kogut–Susskind Hamiltonian of compact QED.

Source: Zohar, Cirac and Reznik, arXiv:1503.02312v2, file `progrep.tex`: the penalty `eq:HG`
(lines 1749–1760), the rotor approximation (lines 1773–1793), the diagonal hops (lines 1809–1819),
the second-order processes (`fig:Generation-of-plaquette`, lines 1815–1834), the sum Gauss law
`eq:modgauss` and the transformation `eq:cantrans` (lines 1840–1850). The source prints no
coefficient. The error of the rotor approximation and the spectral bounds are in
`LGTLean.Examples.PenaltyPlaquetteRotor` and `LGTLean.Examples.PenaltyPlaquetteElectric`.

## Main definitions

* `LGT.PenaltyPlaquette.hopFlux` — the flux transfer of a diagonal hop.
* `LGT.PenaltyPlaquette.atomPlaquetteFlux` — the flux transfer of `U₁ U₂† U₃ U₄†`.
* `LGT.PenaltyPlaquette.plaquetteSum` — `Σ_f (□_f + □_f†)`.

## Main results

* `LGT.PenaltyPlaquette.hopShift_add_eq_zero_iff` — the pairs that restore the Gauss law.
* `LGT.PenaltyPlaquette.effective_torus` — the effective Hamiltonian through second order.
* `LGT.PenaltyPlaquette.exists_torusSign`, `LGT.PenaltyPlaquette.conj_stagger_plaquetteSum` — for
  even `L`, the plaquettes of compact QED.
-/

noncomputable section

namespace LGT

namespace PenaltyPlaquette

open AbelianFlux SumGaussLaw GaussPenalty EffectiveSeries

variable {L : ℕ}

/-- The hops of the proposal: a face, named by its lower left corner; one of its two diagonals;
one of the two corners off this diagonal; and the direction of the hop. -/
abbrev Hop (L : ℕ) : Type :=
  ((ZMod L × ZMod L) × Bool × Bool) × Bool

/-- **The flux transfer of a diagonal hop**, `+1` on a link and `-1` on a neighbouring link of the
same face. With the links `1, 2, 3, 4` of the face below, right, above and left, the hops of the
first diagonal are `U₁ U₂†`, `U₄ U₃†` and those of the second `U₁ U₄†`, `U₂ U₃†`, with their
inverses. Source: arXiv:1503.02312, lines 1809–1819. -/
def hopFlux : Hop L → (ZMod L × ZMod L) × Bool → ℤ
  | ((v, false, false), s) => (if s then 1 else -1 : ℤ) •
      (Pi.single (v, false) 1 - Pi.single ((v.1 + 1, v.2), true) 1)
  | ((v, false, true), s) => (if s then 1 else -1 : ℤ) •
      (Pi.single (v, true) 1 - Pi.single ((v.1, v.2 + 1), false) 1)
  | ((v, true, false), s) => (if s then 1 else -1 : ℤ) •
      (Pi.single (v, false) 1 - Pi.single (v, true) 1)
  | ((v, true, true), s) => (if s then 1 else -1 : ℤ) •
      (Pi.single ((v.1 + 1, v.2), true) 1 - Pi.single ((v.1, v.2 + 1), false) 1)

/-- The end points of the two diagonals of a face. -/
def diagonal : (ZMod L × ZMod L) × Bool → (ZMod L × ZMod L) × (ZMod L × ZMod L)
  | (v, false) => (v, (v.1 + 1, v.2 + 1))
  | (v, true) => ((v.1 + 1, v.2), (v.1, v.2 + 1))

/-- The change of the sum Gauss law under a hop: `+1` at one end of a diagonal, `-1` at the
other. -/
def hopShift (k : Hop L) : ZMod L × ZMod L → ℤ :=
  (if k.2 then 1 else -1 : ℤ) •
    (Pi.single (diagonal (k.1.1, k.1.2.1)).1 1 - Pi.single (diagonal (k.1.1, k.1.2.1)).2 1)

/-- The flux transfer of the plaquette `□ = U₁ U₂† U₃ U₄†` in the variables of the atoms. Source:
arXiv:1503.02312, `fig:Generation-of-plaquette` (lines 1815–1834). -/
def atomPlaquetteFlux (v : ZMod L × ZMod L) : (ZMod L × ZMod L) × Bool → ℤ :=
  Pi.single (v, false) 1 - Pi.single ((v.1 + 1, v.2), true) 1 +
    (Pi.single ((v.1, v.2 + 1), false) 1 - Pi.single (v, true) 1)

/-! ### The pairs of hops that restore the Gauss law -/

/-- A difference of two unit vectors determines them. -/
theorem single_sub_single_eq_iff {X : Type*} [DecidableEq X] {a c a' c' : X} (h : a ≠ c) :
    (Pi.single a 1 - Pi.single c 1 : X → ℤ) = Pi.single a' 1 - Pi.single c' 1 ↔
      a = a' ∧ c = c' := by
  refine ⟨fun h0 ↦ ?_, fun ⟨h1, h2⟩ ↦ by rw [h1, h2]⟩
  have h1 := congrFun h0 a
  have h2 := congrFun h0 c
  simp only [Pi.sub_apply, Pi.single_apply, h, h.symm, ite_true, ite_false] at h1 h2
  constructor
  · by_contra h3
    simp only [h3, ite_false] at h1
    split_ifs at h1 <;> omega
  · by_contra h3
    simp only [h3, ite_false] at h2
    split_ifs at h2 <;> omega

/-- For `L ≥ 3` the ends of the diagonals of the faces determine the face and the diagonal. -/
theorem diagonal_eq_iff (hL : 2 < L) (x y : (ZMod L × ZMod L) × Bool) :
    ((diagonal x).1 = (diagonal y).1 ∧ (diagonal x).2 = (diagonal y).2 ↔ x = y) ∧
      ¬((diagonal x).1 = (diagonal y).2 ∧ (diagonal x).2 = (diagonal y).1) ∧
      (diagonal x).1 ≠ (diagonal x).2 := by
  have h1 : (1 : ZMod L) ≠ 0 := by
    have : Fact (1 < L) := ⟨by omega⟩
    exact one_ne_zero
  have h2 : (1 + 1 : ZMod L) ≠ 0 := by
    intro h
    have h3 : ((2 : ℕ) : ZMod L) = 0 := by rw [← h]; norm_num
    rw [ZMod.natCast_eq_zero_iff] at h3
    exact absurd (Nat.le_of_dvd two_pos h3) (by omega)
  obtain ⟨⟨a, b⟩, _ | _⟩ := x <;> obtain ⟨⟨a', b'⟩, _ | _⟩ := y <;>
    simp only [diagonal, Prod.mk.injEq, ne_eq, reduceCtorEq, and_false, iff_false, and_true,
      add_left_inj]
  all_goals
    refine ⟨?_, ?_, ?_⟩
    · first
        | tauto
        | exact fun ⟨⟨h3, _⟩, h5, _⟩ ↦ h2 (by linear_combination h5 - h3)
        | exact fun ⟨⟨h3, _⟩, h5, _⟩ ↦ h2 (by linear_combination h3 - h5)
    · rintro ⟨⟨h3, h4⟩, h5, h6⟩
      first
        | exact h2 (by linear_combination h5 - h3)
        | exact h2 (by linear_combination h3 - h5)
        | exact h2 (by linear_combination h6 - h4)
    · simp [h1]

/-- **The pairs of hops that restore the Gauss law** for `L ≥ 3`: the two hops run along the same
diagonal of the same face, in opposite directions. Source: arXiv:1503.02312, lines 1815–1834. -/
theorem hopShift_add_eq_zero_iff (hL : 2 < L) (k l : Hop L) :
    hopShift k + hopShift l = 0 ↔
      l.1.1 = k.1.1 ∧ l.1.2.1 = k.1.2.1 ∧ l.2 = !k.2 := by
  obtain ⟨⟨v, D, n⟩, s⟩ := k
  obtain ⟨⟨w, D', n'⟩, s'⟩ := l
  obtain ⟨h1, h2, h3⟩ := diagonal_eq_iff hL (v, D) (w, D')
  have h4 := single_sub_single_eq_iff (a' := (diagonal (w, D')).1) (c' := (diagonal (w, D')).2) h3
  have h5 := single_sub_single_eq_iff (a' := (diagonal (w, D')).2) (c' := (diagonal (w, D')).1) h3
  rw [h1, Prod.mk.injEq] at h4
  have h6 := h5.not.mpr h2
  rw [add_eq_zero_iff_eq_neg]
  cases s <;> cases s' <;>
    simp only [hopShift, Bool.false_eq_true, ite_true, ite_false, one_smul, neg_smul, neg_neg,
      neg_inj, Bool.not_true, Bool.not_false, reduceCtorEq, and_false, and_true, iff_false,
      eq_comm (a := w), eq_comm (a := D')]
  · rw [neg_eq_iff_eq_neg, neg_sub]
    exact h6
  · exact h4
  · exact h4
  · rw [neg_sub]
    exact h6

/-! ### The effective Hamiltonian -/

variable [NeZero L]

/-- The sum Gauss law of a sum of fluxes. -/
theorem sumGauss_add {V E : Type*} [DecidableEq V] [Fintype E] (Λ : Lattice V E) (l u : E → ℤ)
    (Δ : V → ℤ) (v : V) : sumGauss Λ (l + u) Δ v = sumGauss Λ l Δ v + sumGauss Λ u 0 v := by
  simp only [sumGauss, Lattice.sum_ite_add, Pi.zero_apply]
  ring

/-- **A hop raises the sum Gauss law at one end of a diagonal and lowers it at the other.** -/
theorem sumGauss_hopFlux (k : Hop L) (w : ZMod L × ZMod L) :
    sumGauss (squareTorus L) (hopFlux k) 0 w = hopShift k w := by
  have h1 (u : (ZMod L × ZMod L) × Bool → ℤ) (a : ℤ) :
      sumGauss (squareTorus L) (a • u) 0 w = a * sumGauss (squareTorus L) u 0 w := by
    simp only [sumGauss, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sub_zero, mul_add,
      Finset.mul_sum, mul_ite, mul_zero]
  have h2 (e f : (ZMod L × ZMod L) × Bool) :
      sumGauss (squareTorus L) (Pi.single e 1 - Pi.single f 1) 0 w =
        (if (squareTorus L).src e = w then 1 else 0) +
            (if (squareTorus L).dst e = w then 1 else 0) -
          ((if (squareTorus L).src f = w then 1 else 0) +
            if (squareTorus L).dst f = w then 1 else 0) := by
    simp only [sumGauss, sub_eq_add_neg, Lattice.sum_ite_add, Lattice.sum_ite_neg,
      Lattice.Path.sum_ite_single, Pi.zero_apply]
    ring
  obtain ⟨⟨v, _ | _, _ | _⟩, s⟩ := k <;>
    simp only [hopFlux, h1, h2, hopShift, diagonal, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
      Pi.single_apply, eq_comm (a := w)] <;> ring

theorem shifts_torusHop (Δ : ZMod L × ZMod L → ℤ) (κ₀ : ℂ) (k : Hop L) :
    Shifts (sumGaussFlux (squareTorus L) Δ) (κ₀ • raise (hopFlux k))
      fun w ↦ (hopShift k w : ℂ) := fun w ↦ by
  refine Finsupp.lhom_ext fun l a ↦ ?_
  simp only [sumGaussFlux, Module.End.mul_apply, LinearMap.smul_apply, raise_single,
    diagEnd_single, LinearMap.add_apply, Module.End.one_apply, Finsupp.smul_single, smul_eq_mul,
    ← Finsupp.single_add, sumGauss_add, sumGauss_hopFlux]
  congr 1
  push_cast
  ring

omit [NeZero L] in
theorem sum_hopShift_sq [Fintype (ZMod L)] (hL : 2 < L) (k : Hop L) :
    ∑ w, (hopShift k w : ℂ) ^ 2 = 2 := by
  have h := (diagonal_eq_iff hL (k.1.1, k.1.2.1) (k.1.1, k.1.2.1)).2.2
  have h1 (w) : hopShift k w ^ 2 = (if w = (diagonal (k.1.1, k.1.2.1)).1 then 1 else 0) +
      if w = (diagonal (k.1.1, k.1.2.1)).2 then 1 else 0 := by
    simp only [hopShift, Pi.smul_apply, Pi.sub_apply, Pi.single_apply, smul_eq_mul]
    split_ifs with a b c <;> simp_all
  have h2 : ∑ w, hopShift k w ^ 2 = 2 := by
    simp only [h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    norm_num
  exact_mod_cast h2

/-- **The plaquettes of all faces with their inverses**, `Σ_f (□_f + □_f†)`, in the variables of
the atoms. -/
def plaquetteSum : Module.End ℂ (((ZMod L × ZMod L) × Bool → ℤ) →₀ ℂ) :=
  ∑ v, (raise (atomPlaquetteFlux v) + lower (atomPlaquetteFlux v))

/-- The two hops along a diagonal of a face, followed by the two hops back: two constants and the
plaquette in both orientations, for each direction. -/
theorem sum_hop_pairs (hL : 2 < L) :
    (∑ k : Hop L, ∑ l : Hop L, if hopShift k + hopShift l = 0 then
        raise (𝕜 := ℂ) (hopFlux k + hopFlux l) else 0) =
      (8 * L ^ 2 : ℂ) • 1 + (4 : ℂ) • plaquetteSum := by
  have hpair (v : ZMod L × ZMod L) (D n n' s : Bool) :
      raise (𝕜 := ℂ) (hopFlux ((v, D, n), s) + hopFlux ((v, D, n'), !s)) =
        if n = n' then 1 else if s = n then lower (atomPlaquetteFlux v)
          else raise (atomPlaquetteFlux v) := by
    rw [lower_eq_raise_neg, ← raise_zero, ← apply_ite raise, ← apply_ite raise]
    congr 1
    cases D <;> cases n <;> cases n' <;> cases s <;>
      simp only [hopFlux, atomPlaquetteFlux, Bool.not_true, Bool.not_false, Bool.false_eq_true,
        reduceCtorEq, ite_true, ite_false] <;> module
  simp only [hopShift_add_eq_zero_iff hL]
  have hinner (k : Hop L) : (∑ l : Hop L, if l.1.1 = k.1.1 ∧ l.1.2.1 = k.1.2.1 ∧ l.2 = !k.2 then
      raise (𝕜 := ℂ) (hopFlux k + hopFlux l) else 0) =
      ∑ n', raise (𝕜 := ℂ) (hopFlux k + hopFlux ((k.1.1, k.1.2.1, n'), !k.2)) := by
    simp only [ite_and]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_eq_single k.1.1
      (fun w _ hw ↦ by simp [hw]) (by simp), Fintype.sum_prod_type,
      Finset.sum_eq_single k.1.2.1 (fun w _ hw ↦ by simp [hw]) (by simp)]
    simp only [ite_true, Finset.sum_ite_eq', Finset.mem_univ]
  rw [Finset.sum_congr rfl fun k _ ↦ hinner k, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type (α₁ := Bool), hpair, Fintype.sum_bool, Bool.false_eq_true,
    reduceCtorEq, ite_true, ite_false]
  rw [plaquetteSum, Finset.smul_sum]
  have hcard : ((8 * L ^ 2 : ℂ) • 1 : Module.End ℂ (((ZMod L × ZMod L) × Bool → ℤ) →₀ ℂ)) =
      ∑ _v : ZMod L × ZMod L, (8 : ℂ) • 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card,
      ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    push_cast
    ring_nf
  rw [hcard, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  module

/-- **The effective Hamiltonian of the penalty on the torus through second order**: for `L ≥ 3`,
`λ ≠ 0`, any static charges `Δ` and any function `D` of the fluxes, on every state that satisfies
the sum Gauss law the first two orders of `λ Σ_v G_v² + D + κ₀ Σ U_p U_q†`, the sum over all
diagonal hops, are `D - 4 κ₀² L² / λ - (2 κ₀² / λ) Σ_f (□_f + □_f†)`. The flux is not truncated.
Source: arXiv:1503.02312, lines 1749–1760 and 1809–1834. -/
theorem effective_torus (hL : 2 < L) {lam : ℂ} (hlam : lam ≠ 0) (κ₀ : ℂ)
    (Δ : ZMod L × ZMod L → ℤ) (f : ((ZMod L × ZMod L) × Bool → ℤ) → ℂ)
    {P K : Module.End ℂ (((ZMod L × ZMod L) × Bool → ℤ) →₀ ℂ)}
    (h : IsReducedResolvent (penalty (sumGaussFlux (squareTorus L) Δ) lam) P K)
    {ψ : ((ZMod L × ZMod L) × Bool → ℤ) →₀ ℂ}
    (hψ : IsGaugeInvariant (sumGaussFlux (squareTorus L) Δ) ψ) :
    (first P (diagEnd f + ∑ k : Hop L, κ₀ • raise (hopFlux k)) +
        second P K (diagEnd f + ∑ k : Hop L, κ₀ • raise (hopFlux k))) ψ =
      diagEnd f ψ - (4 * κ₀ ^ 2 * L ^ 2 / lam) • ψ -
        (2 * κ₀ ^ 2 / lam) • plaquetteSum ψ := by
  rw [first_add_second_apply hlam two_ne_zero (shifts_torusHop Δ κ₀) (sum_hopShift_sq hL)
    (fun v ↦ by
      rw [sumGaussFlux, Commute, SemiconjBy, diagEnd_mul, diagEnd_mul, mul_comm]) h hψ]
  have h1 : (∑ k : Hop L, ∑ l : Hop L, if hopShift k + hopShift l = 0 then
      ((κ₀ • raise (hopFlux k)) * (κ₀ • raise (hopFlux l)) :
        Module.End ℂ (((ZMod L × ZMod L) × Bool → ℤ) →₀ ℂ)) ψ else 0) =
      κ₀ ^ 2 • (∑ k : Hop L, ∑ l : Hop L, if hopShift k + hopShift l = 0 then
        raise (𝕜 := ℂ) (hopFlux k + hopFlux l) else 0) ψ := by
    simp only [LinearMap.sum_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    split_ifs
    · rw [smul_mul_smul_comm, raise_mul_raise, LinearMap.smul_apply, sq]
    · rw [LinearMap.zero_apply, smul_zero]
  rw [h1, sum_hop_pairs hL]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply]
  match_scalars <;> field_simp <;> ring

/-- The projection and the reduced resolvent of the penalty exist: it is diagonal in the flux
basis. -/
theorem exists_isReducedResolvent_penalty (Δ : ZMod L × ZMod L → ℤ) (lam : ℂ) :
    ∃ P K, IsReducedResolvent (penalty (sumGaussFlux (squareTorus L) Δ) lam) P K := by
  refine exists_isReducedResolvent Finsupp.basisSingleOne
    (w := fun l ↦ lam * ∑ v, (sumGauss (squareTorus L) l Δ v : ℂ) ^ 2) fun l ↦ ?_
  simp only [Finsupp.coe_basisSingleOne, penalty, LinearMap.smul_apply, LinearMap.sum_apply,
    Module.End.mul_apply, sumGaussFlux, diagEnd_single, mul_one, Finsupp.smul_single, smul_eq_mul,
    ← Finsupp.single_finsetSum, sq]

omit [NeZero L] in
/-- On the torus of even side there is a sign of the vertices that changes along every link, the
`(-1)^{m+n}` of the source. Source: arXiv:1503.02312, `eq:cantrans` (line 1850). -/
theorem exists_torusSign (hL : 2 ∣ L) : ∃ σ : ZMod L × ZMod L → ℤˣ,
    ∀ e, σ ((squareTorus L).dst e) = -σ ((squareTorus L).src e) := by
  refine ⟨fun v ↦ if ZMod.castHom hL (ZMod 2) (v.1 + v.2) = 0 then 1 else -1, ?_⟩
  rintro ⟨⟨a, b⟩, _ | _⟩ <;> simp only [map_add, map_one] <;>
    generalize ZMod.castHom hL (ZMod 2) a = a <;>
    generalize ZMod.castHom hL (ZMod 2) b = b <;> revert a b <;> decide

/-- **The plaquettes of compact QED**: for a sign `σ` of the vertices that changes along every link
(`LGT.PenaltyPlaquette.exists_torusSign`), the canonical transformation turns `Σ_f (□_f + □_f†)`
into the sum of the plaquettes `U₁ U₂ U₃† U₄†` of compact QED with their inverses. Source:
arXiv:1503.02312, `eq:cantrans` (line 1850). -/
theorem conj_stagger_plaquetteSum {σ : ZMod L × ZMod L → ℤˣ}
    (hσ : ∀ e, σ ((squareTorus L).dst e) = -σ ((squareTorus L).src e)) :
    (stagger ℂ (σ ∘ (squareTorus L).src)).conjAlgEquiv ℂ plaquetteSum =
      ∑ v, (raise (squarePlaquette v).flow + lower (squarePlaquette v).flow) := by
  rw [plaquetteSum, map_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have h1 : staggerFlux (Λ := ℤ) (σ ∘ (squareTorus L).src) (atomPlaquetteFlux v) =
      (σ v : ℤ) • (squarePlaquette v).flow := by
    have hx := hσ (v, false)
    have hy := hσ (v, true)
    simp only at hx hy
    simp only [atomPlaquetteFlux, squarePlaquette, Lattice.Path.flow, map_add, map_sub,
      staggerFlux_single, Function.comp_apply, hx, hy, Units.val_neg]
    simp only [Pi.single_smul']
    module
  rw [map_add, lower_eq_raise_neg, conj_stagger_raise, conj_stagger_raise, map_neg, h1,
    lower_eq_raise_neg]
  rcases Int.units_eq_one_or (σ v) with h | h
  · simp only [h, Units.val_one, one_smul]
  · simp only [h, Units.val_neg, Units.val_one, neg_smul, one_smul, neg_neg, add_comm]

end PenaltyPlaquette

end LGT

end
