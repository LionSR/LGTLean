/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.StaggeredQEDScreening
import LGTLean.Models.FluxMatter.StaticPotential

/-!
# String breaking in lattice QED with staggered fermions at strong coupling

Kogut–Susskind lattice QED with staggered fermions of mass `M ≥ 0` and hopping amplitudes `t_e` on
the open hypercubic lattice `{0, …, L - 1}^d` (`LGTLean/Examples/StaggeredQEDStrongCoupling.lean`)
is considered with static charges `1` and `-1` at the vertices `x` and `y`. Let `V(x, y)` be the
static potential, the least energy with these charges minus the least energy without them
(`LGT.StaggeredQED.staticPotential`), and `|x - y| = Σ_i |x_i - y_i|`. Let `v ≥ |t_e|`, and
`v ≥ 1/g²` if there are plaquettes, and let `192 d (4d² - 1) v ≤ g²`.

**String breaking.** For an even vertex `x` and an odd vertex `y`

`|V(x, y) - V₀(x, y)| ≤ η V₀(x, y) + 32 d (4d² - 1) v`,
`V₀(x, y) = min((g²/2) |x - y|, 2M)`,   `η = 96 d (4d² - 1) v/g²`

(`LGT.StaggeredQED.abs_staticPotential_sub_le`), whatever the size of the lattice. Up to a distance
of about `4M/g²` the potential is linear with the string tension `g²/2`, up to small corrections;
beyond this distance it is constant and equal to the energy `2M` of a fermion and an antifermion,
which screen the charges. The two regimes are both present if `M` is much larger than `g²`; the
bound holds for all `M ≥ 0`. All other pairs have, for `L ≥ 2`, the same lower bound, the energy of
the string as an upper bound (`LGT.StaggeredQED.staticPotential_le_string`), and the upper bound
`2M + 2 g² (1 + 4 ε²/3) + 8 d ε v`, `ε = 96 d (2d - 1) v/g²`
(`LGT.StaggeredQED.staticPotential_le_two_mul_mass`), since a fermion and an antifermion that screen
them have to be next to them: a static charge `1` is screened by a fermion only at an even vertex.

In the pure gauge theory, in contrast, the potential is linear at all distances
(`LGTLean/Examples/CompactQEDStrongCoupling.lean`). At other couplings it is known here only that at
least an eighth of all pairs is screened (`LGTLean/Examples/StaggeredQEDScreening.lean`).

For `d = 1` there are no plaquettes, `v` bounds the hopping amplitudes only, and the statement is
about the lattice Schwinger model on an open chain, without truncation of the fluxes. String
breaking there has been studied with tensor networks in arXiv:1509.00246, and for `SU(2)` in
arXiv:1505.04441; that the potential follows the string and then saturates is expected at all
couplings. The Hamiltonian is that of arXiv:1503.02312, lines 450–530 and 1960–2010. The statement,
the proof (`LGTLean/Models/FluxMatter/StaticPotential.lean`) and the constants are the library's
own, and the constants are far from optimal. Nothing is said about a continuum limit, where `g → 0`
in lattice units.

## Main definitions

* `LGT.StaggeredQED.staticPotential` — the static potential.

## Main results

* `LGT.StaggeredQED.abs_staticPotential_sub_le` — **string breaking**.
* `LGT.StaggeredQED.min_le_staticPotential`, `LGT.StaggeredQED.staticPotential_le_string`,
  `LGT.StaggeredQED.staticPotential_le_broken`,
  `LGT.StaggeredQED.staticPotential_le_two_mul_mass` — the bounds for all pairs.
-/

open Finset
open scoped lp

noncomputable section

namespace LGT

namespace StaggeredQED

open FluxMatter FluxTail
open Lattice (pairCharge pairCharge_apply)

variable {L d : ℕ} [LinearOrder (Fin d → Fin L)] {g M v ε : ℝ} {t : HypercubicOpenLink L d → ℂ}

variable (g M t) in
/-- **The static potential**: the least energy with static charges `1` at `x` and `-1` at `y` in
addition to the staggered ones, minus the least energy without them. -/
def staticPotential (x y : Fin d → Fin L) : ℝ :=
  (hopData (hypercubicOpen L d) hypercubicOpenSquare g (mass M) t).groundEnergy
      {c | staticCharge (hypercubicOpen L d) c = occNum vacuum + pairCharge x y 1} -
    (hopData (hypercubicOpen L d) hypercubicOpenSquare g (mass M) t).groundEnergy
      (vacuumSector (hypercubicOpen L d) vacuum)

omit [LinearOrder (Fin d → Fin L)] in
private theorem excitationMass_vacuum (hM : 0 ≤ M) (x : Fin d → Fin L) :
    0 ≤ excitationMass vacuum (mass M) x := by
  rw [excitationMass, mass]
  split_ifs <;> simpa using hM

omit [LinearOrder (Fin d → Fin L)] in
private theorem cast_plaquettes (hd : 0 < d) : ((2 * (d - 1) : ℕ) : ℝ) + 1 = 2 * d - 1 := by
  rw [Nat.cast_mul, Nat.cast_sub hd]
  push_cast
  ring

omit [LinearOrder (Fin d → Fin L)] in
/-- A flux along a shortest path. -/
private theorem exists_flux (x y : Fin d → Fin L) :
    ∃ l : HypercubicOpenLink L d → ℤ,
      (∀ w, (hypercubicOpen L d).divergence l w = pairCharge x y 1 w) ∧
        ∑ e, (l e : ℝ) ^ 2 = sumDist x y := by
  obtain ⟨l, h1, h2, h3, -⟩ := exists_flux_sumDist x y
  refine ⟨l, fun w ↦ ?_, ?_⟩
  · rw [pairCharge_apply]
    convert h1 w
  · rw [← h3, card_filter, Nat.cast_sum]
    refine sum_congr rfl fun e _ ↦ ?_
    rcases h2 e with h | h | h <;> simp [h]

omit [LinearOrder (Fin d → Fin L)] in
/-- A vertex with given occupation in the vacuum next to a vertex. -/
private theorem exists_flux_le_one (hd : 0 < d) (hL : 2 ≤ L) (x : Fin d → Fin L) (a : Bool) :
    ∃ x' : Fin d → Fin L, vacuum x' = a ∧ ∃ l : HypercubicOpenLink L d → ℤ,
      (∀ w, (hypercubicOpen L d).divergence l w = pairCharge x x' 1 w) ∧
        ∑ e, (l e : ℝ) ^ 2 ≤ 1 := by
  by_cases ha : vacuum x = a
  · exact ⟨x, ha, 0, fun w ↦ by simp [Lattice.pairCharge], by simp⟩
  obtain ⟨y, hy⟩ : ∃ y, x ≠ y := by
    have h1 : ∃ b : Fin L, x ⟨0, hd⟩ ≠ b := by
      by_cases h2 : (x ⟨0, hd⟩ : ℕ) = 0
      · exact ⟨⟨1, by omega⟩, fun h ↦ by rw [h] at h2; simp at h2⟩
      · exact ⟨⟨0, by omega⟩, fun h ↦ h2 (by rw [h])⟩
    obtain ⟨b, hb⟩ := h1
    exact ⟨fun _ ↦ b, fun h ↦ hb (congrFun h _)⟩
  have hpar : ∀ e : HypercubicOpenLink L d,
      vacuum ((hypercubicOpen L d).dst e) ≠ vacuum ((hypercubicOpen L d).src e) := fun e ↦ by
    rw [vacuum, vacuum, hypercubicOpenParity_dst]
    generalize hypercubicOpenParity ((hypercubicOpen L d).src e) = a
    revert a
    decide
  have hbool : ∀ {a b c : Bool}, a ≠ b → b ≠ c → a = c := by decide
  obtain ⟨e, h1 | h1⟩ := exists_link_sumDist hy
  · refine ⟨(hypercubicOpen L d).dst e, hbool (hpar e) (by rwa [h1.1]), Pi.single e 1,
      fun w ↦ ?_, ?_⟩
    · rw [Lattice.divergence_single, pairCharge_apply, h1.1]
    · rw [sum_eq_single e (fun e' _ he ↦ by simp [he]) (by simp)]
      simp
  · refine ⟨(hypercubicOpen L d).src e, hbool (hpar e).symm (by rwa [h1.1]), Pi.single e (-1),
      fun w ↦ ?_, ?_⟩
    · rw [Lattice.divergence_single, pairCharge_apply, h1.1]
      split_ifs <;> simp
    · rw [sum_eq_single e (fun e' _ he ↦ by simp [he]) (by simp)]
      simp

/-- **The lower bound of the static potential**, for all pairs of vertices: the energy of the string
or of a fermion and an antifermion, up to corrections of the order of the hopping amplitudes. -/
theorem min_le_staticPotential (hd : 0 < d) (hM : 0 ≤ M) (hv0 : 0 ≤ v)
    (hv : HypercubicOpenSquare L d → (g ^ 2)⁻¹ ≤ v) (ht : ∀ e, ‖t e‖ ≤ v)
    (hsmall : 192 * (d * (4 * d ^ 2 - 1)) * v ≤ g ^ 2) (x y : Fin d → Fin L) :
    min ((g ^ 2 / 2 - 48 * (d * (4 * d ^ 2 - 1)) * v) * sumDist x y) (2 * M) -
      32 * (d * (4 * d ^ 2 - 1)) * v ≤ staticPotential g M t x y := by
  obtain ⟨l, h1, -⟩ := exists_flux x y
  have h2 : ((2 * d : ℕ) : ℝ) * (((2 * d : ℕ) : ℝ) + 1) * (((2 * (d - 1) : ℕ) : ℝ) + 1) =
      2 * (d * (4 * d ^ 2 - 1)) := by
    rw [cast_plaquettes hd]
    push_cast
    ring
  have h3 := min_le_groundEnergy_pair (plaq := hypercubicOpenSquare) (m := mass M) (t := t)
    (g := g) (s := vacuum) (z := 2 * d) (b := 2 * (d - 1)) (v := v) (x := x) (y := y)
    (f := fun w ↦ (sumDist w y : ℤ)) (M := 2 * M)
    hypercubicOpen_src_ne_dst (excitationMass_vacuum hM) card_star_hypercubicOpen_le
    card_filter_flow_hypercubicOpenSquare_le hv0 hv ht
    (by rw [h2]; linarith) ⟨(vacuum, -l), funext fun w ↦ by
      rw [staticCharge, Lattice.divergence_neg, h1, sub_neg_eq_add, Pi.add_apply]⟩
    (fun e ↦ by
      have h4 := sumDist_step y e
      rw [abs_le]
      omega) fun a b ha hb ↦ by
      simp only [mass, ha, hb, Bool.false_eq_true, ite_true, ite_false]
      linarith
  rw [h2, sumDist_self] at h3
  rw [staticPotential, le_sub_iff_add_le']
  refine le_trans (le_of_eq ?_) h3
  push_cast
  ring_nf

/-- **The energy of the string** as an upper bound of the static potential, for all pairs of
vertices. -/
theorem staticPotential_le_string (hd : 0 < d) (hg : g ≠ 0) (hM : 0 ≤ M) (hv0 : 0 ≤ v)
    (hv : HypercubicOpenSquare L d → (g ^ 2)⁻¹ ≤ v) (ht : ∀ e, ‖t e‖ ≤ v)
    (hsmall : 192 * (d * (4 * d ^ 2 - 1)) * v ≤ g ^ 2)
    (hε : ε = 96 * (d * (2 * d - 1)) * v / g ^ 2) (x y : Fin d → Fin L) :
    staticPotential g M t x y ≤ g ^ 2 / 2 * (1 + 4 / 3 * ε ^ 2) * sumDist x y := by
  obtain ⟨l, h1, h3⟩ := exists_flux x y
  have h2 : ((2 * d : ℕ) : ℝ) * (((2 * d : ℕ) : ℝ) + 1) * (((2 * (d - 1) : ℕ) : ℝ) + 1) =
      2 * (d * (4 * d ^ 2 - 1)) := by
    rw [cast_plaquettes hd]
    push_cast
    ring
  have h4 := groundEnergy_pair_le_string (plaq := hypercubicOpenSquare) (m := mass M) (t := t)
    (s := vacuum) (z := 2 * d) (b := 2 * (d - 1)) (ε := ε) hg
    hypercubicOpen_src_ne_dst (excitationMass_vacuum hM) card_star_hypercubicOpen_le
    card_filter_flow_hypercubicOpenSquare_le hv0 hv ht
    (by rw [h2]; linarith) (by
      rw [hε, cast_plaquettes hd]
      push_cast
      ring) h1
  rw [h3] at h4
  rw [staticPotential]
  linarith

/-- **The energy of the broken string** as an upper bound of the static potential: a fermion at the
even vertex `x'` and an antifermion at the odd vertex `y'`, and a flux `l` that joins `x` with `x'`
and `y'` with `y`. -/
theorem staticPotential_le_broken (hd : 0 < d) (hg : g ≠ 0) (hM : 0 ≤ M) (hv0 : 0 ≤ v)
    (hv : HypercubicOpenSquare L d → (g ^ 2)⁻¹ ≤ v) (ht : ∀ e, ‖t e‖ ≤ v)
    (hsmall : 192 * (d * (4 * d ^ 2 - 1)) * v ≤ g ^ 2)
    (hε : ε = 96 * (d * (2 * d - 1)) * v / g ^ 2) {x y x' y' : Fin d → Fin L}
    (hx' : vacuum x' = false) (hy' : vacuum y' = true) {l : HypercubicOpenLink L d → ℤ}
    (hl : ∀ w, (hypercubicOpen L d).divergence l w = pairCharge x y 1 w - pairCharge x' y' 1 w) :
    staticPotential g M t x y ≤
      2 * M + g ^ 2 / 2 * (1 + 4 / 3 * ε ^ 2) * ∑ e, (l e : ℝ) ^ 2 + 8 * d * ε * v := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h2 : ((2 * d : ℕ) : ℝ) * (((2 * d : ℕ) : ℝ) + 1) * (((2 * (d - 1) : ℕ) : ℝ) + 1) =
      2 * (d * (4 * d ^ 2 - 1)) := by
    rw [cast_plaquettes hd]
    push_cast
    ring
  have hε0 : 0 ≤ ε := by
    rw [hε]
    have : 0 ≤ 2 * (d : ℝ) - 1 := by linarith
    positivity
  have h4 := groundEnergy_pair_le_broken (plaq := hypercubicOpenSquare) (m := mass M) (t := t)
    (s := vacuum) (z := 2 * d) (b := 2 * (d - 1)) (ε := ε) hg
    hypercubicOpen_src_ne_dst (excitationMass_vacuum hM) card_star_hypercubicOpen_le
    card_filter_flow_hypercubicOpenSquare_le hv0 hv ht
    (by rw [h2]; linarith) (by
      rw [hε, cast_plaquettes hd]
      push_cast
      ring) hx' hy' hl
  have h5 : hopSum (hypercubicOpen L d) t {x', y'} ≤ 4 * d * v :=
    (hopSum_pair_le x' y').trans ((add_le_add (hopSum_singleton_le hv0 ht x')
      (hopSum_singleton_le hv0 ht y')).trans_eq (by ring))
  have h6 := mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ 2 * ε)
  simp only [mass, hx', hy', Bool.false_eq_true, ite_true, ite_false] at h4
  rw [staticPotential]
  linarith

/-- **The static potential is bounded**, for all pairs of vertices. -/
theorem staticPotential_le_two_mul_mass (hd : 0 < d) (hL : 2 ≤ L) (hg : g ≠ 0) (hM : 0 ≤ M)
    (hv0 : 0 ≤ v) (hv : HypercubicOpenSquare L d → (g ^ 2)⁻¹ ≤ v) (ht : ∀ e, ‖t e‖ ≤ v)
    (hsmall : 192 * (d * (4 * d ^ 2 - 1)) * v ≤ g ^ 2)
    (hε : ε = 96 * (d * (2 * d - 1)) * v / g ^ 2) (x y : Fin d → Fin L) :
    staticPotential g M t x y ≤
      2 * M + 2 * g ^ 2 * (1 + 4 / 3 * ε ^ 2) + 8 * d * ε * v := by
  obtain ⟨x', hx', l, hl1, hl2⟩ := exists_flux_le_one hd hL x false
  obtain ⟨y', hy', k, hk1, hk2⟩ := exists_flux_le_one hd hL y true
  have h1 := staticPotential_le_broken (g := g) (t := t) (x := x) (y := y) hd hg hM hv0 hv ht
    hsmall hε hx' hy' (l := l - k) fun w ↦ by
      rw [Lattice.divergence_sub, hl1, hk1]
      simp only [pairCharge_apply]
      ring
  have h2 : ∑ e, (((l - k) e : ℤ) : ℝ) ^ 2 ≤ 4 := by
    have h3 : ∑ e, (((l - k) e : ℤ) : ℝ) ^ 2 ≤ ∑ e, (2 * (l e : ℝ) ^ 2 + 2 * (k e : ℝ) ^ 2) := by
      refine sum_le_sum fun e _ ↦ ?_
      rw [Pi.sub_apply]
      push_cast
      nlinarith [sq_nonneg ((l e : ℝ) + k e)]
    rw [sum_add_distrib, ← mul_sum, ← mul_sum] at h3
    linarith
  have h4 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ g ^ 2 / 2 * (1 + 4 / 3 * ε ^ 2))
  linarith

/-- **String breaking in lattice QED with staggered fermions at strong coupling.** On the open
hypercubic lattice `{0, …, L - 1}^d`, `d ≥ 1`, let the mass be `M ≥ 0`, let `|t_e| ≤ v`, and
`1/g² ≤ v` if there are plaquettes, and let `192 d (4d² - 1) v ≤ g²`. For static charges `1` at an
even vertex `x` and `-1` at an odd vertex `y` the static potential differs from
`V₀ = min((g²/2) |x - y|, 2M)` by at most `η V₀ + 32 d (4d² - 1) v`, `η = 96 d (4d² - 1) v/g²`: it
is linear up to a distance of about `4M/g²` and constant beyond it. The fluxes are not truncated,
and the bound does not depend on the size of the lattice. -/
theorem abs_staticPotential_sub_le (hd : 0 < d) (hg : g ≠ 0) (hM : 0 ≤ M) (hv0 : 0 ≤ v)
    (hv : HypercubicOpenSquare L d → (g ^ 2)⁻¹ ≤ v) (ht : ∀ e, ‖t e‖ ≤ v)
    (hsmall : 192 * (d * (4 * d ^ 2 - 1)) * v ≤ g ^ 2) {x y : Fin d → Fin L}
    (hx : hypercubicOpenParity x = 0) (hy : hypercubicOpenParity y = 1) :
    |staticPotential g M t x y - min (g ^ 2 / 2 * sumDist x y) (2 * M)| ≤
      96 * (d * (4 * d ^ 2 - 1)) * v / g ^ 2 * min (g ^ 2 / 2 * sumDist x y) (2 * M) +
        32 * (d * (4 * d ^ 2 - 1)) * v := by
  have hg2 : 0 < g ^ 2 := by positivity
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  set C : ℝ := d * (4 * d ^ 2 - 1) with hC
  have hC0 : 0 ≤ C := mul_nonneg (by linarith) (by nlinarith)
  set η := 96 * C * v / g ^ 2 with hη
  have hη0 : 0 ≤ η := by positivity
  have hη1 : η ≤ 1 / 2 := by
    rw [hη, div_le_iff₀ hg2]
    linarith
  set ε := 96 * (d * (2 * d - 1)) * v / g ^ 2 with hε
  have hε0 : 0 ≤ ε := by
    have : 0 ≤ 2 * (d : ℝ) - 1 := by linarith
    positivity
  have hεη : 3 * ε ≤ η := by
    have h1 : 3 * (d * (2 * d - 1)) ≤ C := by
      rw [hC]
      have : 0 ≤ (d : ℝ) * (2 * d - 1) := mul_nonneg (by linarith) (by linarith)
      nlinarith
    rw [hη, hε, ← mul_div_assoc, div_le_div_iff_of_pos_right hg2]
    nlinarith [mul_le_mul_of_nonneg_right h1 hv0]
  set D : ℝ := g ^ 2 / 2 * sumDist x y with hD
  have hD0 : 0 ≤ D := by positivity
  have hlow := min_le_staticPotential (g := g) (t := t) hd hM hv0 hv ht hsmall x y
  have hup1 := staticPotential_le_string (g := g) (t := t) hd hg hM hv0 hv ht hsmall hε x y
  have hup2 := staticPotential_le_broken (g := g) (t := t) (x := x) (y := y) (x' := x) (y' := y)
    (l := 0) hd hg hM hv0 hv ht hsmall hε (by rw [vacuum, hx]; decide) (by rw [vacuum, hy]; decide)
    fun w ↦ by simp
  have h1 : min D (2 * M) * (1 - η) ≤ min ((g ^ 2 / 2 - 48 * C * v) * sumDist x y) (2 * M) := by
    refine le_min ?_ ?_
    · refine (mul_le_mul_of_nonneg_right (min_le_left _ _) (by linarith)).trans_eq ?_
      rw [hD, hη]
      field_simp
      ring
    · have h2 : 0 ≤ min D (2 * M) := le_min hD0 (by linarith)
      exact (mul_le_of_le_one_right h2 (by linarith)).trans (min_le_right _ _)
  have h2 : 4 / 3 * ε ^ 2 ≤ η := by nlinarith
  have h3 : 8 * d * ε * v ≤ 32 * C * v := by
    refine mul_le_mul_of_nonneg_right ?_ hv0
    have h4 : (d : ℝ) ≤ C := by
      rw [hC]
      nlinarith
    nlinarith
  rw [abs_le]
  constructor
  · linarith
  · rcases le_total D (2 * M) with h5 | h5
    · rw [min_eq_left h5]
      have h6 : g ^ 2 / 2 * (1 + 4 / 3 * ε ^ 2) * sumDist x y = D * (1 + 4 / 3 * ε ^ 2) := by
        rw [hD]
        ring
      have h7 := mul_le_mul_of_nonneg_left h2 hD0
      have h8 : 0 ≤ 32 * C * v := by positivity
      linarith
    · rw [min_eq_right h5]
      have h7 : 0 ≤ η * (2 * M) := by positivity
      simp only [Pi.zero_apply, Int.cast_zero] at hup2
      norm_num at hup2
      linarith

end StaggeredQED

end LGT
