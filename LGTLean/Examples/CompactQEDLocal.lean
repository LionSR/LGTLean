/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CompactQEDTrotter
import LGTLean.Reduction.LinkNet
import LGTLean.Reduction.LocalCircuit

/-!
# Compact QED: local observables on finite registers, independently of the volume

The Kogut–Susskind Hamiltonian of compact QED on an arbitrary finite lattice is
`H = (g²/2) Σ_e l_e² - (1/(2g²)) Σ_p (U_p + U_p†)`, with integer fluxes `l_e` and no truncation.
Let every link lie in at most `n` plaquettes and every plaquette have at most `q` links. Let `u(t)`
solve the Schrödinger equation, starting from a state with fluxes `|l_e| < a`, for example the
strong-coupling vacuum `l = 0` with `a = 1`, and let `O` be a bounded operator on the links of a
set `Y` (`LGT.FluxTail.linkNet`).

A simulator with the levels `|l_e| < a + D + 1` for every link has the Hamiltonian
`T = Σ_e (g²/2) l_e² 1_{|l_e| < a + D + 1} + Σ_p P_p (h_p + N_p) P_p`, where `h_p` is the plaquette
term, `P_p` restricts the fluxes of the links of `p` to the levels, and `N_p` is an error of the
plaquette term: any self-adjoint operator on the links of `p` with `‖N_p‖ ≤ δ`. It need not be gauge
invariant. Then the expectation value of `O` at the time `t` in the simulator differs from that of
the untruncated theory by at most `‖O‖ ‖u(0)‖²` times

`2 √(2|Y|) e^{w - D} + |t| n |Y| (8 (√q/g²) e^{2 (nq)³ (1/g² + δ) |t| + (w - D)/2}
  + 2 δ e^{2 (nq)² (1/g² + δ) |t|})`, `w = sinh(1) n q |t| / g²`

(`LGT.CompactQED.norm_local_observable_sub_le`). **The number of links and plaquettes of the lattice
does not enter.** Without errors, `δ = 0`, the accuracy `ε` is reached with

`D ≥ (4 (nq)³ + 2 nq) |t| / g² + 2 log(1 + κ/ε)`, `κ = 2 √(2|Y|) + 8 n |Y| √q |t| / g²`

(`LGT.CompactQED.norm_local_observable_sub_le_of_register`), a number of levels for each link that
is the same for every size of the lattice.

The same holds for a digital simulation: with these levels, the number of steps of the first-order
product formula for a given accuracy does not depend on the size of the lattice either
(`LGT.CompactQED.norm_local_observable_sub_circuit_le_of_register`).

The constants are those of the proof and are not optimized; in a lattice of dimension `d` the
number of plaquettes at distance `r` grows as `r^{d-1}` and not exponentially, which this bound does
not use.

Source of the Hamiltonian: arXiv:1503.02312, `eq:abKS` (line 726). The bound is the library's own;
see `LGTLean/Reduction/LocalTruncation.lean` for its relation to the literature.

## Main definitions

* `LGT.CompactQED.plaquetteLinks` — the links of a plaquette.

## Main results

* `LGT.CompactQED.isLocalHop` — the Hamiltonian is local in the net of the links.
* `LGT.CompactQED.norm_local_observable_sub_le` — **local observables of a truncated and noisy
  simulator**.
* `LGT.CompactQED.norm_local_observable_sub_le_of_register` — the number of levels for a given
  accuracy.
* `LGT.CompactQED.norm_local_observable_sub_circuit_le_of_register` — **the number of levels and of
  steps of a digital simulation**.
-/

open scoped ComplexConjugate lp

noncomputable section

namespace LGT

namespace CompactQED

open Finset FluxTail ManyBody UniformTrotter

variable {V E : Type*} [Fintype E] [DecidableEq E] {Λ : Lattice V E}
  {P : Type*} [Fintype P] {plaq : P → Σ x : V, Λ.Path x x} {g : ℝ} {n q : ℕ}

/-- The links of a plaquette. -/
def plaquetteLinks (plaq : P → Σ x : V, Λ.Path x x) (p : P) : Finset E :=
  univ.filter fun e ↦ (plaq p).2.flow e ≠ 0

omit [Fintype P] in
theorem mem_plaquetteLinks {p : P} {e : E} : e ∈ plaquetteLinks plaq p ↔ (plaq p).2.flow e ≠ 0 := by
  simp [plaquetteLinks]

omit [Fintype P] in
theorem flow_eq_zero {p : P} {e : E} (he : e ∉ plaquetteLinks plaq p) : (plaq p).2.flow e = 0 := by
  simpa [plaquetteLinks] using he

omit [Fintype P] in
/-- **The Hamiltonian of compact QED is local** in the net of the bounded operators on the links. -/
theorem isLocalHop (hflow : ∀ p e, |(plaq p).2.flow e| ≤ 1) :
    IsLocalHop (linkNet E) (hopData Λ plaq g) (fun e l ↦ l e) (fun _ z ↦ g ^ 2 / 2 * (z : ℝ) ^ 2)
      (plaquetteLinks plaq) where
  diag_eq l := by
    change g ^ 2 / 2 * ∑ e, (l e : ℝ) ^ 2 = _
    rw [mul_sum]
  abs_sub_le p e l := by
    change |l e + (plaq p).2.flow e - l e| ≤ 1
    rw [add_sub_cancel_left]
    exact hflow p e
  eq_of_notMem p e he l := by
    change l e + (plaq p).2.flow e = l e
    rw [flow_eq_zero he, add_zero]
  mulOp_mem Y G C hG h := by
    refine mem_linkRegion.2 ⟨fun G' C' hG' _ ↦ commute_mulOp _ _ _ _, fun v hv ↦ ?_⟩
    refine ContinuousLinearMap.ext fun ψ ↦ lp.ext <| funext fun l ↦ ?_
    change shift v (mulOp G C hG ψ) l = mulOp G C hG (shift v ψ) l
    rw [shift_apply, mulOp_apply, mulOp_apply, shift_apply, translate_eq_add,
      h (l + v) l fun e he ↦ by rw [Pi.add_apply, hv e he, add_zero]]
  hop_mem p := by
    refine mem_linkRegion.2 ⟨fun G C hG h ↦ ?_, fun v _ ↦ ?_⟩
    · have h1 : ∀ l, G (l + (plaq p).2.flow) = G l := fun l ↦ h _ _ fun e he ↦ by
        rw [Pi.add_apply, flow_eq_zero he, add_zero]
      have h2 : ∀ l, G (l + -(plaq p).2.flow) = G l := fun l ↦ h _ _ fun e he ↦ by
        rw [Pi.add_apply, Pi.neg_apply, flow_eq_zero he, neg_zero, add_zero]
      refine ContinuousLinearMap.ext fun ψ ↦ lp.ext <| funext fun l ↦ ?_
      change mulOp G C hG (hop _ p ψ) l = hop _ p (mulOp G C hG ψ) l
      rw [mulOp_apply, FluxTail.hop_apply, FluxTail.hop_apply, mulOp_apply, mulOp_apply]
      simp only [hopData, Equiv.coe_addRight, Equiv.addRight_symm, h1, h2]
      ring
    · refine ContinuousLinearMap.ext fun ψ ↦ lp.ext <| funext fun l ↦ ?_
      change shift v (hop _ p ψ) l = hop _ p (shift v ψ) l
      rw [shift_apply, FluxTail.hop_apply, FluxTail.hop_apply, shift_apply, shift_apply]
      simp only [translate_eq_add]
      simp only [hopData, Equiv.coe_addRight, Equiv.addRight_symm, add_right_comm]

omit [Fintype P] in
theorem card_plaquetteLinks_le (hq : ∀ p, (plaq p).2.length ≤ q) (p : P) :
    (plaquetteLinks plaq p).card ≤ q := by
  have h1 : ((plaquetteLinks plaq p).card : ℤ) ≤ ∑ e, |(plaq p).2.flow e| := by
    rw [plaquetteLinks, ← sum_boole]
    refine sum_le_sum fun e _ ↦ ?_
    split_ifs with h
    · exact Int.one_le_abs h
    · exact abs_nonneg _
  have h2 : ((plaquetteLinks plaq p).card : ℤ) ≤ q :=
    h1.trans (((plaq p).2.sum_abs_flow_le_length).trans (by exact_mod_cast hq p))
  exact_mod_cast h2

theorem card_filter_mem_plaquetteLinks_le
    (hn : ∀ e, (univ.filter fun p ↦ (plaq p).2.flow e ≠ 0).card ≤ n) (e : E) :
    (univ.filter fun p ↦ e ∈ plaquetteLinks plaq p).card ≤ n := by
  simpa only [mem_plaquetteLinks] using hn e

omit [Fintype P] in
theorem two_mul_bound_le (p : P) : 2 * |(hopData Λ plaq g).bound p| ≤ 1 / g ^ 2 := by
  refine le_of_eq ?_
  change 2 * |(g ^ 2)⁻¹ / 2| = 1 / g ^ 2
  rw [abs_of_nonneg (by positivity)]
  ring

/-- **Local observables of a truncated and noisy simulator of compact QED.** Let `u' = -i H u` for
the Kogut–Susskind Hamiltonian of compact QED on a finite lattice, with no truncation of the fluxes,
let `u(0)` be supported on `|l_e| < a`, let every link lie in at most `n` plaquettes, each passing
it at most once, and let the plaquettes have at most `q` links. Let `T` be the simulator with the
levels `|l_e| < a + D + 1` and errors `N_p` of the plaquette terms, self-adjoint operators on the
links of `p` with `‖N_p‖ ≤ δ`. Then for every bounded operator `O` on the links of `Y`, with
`w = sinh(1) n q |t| / g²`,

`|⟨u(t), O u(t)⟩ - ⟨u(0), e^{itT} O_M e^{-itT} u(0)⟩| ≤ ‖O‖ ‖u(0)‖² (2 √(2|Y|) e^{w - D} +
  |t| n |Y| (8 (√q/g²) e^{2 (nq)³ (1/g² + δ) |t| + (w - D)/2} + 2 δ e^{2 (nq)² (1/g² + δ) |t|}))`.

The size of the lattice does not enter. -/
theorem norm_local_observable_sub_le (hflow : ∀ p e, |(plaq p).2.flow e| ≤ 1)
    (hn : ∀ e, (univ.filter fun p ↦ (plaq p).2.flow e ≠ 0).card ≤ n)
    (hq : ∀ p, (plaq p).2.length ≤ q) {N : P → ℓ²(E → ℤ, ℂ) →L[ℂ] ℓ²(E → ℤ, ℂ)}
    (hN : ∀ p, N p ∈ (linkNet E).region (plaquetteLinks plaq p)) (hNs : ∀ p, IsSelfAdjoint (N p))
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : ∀ p, ‖N p‖ ≤ δ) {u h : ℝ → ℓ²(E → ℤ, ℂ)}
    (hu : ∀ t, HasDerivAt u (-Complex.I • h t) t)
    (hh : ∀ t l, h t l = (hopData Λ plaq g).act (u t) l) {a : ℕ}
    (h0 : ∀ e l, (a : ℤ) ≤ |l e| → u 0 l = 0) (D : ℕ) {Y : Finset E}
    {O : ℓ²(E → ℤ, ℂ) →L[ℂ] ℓ²(E → ℤ, ℂ)} (hO : O ∈ (linkNet E).region Y) (t : ℝ) :
    ‖inner ℂ (u t) (O (u t)) - inner ℂ (u 0)
        (conjEvolution (simulator (isLocalHop (g := g) hflow) hN (a + D + 1)) t
          (cut (localBox (fun e l ↦ l e) Y (a + D + 1)) * O *
            cut (localBox (fun e l ↦ l e) Y (a + D + 1))) (u 0))‖ ≤
      ‖O‖ * ‖u 0‖ ^ 2 *
        (2 * √(2 * Y.card) * Real.exp (Real.sinh 1 * (n * q) * (1 / g ^ 2) * |t| - D) +
          |t| * (n * Y.card) *
            (8 * (1 / g ^ 2) * √q * Real.exp (2 * (n * q) ^ 3 * (1 / g ^ 2 + δ) * |t| +
                (Real.sinh 1 * (n * q) * (1 / g ^ 2) * |t| - D) / 2) +
              2 * δ * Real.exp (2 * (n * q) ^ 2 * (1 / g ^ 2 + δ) * |t|))) := by
  have h1 := norm_local_observable_sub_le_of_sparse (isLocalHop (g := g) hflow) hN hNs
    (J := 1 / g ^ 2) two_mul_bound_le hδ0 (by positivity) hδ (card_filter_mem_plaquetteLinks_le hn)
    (card_plaquetteLinks_le hq) hu hh h0 D hO t
  rwa [mul_comm (q : ℝ) n, mul_comm (Y.card : ℝ) n] at h1

/-- **The number of levels for a given accuracy does not depend on the volume.** In the situation of
`LGT.CompactQED.norm_local_observable_sub_le` without errors of the terms, let `ε > 0` and

`D ≥ (4 (nq)³ + 2 nq) |t| / g² + 2 log(1 + κ/ε)`, `κ = 2 √(2|Y|) + 8 n |Y| √q |t| / g²`.

Then the simulator with the levels `|l_e| < a + D + 1` for every link reproduces the expectation
value of `O` up to `ε ‖O‖ ‖u(0)‖²`. -/
theorem norm_local_observable_sub_le_of_register (hflow : ∀ p e, |(plaq p).2.flow e| ≤ 1)
    (hn : ∀ e, (univ.filter fun p ↦ (plaq p).2.flow e ≠ 0).card ≤ n)
    (hq : ∀ p, (plaq p).2.length ≤ q) {u h : ℝ → ℓ²(E → ℤ, ℂ)}
    (hu : ∀ t, HasDerivAt u (-Complex.I • h t) t)
    (hh : ∀ t l, h t l = (hopData Λ plaq g).act (u t) l) {a : ℕ}
    (h0 : ∀ e l, (a : ℤ) ≤ |l e| → u 0 l = 0) {Y : Finset E}
    {O : ℓ²(E → ℤ, ℂ) →L[ℂ] ℓ²(E → ℤ, ℂ)} (hO : O ∈ (linkNet E).region Y) (t : ℝ) {ε : ℝ}
    (hε : 0 < ε) {D : ℕ} (hD : (4 * (n * q) ^ 3 + 2 * (n * q)) * (|t| / g ^ 2) + 2 * Real.log
      (1 + (2 * √(2 * Y.card) + 8 * (n * Y.card) * √q * (|t| / g ^ 2)) / ε) ≤ D) :
    ‖inner ℂ (u t) (O (u t)) - inner ℂ (u 0)
        (conjEvolution (simulator (isLocalHop (g := g) hflow)
            (N := fun _ ↦ 0) (fun _ ↦ zero_mem _) (a + D + 1)) t
          (cut (localBox (fun e l ↦ l e) Y (a + D + 1)) * O *
            cut (localBox (fun e l ↦ l e) Y (a + D + 1))) (u 0))‖ ≤
      ε * (‖O‖ * ‖u 0‖ ^ 2) := by
  refine FluxTail.norm_local_observable_sub_le_of_register (isLocalHop (g := g) hflow)
    (J := 1 / g ^ 2) two_mul_bound_le (by positivity) (card_filter_mem_plaquetteLinks_le hn)
    (card_plaquetteLinks_le hq) hu hh h0 hO t hε (le_trans (le_of_eq ?_) hD)
  rw [mul_comm (q : ℝ) n, mul_comm (Y.card : ℝ) n, one_div_mul_eq_div]

/-! ### Digital simulation -/

/-- **One step of the circuit for compact QED** on the registers `|l_e| < M`: the electric phase of
every link and one gate `e^{-iτ P_p h_p P_p}` for every plaquette, in the order of the list `l`. -/
def localCircuit (Λ : Lattice V E) (plaq : P → Σ x : V, Λ.Path x x) (g : ℝ) (M : ℕ) (l : List P)
    (τ : ℝ) : ℓ²(E → ℤ, ℂ) →L[ℂ] ℓ²(E → ℤ, ℂ) :=
  circuit (hopData Λ plaq g) (fun e l ↦ l e) (fun _ z ↦ g ^ 2 / 2 * (z : ℝ) ^ 2)
    (plaquetteLinks plaq) M l τ

/-- **The digital simulation of a local observable of compact QED: the number of levels of a link
and the number of steps do not depend on the volume.** Let `u' = -i H u` for the untruncated
Kogut–Susskind Hamiltonian on a finite lattice, let `u(0)` be supported on `|l_e| < a`, let every
link lie in at most `n` plaquettes, each passing it at most once, and let the plaquettes have at
most `q` links. For `t ≥ 0` and `ε > 0` let

`D ≥ (4 (qn)³ + 2 qn) t / g² + 2 log(1 + κ/ε)`, `κ = 2 √(2|Y|) + 8 n |Y| √q t / g²`, and
`r ≥ t² |Y| n (4 q n / g⁴ + q M) e^{4 (qn)² t / g²} / ε`, `r ≥ 1`, `M = a + D + 1`.

Then `r` steps of the circuit on the registers `|l_e| < M`, with the plaquette gates in any order,
reproduce the expectation value of a bounded operator `O` on the links of `Y` at the time `t` up to
`2 ε ‖O‖ ‖u(0)‖²`. -/
theorem norm_local_observable_sub_circuit_le_of_register
    (hflow : ∀ p e, |(plaq p).2.flow e| ≤ 1)
    (hn : ∀ e, (univ.filter fun p ↦ (plaq p).2.flow e ≠ 0).card ≤ n)
    (hq : ∀ p, (plaq p).2.length ≤ q) {u h : ℝ → ℓ²(E → ℤ, ℂ)}
    (hu : ∀ t, HasDerivAt u (-Complex.I • h t) t)
    (hh : ∀ t l, h t l = (hopData Λ plaq g).act (u t) l) {a : ℕ}
    (h0 : ∀ e l, (a : ℤ) ≤ |l e| → u 0 l = 0) {Y : Finset E}
    {O : ℓ²(E → ℤ, ℂ) →L[ℂ] ℓ²(E → ℤ, ℂ)} (hO : O ∈ (linkNet E).region Y) {l : List P}
    (hl : l.Nodup) (hl' : ∀ p, p ∈ l) {t ε : ℝ} (ht : 0 ≤ t) (hε : 0 < ε) {D : ℕ}
    (hD : (4 * (q * n) ^ 3 + 2 * (q * n)) * (1 / g ^ 2 * t) + 2 * Real.log
      (1 + (2 * √(2 * Y.card) + 8 * (Y.card * n) * √q * (1 / g ^ 2 * t)) / ε) ≤ D)
    {r : ℕ} (hr1 : 1 ≤ r) (hr : t ^ 2 * (Y.card * n) * (4 * (q * n) * (1 / g ^ 2) ^ 2 +
      1 / g ^ 2 * (q * (g ^ 2 * (a + D + 1 : ℕ)))) *
        Real.exp (4 * (q * n) ^ 2 * (1 / g ^ 2) * t) / ε ≤ r) :
    ‖inner ℂ (u t) (O (u t)) -
        inner ℂ ((localCircuit Λ plaq g (a + D + 1) l (t / r) ^ r) (u 0))
          ((cut (localBox (fun e (l : E → ℤ) ↦ l e) Y (a + D + 1)) * O *
              cut (localBox (fun e (l : E → ℤ) ↦ l e) Y (a + D + 1)))
            ((localCircuit Λ plaq g (a + D + 1) l (t / r) ^ r) (u 0)))‖ ≤
      2 * ε * (‖O‖ * ‖u 0‖ ^ 2) :=
  FluxTail.norm_local_observable_sub_circuit_le_of_register (isLocalHop (g := g) hflow)
    (J := 1 / g ^ 2) two_mul_bound_le (by positivity) (card_filter_mem_plaquetteLinks_le hn)
    (card_plaquetteLinks_le hq) hu hh h0 (by positivity)
    (fun _ _ _ hz hz' hzz ↦ abs_sq_sub_sq_le g hz hz' hzz) hO hl hl' ht hε hD hr1 hr

end CompactQED

end LGT
