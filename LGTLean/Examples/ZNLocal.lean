/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CompactQEDLocal
import LGTLean.Models.PureFlux.ZNLimit
import LGTLean.Reduction.LocalComparison
import Mathlib.Data.ZMod.ValMinAbs

/-!
# `ℤ_N` in place of `U(1)`: local observables, independently of the volume

`LGTLean/Models/PureFlux/ZNLimit.lean` fixes the scaling `λ = g² N² / (4π²)` with which the `ℤ_N` gauge
theory of Horn tends to compact QED, and proves the convergence of the spectra on a finite lattice,
with errors that grow with the lattice. This file compares the dynamics of local observables. Let
`u` solve the Schrödinger equation of the untruncated Kogut–Susskind Hamiltonian on a finite
lattice, with `u(0)` supported on the fluxes `|l_e| < a`, and let `v` solve that of the `ℤ_N`
theory, with the same initial state, the fluxes read modulo `N`. For observables `O`, `O_N` on the
links of `Y` with the same matrix elements between small fluxes,

`|⟨u(t), O u(t)⟩ - ⟨v(t), O_N v(t)⟩| ≤ ε (2 ‖O‖ + ‖O_N‖) ‖u(0)‖²` as soon as `N ≥ 2 M` and

`N² ≥ (π²/6) M⁴ g² max(g², 2 |t| |Y| (n + 1) e^{4 b² |t| / g²} / ε)`,

`M = a + D + 1`, `D ≥ (4 b³ + 2 b) (2/g²) |t| + 2 log(1 + κ/ε)`, `b = q (n + 1)`, where every link
lies in at most `n` plaquettes with at most `q` links each
(`LGT.ZNLimit.norm_local_observable_sub_le`). **The order `N` of the group does not depend on the
size of the lattice.** For a given time and coupling, `N = O(ε^{-1/2} log(1/ε)²)`.

The source states that the `ℤ_N` theory "will correspond" to compact QED for `N → ∞`; the bound is
the library's own. The constants are those of the proof and are not optimized; in a lattice of
dimension `d` the exponential in `|t|` is not the true growth.

Two facts enter. The fluxes of a state that starts with small fluxes grow at a finite speed in both
theories; in the `ℤ_N` theory the distance of the flux from zero on the circle `ℤ_N` plays the role
of `|l_e|`, and it too changes by at most one in a hop, also where the fluxes wrap around. And both
theories agree with the same truncated theory at small fluxes, up to the error
`g² (2π/N)² M⁴ / 24` of the electric energy of a link, which enters as an error of a local term.

Source of the two Hamiltonians: arXiv:1503.02312, `eq:abKS` (line 726) and lines 864–866.

## Main definitions

* `LGT.ZNLimit.hopDataZN` — the `ℤ_N` theory as a diagonal operator plus shifts.

## Main results

* `LGT.ZNLimit.hamiltonianZN_apply` — the action on functions of the flux.
* `LGT.ZNLimit.norm_local_observable_sub_le` — **the order of the group for a given accuracy does
  not depend on the volume**.
-/

open scoped ComplexConjugate lp

noncomputable section

namespace LGT

namespace ZNLimit

open Finset FluxTail Real
open LGT.PeriodicAverage (flow)

variable {V E : Type*} [Fintype E] [DecidableEq E] {Λ : Lattice V E} {P : Type*}
  {plaq : P → Σ x : V, Λ.Path x x} {g : ℝ} {n q N : ℕ}

/-! ### The `ℤ_N` theory -/

variable (Λ plaq) in
omit [DecidableEq E] in
/-- **The `ℤ_N` theory in the flux basis**, with the scaling `λ = g²/δ²`, `δ = 2π/N`: the electric
energy `λ Σ_e (1 - cos(δ l_e))` and, for every plaquette, the shift of the fluxes modulo `N` by the
flow of its loop with coefficient `-1/(2g²)`. -/
def hopDataZN (N : ℕ) (g : ℝ) : HopData (E → ZMod N) P where
  diag l := coupling N g * ∑ e, (1 - cos (2 * π / N * (l e).val))
  perm p := Equiv.addRight (reduce E N (plaq p).2.flow)
  coeff _ _ := ((-((g ^ 2)⁻¹ / 2) : ℝ) : ℂ)
  bound _ := (g ^ 2)⁻¹ / 2
  norm_coeff_le _ _ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]

/-- **The Hamiltonian on functions of the flux**: on finitely supported functions, the `ℤ_N`
Hamiltonian of the library plus the constant `λ |E|` is the operator of `LGT.ZNLimit.hopDataZN`. -/
theorem hamiltonianZN_apply [Fintype V] [DecidableEq V] [Fintype P] (N : ℕ) (g : ℝ)
    (y : (E → ZMod N) →₀ ℂ) (l : E → ZMod N) :
    hamiltonianZN Λ plaq N (coupling N g) (g ^ 2)⁻¹ y l +
      ((coupling N g * Fintype.card E : ℝ) : ℂ) * y l = (hopDataZN Λ plaq N g).act y l := by
  rw [hamiltonianZN_eq, HopData.act]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply, Finsupp.add_apply,
    Finsupp.smul_apply, Finsupp.finsetSum_apply, diagEnd_apply, CompactQED.raise_apply,
    CompactQED.lower_apply, hopDataZN, smul_eq_mul, Equiv.coe_addRight, Equiv.addRight_symm,
    Complex.conj_ofReal]
  rw [add_right_comm]
  congr 1
  · rw [← add_mul, ← Complex.ofReal_add, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul,
      mul_one]
    congr 2
    ring
  · exact Finset.sum_congr rfl fun p _ ↦ by rw [← sub_eq_add_neg]; ring

/-- The distance of the flux of a link from zero on the circle `ℤ_N`. -/
def fluxDist (N : ℕ) (e : E) (l : E → ZMod N) : ℤ :=
  |(l e).valMinAbs|

/-- The electric energy of a link of the `ℤ_N` theory. -/
def linkElectricZN (N : ℕ) (g : ℝ) (_ : E) (z : ℤ) : ℝ :=
  coupling N g * (1 - cos (2 * π / N * z))

omit [Fintype E] [DecidableEq E] in
theorem linkElectricZN_fluxDist [NeZero N] (e : E) (l : E → ZMod N) :
    linkElectricZN N g e (fluxDist N e l) = coupling N g * (1 - cos (2 * π / N * (l e).val)) := by
  have h1 := cos_val_intCast (N := N) (l e).valMinAbs
  rw [ZMod.coe_valMinAbs] at h1
  rw [linkElectricZN, h1, fluxDist, Int.cast_abs, ← abs_of_nonneg (by positivity : 0 ≤ 2 * π / N),
    ← abs_mul, cos_abs, abs_of_nonneg (by positivity)]

omit [Fintype E] [DecidableEq E] in
theorem abs_fluxDist_add_sub_le [NeZero N] (e : E) (l : E → ZMod N) {w : E → ℤ} (hw : |w e| ≤ 1) :
    |fluxDist N e (l + reduce E N w) - fluxDist N e l| ≤ 1 := by
  have h1 : ((w e : ℤ) : ZMod N).valMinAbs.natAbs ≤ 1 := by
    have h1 : (1 : ZMod N).valMinAbs.natAbs ≤ 1 := by
      rw [ZMod.valMinAbs_natAbs_eq_min, ZMod.val_one_eq_one_mod]
      exact (min_le_left _ _).trans (Nat.mod_le _ _)
    have h2 := abs_le.1 hw
    rcases (by omega : w e = -1 ∨ w e = 0 ∨ w e = 1) with h | h | h
    · rwa [h, Int.cast_neg, ZMod.natAbs_valMinAbs_neg, Int.cast_one]
    · simp [h]
    · rwa [h, Int.cast_one]
  have h2 := ZMod.natAbs_valMinAbs_add_le (l e) ((w e : ℤ) : ZMod N)
  have h3 := ZMod.natAbs_valMinAbs_add_le (l e + ((w e : ℤ) : ZMod N)) (-((w e : ℤ) : ZMod N))
  rw [add_neg_cancel_right] at h3
  have h4 := ZMod.natAbs_valMinAbs_neg ((w e : ℤ) : ZMod N)
  have h5 := Int.natAbs_add_le (l e).valMinAbs ((w e : ℤ) : ZMod N).valMinAbs
  have h6 := Int.natAbs_add_le (l e + ((w e : ℤ) : ZMod N)).valMinAbs
    (-((w e : ℤ) : ZMod N)).valMinAbs
  rw [fluxDist, fluxDist, Pi.add_apply, reduce_apply, Int.abs_eq_natAbs (l e).valMinAbs,
    Int.abs_eq_natAbs (l e + ((w e : ℤ) : ZMod N)).valMinAbs, abs_le]
  constructor <;> omega

/-- **The `ℤ_N` theory is local** in the net of the operators on the links, with the distance of the
flux from zero as the level of a link. -/
theorem isLocalHopZN [NeZero N] (hflow : ∀ p e, |(plaq p).2.flow e| ≤ 1) :
    IsLocalHop (linkNet E (ZMod N)) (hopDataZN Λ plaq N g) (fluxDist N) (linkElectricZN N g)
      (CompactQED.plaquetteLinks plaq) where
  diag_eq l := by
    change coupling N g * ∑ e, (1 - cos (2 * π / N * (l e).val)) = _
    rw [mul_sum]
    exact sum_congr rfl fun e _ ↦ (linkElectricZN_fluxDist e l).symm
  abs_sub_le p e l := abs_fluxDist_add_sub_le e l (hflow p e)
  eq_of_notMem p e he l := by
    change |((l e + ((plaq p).2.flow e : ZMod N))).valMinAbs| = |(l e).valMinAbs|
    rw [CompactQED.flow_eq_zero he, Int.cast_zero, add_zero]
  mulOp_mem Y G C hG h := mulOp_mem_linkRegion hG fun x y hxy ↦ h x y fun e he ↦ by
    rw [fluxDist, fluxDist, show x e = y e from hxy e he]
  hop_mem p := hopOp_addRight_add_adjoint_mem_linkRegion _
    ((hopDataZN Λ plaq N g).norm_coeff_le p 0) fun e he ↦ by
      rw [FluxConfig.pi_flux, AddMonoidHom.id_apply, reduce_apply,
        CompactQED.flow_eq_zero he, Int.cast_zero]

/-! ### The small fluxes of the two theories -/

omit [Fintype E] [DecidableEq E] in
theorem valMinAbs_intCast_of_abs_lt [NeZero N] {M : ℕ} (hM : 2 * M ≤ N) {z : ℤ}
    (hz : |z| < (M : ℤ)) : ((z : ℤ) : ZMod N).valMinAbs = z := by
  refine (ZMod.valMinAbs_spec _ _).2 ⟨rfl, ?_⟩
  obtain ⟨h1, h2⟩ := abs_lt.1 hz
  constructor <;> omega

omit [DecidableEq E] in
theorem image_reduce_localBox [NeZero N] {M : ℕ} (hM : 2 * M ≤ N) :
    reduce E N '' localBox (fun e (l : E → ℤ) ↦ l e) univ M = localBox (fluxDist N) univ M := by
  ext y
  constructor
  · rintro ⟨l, hl, rfl⟩ e he
    rw [fluxDist, reduce_apply, valMinAbs_intCast_of_abs_lt hM (hl e he), abs_abs]
    exact hl e he
  · intro hy
    refine ⟨fun e ↦ (y e).valMinAbs, fun e he ↦ ?_, funext fun e ↦ ZMod.coe_valMinAbs _⟩
    have := hy e he
    rwa [fluxDist, abs_abs] at this

omit [DecidableEq E] in
theorem injOn_reduce_localBox {M : ℕ} (hM : 2 * M ≤ N) :
    Set.InjOn (reduce E N) (localBox (fun e (l : E → ℤ) ↦ l e) univ M) := fun l hl l' hl' h ↦ by
  refine (reduce_eq_reduce_iff fun e ↦ ?_).1 h
  have h1 : -(M : ℤ) < l e ∧ l e < M := abs_lt.1 (hl e (mem_univ e))
  have h2 : -(M : ℤ) < l' e ∧ l' e < M := abs_lt.1 (hl' e (mem_univ e))
  rw [abs_lt]
  constructor <;> omega

/-- **The plaquette terms agree at small fluxes**: they have the same matrix elements between fluxes
smaller than `N / 2`. -/
theorem kernel_hop_reduce {M : ℕ} (hM : 2 * M ≤ N) (hflow : ∀ p e, |(plaq p).2.flow e| ≤ 1) (p : P)
    {x z : E → ℤ} (hx : x ∈ localBox (fun e (l : E → ℤ) ↦ l e) univ M)
    (hz : z ∈ localBox (fun e (l : E → ℤ) ↦ l e) univ M) :
    kernel (hop (hopDataZN Λ plaq N g) p) (reduce E N x) (reduce E N z) =
      kernel (hop (CompactQED.hopData Λ plaq g) p) x z := by
  have h1 : ∀ w : E → ℤ, (∀ e, |w e| ≤ 1) →
      (lp.single 2 (reduce E N z) (1 : ℂ) : ℓ²(E → ZMod N, ℂ)) (reduce E N x + reduce E N w) =
        (lp.single 2 z (1 : ℂ) : ℓ²(E → ℤ, ℂ)) (x + w) := fun w hw ↦ by
    have h2 : reduce E N x + reduce E N w = reduce E N z ↔ x + w = z := by
      rw [← map_add]
      refine reduce_eq_reduce_iff fun e ↦ ?_
      have h3 : -(M : ℤ) < x e ∧ x e < M := abs_lt.1 (hx e (mem_univ e))
      have h4 : -(M : ℤ) < z e ∧ z e < M := abs_lt.1 (hz e (mem_univ e))
      have h5 := abs_le.1 (hw e)
      rw [Pi.add_apply, abs_lt]
      constructor <;> omega
    by_cases h : x + w = z
    · rw [h2.2 h, h, lp.single_apply_self, lp.single_apply_self]
    · rw [lp.single_apply_ne _ _ _ h, lp.single_apply_ne _ _ _ fun h' ↦ h (h2.1 h')]
  rw [kernel, kernel, FluxTail.hop_apply, FluxTail.hop_apply]
  simp only [hopDataZN, CompactQED.hopData, Equiv.coe_addRight, Equiv.addRight_symm, ← map_neg]
  rw [h1 _ (hflow p), h1 (-(plaq p).2.flow) fun e ↦ by
    rw [Pi.neg_apply, abs_neg]
    exact hflow p e]

/-! ### Local observables -/

/-- **The order of the group for a given accuracy does not depend on the volume.** Let `u` solve
`u' = -i H u` for the untruncated Kogut–Susskind Hamiltonian of compact QED on a finite lattice,
with `u(0)` supported on `|l_e| < a`, and let `v` solve the Schrödinger equation of the `ℤ_N`
theory with `λ = g² N² / (4π²)` and the same initial state. Let every link lie in at most `n`
plaquettes, each passing it at most once, and let the plaquettes have at most `q` links. Let
`b = q (n + 1)`, `M = a + D + 1`,

`D ≥ (4 b³ + 2 b) (2/g²) |t| + 2 log(1 + κ/ε)`, `κ = 2 √(2|Y|) + 8 |Y| (n + 1) √q (2/g²) |t|`,

`N ≥ 2 M`, `N² ≥ (π²/6) g⁴ M⁴` and `N² ≥ (π²/6) g² M⁴ · 2 |t| |Y| (n + 1) e^{4 b² |t|/g²} / ε`.

Then the expectation values at the time `t` of two operators `O`, `O_N` on the links of `Y` with the
same matrix elements between fluxes `|l_e| < M` differ by at most `ε (2 ‖O‖ + ‖O_N‖) ‖u(0)‖²`. -/
theorem norm_local_observable_sub_le [Fintype P] [NeZero N] (hg : g ≠ 0)
    (hflow : ∀ p e, |(plaq p).2.flow e| ≤ 1)
    (hn : ∀ e, (univ.filter fun p ↦ (plaq p).2.flow e ≠ 0).card ≤ n) (hq1 : 1 ≤ q)
    (hq : ∀ p, (plaq p).2.length ≤ q) {u h : ℝ → ℓ²(E → ℤ, ℂ)}
    (hu : ∀ t, HasDerivAt u (-Complex.I • h t) t)
    (hh : ∀ t l, h t l = (CompactQED.hopData Λ plaq g).act (u t) l) {v k : ℝ → ℓ²(E → ZMod N, ℂ)}
    (hv : ∀ t, HasDerivAt v (-Complex.I • k t) t)
    (hk : ∀ t l, k t l = (hopDataZN Λ plaq N g).act (v t) l) {a : ℕ}
    (h0 : ∀ e l, (a : ℤ) ≤ |l e| → u 0 l = 0)
    (h0' : ∀ e (l : E → ZMod N), (a : ℤ) ≤ |(l e).valMinAbs| → v 0 l = 0)
    (huv : ∀ l : E → ℤ, (∀ e, |l e| < a) → v 0 (reduce E N l) = u 0 l) {D : ℕ}
    {Y : Finset E} {O : ℓ²(E → ℤ, ℂ) →L[ℂ] ℓ²(E → ℤ, ℂ)} (hO : O ∈ (linkNet E ℤ).region Y)
    {O' : ℓ²(E → ZMod N, ℂ) →L[ℂ] ℓ²(E → ZMod N, ℂ)} (hO' : O' ∈ (linkNet E (ZMod N)).region Y)
    (hOO' : ∀ x z : E → ℤ, (∀ e, |x e| < (a + D + 1 : ℕ)) → (∀ e, |z e| < (a + D + 1 : ℕ)) →
      kernel O' (reduce E N x) (reduce E N z) = kernel O x z) (t : ℝ) {ε : ℝ} (hε : 0 < ε)
    (hD : (4 * (q * (n + 1 : ℕ)) ^ 3 + 2 * (q * (n + 1 : ℕ))) * (2 / g ^ 2 * |t|) + 2 * Real.log
      (1 + (2 * √(2 * Y.card) + 8 * (Y.card * (n + 1 : ℕ)) * √q * (2 / g ^ 2 * |t|)) / ε) ≤ D)
    (hN : 2 * (a + D + 1) ≤ N) (hN1 : π ^ 2 / 6 * g ^ 4 * (a + D + 1 : ℕ) ^ 4 ≤ N ^ 2)
    (hN2 : π ^ 2 / 6 * g ^ 2 * (a + D + 1 : ℕ) ^ 4 * (2 * (|t| * (Y.card * (n + 1 : ℕ)) *
      Real.exp (2 * (q * (n + 1 : ℕ)) ^ 2 * (2 / g ^ 2) * |t|))) / ε ≤ N ^ 2) :
    ‖inner ℂ (u t) (O (u t)) - inner ℂ (v t) (O' (v t))‖ ≤
      ε * ((2 * ‖O‖ + ‖O'‖) * ‖u 0‖ ^ 2) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have hg2 : 0 < g ^ 2 := by positivity
  set M := a + D + 1 with hM
  set δ := π ^ 2 / 6 * g ^ 2 * (M : ℝ) ^ 4 / N ^ 2 with hδ
  have hδ0 : 0 ≤ δ := by positivity
  have hδ1 : δ ≤ 1 / g ^ 2 := by
    rw [hδ, div_le_div_iff₀ (by positivity) hg2]
    calc _ = π ^ 2 / 6 * g ^ 4 * (M : ℝ) ^ 4 := by ring
      _ ≤ _ := by rwa [one_mul]
  have hb : ∀ p, 2 * |(CompactQED.hopData Λ plaq g).bound p| ≤ 1 / g ^ 2 :=
    CompactQED.two_mul_bound_le
  refine norm_local_observable_sub_local_observable_le_of_register (δ := δ) (J := 1 / g ^ 2)
    (J₁ := 2 / g ^ 2) (r := reduce E N) (ψ := linkElectricZN N g)
    (CompactQED.isLocalHop (g := g) hflow) (isLocalHopZN (g := g) hflow)
    hb hb hδ0 (by positivity) ?_ hε
    (CompactQED.card_filter_mem_plaquetteLinks_le hn) hq1 (CompactQED.card_plaquetteLinks_le hq)
    hu hh hv hk h0 (fun e l hl ↦ h0' e l (by rwa [fluxDist, abs_abs] at hl))
    (injOn_reduce_localBox hN) (image_reduce_localBox hN) (fun l hl ↦ ?_) (fun e z hz ↦ ?_)
    (fun e l hl ↦ ?_) (fun p x hx z hz ↦ kernel_hop_reduce hN hflow p hx hz) hO hO'
    (fun x hx z hz ↦ hOO' x z (fun e ↦ hx e (mem_univ e)) fun e ↦ hz e (mem_univ e)) t hD ?_
  · calc _ ≤ 1 / g ^ 2 + 1 / g ^ 2 := by gcongr
      _ = _ := by ring
  · by_cases hl' : ∀ e, |l e| < a
    · exact (huv l hl').symm
    · push Not at hl'
      obtain ⟨e, he⟩ := hl'
      rw [h0 e l he, h0' e (reduce E N l) (by
        rwa [reduce_apply, valMinAbs_intCast_of_abs_lt hN (hl e (mem_univ e))])]
  · have h1 := abs_electric_link_le g (δ := 2 * π / N) (by positivity) z
    rw [abs_sub_comm]
    refine h1.trans ?_
    have h2 : (z : ℝ) ^ 4 ≤ (M : ℝ) ^ 4 := by
      have h3 : |(z : ℝ)| ≤ M := by exact_mod_cast hz.le
      calc (z : ℝ) ^ 4 = |(z : ℝ)| ^ 4 := by rw [← abs_pow, abs_of_nonneg (by positivity)]
        _ ≤ _ := pow_le_pow_left₀ (abs_nonneg _) h3 4
    calc g ^ 2 * (2 * π / N) ^ 2 * (z : ℝ) ^ 4 / 24
        ≤ g ^ 2 * (2 * π / N) ^ 2 * (M : ℝ) ^ 4 / 24 := by gcongr
      _ = δ := by
          rw [hδ]
          field_simp
          ring
  · have h1 : |l e| < (M : ℤ) := hl e (mem_univ e)
    change coupling N g * (1 - cos (2 * π / N * (fluxDist N e (reduce E N l) : ℤ))) =
      coupling N g * (1 - cos (2 * π / N * (l e : ℤ)))
    rw [fluxDist, reduce_apply, valMinAbs_intCast_of_abs_lt hN h1, Int.cast_abs,
      ← abs_of_nonneg (by positivity : 0 ≤ 2 * π / N), ← abs_mul, cos_abs,
      abs_of_nonneg (by positivity)]
  · rw [div_le_iff₀ hε] at hN2
    calc _ = π ^ 2 / 6 * g ^ 2 * (M : ℝ) ^ 4 * (2 * (|t| * (Y.card * (n + 1 : ℕ)) *
          Real.exp (2 * (q * (n + 1 : ℕ)) ^ 2 * (2 / g ^ 2) * |t|))) / N ^ 2 := by
          rw [hδ]
          ring
      _ ≤ ε := by
          rw [div_le_iff₀ (by positivity)]
          linarith

end ZNLimit

end LGT
