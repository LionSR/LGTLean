/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.PenaltyPlaquetteSector
import LGTLean.Realization.AbelianFlux

/-!
# Plaquettes from a Gauss-law penalty: the quantum-rotor limit

In the bosonic proposal of `LGT.PenaltyPlaquette` every link carries a condensate with a mean
number `N₀` of atoms; the number is `N = N₀ + δ` with the excess `δ` representing the electric
field, and "in a limit where the expectation value, as well as the uncertainty of `δ` are much
smaller than `N₀`, a quantum-rotor approximation may be introduced", `a ≈ √N₀ e^{iθ}`
(arXiv:1503.02312, lines 1773–1793). The hops here have amplitudes `t_k / N₀`.

The excess `δ_e = n_e - N₀` identifies the occupations with integer fluxes `E → ℤ`, those of at
least `-N₀`; an operator of the flux basis of `LGT.AbelianFlux` is read on the atoms by acting on
the excesses and restricting to that range (`fluxPullback`). The link operator `U = raise` raises
the flux, so `a ≈ √N₀ U†` and the hop `a†_p a_q` is approximately `N₀ U_p U_q†` (`rotorHop`); the
source's `e^{iθ}` is `U†` in the library's convention. On a number state the two differ only by the
weight `√n_q √(n_p + 1) / N₀`, and `|√x √y / N₀ - 1| ≤ (a + b) / N₀ + a b / N₀²` for
`|x - N₀| ≤ a`, `|y - N₀| ≤ b`. On vectors supported on occupations within `δ` of `N₀` at every
link this gives `‖(a†_p a_q / N₀ - U_p U_q†) x‖ ≤ ε ‖x‖` with `ε = (2δ + 1) / N₀ + δ (δ + 1) / N₀²`,
and for the second-order term, with `|t| = Σ_k |t_k|`,
`‖(V² - V_rot²) x‖ ≤ |t|² (ε(δ) (1 + ε(δ + 1)) + ε(δ + 1)) ‖x‖`. The products of two rotor hops are
the pullbacks of the four link operators, `U₁ U₂† U₃ U₄†` around a plaquette, and the
back-and-forth products are the identity: `-(2λ)⁻¹ P V_rot² P` is the compact-QED plaquette term in
the variables of the atoms (the signs of compact QED follow from the canonical transformation
`eq:cantrans`, the relabelling of `LGTLean.Examples.PenaltyPlaquetteCQED`). Together with
`LGTLean.Examples.PenaltyPlaquetteSector`, an approximate eigenvalue `μ` of the rotor effective
Hamiltonian with an approximate eigenvector supported near `N₀` lies within
`r + O(|t|² δ / (λ N₀)) + 2 v³ / λ²` of an eigenvalue of the atomic Hamiltonian.

`abs_sqrt_mul_sqrt_div_sub_one_le` states no gauge theory and belongs in QICLean.

**Scope restriction (rotor limit on states supported near `N₀`, no electric term):** the rotor
approximation is proved for vectors supported on occupations within `δ` of `N₀` at every link,
a sharp version of the source's small expectation and uncertainty of `δ`; it is an estimate on
such vectors, not an operator-norm bound on the sector, so the spectral comparison here runs only
from approximate eigenvectors of the rotor model supported near `N₀` to the atomic spectrum.
The comparison in both directions, with the electric energy, is in
`LGTLean.Examples.PenaltyPlaquetteRotorWindow` and `LGTLean.Examples.PenaltyPlaquetteElectric`.
See `docs/paper-gaps/zcr16_penalty_second_order.tex`.

Source: Zohar, Cirac and Reznik, arXiv:1503.02312, lines 1773–1793 (condensates of `N₀` atoms,
`N = N₀ + δ`, `a ≈ √N₀ e^{iθ}`), `eq:HG` (lines 1749–1760), `fig:Generation-of-plaquette`
(lines 1815–1834) and `eq:modgauss` (lines 1842–1844).

## Main definitions

* `LGT.PenaltyPlaquette.excess` — the excess `δ = n - N₀` as an integer flux.
* `LGT.PenaltyPlaquette.fluxPullback` — an operator of the flux basis read on the atoms.
* `LGT.PenaltyPlaquette.rotorHop`, `LGT.PenaltyPlaquette.rotorHopSector`,
  `LGT.PenaltyPlaquette.HopFamily.rotorHops` — the rotor hop `U_p U_q†`, on the Fock space and on
  the sector of `N` atoms, and `V_rot`.
* `LGT.PenaltyPlaquette.IsNear`, `LGT.PenaltyPlaquette.nearSubspace` — occupations within `δ`
  of `N₀`, and the vectors supported on them.
* `LGT.PenaltyPlaquette.rotorError`, `LGT.PenaltyPlaquette.HopFamily.rotorDefect` — the errors
  `ε(δ)` and `|t|² (ε(δ) (1 + ε(δ + 1)) + ε(δ + 1))`.

## Main results

* `LGT.PenaltyPlaquette.rotorHop_single`, `LGT.PenaltyPlaquette.rotorHop_rotorHop_single`,
  `LGT.PenaltyPlaquette.rotorHop_mul_rotorHop_single` — rotor hops on number states, the
  constant term and the plaquette.
* `LGT.PenaltyPlaquette.norm_hopSector_sub_rotorHopSector_le` — the quantum-rotor
  approximation of one hop near the condensate.
* `LGT.PenaltyPlaquette.norm_sq_hops_sub_sq_rotorHops_le`,
  `LGT.PenaltyPlaquette.norm_secondOrder_sub_rotorSecondOrder_le` — the second-order term and the
  effective Hamiltonian in the rotor limit.
* `LGT.PenaltyPlaquette.exists_hasEigenvalue_of_rotor` — the spectrum of the rotor plaquette
  Hamiltonian near the condensate is seen in the atomic spectrum.
-/

namespace LGT

namespace PenaltyPlaquette

open Boson GaussPenalty GaussPenaltyBound Compression Module.End

open scoped InnerProductSpace

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

section Rotor

/-! ### The quantum-rotor variables -/

/-- **The excess of the atom number over the condensate occupation**, `δ_e = n_e - N₀`, an
integer flux on every link. Source: arXiv:1503.02312, lines 1776–1784 (`N = N₀ + δ`, the excess
`δ` represents the electric field). -/
def excess (N₀ : ℕ) (n : E → ℕ) : E → ℤ :=
  fun e ↦ (n e : ℤ) - N₀

omit [Fintype E] [DecidableEq E] in
/-- Distinct occupations have distinct excesses. -/
theorem excess_injective (N₀ : ℕ) : Function.Injective (excess (E := E) N₀) := by
  intro n m h
  funext x
  have := congrFun h x
  simp only [excess, sub_left_inj, Nat.cast_inj] at this
  exact this

omit [Fintype E] in
/-- A hop `q → p` with `n_q ≠ 0` changes the excess by `e_p - e_q`. -/
theorem excess_hop (N₀ : ℕ) {p q : E} (hpq : p ≠ q) {n : E → ℕ} (hn : n q ≠ 0) :
    excess N₀ (n - Boson.e q + Boson.e p) = excess N₀ n - Pi.single q 1 + Pi.single p 1 := by
  funext x
  simp only [excess, Pi.add_apply, Pi.sub_apply]
  by_cases hxq : x = q
  · subst hxq
    simp only [Boson.e_self, Boson.e_of_ne hpq.symm, Pi.single_eq_same,
      Pi.single_eq_of_ne hpq.symm]
    omega
  · by_cases hxp : x = p
    · subst hxp
      simp only [Boson.e_self, Boson.e_of_ne hxq, Pi.single_eq_same, Pi.single_eq_of_ne hxq]
      omega
    · simp only [Boson.e_of_ne hxq, Boson.e_of_ne hxp, Pi.single_eq_of_ne hxq,
        Pi.single_eq_of_ne hxp]
      omega

/-- **An operator of the flux basis read on the atoms**: `Y` acting on the excesses
`δ = n - N₀`, followed by the restriction to excesses of at least `-N₀` (nonnegative atom
numbers), as an operator on the Fock space of the links. For `Y` the link operators of the flux
basis of `LGT.AbelianFlux` on `E → ℤ`, these are the quantum-rotor variables `e^{∓iθ}` of
arXiv:1503.02312, lines 1786–1793. -/
noncomputable def fluxPullback (N₀ : ℕ) (Y : Module.End ℂ ((E → ℤ) →₀ ℂ)) :
    Module.End ℂ (Fock E) :=
  Finsupp.lcomapDomain (excess N₀) (excess_injective N₀) ∘ₗ Y ∘ₗ
    Finsupp.lmapDomain ℂ ℂ (excess N₀)

omit [Fintype E] [DecidableEq E] in
/-- `fluxPullback` unfolds to `comapDomain` and `mapDomain`. -/
theorem fluxPullback_apply (N₀ : ℕ) (Y : Module.End ℂ ((E → ℤ) →₀ ℂ)) (ψ : Fock E) :
    fluxPullback N₀ Y ψ = Finsupp.comapDomain (excess N₀) (Y (Finsupp.mapDomain (excess N₀) ψ))
      (excess_injective N₀).injOn :=
  rfl

omit [Fintype E] [DecidableEq E] in
/-- **Products of flux operators read on the atoms**: the product of the pulled-back operators
is the pullback of the product, on vectors that `Z` keeps among the excesses of at least `-N₀`
(where no truncation at zero atoms occurs). -/
theorem fluxPullback_mul_apply (N₀ : ℕ) (Y Z : Module.End ℂ ((E → ℤ) →₀ ℂ)) {ψ : Fock E}
    (h : ((Z (Finsupp.mapDomain (excess N₀) ψ)).support : Set (E → ℤ)) ⊆
      Set.range (excess N₀)) :
    fluxPullback N₀ Y (fluxPullback N₀ Z ψ) = fluxPullback N₀ (Y * Z) ψ := by
  rw [fluxPullback_apply, fluxPullback_apply, fluxPullback_apply, mul_apply_eq_comp,
    Finsupp.mapDomain_comapDomain _ (excess_injective N₀) _ h]

/-- **The hop of the quantum rotor** `U_p U_q†`: the link operator of the flux basis raising
the excess of `p` and lowering that of `q`, read on the atoms. Under `a ≈ √N₀ e^{iθ}`
(arXiv:1503.02312, line 1792), the hop `a†_p a_q` is approximately `N₀ U_p U_q†`, where
`U = e^{-iθ}` raises the flux (`LGT.AbelianFlux.raise`, the link operator of the flux basis). -/
noncomputable def rotorHop (N₀ : ℕ) (p q : E) : Module.End ℂ (Fock E) :=
  fluxPullback N₀
    (AbelianFlux.raise (𝕜 := ℂ) (Pi.single p 1) * AbelianFlux.lower (Pi.single q 1))

omit [Fintype E] in
/-- **The rotor hop on a number state**: `U_p U_q† |n⟩ = |n - e_q + e_p⟩` if `n_q ≠ 0`, and `0`
if `n_q = 0` (no atom to remove). -/
theorem rotorHop_single (N₀ : ℕ) {p q : E} (hpq : p ≠ q) (n : E → ℕ) (z : ℂ) :
    rotorHop N₀ p q (Finsupp.single n z) =
      Finsupp.single (n - Boson.e q + Boson.e p) (if n q = 0 then 0 else z) := by
  classical
  ext m
  rw [rotorHop, fluxPullback_apply, Finsupp.comapDomain_apply, Finsupp.mapDomain_single,
    mul_apply_eq_comp, AbelianFlux.lower_single, AbelianFlux.raise_single,
    Finsupp.single_apply, Finsupp.single_apply]
  by_cases hq : n q = 0
  · simp only [hq, ↓reduceIte, ite_self]
    rw [ite_eq_right_iff]
    intro h
    have := congrFun h q
    simp only [excess, Pi.add_apply, Pi.sub_apply, Pi.single_eq_same,
      Pi.single_eq_of_ne hpq.symm, hq] at this
    omega
  · rw [← excess_hop N₀ hpq hq, (excess_injective N₀).eq_iff]
    by_cases h : n - Boson.e q + Boson.e p = m <;> simp only [h, hq, ↓reduceIte]

omit [Fintype E] in
/-- **The back-and-forth rotor hop is the identity** where an atom can hop: the constant term of
arXiv:1503.02312, `fig:Generation-of-plaquette` (lines 1815–1834). -/
theorem rotorHop_rotorHop_single (N₀ : ℕ) {p q : E} (hpq : p ≠ q) {n : E → ℕ} (hn : n q ≠ 0)
    (z : ℂ) : rotorHop N₀ q p (rotorHop N₀ p q (Finsupp.single n z)) = Finsupp.single n z := by
  have : (n - Boson.e q + Boson.e p) p ≠ 0 := by
    rw [Pi.add_apply, Boson.e_self]
    omega
  rw [rotorHop_single N₀ hpq, rotorHop_single N₀ hpq.symm, add_e_sub_e, sub_e_add_e hn]
  simp only [hn, this, ↓reduceIte]

omit [Fintype E] in
/-- **Two rotor hops are the pullback of the four link operators** where the first hop finds an
atom: `(U_p U_q†)(U_{p'} U_{q'}†) |n⟩` read in the flux basis, with no truncation at zero atoms
in between. For a plaquette with links `e₁, e₂, e₃, e₄` this is `U₁ U₂† U₃ U₄†` in the variables
of the atoms, the plaquette of compact QED after the sign change `eq:cantrans` of
arXiv:1503.02312 (lines 1849–1851). -/
theorem rotorHop_mul_rotorHop_single (N₀ : ℕ) {p q p' q' : E} (hpq' : p' ≠ q')
    {n : E → ℕ} (hn : n q' ≠ 0) (z : ℂ) :
    rotorHop N₀ p q (rotorHop N₀ p' q' (Finsupp.single n z)) =
      fluxPullback N₀
        (AbelianFlux.raise (𝕜 := ℂ) (Pi.single p 1) * AbelianFlux.lower (Pi.single q 1) *
          (AbelianFlux.raise (Pi.single p' 1) * AbelianFlux.lower (Pi.single q' 1)))
        (Finsupp.single n z) := by
  refine fluxPullback_mul_apply N₀ _ _ ?_
  rw [Finsupp.mapDomain_single, mul_apply_eq_comp, AbelianFlux.lower_single,
    AbelianFlux.raise_single, ← excess_hop N₀ hpq' hn]
  intro l hl
  rw [Finset.mem_singleton.mp (Finsupp.support_single_subset (Finset.mem_coe.mp hl))]
  exact ⟨_, rfl⟩

/-! ### Comparison of the hops with the rotor hops near the condensate occupation -/

/-- An exact form of `√x √y ≈ N` for `x, y` near `N`:
`|√x √y / N - 1| ≤ (a + b) / N + a b / N²` for `|x - N| ≤ a` and `|y - N| ≤ b`. -/
theorem abs_sqrt_mul_sqrt_div_sub_one_le {x y N a b : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hN : 0 < N)
    (ha : |x - N| ≤ a) (hb : |y - N| ≤ b) :
    |√x * √y / N - 1| ≤ (a + b) / N + a * b / N ^ 2 := by
  set r := √x * √y with hr
  have hr0 : 0 ≤ r := by positivity
  have hr2 : r ^ 2 = x * y := by rw [hr, mul_pow, Real.sq_sqrt hx, Real.sq_sqrt hy]
  have h1 : |r - N| * N ≤ |x * y - N ^ 2| := by
    rw [← hr2, show r ^ 2 - N ^ 2 = (r - N) * (r + N) by ring, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ r + N)]
    exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
  have ha0 : 0 ≤ a := (abs_nonneg _).trans ha
  have h2 : |x * y - N ^ 2| ≤ N * a + N * b + a * b := by
    have : x * y - N ^ 2 = N * (x - N) + N * (y - N) + (x - N) * (y - N) := by ring
    rw [this]
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
    · rw [abs_mul, abs_of_pos hN]
      exact mul_le_mul_of_nonneg_left ha hN.le
    · rw [abs_mul, abs_of_pos hN]
      exact mul_le_mul_of_nonneg_left hb hN.le
    · rw [abs_mul]
      exact mul_le_mul ha hb (abs_nonneg _) ha0
  have h3 : r / N - 1 = (r - N) / N := by field_simp
  have h4 : (a + b) / N + a * b / N ^ 2 = (N * a + N * b + a * b) / N / N := by
    field_simp
  rw [h3, abs_div, abs_of_pos hN, h4]
  gcongr
  rw [le_div_iff₀ hN]
  linarith

/-- The relative error of the rotor approximation of a hop between links whose occupations are
within `δ` of `N₀`: `(2δ + 1) / N₀ + δ (δ + 1) / N₀²`. It is of order `δ / N₀` for `δ ≤ N₀`. -/
noncomputable def rotorError (N₀ : ℕ) (δ : ℝ) : ℝ :=
  (2 * δ + 1) / N₀ + δ * (δ + 1) / N₀ ^ 2

/-- The rotor error is nonnegative. -/
theorem rotorError_nonneg (N₀ : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) : 0 ≤ rotorError N₀ δ := by
  unfold rotorError
  positivity

/-- **The occupation of every link is within `δ` of the condensate occupation `N₀`**, the
regime of the quantum-rotor approximation: "the expectation value, as well as the uncertainty
of `δ` are much smaller than `N₀`", arXiv:1503.02312, lines 1786–1789. -/
def IsNear (N₀ : ℕ) (δ : ℝ) (n : E → ℕ) : Prop :=
  ∀ x, |(n x : ℝ) - N₀| ≤ δ

omit [Fintype E] in
/-- A hop moves an occupation within `δ` of `N₀` to one within `δ + 1`. -/
theorem isNear_hop {N₀ : ℕ} {δ : ℝ} {p q : E} (hpq : p ≠ q) {n : E → ℕ} (hn : IsNear N₀ δ n) :
    IsNear N₀ (δ + 1) (n - Boson.e q + Boson.e p) := by
  intro x
  have hz : |(((n - Boson.e q + Boson.e p) x : ℕ) : ℤ) - n x| ≤ 1 := by
    rw [abs_le]
    simp only [Pi.add_apply, Pi.sub_apply]
    by_cases hxq : x = q
    · subst hxq
      simp only [Boson.e_self, Boson.e_of_ne hpq.symm]
      omega
    · by_cases hxp : x = p
      · subst hxp
        simp only [Boson.e_self, Boson.e_of_ne hxq]
        omega
      · simp only [Boson.e_of_ne hxq, Boson.e_of_ne hxp]
        omega
  have hr : |(((n - Boson.e q + Boson.e p) x : ℕ) : ℝ) - n x| ≤ 1 := by
    exact_mod_cast hz
  calc |(((n - Boson.e q + Boson.e p) x : ℕ) : ℝ) - N₀|
      = |((((n - Boson.e q + Boson.e p) x : ℕ) : ℝ) - n x) + ((n x : ℝ) - N₀)| := by ring_nf
    _ ≤ 1 + δ := (abs_add_le _ _).trans (add_le_add hr (hn x))
    _ = δ + 1 := add_comm _ _

omit [Fintype E] [DecidableEq E] in
/-- **The weight of a hop near the condensate**: `|√n_q √(n_p + 1) / N₀ - 1|` is at most the
rotor error when every occupation is within `δ` of `N₀`. -/
theorem norm_hopWeight_sub_one_le {N₀ : ℕ} (hN₀ : 0 < N₀) {δ : ℝ} {n : E → ℕ}
    (hn : IsNear N₀ δ n) (p q : E) :
    ‖(N₀ : ℂ)⁻¹ * (Boson.sq (n q) * Boson.sq (n p + 1)) - 1‖ ≤ rotorError N₀ δ := by
  have hc : (N₀ : ℂ)⁻¹ * (Boson.sq (n q) * Boson.sq (n p + 1)) - 1 =
      ((√(n q : ℝ) * √((n p : ℝ) + 1) / N₀ - 1 : ℝ) : ℂ) := by
    simp only [Boson.sq]
    push_cast
    ring
  rw [hc, Complex.norm_real, Real.norm_eq_abs]
  have hb : |((n p : ℝ) + 1) - N₀| ≤ δ + 1 := by
    have := hn p
    rw [abs_le] at this ⊢
    constructor <;> linarith
  have h := abs_sqrt_mul_sqrt_div_sub_one_le (Nat.cast_nonneg (n q)) (by positivity)
    (by exact_mod_cast hN₀ : (0 : ℝ) < N₀) (hn q) hb
  unfold rotorError
  convert h using 2
  ring

variable (E) in
/-- **The vectors of the sector of `N` atoms supported on occupations within `δ` of `N₀`.** -/
def nearSubspace (N N₀ : ℕ) (δ : ℝ) : Submodule ℂ (EuclideanSpace ℂ (sector E N)) where
  carrier := {x | ∀ c : sector E N, ¬ IsNear N₀ δ (c : E → ℕ) → x c = 0}
  add_mem' {x y} hx hy c hc := by simp [hx c hc, hy c hc]
  zero_mem' c _ := rfl
  smul_mem' a x hx c hc := by simp [hx c hc]

/-- The rotor hop `U_p U_q†` on the sector of `N` atoms: the compression of
`LGT.PenaltyPlaquette.rotorHop`, which preserves the number of atoms. -/
noncomputable def rotorHopSector (N N₀ : ℕ) (p q : E) :
    Module.End ℂ (EuclideanSpace ℂ (sector E N)) :=
  compress (sector E N) (rotorHop N₀ p q)

omit [Fintype E] [DecidableEq E] in
private theorem rotorWeight_ne {q : E} (n : E → ℕ) :
    (if n q = 0 then (0 : ℂ) else 1) ≠ 0 → n q ≠ 0 := by
  simp

/-- **The rotor hops `U_p U_q†` and `U_q U_p†` are adjoint** on the sector of `N` atoms. -/
theorem inner_rotorHopSector (N N₀ : ℕ) {p q : E} (hpq : p ≠ q)
    (x y : EuclideanSpace ℂ (sector E N)) :
    ⟪rotorHopSector N N₀ p q x, y⟫_ℂ = ⟪x, rotorHopSector N N₀ q p y⟫_ℂ :=
  inner_compress_hop (fun n ↦ rotorHop_single N₀ hpq n 1)
    (fun n ↦ rotorHop_single N₀ hpq.symm n 1) rotorWeight_ne rotorWeight_ne
    (fun n hn ↦ by simp [hn]) x y

/-- **A hop moves the window `δ` into the window `δ + 1`.** -/
theorem hopSector_mem_nearSubspace {N N₀ : ℕ} {δ : ℝ} {p q : E} (hpq : p ≠ q)
    {x : EuclideanSpace ℂ (sector E N)} (hx : x ∈ nearSubspace E N N₀ δ) :
    hopSector N p q x ∈ nearSubspace E N N₀ (δ + 1) := fun _ hc ↦
  compress_apply_eq_zero_of_single (fun c _ ↦ hop_single p q c)
    (P := IsNear N₀ (δ + 1)) (fun c hxc _ ↦ isNear_hop hpq (by_contra fun h ↦ hxc (hx c h))) hc

/-- **A rotor hop is a contraction** on the sector of `N` atoms. -/
theorem norm_rotorHopSector_le (N N₀ : ℕ) {p q : E} (hpq : p ≠ q)
    (x : EuclideanSpace ℂ (sector E N)) : ‖rotorHopSector N N₀ p q x‖ ≤ ‖x‖ := by
  have h := norm_compress_le_of_single (s := sector E N) (Y := rotorHop N₀ p q)
    (fun c _ ↦ rotorHop_single N₀ hpq c 1) (hop_injOn rotorWeight_ne) zero_le_one (x := x)
    fun c _ ↦ by split_ifs <;> simp
  rwa [one_mul] at h

/-- **The hop divided by `N₀` is the rotor hop up to the rotor error** on vectors supported near
the condensate: `‖(a†_p a_q / N₀ - U_p U_q†) x‖ ≤ ε ‖x‖`, the quantum-rotor approximation
`a ≈ √N₀ e^{iθ}` of arXiv:1503.02312, lines 1786–1793. -/
theorem norm_hopSector_sub_rotorHopSector_le {N N₀ : ℕ} (hN₀ : 0 < N₀) {δ : ℝ} (hδ : 0 ≤ δ)
    {p q : E} (hpq : p ≠ q) {x : EuclideanSpace ℂ (sector E N)}
    (hx : x ∈ nearSubspace E N N₀ δ) :
    ‖(N₀ : ℂ)⁻¹ • hopSector N p q x - rotorHopSector N N₀ p q x‖ ≤ rotorError N₀ δ * ‖x‖ := by
  have heq : (N₀ : ℂ)⁻¹ • hopSector N p q x - rotorHopSector N N₀ p q x =
      compress (sector E N) ((N₀ : ℂ)⁻¹ • (cr p * an q) - rotorHop N₀ p q) x := by
    rw [compress_sub, compress_smul]
    rfl
  have hY : ∀ c ∈ sector E N, ((N₀ : ℂ)⁻¹ • (cr p * an q) - rotorHop N₀ p q)
      (Finsupp.single c 1) = Finsupp.single (c - Boson.e q + Boson.e p)
        ((N₀ : ℂ)⁻¹ * (Boson.sq (c q) * Boson.sq (c p + 1)) - if c q = 0 then 0 else 1) := by
    intro c _
    rw [LinearMap.sub_apply, LinearMap.smul_apply, hop_single, rotorHop_single N₀ hpq,
      Finsupp.smul_single, smul_eq_mul, ← Finsupp.single_sub, sub_e_apply_of_ne hpq]
  rw [heq]
  refine norm_compress_le_of_single hY (hop_injOn fun c hc h ↦ hc (by simp [h]))
    (rotorError_nonneg N₀ hδ) fun c hxc ↦ ?_
  by_cases hq : (c : E → ℕ) q = 0
  · simpa [hq] using rotorError_nonneg N₀ hδ
  · simp only [hq, ↓reduceIte]
    exact norm_hopWeight_sub_one_le hN₀ (by_contra fun h ↦ hxc (hx c h)) p q

/-! ### The effective Hamiltonian in the rotor limit -/

variable {Λ : Lattice V E} {κ : Type*} [Fintype κ] (h : HopFamily Λ κ)

namespace HopFamily

/-- **The rotor hops `V_rot = Σ_k t_k U_{p k} U_{q k}†`** on the sector of `N` atoms. -/
noncomputable def rotorHops (N N₀ : ℕ) : Module.End ℂ (EuclideanSpace ℂ (sector E N)) :=
  ∑ k, h.amp k • rotorHopSector N N₀ (h.p k) (h.q k)

theorem rotorHops_apply (N N₀ : ℕ) (x : EuclideanSpace ℂ (sector E N)) :
    h.rotorHops N N₀ x = ∑ k, h.amp k • rotorHopSector N N₀ (h.p k) (h.q k) x := by
  simp [rotorHops]

/-- The sum of the rotor hops is symmetric. -/
theorem isSymmetric_rotorHops (N N₀ : ℕ) : (h.rotorHops N N₀).IsSymmetric :=
  h.isSymmetric_sum_smul fun k x y ↦ by
    rw [h.p_rev, h.q_rev]
    exact inner_rotorHopSector N N₀ (h.ne k) x y

/-- The rotor hops have norm at most `Σ_k |t_k|`. -/
theorem norm_rotorHops_le (N N₀ : ℕ) (x : EuclideanSpace ℂ (sector E N)) :
    ‖h.rotorHops N N₀ x‖ ≤ h.weight * ‖x‖ := by
  rw [rotorHops_apply]
  exact h.norm_sum_smul_le fun k ↦ norm_rotorHopSector_le N N₀ (h.ne k) x

/-- **The second-order effective Hamiltonian of the quantum rotor**, `-(2λ)⁻¹ P V_rot² P` on the
gauge-invariant subspace of the sector of `N` atoms: the compact-QED plaquette term in the variables
of the atoms. Source: arXiv:1503.02312, lines 1786–1793 and 1815–1834. -/
noncomputable def rotorSecondOrder (d : V → ℤ) (N N₀ : ℕ) (l : ℝ) :
    Module.End ℂ (gaugeSector Λ d N) :=
  Feshbach.effectiveOn (gaugeSector Λ d N) (h.rotorHops N N₀) (((l * 2 : ℝ) : ℂ)⁻¹ • 1)

/-- **The error of the squared hops in the rotor limit**,
`|t|² (ε(δ) (1 + ε(δ + 1)) + ε(δ + 1))` with `|t| = Σ_k |t_k|` and `ε` the rotor error; it is of
order `|t|² δ / N₀`. -/
noncomputable def rotorDefect (N₀ : ℕ) (δ : ℝ) : ℝ :=
  h.weight ^ 2 * (rotorError N₀ δ * (1 + rotorError N₀ (δ + 1)) + rotorError N₀ (δ + 1))

omit [Fintype E] [DecidableEq E] in
theorem rotorDefect_nonneg (N₀ : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) : 0 ≤ h.rotorDefect N₀ δ := by
  have h1 := rotorError_nonneg N₀ hδ
  have h2 := rotorError_nonneg N₀ (by linarith : 0 ≤ δ + 1)
  unfold rotorDefect
  positivity

end HopFamily

section Bounds

variable {N N₀ : ℕ} (hN₀ : 0 < N₀) {δ : ℝ} (hδ : 0 ≤ δ) {x : EuclideanSpace ℂ (sector E N)}
  (hx : x ∈ nearSubspace E N N₀ δ)
include hN₀ hδ hx

/-- **The hops of amplitudes `t_k / N₀` are the rotor hops up to the rotor error**:
`‖(V - V_rot) x‖ ≤ Σ_k |t_k| ε ‖x‖` on vectors supported within `δ` of `N₀`. Source:
arXiv:1503.02312, lines 1786–1793. -/
theorem norm_hops_sub_rotorHops_le :
    ‖(h.scale (N₀ : ℝ)⁻¹).hops N x - h.rotorHops N N₀ x‖ ≤
      h.weight * (rotorError N₀ δ * ‖x‖) := by
  rw [HopFamily.hops_apply, h.rotorHops_apply, ← Finset.sum_sub_distrib]
  simp only [HopFamily.scale_amp, HopFamily.scale_p, HopFamily.scale_q, Complex.ofReal_inv,
    Complex.ofReal_natCast, mul_comm _ (h.amp _), mul_smul, ← smul_sub]
  exact h.norm_sum_smul_le fun k ↦ norm_hopSector_sub_rotorHopSector_le hN₀ hδ (h.ne k) hx

/-- **The second-order term of the hops is that of the rotor hops up to `O(δ / N₀)`**: for
`x` supported within `δ` of `N₀`,
`‖V² x - V_rot² x‖ ≤ |t|² (ε(δ) (1 + ε(δ + 1)) + ε(δ + 1)) ‖x‖`. The products in `V_rot²`
are the rotor plaquettes `U_{p} U_{q}† U_{p'} U_{q'}†` and the back-and-forth hops
(`LGT.PenaltyPlaquette.rotorHop_mul_rotorHop_single`,
`LGT.PenaltyPlaquette.rotorHop_rotorHop_single`). Source: arXiv:1503.02312, lines 1786–1793
and 1815–1834. -/
theorem norm_sq_hops_sub_sq_rotorHops_le :
    ‖(h.scale (N₀ : ℝ)⁻¹).hops N ((h.scale (N₀ : ℝ)⁻¹).hops N x) -
        h.rotorHops N N₀ (h.rotorHops N N₀ x)‖ ≤ h.rotorDefect N₀ δ * ‖x‖ := by
  set A := (h.scale (N₀ : ℝ)⁻¹).hops N with hA
  set B := h.rotorHops N N₀
  have hw := h.weight_nonneg
  have hε₁ := rotorError_nonneg N₀ (by linarith : 0 ≤ δ + 1)
  have hAx : A x ∈ nearSubspace E N N₀ (δ + 1) := by
    rw [hA, HopFamily.hops_apply]
    exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _
      (hopSector_mem_nearSubspace (h.ne k) hx)
  have h0 := norm_hops_sub_rotorHops_le h hN₀ hδ hx
  have h1 : ‖A x‖ ≤ h.weight * ((1 + rotorError N₀ δ) * ‖x‖) :=
    (norm_le_norm_sub_add (A x) (B x)).trans
      ((add_le_add h0 (h.norm_rotorHops_le N N₀ x)).trans_eq (by ring))
  calc ‖A (A x) - B (B x)‖ = ‖(A (A x) - B (A x)) + B (A x - B x)‖ := by
        rw [map_sub, sub_add_sub_cancel]
    _ ≤ h.weight * (rotorError N₀ (δ + 1) * (h.weight * ((1 + rotorError N₀ δ) * ‖x‖))) +
        h.weight * (h.weight * (rotorError N₀ δ * ‖x‖)) := by
      refine (norm_add_le _ _).trans (add_le_add
        ((norm_hops_sub_rotorHops_le h hN₀ (by linarith) hAx).trans ?_)
        ((h.norm_rotorHops_le N N₀ _).trans ?_)) <;> gcongr
    _ = h.rotorDefect N₀ δ * ‖x‖ := by
      unfold HopFamily.rotorDefect
      ring

end Bounds

/-- **The second-order effective Hamiltonian approaches that of the quantum rotor**: on a
gauge-invariant vector `φ` of the sector of `N` atoms supported within `δ` of `N₀`, the effective
Hamiltonians `-(2λ)⁻¹ P V² P` and `-(2λ)⁻¹ P V_rot² P` differ by at most
`|t|² (ε(δ) (1 + ε(δ + 1)) + ε(δ + 1)) / (2λ) ‖φ‖`, which is of order `|t|² δ / (λ N₀)`. Source:
arXiv:1503.02312, lines 1786–1793 and 1815–1834. -/
theorem norm_secondOrder_sub_rotorSecondOrder_le (d : V → ℤ) {N N₀ : ℕ} (hN₀ : 0 < N₀) {δ : ℝ}
    (hδ : 0 ≤ δ) {l : ℝ} (hl : 0 < l) {φ : gaugeSector Λ d N}
    (hφ : (φ : EuclideanSpace ℂ (sector E N)) ∈ nearSubspace E N N₀ δ) :
    ‖(h.scale (N₀ : ℝ)⁻¹).secondOrder d N l φ - h.rotorSecondOrder d N N₀ l φ‖ ≤
      h.rotorDefect N₀ δ / (2 * l) * ‖φ‖ := by
  have hP : (gaugeSector Λ d N).starProjection (φ : EuclideanSpace ℂ (sector E N)) = φ :=
    Submodule.starProjection_eq_self_iff.mpr φ.property
  rw [norm_sub_rev, ← Submodule.norm_coe, Submodule.coe_sub, HopFamily.secondOrder,
    HopFamily.rotorSecondOrder, Feshbach.coe_effectiveOn_apply, Feshbach.coe_effectiveOn_apply,
    Feshbach.effective_smul_one_apply, Feshbach.effective_smul_one_apply, hP, neg_sub_neg,
    ← smul_sub, ← map_sub, norm_smul, ← Submodule.norm_coe φ, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), mul_comm l, div_mul_eq_mul_div, inv_mul_eq_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact ((gaugeSector Λ d N).norm_starProjection_apply_le _).trans
    (norm_sq_hops_sub_sq_rotorHops_le h hN₀ hδ hφ)

/-- **The rotor-limit plaquette spectrum is seen in the atomic spectrum.** Let the hops have
amplitudes `t_k / N₀`, the sector of `N` atoms satisfy `N + 1 ≤ C N₀`, and `2 |t| C ≤ λ` with
`|t| = Σ_k |t_k|`. If a gauge-invariant `φ ≠ 0` supported within `δ` of `N₀` is an approximate
eigenvector of the rotor effective Hamiltonian, `‖-(2λ)⁻¹ P V_rot² P φ - μ φ‖ ≤ r ‖φ‖`, then
`H_G + V` has an eigenvalue `e` with `2 |e| ≤ λ` and
`|e - μ| ≤ r + |t|² (ε(δ) (1 + ε(δ + 1)) + ε(δ + 1)) / (2λ) + 2 v³ / λ²`, `v = |t| C / 2`. The
middle term vanishes in the limit `N₀ → ∞` at fixed `δ`; the last is uniform in `N₀`. Source:
arXiv:1503.02312, lines 1773–1793 (condensates and the quantum-rotor approximation), `eq:HG`
(lines 1749–1760) and `fig:Generation-of-plaquette` (lines 1815–1834). -/
theorem exists_hasEigenvalue_of_rotor (d : V → ℤ) (N : ℕ) {C : ℝ} {N₀ : ℕ} (hN₀ : 0 < N₀)
    (hN : (N + 1 : ℝ) ≤ C * N₀) {l : ℝ} (hl : 0 < l) (hl4 : 2 * h.weight * C ≤ l)
    {δ : ℝ} (hδ : 0 ≤ δ) {φ : gaugeSector Λ d N} (hφ0 : φ ≠ 0)
    (hφ : (φ : EuclideanSpace ℂ (sector E N)) ∈ nearSubspace E N N₀ δ) {μ r : ℝ}
    (hr : ‖h.rotorSecondOrder d N N₀ l φ - (μ : ℂ) • φ‖ ≤ r * ‖φ‖) :
    ∃ e : ℝ, HasEigenvalue ((h.scale (N₀ : ℝ)⁻¹).hamiltonian d N l) e ∧ 2 * |e| ≤ l ∧
      |e - μ| ≤ r + h.rotorDefect N₀ δ / (2 * l) + 2 * (h.weight * C / 2) ^ 3 / l ^ 2 := by
  obtain ⟨μ', hμ', hμμ'⟩ := Feshbach.exists_hasEigenvalue_abs_sub_le
    ((h.scale (N₀ : ℝ)⁻¹).isSymmetric_secondOrder d N l) hφ0
    (((norm_sub_le_norm_sub_add_norm_sub _ (h.rotorSecondOrder d N N₀ l φ) _).trans
      (add_le_add (norm_secondOrder_sub_rotorSecondOrder_le h d hN₀ hδ hl hφ) hr)).trans_eq
        (add_mul _ _ _).symm)
  obtain ⟨e, he, he2, hee⟩ := exists_hasEigenvalue_of_hasEigenvalue_secondOrder_sector_uniform h
    d N hl hN hl4 hμ'
  rw [abs_sub_comm] at hμμ'
  exact ⟨e, he, he2, (abs_sub_le _ μ' _).trans (by linarith)⟩

end Rotor

end PenaltyPlaquette

end LGT
