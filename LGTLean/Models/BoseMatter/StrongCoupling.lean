/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.BoseMatter.Defs
import LGTLean.Models.PureFlux.StrongCoupling
import LGTLean.Net.SchriefferWolff.RelativeDiagonal

/-!
# The strong-coupling expansion with bosonic matter

The `U(1)` Kogut–Susskind Hamiltonian with a bosonic mode at every vertex of a finite lattice,

`H = (g² / 2) Σ_e E_e² + Σ_v W_v(n_v) + Σ_p (β_p W_p + h.c.)
  + Σ_e (t_e a†_{src e} U_e a_{dst e} + h.c.)`,

without truncation of the fluxes or of the occupations. The hopping terms are not bounded: their
amplitudes `√(n_y (n_x + 1))` grow like the occupations. The on-site energy `W_v` controls them if
it has its minimum at an occupation `N_v` and grows at least linearly away from it,

`W_v(n) ≥ W_v(N_v) + μ |n - N_v|`, `μ > 0`.

This holds for a mass term `W(n) = μ n` alone, with `N = 0`, and for a repulsion
`W(n) = U (n - N)²` with `μ = U` (`LGT.BoseMatter.abs_sub_le_sq_sub`): no repulsion is needed for
the statements of this file. Then a hopping term on the link `e` is bounded by
`|t_e| ((N_{src e} + N_{dst e} + 1) ‖x‖ + μ⁻¹ ‖(H₀ - e₀) x‖)`, together with its adjoint, for the
diagonal part `H₀` of `H` and its least value `e₀` (`LGT.BoseMatter.isRelL2Bounded_flowTerms`).

* If `Σ_e |t_e| < μ`, then `H` is self-adjoint on the domain of `H₀`, for any flux group and any
  electric energies with their minimum at the flux `0`
  (`LGT.BoseMatter.isSelfAdjoint_hilbertHamiltonian`). The condition is needed for the domain only:
  the closure of `H` on the finite combinations of the product states is self-adjoint for all
  energies and couplings, see `LGTLean/Models/BoseMatter/SelfAdjoint.lean`.
* Let `Δ ≤ g² / 2`, `Δ ≤ μ` and `10 v ≤ Δ` for
  `v = Σ_e |t_e| (N_{src e} + N_{dst e} + 2) + 2 Σ_p |β_p|`. Then `H` has a ground state, unique up
  to a factor, all other eigenvalues are at least `e₀ + Δ - 2 v`, and the ground state energy is

  `Σ_v W_v(N_v) - Σ_p 4 |β_p|² / (g² n_p) - Σ_e |t_e|² (N_{dst e} (N_{src e} + 1) / D_e
    + N_{src e} (N_{dst e} + 1) / D'_e)`

  up to `200 v³ / Δ²`, where `D_e` and `D'_e` are the energies of the states with one boson moved
  across `e`, and `n_p = Σ_e l_p(e)²` for the flux `l_p` of the loop `p`
  (`LGT.BoseMatter.exists_groundState_u1`).

The condition and the error bound contain the sum of the couplings of all terms; the statement is
for a fixed finite lattice, and says nothing about a continuum limit.

The second-order formula is that of Bravyi, DiVincenzo and Loss, arXiv:1105.0675, `Heff` and `H1`,
lines 981 and 1003 of `longSWpaper_v5.tex`, for matrices. The unbounded operators and the error
bounds are not in this source.
-/

open scoped lp
open ManyBody

noncomputable section

namespace LGT

namespace BoseMatter

open AbelianFlux PureFlux

/-- A repulsion `U (n - N)²` grows at least linearly away from `N`. -/
theorem abs_sub_le_sq_sub (n N : ℕ) : |(n : ℝ) - N| ≤ ((n : ℝ) - N) ^ 2 := by
  have h1 : |(n : ℤ) - N| ≤ ((n : ℤ) - N) ^ 2 := by
    rw [← sq_abs]
    exact Int.le_self_sq _
  exact_mod_cast h1

variable {G : Type*} [Group G] {F : Type*} [AddCommGroup F]
  (χ : Multiplicative F →* G →* ℂˣ) (u : F) {c : G →* ℂˣ} (hc : χ (Multiplicative.ofAdd u) = c)
  {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] (Λ : Lattice V E)
  (s : V → ℤ) {P : Type*} [Fintype P] (plaq : P → Σ x : V, Λ.Path x x) (β : P → ℂ)
  (f : E → F → ℝ) (W : V → ℕ → ℝ) (t : E → ℂ)

/-- The state without flux and with `N v` bosons at the vertex `v`. -/
def groundConfig (N : V → ℕ) : Config Unit F V E :=
  (fun v _ ↦ N v, 0)

/-- **The Hamiltonian on the Hilbert space** of the square-summable functions of occupations and
fluxes, without a truncation: the electric and on-site energies with their maximal domain, plus the
operator defined by the magnetic and hopping terms on this domain. -/
def hilbertHamiltonian : ℓ²(Config Unit F V E, ℂ) →ₗ.[ℂ] ℓ²(Config Unit F V E, ℂ) :=
  addOn (diagonalOperator (diagEnergy f W))
    (relExtension (configBasis Unit F V E) (diagEnergy f W) (∑ a, flowTerms χ u hc Λ s plaq β t a))

variable {f W} {N : V → ℕ} {μ : ℝ}

section Energy

omit [DecidableEq V] [DecidableEq E]

/-- The energy above that of the state without flux and with `N v` bosons at `v` is at least the
electric energy plus `μ` times the number of bosons added or removed. -/
theorem le_diagEnergy_sub (hW : ∀ v (n : ℕ), W v (N v) + μ * |(n : ℝ) - N v| ≤ W v n)
    (q : Config Unit F V E) :
    ∑ e, (f e (q.2 e) - f e 0) + μ * ∑ v, |(q.1 v () : ℝ) - N v| ≤
      diagEnergy f W q - diagEnergy f W (groundConfig N) := by
  have h1 : ∑ v, (W v (N v) + μ * |(q.1 v () : ℝ) - N v|) ≤ ∑ v, W v (q.1 v ()) :=
    Finset.sum_le_sum fun v _ ↦ hW v _
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h1
  change _ ≤ (∑ e, f e (q.2 e) + ∑ v, W v (q.1 v ())) - (∑ e, f e 0 + ∑ v, W v (N v))
  rw [Finset.sum_sub_distrib]
  linarith

omit [Fintype V] in
/-- The amplitude of a hop is at most the mean of the occupations involved. -/
theorem norm_hopAmp_le (x y : V) (n : V → Unit → ℕ) :
    ‖hopAmp x y n‖ ≤ ((n y () : ℝ) + (n x () + 1)) / 2 := by
  rw [hopAmp, norm_mul, Boson.sq, Boson.sq, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have h1 := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (n y ()))
  have h2 := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (n x () + 1))
  push_cast at h2 ⊢
  nlinarith [sq_nonneg (√(n y () : ℝ) - √((n x () : ℝ) + 1))]

/-- **The amplitude of a hop is bounded by the energy.** -/
theorem norm_hopAmp_le_energy (hf : ∀ e l, f e 0 ≤ f e l) (hμ : 0 < μ)
    (hW : ∀ v (n : ℕ), W v (N v) + μ * |(n : ℝ) - N v| ≤ W v n) {x y : V} (hxy : x ≠ y)
    (q : Config Unit F V E) :
    ‖hopAmp x y q.1‖ ≤ ((N x : ℝ) + N y + 1) / 2 +
      (2 * μ)⁻¹ * |diagEnergy f W q - diagEnergy f W (groundConfig N)| := by
  classical
  have h1 := le_diagEnergy_sub (E := E) (f := f) hW q
  have h2 : 0 ≤ ∑ e, (f e (q.2 e) - f e 0) :=
    Finset.sum_nonneg fun e _ ↦ sub_nonneg.mpr (hf e _)
  have h3 : |(q.1 x () : ℝ) - N x| + |(q.1 y () : ℝ) - N y| ≤ ∑ v, |(q.1 v () : ℝ) - N v| := by
    rw [← Finset.sum_pair (f := fun v ↦ |(q.1 v () : ℝ) - N v|) hxy]
    exact Finset.sum_le_univ_sum_of_nonneg fun v ↦ abs_nonneg _
  have h4 : μ * (|(q.1 x () : ℝ) - N x| + |(q.1 y () : ℝ) - N y|) ≤
      |diagEnergy f W q - diagEnergy f W (groundConfig N)| :=
    (mul_le_mul_of_nonneg_left h3 hμ.le).trans (by
      linarith [le_abs_self (diagEnergy f W q - diagEnergy f W (groundConfig N))])
  have h5 : (|(q.1 x () : ℝ) - N x| + |(q.1 y () : ℝ) - N y|) / 2 ≤
      (2 * μ)⁻¹ * |diagEnergy f W q - diagEnergy f W (groundConfig N)| := by
    rw [inv_mul_eq_div, div_le_div_iff₀ two_pos (by positivity)]
    linarith
  have h6 := norm_hopAmp_le x y q.1
  linarith [le_abs_self ((q.1 x () : ℝ) - N x), le_abs_self ((q.1 y () : ℝ) - N y)]

end Energy

/-! ### The relative bound -/

section Bound

variable (hloop : ∀ e, Λ.src e ≠ Λ.dst e)
include hloop

/-- **The hopping and magnetic terms are bounded relative to the electric and on-site energies**,
with the constants `Σ_e |t_e| (N_{src e} + N_{dst e} + 1) + 2 Σ_p |β_p|` and `Σ_e |t_e| / μ`. -/
theorem isRelL2Bounded_flowTerms (hf : ∀ e l, f e 0 ≤ f e l) (hμ : 0 < μ)
    (hW : ∀ v (n : ℕ), W v (N v) + μ * |(n : ℝ) - N v| ≤ W v n) :
    IsRelL2Bounded (configBasis Unit F V E) (diagEnergy f W) (diagEnergy f W (groundConfig N))
      (∑ a, flowTerms χ u hc Λ s plaq β t a)
      (∑ e, ‖t e‖ * (N (Λ.src e) + N (Λ.dst e) + 1) + 2 * ∑ p, ‖β p‖) ((∑ e, ‖t e‖) / μ) := by
  have h1 : ∀ a : E ⊕ P, IsRelL2Bounded (configBasis Unit F V E) (diagEnergy f W)
      (diagEnergy f W (groundConfig N)) (flowTerms χ u hc Λ s plaq β t a)
      (Sum.elim (fun e ↦ ‖t e‖ * (N (Λ.src e) + N (Λ.dst e) + 1)) (fun p ↦ 2 * ‖β p‖) a)
      (Sum.elim (fun e ↦ ‖t e‖ / μ) (fun _ ↦ 0) a) := by
    rintro (e | p)
    · have h2 := ((isAdjointPair_hopping χ u hc Λ s e (hloop e)).smul (t e)).isRelL2Bounded_add
        (ω := diagEnergy f W) (c := diagEnergy f W (groundConfig N))
        (α := ‖t e‖ * (((N (Λ.src e) : ℝ) + N (Λ.dst e) + 1) / 2)) (β := ‖t e‖ * (2 * μ)⁻¹)
        (by positivity) (by positivity) (fun q ↦ by
          rw [norm_mul, mul_assoc, ← mul_add]
          exact mul_le_mul_of_nonneg_left (norm_hopAmp_le_energy hf hμ hW (hloop e) q)
            (norm_nonneg _)) fun q ↦ by
          rw [norm_mul, norm_star, mul_assoc, ← mul_add]
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          rw [add_comm (N (Λ.src e) : ℝ)]
          exact norm_hopAmp_le_energy hf hμ hW (hloop e).symm q
      have h3 : 2 * (‖t e‖ * (((N (Λ.src e) : ℝ) + N (Λ.dst e) + 1) / 2)) =
          ‖t e‖ * (N (Λ.src e) + N (Λ.dst e) + 1) := by ring
      have h4 : 2 * (‖t e‖ * (2 * μ)⁻¹) = ‖t e‖ / μ := by field_simp
      rw [h3, h4] at h2
      exact h2
    · exact .of_isL2Bounded (((isAdjointPair_wilsonLoop χ u hc Λ
        (fun v ↦ BosonMatter.matter c (s v)) (plaq p).2).smul (β p)).isL2Bounded_add_two
          (norm_nonneg _) fun q ↦ by simp)
  have h2 := IsRelL2Bounded.sum Finset.univ fun a _ ↦ h1 a
  rw [Fintype.sum_sum_type (Sum.elim _ _), Fintype.sum_sum_type (Sum.elim _ _)] at h2
  simpa only [Sum.elim_inl, Sum.elim_inr, ← Finset.mul_sum, Finset.sum_const_zero, add_zero,
    ← Finset.sum_div] using h2

omit [Fintype V] in
/-- The hopping and magnetic terms are symmetric. -/
theorem flowTerms_symm [Finite V] (x y : StateSpace Unit F V E) :
    basisInner (configBasis Unit F V E) ((∑ a, flowTerms χ u hc Λ s plaq β t a) x) y =
      basisInner (configBasis Unit F V E) x ((∑ a, flowTerms χ u hc Λ s plaq β t a) y) := by
  simp only [LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl ?_
  rintro (e | p) -
  · exact ((isAdjointPair_hopping χ u hc Λ s e (hloop e)).smul (t e)).basisInner_add_apply x y
  · exact ((isAdjointPair_wilsonLoop χ u hc Λ
      (fun v ↦ BosonMatter.matter c (s v)) (plaq p).2).smul (β p)).basisInner_add_apply x y

/-- **The Hamiltonian is self-adjoint** on the domain of the electric and on-site energies if the
sum of the hopping amplitudes is less than the growth rate `μ` of the on-site energies. The magnetic
couplings are arbitrary. -/
theorem isSelfAdjoint_hilbertHamiltonian (hf : ∀ e l, f e 0 ≤ f e l) (hμ : 0 < μ)
    (hW : ∀ v (n : ℕ), W v (N v) + μ * |(n : ℝ) - N v| ≤ W v n) (ht : ∑ e, ‖t e‖ < μ) :
    IsSelfAdjoint (hilbertHamiltonian χ u hc Λ s plaq β f W t) := by
  have h1 := isRelL2Bounded_flowTerms χ u hc Λ s plaq β t hloop hf hμ hW
  have hα : 0 ≤ ∑ e, ‖t e‖ * ((N (Λ.src e) : ℝ) + N (Λ.dst e) + 1) + 2 * ∑ p, ‖β p‖ := by
    positivity
  have hβ : 0 ≤ (∑ e, ‖t e‖) / μ := by positivity
  exact isSelfAdjoint_addOn_of_sub (isSelfAdjoint_diagonalOperator _)
    (h1.relExtension_symm hα hβ (flowTerms_symm χ u hc Λ s plaq β t hloop)) hβ
    ((div_lt_one hμ).mpr ht) (h1.norm_relExtension_le hα hβ)

/-- It extends the Hamiltonian on the finite combinations of the product states. -/
theorem toL2_mem_graph_hilbertHamiltonian (hf : ∀ e l, f e 0 ≤ f e l) (hμ : 0 < μ)
    (hW : ∀ v (n : ℕ), W v (N v) + μ * |(n : ℝ) - N v| ≤ W v n) (x : StateSpace Unit F V E) :
    (toL2 (configBasis Unit F V E) x,
        toL2 (configBasis Unit F V E) (hermitianHamiltonian χ u hc Λ s plaq β f W t x)) ∈
      (hilbertHamiltonian χ u hc Λ s plaq β f W t).graph := by
  rw [hermitianHamiltonian_eq]
  exact (isRelL2Bounded_flowTerms χ u hc Λ s plaq β t hloop hf hμ hW).toL2_mem_graph
    (by positivity) (by positivity) x

end Bound

/-! ### The ground state of the `U(1)` theory -/

section GroundState

variable (c) {g2 Δ : ℝ}

/-- The electric energy `(g² / 2) l²` of an integer flux on a link, with `g2 = g²`. -/
abbrev u1Electric (g2 : ℝ) : E → ℤ → ℝ := fun _ l ↦ g2 / 2 * (l : ℝ) ^ 2

variable (W N) in
/-- The energy of the state with one boson moved from `y` to `x` across a link, above that of the
state with `N v` bosons at `v`: the electric energy of the link and the on-site energies. -/
def hopEnergy (g2 : ℝ) (x y : V) : ℝ :=
  g2 / 2 + ((W x (N x + 1) - W x (N x)) + (W y (N y - 1) - W y (N y)))

variable (W N) in
/-- **The ground state energy to second order**: the on-site energies, the virtual hops in both
directions on every link, and the virtual flux loops. -/
def secondOrderEnergy (g2 : ℝ) : ℝ :=
  ∑ v, W v (N v) -
    ((∑ e, ‖t e‖ ^ 2 *
        ((N (Λ.dst e) * (N (Λ.src e) + 1) : ℝ) / hopEnergy W N g2 (Λ.src e) (Λ.dst e) +
          (N (Λ.src e) * (N (Λ.dst e) + 1) : ℝ) / hopEnergy W N g2 (Λ.dst e) (Λ.src e))) +
      ∑ p, 4 * ‖β p‖ ^ 2 / (g2 * ((∑ e, (plaq p).2.flow e ^ 2 : ℤ) : ℝ)))

omit [DecidableEq V] [DecidableEq E] in
theorem diagEnergy_groundConfig (g2 : ℝ) :
    diagEnergy (u1Electric g2) W (groundConfig N : Config Unit ℤ V E) = ∑ v, W v (N v) := by
  simp [diagEnergy, fockEnergy, groundConfig, u1Electric]

/-- The energy of the state with one boson moved across a link. -/
theorem diagEnergy_hop {x y : V} (hxy : x ≠ y) (e : E) {i : ℤ} (hi : i ^ 2 = 1) :
    diagEnergy (u1Electric g2) W ((hopCfg x y fun v _ ↦ N v, Pi.single e i) : Config Unit ℤ V E) -
      ∑ v, W v (N v) = hopEnergy W N g2 x y := by
  have h1 : ∑ e', u1Electric g2 e' ((Pi.single e i : E → ℤ) e') = g2 / 2 := by
    rw [Finset.sum_eq_single e]
    · rw [Pi.single_eq_same, u1Electric, ← Int.cast_pow, hi, Int.cast_one, mul_one]
    · intro e' _ h
      rw [Pi.single_eq_of_ne h, u1Electric, Int.cast_zero, zero_pow two_ne_zero, mul_zero]
    · simp
  have h2 : ∀ v, W v (hopCfg x y (fun v _ ↦ N v) v ()) - W v (N v) =
      (if v = x then W x (N x + 1) - W x (N x) else 0) +
        if v = y then W y (N y - 1) - W y (N y) else 0 := fun v ↦ by
    by_cases hvx : v = x
    · subst hvx
      simp [hopCfg, hxy]
    · by_cases hvy : v = y
      · subst hvy
        simp [hopCfg, hvx]
      · simp [hopCfg, hvx, hvy]
  change ∑ e', u1Electric g2 e' ((Pi.single e i : E → ℤ) e') +
    ∑ v, W v (hopCfg x y (fun v _ ↦ N v) v ()) - _ = _
  rw [h1, add_sub_assoc, ← Finset.sum_sub_distrib, Finset.sum_congr rfl fun v _ ↦ h2 v,
    Finset.sum_add_distrib, hopEnergy]
  simp

omit [DecidableEq V] [DecidableEq E] in
/-- **The gap of the electric and on-site energies.** -/
theorem groundConfig_add_le (hg : 0 < g2) (hμ : 0 < μ) (hΔg : Δ ≤ g2 / 2) (hΔμ : Δ ≤ μ)
    (hW : ∀ v (n : ℕ), W v (N v) + μ * |(n : ℝ) - N v| ≤ W v n) {q : Config Unit ℤ V E}
    (hq : q ≠ groundConfig N) :
    diagEnergy (u1Electric g2) W (groundConfig N : Config Unit ℤ V E) + Δ ≤
      diagEnergy (u1Electric g2) W q := by
  classical
  have h1 := le_diagEnergy_sub (f := u1Electric (E := E) g2) hW q
  have h2 : ∑ e, (u1Electric g2 e (q.2 e) - u1Electric g2 e 0) = electricEnergy g2 q.2 :=
    Finset.sum_congr rfl fun e _ ↦ by simp [u1Electric]
  rw [h2] at h1
  have h3 : 0 ≤ electricEnergy g2 q.2 := Finset.sum_nonneg fun e _ ↦ by positivity
  have h4 : ∀ v ∈ Finset.univ, 0 ≤ |(q.1 v () : ℝ) - N v| := fun v _ ↦ abs_nonneg _
  by_cases h5 : q.2 = 0
  · have h6 : q.1 ≠ fun v _ ↦ N v := fun h ↦ hq (Prod.ext h h5)
    obtain ⟨v, hv⟩ : ∃ v, q.1 v () ≠ N v := by
      by_contra! h7
      exact h6 (funext fun v ↦ funext fun _ ↦ h7 v)
    have h7 : (1 : ℝ) ≤ |(q.1 v () : ℝ) - N v| := by
      have h8 : (1 : ℤ) ≤ |(q.1 v () : ℤ) - N v| := Int.one_le_abs (by omega)
      exact_mod_cast h8
    have h8 := mul_le_mul_of_nonneg_left (h7.trans (Finset.single_le_sum h4 (Finset.mem_univ v)))
      hμ.le
    linarith
  · linarith [half_le_electricEnergy hg h5, mul_nonneg hμ.le (Finset.sum_nonneg h4)]

variable (hloop : ∀ e, Λ.src e ≠ Λ.dst e)
include hloop

/-- **The ground state with bosonic matter at strong coupling**, for the untruncated `U(1)` theory
on any finite lattice. Let the on-site energies satisfy `W_v(n) ≥ W_v(N_v) + μ |n - N_v|`, let
`Δ ≤ g² / 2` and `Δ ≤ μ`, and let `10 v ≤ Δ` for
`v = Σ_e |t_e| (N_{src e} + N_{dst e} + 2) + 2 Σ_p |β_p|`. Let the fluxes of the loops and their
opposites be distinct and nonzero. Then the Hamiltonian is self-adjoint on the domain of the
electric and on-site energies and has a ground state, unique up to a factor; every other eigenvalue
is at least `Σ_v W_v(N_v) + Δ - 2 v`; and the ground state energy is the second-order one up to
`200 v³ / Δ²`. -/
theorem exists_groundState_u1 (hΔ : 0 < Δ) (hΔg : Δ ≤ g2 / 2) (hΔμ : Δ ≤ μ)
    (hW : ∀ v (n : ℕ), W v (N v) + μ * |(n : ℝ) - N v| ≤ W v n)
    (hv : 10 * (∑ e, ‖t e‖ * (N (Λ.src e) + N (Λ.dst e) + 2) + 2 * ∑ p, ‖β p‖) ≤ Δ)
    (hinj : Function.Injective
      (Sum.elim (fun p ↦ (plaq p).2.flow) fun p ↦ -(plaq p).2.flow : P ⊕ P → E → ℤ))
    (hne : ∀ p, (plaq p).2.flow ≠ 0) :
    IsSelfAdjoint (hilbertHamiltonian (integerPairing c) 1 (integerPairing_one c) Λ s plaq β
      (u1Electric g2) W t) ∧
    ∃ (ε₀ : ℝ) (x₀ : ℓ²(Config Unit ℤ V E, ℂ)), ‖x₀‖ = 1 ∧
      (x₀, (ε₀ : ℂ) • x₀) ∈ (hilbertHamiltonian (integerPairing c) 1 (integerPairing_one c) Λ s
        plaq β (u1Electric g2) W t).graph ∧
      (∀ (z : ℂ) (x : ℓ²(Config Unit ℤ V E, ℂ)), x ≠ 0 →
        (x, z • x) ∈ (hilbertHamiltonian (integerPairing c) 1 (integerPairing_one c) Λ s plaq β
          (u1Electric g2) W t).graph →
          z.im = 0 ∧ (z = ε₀ ∧ x ∈ Submodule.span ℂ {x₀} ∨
            ∑ v, W v (N v) + Δ -
              2 * (∑ e, ‖t e‖ * (N (Λ.src e) + N (Λ.dst e) + 2) + 2 * ∑ p, ‖β p‖) ≤ z.re)) ∧
      |ε₀ - secondOrderEnergy Λ plaq β W t N g2| ≤
        200 * (∑ e, ‖t e‖ * (N (Λ.src e) + N (Λ.dst e) + 2) + 2 * ∑ p, ‖β p‖) ^ 3 / Δ ^ 2 := by
  have hg : 0 < g2 := by linarith
  have hμ : 0 < μ := hΔ.trans_le hΔμ
  have hrel := isRelL2Bounded_flowTerms (integerPairing c) 1 (integerPairing_one c) Λ s plaq β t
    hloop (f := u1Electric g2) (W := W) (N := N) (μ := μ)
    (fun e l ↦ by simp only [u1Electric, Int.cast_zero]; nlinarith [sq_nonneg (l : ℝ)]) hμ hW
  set α := ∑ e, ‖t e‖ * ((N (Λ.src e) : ℝ) + N (Λ.dst e) + 1) + 2 * ∑ p, ‖β p‖ with hα
  set v := ∑ e, ‖t e‖ * ((N (Λ.src e) : ℝ) + N (Λ.dst e) + 2) + 2 * ∑ p, ‖β p‖ with hvdef
  have hα0 : 0 ≤ α := by positivity
  have hβ0 : 0 ≤ (∑ e, ‖t e‖) / μ := by positivity
  have hle : α + (∑ e, ‖t e‖) / μ * Δ ≤ v := by
    have h1 : (∑ e, ‖t e‖) / μ * Δ ≤ ∑ e, ‖t e‖ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hμ]
      gcongr
    have h2 : v = α + ∑ e, ‖t e‖ := by
      rw [hvdef, hα, add_right_comm, ← Finset.sum_add_distrib]
      congr 1
      exact Finset.sum_congr rfl fun e _ ↦ by ring
    linarith
  -- the terms on the state with the least diagonal energy
  set o : V → Unit → ℕ := fun v _ ↦ N v with ho
  set S : (E ⊕ E) ⊕ (P ⊕ P) → Config Unit ℤ V E := Sum.elim
    (Sum.elim (fun e ↦ (hopCfg (Λ.src e) (Λ.dst e) o, Pi.single e 1))
      fun e ↦ (hopCfg (Λ.dst e) (Λ.src e) o, Pi.single e (-1)))
    fun p ↦ (o, (Sum.elim (fun p ↦ (plaq p).2.flow) fun p ↦ -(plaq p).2.flow : P ⊕ P → E → ℤ) p)
    with hS
  set a : (E ⊕ E) ⊕ (P ⊕ P) → ℂ := Sum.elim
    (Sum.elim (fun e ↦ t e * hopAmp (Λ.src e) (Λ.dst e) o)
      fun e ↦ star (t e) * hopAmp (Λ.dst e) (Λ.src e) o)
    (Sum.elim β fun p ↦ star (β p)) with ha
  have hvec : (∑ a, flowTerms (integerPairing c) 1 (integerPairing_one c) Λ s plaq β t a)
      (configBasis Unit ℤ V E (groundConfig N)) = ∑ q, a q • configBasis Unit ℤ V E (S q) := by
    rw [LinearMap.sum_apply, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type,
      Fintype.sum_sum_type, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun e _ ↦ ?_
      have h1 := (isAdjointPair_hopping (integerPairing c) 1 (integerPairing_one c) Λ s e
        (hloop e)).smul (t e)
      refine (congrArg₂ (· + ·) (h1.left _) (h1.right _)).trans ?_
      simp only [groundConfig, Pi.zero_apply, zero_add, zero_sub]
      rfl
    · refine Finset.sum_congr rfl fun p _ ↦ ?_
      have h1 := (isAdjointPair_wilsonLoop (integerPairing c) 1 (integerPairing_one c) Λ
        (fun v ↦ BosonMatter.matter c (s v)) (plaq p).2).smul (β p)
      refine (congrArg₂ (· + ·) (h1.left _) (h1.right _)).trans ?_
      simp only [groundConfig, Pi.zero_apply, zero_add, zero_sub, smul_eq_mul, mul_one]
      rfl
  have hhop : ∀ {x y : V}, hopCfg x y o ≠ o := by
    intro x y h1
    have h2 := congrFun (congrFun h1 x) ()
    simp [hopCfg] at h2
  have hsingle : ∀ {e e' : E} {i j : ℤ}, i ≠ 0 → (Pi.single e i : E → ℤ) = Pi.single e' j →
      e = e' ∧ i = j := by
    intro e e' i j hi h
    have h1 := congrFun h e
    rw [Pi.single_eq_same] at h1
    by_cases h2 : e = e'
    · subst h2
      rw [Pi.single_eq_same] at h1
      exact ⟨rfl, h1⟩
    · rw [Pi.single_eq_of_ne h2] at h1
      exact absurd h1 hi
  have hS1 : ∀ q, (S (.inl q)).1 ≠ o := by
    rintro (e | e)
    · exact hhop
    · exact hhop
  have hSinj : Set.InjOn S {q | a q ≠ 0} := by
    rintro (q | p) - (q' | p') - h
    · congr 1
      have h1 := congrArg Prod.snd h
      rcases q with e | e <;> rcases q' with e' | e' <;>
        obtain ⟨h2, h3⟩ := hsingle (by decide) h1
      · rw [h2]
      · exact absurd h3 (by decide)
      · exact absurd h3 (by decide)
      · rw [h2]
    · exact absurd (congrArg Prod.fst h) (hS1 q)
    · exact absurd (congrArg Prod.fst h).symm (hS1 q')
    · exact congrArg _ (hinj (congrArg Prod.snd h))
  have hS₀ : ∀ q, a q ≠ 0 → S q ≠ groundConfig N := by
    rintro (q | p | p) - h
    · exact hS1 q (congrArg Prod.fst h)
    · exact hne p (congrArg Prod.snd h)
    · exact neg_ne_zero.mpr (hne p) (congrArg Prod.snd h)
  obtain ⟨h1, ε₀, x₀, h2, h3, -, h4, h5⟩ := hrel.exists_groundState hα0 hβ0 rfl hΔ
    (fun q ↦ groundConfig_add_le hg hμ hΔg hΔμ hW)
    (flowTerms_symm (integerPairing c) 1 (integerPairing_one c) Λ s plaq β t hloop)
    (by linarith) hvec hSinj hS₀
  rw [diagEnergy_groundConfig] at h4 h5
  -- the second-order energy
  have hamp : ∀ x y : V, ‖hopAmp x y o‖ ^ 2 = N y * (N x + 1) := fun x y ↦ by
    rw [hopAmp, norm_mul, mul_pow, Boson.sq, Boson.sq, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, Real.sq_sqrt (Nat.cast_nonneg _),
      Real.sq_sqrt (Nat.cast_nonneg _), Nat.cast_add_one]
  have hsum : ∑ q, ‖a q‖ ^ 2 / (diagEnergy (u1Electric g2) W (S q) - ∑ v, W v (N v)) =
      ∑ v, W v (N v) - secondOrderEnergy Λ plaq β W t N g2 := by
    rw [secondOrderEnergy, sub_sub_cancel, Fintype.sum_sum_type, Fintype.sum_sum_type,
      Fintype.sum_sum_type, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun e _ ↦ ?_
      change ‖t e * hopAmp (Λ.src e) (Λ.dst e) o‖ ^ 2 / (diagEnergy (u1Electric g2) W
          ((hopCfg (Λ.src e) (Λ.dst e) o, Pi.single e 1) : Config Unit ℤ V E) - _) +
        ‖star (t e) * hopAmp (Λ.dst e) (Λ.src e) o‖ ^ 2 / (diagEnergy (u1Electric g2) W
          ((hopCfg (Λ.dst e) (Λ.src e) o, Pi.single e (-1)) : Config Unit ℤ V E) - _) = _
      rw [diagEnergy_hop (hloop e) e (by norm_num), diagEnergy_hop (hloop e).symm e (by norm_num),
        norm_mul, norm_mul, norm_star, mul_pow, mul_pow, hamp, hamp]
      ring
    · refine Finset.sum_congr rfl fun p _ ↦ ?_
      have h6 : ∀ l : E → ℤ, diagEnergy (u1Electric g2) W ((o, l) : Config Unit ℤ V E) -
          ∑ v, W v (N v) = g2 / 2 * ((∑ e, l e ^ 2 : ℤ) : ℝ) := fun l ↦ by
        rw [← electricEnergy_eq]
        exact add_sub_cancel_right _ _
      have h9 : ∑ e, (-(plaq p).2.flow) e ^ 2 = ∑ e, (plaq p).2.flow e ^ 2 :=
        Finset.sum_congr rfl fun e _ ↦ neg_sq _
      change ‖β p‖ ^ 2 /
          (diagEnergy (u1Electric g2) W ((o, (plaq p).2.flow) : Config Unit ℤ V E) - _) +
        ‖star (β p)‖ ^ 2 /
          (diagEnergy (u1Electric g2) W ((o, -(plaq p).2.flow) : Config Unit ℤ V E) - _) = _
      rw [h6, h6, norm_star, h9, ← two_mul]
      ring
  rw [hsum, sub_sub_cancel] at h5
  refine ⟨h1, ε₀, x₀, h2, h3, fun z x hx0 hx ↦ ?_, h5.trans (by gcongr)⟩
  obtain ⟨h6, h7⟩ := h4 z x hx0 hx
  exact ⟨h6, h7.imp_right fun h8 ↦ by linarith⟩

end GroundState

end BoseMatter

end LGT

end
