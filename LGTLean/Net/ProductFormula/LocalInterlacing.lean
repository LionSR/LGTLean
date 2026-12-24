/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.CommutingCharges
import LGTLean.Net.ProductFormula.InterlacedEvolution
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Local terms and evolutions interlaced with symmetry transformations

Let `K` and `V = Σ_j V_j` be self-adjoint elements of a C*-algebra, and let the evolution generated
by `K + V` be interlaced with unitaries that commute with `K`, as in
`LGTLean.Net.ProductFormula.InterlacedEvolution`. The bound there contains `V` only through the
partial sums of the rotated `V` and `[K, V]`, which are linear in `V`. So it is enough that every
single term `V_j` averages to zero over a period `L` of its own rotation
(`ManyBody.norm_stepProd_unitary_mul_sub_exp_le_of_sum_eq_zero`):
```
‖R_{N-1} 𝒮 ⋯ R_0 𝒮 - C_N e^{-iTK}‖ ≤ N ε + τ (L / 2) (Σ_j ‖V_j‖
  + (3 / 2) T (Σ_j ‖[K, V_j]‖ + (Σ_j ‖V_j‖) ‖V‖)).
```
For local terms on a lattice the period then depends on the number of sites of one term and on the
geometry, and not on the number of sites of the lattice.

* **One rotation** (`ManyBody.norm_unitary_mul_pow_sub_exp_le_of_charges`). Let
  `R = e^{-(2πi / M) Σ_v a_v G_v}` with commuting integer charges `G_v`, and let `V_j` change `G_v`
  by `q_j(v)`. The period is `M`, and the condition is that `Σ_v a_v q_j(v)` is not a multiple of
  `M`, for every `j` alone. If the sites are coloured with `m` colours such that the sites of one
  term have different colours, and `|q_j(v)| ≤ w`, then `a_v = (w + 1)^{colour of v}` and
  `M = (w + 1)^m` satisfy it (`ManyBody.not_dvd_sum_pow_mul`). Such colourings exist with a number
  of colours that is the size of a ball in the lattice (`ManyBody.exists_angles`). For a term that
  moves a charge `1` along a link of a bipartite lattice, `M = 2` and `a_v ∈ {0, 1}` are enough
  (`ManyBody.not_two_dvd_sum_of_bipartite`).
* **A finite group at every site** (`ManyBody.exists_schedule`), which need not be commutative. If
  every `V_j` averages to zero over the group at one of its sites, the transformations by one group
  element for all sites of a colour suffice, with the period `|H|^{number of colours}`.

**Comparison with an energy penalty.** For the sequences `a_v` of an energy penalty `λ Σ_v a_v G_v`,
Halimeh, Lang, Mildenberger, Jiang and Hauke, arXiv:2007.00668, lines 60–254 ("compliant
sequences"), all sums `Σ_v a_v q_v` over the whole lattice have to be nonzero, so that `a_v` grows
exponentially with the volume, `LGT.two_pow_card_le_of_compliant`. The protection up to a time that
grows with `λ` needs the condition for products of many terms, on connected sets of a size that
grows with the order, and so does an exponentially long protection by a periodic sequence of
rotations. In the bound here, which is of the first order in the length `τ` of a step, only the
single terms enter.

The norms are those of the whole evolution: `Σ_j ‖V_j‖` is of the order of the number of terms.

This file mentions no gauge theory and belongs in QICLean.

Source: the transformations of a digital simulation by products of local symmetries are those of
Tran, Su, Carney and Taylor, arXiv:2006.16248, `main-arxiv.tex`, lines 722–850, where they are
studied numerically for one-dimensional quantum electrodynamics. The statements are not in the
source.
-/

open Finset NormedSpace

namespace ManyBody

variable {A : Type*} [CStarAlgebra A] {K : A} {ι : Type*} {s : Finset ι} {W : ι → A}

/-! ### Perturbations with terms that average to zero -/

/-- **Local cancellation.** Let `K` and `V = Σ_j V_j` be self-adjoint elements of a C*-algebra, let
`𝒮` have norm at most one and be within `ε` of `e^{-iτ(K + V)}`, and let the unitaries `R_n` commute
with `K`. If every rotated term `C_n* V_j C_n`, `C_n = R_{n-1} ⋯ R_0`, has the period `L` in `n` and
vanishing sum over a period, then, with `T = N τ`,
`‖R_{N-1} 𝒮 ⋯ R_0 𝒮 - C_N e^{-iTK}‖ ≤ N ε + τ (L / 2) (Σ_j ‖V_j‖
  + (3 / 2) T (Σ_j ‖[K, V_j]‖ + (Σ_j ‖V_j‖) ‖V‖))`.
Only single terms are averaged: the period is a matter of one term, not of the number of terms. -/
theorem norm_stepProd_unitary_mul_sub_exp_le_of_sum_eq_zero (hK : IsSelfAdjoint K)
    (hV : IsSelfAdjoint (∑ j ∈ s, W j)) {τ : ℝ} (hτ : 0 ≤ τ) {S : A} (hS : ‖S‖ ≤ 1) {ε : ℝ}
    (hε : ‖S - exp ((-τ) • (Complex.I • (K + ∑ j ∈ s, W j)))‖ ≤ ε) (R : ℕ → unitary A)
    (hR : ∀ n, Commute (R n : A) K) {L : ℕ} (hL : 0 < L)
    (hper : ∀ j ∈ s, ∀ n, conjIsometry (stepProd R (n + L)) (W j) =
      conjIsometry (stepProd R n) (W j))
    (h0 : ∀ j ∈ s, ∑ n ∈ range L, conjIsometry (stepProd R n) (W j) = 0) (N : ℕ) :
    ‖stepProd (fun n ↦ (R n : A) * S) N -
      (stepProd R N : unitary A) * exp ((-(N * τ)) • (Complex.I • K))‖ ≤
      N * ε + τ * (L / 2 * (∑ j ∈ s, ‖W j‖ + 3 / 2 * (N * τ) *
        (∑ j ∈ s, ‖⁅K, W j⁆‖ + (∑ j ∈ s, ‖W j‖) * ‖∑ j ∈ s, W j‖))) := by
  have hCK : ∀ k, conjIsometry (stepProd R k) K = K := fun k ↦
    conjIsometry_apply_of_commute (commute_stepProd hR k)
  have hlie : ⁅K, ∑ j ∈ s, W j⁆ = ∑ j ∈ s, ⁅K, W j⁆ := by
    simp only [Ring.lie_def, mul_sum, sum_mul, sum_sub_distrib]
  -- the partial sums of a sum of terms
  have key : ∀ X : ι → A, (∀ j ∈ s, ∀ n, conjIsometry (stepProd R (n + L)) (X j) =
      conjIsometry (stepProd R n) (X j)) →
      (∀ j ∈ s, ∑ n ∈ range L, conjIsometry (stepProd R n) (X j) = 0) → ∀ n,
      ‖∑ k ∈ range n, conjIsometry (stepProd R k) (∑ j ∈ s, X j)‖ ≤ L / 2 * ∑ j ∈ s, ‖X j‖ := by
    intro X h1 h2 n
    simp only [map_sum]
    rw [sum_comm, mul_sum]
    exact norm_sum_le_of_le _ fun j hj ↦ norm_sum_range_le_of_periodic hL (h1 j hj) (h2 j hj)
      (fun k ↦ (LinearIsometryEquiv.norm_map _ _).le) n
  have h := norm_stepProd_unitary_mul_sub_exp_le hK hV hτ hS hε R hR (N := N)
    (fun n _ ↦ key W hper h0 n) (B' := L / 2 * ∑ j ∈ s, ‖⁅K, W j⁆‖) (fun n _ ↦ by
      rw [hlie]
      refine key _ (fun j hj n ↦ ?_) (fun j hj ↦ ?_) n
      · rw [conjIsometry_lie, conjIsometry_lie, hper j hj, hCK, hCK]
      · simp only [conjIsometry_lie, hCK]
        simp only [Ring.lie_def, sum_sub_distrib]
        rw [← mul_sum, ← sum_mul, h0 j hj, mul_zero, zero_mul, sub_zero])
  exact h.trans_eq (by ring)

/-! ### One rotation, with charges at the sites -/

/-- **One rotation with angles in `(2 π / M) ℤ`.** Let `K` and `V = Σ_j V_j` be self-adjoint, let
`𝒮` have norm at most one and be within `ε` of `e^{-iτ(K + V)}`, and let the unitary `R` commute
with `K`. If `R* V_j R = e^{2πi m_j / M} V_j` with integers `m_j` that are not multiples of `M`,
then, with `T = N τ`, `‖(R 𝒮)^N - R^N e^{-iTK}‖ ≤ N ε + τ (M / 2) (Σ_j ‖V_j‖ + (3 / 2) T (Σ_j ‖[K,
V_j]‖ + (Σ_j ‖V_j‖) ‖V‖))`. For `R = e^{∓ (2πi / M) Σ_v a_v G_v}` and terms that change the integer
charges `G_v` by `q_j(v)`, one has `m_j = Σ_v a_v q_j(v)`. -/
theorem norm_unitary_mul_pow_sub_exp_le_of_charges (hK : IsSelfAdjoint K)
    (hV : IsSelfAdjoint (∑ j ∈ s, W j)) {τ : ℝ} (hτ : 0 ≤ τ) {S : A} (hS : ‖S‖ ≤ 1) {ε : ℝ}
    (hε : ‖S - exp ((-τ) • (Complex.I • (K + ∑ j ∈ s, W j)))‖ ≤ ε) (R : unitary A)
    (hR : Commute (R : A) K) {M : ℕ} (hM : 0 < M) {m : ι → ℤ} (hm : ∀ j ∈ s, ¬(M : ℤ) ∣ m j)
    (hW : ∀ j ∈ s, conjIsometry R (W j) =
      Complex.exp (2 * Real.pi * Complex.I / M) ^ m j • W j) (N : ℕ) :
    ‖((R : A) * S) ^ N - (R : A) ^ N * exp ((-(N * τ)) • (Complex.I • K))‖ ≤
      N * ε + τ * (M / 2 * (∑ j ∈ s, ‖W j‖ + 3 / 2 * (N * τ) *
        (∑ j ∈ s, ‖⁅K, W j⁆‖ + (∑ j ∈ s, ‖W j‖) * ‖∑ j ∈ s, W j‖))) := by
  have hζ := Complex.isPrimitiveRoot_exp M hM.ne'
  set ζ := Complex.exp (2 * Real.pi * Complex.I / M) with hζdef
  have hpow : ∀ j ∈ s, ∀ n, conjIsometry (stepProd (fun _ ↦ R) n) (W j) =
      (ζ ^ m j) ^ n • W j := fun j hj n ↦ by
    rw [conjIsometry_stepProd_const_apply]
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ']
      change conjIsometry R ((conjIsometry R ^ n) (W j)) = _
      rw [ih, map_smul, hW j hj, smul_smul, pow_succ]
  have hM1 : ∀ j, (ζ ^ m j) ^ M = 1 := fun j ↦ by
    rw [← zpow_natCast, zpow_comm, zpow_natCast, hζ.pow_eq_one, one_zpow]
  have h := norm_stepProd_unitary_mul_sub_exp_le_of_sum_eq_zero hK hV hτ hS hε (fun _ ↦ R)
    (fun _ ↦ hR) hM (fun j hj n ↦ by rw [hpow j hj, hpow j hj, pow_add, hM1, mul_one])
    (fun j hj ↦ by
      rw [sum_congr rfl fun n _ ↦ hpow j hj n, ← sum_smul]
      have h1 : ζ ^ m j - 1 ≠ 0 := sub_ne_zero.2 fun h1 ↦
        hm j hj ((hζ.zpow_eq_one_iff_dvd _).1 h1)
      have h2 := geom_sum_mul (ζ ^ m j) M
      rw [hM1, sub_self] at h2
      rw [(mul_eq_zero.1 h2).resolve_right h1, zero_smul]) N
  simpa using h

/-- **The angles from a colouring.** Let `χ` colour the sites with the colours `0, …, m - 1`, let
`q` be a nonzero integer charge with `|q_v| ≤ w` supported in a set `Z` on which `χ` is injective.
For `a_v = (w + 1)^{χ(v)}` the number `Σ_v a_v q_v` is not a multiple of `M = (w + 1)^m`. -/
theorem not_dvd_sum_pow_mul {V : Type*} [Fintype V] {χ : V → ℕ} {m w : ℕ} (hχ : ∀ v, χ v < m)
    {Z : Finset V} (hZ : Set.InjOn χ (Z : Set V)) {q : V → ℤ} (hq0 : ∀ v ∉ Z, q v = 0)
    (hqw : ∀ v, |q v| ≤ w) (hq : q ≠ 0) :
    ¬(((w + 1) ^ m : ℕ) : ℤ) ∣ ∑ v, ((w : ℤ) + 1) ^ χ v * q v := by
  classical
  have h1 : ∑ v, ((w : ℤ) + 1) ^ χ v * q v = ∑ v ∈ Z, ((w : ℤ) + 1) ^ χ v * q v :=
    (sum_subset (subset_univ Z) fun v _ hv ↦ by rw [hq0 v hv, mul_zero]).symm
  have h2 : ∑ v ∈ Z, ((w : ℤ) + 1) ^ χ v * q v ≠ 0 := fun h2 ↦ hq (funext fun v ↦ by
    by_cases hv : v ∈ Z
    · exact LGT.eq_zero_of_sum_pow_mul_eq_zero χ Z hZ q
        (fun u _ ↦ (hqw u).trans_lt (lt_add_one _)) h2 v hv
    · exact hq0 v hv)
  have h3 : |∑ v ∈ Z, ((w : ℤ) + 1) ^ χ v * q v| < ((w : ℤ) + 1) ^ m := by
    have h4 : ∑ v ∈ Z, ((w : ℤ) + 1) ^ χ v ≤ ∑ i ∈ range m, ((w : ℤ) + 1) ^ i := by
      rw [← sum_image (f := fun i ↦ ((w : ℤ) + 1) ^ i) hZ]
      exact sum_le_sum_of_subset_of_nonneg
        (fun i hi ↦ by obtain ⟨v, -, rfl⟩ := mem_image.1 hi; exact mem_range.2 (hχ v))
        fun _ _ _ ↦ by positivity
    have h5 := geom_sum_mul ((w : ℤ) + 1) m
    rw [add_sub_cancel_right] at h5
    calc _ ≤ ∑ v ∈ Z, ((w : ℤ) + 1) ^ χ v * w := (abs_sum_le_sum_abs _ _).trans
          (sum_le_sum fun v _ ↦ by
            rw [abs_mul, abs_of_nonneg (by positivity)]
            exact mul_le_mul_of_nonneg_left (hqw v) (by positivity))
      _ ≤ (∑ i ∈ range m, ((w : ℤ) + 1) ^ i) * w := by
          rw [← sum_mul]
          exact mul_le_mul_of_nonneg_right h4 (by positivity)
      _ < _ := by rw [h5]; exact sub_one_lt _
  rw [h1]
  intro h4
  refine h2 (Int.eq_zero_of_abs_lt_dvd h4 ?_)
  push_cast
  exact h3

/-- **Two angles on a bipartite lattice.** Let `χ` colour the sites with two colours, and let the
charge `q` be odd at two sites of different colours and zero at the others, as for a term that moves
one charge along a link. With `a_v ∈ {0, 1}` given by the colour, `Σ_v a_v q_v` is odd. -/
theorem not_two_dvd_sum_of_bipartite {V : Type*} [Fintype V] {χ : V → Bool} {x y : V}
    (hχ : χ x ≠ χ y) {q : V → ℤ} (hq0 : ∀ v, v ≠ x → v ≠ y → q v = 0) (hx : ¬(2 : ℤ) ∣ q x)
    (hy : ¬(2 : ℤ) ∣ q y) : ¬(2 : ℤ) ∣ ∑ v, (if χ v then 1 else 0) * q v := by
  classical
  have hxy : x ≠ y := fun h ↦ hχ (congrArg χ h)
  have h1 : ∑ v, (if χ v then 1 else 0) * q v =
      ∑ v ∈ {x, y}, (if χ v then 1 else 0) * q v :=
    (sum_subset (subset_univ _) fun v _ hv ↦ by
      rw [hq0 v (fun h ↦ hv (by simp [h])) fun h ↦ hv (by simp [h]), mul_zero]).symm
  rw [h1, sum_pair hxy]
  cases h2 : χ x <;> cases h3 : χ y
  · exact absurd (h2.trans h3.symm) hχ
  · simpa using hy
  · simpa using hx
  · exact absurd (h2.trans h3.symm) hχ

/-- **Angles that protect every local term, on a lattice of any size.** In a graph `Γ` whose balls
of radius `r - 1` have at most `n` sites there are integers `1 ≤ a_v ≤ (w + 1)^{n - 1}` such that
`Σ_v a_v q_v` is not a multiple of `M = (w + 1)^n` for any nonzero integer charge `q` with
`|q_v| ≤ w` that is supported in a connected set of at most `r` sites. Neither the `a_v` nor `M`
depend on the number of sites. -/
theorem exists_angles {V : Type*} [Fintype V] (Γ : SimpleGraph V) {r n : ℕ}
    (hn : ∀ x, #(graphBall Γ x (r - 1)) ≤ n) (w : ℕ) :
    ∃ a : V → ℤ, (∀ v, 1 ≤ a v ∧ a v ≤ ((w : ℤ) + 1) ^ (n - 1)) ∧
      ∀ (Z : Finset V) (q : V → ℤ), IsConnectedIn Γ Z → #Z ≤ r → (∀ v ∉ Z, q v = 0) →
        (∀ v, |q v| ≤ w) → q ≠ 0 → ¬(((w + 1) ^ n : ℕ) : ℤ) ∣ ∑ v, a v * q v := by
  obtain ⟨χ, h1, h2⟩ := exists_coloring_injOn Γ hn
  refine ⟨fun v ↦ ((w : ℤ) + 1) ^ χ v, fun v ↦ ⟨one_le_pow₀ (by lia), ?_⟩,
    fun Z q hZ hZr hq0 hqw hq ↦ not_dvd_sum_pow_mul h1 (h2 Z hZ hZr) hq0 hqw hq⟩
  exact pow_le_pow_right₀ (by lia) (by have := h1 v; lia)

/-! ### Averages over a finite group at every site -/

/-- A finite set can be enumerated periodically, beginning with a given element. -/
theorem exists_periodic_enumeration (X : Type*) [Fintype X] (x₀ : X) :
    ∃ g : ℕ → X, g 0 = x₀ ∧ (∀ n, g (n + Fintype.card X) = g n) ∧
      ∀ {E : Type*} [AddCommMonoid E] (f : X → E),
        ∑ n ∈ range (Fintype.card X), f (g n) = ∑ x, f x := by
  classical
  have h0 : 0 < Fintype.card X := Fintype.card_pos_iff.2 ⟨x₀⟩
  let e₀ := (Fintype.equivFin X).symm
  let e := e₀.trans (Equiv.swap (e₀ ⟨0, h0⟩) x₀)
  refine ⟨fun n ↦ e ⟨n % Fintype.card X, Nat.mod_lt _ h0⟩, ?_, fun n ↦ ?_, fun f ↦ ?_⟩
  · simp [e]
  · simp
  · rw [← e.sum_comp, ← Fin.sum_univ_eq_sum_range
      (fun n ↦ f (e ⟨n % Fintype.card X, Nat.mod_lt _ h0⟩))]
    exact sum_congr rfl fun i _ ↦ by simp [Nat.mod_eq_of_lt i.isLt]

/-- **The average over the colours.** Let the finite group `H` act at every site, let `c` colour the
sites, and let `X` commute with the transformations that are trivial on a set `Z`. If the average of
`X` over the group at one site `v` of `Z` vanishes, and no other site of `Z` has the colour of `v`,
then the average over the transformations that depend on the colour only vanishes. -/
theorem sum_conjIsometry_comp_eq_zero {V H κ : Type*} [Fintype H] [Group H] [Fintype κ]
    [DecidableEq κ] [DecidableEq V] (ρ : (V → H) →* unitary A) (c : V → κ) {X : A} {Z : Finset V}
    (hX : ∀ g : V → H, (∀ u ∈ Z, g u = 1) → Commute (ρ g : A) X) {v : V}
    (hc : ∀ u ∈ Z, c u = c v → u = v)
    (h0 : ∑ h : H, conjIsometry (ρ (Pi.mulSingle v h)) X = 0) :
    ∑ g : κ → H, conjIsometry (ρ fun u ↦ g (c u)) X = 0 := by
  -- the transformation of all sites of one colour is that of the site `v`
  have h1 : ∀ h : H, conjIsometry (ρ fun u ↦ (Pi.mulSingle (c v) h : κ → H) (c u)) X =
      conjIsometry (ρ (Pi.mulSingle v h)) X := fun h ↦ by
    set k : V → H := (fun u ↦ (Pi.mulSingle (c v) h : κ → H) (c u)) * (Pi.mulSingle v h)⁻¹ with hk
    have h2 : (fun u ↦ (Pi.mulSingle (c v) h : κ → H) (c u)) = k * Pi.mulSingle v h := by
      rw [hk, inv_mul_cancel_right]
    rw [h2, map_mul, conjIsometry_mul_apply, conjIsometry_apply_of_commute (hX k fun u hu ↦ ?_)]
    by_cases huv : u = v
    · subst huv; simp [hk]
    · have h3 : c u ≠ c v := fun h3 ↦ huv (hc u hu h3)
      simp [hk, huv, h3]
  have h2 : ∀ h : H, ∑ g : κ → H, conjIsometry (ρ fun u ↦ g (c u)) X =
      ∑ g : κ → H, conjIsometry (ρ fun u ↦ g (c u)) (conjIsometry (ρ (Pi.mulSingle v h)) X) :=
    fun h ↦ by
      rw [← Equiv.sum_comp (Equiv.mulLeft (Pi.mulSingle (c v) h : κ → H))
        fun g ↦ conjIsometry (ρ fun u ↦ g (c u)) X]
      refine sum_congr rfl fun g _ ↦ ?_
      rw [← h1, ← conjIsometry_mul_apply, ← map_mul]
      rfl
  have h3 : (Fintype.card H : ℂ) • ∑ g : κ → H, conjIsometry (ρ fun u ↦ g (c u)) X = 0 := by
    calc _ = ∑ h : H, ∑ g : κ → H, conjIsometry (ρ fun u ↦ g (c u)) X := by
          rw [sum_const, card_univ, Nat.cast_smul_eq_nsmul]
      _ = ∑ g : κ → H, conjIsometry (ρ fun u ↦ g (c u))
            (∑ h : H, conjIsometry (ρ (Pi.mulSingle v h)) X) := by
          rw [sum_congr rfl fun h _ ↦ h2 h, sum_comm]
          simp only [map_sum]
      _ = 0 := by simp only [h0, map_zero, sum_const_zero]
  exact (smul_eq_zero.1 h3).resolve_left (Nat.cast_ne_zero.2 Fintype.card_ne_zero)

/-- **Averages over a finite group at every site.** Let a finite group `H` act at every site of a
finite set by unitaries, `ρ(g)` for `g : V → H`, and let `c` colour the sites with finitely many
colours. There is a sequence `g_n` of transformations that depend on the colour only, with `g_0 = 1`
and the period `L = |H|^{#colours}`, with the following property. Let `K` and `V = Σ_j V_j` be
self-adjoint and let `K` be invariant. Let the average of every `V_j` over the group at one site
`v_j` vanish, let `V_j` commute with the transformations that are trivial on a set `Z_j`, and let no
other site of `Z_j` have the colour of `v_j`. Let `𝒮` have norm at most one and be within `ε` of
`e^{-iτ(K + V)}`. With `R_n = ρ(g_{n+1}) ρ(g_n)⁻¹` and `T = N τ`, `‖R_{N-1} 𝒮 ⋯ R_0 𝒮 - ρ(g_N)
e^{-iTK}‖ ≤ N ε + τ (L / 2) (Σ_j ‖V_j‖ + (3 / 2) T (Σ_j ‖[K, V_j]‖ + (Σ_j ‖V_j‖) ‖V‖))`. The
sequence depends on the group and the colours only, and `L` not on the number of sites. -/
theorem exists_schedule {V H κ : Type*} [Fintype H] [Group H] [Fintype κ]
    [DecidableEq V] (ρ : (V → H) →* unitary A) (c : V → κ) :
    ∃ g : ℕ → V → H, g 0 = 1 ∧ (∀ n, g (n + Fintype.card H ^ Fintype.card κ) = g n) ∧
      (∀ n u v, c u = c v → g n u = g n v) ∧
      ∀ {ι : Type*} {s : Finset ι} {K : A} {W : ι → A} {Z : ι → Finset V} {v : ι → V},
        IsSelfAdjoint K → (∀ g, Commute (ρ g : A) K) → IsSelfAdjoint (∑ j ∈ s, W j) →
        (∀ j ∈ s, ∀ g : V → H, (∀ u ∈ Z j, g u = 1) → Commute (ρ g : A) (W j)) →
        (∀ j ∈ s, ∀ u ∈ Z j, c u = c (v j) → u = v j) →
        (∀ j ∈ s, ∑ h : H, conjIsometry (ρ (Pi.mulSingle (v j) h)) (W j) = 0) →
        ∀ {τ : ℝ}, 0 ≤ τ → ∀ {S : A}, ‖S‖ ≤ 1 → ∀ {ε : ℝ},
        ‖S - exp ((-τ) • (Complex.I • (K + ∑ j ∈ s, W j)))‖ ≤ ε → ∀ N : ℕ,
        ‖stepProd (fun n ↦ (ρ (g (n + 1) * (g n)⁻¹) : A) * S) N -
          ρ (g N) * exp ((-(N * τ)) • (Complex.I • K))‖ ≤
          N * ε + τ * ((Fintype.card H ^ Fintype.card κ : ℕ) / 2 * (∑ j ∈ s, ‖W j‖ +
            3 / 2 * (N * τ) * (∑ j ∈ s, ‖⁅K, W j⁆‖ + (∑ j ∈ s, ‖W j‖) * ‖∑ j ∈ s, W j‖))) := by
  classical
  obtain ⟨x, hx0, hxper, hxsum⟩ := exists_periodic_enumeration (κ → H) 1
  have hcard : Fintype.card (κ → H) = Fintype.card H ^ Fintype.card κ := by simp
  rw [hcard] at hxper
  refine ⟨fun n u ↦ x n (c u), by simp [hx0]; rfl, fun n ↦ by simp only [hxper],
    fun n u v huv ↦ by simp only [huv], ?_⟩
  intro ι s K W Z v hK hρK hV hZ hc h0 τ hτ S hS ε hε N
  set g : ℕ → V → H := fun n u ↦ x n (c u) with hg
  have hprod : ∀ n, stepProd (fun n ↦ ρ (g (n + 1) * (g n)⁻¹)) n = ρ (g n) := fun n ↦ by
    induction n with
    | zero =>
      have h1 : g 0 = 1 := by funext u; simp [hg, hx0]
      rw [h1, map_one, stepProd_zero]
    | succ n ih => rw [stepProd_succ, ih, ← map_mul, inv_mul_cancel_right]
  have h := norm_stepProd_unitary_mul_sub_exp_le_of_sum_eq_zero hK hV hτ hS hε
    (fun n ↦ ρ (g (n + 1) * (g n)⁻¹)) (fun n ↦ hρK _)
    (L := Fintype.card H ^ Fintype.card κ) (pow_pos Fintype.card_pos _)
    (fun j _ n ↦ by rw [hprod, hprod]; simp only [hg, hxper])
    (fun j hj ↦ by
      simp only [hprod]
      rw [← hcard, hxsum fun y ↦ conjIsometry (ρ fun u ↦ y (c u)) (W j)]
      exact sum_conjIsometry_comp_eq_zero ρ c (hZ j hj) (hc j hj) (h0 j hj)) N
  rwa [hprod] at h

end ManyBody
