/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ConnectedColouring
import LGTLean.Net.Leakage.ShiftDecomposition
import LGTLean.Net.Leakage.WindowNet
import LGTLean.Net.ProductFormula.ChirpedEvolution
import LGTLean.Net.ProductFormula.LocalChargeSteps

/-!
# Protection of local charges for an unbounded energy, uniformly in the charges and in the volume

Let `κ` be a set of configurations, `ω = Σ_i f_i(g_i)` an energy with arbitrary functions `f_i` of
integer functions `g_i` of the configuration, for example the fluxes of the links with
`f_i(l) = (g²/2) l²`, and let `H = ω + Σ_a T_a` with bounded symmetric terms. Let `G_v` be further
integer functions, the charges that are to be conserved, for example the generators of the Gauss
law, which commute with `ω` but not with all `T_a`. The term `T_a` changes only the `g_i`,
`i ∈ Y_a`, and the `G_v`, `v ∈ Z_a`.

Let the steps `e^{-iτH}` alternate with the rotations `e^{-iθ_k Σ_v w_v G_v}`,
`θ_k = 2π (2k + 1) / (4 μ n)`, `k < n`, where the weights `w_v` are such that a violating term
changes `Σ_v w_v G_v` by at least `1` and at most `μ` in absolute value. Then every function
`h(G_x)` of a charge, `|h| ≤ 1`, is conserved by the circuit of `n` steps in the operator norm, with
the total time `t = n τ`, up to (`ManyBody.norm_conj_chirped_charge_sub_le`)
```
Σ_a (2 r + 1)^{|Y_a| + |Z_a|} 2 c_a
  ( √(|t| |τ| (1 + 2 μ (1 + ln n))) (1 + ν_a |t|) + ν_a |t| |τ| / 2 ).
```
The sum is over the terms that violate the conservation of `G_x`, `c_a` bounds `‖T_a‖`, `r` bounds
the change of the `g_i` and `G_v` by these terms, and `ν_a = 2 Σ_{a'} c_{a'}` over the terms near
`a`. The bound contains neither the functions `f_i`, nor the values of the charges, nor the size of
the system.

**The common form.** The estimate is proved for an arbitrary rotation flow and an arbitrary bounded
operator `K` that commutes with it and with `ω`: it suffices that `[Σ_a T_a, K]` is a sum of parts
that the rotations multiply by phases (`ManyBody.norm_conj_chirped_shift_sub_le`). The case of
projections that are not functions of the configuration is treated in
`LGTLean.Net.ProductFormula.ChirpedProjections`.

**Weights.** For a colouring `χ` of the charges with `N` colours, injective on every `Z_a`, one can
take `w_v = (r + 1)^{χ(v)}` and `μ = (r + 1)^N` (`ManyBody.abs_sum_pow_mul_mem_Icc`). This gives
one set of weights for all energies and all terms with a given range `r` and connected supports of a
given size (`ManyBody.exists_chirped_charge_protection`,
`ManyBody.exists_chirped_charge_protection_le`).

This file mentions no gauge theory and belongs in QICLean.

*Source.* See `LGTLean.Net.ProductFormula.ChirpedEvolution`; the bound is not taken from a source.
-/

open Finset LGT ManyBody.UnitaryFlow ProductFormula
open scoped lp

noncomputable section

namespace ManyBody

/-- **Weights that separate the changes of the charges**: if the colouring `χ` with `N` colours is
injective on `Z`, and `d` is a nonzero integer vector supported in `Z` with `|d_v| ≤ r`, then
`1 ≤ |Σ_v (r + 1)^{χ(v)} d_v| ≤ (r + 1)^N`. -/
theorem abs_sum_pow_mul_mem_Icc {V : Type*} [Fintype V] {χ : V → ℕ} {N r : ℕ} (hN : ∀ v, χ v < N)
    {Z : Finset V} (hχ : Set.InjOn χ Z) {d : V → ℤ} (hd : ∀ v, |d v| ≤ r) (h0 : ∀ v ∉ Z, d v = 0)
    {x : V} (hx : d x ≠ 0) :
    |∑ v, ((r : ℤ) + 1) ^ χ v * d v| ∈ Set.Icc 1 (((r : ℤ) + 1) ^ N) := by
  classical
  have hm : (0 : ℤ) < (r : ℤ) + 1 := by positivity
  have hs : ∑ v, ((r : ℤ) + 1) ^ χ v * d v = ∑ v ∈ Z, ((r : ℤ) + 1) ^ χ v * d v :=
    (sum_subset (subset_univ Z) fun v _ hv ↦ by rw [h0 v hv, mul_zero]).symm
  have hxZ : x ∈ Z := by
    by_contra h
    exact hx (h0 x h)
  rw [hs]
  constructor
  · refine Int.one_le_abs fun h ↦ hx ?_
    exact LGT.eq_zero_of_sum_pow_mul_eq_zero χ Z hχ d
      (fun u _ ↦ Int.lt_add_one_of_le (hd u)) h x hxZ
  · have h1 : ∑ u ∈ Z, ((r : ℤ) + 1) ^ χ u ≤ ∑ i ∈ range N, ((r : ℤ) + 1) ^ i := by
      rw [← sum_image (f := fun i ↦ ((r : ℤ) + 1) ^ i) hχ]
      exact sum_le_sum_of_subset_of_nonneg
        (fun i hi ↦ by obtain ⟨v, _, rfl⟩ := mem_image.1 hi; exact mem_range.2 (hN v))
        fun _ _ _ ↦ by positivity
    calc _ ≤ ∑ u ∈ Z, ((r : ℤ) + 1) ^ χ u * r := (abs_sum_le_sum_abs _ _).trans
          (sum_le_sum fun u _ ↦ by
            rw [abs_mul, abs_of_nonneg (by positivity)]
            exact mul_le_mul_of_nonneg_left (hd u) (by positivity))
      _ ≤ (∑ i ∈ range N, ((r : ℤ) + 1) ^ i) * ((r : ℤ) + 1 - 1) := by
          rw [← sum_mul, add_sub_cancel_right]
          exact mul_le_mul_of_nonneg_right h1 (by positivity)
      _ ≤ _ := by rw [geom_sum_mul]; linarith

variable {κ M : Type*} [AddCommGroup M] [Module ℂ M] {b : Module.Basis κ ℂ M}
  {I V ι : Type*}

/-- The matrix elements of a commutator with a multiplication operator. -/
theorem lie_diagonalL2_apply {g : κ → ℂ} {C : ℝ} (hg : ∀ k, ‖g k‖ ≤ C)
    (X : ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ)) (k j : κ) :
    ⁅X, diagonalL2 g⁆ (toL2 b (b k)) j = (g k - g j) * X (toL2 b (b k)) j := by
  rw [Ring.lie_def, sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, diagonalL2_toL2_basis b hg,
    map_smul, lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply, diagonalL2_apply hg,
    smul_eq_mul, sub_mul]

/-- The matrix elements of the evolution of an operator under a diagonal energy. -/
theorem conj_diagonalFlow_apply (ω : κ → ℝ) (t : ℝ) (X : ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ)) (k j : κ) :
    (diagonalFlow ω).conj t X (toL2 b (b k)) j =
      Complex.exp (Complex.I * (t * (ω j - ω k) : ℝ)) * X (toL2 b (b k)) j := by
  rw [conj_apply, diagonalFlow_toL2_basis, map_smul, map_smul, lp.coeFn_smul, Pi.smul_apply,
    diagonalFlow_apply, smul_eq_mul, ← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- A multiplication operator commutes with a diagonal evolution. -/
theorem commute_diagonalFlow_diagonalL2 (ω : κ → ℝ) (t : ℝ) {g : κ → ℂ} {C : ℝ}
    (hg : ∀ k, ‖g k‖ ≤ C) : Commute ((diagonalFlow ω).toCLM t) (diagonalL2 g) :=
  ContinuousLinearMap.ext fun x ↦ lp.ext (funext fun j ↦ by
    change diagonalFlow ω t (diagonalL2 g x) j = diagonalL2 g (diagonalFlow ω t x) j
    rw [diagonalFlow_apply, diagonalL2_apply hg, diagonalL2_apply hg, diagonalFlow_apply]
    ring)

/-- **The terms `T` change the charges locally**: the term `T_a` changes only the energies' charges
`g_i`, `i ∈ Y_a`, and the charges `G_v`, `v ∈ Z_a`, and the terms outside `rel a` commute with `T_a`
and change other charges. -/
structure IsLocalChange (b : Module.Basis κ ℂ M) (T : ι → Module.End ℂ M) (g : I → κ → ℤ)
    (G : V → κ → ℤ) (Y : ι → Finset I) (Z : ι → Finset V) (rel : ι → Finset ι) : Prop where
  /-- The charges of the energy that a term does not change. -/
  energy_eq : ∀ a, ∀ i ∉ Y a, ∀ k j, b.repr (T a (b k)) j ≠ 0 → g i j = g i k
  /-- The charges that a term does not change. -/
  charge_eq : ∀ a, ∀ v ∉ Z a, ∀ k j, b.repr (T a (b k)) j ≠ 0 → G v j = G v k
  /-- Terms that are not related commute. -/
  commute : ∀ a, ∀ a' ∉ rel a, Commute (T a') (T a)
  /-- Terms that are not related change different charges of the energy. -/
  disjoint_energy : ∀ a, ∀ a' ∉ rel a, Disjoint (Y a') (Y a)
  /-- Terms that are not related change different charges. -/
  disjoint_charge : ∀ a, ∀ a' ∉ rel a, Disjoint (Z a') (Z a)

/-- The terms whose support meets the support of the term `a`. -/
def meetingTerms [Fintype ι] [DecidableEq V] (S : ι → Finset V) (a : ι) : Finset ι :=
  {a' | ¬Disjoint (S a') (S a)}

/-- **The terms of a net change the charges locally**, if the operators of a region `Z` change only
the charges of the energy in a set `Y(Z)` and the charges in `Z`, and the sets `Y(Z)` of disjoint
regions are disjoint. -/
theorem isLocalChange_of_mem [Fintype ι] [DecidableEq V] {𝔄 : LocalNet ℂ V (Module.End ℂ M)}
    {T : ι → Module.End ℂ M} {g : I → κ → ℤ} {G : V → κ → ℤ} {S : ι → Finset V}
    (hS : ∀ a, T a ∈ 𝔄.region (S a)) {Y : Finset V → Finset I}
    (hY : ∀ {Z Z'}, Disjoint Z Z' → Disjoint (Y Z) (Y Z'))
    (hg : ∀ {Z X}, X ∈ 𝔄.region Z → ∀ i ∉ Y Z, ∀ k j, b.repr (X (b k)) j ≠ 0 → g i j = g i k)
    (hG : ∀ {Z X}, X ∈ 𝔄.region Z → ∀ v ∉ Z, ∀ k j, b.repr (X (b k)) j ≠ 0 → G v j = G v k) :
    IsLocalChange b T g G (Y ∘ S) S (meetingTerms S) where
  energy_eq a := hg (hS a)
  charge_eq a := hG (hS a)
  commute a a' ha := 𝔄.commute_of_disjoint (by simpa [meetingTerms] using ha) (hS a') (hS a)
  disjoint_energy a a' ha := hY (by simpa [meetingTerms] using ha)
  disjoint_charge a a' ha := by simpa [meetingTerms] using ha

variable [Fintype I] [Fintype V] [Fintype ι]
  {H : Module.End ℂ M} {f : I → ℤ → ℝ} {T : ι → Module.End ℂ M} {c : ι → ℝ}
  {g : I → κ → ℤ} {G : V → κ → ℤ} {Y : ι → Finset I} {Z : ι → Finset V} {rel : ι → Finset ι}

omit [Fintype I] [Fintype V] in
/-- Bounded symmetric terms can be added to a diagonal operator with bounded terms. -/
theorem IsDiagonalAddTerms.add_terms {ω : κ → ℝ} (h : IsDiagonalAddTerms b H ω T c) {J : Type*}
    [Fintype J] {W : J → Module.End ℂ M} {δ : J → ℝ} (hδ : ∀ j, 0 ≤ δ j)
    (hW : ∀ j, IsL2Bounded b (W j) (δ j))
    (hs : ∀ j x y, basisInner b (W j x) y = basisInner b x (W j y)) :
    IsDiagonalAddTerms b (H + ∑ j, W j) ω (Sum.elim T W) (Sum.elim c δ) where
  apply_basis k := by
    rw [LinearMap.add_apply, h.apply_basis, LinearMap.sum_apply, Fintype.sum_sum_type, add_assoc]
    rfl
  nonneg := by rintro (i | j); exacts [h.nonneg i, hδ j]
  bounded := by rintro (i | j); exacts [h.bounded i, hW j]
  symm := by rintro (i | j); exacts [h.symm i, hs j]

/-- **Conservation of an operator under steps with an unbounded energy, interlaced with rotations of
linearly growing angle**, for the Hamiltonian `H = Σ_i f_i(g_i) + Σ_a T_a` with integer functions
`g_i` of the configuration, arbitrary functions `f_i` and symmetric terms of norm at most `c_a`. Let
the rotations `R(θ) = e^{-iθN}` commute with the conserved operator `K`, let both commute with the
functions of the `g_i`, and let `[Σ_a T_a, K] = Σ_p C_p` be a sum of shifts:
* `C_p` changes every `g_i` by a fixed number `d_{p,i}`;
* `R(-θ) C_p R(θ) = e^{iθ m_p} C_p` with `1 ≤ |m_p| ≤ μ`.

Let the terms outside `rel p` commute with `C_p` and preserve the `g_i` that `C_p` changes. Then the
circuit `𝒞` of `n ≥ 1` steps `e^{-iτH}`, the step `k` followed by `R(2π (2k + 1) / (4 μ n))`,
satisfies with `t = n τ` and `ν_p = 2 Σ_{a ∈ rel p} c_a`
`‖𝒞* K 𝒞 - K‖ ≤ Σ_p ‖C_p‖ (√(|t| |τ| (1 + 2 μ (1 + ln n))) (1 + ν_p |t|) + ν_p |t| |τ| / 2)`.
The operators `N` and `K` need not be functions of the configuration: for the generators of an
abelian gauge group they are (`ManyBody.norm_conj_chirped_charge_sub_le`), for the projections of a
nonabelian one they are not (`LGTLean.Net.ProductFormula.ChirpedProjections`). -/
theorem norm_conj_chirped_shift_sub_le
    (hH : IsDiagonalAddTerms b H (fun k ↦ ∑ i, f i (g i k)) T c)
    {R : UnitaryFlow ℓ²(κ, ℂ)} {K : ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ)}
    (hRg : ∀ (φ : (I → ℤ) → ℝ) (s t : ℝ),
      Commute ((diagonalFlow fun k ↦ φ fun i ↦ g i k).toCLM s) (R.toCLM t))
    (hKg : ∀ (φ : (I → ℤ) → ℝ) (s : ℝ),
      Commute ((diagonalFlow fun k ↦ φ fun i ↦ g i k).toCLM s) K)
    (hRK : ∀ s, Commute (R.toCLM s) K) {β : Type*} [Fintype β]
    {C : β → ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ)} (hC : ∑ a, ⁅extendL2 b (T a), K⁆ = ∑ p, C p)
    {d : β → I → ℤ}
    (hd : ∀ p k j, C p (toL2 b (b k)) j ≠ 0 → ∀ i, g i j = g i k + d p i)
    {m : β → ℝ} (hm : ∀ p t, R.conj t (C p) = Complex.exp (Complex.I * (t * m p : ℝ)) • C p)
    {μ : ℝ} (hmμ : ∀ p, |m p| ∈ Set.Icc 1 μ) {rel : β → Finset ι}
    (hfar : ∀ p, ∀ a ∉ rel p, Commute (extendL2 b (T a)) (C p))
    (hfarg : ∀ p, ∀ a ∉ rel p, ∀ i, d p i ≠ 0 → ∀ k j, b.repr (T a (b k)) j ≠ 0 → g i j = g i k)
    {U : UnitaryFlow ℓ²(κ, ℂ)} (hU : IsGeneratedBy b U H) {n : ℕ} (hn : 0 < n) (τ : ℝ) :
    ‖conjIsometry (chirpedCircuit R U μ τ n) K - K‖ ≤
      ∑ p, ‖C p‖ * (√(|n * τ| * |τ| * (1 + 2 * μ * (1 + Real.log n))) *
          (1 + 2 * (∑ a ∈ rel p, c a) * |n * τ|) +
        2 * (∑ a ∈ rel p, c a) * |n * τ| * |τ| / 2) := by
  set ω : κ → ℝ := fun k ↦ ∑ i, f i (g i k) with hω
  let S : ι → ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ) := fun a ↦ extendL2 b (T a)
  have hSe : ∀ a k j, S a (toL2 b (b k)) j = b.repr (T a (b k)) j := fun a k j ↦ by
    rw [show S a (toL2 b (b k)) = toL2 b (T a (b k)) from extendL2_toL2 (hH.bounded a) _,
      toL2_apply]
  -- the evolution
  have hsum := hH.isL2Bounded_sum univ
  have hWs := hH.isSymmetric_sum univ
  have hWS : extendL2 b (∑ a, T a) = ∑ a, S a := extendL2_sum univ fun a _ ↦ hH.bounded a
  have hWs' : ((∑ a, S a : ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ)) : ℓ²(κ, ℂ) →ₗ[ℂ] ℓ²(κ, ℂ)).IsSymmetric := by
    rw [← hWS]; exact hWs
  have hU' : U = (diagonalFlow ω).perturb (∑ a, S a) hWs' := by
    rw [hU.eq_perturb (ω := ω) (A := ∑ a, T a) hH.apply_basis' hsum hWs]
    congr 1
  -- the change of the energy
  let Δ : β → κ → ℝ := fun p k ↦ ∑ i, (f i (g i k) - f i (g i k + d p i))
  have hΔ : ∀ p k j, C p (toL2 b (b k)) j ≠ 0 → ω j - ω k = -Δ p k := fun p k j hj ↦ by
    simp only [hω, Δ, ← sum_sub_distrib, ← sum_neg_distrib]
    exact sum_congr rfl fun i _ ↦ by rw [hd p k j hj i, neg_sub]
  have hmain := norm_conj_chirped_sub_le (V := diagonalFlow ω) (T := S) (c := c)
    (fun a ↦ norm_extendL2_le (hH.nonneg a) (hH.bounded a)) hWs' (R := R)
    (hRg fun l ↦ ∑ i, f i (l i)) (K := K) (hKg fun l ↦ ∑ i, f i (l i)) hRK (C := C) (by
      rw [← hC]
      simp only [S, Ring.lie_def, sum_mul, mul_sum, sum_sub_distrib])
    (Θ := fun p ↦ diagonalFlow (Δ p))
    (fun p s ↦ ext_matrixElement b fun j k ↦ by
      rw [conj_diagonalFlow_apply, mul_apply_eq_comp]
      change _ = C p (diagonalFlow (Δ p) s (toL2 b (b k))) j
      rw [diagonalFlow_toL2_basis, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
      by_cases hj : C p (toL2 b (b k)) j = 0
      · rw [hj, mul_zero, mul_zero]
      · rw [hΔ p k j hj]
        congr 2
        push_cast
        ring)
    (fun p s t ↦ commute_diagonalFlow _ _ _ _)
    (fun p s t ↦ (hRg (fun l ↦ ∑ i, (f i (l i) - f i (l i + d p i))) t s).symm)
    hm (fun p ↦ (hmμ p).1) (fun p ↦ (hmμ p).2) (near := rel) hfar
    (fun p a ha s ↦ (commute_toCLM_diagonalFlow (b := b) (fun k j hj ↦ by
      rw [hSe] at hj
      refine sum_congr rfl fun i _ ↦ ?_
      by_cases hi : d p i = 0
      · rw [hi, add_zero, add_zero, sub_self, sub_self]
      · rw [hfarg p a ha i hi k j hj]) s).symm)
    hn τ
  rwa [← hU'] at hmain

/-- **Conservation of local charges under steps with an unbounded energy, interlaced with rotations
of linearly growing angle.** Let `H = Σ_i f_i(g_i) + Σ_a T_a` with symmetric terms of norm at most
`c_a` that change the charges `g_i` and `G_v` locally (`ManyBody.IsLocalChange`). Let the terms
outside `B` preserve the charge `G_x`, and let the terms in `B` change every `g_i` and `G_v` by at
most `r`. Let the weights `w_v` satisfy `1 ≤ |Σ_v w_v d_v| ≤ μ` for all integer vectors `d` with
support in one of the `Z_a`, `a ∈ B`, `|d_v| ≤ r` and `d_x ≠ 0`. Then for every function
`|h| ≤ 1` the circuit `𝒞` of `n ≥ 1` steps `e^{-iτH}`, the step `k` followed by the rotation
`e^{-iθ_k Σ_v w_v G_v}` with `θ_k = 2π (2k + 1) / (4 μ n)`, satisfies with `t = n τ` and
`ν_a = 2 Σ_{a' ∈ rel a} c_{a'}`
`‖𝒞* h(G_x) 𝒞 - h(G_x)‖ ≤ Σ_{a ∈ B} (2 r + 1)^{|Y_a| + |Z_a|} 2 c_a`
`(√(|t| |τ| (1 + 2 μ (1 + ln n))) (1 + ν_a |t|) + ν_a |t| |τ| / 2)`. -/
theorem norm_conj_chirped_charge_sub_le
    (hH : IsDiagonalAddTerms b H (fun k ↦ ∑ i, f i (g i k)) T c)
    (hT : IsLocalChange b T g G Y Z rel) {x : V} {B : Finset ι}
    (hB : ∀ a ∉ B, ∀ k j, b.repr (T a (b k)) j ≠ 0 → G x j = G x k) {r : ℕ}
    (hg : ∀ a ∈ B, ∀ i k j, b.repr (T a (b k)) j ≠ 0 → |g i j - g i k| ≤ r)
    (hG : ∀ a ∈ B, ∀ v k j, b.repr (T a (b k)) j ≠ 0 → |G v j - G v k| ≤ r)
    {w : V → ℝ} {μ : ℝ} (hμ : 1 ≤ μ)
    (hw : ∀ a ∈ B, ∀ d : V → ℤ, (∀ v, |d v| ≤ r) → (∀ v ∉ Z a, d v = 0) → d x ≠ 0 →
      |∑ v, w v * d v| ∈ Set.Icc 1 μ)
    {U : UnitaryFlow ℓ²(κ, ℂ)} (hU : IsGeneratedBy b U H) {h : ℤ → ℂ} (hh : ∀ l, ‖h l‖ ≤ 1)
    {n : ℕ} (hn : 0 < n) (τ : ℝ) :
    ‖conjIsometry (chirpedCircuit (diagonalFlow fun k ↦ ∑ v, w v * G v k) U μ τ n)
        (diagonalL2 fun k ↦ h (G x k)) - diagonalL2 fun k ↦ h (G x k)‖ ≤
      ∑ a ∈ B, (2 * r + 1) ^ (#(Y a) + #(Z a)) * (2 * c a *
        (√(|n * τ| * |τ| * (1 + 2 * μ * (1 + Real.log n))) *
          (1 + 2 * (∑ a' ∈ rel a, c a') * |n * τ|) +
        2 * (∑ a' ∈ rel a, c a') * |n * τ| * |τ| / 2)) := by
  classical
  set N : κ → ℝ := fun k ↦ ∑ v, w v * G v k with hN
  set K : ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ) := diagonalL2 fun k ↦ h (G x k) with hK
  let S : ι → ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ) := fun a ↦ extendL2 b (T a)
  have hhx : ∀ k, ‖h (G x k)‖ ≤ 1 := fun k ↦ hh _
  have hSe : ∀ a k j, S a (toL2 b (b k)) j = b.repr (T a (b k)) j := fun a k j ↦ by
    rw [show S a (toL2 b (b k)) = toL2 b (T a (b k)) from extendL2_toL2 (hH.bounded a) _,
      toL2_apply]
  have hSn : ∀ a, ‖S a‖ ≤ c a := fun a ↦ norm_extendL2_le (hH.nonneg a) (hH.bounded a)
  -- the pieces of the violating terms
  let J : ι → Type _ := fun a ↦ {i // i ∈ Y a} ⊕ {v // v ∈ Z a}
  let ch : ∀ a, J a → κ → ℤ := fun a ↦ Sum.elim (fun i ↦ g i) fun v ↦ G v
  have hdec : ∀ a : {a // a ∈ B}, _ := fun a ↦ exists_shift_decomposition (b := b) (g := ch a)
    (r := r) (X := S a) (by
      rintro (i | v) k j hj <;> rw [hSe] at hj
      exacts [hg a a.property i k j hj, hG a a.property v k j hj])
  choose P hP hP1 using hdec
  have hcard : ∀ a, Fintype.card (J a) = #(Y a) + #(Z a) := fun a ↦ by
    simp [J, Fintype.card_sum, Fintype.card_coe]
  let β := Σ a : {a // a ∈ B}, Fin ((2 * r + 1) ^ Fintype.card (J a))
  let C : β → ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ) := fun p ↦ ⁅P p.1 p.2, K⁆
  have hP2 : ∀ p : β, ∃ d : J p.1 → ℤ, (∀ i, |d i| ≤ r) ∧
      ∀ k j, P p.1 p.2 (toL2 b (b k)) j ≠ 0 → ∀ i, ch p.1 i j = ch p.1 i k + d i :=
    fun p ↦ (hP1 p.1 p.2).2.2.2
  choose d hd1 hd2 using hP2
  -- the changes as vectors over all charges
  let dg : β → I → ℤ := fun p i ↦ if hi : i ∈ Y p.1 then d p (.inl ⟨i, hi⟩) else 0
  let dG : β → V → ℤ := fun p v ↦ if hv : v ∈ Z p.1 then d p (.inr ⟨v, hv⟩) else 0
  have hPS : ∀ (p : β) k j, P p.1 p.2 (toL2 b (b k)) j ≠ 0 → b.repr (T p.1 (b k)) j ≠ 0 :=
    fun p k j hj ↦ by rw [← hSe]; exact (hP1 p.1 p.2).2.1 k j hj
  have hdg : ∀ (p : β) k j, P p.1 p.2 (toL2 b (b k)) j ≠ 0 → ∀ i, g i j = g i k + dg p i :=
    fun p k j hj i ↦ by
      simp only [dg]
      split_ifs with hi
      · exact hd2 p k j hj (.inl ⟨i, hi⟩)
      · rw [hT.energy_eq _ i hi k j (hPS p k j hj), add_zero]
  have hdG : ∀ (p : β) k j, P p.1 p.2 (toL2 b (b k)) j ≠ 0 → ∀ v, G v j = G v k + dG p v :=
    fun p k j hj v ↦ by
      simp only [dG]
      split_ifs with hv
      · exact hd2 p k j hj (.inr ⟨v, hv⟩)
      · rw [hT.charge_eq _ v hv k j (hPS p k j hj), add_zero]
  -- the pieces of the commutator
  have hCe : ∀ (p : β) k j, C p (toL2 b (b k)) j ≠ 0 →
      P p.1 p.2 (toL2 b (b k)) j ≠ 0 ∧ dG p x ≠ 0 := fun p k j hj ↦ by
    rw [lie_diagonalL2_apply hhx] at hj
    have h1 := right_ne_zero_of_mul hj
    refine ⟨h1, fun h2 ↦ left_ne_zero_of_mul hj ?_⟩
    rw [hdG p k j h1 x, h2, add_zero, sub_self]
  have hC0 : ∀ p, C p ≠ 0 → dG p x ≠ 0 := fun p hp h2 ↦ hp <|
    ext_matrixElement b fun j k ↦ by
      by_contra h1
      exact (hCe p k j h1).2 h2
  have hCn : ∀ p : β, ‖C p‖ ≤ 2 * c p.1 := fun p ↦ by
    have h1 : ‖P p.1 p.2‖ ≤ c p.1 := (hP1 p.1 p.2).1.trans (hSn _)
    have h2 : ‖K‖ ≤ 1 := norm_diagonalL2_le zero_le_one hhx
    calc ‖C p‖ ≤ ‖P p.1 p.2‖ * ‖K‖ + ‖K‖ * ‖P p.1 p.2‖ :=
          (norm_sub_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      _ = 2 * (‖P p.1 p.2‖ * ‖K‖) := by ring
      _ ≤ 2 * (c p.1 * 1) := by
          gcongr
          exact hH.nonneg _
      _ = _ := by rw [mul_one]
  have hC : ∑ a, ⁅S a, K⁆ = ∑ p, C p := by
    have h2 : ∑ a, ⁅S a, K⁆ = ∑ a ∈ B, ⁅S a, K⁆ :=
      (sum_subset (subset_univ B) fun a _ ha ↦ ext_matrixElement b fun j k ↦ by
        rw [lie_diagonalL2_apply hhx, hSe]
        by_cases hj : b.repr (T a (b k)) j = 0
        · rw [hj, mul_zero]; rfl
        · rw [hB a ha k j hj, sub_self, zero_mul]; rfl).symm
    rw [h2, ← sum_coe_sort B, Fintype.sum_sigma]
    refine sum_congr rfl fun a _ ↦ ?_
    rw [hP a]
    simp only [Ring.lie_def, sum_mul, mul_sum, sum_sub_distrib, C]
  -- the change of the rotated charge
  let m : β → ℝ := fun p ↦ if C p = 0 then 1 else ∑ v, w v * dG p v
  have hm : ∀ p k j, C p (toL2 b (b k)) j ≠ 0 → N j - N k = m p := fun p k j hj ↦ by
    have h1 : C p ≠ 0 := fun h ↦ hj (by rw [h]; rfl)
    simp only [hN, m, ite_eq_right h1, ← sum_sub_distrib]
    refine sum_congr rfl fun v _ ↦ ?_
    rw [hdG p k j (hCe p k j hj).1 v]
    push_cast
    ring
  have hmμ : ∀ p, |m p| ∈ Set.Icc 1 μ := fun p ↦ by
    simp only [m]
    split_ifs with h1
    · rw [abs_one]
      exact ⟨le_rfl, hμ⟩
    · refine hw p.1 p.1.property _ (fun v ↦ ?_) (fun v hv ↦ dite_eq_right hv) (hC0 p h1)
      simp only [dG]
      split_ifs with hv
      · exact hd1 p _
      · simp
  have hfar1 : ∀ (p : β), ∀ a ∉ rel p.1, ∀ i, ∀ k j, S a (toL2 b (b k)) j ≠ 0 →
      ch p.1 i j = ch p.1 i k := fun p a ha i k j hj ↦ by
    rw [hSe] at hj
    rcases i with i | v
    · exact hT.energy_eq a i (disjoint_right.1 (hT.disjoint_energy _ a ha) i.property) k j hj
    · exact hT.charge_eq a v (disjoint_right.1 (hT.disjoint_charge _ a ha) v.property) k j hj
  have hmain := norm_conj_chirped_shift_sub_le hH (R := diagonalFlow N) (K := K)
    (fun φ s t ↦ commute_diagonalFlow _ _ _ _) (fun φ s ↦ commute_diagonalFlow_diagonalL2 _ _ hhx)
    (fun s ↦ commute_diagonalFlow_diagonalL2 _ _ hhx) hC (d := dg)
    (fun p k j hj ↦ hdg p k j (hCe p k j hj).1) (m := m) (fun p t ↦ ext_matrixElement b fun j k ↦ by
      rw [conj_diagonalFlow_apply, smul_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
      by_cases hj : C p (toL2 b (b k)) j = 0
      · rw [hj, mul_zero, mul_zero]
      · rw [hm p k j hj])
    hmμ (rel := fun p ↦ rel p.1)
    (fun p a ha ↦ by
      by_cases h0 : C p = 0
      · rw [h0]
        exact Commute.zero_right _
      have hxZ : x ∈ Z p.1 := by
        by_contra hx
        exact hC0 p h0 (dite_eq_right hx)
      have h1 : Commute (S a) (P p.1 p.2) := (hP1 p.1 p.2).2.2.1 _ (by
        change _ * _ = _ * _
        rw [← extendL2_mul (hH.nonneg _) (hH.bounded _) (hH.bounded _),
          ← extendL2_mul (hH.nonneg _) (hH.bounded _) (hH.bounded _),
          (hT.commute _ a ha).eq]) (hfar1 p a ha)
      have h2 : Commute (S a) K := sub_eq_zero.1 <| ext_matrixElement b fun j k ↦ by
        have h3 := lie_diagonalL2_apply (b := b) hhx (S a) k j
        rw [Ring.lie_def] at h3
        rw [h3, hSe]
        by_cases hj : b.repr (T a (b k)) j = 0
        · rw [hj, mul_zero]; rfl
        · rw [hT.charge_eq a x (disjoint_right.1 (hT.disjoint_charge _ a ha) hxZ) k j hj,
            sub_self, zero_mul]; rfl
      exact (h1.mul_right h2).sub_right (h2.mul_right h1))
    (fun p a ha i hi k j hj ↦ hT.energy_eq a i (disjoint_right.1 (hT.disjoint_energy _ a ha) (by
      by_contra h
      exact hi (dite_eq_right h))) k j hj)
    hU hn τ
  refine hmain.trans ?_
  have hlog : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  have hc0 : ∀ a, 0 ≤ ∑ a' ∈ rel a, c a' := fun a ↦ sum_nonneg fun _ _ ↦ hH.nonneg _
  rw [← sum_coe_sort B, Fintype.sum_sigma]
  refine sum_le_sum fun a _ ↦ ?_
  set q₀ : ℝ := √(|n * τ| * |τ| * (1 + 2 * μ * (1 + Real.log n))) *
    (1 + 2 * (∑ a' ∈ rel a, c a') * |n * τ|) + 2 * (∑ a' ∈ rel a, c a') * |n * τ| * |τ| / 2 with hq₀
  have hq : 0 ≤ q₀ := by
    have := hc0 a
    positivity
  refine (sum_le_card_nsmul univ (fun q ↦ ‖C ⟨a, q⟩‖ * q₀) (2 * c a * q₀) fun q _ ↦
    mul_le_mul_of_nonneg_right (hCn ⟨a, q⟩) hq).trans_eq ?_
  rw [card_univ, Fintype.card_fin, hcard, nsmul_eq_mul]
  push_cast
  rfl

/-- If a unitary operator `𝒞` conserves `K` up to an error and `K y = 0`, then `K 𝒞 y` is small. -/
theorem norm_apply_le_of_conjIsometry {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (𝒞 : unitary (E →L[ℂ] E)) {K : E →L[ℂ] E} {y : E} (hy : K y = 0) :
    ‖K ((𝒞 : E →L[ℂ] E) y)‖ ≤ ‖conjIsometry 𝒞 K - K‖ * ‖y‖ := by
  have h4 : (𝒞 : E →L[ℂ] E) ((conjIsometry 𝒞 K - K) y) = K ((𝒞 : E →L[ℂ] E) y) := by
    rw [sub_apply, hy, sub_zero, conjIsometry_apply, mul_assoc]
    change ((𝒞 : E →L[ℂ] E) * (star (𝒞 : E →L[ℂ] E) * (K * (𝒞 : E →L[ℂ] E)))) y = _
    rw [← mul_assoc, Unitary.mul_star_self_of_mem 𝒞.property, one_mul]
    rfl
  rw [← h4]
  calc _ ≤ ‖(𝒞 : E →L[ℂ] E)‖ * ‖(conjIsometry 𝒞 K - K) y‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ 1 * (‖conjIsometry 𝒞 K - K‖ * ‖y‖) :=
        mul_le_mul (CStarRing.norm_le_one_of_mem_unitary 𝒞.property)
          (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _) zero_le_one
    _ = _ := one_mul _

/-- The sum of the bounds of the terms, with a uniform bound of the strength of the terms near each
of them. -/
theorem sum_mul_chirp_le {J : Type*} {s : Finset J} {C δ S : J → ℝ} {C₀ δ₀ ν₀ q t τ : ℝ}
    (hC : ∀ j ∈ s, C j ≤ C₀) (hC₀ : 0 ≤ C₀) (hδ : ∀ j ∈ s, 0 ≤ δ j) (hδ₀ : ∑ j ∈ s, δ j ≤ δ₀)
    (hS : ∀ j ∈ s, 0 ≤ S j) (hν : ∀ j ∈ s, 2 * S j ≤ ν₀) (hν₀ : 0 ≤ ν₀) (hq : 0 ≤ q) :
    ∑ j ∈ s, C j * (δ j * (q * (1 + 2 * S j * |t|) + 2 * S j * |t| * |τ| / 2)) ≤
      C₀ * (δ₀ * (q * (1 + ν₀ * |t|) + ν₀ * |t| * |τ| / 2)) := by
  calc _ ≤ ∑ j ∈ s, δ j * (C₀ * (q * (1 + ν₀ * |t|) + ν₀ * |t| * |τ| / 2)) := by
        refine sum_le_sum fun j hj ↦ ?_
        have h2 := hν j hj
        have h3 := hδ j hj
        have h4 := hS j hj
        calc _ ≤ C₀ * (δ j * (q * (1 + ν₀ * |t|) + ν₀ * |t| * |τ| / 2)) := by
              gcongr
              exact hC j hj
          _ = _ := by ring
    _ ≤ δ₀ * (C₀ * (q * (1 + ν₀ * |t|) + ν₀ * |t| * |τ| / 2)) := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right hδ₀ (by positivity)
    _ = _ := by ring

/-- **From conserved functions of a charge to the states with a definite charge.** If a unitary
operator `𝒞` conserves all functions `h(G)`, `|h| ≤ 1`, up to `δ` in the norm, and `G = n` in the
state `y`, then the part of `𝒞 y` with `G ≠ n` has norm at most `δ ‖y‖`. -/
theorem norm_sub_starProjection_le_of_conjIsometry {κ α : Type*}
    {𝒞 : unitary (ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ))} {G : κ → α} {δ : ℝ}
    (h : ∀ h : α → ℂ, (∀ l, ‖h l‖ ≤ 1) → ‖conjIsometry 𝒞 (diagonalL2 fun k ↦ h (G k)) -
      diagonalL2 fun k ↦ h (G k)‖ ≤ δ) {n : α} {y : ℓ²(κ, ℂ)}
    (hy : y ∈ cutoffSpace fun k ↦ G k = n) :
    ‖(𝒞 : ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ)) y -
      (cutoffSpace fun k ↦ G k = n).starProjection ((𝒞 : ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ)) y)‖ ≤
      δ * ‖y‖ := by
  classical
  have h1 : ∀ l : α, ‖(if l = n then 0 else 1 : ℂ)‖ ≤ 1 := fun l ↦ by split_ifs <;> simp
  have h2 := h (fun l ↦ if l = n then 0 else 1) h1
  set K : ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ) := diagonalL2 fun k ↦ if G k = n then 0 else 1 with hK
  have h3 : K y = 0 := diagonalL2_apply_eq_zero (fun k ↦ h1 (G k)) (fun k hk ↦ ite_eq_left hk) hy
  rw [sub_starProjection_cutoffSpace, ← hK]
  exact (norm_apply_le_of_conjIsometry 𝒞 h3).trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))

/-! ### One set of weights for all local perturbations -/

section Weights

omit [Fintype I] [Fintype ι]

variable (b) in
/-- **Conservation of local charges by rotations that do not depend on the Hamiltonian.** Let the
balls of radius `z - 1` of a graph `Γ` on the charges have at most `N` elements. There are integers
`1 ≤ a_v ≤ (r + 1)^{N - 1}` with the following property. Let
`H = Σ_i f_i(g_i) + Σ_a T_a + Σ_j W_j` with bounded symmetric terms that change the `g_i` and the
charges `G_v` locally. Let the `T_a` preserve all `G_v`, let the `W_j`, `‖W_j‖ ≤ δ_j`, change the
`g_i` and the `G_v` by at most `r`, and the `G_v` only in a connected set `Z_j` of at most `z`
elements. Let `𝒞` be the circuit of `n ≥ 1` steps `e^{-iτH}`, the step `k` followed by the rotation
`e^{-iθ_k Σ_v a_v G_v}`, `θ_k = 2π (2k + 1) / (4 μ n)`, `μ = (r + 1)^N`. Then for every charge
`G_x` and every function `|h| ≤ 1`, with `t = n τ` and `ν_j` twice the strength of the terms near
`W_j`, `‖𝒞* h(G_x) 𝒞 - h(G_x)‖ ≤ Σ_{j : x ∈ Z_j} (2 r + 1)^{|Y_j| + |Z_j|} 2 δ_j`
`(√(|t| |τ| (1 + 2 μ (1 + ln n))) (1 + ν_j |t|) + ν_j |t| |τ| / 2)`. -/
theorem exists_chirped_charge_protection (Γ : SimpleGraph V) {z N : ℕ}
    (hN : ∀ x, #(graphBall Γ x (z - 1)) ≤ N) (r : ℕ) :
    ∃ a : V → ℤ, (∀ v, 1 ≤ a v ∧ a v ≤ (r + 1) ^ (N - 1)) ∧
      ∀ {I ι J : Type*} [Fintype I] [Fintype ι] [Fintype J] [DecidableEq V] {H : Module.End ℂ M}
        {f : I → ℤ → ℝ} {g : I → κ → ℤ} {G : V → κ → ℤ} {T : ι → Module.End ℂ M}
        {W : J → Module.End ℂ M} {c : ι → ℝ} {δ : J → ℝ} {Y₀ : ι → Finset I} {Y : J → Finset I}
        {Z₀ : ι → Finset V} {Z : J → Finset V} {rel : ι ⊕ J → Finset (ι ⊕ J)}
        {U : UnitaryFlow ℓ²(κ, ℂ)},
        IsDiagonalAddTerms b H (fun k ↦ ∑ i, f i (g i k)) (Sum.elim T W) (Sum.elim c δ) →
        IsLocalChange b (Sum.elim T W) g G (Sum.elim Y₀ Y) (Sum.elim Z₀ Z) rel →
        (∀ i v k j, b.repr (T i (b k)) j ≠ 0 → G v j = G v k) →
        (∀ l i k j, b.repr (W l (b k)) j ≠ 0 → |g i j - g i k| ≤ r) →
        (∀ l v k j, b.repr (W l (b k)) j ≠ 0 → |G v j - G v k| ≤ r) →
        (∀ j, IsConnectedIn Γ (Z j)) → (∀ j, #(Z j) ≤ z) → IsGeneratedBy b U H →
        ∀ (x : V) {h : ℤ → ℂ}, (∀ l, ‖h l‖ ≤ 1) → ∀ {n : ℕ}, 0 < n → ∀ τ : ℝ,
        ‖conjIsometry (chirpedCircuit (diagonalFlow fun k ↦ ∑ v, (a v : ℝ) * G v k) U
              ((r + 1 : ℝ) ^ N) τ n) (diagonalL2 fun k ↦ h (G x k)) -
            diagonalL2 fun k ↦ h (G x k)‖ ≤
          ∑ j with x ∈ Z j, (2 * r + 1 : ℝ) ^ (#(Y j) + #(Z j)) * (2 * δ j *
            (√(|n * τ| * |τ| * (1 + 2 * (r + 1 : ℝ) ^ N * (1 + Real.log n))) *
              (1 + 2 * (∑ i ∈ rel (.inr j), Sum.elim c δ i) * |n * τ|) +
              2 * (∑ i ∈ rel (.inr j), Sum.elim c δ i) * |n * τ| * |τ| / 2)) := by
  classical
  obtain ⟨χ, hχN, hχ⟩ := exists_coloring_injOn Γ hN
  refine ⟨fun v ↦ ((r : ℤ) + 1) ^ χ v, fun v ↦ ⟨one_le_pow₀ (by lia),
    pow_le_pow_right₀ (by lia) (Nat.le_sub_one_of_lt (hχN v))⟩, ?_⟩
  intro I ι J _ _ _ _ H f g G T W c δ Y₀ Y Z₀ Z rel U hH hT hT0 hg hG hconn hz hU x h hh n hn τ
  have key := norm_conj_chirped_charge_sub_le hH hT (x := x)
    (B := ({j | x ∈ Z j} : Finset J).map Function.Embedding.inr) (r := r)
    (w := fun v ↦ ((((r : ℤ) + 1) ^ χ v : ℤ) : ℝ)) (μ := (r + 1 : ℝ) ^ N)
    (by
      rintro (i | j) hi k k' hk
      · exact hT0 i x k k' hk
      · exact hT.charge_eq (.inr j) x (fun hx ↦ hi (by simpa using hx)) k k' hk)
    (by
      intro i hi
      obtain ⟨j, -, rfl⟩ := mem_map.1 hi
      exact hg j)
    (by
      intro i hi
      obtain ⟨j, -, rfl⟩ := mem_map.1 hi
      exact hG j)
    (one_le_pow₀ (by linarith [show (0 : ℝ) ≤ r by positivity]))
    (by
      intro i hi d hd hd0 hdx
      obtain ⟨j, -, rfl⟩ := mem_map.1 hi
      have h1 := abs_sum_pow_mul_mem_Icc hχN (hχ (Z j) (hconn j) (hz j)) hd hd0 hdx
      have h2 : ∑ v, ((((r : ℤ) + 1) ^ χ v : ℤ) : ℝ) * d v =
          ((∑ v, ((r : ℤ) + 1) ^ χ v * d v : ℤ) : ℝ) := by push_cast; rfl
      rw [h2, ← Int.cast_abs]
      exact ⟨by exact_mod_cast h1.1, by exact_mod_cast h1.2⟩)
    hU hh hn τ
  rw [sum_map] at key
  exact key

variable (b) in
/-- **Conservation of local charges uniformly in the size of the system.** In the setting of
`ManyBody.exists_chirped_charge_protection` let `Σ_{j : v ∈ Z_j} δ_j ≤ δ₀` for every charge, let the
terms near a `W_j` have total strength at most `ν₀ / 2`, and let `|Y_j| + |Z_j| ≤ p`. Then for every
charge `G_x` and every function `|h| ≤ 1`
`‖𝒞* h(G_x) 𝒞 - h(G_x)‖ ≤`
`(2 r + 1)^p 2 δ₀ (√(|t| |τ| (1 + 2 μ (1 + ln n))) (1 + ν₀ |t|) + ν₀ |t| |τ| / 2)`;
and if `G_x = l` in the state `y`, the part of `𝒞 y` with `G_x ≠ l` has at most this norm times
`‖y‖`. -/
theorem exists_chirped_charge_protection_le (Γ : SimpleGraph V) {z N : ℕ}
    (hN : ∀ x, #(graphBall Γ x (z - 1)) ≤ N) (r : ℕ) :
    ∃ a : V → ℤ, (∀ v, 1 ≤ a v ∧ a v ≤ (r + 1) ^ (N - 1)) ∧
      ∀ {I ι J : Type*} [Fintype I] [Fintype ι] [Fintype J] [DecidableEq V] {H : Module.End ℂ M}
        {f : I → ℤ → ℝ} {g : I → κ → ℤ} {G : V → κ → ℤ} {T : ι → Module.End ℂ M}
        {W : J → Module.End ℂ M} {c : ι → ℝ} {δ : J → ℝ} {Y₀ : ι → Finset I} {Y : J → Finset I}
        {Z₀ : ι → Finset V} {Z : J → Finset V} {rel : ι ⊕ J → Finset (ι ⊕ J)}
        {U : UnitaryFlow ℓ²(κ, ℂ)} {p : ℕ} {δ₀ ν₀ : ℝ},
        IsDiagonalAddTerms b H (fun k ↦ ∑ i, f i (g i k)) (Sum.elim T W) (Sum.elim c δ) →
        IsLocalChange b (Sum.elim T W) g G (Sum.elim Y₀ Y) (Sum.elim Z₀ Z) rel →
        (∀ i v k j, b.repr (T i (b k)) j ≠ 0 → G v j = G v k) →
        (∀ l i k j, b.repr (W l (b k)) j ≠ 0 → |g i j - g i k| ≤ r) →
        (∀ l v k j, b.repr (W l (b k)) j ≠ 0 → |G v j - G v k| ≤ r) →
        (∀ j, IsConnectedIn Γ (Z j)) → (∀ j, #(Z j) ≤ z) → (∀ j, #(Y j) + #(Z j) ≤ p) →
        (∀ v, ∑ j with v ∈ Z j, δ j ≤ δ₀) →
        (∀ j, 2 * ∑ i ∈ rel (.inr j), Sum.elim c δ i ≤ ν₀) → 0 ≤ ν₀ → IsGeneratedBy b U H →
        ∀ (x : V) {n : ℕ}, 0 < n → ∀ τ : ℝ,
        (∀ {h : ℤ → ℂ}, (∀ l, ‖h l‖ ≤ 1) → ‖conjIsometry (chirpedCircuit
              (diagonalFlow fun k ↦ ∑ v, (a v : ℝ) * G v k) U ((r + 1 : ℝ) ^ N) τ n)
                (diagonalL2 fun k ↦ h (G x k)) - diagonalL2 fun k ↦ h (G x k)‖ ≤
          (2 * r + 1 : ℝ) ^ p * (2 * δ₀ *
            (√(|n * τ| * |τ| * (1 + 2 * (r + 1 : ℝ) ^ N * (1 + Real.log n))) *
              (1 + ν₀ * |n * τ|) + ν₀ * |n * τ| * |τ| / 2))) ∧
        ∀ {l : ℤ} {y : ℓ²(κ, ℂ)}, y ∈ cutoffSpace (fun k ↦ G x k = l) →
          ‖(chirpedCircuit (diagonalFlow fun k ↦ ∑ v, (a v : ℝ) * G v k) U
              ((r + 1 : ℝ) ^ N) τ n : ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ)) y -
            (cutoffSpace fun k ↦ G x k = l).starProjection
              ((chirpedCircuit (diagonalFlow fun k ↦ ∑ v, (a v : ℝ) * G v k) U
              ((r + 1 : ℝ) ^ N) τ n : ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ)) y)‖ ≤
          (2 * r + 1 : ℝ) ^ p * (2 * δ₀ *
            (√(|n * τ| * |τ| * (1 + 2 * (r + 1 : ℝ) ^ N * (1 + Real.log n))) *
              (1 + ν₀ * |n * τ|) + ν₀ * |n * τ| * |τ| / 2)) * ‖y‖ := by
  obtain ⟨a, ha, key⟩ := exists_chirped_charge_protection b Γ hN r
  refine ⟨a, ha, ?_⟩
  intro I ι J _ _ _ _ H f g G T W c δ Y₀ Y Z₀ Z rel U p δ₀ ν₀ hH hT hT0 hg hG hconn hz hp hδ hν hν0
    hU x n hn τ
  have h1 : ∀ {h : ℤ → ℂ}, (∀ l, ‖h l‖ ≤ 1) → _ := fun hh ↦
    (key hH hT hT0 hg hG hconn hz hU x hh hn τ).trans (?_ : _ ≤ (2 * r + 1 : ℝ) ^ p * (2 * δ₀ *
      (√(|n * τ| * |τ| * (1 + 2 * (r + 1 : ℝ) ^ N * (1 + Real.log n))) *
        (1 + ν₀ * |n * τ|) + ν₀ * |n * τ| * |τ| / 2)))
  · exact ⟨h1, norm_sub_starProjection_le_of_conjIsometry fun h hh ↦ h1 hh⟩
  · have h2 := sum_mul_chirp_le (s := {j | x ∈ Z j}) (t := n * τ) (τ := τ)
      (C := fun j ↦ (2 * r + 1 : ℝ) ^ (#(Y j) + #(Z j)) * 2) (C₀ := (2 * r + 1 : ℝ) ^ p * 2)
      (δ := δ)
      (S := fun j ↦ ∑ i ∈ rel (.inr j), Sum.elim c δ i) (fun j _ ↦ by
        gcongr
        · linarith [show (0 : ℝ) ≤ 2 * r by positivity]
        · exact hp j) (by positivity)
      (fun j _ ↦ hH.nonneg (.inr j)) (hδ x) (fun j _ ↦ sum_nonneg fun i _ ↦ hH.nonneg i)
      (fun j _ ↦ hν j) hν0
      (Real.sqrt_nonneg (|n * τ| * |τ| * (1 + 2 * (r + 1 : ℝ) ^ N * (1 + Real.log n))))
    simpa only [mul_assoc] using h2

end Weights

end ManyBody

end
