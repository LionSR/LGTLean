/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Feshbach.Resolvent
import LGTLean.Net.MinMax

/-!
# The Feshbach–Schur self-energy at every order

Let `K` be a subspace of a complex inner product space of any dimension, with orthogonal
projection `P`, let `h` be a symmetric operator which preserves `K`, and `V` any symmetric
operator. Fix an energy `c`, and let `R` be the reduced resolvent of `h - c`, the inverse of
`h - c` on `Kᗮ`. The amplitude in `Kᗮ` of an eigenvector `φ + θ` of `h + V` with eigenvalue `c`
is `θ = -(R V - R V R V + R V R V R V - …) φ`, and the self-energy operator on `K`,

  `F_n(c) = P (h - c + V) P - P V (R V - R V R V + … ± (R V)ⁿ) P`,

annihilates `φ` up to an error of order `n + 2` in `V`. This is the Feshbach–Schur method. It
yields the following, for every order and without an assumption on the dimension.

* For an eigenvector `ψ` of `h + V` with eigenvalue `c`, real or complex,
  `‖F_n(c) P ψ‖ ≤ v (v / g)ⁿ ‖ψ - P ψ‖`, with `‖V‖ ≤ v` and `‖(h - c) x‖ ≥ g ‖x‖` on `Kᗮ`
  (`LGT.Feshbach.norm_selfEnergy_le`).
* The spectrum of `h + V` at `c` is that of `F_{2n}(c)` at `0`, with multiplicity and in both
  directions: with the min–max levels of `LGT.Feshbach.level`, if the `k`-th level of
  `F_{2n}(c)` is negative, the `k`-th level of `h + V` is at most `c`
  (`LGT.Feshbach.level_le_of_level_selfEnergy_lt`); and if the `k`-th level of `h + V` is below
  `c`, the `k`-th level of `F_{2n}(c)` is at most `v² (v / g)²ⁿ / g'`, with `g'` the gap of
  `h + V - c` on `Kᗮ` (`LGT.Feshbach.level_selfEnergy_le`).

The reason for the even order is the exact identity (`LGT.Feshbach.inner_dressing`)
`⟨φ - X_n φ, (h + V - c) (φ - X_n φ)⟩ = ⟨φ, F_{2n}(c) φ⟩`, `X_n` the first `n` orders of
`R V - R V R V + …`: the trial vector to order `n` gives the energy to order `2n + 1`.

This file states no gauge theory, and belongs in QICLean.

Source: the energy-dependent effective Hamiltonian `H_eff(z) = (H₀)₋ + Σ₋(z)` is the
self-energy method described by S. Bravyi, D. P. DiVincenzo and D. Loss, Ann. Phys. 326 (2011)
2793, arXiv:1105.0675, `longSWpaper_v5.tex`, lines 232–305, and compared there with the
Schrieffer–Wolff transformation. The bounds and their proofs are not taken from that paper. The
effective Hamiltonians which do not depend on the energy, to second and fourth order, are in
`LGTLean.Net.Feshbach.SecondOrder` and `LGTLean.Net.Feshbach.FourthOrder`.
-/

namespace LGT

namespace Feshbach

open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {K : Submodule ℂ E}

/-- **The amplitude outside `K` to `n`-th order**, `X_n = R V - R V R V + … ± (R V)ⁿ`: the
solution by iteration of `X = R (V - V X)`. -/
noncomputable def excitation (V R : E →ₗ[ℂ] E) : ℕ → E →ₗ[ℂ] E
  | 0 => 0
  | n + 1 => R ∘ₗ (V - V ∘ₗ excitation V R n)

@[simp] theorem excitation_zero (V R : E →ₗ[ℂ] E) : excitation V R 0 = 0 := rfl

theorem excitation_succ_apply (V R : E →ₗ[ℂ] E) (n : ℕ) (x : E) :
    excitation V R (n + 1) x = R (V x - V (excitation V R n x)) := rfl

variable [K.HasOrthogonalProjection]

/-- **The self-energy operator on `K`**,
`F_n = P (h + V) P - P V (R V - R V R V + … ± (R V)ⁿ) P`, for the reduced resolvent `R` of `h`:
the terms of the Feshbach–Schur effective Hamiltonian of order at most `n + 1` in `V`. The energy
`c` is subtracted from `h`. Source: the self-energy `Σ₋(z)` of arXiv:1105.0675, lines 232–305. -/
noncomputable def selfEnergy (K : Submodule ℂ E) [K.HasOrthogonalProjection] (h V R : E →ₗ[ℂ] E)
    (n : ℕ) : K →ₗ[ℂ] K :=
  (K.orthogonalProjectionOnto : E →ₗ[ℂ] K) ∘ₗ (h + V - V ∘ₗ excitation V R n) ∘ₗ K.subtype

theorem coe_selfEnergy_apply (h V R : E →ₗ[ℂ] E) (n : ℕ) (φ : K) :
    (selfEnergy K h V R n φ : E) =
      K.starProjection (h φ + V φ - V (excitation V R n φ)) := rfl

variable {h V R : E →ₗ[ℂ] E}

omit [K.HasOrthogonalProjection] in
/-- The contributions of successive orders: `X_{n+2} - X_{n+1} = -R V (X_{n+1} - X_n)`. -/
theorem excitation_sub_succ (n : ℕ) (x : E) :
    excitation V R (n + 2) x - excitation V R (n + 1) x =
      -R (V (excitation V R (n + 1) x - excitation V R n x)) := by
  calc _ = R (V x - V (excitation V R (n + 1) x)) - R (V x - V (excitation V R n x)) := rfl
    _ = _ := by rw [← map_sub R, ← map_neg R, map_sub V]; congr 1; abel

section Resolvent

variable (hR : ∀ x, R x ∈ Kᗮ ∧ h (R x) = x - K.starProjection x)
include hR

theorem excitation_mem_orthogonal (n : ℕ) (x : E) : excitation V R n x ∈ Kᗮ := by
  cases n with
  | zero => exact Kᗮ.zero_mem
  | succ n => exact (hR _).1

/-- The contribution of order `n + 1` to the amplitude, measured by `h`, is at most
`v (v / g)ⁿ ‖x‖`. -/
theorem norm_apply_excitation_sub_le {g v : ℝ} (hg : 0 < g) (hgap : ∀ x ∈ Kᗮ, g * ‖x‖ ≤ ‖h x‖)
    (hv0 : 0 ≤ v) (hv : ∀ x, ‖V x‖ ≤ v * ‖x‖) (n : ℕ) (x : E) :
    ‖h (excitation V R (n + 1) x - excitation V R n x)‖ ≤ v * (v / g) ^ n * ‖x‖ := by
  induction n with
  | zero =>
    rw [excitation_succ_apply, excitation_zero, LinearMap.zero_apply, map_zero, sub_zero,
      sub_zero, (hR _).2, pow_zero, mul_one]
    exact (norm_sub_starProjection_le _).trans (hv x)
  | succ n ih =>
    rw [excitation_sub_succ, map_neg, norm_neg, (hR _).2]
    refine (norm_sub_starProjection_le _).trans ((hv _).trans ?_)
    have h1 := (hgap _ (Kᗮ.sub_mem (excitation_mem_orthogonal hR (n + 1) x)
      (excitation_mem_orthogonal hR n x))).trans ih
    rw [mul_comm, ← le_div_iff₀ hg] at h1
    exact (mul_le_mul_of_nonneg_left h1 hv0).trans_eq (by rw [pow_succ]; ring)

/-- **Each order pairs with the amplitude as the higher orders pair with `V`**:
`⟨X_a x, h (X_{n+1} - X_n) y⟩ = ⟨V x, (X_{n+a} - X_n) y⟩`. -/
theorem inner_excitation_apply_sub (hh : h.IsSymmetric) (hV : V.IsSymmetric) (a n : ℕ) (x y : E) :
    ⟪excitation V R a x, h (excitation V R (n + 1) y - excitation V R n y)⟫_ℂ =
      ⟪V x, excitation V R (n + a) y - excitation V R n y⟫_ℂ := by
  induction a generalizing n with
  | zero => simp
  | succ a ih =>
    have hmem := Kᗮ.sub_mem (excitation_mem_orthogonal (V := V) hR (n + 1) y)
      (excitation_mem_orthogonal (V := V) hR n y)
    have h1 := ih (n + 1)
    rw [excitation_sub_succ, map_neg, (hR _).2, inner_neg_right, inner_sub_right,
      Submodule.inner_left_of_mem_orthogonal (K.starProjection_apply_mem _)
        (excitation_mem_orthogonal hR a x), sub_zero, ← hV] at h1
    rw [excitation_succ_apply, inner_resolvent_apply hh hR _ hmem, inner_sub_left,
      sub_eq_add_neg, h1, ← inner_add_right, show n + 1 + a = n + (a + 1) by ring]
    congr 1
    abel

/-- `(h + V) (φ - X_n φ)` is the self-energy operator applied to `φ`, plus the residual
`h (X_{n+1} - X_n) φ` in `Kᗮ`. -/
theorem add_apply_dressing (n : ℕ) (x : E) :
    (h + V) (x - excitation V R n x) = h x +
      K.starProjection (V (x - excitation V R n x)) +
        h (excitation V R (n + 1) x - excitation V R n x) := by
  rw [map_sub h, excitation_succ_apply, (hR _).2, LinearMap.add_apply, map_sub h, ← map_sub V]
  abel

/-- **The trial vector to order `n` gives the energy to order `2n + 1`**: for `φ ∈ K`,
`⟨φ - X_n φ, (h + V) (φ - X_n φ)⟩ = ⟨φ, F_{2n} φ⟩`. -/
theorem inner_dressing (hh : h.IsSymmetric) (hK : ∀ x ∈ K, h x ∈ K) (hV : V.IsSymmetric)
    (n : ℕ) (φ : K) :
    ⟪(φ : E) - excitation V R n φ, (h + V) (φ - excitation V R n φ)⟫_ℂ =
      ⟪φ, selfEnergy K h V R (2 * n) φ⟫_ℂ := by
  have hX := excitation_mem_orthogonal (V := V) hR n (φ : E)
  have e1 : ⟪(φ : E), h (excitation V R (n + 1) (φ : E) - excitation V R n φ)⟫_ℂ = 0 :=
    Submodule.inner_right_of_mem_orthogonal φ.property (apply_mem_orthogonal_of_forall_mem hh hK
      (Kᗮ.sub_mem (excitation_mem_orthogonal hR _ _) hX))
  have e2 : ⟪excitation V R n (φ : E), h φ⟫_ℂ = 0 :=
    Submodule.inner_left_of_mem_orthogonal (hK _ φ.property) hX
  have e3 : ⟪excitation V R n (φ : E),
      K.starProjection (V ((φ : E) - excitation V R n φ))⟫_ℂ = 0 :=
    Submodule.inner_left_of_mem_orthogonal (K.starProjection_apply_mem _) hX
  have e4 : ∀ y, ⟪(φ : E), K.starProjection y⟫_ℂ = ⟪(φ : E), y⟫_ℂ := fun y ↦ by
    rw [← K.inner_starProjection_left_eq_right,
      K.starProjection_eq_self_iff.mpr φ.property]
  rw [Submodule.coe_inner, coe_selfEnergy_apply, e4, add_apply_dressing hR, inner_sub_left,
    inner_add_right, inner_add_right, inner_add_right, inner_add_right, e1, e2, e3, e4,
    inner_excitation_apply_sub hR hh hV, ← two_mul, inner_sub_right, inner_sub_right,
    inner_add_right, map_sub, inner_sub_right, hV, hV]
  ring_nf

/-- **The self-energy operator annihilates the projection of an eigenvector up to order
`n + 2`.** Let `(h + V) ψ = 0`, with `h` preserving `K`, `‖h x‖ ≥ g ‖x‖` on `Kᗮ` and
`‖V x‖ ≤ v ‖x‖`. Then `‖F_n P ψ‖ ≤ v (v / g)ⁿ ‖ψ - P ψ‖`. For an eigenvalue `z` of `h' + V`,
real or complex, take `h = h' - z`. -/
theorem norm_selfEnergy_le (hK : ∀ x ∈ K, h x ∈ K) (hK' : ∀ x ∈ Kᗮ, h x ∈ Kᗮ) {g v : ℝ}
    (hg : 0 < g) (hgap : ∀ x ∈ Kᗮ, g * ‖x‖ ≤ ‖h x‖) (hv0 : 0 ≤ v)
    (hv : ∀ x, ‖V x‖ ≤ v * ‖x‖) (n : ℕ) {ψ : E} (hψ : (h + V) ψ = 0) :
    ‖selfEnergy K h V R n (K.orthogonalProjectionOnto ψ)‖ ≤
      v * (v / g) ^ n * ‖ψ - K.starProjection ψ‖ := by
  set φ : E := K.starProjection ψ
  set θ : E := ψ - φ
  have hφ : φ ∈ K := K.starProjection_apply_mem ψ
  have hθ : θ ∈ Kᗮ := K.sub_starProjection_mem_orthogonal ψ
  have hsum : φ + θ = ψ := add_sub_cancel φ ψ
  have h0 : h φ + h θ + V ψ = 0 := by rw [← map_add, hsum]; exact hψ
  have hP1 : h φ + K.starProjection (V ψ) = 0 := by
    have h1 := congrArg K.starProjection h0
    rwa [map_add, map_add, map_zero, K.starProjection_eq_self_iff.mpr (hK φ hφ),
      K.starProjection_apply_eq_zero_iff.mpr (hK' θ hθ), add_zero] at h1
  have hQ1 : h θ = -(V ψ - K.starProjection (V ψ)) := by
    calc h θ = (h φ + h θ + V ψ) - (h φ + K.starProjection (V ψ)) -
          (V ψ - K.starProjection (V ψ)) := by abel
      _ = _ := by rw [h0, hP1]; abel
  have ht : ∀ n, ‖θ + excitation V R n φ‖ ≤ (v / g) ^ n * ‖θ‖ := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      have hm : θ + excitation V R (n + 1) φ ∈ Kᗮ :=
        Kᗮ.add_mem hθ (excitation_mem_orthogonal hR _ _)
      have e : h (θ + excitation V R (n + 1) φ) = -(V (θ + excitation V R n φ) -
          K.starProjection (V (θ + excitation V R n φ))) := by
        rw [map_add, hQ1, excitation_succ_apply, (hR _).2, ← hsum]
        simp only [map_add, map_sub]
        abel
      have h1 := (hgap _ hm).trans_eq (by rw [e, norm_neg])
      have h2 := h1.trans ((norm_sub_starProjection_le _).trans ((hv _).trans
        (mul_le_mul_of_nonneg_left ih hv0)))
      rw [mul_comm, ← le_div_iff₀ hg] at h2
      exact h2.trans_eq (by rw [pow_succ]; ring)
  have e : (selfEnergy K h V R n (K.orthogonalProjectionOnto ψ) : E) =
      -K.starProjection (V (θ + excitation V R n φ)) := by
    rw [coe_selfEnergy_apply]
    change K.starProjection (h φ + V φ - V (excitation V R n φ)) = _
    rw [map_sub, map_add, K.starProjection_eq_self_iff.mpr (hK φ hφ),
      eq_neg_of_add_eq_zero_left hP1, ← hsum]
    simp only [map_add]
    abel
  rw [← Submodule.norm_coe, e, norm_neg]
  refine (K.norm_starProjection_apply_le _).trans ((hv _).trans ?_)
  exact (mul_le_mul_of_nonneg_left (ht n) hv0).trans_eq (by ring)

end Resolvent

omit [K.HasOrthogonalProjection] in
/-- Every order of the amplitude is bounded. -/
theorem exists_norm_excitation_le {r v : ℝ} (hv0 : 0 ≤ v) (hv : ∀ x, ‖V x‖ ≤ v * ‖x‖)
    (hr0 : 0 ≤ r) (hr : ∀ x, ‖R x‖ ≤ r * ‖x‖) (n : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ x, ‖excitation V R n x‖ ≤ C * ‖x‖ := by
  induction n with
  | zero => exact ⟨0, le_rfl, fun x ↦ by simp⟩
  | succ n ih =>
    obtain ⟨C, hC, h⟩ := ih
    refine ⟨r * (v + v * C), by positivity, fun x ↦ ?_⟩
    rw [excitation_succ_apply]
    calc _ ≤ r * (v * ‖x‖ + v * (C * ‖x‖)) := (hr _).trans (mul_le_mul_of_nonneg_left
          ((norm_sub_le _ _).trans (add_le_add (hv x)
            ((hv _).trans (mul_le_mul_of_nonneg_left (h x) hv0)))) hr0)
      _ = _ := by ring

section Levels

variable {c g v : ℝ} {k : ℕ} (hh : h.IsSymmetric) (hK : ∀ x ∈ K, h x ∈ K) (hV : V.IsSymmetric)
  (hR : ∀ x, R x ∈ Kᗮ ∧ (h - (c : ℂ) • 1) (R x) = x - K.starProjection x)

omit [K.HasOrthogonalProjection] in
/-- The quadratic form of `S - c`. -/
theorem re_inner_sub_smul (S : E →ₗ[ℂ] E) (c : ℝ) (x : E) :
    RCLike.re ⟪x, (S - (c : ℂ) • (1 : E →ₗ[ℂ] E)) x⟫_ℂ = RCLike.re ⟪x, S x⟫_ℂ - c * ‖x‖ ^ 2 := by
  rw [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, inner_sub_right,
    inner_smul_right, inner_self_eq_norm_sq_to_K, map_sub]
  congr 1
  rw [← RCLike.ofReal_pow]
  exact (RCLike.re_ofReal_mul c _).trans (by rw [RCLike.ofReal_re])

omit [K.HasOrthogonalProjection] in
theorem isSymmetric_sub_smul (hh : h.IsSymmetric) (c : ℝ) :
    (h - (c : ℂ) • (1 : E →ₗ[ℂ] E)).IsSymmetric :=
  hh.sub (LinearMap.IsSymmetric.one.smul (Complex.conj_ofReal c))

include hh hK hV hR

private theorem re_inner_dressing (n : ℕ) (φ : K) :
    RCLike.re ⟪(φ : E) - excitation V R n φ, (h + V) (φ - excitation V R n φ)⟫_ℂ -
        c * ‖(φ : E) - excitation V R n φ‖ ^ 2 =
      RCLike.re ⟪φ, selfEnergy K (h - (c : ℂ) • 1) V R (2 * n) φ⟫_ℂ := by
  rw [← inner_dressing hR (isSymmetric_sub_smul hh c) (fun x hx ↦ K.sub_mem (hK x hx)
    (K.smul_mem _ hx)) hV, sub_add_eq_add_sub, re_inner_sub_smul]

/-- **Upper bound for the spectrum at every order.** If the `k`-th level of `F_{2n}(c)` is
negative, the `k`-th level of `h + V` is at most `c`. -/
theorem level_le_of_level_selfEnergy_lt {b : ℝ}
    (hb : ∀ x, b * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, (h + V) x⟫_ℂ) (n : ℕ)
    (hk : ∃ W : Submodule ℂ K, k < Module.finrank ℂ W)
    (hlt : level (selfEnergy K (h - (c : ℂ) • 1) V R (2 * n)) k < 0) : level (h + V) k ≤ c := by
  refine level_le_of_map hb hk hlt ((LinearMap.id - excitation V R n) ∘ₗ K.subtype)
    fun φ hφ0 hφ ↦ ⟨fun h0 ↦ hφ0 ?_, ?_⟩
  · have h1 := congrArg K.starProjection h0
    change K.starProjection ((φ : E) - excitation V R n φ) = _ at h1
    rwa [map_zero, map_sub, K.starProjection_eq_self_iff.mpr φ.property,
      K.starProjection_apply_eq_zero_iff.mpr (excitation_mem_orthogonal hR n _), sub_zero,
      Submodule.coe_eq_zero] at h1
  · rw [zero_mul, ← re_inner_dressing hh hK hV hR] at hφ
    exact sub_nonpos.mp hφ

/-- **Lower bound for the spectrum at every order.** Let `‖(h - c) x‖ ≥ g ‖x‖` and
`h + V - c ≥ g'` on `Kᗮ`. If the `k`-th level of `h + V` is below `c`, the `k`-th level of
`F_{2n}(c)` is at most `(v (v / g)ⁿ)² / g'`. -/
theorem level_selfEnergy_le {b g' : ℝ} (hb : ∀ x, b * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, (h + V) x⟫_ℂ)
    (hg : 0 < g) (hgap : ∀ x ∈ Kᗮ, g * ‖x‖ ≤ ‖(h - (c : ℂ) • 1) x‖) (hg' : 0 < g')
    (hgap' : ∀ x ∈ Kᗮ, (c + g') * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, (h + V) x⟫_ℂ) (hv0 : 0 ≤ v)
    (hv : ∀ x, ‖V x‖ ≤ v * ‖x‖) (n : ℕ) (hk : ∃ W : Submodule ℂ E, k < Module.finrank ℂ W)
    (hlt : level (h + V) k < c) :
    level (selfEnergy K (h - (c : ℂ) • 1) V R (2 * n)) k ≤ (v * (v / g) ^ n) ^ 2 / g' := by
  have hr : ∀ x, ‖R x‖ ≤ g⁻¹ * ‖x‖ := fun x ↦ by
    have h1 := hgap _ (hR x).1
    rw [(hR x).2] at h1
    rw [← div_eq_inv_mul, le_div_iff₀ hg, mul_comm]
    exact h1.trans (norm_sub_starProjection_le x)
  obtain ⟨C, hC, hX⟩ := exists_norm_excitation_le hv0 hv (inv_nonneg.mpr hg.le) hr n
  have hbF : ∀ φ : K, -(|b - c| * (1 + C) ^ 2) * ‖φ‖ ^ 2 ≤
      RCLike.re ⟪φ, selfEnergy K (h - (c : ℂ) • 1) V R (2 * n) φ⟫_ℂ := fun φ ↦ by
    rw [← re_inner_dressing hh hK hV hR]
    have h1 : ‖(φ : E) - excitation V R n φ‖ ^ 2 ≤ ((1 + C) * ‖φ‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
        ((add_le_add_right (hX φ) _).trans_eq (by rw [Submodule.norm_coe]; ring))) 2
    have h2 := mul_le_mul_of_nonneg_left h1 (abs_nonneg (b - c))
    have h3 := mul_le_mul_of_nonneg_right (neg_abs_le (b - c))
      (sq_nonneg ‖(φ : E) - excitation V R n φ‖)
    linarith [hb ((φ : E) - excitation V R n φ)]
  refine level_le_of_map hbF hk hlt (K.orthogonalProjectionOnto : E →ₗ[ℂ] K) fun x hx0 hx ↦ ?_
  set φ : K := K.orthogonalProjectionOnto x
  have hφ : (φ : E) = K.starProjection x := rfl
  have hθ : x - φ ∈ Kᗮ := K.sub_starProjection_mem_orthogonal x
  refine ⟨fun h0 ↦ ?_, ?_⟩
  · change φ = 0 at h0
    rw [h0, Submodule.coe_zero, sub_zero] at hθ
    have h1 := (hgap' x hθ).trans hx
    have h2 : 0 < ‖x‖ ^ 2 := by positivity
    nlinarith
  · change RCLike.re ⟪φ, selfEnergy K (h - (c : ℂ) • 1) V R (2 * n) φ⟫_ℂ ≤ _ * ‖φ‖ ^ 2
    have hS := (isSymmetric_sub_smul hh c).add hV
    have hform : ∀ y, RCLike.re ⟪y, (h - (c : ℂ) • 1 + V) y⟫_ℂ =
        RCLike.re ⟪y, (h + V) y⟫_ℂ - c * ‖y‖ ^ 2 := fun y ↦ by
      rw [sub_add_eq_add_sub, re_inner_sub_smul]
    have h1 := sub_sq_div_le_re_inner_add hS hg' (x := (φ : E) - excitation V R n φ)
      (θ := x - φ + excitation V R n φ) (ρ := v * (v / g) ^ n * ‖φ‖)
      (fun θ hθ ↦ by rw [hform]; linarith [hgap' θ hθ])
      (Kᗮ.add_mem hθ (excitation_mem_orthogonal hR n _)) (by
        have hK' : ∀ y ∈ K, (h - (c : ℂ) • 1) y ∈ K := fun y hy ↦
          K.sub_mem (hK y hy) (K.smul_mem _ hy)
        rw [add_apply_dressing hR, map_add, map_add, K.starProjection_eq_self_iff.mpr
            (hK' _ φ.property), K.starProjection_eq_self_iff.mpr (K.starProjection_apply_mem _),
          K.starProjection_apply_eq_zero_iff.mpr (apply_mem_orthogonal_of_forall_mem
            (isSymmetric_sub_smul hh c) hK' (Kᗮ.sub_mem (excitation_mem_orthogonal hR _ _)
              (excitation_mem_orthogonal hR _ _))), add_zero, add_sub_cancel_left]
        exact norm_apply_excitation_sub_le hR hg hgap hv0 hv n φ)
    rw [show (φ : E) - excitation V R n φ + (x - φ + excitation V R n φ) = x by abel, hform x,
      hform, re_inner_dressing hh hK hV hR] at h1
    calc _ ≤ (v * (v / g) ^ n * ‖φ‖) ^ 2 / g' := by linarith
      _ = _ := by ring

end Levels

end Feshbach

end LGT
