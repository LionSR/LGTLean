/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingBoundary.CriticalGap
import LGTLean.Examples.IsingBoundary.SmallCoupling

/-!
# An even gap uniform in the bond coupling

Let `V = (ℤ/L)²` be the periodic square (`Fin 2 → ZMod L`), with `2L²` bonds joining each `x` to
`x + e₁` and `x + e₂`. A spin configuration is `U : V → ℤ₂`, with signs `Z_x(U) = sgn (U x) = ±1`.
The transverse-field Ising Hamiltonian is `H = a ∑_{⟨x,y⟩} (1 − Z_x Z_y) + b ∑_x (1 − X_x)`, where
`X_x` flips the spin at `x`, `a` is the bond coupling and `b` the transverse field. The library
works with the real symmetric matrix `M = −H`, `LGT.Ising.periodicMatrix L a b` (by definition
`twistedMatrix (fun _ ↦ 1) a b`), so the ground states of `H` are the eigenvectors of `M` for its
largest eigenvalue. `HasEvenGap L a b d` means that `⟨f, M f⟩ ≤ (Λ − d) ‖f‖²` for every real
function `f` that is even, i.e. invariant under the flip `Z2.flipAll` of all spins, and orthogonal
to an eigenvector for the largest eigenvalue `Λ` of `M`.

For a fixed transverse field `b = −2β > 0` there is `c > 0` such that the even gap is at least
`c/L³⁸` for all couplings `a ≥ 0` and all widths `L ≥ 1`. So `a` may depend on `L`, and may approach
the transition in any way.

For `a` near zero there is a gap uniform in `L`. For larger `a ≤ L⁵` let `T` be an integer with
`1024 L⁵ ≤ T a ≤ 1024 L⁵ + a` and apply the finite criterion `CriterionAt L (8T) a β`, which asks
for a set of space-time points, in a box of width `L` and temporal length `8T`, with small total
correlation to its boundary. If it holds, it gives a gap of order `1/T` for all states. If it fails,
the amplitudes of the ground state at axial pairs are at least of order `L⁻¹⁶`, and the Poincaré
inequality gives the bound. For `a ≥ L⁵` these amplitudes are bounded below by the nearest-neighbour
estimate `(a/(a + 4b))^⌊L/2⌋`.

## Main results

* `LGT.Ising.Boundary.uniform_even_beta`: the uniform bound.
-/

open Filter Finset

noncomputable section

namespace LGT.Ising.Boundary

open GroupElement (pairCharge)

variable {L : ℕ} [NeZero L] {a b α β c : ℝ}

omit [NeZero L] in
private theorem lower_at_large (ha : 0 < a) (hb : 0 < b) (hL : (L : ℝ) ≤ a) :
    Real.exp (-(4 * b)) ≤ (a / (a + 4 * b)) ^ (L / 2) := by
  have hn : ((L / 2 : ℕ) : ℝ) ≤ a := (Nat.cast_le.mpr (Nat.div_le_self L 2)).trans hL
  have hr : (a + 4 * b) / a ≤ Real.exp (4 * b / a) := by
    refine le_trans ?_ (Real.add_one_le_exp _)
    field_simp
    linarith
  have hs : ((a + 4 * b) / a) ^ (L / 2) ≤ Real.exp (4 * b) := by
    refine (pow_le_pow_left₀ (by positivity) hr _).trans ?_
    rw [← Real.exp_natCast_mul, Real.exp_le_exp, ← mul_div_assoc, div_le_iff₀ ha]
    linarith only [mul_le_mul_of_nonneg_right hn hb.le]
  have hu := inv_anti₀ (by positivity) hs
  rwa [← Real.exp_neg, ← inv_pow, inv_div] at hu

private theorem criterion_scale (hα : 0 < α) (ha : α ≤ a)
    (hu : a ≤ (L : ℝ) ^ 5) {T : ℕ} (ht : T * a ≤ 1024 * (L : ℝ) ^ 5 + a)
    (hc : 0 < c) (hc' : c ≤ Real.log 2 / (4 * (8 * 1025 / α + 1))) :
    4 * (c / (L : ℝ) ^ 38) * (((8 * T : ℕ) : ℝ) + 1) ≤ Real.log 2 := by
  have hL : 1 ≤ (L : ℝ) := by exact_mod_cast NeZero.pos L
  have hp : (T : ℝ) ≤ 1025 / α * (L : ℝ) ^ 5 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hα]
    linarith only [ht, hu, mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg T)]
  have hv : (((8 * T : ℕ) : ℝ) + 1) ≤ (8 * 1025 / α + 1) * (L : ℝ) ^ 38 := by
    have hh : (L : ℝ) ^ 5 ≤ (L : ℝ) ^ 38 := pow_le_pow_right₀ hL (by norm_num)
    push_cast
    rw [add_mul, one_mul, mul_div_assoc]
    linarith only [hp, mul_le_mul_of_nonneg_left hh (show 0 ≤ 1025 / α by positivity),
      show 1 ≤ (L : ℝ) ^ 38 from one_le_pow₀ hL]
  calc _ ≤ 4 * (c / (L : ℝ) ^ 38) * ((8 * 1025 / α + 1) * (L : ℝ) ^ 38) :=
          mul_le_mul_of_nonneg_left hv (by positivity)
    _ = c * (4 * (8 * 1025 / α + 1)) := by field_simp
    _ ≤ _ := (le_div_iff₀ (by positivity)).mp hc'

local notation "𝕄" => isHermitian_twistedMatrix (l := L) (fun _ ↦ 1) a (-(2 * β))

private theorem even_interval (hβ : β < 0) (hα : 0 < α) (ha : α ≤ a)
    (hc : 0 < c) (hb : c ≤ -(2 * β))
    (ht : c ≤ Real.log 2 / (4 * (8 * 1025 / α + 1)))
    {k : ℝ} (hk : 0 < k) (hk₁ : k ≤ Real.exp (-(4 * (-(2 * β)))))
    (hk₂ : k ≤ 1 / (65536 * (8 * (1024 + 1)) ^ 2))
    (hs : let u := α / (α + 4 * (-(2 * β)))
      c ≤ α * u * (k * u ^ 2) ^ 2 / 24) :
    HasEvenGap L a (-(2 * β)) (c / (L : ℝ) ^ 38) := by
  let b := -(2 * β)
  have hb₀ : 0 < b := hc.trans_le hb
  have ha₀ : 0 < a := hα.trans_le ha
  have hL : 1 ≤ (L : ℝ) := by exact_mod_cast NeZero.pos L
  have hu : 0 < (L : ℝ) := zero_lt_one.trans_le hL
  obtain ⟨i, hi⟩ := Finite.exists_max
    (isHermitian_twistedMatrix (l := L) (fun _ ↦ 1) a b).eigenvalues
  suffices hh : HasEvenGap L a b (c / (L : ℝ) ^ 38) ∨ ∀ r : ℕ, 1 ≤ r → 4 * r + 1 ≤ L →
      k / (L : ℝ) ^ 16 ≤ boundaryAmplitude ((𝕄).eigenfunction i)
        (pairCharge 0 (Pi.single 0 (2 * r))) by
    rcases hh with hh | hh
    · exact hh
    have hk' : k ≤ 1 := hk₁.trans (Real.exp_le_one_iff.mpr (by change -(4 * b) ≤ 0; linarith))
    refine even_weaken (both_gaps_of_boundary ha₀ hb₀ hk.le hk' hi hh).1
      (div_le_div_of_nonneg_right ?_ (by positivity))
    have hr : α / (α + 4 * b) ≤ a / (a + 4 * b) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [mul_le_mul_of_nonneg_right ha hb₀.le]
    change c ≤ α * (α / (α + 4 * b)) * (k * (α / (α + 4 * b)) ^ 2) ^ 2 / 24 at hs
    refine hs.trans ?_
    gcongr
  rcases le_total a ((L : ℝ) ^ 5) with ha' | ha'
  · obtain ⟨T, hT, hT₁, hT₂⟩ := choose_length L ha₀
    have : NeZero T := ⟨hT.ne'⟩
    by_cases h : CriterionAt L (8 * T) a β
    · exact Or.inl (hasEvenGap_of_full (h.gap ha₀.le hβ (by positivity)
        ((div_le_self hc.le (one_le_pow₀ hL)).trans hb) (criterion_scale hα ha ha' hT₂ hc ht)))
    right
    intro r hr hr'
    have hm := mesh_face_at ha₀ hβ (A := 1) (by rwa [one_mul]) hT₁ hT₂ h hr hr'
    refine (div_le_div_of_nonneg_right hk₂ (by positivity : 0 ≤ (L : ℝ) ^ 16)).trans ?_
    rw [div_div]
    exact face_of_mesh_lower ha₀ hβ hi hm
  right
  intro r _ _
  have hl : (L : ℝ) ≤ a := (le_self_pow₀ hL (by norm_num : (5 : ℕ) ≠ 0)).trans ha'
  have hh := (ground_moment ha₀ hb₀ hi).2.axial ha₀ hb₀.le (boundary_eigenvector i)
    0 0 (2 * r)
  rw [zero_add] at hh
  exact ((div_le_self hk.le (one_le_pow₀ hL)).trans hk₁).trans
    ((lower_at_large ha₀ hb₀ hl).trans hh)

/-- For every transverse field `b = −2β > 0` there is `c > 0` such that the even gap is at least
`c/L³⁸` for all `L ≥ 1` and all `a ≥ 0`. -/
theorem uniform_even_beta (hβ : β < 0) : ∃ c : ℝ, 0 < c ∧
    ∀ (L : ℕ) [NeZero L], ∀ a, 0 ≤ a → HasEvenGap L a (-(2 * β)) (c / (L : ℝ) ^ 38) := by
  obtain ⟨α, d, hα, hd, h⟩ := small_even hβ
  let b := -(2 * β)
  have hb : 0 < b := by unfold b; linarith
  let u := α / (α + 4 * b)
  have hu : 0 < u := by unfold u; positivity
  let k := min (Real.exp (-(4 * b))) (1 / (65536 * (8 * (1024 + 1)) ^ 2))
  have hk : 0 < k := lt_min (Real.exp_pos _) (by positivity)
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  let c := min d (min b (min (Real.log 2 / (4 * (8 * 1025 / α + 1)))
    (α * u * (k * u ^ 2) ^ 2 / 24)))
  have hc : 0 < c := lt_min hd (lt_min hb (lt_min (by positivity) (by positivity)))
  refine ⟨c, hc, fun L _ a ha ↦ ?_⟩
  rcases le_total a α with ha' | ha'
  · have hL : 1 ≤ (L : ℝ) := by exact_mod_cast NeZero.pos L
    exact even_weaken (h L a ha ha') ((div_le_self hc.le (one_le_pow₀ hL)).trans
      (min_le_left _ _))
  have hv := (show c ≤ c from le_rfl)
  unfold c at hv
  rw [le_min_iff, le_min_iff, le_min_iff] at hv
  exact even_interval hβ hα ha' hc hv.2.1 hv.2.2.1 hk (min_le_left _ _) (min_le_right _ _)
    hv.2.2.2

end LGT.Ising.Boundary
