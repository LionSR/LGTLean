/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SchriefferWolff.UnboundedOperator

/-!
# The lowest energy of a self-adjoint operator

For an operator `T` on a Hilbert space, bounded or not, `ManyBody.lowestEnergy T` is the infimum of
`⟨x, T x⟩` over the unit vectors of the domain. For a self-adjoint `T` that is bounded below this is
the lowest point of the spectrum; here it is shown that it is approximated by almost eigenvectors
(`ManyBody.exists_norm_sub_smul_le`), with the bound `‖T z - e z‖² ≤ δ / 2` if some unit vector has
the energy `e + δ`.

This file mentions no gauge theory and belongs in QICLean.

Source: the variational principle; the statement on almost eigenvectors is standard.

## Main definitions

* `ManyBody.lowestEnergy` — the infimum of the energies.

## Main results

* `ManyBody.lowestEnergy_mem_Icc` — a lower bound and a trial vector.
* `ManyBody.exists_norm_sub_smul_le` — almost eigenvectors.
-/

open scoped InnerProductSpace

namespace ManyBody

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem re_inner_self (x : E) : (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) x

/-- **The lowest energy** `inf ⟨x, T x⟩` over the unit vectors `x` of the domain of `T`. -/
noncomputable def lowestEnergy (T : E →ₗ.[ℂ] E) : ℝ :=
  sInf {e | ∃ x y, (x, y) ∈ T.graph ∧ ‖x‖ = 1 ∧ (⟪x, y⟫_ℂ).re = e}

variable {T : E →ₗ.[ℂ] E} {a : ℝ}

/-- The lowest energy bounds every energy from below, if there is a lower bound. -/
theorem lowestEnergy_mul_le (h : ∀ x y, (x, y) ∈ T.graph → a * ‖x‖ ^ 2 ≤ (⟪x, y⟫_ℂ).re) {x y : E}
    (hxy : (x, y) ∈ T.graph) : lowestEnergy T * ‖x‖ ^ 2 ≤ (⟪x, y⟫_ℂ).re := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have h1 := T.graph.smul_mem ((‖x‖⁻¹ : ℝ) : ℂ) hxy
  rw [Prod.smul_mk] at h1
  have h2 : lowestEnergy T ≤ ‖x‖⁻¹ ^ 2 * (⟪x, y⟫_ℂ).re := by
    refine csInf_le ⟨a, ?_⟩ ⟨_, _, h1, ?_, ?_⟩
    · rintro _ ⟨u, v, huv, hu, rfl⟩
      have := h u v huv
      rwa [hu, one_pow, mul_one] at this
    · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hn.le),
        inv_mul_cancel₀ hn.ne']
    · rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc,
        ← Complex.ofReal_mul, Complex.re_ofReal_mul, sq]
  calc _ ≤ ‖x‖⁻¹ ^ 2 * (⟪x, y⟫_ℂ).re * ‖x‖ ^ 2 := by gcongr
    _ = _ := by
      field_simp

/-- **A lower bound and a trial vector** enclose the lowest energy. -/
theorem lowestEnergy_mem_Icc {b : ℝ}
    (h : ∀ x y, (x, y) ∈ T.graph → a * ‖x‖ ^ 2 ≤ (⟪x, y⟫_ℂ).re) {x y : E}
    (hxy : (x, y) ∈ T.graph) (hx : ‖x‖ = 1) (hb : (⟪x, y⟫_ℂ).re ≤ b) :
    lowestEnergy T ∈ Set.Icc a b := by
  constructor
  · refine le_csInf ⟨_, x, y, hxy, hx, rfl⟩ ?_
    rintro _ ⟨u, v, huv, hu, rfl⟩
    have := h u v huv
    rwa [hu, one_pow, mul_one] at this
  · have := lowestEnergy_mul_le h hxy
    rw [hx, one_pow, mul_one] at this
    exact this.trans hb

/-- **Almost eigenvectors at the lowest energy**: if the self-adjoint operator `T` is at least `e`
and the unit vector `x` has the energy `e + δ`, there is `z` in the domain with
`‖x - z‖² ≤ δ / 2` and `T z - e z = x - z`. -/
theorem exists_norm_sub_smul_le [CompleteSpace E] (hT : IsSelfAdjoint T) {e : ℝ}
    (h : ∀ x y, (x, y) ∈ T.graph → e * ‖x‖ ^ 2 ≤ (⟪x, y⟫_ℂ).re) {x y : E}
    (hxy : (x, y) ∈ T.graph) :
    ∃ z, (z, (e : ℂ) • z + (x - z)) ∈ T.graph ∧
      2 * ‖x - z‖ ^ 2 ≤ (⟪x, y⟫_ℂ).re - e * ‖x‖ ^ 2 := by
  have hsub : ∀ (u v : E) (c : ℝ), (⟪u, v - (c : ℂ) • u⟫_ℂ).re = (⟪u, v⟫_ℂ).re - c * ‖u‖ ^ 2 :=
    fun u v c ↦ by
      rw [inner_sub_right, inner_smul_right, Complex.sub_re, Complex.re_ofReal_mul, re_inner_self]
  have hs : IsSpectralSeparation T 0 (e - 1) 0 1 := by
    refine ⟨fun {x y} _ ↦ ?_, fun {x y} hxy hx ↦ ?_, fun {x y} hxy _ ↦ ?_⟩
    · exact T.graph.zero_mem
    · have hx0 : x = 0 := by simpa using hx.symm
      subst hx0
      rw [T.graph_fst_eq_zero_snd hxy rfl]
      simp
    · rcases eq_or_ne x 0 with rfl | hx0
      · simp
      have h1 := hsub x y (e - 1)
      have h2 := h x y hxy
      have h3 : ‖x‖ ^ 2 ≤ ‖x‖ * ‖y - ((e - 1 : ℝ) : ℂ) • x‖ := by
        refine le_trans ?_ (re_inner_le_norm (𝕜 := ℂ) x (y - ((e - 1 : ℝ) : ℂ) • x))
        change _ ≤ (⟪x, y - ((e - 1 : ℝ) : ℂ) • x⟫_ℂ).re
        rw [h1]
        linarith
      rw [zero_add, one_mul]
      rw [sq] at h3
      exact le_of_mul_le_mul_left h3 (norm_pos_iff.mpr hx0)
  obtain ⟨g, -, hg⟩ := hs.exists_resolvent hT (.zero _) (by norm_num)
  obtain ⟨-, h1⟩ := hg x
  set z := g x
  have h2 : (z, (e : ℂ) • z + (x - z)) ∈ T.graph := by
    convert h1 using 2
    rw [zero_apply, sub_zero, Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
    abel
  refine ⟨z, h2, ?_⟩
  set w := x - z with hw
  have h3 := T.graph.sub_mem hxy h2
  rw [Prod.mk_sub_mk, ← hw] at h3
  -- `⟨w, a⟩ ≥ ‖w‖²` and `⟨x, w⟩ ≥ ‖w‖²` for `a = T x - e x`
  have h4 := h _ _ h3
  have h5 := h _ _ h2
  have h6 := hT.mem_graph_iff_inner.mp hxy _ _ h2
  have hx : x = z + w := by rw [hw]; abel
  have e1 : (⟪w, y - ((e : ℂ) • z + w)⟫_ℂ).re - e * ‖w‖ ^ 2 =
      (⟪w, y - (e : ℂ) • x⟫_ℂ).re - ‖w‖ ^ 2 := by
    rw [← hsub]
    have : y - ((e : ℂ) • z + w) - (e : ℂ) • w = y - (e : ℂ) • x - ((1 : ℝ) : ℂ) • w := by
      rw [hx, smul_add, Complex.ofReal_one, one_smul]
      abel
    rw [this, hsub, one_mul]
  have e2 : (⟪z, (e : ℂ) • z + w⟫_ℂ).re - e * ‖z‖ ^ 2 = (⟪z, w⟫_ℂ).re := by
    rw [← hsub, add_sub_cancel_left]
  have e3 : (⟪x, y⟫_ℂ).re - e * ‖x‖ ^ 2 =
      (⟪z, y - (e : ℂ) • x⟫_ℂ).re + (⟪w, y - (e : ℂ) • x⟫_ℂ).re := by
    rw [← hsub]
    conv_lhs => rw [hx, inner_add_left, ← hx]
    rw [Complex.add_re]
  have e4 : (⟪z, y - (e : ℂ) • x⟫_ℂ).re = (⟪z, w⟫_ℂ).re + ‖w‖ ^ 2 := by
    rw [inner_sub_right, ← h6, inner_add_left, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal, add_sub_cancel_left]
    conv_lhs => rw [hx, inner_add_right]
    rw [Complex.add_re, re_inner_self]
    exact congrArg (· + ‖w‖ ^ 2) (inner_re_symm (𝕜 := ℂ) w z)
  linarith

end ManyBody
