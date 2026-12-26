/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.FilteredOrderParameter

/-!
# The heights in several nearly degenerate ground states

Let `H = d + ∑_p T_p` on the functions of the configurations of finitely many sites have a gap `Δ`
on a subspace `K` above finitely many states `Ψ_j` with energies in `[E₀, E₀ + δ]`
(`LGT.FluxTail.IsGappedGroundSpaceOn`), and let `W` be their span. For a gauge theory `K` is the
space of the gauge-invariant states.

* `LGT.FluxTail.IsGappedGroundSpaceOn.le_inner_of_forall_eq`,
  `LGT.FluxTail.IsGappedGroundSpaceOn.le_energyForm`: every `y` in `K` that is in the domain of
  `H`, for example every finitely supported one, has an energy of at least
  `E₀ ‖y‖² + Δ (‖y‖² - ‖P_W y‖²)`.
* `LGT.LocalCutoff.exists_norm_cut_height_sq_le_of_isGappedGroundSpaceOn`: **the heights have
  exponential tails in all states of `W`**, if `δ ≤ Δ / 4` and the height of the site exceeds `m`
  with probability at most `1/4` in every normalized state of `W`.

The last hypothesis is about all of `W`. A bound of the mean of the electric energy, averaged over
an orthonormal basis of `W`, implies it.

The file mentions no gauge theory and belongs in QICLean.
-/

open Filter ManyBody Topology LGT.FluxTail LGT.LocalCutoff
open scoped lp InnerProductSpace

noncomputable section

namespace LGT

namespace FluxTail

namespace IsGappedGroundSpaceOn

variable {X J : Type*} [Finite J] {d : X → ℝ} {T : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)}
  {K : Submodule ℂ ℓ²(X, ℂ)} {Ψ : J → ℓ²(X, ℂ)} {E : J → ℝ} {E₀ δ Δ : ℝ}
  (h : IsGappedGroundSpaceOn K d T Ψ E E₀ δ Δ) {B : ℕ → Set X}
  (hB : ∀ M, (B M).Finite) (hmono : Monotone B) (hex : ∀ x, ∃ M, x ∈ B M)
  (hBK : ∀ M, ∀ ψ ∈ K, cut (B M) ψ ∈ K)

local notation "𝐖" => Submodule.span ℂ (Set.range Ψ)

omit [Finite J] in
include h in
/-- On `W` the Hamiltonian is defined, maps to `W`, and lies between `E₀` and `E₀ + δ`. -/
theorem exists_energy_of_mem_span [Finite J] {w : ℓ²(X, ℂ)} (hw : w ∈ 𝐖) :
    ∃ v ∈ 𝐖, (∀ k, v k = d k * w k + T w k) ∧ E₀ * ‖w‖ ^ 2 ≤ (⟪w, v⟫_ℂ).re ∧
      (⟪w, v⟫_ℂ).re ≤ (E₀ + δ) * ‖w‖ ^ 2 := by
  have _ := Fintype.ofFinite J
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hw
  refine ⟨∑ j, (c j * E j) • Ψ j, Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _
    (Submodule.subset_span ⟨j, rfl⟩), fun k ↦ ?_, ?_⟩
  · simp only [map_sum, map_smul, lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply,
      smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    linear_combination -c j * h.eigen j k
  · have h1 : ∀ a b : J → ℂ, ⟪∑ j, a j • Ψ j, ∑ j, b j • Ψ j⟫_ℂ = ∑ j, starRingEnd ℂ (a j) * b j :=
      fun a b ↦ h.orthonormal.inner_sum a b Finset.univ
    have h2 : (‖∑ j, c j • Ψ j‖ ^ 2 : ℝ) = ∑ j, ‖c j‖ ^ 2 := by
      have h3 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (∑ j, c j • Ψ j)
      rw [h1] at h3
      have h4 : ((∑ j, ‖c j‖ ^ 2 : ℝ) : ℂ) = ((‖∑ j, c j • Ψ j‖ ^ 2 : ℝ) : ℂ) := by
        push_cast
        refine Eq.trans (Finset.sum_congr rfl fun j _ ↦ ?_) h3
        exact (Complex.conj_mul' (c j)).symm
      exact_mod_cast h4.symm
    have h3 : ∀ j, (starRingEnd ℂ (c j) * (c j * E j)).re = E j * ‖c j‖ ^ 2 := fun j ↦ by
      rw [← mul_assoc, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul,
        Complex.ofReal_re, mul_comm]
    rw [h1, h2, Complex.re_sum, Finset.mul_sum, Finset.mul_sum]
    simp only [h3]
    exact ⟨Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (h.le_energy j) (sq_nonneg _),
      Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (h.energy_le j) (sq_nonneg _)⟩

omit [Finite J] in
include h in
/-- On `W` the Hamiltonian differs from `E₀` by an operator of norm at most `δ`. -/
theorem exists_energy_sub_of_mem_span [Finite J] (hδ : 0 ≤ δ) {w : ℓ²(X, ℂ)} (hw : w ∈ 𝐖) :
    ∃ r : ℓ²(X, ℂ), ‖r‖ ≤ δ * ‖w‖ ∧ ∀ k, E₀ * w k + r k = d k * w k + T w k := by
  have _ := Fintype.ofFinite J
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hw
  have h2 : ∀ c : J → ℂ, ‖∑ j, c j • Ψ j‖ ^ 2 = ∑ j, ‖c j‖ ^ 2 := fun c ↦ by
    have h3 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (∑ j, c j • Ψ j)
    rw [h.orthonormal.inner_sum c c Finset.univ] at h3
    have h4 : ((∑ j, ‖c j‖ ^ 2 : ℝ) : ℂ) = ((‖∑ j, c j • Ψ j‖ ^ 2 : ℝ) : ℂ) := by
      push_cast
      refine Eq.trans (Finset.sum_congr rfl fun j _ ↦ ?_) h3
      exact (Complex.conj_mul' (c j)).symm
    exact_mod_cast h4.symm
  refine ⟨∑ j, (c j * (E j - E₀ : ℝ)) • Ψ j, ?_, fun k ↦ ?_⟩
  · refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [mul_pow, h2, h2, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [norm_mul, mul_pow, mul_comm, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sub_nonneg.2 (h.le_energy j))
      (by linarith [h.energy_le j]) 2) (sq_nonneg _)
  · simp only [map_sum, map_smul, lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply,
      smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    push_cast
    linear_combination -c j * h.eigen j k

include h hB hmono hex hBK in
/-- **The energy of the vectors of `K` in the domain of the Hamiltonian**: if `y = d x + T x` is in
`ℓ²(X)`, then `⟨x, y⟩` is at least `E₀ ‖x‖² + Δ (‖x‖² - ‖P_W x‖²)`. -/
theorem le_inner_of_forall_eq (hT : IsSelfAdjoint T) [(𝐖).HasOrthogonalProjection]
    {x y : ℓ²(X, ℂ)} (hy : ∀ k, y k = d k * x k + T x k) (hx : x ∈ K) :
    E₀ * ‖x‖ ^ 2 + Δ * (‖x‖ ^ 2 - ‖(𝐖).starProjection x‖ ^ 2) ≤ (⟪x, y⟫_ℂ).re := by
  set w := (𝐖).starProjection x with hw
  have hwW : w ∈ 𝐖 := (𝐖).starProjection_apply_mem x
  obtain ⟨v, hvW, hv, hvE, -⟩ := h.exists_energy_of_mem_span hwW
  set u := x - w with hu
  have huW : ∀ x ∈ 𝐖, ⟪x, u⟫_ℂ = 0 :=
    (Submodule.mem_orthogonal _ _).1 ((𝐖).sub_starProjection_mem_orthogonal x)
  have hWK : 𝐖 ≤ K := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact h.mem j
  set z := y - v with hz
  have hzx : ∀ k, z k = d k * u k + T u k := fun k ↦ by
    simp only [hz, hu, map_sub, lp.coeFn_sub, Pi.sub_apply, hy, hv]
    ring
  have h1 := h.gap_of_forall_eq hB hmono hex hBK hzx (K.sub_mem hx (hWK hwW)) fun j ↦
    huW _ (Submodule.subset_span ⟨j, rfl⟩)
  -- the energy is the sum of the two parts
  have hgraph := fun {a b : ℓ²(X, ℂ)} ↦ mem_graph_diagonalAddFlow (d := d) hT (x := a) (y := b)
  have h2 : ⟪v, u⟫_ℂ = ⟪w, z⟫_ℂ := UnitaryFlow.inner_generator _ (hgraph.2 hv) (hgraph.2 hzx)
  have h3 : ⟪u, v⟫_ℂ = 0 := by rw [← inner_conj_symm, huW v hvW, map_zero]
  have e2 : x = u + w := by rw [hu, sub_add_cancel]
  have h4 : (⟪x, y⟫_ℂ).re = (⟪u, z⟫_ℂ).re + (⟪w, v⟫_ℂ).re := by
    have e1 : y = z + v := by rw [hz, sub_add_cancel]
    rw [e1, ← Complex.add_re]
    nth_rw 1 [e2]
    rw [inner_add_left, inner_add_right, inner_add_right, h3, ← h2, huW v hvW, Complex.add_re]
    simp
  have h5 : ‖x‖ ^ 2 = ‖u‖ ^ 2 + ‖w‖ ^ 2 := by
    have h6 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ) u w (by
      rw [← inner_conj_symm, huW w hwW, map_zero])
    rw [← e2] at h6
    simpa only [sq] using h6
  rw [h4, h5]
  nlinarith

include h hB hmono hex hBK in
/-- **The energy of the finitely supported vectors of `K`** is at least
`E₀ ‖y‖² + Δ (‖y‖² - ‖P_W y‖²)`. -/
theorem le_energyForm (hT : IsSelfAdjoint T) [(𝐖).HasOrthogonalProjection] {y : ℓ²(X, ℂ)}
    (hy : y ∈ K) (hfin : (Function.support y).Finite) :
    E₀ * ‖y‖ ^ 2 + Δ * (‖y‖ ^ 2 - ‖(𝐖).starProjection y‖ ^ 2) ≤ energyForm d T y := by
  obtain ⟨η, hη⟩ := exists_diag_of_finite (d := d) hfin
  refine (h.le_inner_of_forall_eq hB hmono hex hBK hT (y := η + T y) (fun k ↦ by
    rw [lp.coeFn_add, Pi.add_apply, hη]) hy).trans (le_of_eq ?_)
  rw [energyForm, tsum_diag_eq_inner hη, ← Complex.add_re, ← inner_add_right]

end IsGappedGroundSpaceOn

end FluxTail

namespace LocalCutoff

/-- **Exponential tails of the heights in the low states.** For all bounds `τ`, `n` and every
`Δ > 0` there is a rate `t > 0` with the following property. Let `H = d + ∑_p T_p` with terms of
norm at most `τ`, at most `n` at every site, that leave the other sites unchanged and raise the
heights by at most one. Let `H` have the gap `Δ` on `K` above `q` states `Ψ_j` with energies in
`[E₀, E₀ + δ]`, `δ ≤ Δ / 4`, and let `K` be invariant under the multiplication with functions of the
heights. If the height of the site `e` exceeds `m` with probability at most `1/4` in every
normalized vector of the span `W` of the `Ψ_j`, it exceeds `M` with probability at most
`16 q e^{-t (M - m)}` in every normalized vector of `W`. -/
theorem exists_norm_cut_height_sq_le_of_isGappedGroundSpaceOn {τ Δ : ℝ} (hτ : 0 ≤ τ) (n : ℕ)
    (hΔ : 0 < Δ) :
    ∃ t : ℝ, 0 < t ∧ ∀ {𝔼 κ P J : Type*} [Fintype 𝔼] [DecidableEq 𝔼] [Fintype P] [Fintype J]
      {T : P → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {S : P → Finset 𝔼} {f : κ → ℕ}
      {d : (𝔼 → κ) → ℝ} {K : Submodule ℂ (ConfigL2 𝔼 κ)} {Ψ : J → ConfigL2 𝔼 κ} {E : J → ℝ}
      {E₀ δ : ℝ}, IsHeightInteraction T S f τ n → (∀ M, {l | f l ≤ M}.Finite) →
      IsGappedGroundSpaceOn K d (∑ p, T p) Ψ E E₀ δ Δ → δ ≤ Δ / 4 →
      (∀ (F : (𝔼 → ℕ) → ℝ) (ψ y : ConfigL2 𝔼 κ), ψ ∈ K →
        (∀ k, y k = F (fun e ↦ f (k e)) * ψ k) → y ∈ K) →
      ∀ (e : 𝔼) (m : ℕ), (∀ w ∈ Submodule.span ℂ (Set.range Ψ), ‖w‖ = 1 →
        ‖cut {k : 𝔼 → κ | m < f (k e)} w‖ ^ 2 ≤ 1 / 4) → ∀ M : ℕ,
        ∀ w ∈ Submodule.span ℂ (Set.range Ψ), ‖w‖ = 1 →
          ‖cut {k : 𝔼 → κ | M < f (k e)} w‖ ^ 2 ≤
            16 * Fintype.card J * Real.exp (-(t * (M - m))) := by
  obtain ⟨t, ht, H⟩ := exists_norm_cut_height_sq_le_of_gapAbove hτ n hΔ
  refine ⟨t, ht, ?_⟩
  intro 𝔼 κ P J _ _ _ _ T S f d K Ψ E E₀ δ hT hfin h hδ hKF e m hm M w hw hw1
  have hfd : FiniteDimensional ℂ (Submodule.span ℂ (Set.range Ψ)) :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_range Ψ)
  have hTs : IsSelfAdjoint (∑ p, T p) :=
    isSelfAdjoint_sum (R := ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) _ fun p _ ↦ hT.isSelfAdjoint p
  -- the tails in the basis
  have h1 : ∀ j, ‖cut {k : 𝔼 → κ | M < f (k e)} (Ψ j)‖ ^ 2 ≤
      16 * Real.exp (-(t * (M - m))) := fun j ↦ by
    refine H (W := Submodule.span ℂ (Set.range Ψ)) hT hfin (h.orthonormal.1 j) (h.eigen j) hδ
      (fun F y hy hF ↦ ?_) e m hm M
    have h2 := h.le_energyForm (B := fun M ↦ {k : 𝔼 → κ | ∀ e, f (k e) ≤ M})
      (fun M ↦ Set.Finite.pi' fun _ : 𝔼 ↦ hfin M) (fun M M' hM k hk e ↦ (hk e).trans hM)
      (fun k ↦ ⟨Finset.univ.sup fun e ↦ f (k e), fun e ↦
        Finset.le_sup (f := fun e ↦ f (k e)) (Finset.mem_univ e)⟩)
      (fun M ψ hψ ↦ hKF (fun g ↦ if ∀ e, g e ≤ M then 1 else 0) ψ _ hψ fun k ↦ by
        by_cases hk : ∀ e, f (k e) ≤ M
        · rw [cut_apply_of_mem (show k ∈ {k : 𝔼 → κ | ∀ e, f (k e) ≤ M} from hk), ite_eq_left hk]
          simp
        · rw [cut_apply_of_notMem (show k ∉ {k : 𝔼 → κ | ∀ e, f (k e) ≤ M} from hk),
            ite_eq_right hk]
          simp) hTs (hKF F _ _ (h.mem j) hF) hy
    nlinarith [mul_le_mul_of_nonneg_right (h.energy_le j) (sq_nonneg ‖y‖)]
  -- a normalized combination
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hw
  have hc : ∑ j, ‖c j‖ ^ 2 = 1 := by
    have h3 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (∑ j, c j • Ψ j)
    rw [h.orthonormal.inner_sum c c Finset.univ, hw1] at h3
    have h4 : ((∑ j, ‖c j‖ ^ 2 : ℝ) : ℂ) = 1 := by
      push_cast
      refine Eq.trans (Finset.sum_congr rfl fun j _ ↦ (Complex.conj_mul' (c j)).symm) ?_
      simpa using h3
    exact_mod_cast h4
  have h5 : ‖cut {k : 𝔼 → κ | M < f (k e)} (∑ j, c j • Ψ j)‖ ≤
      ∑ j, ‖c j‖ * ‖cut {k : 𝔼 → κ | M < f (k e)} (Ψ j)‖ := by
    rw [map_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [map_smul, norm_smul]
  calc _ ≤ (∑ j, ‖c j‖ * ‖cut {k : 𝔼 → κ | M < f (k e)} (Ψ j)‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h5 2
    _ ≤ (∑ j, ‖c j‖ ^ 2) * ∑ j, ‖cut {k : 𝔼 → κ | M < f (k e)} (Ψ j)‖ ^ 2 :=
        Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ ≤ 1 * ∑ _j : J, 16 * Real.exp (-(t * (M - m))) := by
        rw [hc]
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ h1 j) zero_le_one
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

end LocalCutoff

end LGT

end
