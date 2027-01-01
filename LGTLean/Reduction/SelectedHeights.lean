/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.LocalRelativeEvolution
import LGTLean.Reduction.LowStateHeights

/-!
# The heights in the ground state of a Hamiltonian with a local term

Let `h` be a bounded term on few sites `Y` which, up to a constant, connects only configurations
with heights `f ≤ M₁` in `Y`. It may raise a height by `M₁`. The *shifted height* `f - M₁`
(truncated at zero) is raised by at most one by the terms that raise `f` by at most one, and by `h`
not at all (`LGT.LocalCutoff.IsHeightInteraction.option`). So the concentration of the heights in a
state with a gap (`LGTLean/Reduction/LowStateHeights.lean`) holds for `H + h`.

* `LGT.LocalCutoff.exists_norm_exp_height_le`: **the exponential moments of the shifted heights are
  bounded in the ground state of `H + h`**, with constants that do not depend on the number of the
  sites.

The file mentions no gauge theory and belongs in QICLean.
-/

open ManyBody LGT.FluxTail LGT.UniformTrotter
open scoped lp InnerProductSpace

noncomputable section

namespace LGT

namespace LocalCutoff

variable {𝔼 κ P : Type*} {f : κ → ℕ} {T : P → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {S : P → Finset 𝔼}
  {τ : ℝ} {n : ℕ} {h : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {Y : Finset 𝔼} {M₁ : ℕ} {c : ℝ}

/-- **Exponential tails give exponential moments.** -/
theorem norm_heightWeight_le_of_tails {e : 𝔼} {χ : ConfigL2 𝔼 κ} (hχ : ‖χ‖ = 1) {t : ℝ} (ht : 0 < t)
    {A : ℝ} (hA : 0 ≤ A)
    (htail : ∀ M : ℕ, ‖cut {k : 𝔼 → κ | M < f (k e)} χ‖ ^ 2 ≤ A * Real.exp (-(t * M))) (N : ℕ) :
    ‖mulOp (heightWeight f e (t / 4) N) _ (abs_heightWeight_le f e (by positivity) N) χ‖ ≤
      √(1 + A * Real.exp (t / 2) * (1 - Real.exp (-(t / 2)))⁻¹) := by
  refine Real.le_sqrt_of_sq_le ?_
  have hsum1 : Summable fun k ↦ ‖χ k‖ ^ 2 := FluxTail.summable_norm_sq χ
  have hsumc : ∀ M : ℕ, Summable fun k ↦ ‖cut {k : 𝔼 → κ | M < f (k e)} χ k‖ ^ 2 := fun M ↦
    FluxTail.summable_norm_sq _
  -- the weight is a sum over the levels
  have hpt : ∀ k, ‖mulOp (heightWeight f e (t / 4) N) _
      (abs_heightWeight_le f e (by positivity) N) χ k‖ ^ 2 ≤ ‖χ k‖ ^ 2 +
        ∑ M ∈ Finset.range N, Real.exp (t / 2 * (M + 1 : ℕ)) *
          ‖cut {k : 𝔼 → κ | M < f (k e)} χ k‖ ^ 2 := fun k ↦ by
    change ‖(heightWeight f e (t / 4) N k : ℂ) * χ k‖ ^ 2 ≤ _
    have h0 : ∀ M, 0 ≤ Real.exp (t / 2 * (M + 1 : ℕ)) *
        ‖cut {k : 𝔼 → κ | M < f (k e)} χ k‖ ^ 2 := fun M ↦ by positivity
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, heightWeight, Real.abs_exp, mul_pow,
      ← Real.exp_natCast_mul]
    rcases hj : min (f (k e)) N with _ | j
    · simp only [Nat.cast_zero, mul_zero, Real.exp_zero, one_mul]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun M _ ↦ h0 M)
    · have h1 : j < N := by have := min_le_right (f (k e)) N; omega
      have h2 : j < f (k e) := by have := min_le_left (f (k e)) N; omega
      refine le_trans (le_of_eq ?_) (le_add_of_nonneg_of_le (sq_nonneg _)
        (Finset.single_le_sum (fun M _ ↦ h0 M) (Finset.mem_range.2 h1)))
      rw [cut_apply_of_mem (show k ∈ {k : 𝔼 → κ | j < f (k e)} from h2)]
      congr 2
      push_cast
      ring
  rw [← tsum_norm_sq]
  refine (Summable.tsum_le_tsum hpt (FluxTail.summable_norm_sq _) (hsum1.add
    (summable_sum fun M _ ↦ (hsumc M).mul_left _))).trans ?_
  rw [hsum1.tsum_add (summable_sum fun M _ ↦ (hsumc M).mul_left _), tsum_norm_sq, hχ, one_pow,
    Summable.tsum_finsetSum fun M _ ↦ (hsumc M).mul_left _]
  refine add_le_add le_rfl ?_
  have hr1 : Real.exp (-(t / 2)) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  calc _ ≤ ∑ M ∈ Finset.range N, A * Real.exp (t / 2) * Real.exp (-(t / 2)) ^ M := by
        refine Finset.sum_le_sum fun M _ ↦ ?_
        rw [tsum_mul_left, tsum_norm_sq]
        refine (mul_le_mul_of_nonneg_left (htail M) (Real.exp_pos _).le).trans (le_of_eq ?_)
        rw [← Real.exp_natCast_mul, mul_left_comm, mul_assoc, ← Real.exp_add, ← Real.exp_add]
        congr 2
        push_cast
        ring
    _ ≤ _ := by
        rw [← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [← tsum_geometric_of_lt_one (Real.exp_pos _).le hr1]
        exact (summable_geometric_of_lt_one (Real.exp_pos _).le hr1).sum_le_tsum _
          fun M _ ↦ by positivity

/-- **A bounded term that connects configurations with small heights only**, up to a constant
`c`. -/
structure IsLowTerm (h : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (f : κ → ℕ) (Y : Finset 𝔼) (M₁ : ℕ)
    (c : ℝ) : Prop where
  /-- The operator is self-adjoint. -/
  isSelfAdjoint : IsSelfAdjoint h
  /-- The states outside of `Y` do not change. -/
  apply_eq_zero : ∀ {x y : 𝔼 → κ}, (∃ e ∉ Y, x e ≠ y e) → h (ketL2 y) x = 0
  /-- The heights are small, where the operator is not constant. -/
  height_le : ∀ x y, (h - (c : ℂ) • 1) (ketL2 y) x ≠ 0 →
    (∀ e ∈ Y, f (x e) ≤ M₁) ∧ ∀ e ∈ Y, f (y e) ≤ M₁

/-- The restriction of a basis vector to a set of configurations. -/
theorem cut_ketL2_of_mem {X : Type*} {U : Set X} {y : X} (hy : y ∈ U) :
    cut U (ketL2 y) = ketL2 y := by
  classical
  refine lp.ext (funext fun z ↦ ?_)
  by_cases hz : z ∈ U
  · rw [cut_apply_of_mem hz]
  · rw [cut_apply_of_notMem hz, ketL2_apply, ite_eq_right (by rintro rfl; exact hz hy)]

theorem cut_ketL2_of_notMem {X : Type*} {U : Set X} {y : X} (hy : y ∉ U) :
    cut U (ketL2 y) = 0 := by
  classical
  refine lp.ext (funext fun z ↦ ?_)
  by_cases hz : z ∈ U
  · rw [cut_apply_of_mem hz, ketL2_apply, ite_eq_right (by rintro rfl; exact hy hz)]
    rfl
  · rw [cut_apply_of_notMem hz]
    rfl

theorem IsLowTerm.apply_eq (ψ : ConfigL2 𝔼 κ) :
    h ψ = (h - (c : ℂ) • 1) ψ + (c : ℂ) • ψ := by
  rw [sub_apply, smul_apply, one_apply_eq_self, sub_add_cancel]

theorem IsLowTerm.isHeightPenalty (hh : IsLowTerm h f Y M₁ c) :
    IsHeightPenalty h (fun l ↦ f l - M₁) Y 0 c := by
  set U : Set (𝔼 → κ) := {k | ∀ e ∈ Y, f (k e) - M₁ ≤ 0} with hU
  have hmem : ∀ k : 𝔼 → κ, (∀ e ∈ Y, f (k e) ≤ M₁) → k ∈ U := fun k hk e he ↦ by
    have := hk e he
    omega
  have hcomm : ∀ ψ, cut U ((h - (c : ℂ) • 1) ψ) = (h - (c : ℂ) • 1) (cut U ψ) :=
    cut_apply_comm_of_apply_eq_zero fun x y hxy ↦
      ⟨fun _ ↦ hmem y (hh.height_le x y hxy).2, fun _ ↦ hmem x (hh.height_le x y hxy).1⟩
  refine ⟨hh.isSelfAdjoint, hh.apply_eq_zero, fun ψ ↦ ?_, fun ψ ↦ ?_⟩
  · rw [IsLowTerm.apply_eq (c := c) ψ, map_add, hcomm, map_smul, ← IsLowTerm.apply_eq]
  · have h1 : (h - (c : ℂ) • 1) ∘L cut Uᶜ = 0 := ext_ketL2 fun y ↦ by
      change (h - (c : ℂ) • 1) (cut Uᶜ (ketL2 y)) = 0
      by_cases hy : y ∈ U
      · rw [cut_ketL2_of_notMem (Set.notMem_compl_iff.2 hy), map_zero]
      · rw [cut_ketL2_of_mem hy]
        exact lp.ext (funext fun x ↦ by_contra fun h0 ↦ hy (hmem y (hh.height_le x y h0).2))
    have h2 := congrArg (fun A : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ ↦ A ψ) h1
    change (h - (c : ℂ) • 1) (cut Uᶜ ψ) = 0 at h2
    rw [IsLowTerm.apply_eq (c := c) (cut Uᶜ ψ), h2, zero_add]

/-- The terms raise the shifted heights by at most one. -/
theorem IsHeightInteraction.shift [Fintype P] [DecidableEq 𝔼] (hT : IsHeightInteraction T S f τ n)
    (M₁ : ℕ) : IsHeightInteraction T S (fun l ↦ f l - M₁) τ n where
  apply_eq_zero := hT.apply_eq_zero
  isSelfAdjoint := hT.isSelfAdjoint
  norm_le := hT.norm_le
  card_le := hT.card_le
  raises p e N ψ := by
    rcases N.eq_zero_or_pos with rfl | hN
    · have h3 : {k : 𝔼 → κ | f (k e) - M₁ < 0} = ∅ := by ext k; simp
      have h4 : cut (∅ : Set (𝔼 → κ)) ψ = 0 := lp.ext (funext fun k ↦
        cut_apply_of_notMem (Set.notMem_empty k) _)
      rw [h3, h4, map_zero, map_zero]
    · have h3 : {k : 𝔼 → κ | N < f (k e) - M₁} = {k | N + M₁ < f (k e)} := by
        ext k
        simp only [Set.mem_ofPred_eq]
        omega
      have h4 : {k : 𝔼 → κ | f (k e) - M₁ < N} = {k | f (k e) < N + M₁} := by
        ext k
        simp only [Set.mem_ofPred_eq]
        omega
      rw [h3, h4]
      exact hT.raises p e (N + M₁) ψ

/-- **The terms of `H + h` raise the shifted heights by at most one.** -/
theorem IsHeightInteraction.option [Fintype P] [DecidableEq 𝔼] (hT : IsHeightInteraction T S f τ n)
    (hh : IsLowTerm h f Y M₁ c) {b : ℝ} (hb : ‖h‖ ≤ b) :
    IsHeightInteraction (fun p : Option P ↦ p.elim h T) (fun p ↦ p.elim Y S) (fun l ↦ f l - M₁)
      (max τ b) (n + 1) where
  apply_eq_zero p x y hxy := by
    rcases p with _ | p
    · exact hh.apply_eq_zero hxy
    · exact hT.apply_eq_zero p hxy
  isSelfAdjoint p := by
    rcases p with _ | p
    · exact hh.isSelfAdjoint
    · exact hT.isSelfAdjoint p
  norm_le p := by
    rcases p with _ | p
    · exact hb.trans (le_max_right _ _)
    · exact (hT.norm_le p).trans (le_max_left _ _)
  card_le e := by
    classical
    refine (Finset.card_le_card (t := insert none ((Finset.univ.filter fun p ↦ e ∈ S p).map
      .some)) fun p hp ↦ ?_).trans ((Finset.card_insert_le _ _).trans ?_)
    · have h1 := (Finset.mem_filter.1 hp).2
      rcases p with _ | p
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_map.2 ⟨p, Finset.mem_filter.2
          ⟨Finset.mem_univ _, h1⟩, rfl⟩)
    · rw [Finset.card_map]
      exact Nat.succ_le_succ (hT.card_le e)
  raises p e N ψ := by
    rcases p with _ | p
    · change cut {k : 𝔼 → κ | N < f (k e) - M₁} (h (cut {k | f (k e) - M₁ < N} ψ)) = 0
      have h1 : cut {k : 𝔼 → κ | N < f (k e) - M₁} ∘L (h - (c : ℂ) • 1) ∘L
          cut {k : 𝔼 → κ | f (k e) - M₁ < N} = 0 := ext_ketL2 fun y ↦ by
        change cut {k : 𝔼 → κ | N < f (k e) - M₁} ((h - (c : ℂ) • 1)
          (cut {k : 𝔼 → κ | f (k e) - M₁ < N} (ketL2 y))) = 0
        by_cases hy : y ∈ {k : 𝔼 → κ | f (k e) - M₁ < N}
        · rw [cut_ketL2_of_mem hy]
          refine lp.ext (funext fun x ↦ ?_)
          by_cases hx : x ∈ {k : 𝔼 → κ | N < f (k e) - M₁}
          · rw [cut_apply_of_mem hx]
            by_contra h0
            have h2 : N < f (x e) - M₁ := hx
            have h3 : f (y e) - M₁ < N := hy
            by_cases he : e ∈ Y
            · have := (hh.height_le x y h0).1 e he
              omega
            · have hne : x e ≠ y e := fun h4 ↦ by rw [h4] at h2; omega
              refine h0 ?_
              rw [sub_apply, lp.coeFn_sub, Pi.sub_apply, hh.apply_eq_zero ⟨e, he, hne⟩, smul_apply,
                one_apply_eq_self, lp.coeFn_smul, Pi.smul_apply, ketL2_apply,
                ite_eq_right (fun h5 ↦ hne (congrFun h5 e)), smul_zero, sub_zero]
              rfl
          · exact cut_apply_of_notMem hx _
        · rw [cut_ketL2_of_notMem hy, map_zero, map_zero]
      have h2 := congrArg (fun A : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ ↦ A ψ) h1
      change cut {k : 𝔼 → κ | N < f (k e) - M₁} ((h - (c : ℂ) • 1)
        (cut {k : 𝔼 → κ | f (k e) - M₁ < N} ψ)) = 0 at h2
      rw [IsLowTerm.apply_eq (c := c) (cut _ ψ), map_add, h2, zero_add, map_smul, cut_cut]
      have h3 : {k : 𝔼 → κ | N < f (k e) - M₁} ∩ {k | f (k e) - M₁ < N} = ∅ := by
        ext k
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        omega
      rw [h3]
      exact lp.ext (funext fun k ↦ by
        rw [lp.coeFn_smul, Pi.smul_apply, cut_apply_of_notMem (Set.notMem_empty k), smul_zero]
        rfl)
    · exact (hT.shift M₁).raises p e N ψ

/-- **The exponential moments of the heights in the ground state of a Hamiltonian with a local
term.** For all bounds and every gap `Δ > 0` there are `t > 0` and `C ≥ 0` with the following
property. Let `H = d + ∑_p T_p` with terms of norm at most `τ`, at most `n` at every site, that
raise the heights `f` by at most one, let `h`, `‖h‖ ≤ b`, connect only configurations with heights
of at most `M₁` in `Y`, up to a constant, and let `χ` be a ground state of `H + h` on `K` with the
gap `Δ`, where `K` is invariant under the functions of the heights. If the height of every site
exceeds `m` with probability at most `1/4` in `χ`, then `‖e^{(t/4) (f_e - M₁)} χ‖ ≤ C` for every
site `e`. -/
theorem exists_norm_exp_height_le {τ Δ b : ℝ} (hτ : 0 ≤ τ) (n m : ℕ) (hΔ : 0 < Δ) :
    ∃ (t : ℝ) (ht : 0 < t) (C : ℝ), 0 ≤ C ∧ ∀ {𝔼 κ P : Type*} [Fintype 𝔼] [DecidableEq 𝔼]
      [Fintype P] {T : P → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {S : P → Finset 𝔼} {f : κ → ℕ}
      {h : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {Y : Finset 𝔼} {M₁ : ℕ} {c : ℝ} {d : (𝔼 → κ) → ℝ}
      {K : Submodule ℂ (ConfigL2 𝔼 κ)} {χ : ConfigL2 𝔼 κ} {E₁ : ℝ}, IsHeightInteraction T S f τ n →
      (∀ M, {l | f l ≤ M}.Finite) → IsLowTerm h f Y M₁ c → ‖h‖ ≤ b →
      IsGappedGroundStateOn K d (∑ p, T p + h) χ E₁ Δ →
      (∀ (F : (𝔼 → ℕ) → ℝ) (ψ y : ConfigL2 𝔼 κ), ψ ∈ K →
        (∀ k, y k = F (fun e ↦ f (k e)) * ψ k) → y ∈ K) →
      (∀ e, ‖cut {k : 𝔼 → κ | m < f (k e)} χ‖ ^ 2 ≤ 1 / 4) → ∀ (e : 𝔼) (N : ℕ),
        ‖mulOp (heightWeight (fun l ↦ f l - M₁) e (t / 4) N) _
          (abs_heightWeight_le (fun l ↦ f l - M₁) e (by positivity) N) χ‖ ≤ C := by
  obtain ⟨t, ht, H⟩ := exists_norm_cut_height_sq_le_of_isGappedGroundSpaceOn
    (le_max_of_le_left hτ : 0 ≤ max τ b) (n + 1) hΔ
  refine ⟨t, ht, √(1 + 16 * Real.exp (t * m) * Real.exp (t / 2) * (1 - Real.exp (-(t / 2)))⁻¹),
    Real.sqrt_nonneg _, ?_⟩
  intro 𝔼 κ P _ _ _ T S f h Y M₁ c d K χ E₁ hT hfin hh hb hχ hKF hm e N
  refine norm_heightWeight_le_of_tails hχ.norm_eq_one ht (by positivity) (fun M ↦ ?_) N
  have hsum : ∑ p : Option P, p.elim h T = ∑ p, T p + h := by
    rw [Fintype.sum_option, add_comm]
    rfl
  have hspace : IsGappedGroundSpaceOn K d (∑ p : Option P, p.elim h T) (fun _ : Unit ↦ χ)
      (fun _ ↦ E₁) E₁ 0 Δ := by
    rw [hsum]
    exact
      { mem := fun _ ↦ hχ.mem
        orthonormal := ⟨fun _ ↦ hχ.norm_eq_one, fun i j hij ↦ absurd (Subsingleton.elim i j) hij⟩
        eigen := fun _ ↦ hχ.eigen
        le_energy := fun _ ↦ le_rfl
        energy_le := fun _ ↦ (add_zero E₁).ge
        gap := fun y hy hs h0 ↦ hχ.gap y hy hs (h0 ()) }
  have h1 := H (hT.option hh hb) (fun M ↦ (hfin (M + M₁)).subset fun l hl ↦ by
    simp only [Set.mem_ofPred_eq] at hl ⊢; omega) hspace (by positivity)
    (fun F ψ y hψ hy ↦ hKF (fun g ↦ F fun e ↦ g e - M₁) ψ y hψ hy) e m (fun w hw hw1 ↦ ?_) M χ
    (Submodule.subset_span ⟨(), rfl⟩) hχ.norm_eq_one
  · refine h1.trans (le_of_eq ?_)
    rw [Fintype.card_unit, Nat.cast_one, mul_one, mul_assoc, ← Real.exp_add]
    congr 2
    ring
  · rw [Set.range_const] at hw
    obtain ⟨z, rfl⟩ := Submodule.mem_span_singleton.1 hw
    rw [norm_smul, hχ.norm_eq_one, mul_one] at hw1
    rw [map_smul, norm_smul, hw1, one_mul]
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_cut_le_of_subset (fun k hk ↦ ?_) χ) 2).trans
      (hm e)
    simp only [Set.mem_ofPred_eq] at hk ⊢
    omega

end LocalCutoff

end LGT

end
