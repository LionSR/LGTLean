/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.EnergyStep

/-!
# Local operators that are almost invariant under a symmetry

Let `C` be a unitary operator, and `T' = C T C*` for an operator `T`. In a Hamiltonian that is
invariant under `C` up to a term with a small coefficient `m`, the difference `T - T'` of every
operator that a perturbation theory produces should have a factor `m`. This file keeps this factor
in the bounds relative to the energy.

* `LGT.PatternGap.IsGradedFamily`: the operators `V_X` and `V'_X` have the bounds `v_X`, and the
  differences `V_X - V'_X` have the bounds `m v_X`.
* `LGT.PatternGap.IsGradedFamily.comm`: the commutators of two such families are of the same kind.
* `LGT.PatternGap.IsGradedFamily.of_hasSum`: **so are the series of iterated commutators, with the
  same factor `m`.**

The file mentions no gauge theory and belongs in QICLean.
-/

open ManyBody LGT.FluxTail LGT.ProductVacuum Filter Topology NormedSpace
open scoped lp InnerProductSpace

noncomputable section

namespace LGT

namespace PatternGap

/-! ### The sizes of a series -/

/-- **The sizes of a series of iterated commutators.** -/
theorem exists_series_sizes {𝔼 : Type*} [Fintype 𝔼] [DecidableEq 𝔼] {g : ℕ → Finset 𝔼 → ℝ}
    {c δ s a : ℝ} (hg : ∀ n X, 0 ≤ g n X) (hδ : 0 < δ) (hc : δ ≤ c) (hs0 : 0 ≤ s) (ha0 : 0 ≤ a)
    (hw : ∀ n, HasWeight (c - δ) (g n) ((12 * s * n / δ) ^ n * a))
    (hsδ : 12 * Real.exp 1 * s / δ ≤ 1 / 2) {z : ℕ → ℂ} (hz : ∀ n, ‖z n‖ ≤ (n.factorial : ℝ)⁻¹) :
    ∃ w : Finset 𝔼 → ℝ, (∀ X, 0 ≤ w X) ∧ HasWeight (c - δ) w (24 * Real.exp 1 * s / δ * a) ∧
      ∀ X, X.Nonempty → ∀ F : Finset ℕ, ∑ n ∈ F, ‖z (n + 1)‖ * g (n + 1) X ≤ w X := by
  classical
  set q := 12 * Real.exp 1 * s / δ with hq
  have hq0 : 0 ≤ q := by positivity
  let u : ℕ → Finset 𝔼 → ℝ := fun n X ↦ if X = ∅ then 0 else ‖z (n + 1)‖ * g (n + 1) X
  have hu0 : ∀ n X, 0 ≤ u n X := fun n X ↦ by
    simp only [u]
    split_ifs
    exacts [le_rfl, mul_nonneg (norm_nonneg _) (hg (n + 1) X)]
  have hcoef : ∀ n : ℕ, ‖z (n + 1)‖ * ((12 * s * ((n + 1 : ℕ) : ℝ) / δ) ^ (n + 1) * a) ≤
      q ^ (n + 1) * a := fun n ↦ by
    have h1 : ((n + 1 : ℕ) : ℝ) ^ (n + 1) / ((n + 1).factorial : ℝ) ≤ Real.exp 1 ^ (n + 1) := by
      have h2 := Real.pow_div_factorial_le_exp ((n + 1 : ℕ) : ℝ) (Nat.cast_nonneg _) (n + 1)
      rwa [← Real.exp_one_pow] at h2
    have h3 : (0 : ℝ) ≤ (12 * s / δ) ^ (n + 1) := by positivity
    calc _ ≤ ((n + 1).factorial : ℝ)⁻¹ * ((12 * s * ((n + 1 : ℕ) : ℝ) / δ) ^ (n + 1) * a) :=
          mul_le_mul_of_nonneg_right (hz _) (by positivity)
      _ = (12 * s / δ) ^ (n + 1) * (((n + 1 : ℕ) : ℝ) ^ (n + 1) / ((n + 1).factorial : ℝ)) * a := by
          rw [show 12 * s * ((n + 1 : ℕ) : ℝ) / δ = 12 * s / δ * ((n + 1 : ℕ) : ℝ) by ring, mul_pow]
          ring
      _ ≤ (12 * s / δ) ^ (n + 1) * Real.exp 1 ^ (n + 1) * a :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 h3) ha0
      _ = _ := by rw [← mul_pow, hq]; congr 2; ring
  have huw : ∀ n, HasWeight (c - δ) (u n) (q ^ (n + 1) * a) := fun n ↦ by
    refine HasWeight.of_le (v := fun X ↦ ‖z (n + 1)‖ * g (n + 1) X) ?_ fun X ↦ ?_
    · exact fun e ↦ ((hw (n + 1)).const_mul (norm_nonneg _) e).trans (hcoef n)
    · simp only [u]
      split_ifs
      exacts [mul_nonneg (norm_nonneg _) (hg (n + 1) X), le_rfl]
  have hgeo : HasSum (fun n : ℕ ↦ q ^ (n + 1) * a) (q / (1 - q) * a) := by
    have h1 := ((hasSum_geometric_of_lt_one hq0 (by linarith)).mul_left q).mul_right a
    refine (h1.congr_fun fun n ↦ ?_)
    rw [pow_succ']
  have husum : ∀ X, Summable fun n ↦ u n X := fun X ↦ by
    rcases X.eq_empty_or_nonempty with rfl | ⟨e, he⟩
    · simp only [u, ite_true]
      exact summable_zero
    · refine Summable.of_nonneg_of_le (fun n ↦ hu0 n X) (fun n ↦ ?_) hgeo.summable
      have h1 := Finset.single_le_sum (f := fun X : Finset 𝔼 ↦
        Real.exp ((c - δ) * X.card) * u n X) (fun X _ ↦ mul_nonneg (Real.exp_pos _).le (hu0 n X))
          (show X ∈ Finset.univ.filter fun X ↦ e ∈ X from
            Finset.mem_filter.2 ⟨Finset.mem_univ X, he⟩)
      refine le_trans ?_ (h1.trans (huw n e))
      exact le_mul_of_one_le_left (hu0 n X)
        (Real.one_le_exp (mul_nonneg (by linarith) (Nat.cast_nonneg _)))
  refine ⟨fun X ↦ ∑' n, u n X, fun X ↦ tsum_nonneg fun n ↦ hu0 n X, fun e ↦ ?_, fun X hX F ↦ ?_⟩
  · have h1 : HasSum (fun n ↦ ∑ X with e ∈ X, Real.exp ((c - δ) * X.card) * u n X)
        (∑ X with e ∈ X, Real.exp ((c - δ) * X.card) * ∑' n, u n X) :=
      hasSum_sum fun X _ ↦ (husum X).hasSum.mul_left _
    refine (hasSum_le (fun n ↦ huw n e) h1 hgeo).trans (mul_le_mul_of_nonneg_right ?_ ha0)
    have h2 : 24 * Real.exp 1 * s / δ = 2 * q := by rw [hq]; ring
    rw [h2, div_le_iff₀ (by linarith)]
    nlinarith
  · refine le_trans (le_of_eq (Finset.sum_congr rfl fun n _ ↦ ?_))
      ((husum X).sum_le_tsum F fun n _ ↦ hu0 n X)
    exact (ite_eq_right hX.ne_empty).symm

/-! ### Graded families -/

variable {𝔼 κ B : Type*} [Fintype 𝔼] [DecidableEq 𝔼] [Fintype B] {h : B → (𝔼 → κ) → ℝ}
  {I : B → Finset 𝔼} {J m : ℝ} {𝒞 : Finset 𝔼 → Submodule ℂ (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)}
  {C : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {S V W : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
  {o v w : Finset 𝔼 → ℝ}

/-- The operator `C T C*`. -/
def conj (C T : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ :=
  C * T * star C

omit [Fintype 𝔼] [DecidableEq 𝔼] in
theorem conj_mul (hC : star C * C = 1) (T T' : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) :
    conj C (T * T') = conj C T * conj C T' := by
  simp only [conj]
  calc C * (T * T') * star C = C * T * (1 * T') * star C := by rw [one_mul]; simp only [mul_assoc]
    _ = _ := by rw [← hC]; simp only [mul_assoc]

omit [Fintype 𝔼] [DecidableEq 𝔼] in
theorem conj_sub (T T' : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) :
    conj C (T - T') = conj C T - conj C T' := by simp only [conj, mul_sub, sub_mul]

omit [Fintype 𝔼] [DecidableEq 𝔼] in
theorem conj_add (T T' : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) :
    conj C (T + T') = conj C T + conj C T' := by simp only [conj, mul_add, add_mul]

omit [Fintype 𝔼] [DecidableEq 𝔼] in
theorem conj_star (T : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) : conj C (star T) = star (conj C T) := by
  simp only [conj, star_mul, star_star, mul_assoc]

omit [Fintype 𝔼] [DecidableEq 𝔼] in
theorem conj_smul (z : ℂ) (T : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) :
    conj C (z • T) = z • conj C T := by simp only [conj, mul_smul_comm, smul_mul_assoc]

theorem conj_commFamily (hC : star C * C = 1) (Z : Finset 𝔼) :
    conj C (commFamily S V Z) = commFamily (fun X ↦ conj C (S X)) (fun X ↦ conj C (V X)) Z := by
  simp only [commFamily]
  have h0 : ∀ (s : Finset (Finset 𝔼)) (f : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ),
      conj C (∑ X ∈ s, f X) = ∑ X ∈ s, conj C (f X) := fun s f ↦ by
    simp only [conj, Finset.mul_sum, Finset.sum_mul]
  rw [h0]
  refine Finset.sum_congr rfl fun X _ ↦ ?_
  rw [h0]
  refine Finset.sum_congr rfl fun Y _ ↦ ?_
  split_ifs
  · rw [conj_sub, conj_mul hC, conj_mul hC]
  · simp [conj]

/-- **A graded family**: the operators and their conjugates have the bounds `v_X`, and their
differences have the bounds `m v_X`. -/
structure IsGradedFamily (h : B → (𝔼 → κ) → ℝ) (I : B → Finset 𝔼) (J m : ℝ)
    (𝒞 : Finset 𝔼 → Submodule ℂ (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ))
    (C : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)
    (V : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (v : Finset 𝔼 → ℝ) : Prop where
  bounded : IsBoundedFamily h I J 𝒞 V v
  bounded_conj : IsBoundedFamily h I J 𝒞 (fun X ↦ conj C (V X)) v
  bounded_sub : IsBoundedFamily h I J 𝒞 (fun X ↦ V X - conj C (V X)) fun X ↦ m * v X

/-- The same for operators that raise the energy by a bounded amount. -/
structure IsGradedRaise (h : B → (𝔼 → κ) → ℝ) (I : B → Finset 𝔼) (J m : ℝ)
    (𝒞 : Finset 𝔼 → Submodule ℂ (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ))
    (C : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)
    (S : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (o : Finset 𝔼 → ℝ) : Prop where
  mem : ∀ X, S X ∈ 𝒞 X
  mem_conj : ∀ X, conj C (S X) ∈ 𝒞 X
  nonneg : ∀ X, 0 ≤ o X
  raise : ∀ X, HasRaise h I J X (S X) (o X)
  raise_conj : ∀ X, HasRaise h I J X (conj C (S X)) (o X)
  raise_sub : ∀ X, HasRaise h I J X (S X - conj C (S X)) (m * o X)

/-- **The commutators of graded families.** -/
theorem IsGradedFamily.comm (hV : IsGradedFamily h I J m 𝒞 C V v)
    (hS : IsGradedRaise h I J m 𝒞 C S o) (h𝒞 : IsLocalSpace h I 𝒞) (hJ : 0 < J) (hm : 0 ≤ m)
    (hC : star C * C = 1) :
    IsGradedFamily h I J m 𝒞 C (commFamily S V) fun Z ↦ 12 * commSize o v Z := by
  have h0 := commSize_nonneg hS.nonneg hV.bounded.nonneg
  have hle : ∀ {T : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ},
      IsBoundedFamily h I J 𝒞 T (fun Z ↦ 6 * commSize o v Z) →
        IsBoundedFamily h I J 𝒞 T fun Z ↦ 12 * commSize o v Z := fun hT ↦
    ⟨hT.mem, fun Z ↦ mul_nonneg (by norm_num) (h0 Z), fun Z ↦ (hT.column Z).mono fun l ↦
      mul_le_mul_of_nonneg_right (by linarith [h0 Z]) (hJ.le.trans (le_max_right _ _))⟩
  refine ⟨hle (hV.bounded.comm h𝒞 hJ hS.mem hS.nonneg hS.raise), ?_, ?_⟩
  · simp only [conj_commFamily hC]
    exact hle (hV.bounded_conj.comm h𝒞 hJ hS.mem_conj hS.nonneg hS.raise_conj)
  · have h1 := (hV.bounded_sub).comm h𝒞 hJ hS.mem hS.nonneg hS.raise
    have h2 := (hV.bounded_conj).comm h𝒞 hJ (S := fun X ↦ S X - conj C (S X))
      (fun X ↦ Submodule.sub_mem _ (hS.mem X) (hS.mem_conj X))
      (fun X ↦ mul_nonneg hm (hS.nonneg X)) hS.raise_sub
    have h3 : (fun Z ↦ commFamily S V Z - conj C (commFamily S V Z)) =
        fun Z ↦ commFamily S (fun X ↦ V X - conj C (V X)) Z +
          commFamily (fun X ↦ S X - conj C (S X)) (fun X ↦ conj C (V X)) Z := by
      funext Z
      rw [conj_commFamily hC]
      simp only [commFamily, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun X _ ↦ Finset.sum_congr rfl fun Y _ ↦ ?_
      split_ifs
      · noncomm_ring
      · simp
    have h4 : ∀ Z, commSize o (fun X ↦ m * v X) Z = m * commSize o v Z := fun Z ↦ by
      simp only [commSize, Finset.mul_sum, mul_ite, mul_zero]
      refine Finset.sum_congr rfl fun X _ ↦ Finset.sum_congr rfl fun Y _ ↦ ?_
      split_ifs <;> ring
    have h5 : ∀ Z, commSize (fun X ↦ m * o X) v Z = m * commSize o v Z := fun Z ↦ by
      simp only [commSize, Finset.mul_sum, mul_ite, mul_zero]
      refine Finset.sum_congr rfl fun X _ ↦ Finset.sum_congr rfl fun Y _ ↦ ?_
      split_ifs <;> ring
    rw [h3]
    refine ⟨fun Z ↦ Submodule.add_mem _ (h1.mem Z) (h2.mem Z), fun Z ↦
      mul_nonneg hm (mul_nonneg (by norm_num) (h0 Z)), fun Z ↦ ?_⟩
    refine (HasColumn.add (h1.column Z) (h2.column Z) fun _ ↦ zero_le_one).mono fun l ↦ le_of_eq ?_
    rw [h4, h5]; ring

/-- Iterated commutators of graded families. -/
theorem IsGradedFamily.exists_iterate (hV : IsGradedFamily h I J m 𝒞 C V v)
    (hS : IsGradedRaise h I J m 𝒞 C S o) (h𝒞 : IsLocalSpace h I 𝒞) (hJ : 0 < J) (hm : 0 ≤ m)
    (hC : star C * C = 1) {c δ s a : ℝ} (hc : δ ≤ c) (hδ : 0 < δ) (hs : HasWeight c o s)
    (ha : HasWeight c v a) (hs0 : 0 ≤ s) (ha0 : 0 ≤ a) (n : ℕ) :
    ∃ g : Finset 𝔼 → ℝ, IsGradedFamily h I J m 𝒞 C ((commFamily S)^[n] V) g ∧
      HasWeight (c - δ) g ((12 * (2 * s) * n / δ) ^ n * a) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨v, hV, by simpa using ha.mono hV.bounded.nonneg (by linarith) le_rfl⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set ε := δ / n with hε
  have hε0 : 0 < ε := div_pos hδ hn'
  have key : ∀ j : ℕ, j ≤ n → ∃ g : Finset 𝔼 → ℝ,
      IsGradedFamily h I J m 𝒞 C ((commFamily S)^[j] V) g ∧
        HasWeight (c - j * ε) g ((24 * s / ε) ^ j * a) := by
    intro j
    induction j with
    | zero => exact fun _ ↦ ⟨v, hV, by simpa using ha⟩
    | succ j ih =>
      intro hj
      obtain ⟨g, hg, hgw⟩ := ih (Nat.le_of_succ_le hj)
      have hjn : ((j : ℝ) + 1) * ε ≤ δ := by
        have h1 : ((j : ℝ) + 1) ≤ n := by exact_mod_cast hj
        calc ((j : ℝ) + 1) * ε ≤ n * ε := mul_le_mul_of_nonneg_right h1 hε0.le
          _ = δ := by rw [hε]; field_simp
      rw [Function.iterate_succ_apply']
      refine ⟨_, hg.comm hS h𝒞 hJ hm hC, ?_⟩
      have h1 := (hasWeight_commSize (c := c - j * ε) (δ := ε) (by linarith) hε0 hS.nonneg
        hg.bounded.nonneg (hs.mono hS.nonneg
          (by nlinarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]) le_rfl) hgw hs0
          (by positivity)).const_mul (r := 12) (by norm_num)
      refine h1.mono (fun X ↦ mul_nonneg (by norm_num)
        (commSize_nonneg hS.nonneg hg.bounded.nonneg X)) (by push_cast; linarith) (le_of_eq ?_)
      rw [pow_succ]
      ring
  obtain ⟨g, h1, h3⟩ := key n le_rfl
  refine ⟨g, h1, ?_⟩
  have h4 : (n : ℝ) * ε = δ := by rw [hε]; field_simp
  have h5 : 24 * s / ε = 12 * (2 * s) * n / δ := by rw [hε]; field_simp; ring
  rwa [h4, h5] at h3

/-- **A series of iterated commutators is a graded family.** -/
theorem IsGradedFamily.of_hasSum (hV : IsGradedFamily h I J m 𝒞 C V v)
    (hS : IsGradedRaise h I J m 𝒞 C S o) (h𝒞 : IsLocalSpace h I 𝒞) (hJ : 0 < J) (hm : 0 ≤ m)
    (hC : star C * C = 1) {c δ s a : ℝ} (hc : δ ≤ c) (hδ : 0 < δ) (hs : HasWeight c o s)
    (ha : HasWeight c v a) (hs0 : 0 ≤ s) (ha0 : 0 ≤ a) (hsδ : 24 * Real.exp 1 * s / δ ≤ 1 / 2)
    {z : ℕ → ℂ} (hz : ∀ n, ‖z n‖ ≤ (n.factorial : ℝ)⁻¹)
    (hW : ∀ X, HasSum (fun n ↦ z (n + 1) • (commFamily S)^[n + 1] V X) (W X)) :
    ∃ w : Finset 𝔼 → ℝ, IsGradedFamily h I J m 𝒞 C W w ∧
      HasWeight (c - δ) w (48 * Real.exp 1 * s / δ * a) := by
  classical
  choose g hg hgw using fun n ↦ hV.exists_iterate hS h𝒞 hJ hm hC hc hδ hs ha hs0 ha0 n
  obtain ⟨w, hw0, hww, hw⟩ := exists_series_sizes (fun n X ↦ (hg n).bounded.nonneg X) hδ hc
    (by positivity : 0 ≤ 2 * s) ha0 hgw (le_trans (le_of_eq (by ring)) hsδ) hz
  have hempty : ∀ n, (commFamily S)^[n + 1] V ∅ = 0 := fun n ↦ by
    rw [Function.iterate_succ_apply']
    refine Finset.sum_eq_zero fun X _ ↦ Finset.sum_eq_zero fun Y _ ↦ ite_eq_right fun h0 ↦ ?_
    have h1 := h0.2.mono (Finset.inter_subset_left.trans (Finset.subset_union_left (s₂ := Y)))
    rw [h0.1] at h1
    exact Finset.not_nonempty_empty h1
  have hWe : W ∅ = 0 := (hW ∅).unique (by simp only [hempty, smul_zero]; exact hasSum_zero)
  -- the limit of bounded partial sums
  have hlim : ∀ (t : ℝ), 0 ≤ t → ∀ (A : ℕ → Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)
      (A' : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ), A' ∅ = 0 →
      (∀ n, IsBoundedFamily h I J 𝒞 (A (n + 1)) fun X ↦ t * g (n + 1) X) →
      (∀ X, HasSum (fun n ↦ z (n + 1) • A (n + 1) X) (A' X)) →
        IsBoundedFamily h I J 𝒞 A' fun X ↦ t * w X := by
    intro t ht A A' hA0 hA hA'
    refine ⟨fun X ↦ (h𝒞.isClosed X).mem_of_tendsto (hA' X) (Eventually.of_forall fun F ↦
      Submodule.sum_mem _ fun n _ ↦ Submodule.smul_mem _ _ ((hA n).mem X)),
      fun X ↦ mul_nonneg ht (hw0 X), fun X ↦ ?_⟩
    rcases X.eq_empty_or_nonempty with rfl | hX
    · rw [hA0]
      exact HasColumn.zero fun l ↦ mul_nonneg (mul_nonneg ht (hw0 _))
        (hJ.le.trans (le_max_right _ _))
    · refine HasColumn.of_tendsto (F := atTop)
        (V := fun F : Finset ℕ ↦ ∑ n ∈ F, z (n + 1) • A (n + 1) X)
        (W := fun _ l ↦ t * w X * max (labelEnergy l) J) (fun F ↦ ?_) (hA' X)
        fun _ ↦ tendsto_const_nhds
      have h1 := HasColumn.sum (fun _ ↦ zero_le_one) F fun n _ ↦
        ((hA n).column X).smul (z (n + 1))
      refine h1.mono fun l ↦ ?_
      have h2 : ∑ n ∈ F, ‖z (n + 1)‖ * (t * g (n + 1) X * max (labelEnergy l) J) =
          t * (∑ n ∈ F, ‖z (n + 1)‖ * g (n + 1) X) * max (labelEnergy l) J := by
        rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun n _ ↦ by ring
      rw [h2]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hw X hX F) ht)
        (hJ.le.trans (le_max_right _ _))
  have hcj : ∀ X, HasSum (fun n ↦ z (n + 1) • conj C ((commFamily S)^[n + 1] V X))
      (conj C (W X)) := fun X ↦ by
    refine (((hW X).mul_left C).mul_right (star C)).congr_fun fun n ↦ ?_
    change _ = conj C (z (n + 1) • _)
    rw [conj_smul]
  refine ⟨w, ⟨?_, ?_, ?_⟩, hww.mono hw0 le_rfl (le_of_eq (by ring))⟩
  · have h1 := hlim 1 zero_le_one (fun n ↦ (commFamily S)^[n] V) W hWe
      (fun n ↦ by simpa only [one_mul] using (hg (n + 1)).bounded) hW
    simpa only [one_mul] using h1
  · have h1 := hlim 1 zero_le_one (fun n X ↦ conj C ((commFamily S)^[n] V X))
      (fun X ↦ conj C (W X)) (by simp [hWe, conj])
      (fun n ↦ by simpa only [one_mul] using (hg (n + 1)).bounded_conj) hcj
    simpa only [one_mul] using h1
  · refine hlim m hm (fun n X ↦ (commFamily S)^[n] V X - conj C ((commFamily S)^[n] V X))
      (fun X ↦ W X - conj C (W X)) (by simp [hWe, conj]) (fun n ↦ (hg (n + 1)).bounded_sub)
      fun X ↦ ?_
    simp only [smul_sub]
    exact (hW X).sub (hcj X)

end PatternGap

end LGT

end
