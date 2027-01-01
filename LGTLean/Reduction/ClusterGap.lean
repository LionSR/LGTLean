/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.GappedVacuum
import LGTLean.Reduction.StaticCharges

/-!
# A gap above the ground state of a weakly coupled system, uniform in the volume

Let `H = d + Σ_i A_i` be weakly coupled in the sense of `LGT.IsWeaklyCoupled`: the sites have
infinitely many labels in general, the energy of a label is zero for the vacuum and at least `Δ` for
all other labels, the terms `A_i` have columns with sums of absolute values at most `v`, act on at
most `k` sites, and `2 (k + 2) e n v < Δ` for the number `n` of terms at a site. On the states with
one value of the further label `y`, the ground state is unique and has a gap of at least
`Δ - 2 e n v > 0`, whatever the number of sites (`LGT.IsWeaklyCoupled.exists_gapped_groundState`).

*The proof.* For labels in a finite set the convergent expansion of
`LGTLean/Reduction/ClusterEquation.lean` gives an eigenvector `Ω` such that the energy of the states
orthogonal to it is at least `E₁ + Δ - 2 e n v`, `E₁` its eigenvalue. Among the combinations of two
states of finite support there is one orthogonal to `Ω`, for the finite set of the labels that occur
in them; its energy is at least `E₀ + Δ - 2 e n v`, with `E₀ ≤ E₁` the least energy without
restriction on the labels (`LGT.IsWeaklyCoupled.exists_add_mul_le`). Since the energy of the labels
tends to infinity, this gives the ground state and its gap
(`LGTLean/Reduction/GappedVacuum.lean`).

The statements mention no gauge theory; the file moves to QICLean with
`LGTLean/Reduction/ClusterEquation.lean`.

## Main results

* `LGT.IsWeaklyCoupled.exists_isGappedVacuum` — the gap for labels in a finite set.
* `LGT.IsWeaklyCoupled.exists_add_mul_le` — the energies of pairs of states.
* `LGT.IsWeaklyCoupled.exists_gapped_groundState` — **the ground state is unique and has a gap,
  uniformly in the volume**.
-/

open scoped ENNReal ComplexConjugate lp InnerProductSpace

noncomputable section

namespace LGT

open Finset ManyBody FluxTail Filter

namespace IsWeaklyCoupled

variable {Y E Z M 𝒬 ι : Type*} [Fintype E] [DecidableEq E] [DecidableEq Z] [AddCommGroup M]
  [Module ℂ M] [AddCommGroup 𝒬] [Fintype ι] {b : Module.Basis (Y × (E → Z)) ℂ M}
  {A : ι → Module.End ℂ M} {S : ι → Finset E} {φ : Z → ℝ} {σ : (E → Z) → 𝒬} {z₀ : Z} {v Δ : ℝ}
  {n k : ℕ}

omit [Fintype E] in
/-- Every charge may be forgotten. -/
theorem forget (h : IsWeaklyCoupled b A S φ σ z₀ v Δ n k) :
    IsWeaklyCoupled b A S φ (fun _ ↦ (0 : ℤ)) z₀ v Δ n k :=
  { h with
    charge_eq := fun _ _ _ _ ↦ rfl
    charge_add := fun _ _ ↦ rfl }

/-- The energy of every configuration other than the vacuum. -/
theorem sub_le_sum (h : IsWeaklyCoupled b A S φ σ z₀ v Δ n k) {l : E → Z} (hl : l ≠ fun _ ↦ z₀) :
    Δ - 2 * Real.exp 1 * n * v ≤
      ∑ e, φ (l e) - 2 * Real.exp 1 * n * v * (univ.filter fun e ↦ l e ≠ z₀).card := by
  set s := univ.filter fun e ↦ l e ≠ z₀ with hs
  have h1 : Δ * s.card ≤ ∑ e, φ (l e) := by
    rw [mul_comm, ← nsmul_eq_mul]
    refine (card_nsmul_le_sum _ (fun e ↦ φ (l e)) _ fun e he ↦
      h.le_energy _ (mem_filter.1 he).2).trans
        (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun e _ _ ↦ ?_)
    by_cases he : l e = z₀
    · rw [he, h.energy_zero]
    · exact h.gap_pos.le.trans (h.le_energy _ he)
  have h2 : (1 : ℝ) ≤ s.card := by
    obtain ⟨e, he⟩ := Function.ne_iff.1 hl
    exact_mod_cast Finset.card_pos.2 ⟨e, mem_filter.2 ⟨mem_univ e, he⟩⟩
  nlinarith [h.sub_pos]

/-- **The gapped vacuum** on the states with the label `y₀` and the labels of the sites in a finite
set `F` containing the vacuum. -/
theorem exists_isGappedVacuum (h : IsWeaklyCoupled b A S φ σ z₀ v Δ n k) {d : Y × (E → Z) → ℝ}
    {w : Y → ℝ} (hd : ∀ x, d x = w x.1 + ∑ e, φ (x.2 e)) (y₀ : Y) {F : Finset Z} (hF : z₀ ∈ F) :
    ∃ Ω E₁, IsGappedVacuum b (diagOp b d + ∑ i, A i) {x | x.1 = y₀ ∧ ∀ e, x.2 e ∈ F}
      (y₀, fun _ ↦ z₀) (Δ - 2 * Real.exp 1 * n * v) Ω E₁ := by
  obtain ⟨Ω, E₁, hΩ0, hΩ, hΩe, hgap⟩ := h.forget.exists_groundState hd y₀ hF
  exact ⟨Ω, E₁, hΩ0, fun x hx ↦ ⟨(hΩ x hx).1, (hΩ x hx).2.1⟩, hΩe, fun y hy h0 ↦
    hgap 0 _ (fun l _ hl _ ↦ h.sub_le_sum hl) y (fun x hx ↦ ⟨(hy x hx).1, (hy x hx).2, rfl⟩) h0⟩

/-- Every finite set of configurations with the label `y₀` and the labels of the sites in `R` is
contained in a set with a gapped vacuum. -/
theorem exists_isGappedVacuum_of_finset (h : IsWeaklyCoupled b A S φ σ z₀ v Δ n k)
    {d : Y × (E → Z) → ℝ} {w : Y → ℝ} (hd : ∀ x, d x = w x.1 + ∑ e, φ (x.2 e)) {R : Set Z}
    (hR : z₀ ∈ R) (y₀ : Y) (P : Finset (Y × (E → Z)))
    (hP : (P : Set (Y × (E → Z))) ⊆ {x | x.1 = y₀ ∧ ∀ e, x.2 e ∈ R}) :
    ∃ T' ⊆ {x : Y × (E → Z) | x.1 = y₀ ∧ ∀ e, x.2 e ∈ R}, (P : Set (Y × (E → Z))) ⊆ T' ∧
      ∃ Ω E₁, IsGappedVacuum b (diagOp b d + ∑ i, A i) T' (y₀, fun _ ↦ z₀)
        (Δ - 2 * Real.exp 1 * n * v) Ω E₁ := by
  classical
  -- the labels that occur
  set F : Finset Z := insert z₀ (P.biUnion fun x ↦ univ.image x.2) with hF
  refine ⟨{x | x.1 = y₀ ∧ ∀ e, x.2 e ∈ F}, fun x hx ↦ ⟨hx.1, fun e ↦ ?_⟩, fun x hx ↦
    ⟨(hP hx).1, fun e ↦ mem_insert_of_mem
      (mem_biUnion.2 ⟨x, mem_coe.1 hx, mem_image_of_mem _ (mem_univ e)⟩)⟩,
    h.exists_isGappedVacuum hd y₀ (mem_insert_self z₀ _)⟩
  have h1 := hx.2 e
  rw [hF, mem_insert, mem_biUnion] at h1
  rcases h1 with h1 | ⟨x', hx', h1⟩
  · rw [h1]
    exact hR
  · obtain ⟨e', _, h2⟩ := mem_image.1 h1
    rw [← h2]
    exact (hP (mem_coe.2 hx')).2 e'

/-- **The energies of pairs of states.** Let `E₀` be a lower bound of the energy of the states with
the label `y₀` and the labels of the sites in `R`. Among the combinations of any two such states
there is one, with coefficients not both zero, of energy at least `(E₀ + Δ - 2 e n v) ‖·‖²`: this is
a lower bound of the second min-max value of `H`, uniform in the volume. -/
theorem exists_add_mul_le (h : IsWeaklyCoupled b A S φ σ z₀ v Δ n k) {d : Y × (E → Z) → ℝ}
    {w : Y → ℝ} (hd : ∀ x, d x = w x.1 + ∑ e, φ (x.2 e)) {R : Set Z} (hR : z₀ ∈ R) {y₀ : Y}
    {E₀ : ℝ} (hE₀ : ∀ y, (∀ x, b.repr y x ≠ 0 → x.1 = y₀ ∧ ∀ e, x.2 e ∈ R) →
      E₀ * (basisInner b y y).re ≤ (basisInner b y ((diagOp b d + ∑ i, A i) y)).re) {y₁ y₂ : M}
    (hy₁ : ∀ x, b.repr y₁ x ≠ 0 → x.1 = y₀ ∧ ∀ e, x.2 e ∈ R)
    (hy₂ : ∀ x, b.repr y₂ x ≠ 0 → x.1 = y₀ ∧ ∀ e, x.2 e ∈ R) :
    ∃ a₁ a₂ : ℂ, (a₁ ≠ 0 ∨ a₂ ≠ 0) ∧ (E₀ + (Δ - 2 * Real.exp 1 * n * v)) *
        (basisInner b (a₁ • y₁ + a₂ • y₂) (a₁ • y₁ + a₂ • y₂)).re ≤
      (basisInner b (a₁ • y₁ + a₂ • y₂) ((diagOp b d + ∑ i, A i) (a₁ • y₁ + a₂ • y₂))).re := by
  exact exists_add_mul_le_of_exhaustion (T := {x | x.1 = y₀ ∧ ∀ e, x.2 e ∈ R})
    (h.exists_isGappedVacuum_of_finset hd hR y₀) hE₀ hy₁ hy₂

/-- **The ground state of a weakly coupled system is unique and has a gap, uniformly in the
volume.** Suppose that there are finitely many labels below every energy. Let `E₀` be the least
energy of the states of finite support with the label `y₀`. There is a normalized `ψ`, supported in
the configurations with the label `y₀`, with `H ψ = E₀ ψ`; the energy of the states of finite
support with the label `y₀` that are orthogonal to `ψ` is at least `(E₀ + Δ - 2 e n v) ‖·‖²`; and
every square-summable solution of `H u = E₀ u` with the label `y₀` is a multiple of `ψ`. -/
theorem exists_gapped_groundState [Finite Y] (h : IsWeaklyCoupled b A S φ σ z₀ v Δ n k)
    {d : Y × (E → Z) → ℝ} {w : Y → ℝ} (hd : ∀ x, d x = w x.1 + ∑ e, φ (x.2 e))
    (hφ : ∀ C, {z | φ z ≤ C}.Finite) (y₀ : Y) :
    ∃ ψ : ℓ²(Y × (E → Z), ℂ), ‖ψ‖ = 1 ∧ (∀ x, x.1 ≠ y₀ → ψ x = 0) ∧
      (∀ x, actL2 b (diagOp b d + ∑ i, A i) ψ x =
        groundEnergyOn b (diagOp b d + ∑ i, A i) {x | x.1 = y₀} * ψ x) ∧
      (∀ y, (∀ x, b.repr y x ≠ 0 → x.1 = y₀) → ⟪ψ, toL2 b y⟫_ℂ = 0 →
        (groundEnergyOn b (diagOp b d + ∑ i, A i) {x | x.1 = y₀} +
            (Δ - 2 * Real.exp 1 * n * v)) * (basisInner b y y).re ≤
          (basisInner b y ((diagOp b d + ∑ i, A i) y)).re) ∧
      ∀ u : ℓ²(Y × (E → Z), ℂ), (∀ x, x.1 ≠ y₀ → u x = 0) →
        (∀ x, actL2 b (diagOp b d + ∑ i, A i) u x =
          groundEnergyOn b (diagOp b d + ∑ i, A i) {x | x.1 = y₀} * u x) → u = ⟪ψ, u⟫_ℂ • ψ := by
  classical
  have hφ0 : ∀ z, 0 ≤ φ z := fun z ↦ by
    by_cases hz : z = z₀
    · rw [hz, h.energy_zero]
    · exact h.gap_pos.le.trans (h.le_energy z hz)
  -- the bounded part
  set c : ℝ := ∑ _i : ι, v with hc
  have hc0 : 0 ≤ c := sum_nonneg fun _ _ ↦ h.zero_le
  have hadj : IsAdjoint b (∑ i, A i) (∑ i, A i) := IsAdjoint.sum _ fun i _ ↦ h.isAdjoint i
  have hB : IsL2Bounded b (∑ i, A i) c :=
    (IsColumnBounded.sum _ fun i _ ↦ h.isColumnBounded i).isL2Bounded hc0 hadj
  -- the energy tends to infinity
  have hdlim : Tendsto d cofinite atTop := by
    refine tendsto_atTop.2 fun C ↦ ?_
    rw [eventually_cofinite]
    refine (Set.finite_iUnion fun y : Y ↦ (Set.finite_singleton y).prod
      (Set.Finite.pi' fun _ : E ↦ hφ (C - w y))).subset fun x hx ↦ ?_
    refine Set.mem_iUnion.2 ⟨x.1, rfl, fun e ↦ ?_⟩
    have h1 : d x < C := not_le.1 hx
    rw [hd] at h1
    have h2 : φ (x.2 e) ≤ ∑ e, φ (x.2 e) :=
      single_le_sum (f := fun e ↦ φ (x.2 e)) (fun _ _ ↦ hφ0 _) (mem_univ e)
    change φ (x.2 e) ≤ C - w x.1
    linarith
  refine exists_gapped_groundState_of_exhaustion (T := {x : Y × (E → Z) | x.1 = y₀})
    (x₀ := (y₀, fun _ ↦ z₀)) hc0 hB hadj
    hdlim h.sub_pos (fun P hP ↦ ?_) fun x x' hx hx' ↦ ?_
  · have h1 := h.exists_isGappedVacuum_of_finset hd (Set.mem_univ z₀) y₀ P
    simp only [Set.mem_univ, implies_true, and_true] at h1
    exact h1 hP
  · rw [LinearMap.sum_apply, map_sum, Finsupp.finsetSum_apply] at hx
    obtain ⟨i, _, h1⟩ := exists_ne_zero_of_sum_ne_zero hx
    exact (h.fst_eq i x x' h1).symm.trans hx'

end IsWeaklyCoupled

end LGT
