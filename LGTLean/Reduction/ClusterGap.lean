/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.BlockOperators
import LGTLean.Reduction.GroundStatePairs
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
(`LGT.FluxTail.exists_groundState_of_pairs`).

The statements mention no gauge theory; the file moves to QICLean with
`LGTLean/Reduction/ClusterEquation.lean`.

## Main results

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
  classical
  -- the labels that occur in the two states
  set F : Finset Z := insert z₀ (((b.repr y₁).support ∪ (b.repr y₂).support).biUnion
    fun x ↦ univ.image x.2) with hF
  have hFR : ∀ z ∈ F, z ∈ R := fun z hz ↦ by
    rw [hF, mem_insert, mem_biUnion] at hz
    rcases hz with rfl | ⟨x, hx, hz⟩
    · exact hR
    · obtain ⟨e, _, rfl⟩ := mem_image.1 hz
      rcases mem_union.1 hx with hx | hx
      · exact (hy₁ x (Finsupp.mem_support_iff.1 hx)).2 e
      · exact (hy₂ x (Finsupp.mem_support_iff.1 hx)).2 e
  have hyF : ∀ a₁ a₂ : ℂ, ∀ x, b.repr (a₁ • y₁ + a₂ • y₂) x ≠ 0 →
      x.1 = y₀ ∧ (∀ e, x.2 e ∈ F) ∧ (0 : ℤ) = 0 := fun a₁ a₂ x hx ↦ by
    have h1 : x ∈ (b.repr y₁).support ∪ (b.repr y₂).support := by
      by_contra h1
      rw [mem_union, not_or, Finsupp.notMem_support_iff, Finsupp.notMem_support_iff] at h1
      refine hx ?_
      rw [map_add, map_smul, map_smul, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply,
        h1.1, h1.2]
      simp
    refine ⟨?_, fun e ↦ mem_insert_of_mem (mem_biUnion.2 ⟨x, h1, mem_image_of_mem _ (mem_univ e)⟩),
      rfl⟩
    rcases mem_union.1 h1 with h1 | h1
    · exact (hy₁ x (Finsupp.mem_support_iff.1 h1)).1
    · exact (hy₂ x (Finsupp.mem_support_iff.1 h1)).1
  obtain ⟨Ω, E₁, hΩ0, hΩ, hΩe, hgap⟩ := h.forget.exists_groundState hd y₀ (mem_insert_self z₀ _)
  have hN : 0 < (basisInner b Ω Ω).re := by
    refine lt_of_le_of_ne (re_basisInner_self_nonneg (b := b) Ω) fun h1 ↦ ?_
    have h2 : basisInner b Ω Ω = 0 := by rw [← ofReal_re_basisInner_self, ← h1, Complex.ofReal_zero]
    rw [basisInner_self_eq_zero_iff] at h2
    rw [h2] at hΩ0
    simp at hΩ0
  have hE : E₀ ≤ E₁ := by
    have h1 := hE₀ Ω fun x hx ↦ ⟨(hΩ x hx).1, fun e ↦ hFR _ ((hΩ x hx).2.1 e)⟩
    rw [hΩe Ω fun x hx ↦ ⟨(hΩ x hx).1, (hΩ x hx).2.1⟩, Complex.re_ofReal_mul] at h1
    exact le_of_mul_le_mul_right h1 hN
  have key : ∀ a₁ a₂ : ℂ, a₁ * basisInner b Ω y₁ + a₂ * basisInner b Ω y₂ = 0 →
      (E₀ + (Δ - 2 * Real.exp 1 * n * v)) *
        (basisInner b (a₁ • y₁ + a₂ • y₂) (a₁ • y₁ + a₂ • y₂)).re ≤
      (basisInner b (a₁ • y₁ + a₂ • y₂) ((diagOp b d + ∑ i, A i) (a₁ • y₁ + a₂ • y₂))).re :=
    fun a₁ a₂ h1 ↦ (mul_le_mul_of_nonneg_right (add_le_add_left hE _)
      (re_basisInner_self_nonneg (b := b) _)).trans
        (hgap 0 _ (fun l _ hl _ ↦ h.sub_le_sum hl) _ (hyF a₁ a₂) (by
          rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, h1]))
  by_cases h1 : basisInner b Ω y₁ = 0
  · exact ⟨1, 0, Or.inl one_ne_zero, key 1 0 (by rw [h1]; simp)⟩
  · exact ⟨basisInner b Ω y₂, -basisInner b Ω y₁, Or.inr (neg_ne_zero.2 h1), key _ _ (by ring)⟩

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
  have hself := isSelfAdjoint_extend hc0 hB hadj
  have hact : ∀ (u : ℓ²(Y × (E → Z), ℂ)) x, actL2 b (diagOp b d + ∑ i, A i) u x =
      d x * u x + extendL2 b (∑ i, A i) u x := fun u x ↦
    actL2_eq_of_isAdjoint hc0 hB hadj (fun x ↦ by rw [LinearMap.add_apply, diagOp_basis]) u x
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
  -- the terms keep the label `y₀`
  have hTS : ∀ u : ℓ²(Y × (E → Z), ℂ), (∀ x ∉ {x : Y × (E → Z) | x.1 = y₀}, u x = 0) →
      ∀ x ∉ {x : Y × (E → Z) | x.1 = y₀}, extendL2 b (∑ i, A i) u x = 0 := fun u hu x hx ↦ by
    have h1 := actL2_eq_of_isAdjoint (d := 0) hc0 hB hadj (H := ∑ i, A i) (fun x ↦ by simp) u x
    rw [Pi.zero_apply, Complex.ofReal_zero, zero_mul, zero_add] at h1
    rw [← h1, actL2, lp.inner_eq_tsum]
    refine (tsum_congr fun x' ↦ ?_).trans tsum_zero
    by_cases h2 : b.repr ((∑ i, A i) (b x)) x' = 0
    · rw [toL2_apply, h2, inner_zero_left]
    · rw [LinearMap.sum_apply, map_sum, Finsupp.finsetSum_apply] at h2
      obtain ⟨i, _, h3⟩ := exists_ne_zero_of_sum_ne_zero h2
      rw [hu x' fun h4 ↦ hx ((h.fst_eq i x' x h3).symm.trans h4), inner_zero_right]
  have hE := groundEnergyOn_eq hB d {x : Y × (E → Z) | x.1 = y₀}
  -- the energy is bounded below
  obtain ⟨e₀, he₀⟩ : ∃ e₀ : ℝ, ∀ y, e₀ * (basisInner b y y).re ≤
      (basisInner b y ((diagOp b d + ∑ i, A i) y)).re := by
    obtain ⟨x₀, hx₀⟩ := (show ∃ x₀, ∀ x, d x₀ ≤ d x from
      have : Nonempty (Y × (E → Z)) := ⟨(y₀, fun _ ↦ z₀)⟩
      hdlim.exists_forall_le)
    refine ⟨d x₀ - ‖extendL2 b (∑ i, A i)‖, fun y ↦ ?_⟩
    rw [← energy_toL2 hB, ← norm_sq_toL2]
    exact sub_norm_mul_le_energy hx₀ _ (S := Set.univ)
      (mem_trialStates_iff.2 ⟨y, fun x hx ↦ absurd (Set.mem_univ x) hx, rfl⟩)
  obtain ⟨ψ, h1, h2, h3, h4, h5⟩ := exists_groundState_of_pairs hdlim hself
    (S := {x : Y × (E → Z) | x.1 = y₀}) ⟨(y₀, fun _ ↦ z₀), rfl⟩ hTS h.sub_pos
    fun u₁ hu₁ u₂ hu₂ ↦ by
      obtain ⟨y₁, hy₁, rfl⟩ := (mem_trialStates_iff (b := b)).1 hu₁
      obtain ⟨y₂, hy₂, rfl⟩ := (mem_trialStates_iff (b := b)).1 hu₂
      have hsupp : ∀ {y : M}, (∀ x ∉ {x : Y × (E → Z) | x.1 = y₀}, b.repr y x = 0) →
          ∀ x, b.repr y x ≠ 0 → x.1 = y₀ ∧ ∀ e, x.2 e ∈ Set.univ := fun hy x hx ↦
        ⟨by_contra fun h6 ↦ hx (hy x h6), fun _ ↦ Set.mem_univ _⟩
      obtain ⟨a₁, a₂, ha, h6⟩ := h.exists_add_mul_le hd (Set.mem_univ z₀) (y₀ := y₀)
        (E₀ := groundEnergyOn b (diagOp b d + ∑ i, A i) {x | x.1 = y₀})
        (fun y hy ↦ groundEnergyOn_mul_le he₀ fun x hx ↦ by_contra fun h7 ↦ hx (hy x h7).1)
        (hsupp hy₁) (hsupp hy₂)
      refine ⟨a₁, a₂, ha, ?_⟩
      rwa [← map_smul, ← map_smul, ← map_add, energy_toL2 hB, norm_sq_toL2, ← hE]
  rw [← hE] at h3 h4 h5
  refine ⟨ψ, h1, h2, fun x ↦ (hact ψ x).trans (h3 x), fun y hy h0 ↦ ?_, fun u hu hu' ↦ ?_⟩
  · rw [← energy_toL2 hB, ← norm_sq_toL2]
    exact h4 _ (mem_trialStates_iff.2 ⟨y, fun x hx ↦ by_contra fun h6 ↦ hx (hy x h6), rfl⟩) h0
  · exact h5 u hu fun x ↦ (hact u x).symm.trans (hu' x)

end IsWeaklyCoupled

end LGT
