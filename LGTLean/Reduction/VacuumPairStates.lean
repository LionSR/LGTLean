/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.PatternVacua
import LGTLean.Reduction.VacuumPairGap

/-!
# The low states above a vacuum and a false vacuum

Let `H₀ = ∑_b h_b` be energies of configurations with a vacuum `a` and a false vacuum `q` of a
positive energy that can be small, and let `V` be an interaction as in
`LGT.PatternGap.exists_vacuum_transform`.

`LGT.PatternGap.exists_vacuum_isGappedGroundSpaceOn`: **let `p_i`, `i ∈ ι`, be finitely many
configurations with energies `H₀(p_i) ≤ m`, and let `H₀ ≥ Δ₀` on the functions that vanish on all of
them. Then `H = H₀ + V` has `|ι|` orthonormal eigenvectors with energies in an interval of length
`(1 + C α) m + 2 η`, and all other energies are at least `(1 - C α) Δ₀` above the lower end of the
interval.** There are two uses.

* **One vacuum.** `ι` has one element, `p = a` and `m = 0`: `H` has one ground state, and the gap
  above it is at least `(1 - C α) Δ₀ - 2 η`, where `Δ₀` is the least energy of a configuration other
  than `a`, the false vacuum included. The false vacuum is excluded as a second ground state by its
  energy, however small, if this energy is large compared with `η`.
* **Two low states.** `ι` has two elements, `p = a, q` and `m = H₀(q)`: if the energy of the false
  vacuum is small compared with that of all other configurations, `H` has exactly two low states.

In between, when the energy of the false vacuum is comparable to that of the excitations, only the
first statement is of use. Nothing is claimed about an eigenvector near the false vacuum then.

The file mentions no gauge theory and belongs in QICLean.
-/

open ManyBody LGT.FluxTail LGT.LocalCutoff LGT.UniformTrotter Filter Topology
open scoped lp InnerProductSpace

noncomputable section

namespace LGT

namespace PatternGap

/-- **The low states above a vacuum and a false vacuum.** For all `κ₀ > 0` and `0 < θ ≤ 1` there are
`a₀ > 0` and `C₀ ≥ 0` with `C₀ a₀ ≤ 1 / 4` and the following property. Let `h`, `𝒞`, `V`, `μ > 0`,
`α ≤ a₀` and `η` be as in `LGT.PatternGap.exists_vacuum_transform`. Let `p_i`, `i ∈ ι`, be finitely
many different configurations with `H₀(p_i) ≤ m` for `H₀ = ∑_b ω_b h_b`. Let `F` be a closed
subspace of
`ℓ²` that contains the functions `1_{p_i}` and that is invariant under all `𝒞_X`, the phases of `H₀`
and the restrictions to finite sets that exhaust the configurations; on the configurations that
occur in `F`, let `H₀` agree with a function that tends to infinity. Let `Δ₀` be a lower bound of
`H₀` on the functions in `F` that vanish on all `p_i`, and
`(1 + C₀ α) m + 2 η < (1 - C₀ α) Δ₀`. Then for `H = H₀ + ∑_X V_X` there are a number `E₀`,
orthonormal eigenvectors `Ψ_i` in `F`, `i ∈ ι`, and a unitary operator `U` such that

* the eigenvalues are in `[E₀, E₀ + (1 + C₀ α) m + 2 η]`, and `H ≥ E₀ + (1 - C₀ α) Δ₀` on the
  finitely supported functions in `F` that are orthogonal to all `Ψ_i`;
* `U` is quasi-local with the size `C₀ α` and preserves `F`, and for every `w` in the span of the
  `Ψ_i` the energy `H₀` in the state `U w` is at most
  `((1 + C₀ α) m + 2 η) / (1 - C₀ α) ‖w‖²`. -/
theorem exists_vacuum_isGappedGroundSpaceOn {κ₀ : ℝ} (hκ : 0 < κ₀) {θ : ℝ} (hθ : 0 < θ)
    (hθ1 : θ ≤ 1) :
    ∃ a₀ C₀ : ℝ, 0 < a₀ ∧ 0 ≤ C₀ ∧ C₀ * a₀ ≤ 1 / 4 ∧ ∀ {𝔼 κ B ι : Type*} [Fintype 𝔼]
      [DecidableEq 𝔼] [Fintype B] [Fintype ι] {ω : B → ℝ} {h : B → (𝔼 → κ) → ℝ}
      {I : B → Finset 𝔼} {a q : 𝔼 → κ} {J μ : ℝ} {n₀ : ℕ} {𝒮 : Set (Finset 𝔼)}
      {Sm : Finset 𝔼 → Prop} {Λ : Finset 𝔼 → Set (B → ℝ)}
      {𝒞 : Finset 𝔼 → Submodule ℂ (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)}
      {C : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {f : Finset 𝔼 → (B → ℝ) → B → ℝ}
      {V : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {v : Finset 𝔼 → ℝ} {α η : ℝ},
      0 < J → 0 < μ → 0 < n₀ → (∀ b, (I b).Nonempty) → IsVacuumSpace ω h I a q 𝒮 Sm 𝒞 n₀ →
      IsVacuumPair ω h I J θ μ a q 𝒮 Sm Λ → IsExchange ω h I μ a q Sm 𝒞 C f →
      IsBoundedFamily h I J 𝒞 V v → (∀ X, IsSelfAdjoint (V X)) → V ∅ = 0 →
      (∀ X, Sm X → HasEnergyColumn h I J X (V X - conj C (V X)) (μ / J * v X)) →
      HasWeight κ₀ v α → 0 ≤ α → α ≤ a₀ → 0 < η →
      (3 * J * Fintype.card 𝔼 * Real.exp (-(κ₀ / 2 * n₀)) ≤ η ∨
        ∀ X : Finset 𝔼, n₀ ≤ X.card → ¬Sm X) →
      ∀ {p : ι → 𝔼 → κ} {F : Submodule ℂ (ConfigL2 𝔼 κ)} {d' : (𝔼 → κ) → ℝ} {S : Set (𝔼 → κ)}
        {D : ℕ → Set (𝔼 → κ)} {m Δ₀ : ℝ},
      Function.Injective p → 0 ≤ m → (∀ i, ∑ b, ω b * h b (p i) ≤ m) →
      IsClosed (F : Set (ConfigL2 𝔼 κ)) → (∀ i, ketL2 (p i) ∈ F) →
      (∀ X, ∀ T ∈ 𝒞 X, ∀ ψ ∈ F, T ψ ∈ F) →
      (∀ s, ∀ ψ ∈ F, phase (fun x ↦ ∑ b, ω b * h b x) s ψ ∈ F) →
      Tendsto d' cofinite atTop → (∀ x ∈ S, d' x = ∑ b, ω b * h b x) → (∀ ψ ∈ F, ∀ x ∉ S, ψ x = 0) →
      (∀ M, (D M).Finite) → Monotone D → (∀ x, ∃ M, x ∈ D M) →
      (∀ χ ∈ F, (∀ i, χ (p i) = 0) → Summable (fun x ↦ (∑ b, ω b * h b x) * ‖χ x‖ ^ 2) →
        Δ₀ * ‖χ‖ ^ 2 ≤ ∑' x, (∑ b, ω b * h b x) * ‖χ x‖ ^ 2) →
      (1 + C₀ * α) * m + 2 * η < (1 - C₀ * α) * Δ₀ →
      ∃ (Ψ : ι → ConfigL2 𝔼 κ) (E : ι → ℝ) (E₀ : ℝ) (U : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ),
        IsGappedGroundSpaceOn F (fun x ↦ ∑ b, ω b * h b x) (∑ X, V X) Ψ E E₀
          ((1 + C₀ * α) * m + 2 * η) ((1 - C₀ * α) * Δ₀) ∧
        IsQuasiLocal h I J 𝒞 κ₀ (κ₀ / 2) (C₀ * α) U ∧
        U ∈ unitary (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) ∧ (∀ ψ ∈ F, U ψ ∈ F) ∧
        ∀ w ∈ Submodule.span ℂ (Set.range Ψ),
          Summable (fun x ↦ (∑ b, ω b * h b x) * ‖U w x‖ ^ 2) ∧
          (1 - C₀ * α) * ∑' x, (∑ b, ω b * h b x) * ‖U w x‖ ^ 2 ≤
            ((1 + C₀ * α) * m + 2 * η) * ‖w‖ ^ 2 := by
  classical
  obtain ⟨a₀, C₀, ha₀, hC₀, hCa, H⟩ := exists_vacuum_transform hκ hθ hθ1
  refine ⟨a₀, C₀, ha₀, hC₀, hCa, ?_⟩
  intro 𝔼 κ B ι _ _ _ _ ω h I a q J μ n₀ 𝒮 Sm Λ 𝒞 C f V v α η hJ hμ hn₀ hI h𝒞 hp hC hV hVs hVe hVg
    hw hα0 hα hη hη' p F d' S D m Δ₀ hpi hm hpm hFc hpF hF𝒞 hphase hd' hdd hFS hD hDmono hDex hgap
    hηΔ
  obtain ⟨U, E, hU, hUF, hdom', -, hform, hQ⟩ :=
    H hJ hμ hn₀ hI h𝒞 hp hC hV hVs hVe hVg hw hα0 hα hη hη'
  have hCα0 : 0 ≤ C₀ * α := mul_nonneg hC₀ hα0
  have hCα : C₀ * α ≤ 1 / 4 := (mul_le_mul_of_nonneg_left hα hC₀).trans hCa
  have hpos : ∀ b x, 0 ≤ ω b * h b x := fun b x ↦
    mul_nonneg (zero_le_one.trans (hp.one_le b)) (hp.nonneg b x)
  have : CompleteSpace F := hFc.completeSpace_coe
  have hU1 : ∀ ψ, U (star U ψ) = ψ := DFunLike.congr_fun (Unitary.mem_iff.1 hU).2
  have hU2 : ∀ ψ, star U (U ψ) = ψ := DFunLike.congr_fun (Unitary.mem_iff.1 hU).1
  have hadj : ∀ ψ φ, ⟪star U ψ, φ⟫_ℂ = ⟪ψ, U φ⟫_ℂ := fun ψ φ ↦
    ContinuousLinearMap.adjoint_inner_left U φ ψ
  have hUnorm : ∀ ψ, ‖U ψ‖ = ‖ψ‖ := fun ψ ↦ by
    rw [@norm_eq_sqrt_re_inner ℂ, @norm_eq_sqrt_re_inner ℂ, ← hadj, hU2]
  -- the inverse preserves `F`
  have hUF' : ∀ ψ ∈ F, star U ψ ∈ F :=
    star_apply_mem_of_forall h𝒞.star_mem hUF hFc hF𝒞
  -- the trial states
  let e : ι → ConfigL2 𝔼 κ := fun i ↦ star U (ketL2 (p i))
  have hUe : ∀ i, U (e i) = ketL2 (p i) := fun i ↦ hU1 _
  have he : LinearIndependent ℂ e := by
    refine LinearIndependent.of_comp (U : ConfigL2 𝔼 κ →ₗ[ℂ] ConfigL2 𝔼 κ) ?_
    have h1 : (U : ConfigL2 𝔼 κ →ₗ[ℂ] ConfigL2 𝔼 κ) ∘ e = fun i ↦ ketL2 (p i) := funext hUe
    rw [h1, Fintype.linearIndependent_iff]
    intro g hg i
    have h2 := congrArg (fun ψ : ConfigL2 𝔼 κ ↦ ⟪ketL2 (p i), ψ⟫_ℂ) hg
    simp only [inner_sum, inner_smul_right, inner_ketL2, inner_zero_right] at h2
    have h3 : ∀ j, g j * ketL2 (p j) (p i) = if j = i then g j else 0 := fun j ↦ by
      rw [ketL2_apply]
      by_cases hj : j = i
      · simp [hj]
      · simp [hj, hpi.eq_iff, Ne.symm hj]
    simp only [h3, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h2
    exact h2
  have heL : ∀ w ∈ Submodule.span ℂ (Set.range e), ∀ x, (∀ i, p i ≠ x) → U w x = 0 := by
    intro w hw x hx
    induction hw using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      rw [hUe, ketL2_apply, ite_eq_right fun h0 ↦ hx i h0.symm]
    | zero => rw [map_zero]; rfl
    | add y z _ _ hy hz => rw [map_add, lp.coeFn_add, Pi.add_apply, hy, hz, add_zero]
    | smul c y _ hy => rw [map_smul, lp.coeFn_smul, Pi.smul_apply, hy, smul_zero]
  have hTF : ∀ ψ ∈ F, (∑ X, V X) ψ ∈ F := fun ψ hψ ↦ by
    rw [_root_.sum_apply]
    exact Submodule.sum_mem _ fun X _ ↦ hF𝒞 X _ (hV.mem X) ψ hψ
  have hTs : IsSelfAdjoint (∑ X, V X) := isSelfAdjoint_sum _ fun X _ ↦ hVs X
  -- the energy of a vector in the domain
  have hE : ∀ w z : ConfigL2 𝔼 κ, (∀ x, z x = (∑ b, ω b * h b x : ℝ) * w x + (∑ X, V X) w x) →
      Summable (fun x ↦ (∑ b, ω b * h b x) * ‖U w x‖ ^ 2) ∧
      0 ≤ ∑' x, (∑ b, ω b * h b x) * ‖U w x‖ ^ 2 ∧
      |(⟪w, z⟫_ℂ).re - E * ‖w‖ ^ 2 - ∑' x, (∑ b, ω b * h b x) * ‖U w x‖ ^ 2| ≤
        C₀ * α * ∑' x, (∑ b, ω b * h b x) * ‖U w x‖ ^ 2 + η * ‖w‖ ^ 2 := fun w z hz ↦ by
    have h1 := hform w (z - (∑ X, V X) w) fun x ↦ by
      rw [lp.coeFn_sub, Pi.sub_apply, hz, add_sub_cancel_right]
    rw [sub_add_cancel] at h1
    exact ⟨h1.1, tsum_nonneg fun x ↦
      mul_nonneg (Finset.sum_nonneg fun b _ ↦ hpos b x) (sq_nonneg _), h1.2⟩
  obtain ⟨Ψ, E', hΨ⟩ := exists_isGappedGroundSpaceOn_of_trialStates (K := F)
    (d := fun x ↦ ∑ b, ω b * h b x) (T := ∑ X, V X) hd' hdd hFS hTs hTF hphase hD hDmono hDex
    (fun i ↦ hUF' _ (hpF i)) he (m := E - η) (μ := E + (1 + C₀ * α) * m + η)
    (γ := E + (1 - C₀ * α) * Δ₀ - η) (by linarith)
    (fun w hw ↦ by
      have h0 := heL w hw
      have hfin : (Function.support (U w)).Finite :=
        (Set.finite_range p).subset fun x hx ↦ by
          by_contra h1
          exact hx (h0 x fun i hi ↦ h1 ⟨i, hi⟩)
      obtain ⟨ξ, hξ⟩ := exists_diag_of_finite (d := fun x ↦ ∑ b, ω b * h b x) hfin
      obtain ⟨φ, hφ⟩ := hdom' _ _ hξ
      rw [hU2] at hφ
      have hz : ∀ x, (φ + (∑ X, V X) w) x =
          (∑ b, ω b * h b x : ℝ) * w x + (∑ X, V X) w x := fun x ↦ by
        rw [lp.coeFn_add, Pi.add_apply, hφ]
      refine ⟨_, hz, ?_⟩
      obtain ⟨h1, h2, h3⟩ := hE w _ hz
      have h4 : ∑' x, (∑ b, ω b * h b x) * ‖U w x‖ ^ 2 ≤ m * ‖w‖ ^ 2 := by
        have h5 : HasSum (fun x ↦ ‖U w x‖ ^ 2) (‖w‖ ^ 2) := by
          have h6 := lp.hasSum_norm (p := 2) (by norm_num) (U w)
          simpa [hUnorm] using h6
        refine hasSum_le (fun x ↦ ?_) h1.hasSum (h5.mul_left m)
        by_cases hx : ∃ i, p i = x
        · obtain ⟨i, rfl⟩ := hx
          exact mul_le_mul_of_nonneg_right (hpm i) (sq_nonneg _)
        · push Not at hx
          simp [h0 x hx]
      have h5 := (abs_le.1 h3).2
      nlinarith [mul_le_mul_of_nonneg_left h4 (by linarith : 0 ≤ 1 + C₀ * α)])
    (fun w _ z hz ↦ by
      obtain ⟨-, h2, h3⟩ := hE w z hz
      have h5 := (abs_le.1 h3).1
      nlinarith [mul_nonneg (by linarith : 0 ≤ 1 - C₀ * α) h2])
    (fun w hwF hwe z hz ↦ by
      obtain ⟨h1, h2, h3⟩ := hE w z hz
      have h4 := hgap (U w) (hUF F hFc hF𝒞 w hwF) (fun i ↦ by
        rw [← inner_ketL2, ← hadj]
        exact hwe i) h1
      rw [hUnorm] at h4
      have h5 := (abs_le.1 h3).1
      nlinarith [mul_le_mul_of_nonneg_left h4 (by linarith : 0 ≤ 1 - C₀ * α)])
  refine ⟨Ψ, E', E - η, U, ?_, hQ, hU, hUF F hFc hF𝒞, fun w hw ↦ ?_⟩
  · convert hΨ using 1 <;> ring
  · obtain ⟨z, -, hz, hzE⟩ := exists_energy_le_of_mem_span hΨ.orthonormal hΨ.eigen
      (μ := E + (1 + C₀ * α) * m + η) (fun j ↦ by linarith [hΨ.energy_le j]) hw
    obtain ⟨h1, h2, h3⟩ := hE w z hz
    refine ⟨h1, ?_⟩
    have h5 := (abs_le.1 h3).1
    linarith

end PatternGap

end LGT

end
