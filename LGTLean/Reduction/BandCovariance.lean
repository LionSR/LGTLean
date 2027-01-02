/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.BandSpan
import LGTLean.Reduction.CovariantFrame
import Mathlib.Algebra.Group.AddChar

/-!
# Symmetries of a band, and a covariant basis

Let `H = d + T` have orthonormal eigenvectors `Ψ_0, …, Ψ_m` and a gap above them. A unitary symmetry
`S` of `H` maps `Ψ_0` to a multiple of itself if the other eigenvalues are different
(`LGT.eq_smul_of_gap`), and it preserves the span of `Ψ_1, …, Ψ_m`
(`LGT.map_mem_span_of_gap`).

Let `Φ_i` be an orthonormal basis of the band in which `H` is a hopping matrix that decays. If there
are vectors `g_i`, for example those that local operators create from `Ψ_0`, that the symmetries
permute and with `⟨Φ_j, g_i⟩` close to `ζ δ_{ij}`, then there is an orthonormal basis of the band
that the symmetries permute, and the hopping matrix in it is invariant and decays
(`LGT.exists_covariant_band_basis`).

If the symmetries are translations, the plane waves reduce the Hamiltonian to a matrix for every
momentum (`LGT.energy_planeWave`).

The file mentions no gauge theory and belongs in QICLean.
-/

open ManyBody LGT.FluxTail Filter Topology
open scoped lp InnerProductSpace

noncomputable section

namespace LGT

variable {X : Type*} {d : X → ℝ} {T : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)}

/-- **A symmetry of `d + T` on a subspace `F`**: an isometry that preserves `F` and commutes with
the operator. -/
structure IsEnergySymmetry (d : X → ℝ) (T : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) (F : Submodule ℂ ℓ²(X, ℂ))
    (S : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) : Prop where
  inner : ∀ a b, ⟪S a, S b⟫_ℂ = ⟪a, b⟫_ℂ
  mem : ∀ a ∈ F, S a ∈ F
  energy : ∀ a z : ℓ²(X, ℂ), (∀ x, z x = d x * a x + T a x) →
    ∀ x, S z x = d x * S a x + T (S a) x

section Gap

variable {m : ℕ} {Ψ : Fin (m + 1) → ℓ²(X, ℂ)} {E : Fin (m + 1) → ℝ} {γ : ℝ}
  {F : Submodule ℂ ℓ²(X, ℂ)} (hT : IsSelfAdjoint T) (hΨF : ∀ i, Ψ i ∈ F)
  (hΨ : Orthonormal ℂ Ψ) (hE : ∀ i x, (d x : ℂ) * Ψ i x + T (Ψ i) x = E i * Ψ i x)
  (hγ : ∀ w ∈ F, ∀ z : ℓ²(X, ℂ), (∀ x, z x = d x * w x + T w x) → (∀ i, ⟪Ψ i, w⟫_ℂ = 0) →
    γ * ‖w‖ ^ 2 ≤ (⟪w, z⟫_ℂ).re)

include hT hΨF hΨ hE hγ

/-- **An eigenvector below the gap** is a combination of the `Ψ_i` with the same eigenvalue. -/
theorem eq_sum_of_gap {e : ℝ} (he : e < γ) {v : ℓ²(X, ℂ)} (hv : v ∈ F)
    (hvE : ∀ x, (d x : ℂ) * v x + T v x = e * v x) :
    (∀ i, E i ≠ e → ⟪Ψ i, v⟫_ℂ = 0) ∧ v = ∑ i, ⟪Ψ i, v⟫_ℂ • Ψ i := by
  classical
  have hsymm : ∀ i, (E i : ℂ) * ⟪Ψ i, v⟫_ℂ = e * ⟪Ψ i, v⟫_ℂ := fun i ↦ by
    have h1 := inner_energy_comm hT (v := Ψ i) (w := v) (z := (E i : ℂ) • Ψ i)
      (z' := (e : ℂ) • v) (fun x ↦ (hE i x).symm) fun x ↦ (hvE x).symm
    rwa [inner_smul_left, inner_smul_right, Complex.conj_ofReal] at h1
  refine ⟨fun i hi ↦ ?_, ?_⟩
  · have h1 := hsymm i
    rw [← sub_eq_zero, ← sub_mul, ← Complex.ofReal_sub] at h1
    exact (mul_eq_zero.1 h1).resolve_left (Complex.ofReal_ne_zero.2 (sub_ne_zero.2 hi))
  set u := v - ∑ i, ⟪Ψ i, v⟫_ℂ • Ψ i with hu
  have hu0 : ∀ i, ⟪Ψ i, u⟫_ℂ = 0 := fun i ↦ by
    rw [hu, inner_sub_right, hΨ.inner_right_fintype, sub_self]
  have h1 := hγ u (F.sub_mem hv (Submodule.sum_mem _ fun i _ ↦ F.smul_mem _ (hΨF i)))
    ((e : ℂ) • u) (fun x ↦ by
      have h2 : T u = T v - ∑ i, ⟪Ψ i, v⟫_ℂ • T (Ψ i) := by
        simp only [hu, map_sub, map_sum, map_smul]
      have h3 : ∑ i, (e : ℂ) * (⟪Ψ i, v⟫_ℂ * Ψ i x) =
          ∑ i, (d x * (⟪Ψ i, v⟫_ℂ * Ψ i x) + ⟪Ψ i, v⟫_ℂ * T (Ψ i) x) :=
        Finset.sum_congr rfl fun i _ ↦ by
          linear_combination -Ψ i x * hsymm i - ⟪Ψ i, v⟫_ℂ * hE i x
      rw [h2, hu]
      simp only [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply, lp.coeFn_sum,
        Finset.sum_apply, smul_eq_mul]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h3
      linear_combination -hvE x - h3) hu0
  rw [inner_smul_right, inner_self_eq_norm_sq_to_K] at h1
  have h2 : ((e : ℂ) * (RCLike.ofReal ‖u‖ : ℂ) ^ 2).re = e * ‖u‖ ^ 2 := by
    have h3 : ((e : ℂ) * ((‖u‖ : ℝ) : ℂ) ^ 2).re = e * ‖u‖ ^ 2 := by norm_cast
    exact h3
  rw [h2] at h1
  have h3 : ‖u‖ ^ 2 ≤ 0 := by nlinarith [sq_nonneg ‖u‖]
  exact sub_eq_zero.1 (norm_eq_zero.1
    (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h3 (sq_nonneg _))))

variable (hE0 : ∀ i, i ≠ 0 → E i ≠ E 0)

include hE0

/-- **The ground state is unique.** A vector of `F` with the energy `E_0` is a multiple of `Ψ_0`, if
the other eigenvalues are different and `E_0 < γ`. -/
theorem eq_smul_of_gap (h0 : E 0 < γ) {v : ℓ²(X, ℂ)} (hv : v ∈ F)
    (hvE : ∀ x, (d x : ℂ) * v x + T v x = E 0 * v x) : v = ⟪Ψ 0, v⟫_ℂ • Ψ 0 := by
  obtain ⟨h1, h2⟩ := eq_sum_of_gap hT hΨF hΨ hE hγ h0 hv hvE
  refine h2.trans (Finset.sum_eq_single 0 (fun i _ hi ↦ ?_) fun h ↦
    absurd (Finset.mem_univ _) h)
  rw [h1 i (hE0 i hi), zero_smul]

/-- **A symmetry preserves the band.** Let `S` preserve `F` and map solutions of `z = H v` to
solutions. Then it preserves the span of `Ψ_1, …, Ψ_m`. -/
theorem map_mem_span_of_gap (hEγ : ∀ i, E i < γ) {S : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)}
    (hSF : ∀ v ∈ F, S v ∈ F) (hSH : ∀ v z : ℓ²(X, ℂ), (∀ x, z x = d x * v x + T v x) →
      ∀ x, S z x = d x * S v x + T (S v) x) {v : ℓ²(X, ℂ)}
    (hv : v ∈ Submodule.span ℂ (Set.range fun i : Fin m ↦ Ψ i.succ)) :
    S v ∈ Submodule.span ℂ (Set.range fun i : Fin m ↦ Ψ i.succ) := by
  have h1 : Submodule.span ℂ (Set.range fun i : Fin m ↦ Ψ i.succ) ≤
      (Submodule.span ℂ (Set.range fun i : Fin m ↦ Ψ i.succ)).comap (S : ℓ²(X, ℂ) →ₗ[ℂ] _) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨i, rfl⟩
    have h2 := hSH (Ψ i.succ) ((E i.succ : ℂ) • Ψ i.succ) fun x ↦ (hE i.succ x).symm
    obtain ⟨h3, h4⟩ := eq_sum_of_gap hT hΨF hΨ hE hγ (hEγ i.succ) (hSF _ (hΨF i.succ))
      fun x ↦ by rw [← h2, map_smul]; rfl
    change S (Ψ i.succ) ∈ Submodule.span ℂ (Set.range fun i : Fin m ↦ Ψ i.succ)
    rw [h4, Fin.sum_univ_succ, h3 0 (hE0 _ (Fin.succ_ne_zero i)).symm, zero_smul, zero_add]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _
      (Submodule.subset_span ⟨j, rfl⟩)
  exact h1 hv

/-- **Symmetries on the ground state and on the band**: they multiply the ground state by phases and
preserve the span of `Ψ_1, …, Ψ_m`. -/
theorem exists_phase_of_gap (hEγ : ∀ i, E i < γ) {𝒱 : Type*} {S : 𝒱 → ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)}
    (hSn : ∀ v a, ‖S v a‖ = ‖a‖) (hSF : ∀ v, ∀ a ∈ F, S v a ∈ F)
    (hSH : ∀ v (a z : ℓ²(X, ℂ)), (∀ x, z x = d x * a x + T a x) →
      ∀ x, S v z x = d x * S v a x + T (S v a) x) :
    ∃ lam : 𝒱 → ℂ, (∀ v, ‖lam v‖ = 1) ∧ (∀ v, S v (Ψ 0) = lam v • Ψ 0) ∧
      ∀ v, ∀ a ∈ Submodule.span ℂ (Set.range fun i : Fin m ↦ Ψ i.succ),
        S v a ∈ Submodule.span ℂ (Set.range fun i : Fin m ↦ Ψ i.succ) := by
  have h1 : ∀ v, S v (Ψ 0) = ⟪Ψ 0, S v (Ψ 0)⟫_ℂ • Ψ 0 := fun v ↦
    eq_smul_of_gap hT hΨF hΨ hE hγ hE0 (hEγ 0) (hSF v _ (hΨF 0)) fun x ↦ by
      have h2 := hSH v (Ψ 0) ((E 0 : ℂ) • Ψ 0) (fun x ↦ (hE 0 x).symm) x
      rw [map_smul] at h2
      exact h2.symm
  refine ⟨fun v ↦ ⟪Ψ 0, S v (Ψ 0)⟫_ℂ, fun v ↦ ?_, h1, fun v a ha ↦
    map_mem_span_of_gap hT hΨF hΨ hE hγ hE0 hEγ (hSF v) (hSH v) ha⟩
  have h2 := hSn v (Ψ 0)
  rwa [h1, norm_smul, hΨ.1 0, mul_one] at h2

/-- **A symmetry of the ground state and of the band**, from one of the space `F`. -/
theorem IsEnergySymmetry.exists_phase (hEγ : ∀ i, E i < γ)
    {S : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} (hS : IsEnergySymmetry d T F S) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ S (Ψ 0) = z • Ψ 0 ∧
      IsEnergySymmetry d T (Submodule.span ℂ (Set.range fun i : Fin m ↦ Ψ i.succ)) S := by
  obtain ⟨z, h1, h2, h3⟩ := exists_phase_of_gap hT hΨF hΨ hE hγ hE0 hEγ (𝒱 := Unit)
    (S := fun _ ↦ S) (fun _ w ↦ by
      have h4 := hS.inner w w
      rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h4
      have h5 : ‖S w‖ ^ 2 = ‖w‖ ^ 2 := by exact_mod_cast h4
      exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h5)
    (fun _ ↦ hS.mem) fun _ ↦ hS.energy
  exact ⟨z (), h1 (), h2 (), hS.inner, h3 (), hS.energy⟩

/-- **An antiunitary symmetry on the ground state and on the band**: it multiplies the ground state
by a phase and preserves the span of `Ψ_1, …, Ψ_m`. -/
theorem exists_phase_conj_of_gap (hEγ : ∀ i, E i < γ) {C : ℓ²(X, ℂ) →ₗ⋆[ℂ] ℓ²(X, ℂ)}
    (hC : ∀ a b, ⟪C a, C b⟫_ℂ = ⟪b, a⟫_ℂ) (hCF : ∀ a ∈ F, C a ∈ F)
    (hCH : ∀ a z : ℓ²(X, ℂ), (∀ x, z x = d x * a x + T a x) →
      ∀ x, C z x = d x * C a x + T (C a) x) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ C (Ψ 0) = z • Ψ 0 ∧
      ∀ a ∈ Submodule.span ℂ (Set.range fun i : Fin m ↦ Ψ i.succ),
        C a ∈ Submodule.span ℂ (Set.range fun i : Fin m ↦ Ψ i.succ) := by
  have key : ∀ i x, (d x : ℂ) * C (Ψ i) x + T (C (Ψ i)) x = E i * C (Ψ i) x := fun i x ↦ by
    have h2 := hCH (Ψ i) ((E i : ℂ) • Ψ i) (fun x ↦ (hE i x).symm) x
    rw [map_smulₛₗ, Complex.conj_ofReal] at h2
    exact h2.symm
  have h1 := eq_smul_of_gap hT hΨF hΨ hE hγ hE0 (hEγ 0) (hCF _ (hΨF 0)) (key 0)
  refine ⟨⟪Ψ 0, C (Ψ 0)⟫_ℂ, ?_, h1, fun a ha ↦ ?_⟩
  · have h2 := hC (Ψ 0) (Ψ 0)
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h2
    have h3 : ‖C (Ψ 0)‖ ^ 2 = ‖Ψ 0‖ ^ 2 := by exact_mod_cast h2
    have h4 := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h3
    rwa [h1, norm_smul, hΨ.1 0, mul_one] at h4
  · induction ha using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨i, rfl⟩ := ha
      obtain ⟨h3, h4⟩ := eq_sum_of_gap hT hΨF hΨ hE hγ (hEγ i.succ) (hCF _ (hΨF i.succ))
        (key i.succ)
      change C (Ψ i.succ) ∈ Submodule.span ℂ (Set.range fun i : Fin m ↦ Ψ i.succ)
      rw [h4, Fin.sum_univ_succ, h3 0 (hE0 _ (Fin.succ_ne_zero i)).symm, zero_smul, zero_add]
      exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _
        (Submodule.subset_span ⟨j, rfl⟩)
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add a a' _ _ h h' => rw [map_add]; exact Submodule.add_mem _ h h'
    | smul r a _ h => rw [map_smulₛₗ]; exact Submodule.smul_mem _ _ h

end Gap

private theorem exists_preimage_of_isometry_mem (W : Submodule ℂ ℓ²(X, ℂ))
    [FiniteDimensional ℂ W] : ∀ S : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ), (∀ a b, ⟪S a, S b⟫_ℂ = ⟪a, b⟫_ℂ) →
      (∀ a ∈ W, S a ∈ W) → ∀ b ∈ W, ∃ b' ∈ W, S b' = b := fun S hS hSW b hb ↦ by
  have hinj : Function.Injective (S : ℓ²(X, ℂ) →ₗ[ℂ] ℓ²(X, ℂ)) :=
    (injective_iff_map_eq_zero _).2 fun a ha ↦ by
      have h1 := hS a a
      change S a = 0 at ha
      rw [ha, inner_zero_left] at h1
      exact inner_self_eq_zero.1 h1.symm
  have h1 : W.map (S : ℓ²(X, ℂ) →ₗ[ℂ] ℓ²(X, ℂ)) = W := by
    refine Submodule.eq_of_le_of_finrank_eq ?_
      (Submodule.equivMapOfInjective _ hinj W).finrank_eq.symm
    rintro _ ⟨a, ha, rfl⟩
    exact hSW a ha
  rw [← h1] at hb
  obtain ⟨b', hb', h2⟩ := hb
  exact ⟨b', hb', h2⟩

/-- **A covariant basis of a band.** Let `W` be a subspace with an orthonormal basis `Φ_i` in which
`H = d + T` has the Hermitian matrix `t`, with `|t_{ij} - ε δ_{ij}| ≤ K e^{-κ ρ(i, j)}`. Let `S_v`
be isometries that preserve `W` and commute with `H`, and let `g_i` be vectors with
`S_v g_i = λ_v g_{π_v i}`, `|λ_v| = 1`, and `|⟨Φ_j, g_i⟩ - ζ δ_{ij}| ≤ η e^{-κ ρ(j, i)}`,
`N η ≤ |ζ| / 40`, where `N` bounds the sums of `e^{-κ ρ(i, ·) / 2}`. Then there are an orthonormal
basis `Φ'_i` of `W` and a Hermitian matrix `t'` with

* `H Φ'_j = ∑_i t'_{ij} Φ'_i` and `|t'_{ij} - ε δ_{ij}| ≤ 2 N K e^{-κ ρ(i, j) / 2}`;
* `S_v Φ'_i = λ_v Φ'_{π_v i}` and `t'_{π_v i, π_v j} = t'_{ij}`;
* `t'_{π i, π j} = t'_{ij}` also for every other isometry `S` with these properties;
* `t'` is real, if there is an antiunitary operator `C` with `C² = 1` that preserves `W`, commutes
  with `H` and maps all `g_i` to `z g_i` with one phase `z`.

For one choice of `V` and every approximation `B` to `t - ε` with error `M` in the original
decay estimate, `t' - t - (B V - V B)` is bounded by a constant times
`(η² K + η M) e^{-κ ρ(i,j) / 2}`. The constant depends only on `N` and `|ζ|`. -/
theorem exists_covariant_band_basis {ι 𝒱 : Type*} [Fintype ι] [DecidableEq ι] {ρ : ι → ι → ℝ}
    {κ N : ℝ} (hρ : ∀ i, ρ i i = 0) (hρ0 : ∀ i j, 0 ≤ ρ i j)
    (hρs : ∀ i j, ρ i j = ρ j i) (hρt : ∀ i j k, ρ i k ≤ ρ i j + ρ j k) (hκ : 0 ≤ κ) (hN0 : 0 ≤ N)
    (hN : ∀ i, ∑ j, Real.exp (-(κ / 2 * ρ i j)) ≤ N) {Φ g : ι → ℓ²(X, ℂ)} (hΦ : Orthonormal ℂ Φ)
    {t : Matrix ι ι ℂ} (ht : t.IsHermitian)
    (hHΦ : ∀ j x, (d x : ℂ) * Φ j x + T (Φ j) x = ∑ i, t i j * Φ i x) {ε : ℂ} {K : ℝ} (hK : 0 ≤ K)
    (htε : ∀ i j, ‖t i j - if i = j then ε else 0‖ ≤ K * Real.exp (-(κ * ρ i j)))
    {S : 𝒱 → ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} {π : 𝒱 → Equiv.Perm ι} {lam : 𝒱 → ℂ}
    (hS : ∀ v a b, ⟪S v a, S v b⟫_ℂ = ⟪a, b⟫_ℂ)
    (hSW : ∀ v, ∀ a ∈ Submodule.span ℂ (Set.range Φ), S v a ∈ Submodule.span ℂ (Set.range Φ))
    (hSH : ∀ v (a z : ℓ²(X, ℂ)), (∀ x, z x = d x * a x + T a x) →
      ∀ x, S v z x = d x * S v a x + T (S v a) x)
    (hlam : ∀ v, ‖lam v‖ = 1) (hSg : ∀ v i, S v (g i) = lam v • g (π v i)) {ζ : ℂ} {η : ℝ}
    (hζ : ζ ≠ 0) (hη : 0 ≤ η)
    (hg : ∀ i j, ‖⟪Φ j, g i⟫_ℂ - if j = i then ζ else 0‖ ≤ η * Real.exp (-(κ * ρ j i)))
    (hNη : N * η ≤ ‖ζ‖ / 40) :
    ∃ (Φ' : ι → ℓ²(X, ℂ)) (t' : Matrix ι ι ℂ), Orthonormal ℂ Φ' ∧
      Submodule.span ℂ (Set.range Φ') = Submodule.span ℂ (Set.range Φ) ∧ t'.IsHermitian ∧
      (∀ j x, (d x : ℂ) * Φ' j x + T (Φ' j) x = ∑ i, t' i j * Φ' i x) ∧
      (∀ i j, ‖t' i j - if i = j then ε else 0‖ ≤
        2 * (N * K) * Real.exp (-(κ / 2 * ρ i j))) ∧
      (∀ v i, S v (Φ' i) = lam v • Φ' (π v i)) ∧ (∀ v i j, t' (π v i) (π v j) = t' i j) ∧
      (∀ K' : ℝ, 0 ≤ K' →
        (∀ i j, ‖t i j - if i = j then ε else 0‖ ≤ K' * Real.exp (-(κ * ρ i j))) →
        ∀ i j, ‖t' i j - t i j‖ ≤
          14 * (N * (η / ‖ζ‖) * (N * K')) * Real.exp (-(κ / 2 * ρ i j))) ∧
      (∃ V : Matrix ι ι ℂ, ∀ (B : Matrix ι ι ℂ) (M : ℝ), 0 ≤ M →
        (∀ i j, ‖t i j - (if i = j then ε else 0) - B i j‖ ≤ M * Real.exp (-(κ * ρ i j))) →
        ∀ i j, ‖t' i j - t i j - (B * V - V * B) i j‖ ≤
          (6 * (N * (η / ‖ζ‖)) * (2 * (N * K) * (6 * (N * (η / ‖ζ‖)))) +
            2 * (N * M) * (6 * (N * (η / ‖ζ‖)))) * Real.exp (-(κ / 2 * ρ i j))) ∧
      (∀ (S : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) (π : Equiv.Perm ι) (z : ℂ),
        IsEnergySymmetry d T (Submodule.span ℂ (Set.range Φ)) S → ‖z‖ = 1 →
          (∀ i, S (g i) = z • g (π i)) →
            (∀ i, S (Φ' i) = z • Φ' (π i)) ∧ ∀ i j, t' (π i) (π j) = t' i j) ∧
      ∀ (C : ℓ²(X, ℂ) →ₗ⋆[ℂ] ℓ²(X, ℂ)) (z : ℂ), (∀ a b, ⟪C a, C b⟫_ℂ = ⟪b, a⟫_ℂ) →
        (∀ a, C (C a) = a) →
        (∀ a ∈ Submodule.span ℂ (Set.range Φ), C a ∈ Submodule.span ℂ (Set.range Φ)) →
        (∀ a y : ℓ²(X, ℂ), (∀ x, y x = d x * a x + T a x) →
          ∀ x, C y x = d x * C a x + T (C a) x) →
        ‖z‖ = 1 → (∀ i, C (g i) = z • g i) → ∀ i j, (t' i j).im = 0 := by
  set W := Submodule.span ℂ (Set.range Φ) with hW
  have hWf : FiniteDimensional ℂ W := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  have hζ0 : 0 < ‖ζ‖ := norm_pos_iff.2 hζ
  -- the projections of the vectors on the band
  let P : ℓ²(X, ℂ) → ℓ²(X, ℂ) := fun y ↦ ∑ j, ⟪Φ j, y⟫_ℂ • Φ j
  have hPW : ∀ y, P y ∈ W := fun y ↦
    Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have hPo : ∀ y, ∀ a ∈ W, ⟪a, y - P y⟫_ℂ = 0 := fun y a ha ↦ by
    have h1 : ∀ j, ⟪Φ j, y - P y⟫_ℂ = 0 := fun j ↦ by
      rw [inner_sub_right]
      simp only [P]
      rw [hΦ.inner_right_fintype, sub_self]
    induction ha using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨j, rfl⟩ := ha
      exact h1 j
    | zero => exact inner_zero_left _
    | add a a' _ _ h h' => rw [inner_add_left, h, h', add_zero]
    | smul z a _ h => rw [inner_smul_left, h, mul_zero]
  have hPu : ∀ y, ∀ a ∈ W, (∀ b ∈ W, ⟪b, y - a⟫_ℂ = 0) → P y = a := fun y a ha h ↦ by
    have h1 := hPo y (P y - a) (W.sub_mem (hPW y) ha)
    have h2 := h (P y - a) (W.sub_mem (hPW y) ha)
    have h3 : ⟪P y - a, P y - a⟫_ℂ = 0 := by
      have h4 : P y - a = (y - a) - (y - P y) := by abel
      nth_rewrite 2 [h4]
      rw [inner_sub_right, h2, h1, sub_zero]
    exact sub_eq_zero.1 (inner_self_eq_zero.1 h3)
  have hSP : ∀ S : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ), (∀ a b, ⟪S a, S b⟫_ℂ = ⟪a, b⟫_ℂ) →
      (∀ a ∈ W, S a ∈ W) → ∀ y, S (P y) = P (S y) := fun S hS hSW y ↦ by
    refine (hPu _ _ (hSW _ (hPW y)) fun b hb ↦ ?_).symm
    obtain ⟨b', hb', rfl⟩ := exists_preimage_of_isometry_mem W S hS hSW b hb
    rw [← map_sub, hS]
    exact hPo y b' hb'
  let A : Matrix ι ι ℂ := Matrix.of fun j i ↦ ζ⁻¹ * ⟪Φ j, g i⟫_ℂ
  have hf : ∀ i, ζ⁻¹ • P (g i) = ∑ j, A j i • Φ j := fun i ↦ by
    simp only [P, A, Finset.smul_sum, smul_smul, Matrix.of_apply]
  have hA : ∀ j i, ‖A j i - if j = i then 1 else 0‖ ≤
      η / ‖ζ‖ * Real.exp (-(κ * ρ j i)) := fun j i ↦ by
    have h1 : A j i - (if j = i then 1 else 0) = ζ⁻¹ * (⟪Φ j, g i⟫_ℂ - if j = i then ζ else 0) := by
      change ζ⁻¹ * ⟪Φ j, g i⟫_ℂ - _ = _
      split_ifs
      · rw [mul_sub, inv_mul_cancel₀ hζ]
      · rw [sub_zero, sub_zero]
    rw [h1, norm_mul, norm_inv, div_eq_inv_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hg i j) (inv_nonneg.2 (norm_nonneg _))
  obtain ⟨V, hV, hVS, hVt, hVC⟩ := exists_covariant_frame hρ hρ0 hρs hρt hκ hN0 hN hΦ
    (f := fun i ↦ ζ⁻¹ • P (g i)) hf (by positivity : 0 ≤ η / ‖ζ‖) hA (by
      rw [mul_div_assoc', div_le_iff₀ hζ0]
      linarith)
  have hV1 : V.conjTranspose * V = 1 := Matrix.mem_unitaryGroup_iff'.1 hV
  have hV2 : V * V.conjTranspose = 1 := Matrix.mem_unitaryGroup_iff.1 hV
  let Φ' : ι → ℓ²(X, ℂ) := fun j ↦ ∑ i, V i j • Φ i
  have hΦ' : Orthonormal ℂ Φ' := orthonormal_iff_ite.2 fun i j ↦ by
    have h1 := congrFun (congrFun hV1 i) j
    rw [Matrix.mul_apply, Matrix.one_apply] at h1
    rw [← h1]
    change ⟪∑ k, V k i • Φ k, ∑ k, V k j • Φ k⟫_ℂ = _
    rw [sum_inner]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [inner_smul_left, hΦ.inner_right_fintype]
    rfl
  have hΦ'W : ∀ j, Φ' j ∈ W := fun j ↦
    Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  set t' := V.conjTranspose * t * V with ht'
  have hHΦ' : ∀ j x, (d x : ℂ) * Φ' j x + T (Φ' j) x = ∑ i, t' i j * Φ' i x := fun j x ↦ by
    have h1 : T (Φ' j) x = ∑ i, V i j * T (Φ i) x := by
      simp only [Φ', map_sum, map_smul, lp.coeFn_sum, Finset.sum_apply]
      rfl
    have h2 : ∀ j, Φ' j x = ∑ i, V i j * Φ i x := fun j ↦ by
      simp only [Φ', lp.coeFn_sum, Finset.sum_apply]
      rfl
    have h3 : V * t' = t * V := by
      rw [ht', ← mul_assoc, ← mul_assoc, hV2, one_mul]
    calc _ = ∑ i, V i j * (d x * Φ i x + T (Φ i) x) := by
          rw [h1, h2, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ = ∑ k, (t * V) k j * Φ k x := by
          simp only [hHΦ, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
      _ = _ := by
          rw [← h3]
          simp only [h2, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  have hcov : ∀ (S : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) (π : Equiv.Perm ι) (z : ℂ),
      (∀ a b, ⟪S a, S b⟫_ℂ = ⟪a, b⟫_ℂ) → (∀ a ∈ W, S a ∈ W) → ‖z‖ = 1 →
      (∀ i, S (g i) = z • g (π i)) → ∀ i, S (Φ' i) = z • Φ' (π i) := fun S π z hS hSW hz hSg i ↦
    hVS (S : ℓ²(X, ℂ) →ₗ[ℂ] ℓ²(X, ℂ)) π z hS hz (fun j ↦ by
      change S (ζ⁻¹ • P (g j)) = _
      have h1 : P (z • g (π j)) = z • P (g (π j)) := by
        simp only [P, inner_smul_right, mul_smul, Finset.smul_sum]
      rw [map_smul, hSP S hS hSW, hSg, h1, smul_comm]) i
  -- the matrix elements
  have hel : ∀ i j, ⟪Φ' i, ∑ k, t' k j • Φ' k⟫_ℂ = t' i j := fun i j ↦ hΦ'.inner_right_fintype _ _
  have hHv : ∀ j x, (∑ k, t' k j • Φ' k) x = d x * Φ' j x + T (Φ' j) x := fun j x ↦ by
    rw [hHΦ', lp.coeFn_sum, Finset.sum_apply]
    rfl
  have hinv : ∀ (S : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) (π : Equiv.Perm ι) (z : ℂ),
      (∀ a b, ⟪S a, S b⟫_ℂ = ⟪a, b⟫_ℂ) → (∀ a ∈ W, S a ∈ W) →
      (∀ a z : ℓ²(X, ℂ), (∀ x, z x = d x * a x + T a x) → ∀ x, S z x = d x * S a x + T (S a) x) →
      ‖z‖ = 1 → (∀ i, S (g i) = z • g (π i)) → ∀ i j, t' (π i) (π j) = t' i j := by
    intro S π z hS hSW hSH hz hSg i j
    have h1 : S (∑ k, t' k j • Φ' k) = z • ∑ k, t' k (π j) • Φ' k :=
      lp.ext (funext fun x ↦ by
        rw [hSH _ _ (hHv j) x, hcov S π z hS hSW hz hSg, map_smul]
        change (d x : ℂ) * (z * Φ' (π j) x) + z * T (Φ' (π j)) x =
          z * (∑ k, t' k (π j) • Φ' k) x
        rw [hHv]
        ring)
    have h2 := hS (Φ' i) (∑ k, t' k j • Φ' k)
    rw [hel, h1, hcov S π z hS hSW hz hSg, inner_smul_left, inner_smul_right, hel, ← mul_assoc,
      Complex.conj_mul', hz] at h2
    simpa using h2
  refine ⟨Φ', t', hΦ', ?_, ?_, hHΦ', fun i j ↦ (hVt t ε K hK htε i j).1,
    fun v ↦ hcov (S v) (π v) (lam v) (hS v) (hSW v) (hlam v) (hSg v),
    fun v ↦ hinv (S v) (π v) (lam v) (hS v) (hSW v) (hSH v) (hlam v) (hSg v),
    fun K' hK' h i j ↦ (hVt t ε K' hK' h i j).2.1,
    ⟨V, fun B M hM h i j ↦ (hVt t ε K hK htε i j).2.2 B M hM h⟩,
    fun S π z hS hz hSg ↦ ⟨hcov S π z hS.inner hS.mem hz hSg,
      hinv S π z hS.inner hS.mem hS.energy hz hSg⟩, fun C z hC hCC hCW hCH hz hCg ↦ ?_⟩
  · refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 ?_) ?_
    · rintro _ ⟨j, rfl⟩
      exact hΦ'W j
    · rw [finrank_span_eq_card hΦ'.linearIndependent, finrank_span_eq_card hΦ.linearIndependent]
  · rw [ht', Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, ht.eq, mul_assoc]
  · -- the antiunitary operator commutes with the projection
    have hCP : ∀ y, C (P y) = P (C y) := fun y ↦ by
      refine (hPu _ _ (hCW _ (hPW y)) fun b hb ↦ ?_).symm
      rw [← map_sub, ← hCC b, hC, ← inner_conj_symm, hPo y _ (hCW b hb), map_zero]
    have hw : ‖starRingEnd ℂ ζ⁻¹ * ζ * z‖ = 1 := by
      rw [norm_mul, norm_mul, hz, RCLike.norm_conj, norm_inv, inv_mul_cancel₀ hζ0.ne', one_mul]
    have hCf : ∀ j, C (ζ⁻¹ • P (g j)) = (starRingEnd ℂ ζ⁻¹ * ζ * z) • ζ⁻¹ • P (g j) := fun j ↦ by
      have h1 : P (z • g j) = z • P (g j) := by
        simp only [P, inner_smul_right, mul_smul, Finset.smul_sum]
      rw [map_smulₛₗ, hCP, hCg, h1, smul_smul, smul_smul]
      congr 1
      field_simp
    have hCΦ : ∀ j, C (Φ' j) = (starRingEnd ℂ ζ⁻¹ * ζ * z) • Φ' j := hVC C _ hC hw hCf
    intro i j
    have h1 : C (∑ k, t' k j • Φ' k) = (starRingEnd ℂ ζ⁻¹ * ζ * z) • ∑ k, t' k j • Φ' k :=
      lp.ext (funext fun x ↦ by
        rw [hCH _ _ (hHv j) x, hCΦ, map_smul]
        change (d x : ℂ) * (_ * Φ' j x) + _ * T (Φ' j) x = _ * (∑ k, t' k j • Φ' k) x
        rw [hHv]
        ring)
    have h2 := hC (Φ' i) (∑ k, t' k j • Φ' k)
    rw [h1, hCΦ, inner_smul_left, inner_smul_right, hel, ← mul_assoc, Complex.conj_mul', hw,
      ← inner_conj_symm, hel] at h2
    exact Complex.conj_eq_iff_im.1 (by simpa using h2.symm)

/-- **Plane waves.** Let `t` be the matrix of `H = d + T` in the vectors `Φ_{x, q}`, where `x` is in
a finite commutative group and `t` is invariant under its translations. For a character `χ` the
vectors `W_q = ∑_x χ(x) Φ_{x, q}` satisfy `H W_{q'} = ∑_q τ_{q q'} W_q` with
`τ_{q q'} = ∑_z χ(-z) t_{(z, q), (0, q')}`: the Hamiltonian at the momentum `χ` is a matrix with the
indices `q`. -/
theorem energy_planeWave {A Q : Type*} [AddCommGroup A] [Fintype A] [Fintype Q]
    {Φ : A × Q → ℓ²(X, ℂ)} {t : Matrix (A × Q) (A × Q) ℂ}
    (hHΦ : ∀ j x, (d x : ℂ) * Φ j x + T (Φ j) x = ∑ i, t i j * Φ i x)
    (ht : ∀ v x q y q', t (x + v, q) (y + v, q') = t (x, q) (y, q')) (χ : AddChar A ℂ) (q' : Q)
    (x : X) :
    (d x : ℂ) * (∑ y, χ y • Φ (y, q')) x + T (∑ y, χ y • Φ (y, q')) x =
      ∑ q, (∑ z, χ (-z) * t (z, q) (0, q')) * (∑ y, χ y • Φ (y, q)) x := by
  have h1 : ∀ q, (∑ y, χ y • Φ (y, q)) x = ∑ y, χ y * Φ (y, q) x := fun q ↦ by
    rw [lp.coeFn_sum, Finset.sum_apply]
    rfl
  have h2 : T (∑ y, χ y • Φ (y, q')) x = ∑ y, χ y * T (Φ (y, q')) x := by
    rw [map_sum, lp.coeFn_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [map_smul]
    rfl
  have h3 : ∀ y q (w : A), χ y * t (w, q) (y, q') =
      χ w * (χ (-(w - y)) * t (w - y, q) (0, q')) := fun y q w ↦ by
    have h4 := ht y (w - y) q 0 q'
    rw [sub_add_cancel, zero_add] at h4
    rw [h4, ← mul_assoc, ← AddChar.map_add_eq_mul]
    congr 2
    abel
  calc _ = ∑ y, χ y * (d x * Φ (y, q') x + T (Φ (y, q')) x) := by
        rw [h1, h2, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun y _ ↦ by ring
    _ = ∑ y, ∑ w, ∑ q, χ w * (χ (-(w - y)) * t (w - y, q) (0, q')) * Φ (w, q) x := by
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [hHΦ, Fintype.sum_prod_type, Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [← h3]
        ring
    _ = ∑ q, ∑ w, (∑ y, χ (-(w - y)) * t (w - y, q) (0, q')) * (χ w * Φ (w, q) x) := by
        rw [Finset.sum_comm]
        refine (Finset.sum_congr rfl fun w _ ↦ Finset.sum_comm).trans (Finset.sum_comm.trans ?_)
        refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun y _ ↦ by ring
    _ = _ := by
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [h1, Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        congr 1
        exact Equiv.sum_comp (Equiv.subLeft w) fun z ↦ χ (-z) * t (z, q) (0, q')

end LGT

end
