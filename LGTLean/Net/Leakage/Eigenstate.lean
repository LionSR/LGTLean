/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The tail of an isolated eigenstate in a quantum number

Let `H` be a linear operator defined on a subspace `D` of a Hilbert space, for instance an
unbounded self-adjoint operator, and `F 0 ≤ F 1 ≤ …` closed subspaces with projections `P_n`, the
vectors of quantum number at most `n`. Suppose that `H` is block tridiagonal: it changes the
quantum number by at most one, and its block between the quantum numbers `n` and `n + 1` has norm at
most `c n` (`ManyBody.Leakage.IsTridiagonal`). The diagonal blocks are arbitrary and may be
unbounded; this is the common structure `eq:conditions_ham_general` of arXiv:2110.06942
(`main_quantum.tex`, lines 600–610) with the part `H_R` included in the diagonal
(`ManyBody.Leakage.isTridiagonal_of_split`).

*The theorem* (`ManyBody.Leakage.IsTridiagonal.norm_sub_starProjection_le`). Let `𝓔` be a closed
subspace of eigenvectors of `H` for `ε` and let `‖(H - ε) v‖ ≥ δ ‖v‖` for the vectors `v ∈ D`
orthogonal to `𝓔`; for a self-adjoint `H` this says that the rest of the spectrum has distance at
least `δ` from `ε`. If every
vector of `𝓔` has at most the fraction `η < 1` of its norm outside `F K`, then for `2 a < 1 - η`
every unit vector `Ψ ∈ 𝓔` has a part of norm at most

`(1 - η - 2a)⁻¹ ∏_{i=0}^{m} (1 + a δ / c (K + i))⁻¹`

outside `F (K + m)`. For `c n = χ` the tail is exponential with decay length `O(χ / δ)`.

*Comparison with the source.* The tail bound of arXiv:2110.06942 (section `sec:tail`, lines
1693–1705)
assumes that the eigenvalue is simple and that the quantum number has a finite mean `λ̄`, and
obtains a cutoff with `Λ^{1-r} = (2 λ̄)^{1-r} + O(χ δ⁻¹ log²(1/ε) + log(1/ε))` from a Gaussian
filter of the time evolution. Here the eigenvalue may be degenerate, the mean is used only to find
`K` (`ManyBody.Leakage.norm_sub_starProjection_sq_le_of_mean`), all constants are explicit, and
`log²(1/ε)` is replaced by `log(1/ε)`
(`ManyBody.Leakage.IsTridiagonal.norm_sub_starProjection_le_exp`,
`ManyBody.Leakage.IsTridiagonal.norm_sub_starProjection_le_of_mean`). The proof is direct: the
eigenstate is multiplied by a weight that increases with the quantum number, constant beyond the
cutoff; the commutator of `H` with the weight is small compared with `δ`, and the gap bounds the
weighted vector. No time evolution enters.

This file mentions no gauge theory and belongs in QICLean.
-/

open scoped InnerProductSpace
open Finset

noncomputable section

namespace ManyBody

namespace Leakage

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (F : ℕ → Submodule ℂ E) [∀ n, (F n).HasOrthogonalProjection]

/-- The component of `x` of quantum number exactly `n`: in `F n` and orthogonal to
`F (n - 1)`. -/
def shell : ℕ → E → E
  | 0, x => (F 0).starProjection x
  | n + 1, x => (F (n + 1)).starProjection x - (F n).starProjection x

variable {F}

theorem starProjection_apply_of_le (hmono : Monotone F) {m n : ℕ} (h : m ≤ n) (x : E) :
    (F m).starProjection ((F n).starProjection x) = (F m).starProjection x := by
  have := congr_arg (fun T ↦ T x)
    (Submodule.starProjection_comp_starProjection_of_le (hmono h))
  exact this

theorem starProjection_apply_of_le' (hmono : Monotone F) {m n : ℕ} (h : m ≤ n) (x : E) :
    (F n).starProjection ((F m).starProjection x) = (F m).starProjection x :=
  Submodule.starProjection_eq_self_iff.2 (hmono h ((F m).starProjection_apply_mem x))

/-- The component of quantum number `n` of the part outside `F j`. -/
theorem shell_sub_starProjection (hmono : Monotone F) (n j : ℕ) (x : E) :
    shell F n (x - (F j).starProjection x) = if j < n then shell F n x else 0 := by
  cases n with
  | zero =>
    rw [ite_eq_right (Nat.not_lt_zero j), shell, map_sub,
      starProjection_apply_of_le hmono (Nat.zero_le j), sub_self]
  | succ n =>
    simp only [shell, map_sub]
    split_ifs with h
    · rw [starProjection_apply_of_le' hmono h.le,
        starProjection_apply_of_le' hmono (Nat.lt_succ_iff.1 h)]
      abel
    · have h' : n + 1 ≤ j := not_lt.1 h
      rw [starProjection_apply_of_le hmono h', starProjection_apply_of_le hmono (by omega)]
      abel

omit [∀ n, (F n).HasOrthogonalProjection] in
theorem norm_add_sq_of_inner_eq_zero {u v : E} (h : ⟪u, v⟫_ℂ = 0) :
    ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
  have := norm_add_sq (𝕜 := ℂ) u v
  rwa [h, map_zero, mul_zero, add_zero] at this

/-- The components of the different quantum numbers up to `n` exhaust the norm in `F n`. -/
theorem sum_norm_shell_sq (hmono : Monotone F) (x : E) (n : ℕ) :
    ∑ j ∈ range (n + 1), ‖shell F j x‖ ^ 2 = ‖(F n).starProjection x‖ ^ 2 := by
  induction n with
  | zero => simp [shell]
  | succ n ih =>
    rw [sum_range_succ, ih, shell]
    have h : ⟪(F n).starProjection x, (F (n + 1)).starProjection x - (F n).starProjection x⟫_ℂ =
        0 := by
      rw [← starProjection_apply_of_le hmono n.le_succ x]
      exact (F n).sub_starProjection_mem_orthogonal _ _ ((F n).starProjection_apply_mem _)
    rw [← norm_add_sq_of_inner_eq_zero h, add_sub_cancel]

omit [∀ n, (F n).HasOrthogonalProjection] in
theorem norm_le_of_norm_inner_self_le {z : E} {C : ℝ} (hC : 0 ≤ C)
    (h : ‖⟪z, z⟫_ℂ‖ ≤ C * ‖z‖) : ‖z‖ ≤ C := by
  rw [inner_self_eq_norm_sq_to_K] at h
  rcases (norm_nonneg z).eq_or_lt with h0 | h0
  · rwa [← h0]
  · refine le_of_mul_le_mul_right (le_trans (le_of_eq ?_) h) h0
    simp [pow_two]

theorem sum_norm_shell_sq_le (hmono : Monotone F) (x : E) (s : Finset ℕ) :
    ∑ j ∈ s, ‖shell F j x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  refine (sum_le_sum_of_subset_of_nonneg (t := range (s.sup id + 1)) (fun j hj ↦ ?_)
    fun _ _ _ ↦ sq_nonneg _).trans ?_
  · exact mem_range.2 (Nat.lt_succ_iff.2 (le_sup (f := id) hj))
  · rw [sum_norm_shell_sq hmono]
    gcongr
    exact (F _).norm_starProjection_apply_le _

omit [∀ n, (F n).HasOrthogonalProjection] in
/-- Pythagoras for vectors `u i ∈ F (n i)` orthogonal to all earlier ones. -/
theorem norm_sum_range_sq {u : ℕ → E} (h : ∀ i j, i < j → ⟪u i, u j⟫_ℂ = 0) (N : ℕ) :
    ‖∑ i ∈ range N, u i‖ ^ 2 = ∑ i ∈ range N, ‖u i‖ ^ 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, sum_range_succ, norm_add_sq_of_inner_eq_zero, ih]
    rw [sum_inner]
    exact sum_eq_zero fun i hi ↦ h i N (mem_range.1 hi)

/-- **Markov's inequality for a quantum number.** If the mean `∑_n n ‖Ψ_n‖²` is at most `μ` and the
filtration is exhaustive, the part of `Ψ` outside `F K` has squared norm at most `μ / (K + 1)`. -/
theorem norm_sub_starProjection_sq_le_of_mean [CompleteSpace E] (hmono : Monotone F)
    (hdense : (⨆ n, F n).topologicalClosure = ⊤) {x : E} {μ : ℝ}
    (hμ : ∀ N, ∑ n ∈ range N, (n : ℝ) * ‖shell F n x‖ ^ 2 ≤ μ) (K : ℕ) :
    ‖x - (F K).starProjection x‖ ^ 2 ≤ μ / (K + 1) := by
  rw [le_div_iff₀ (by positivity)]
  have hlim : Filter.Tendsto (fun n ↦ (F n).starProjection x) Filter.atTop (nhds x) :=
    Submodule.starProjection_tendsto_self F hmono x hdense.ge
  have h1 : Filter.Tendsto (fun n ↦ ‖(F n).starProjection x - (F K).starProjection x‖ ^ 2 *
      ((K : ℝ) + 1)) Filter.atTop (nhds (‖x - (F K).starProjection x‖ ^ 2 * ((K : ℝ) + 1))) :=
    ((hlim.sub_const _).norm.pow 2).mul_const _
  refine le_of_tendsto h1 (Filter.eventually_atTop.2 ⟨K, fun n hn ↦ ?_⟩)
  have h2 : ‖(F n).starProjection x - (F K).starProjection x‖ ^ 2 =
      ∑ j ∈ Ico (K + 1) (n + 1), ‖shell F j x‖ ^ 2 := by
    have h : ⟪(F K).starProjection x, (F n).starProjection x - (F K).starProjection x⟫_ℂ = 0 := by
      rw [← starProjection_apply_of_le hmono hn x]
      exact (F K).sub_starProjection_mem_orthogonal _ _ ((F K).starProjection_apply_mem _)
    have h3 := norm_add_sq_of_inner_eq_zero h
    rw [add_sub_cancel, ← sum_norm_shell_sq hmono, ← sum_norm_shell_sq hmono,
      ← sum_range_add_sum_Ico _ (show K + 1 ≤ n + 1 by omega)] at h3
    linarith
  rw [h2, sum_mul]
  refine le_trans ?_ (hμ (n + 1))
  rw [← sum_range_add_sum_Ico _ (show K + 1 ≤ n + 1 by omega)]
  refine le_add_of_nonneg_of_le (sum_nonneg fun _ _ ↦ by positivity) (sum_le_sum fun j hj ↦ ?_)
  have : (K : ℝ) + 1 ≤ j := by exact_mod_cast (mem_Ico.1 hj).1
  rw [mul_comm]
  gcongr

/-! ### Block tridiagonal operators -/

/-- The operator `H`, defined on the subspace `D`, is **block tridiagonal** with respect to the
quantum number of the filtration `F`, with blocks between `n` and `n + 1` of norm at most `c n`. The
projections of the filtration preserve the domain. Nothing is assumed about the diagonal
blocks. -/
structure IsTridiagonal (F : ℕ → Submodule ℂ E) [∀ n, (F n).HasOrthogonalProjection]
    (c : ℕ → ℝ) {D : Submodule ℂ E} (H : D →ₗ[ℂ] E) : Prop where
  /-- The projections preserve the domain. -/
  proj_mem : ∀ n, ∀ x ∈ D, (F n).starProjection x ∈ D
  /-- `H` raises the quantum number by at most one. -/
  up_mem : ∀ n (x : D), H ⟨_, proj_mem n x x.property⟩ ∈ F (n + 1)
  /-- The block from `n` to `n + 1`. -/
  up_le : ∀ n (x : D), ‖H ⟨_, proj_mem n x x.property⟩ -
    (F n).starProjection (H ⟨_, proj_mem n x x.property⟩)‖ ≤ c n * ‖shell F n x‖
  /-- `H` lowers the quantum number by at most one. -/
  down_mem : ∀ n (x : D),
    (F (n + 1)).starProjection (H x - H ⟨_, proj_mem (n + 1) x x.property⟩) ∈ (F n)ᗮ
  /-- The block from `n + 1` to `n`. -/
  down_le : ∀ n (x : D), ‖(F n).starProjection (H x - H ⟨_, proj_mem n x x.property⟩)‖ ≤
    c n * ‖shell F (n + 1) x‖

/-- **The structure of the source.** Let `H = H_R + W` on the domain `D`, where `H_R` commutes with
the projections of the filtration and `W` is bounded and symmetric, maps `F n` into `F (n + 1)` and
has norm at most `c n` on `F n`. Then `H` is block tridiagonal. -/
theorem isTridiagonal_of_split (hmono : Monotone F) {c : ℕ → ℝ} {D : Submodule ℂ E}
    {H HR : D →ₗ[ℂ] E} {W : E →L[ℂ] E} (hH : ∀ x, H x = HR x + W x)
    (hD : ∀ n, ∀ x ∈ D, (F n).starProjection x ∈ D)
    (hHR : ∀ n (x : D), HR ⟨_, hD n x x.property⟩ = (F n).starProjection (HR x))
    (hW : (W : E →ₗ[ℂ] E).IsSymmetric) (hc : ∀ n, 0 ≤ c n)
    (hWF : ∀ n, ∀ x ∈ F n, W x ∈ F (n + 1)) (hWc : ∀ n, ∀ x ∈ F n, ‖W x‖ ≤ c n * ‖x‖) :
    IsTridiagonal F c H := by
  -- the parts of `W` above and below the diagonal
  have hout : ∀ (K : Submodule ℂ E) [K.HasOrthogonalProjection] (z : E),
      ‖z - K.starProjection z‖ ≤ ‖z‖ := fun K _ z ↦ by
    have h := Kᗮ.norm_starProjection_apply_le z
    rwa [Submodule.starProjection_orthogonal_val] at h
  have hshell : ∀ n x, shell F n x ∈ F n := fun n x ↦ by
    cases n with
    | zero => exact (F 0).starProjection_apply_mem x
    | succ n =>
      exact (F _).sub_mem ((F _).starProjection_apply_mem x)
        (hmono n.le_succ ((F _).starProjection_apply_mem x))
  have hup : ∀ n x,
      W ((F n).starProjection x) - (F n).starProjection (W ((F n).starProjection x)) =
      W (shell F n x) - (F n).starProjection (W (shell F n x)) := fun n x ↦ by
    cases n with
    | zero => rfl
    | succ n =>
      have h1 : (F (n + 1)).starProjection (W ((F n).starProjection x)) =
          W ((F n).starProjection x) :=
        Submodule.starProjection_eq_self_iff.2 (hWF n _ ((F n).starProjection_apply_mem x))
      simp only [shell, map_sub, h1]
      abel
  have hcomp : ∀ n (x : D), H x - H ⟨_, hD n x x.property⟩ =
      (HR x - (F n).starProjection (HR x)) + W (x - (F n).starProjection (x : E)) := fun n x ↦ by
    rw [hH, hH, hHR, map_sub]; abel
  have hPR : ∀ n (x : D), (F n).starProjection (H x - H ⟨_, hD n x x.property⟩) =
      (F n).starProjection (W (x - (F n).starProjection (x : E))) := fun n x ↦ by
    rw [hcomp, map_add, map_sub, starProjection_apply_of_le hmono le_rfl, sub_self, zero_add]
  refine ⟨hD, fun n x ↦ ?_, fun n x ↦ ?_, fun n x ↦ ?_, fun n x ↦ ?_⟩
  · rw [hH, hHR]
    exact (F _).add_mem (hmono n.le_succ ((F n).starProjection_apply_mem _))
      (hWF n _ ((F n).starProjection_apply_mem _))
  · rw [hH, hHR, map_add, starProjection_apply_of_le hmono le_rfl, add_sub_add_left_eq_sub]
    change ‖W ((F n).starProjection (x : E)) -
      (F n).starProjection (W ((F n).starProjection (x : E)))‖ ≤ _
    rw [hup]
    exact (hout _ _).trans (hWc n _ (hshell n x))
  · rw [hPR]
    intro y hy
    rw [← (F (n + 1)).inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.2 (hmono n.le_succ hy)]
    have h1 : ⟪y, W (x - (F (n + 1)).starProjection (x : E))⟫_ℂ =
        ⟪W y, x - (F (n + 1)).starProjection (x : E)⟫_ℂ := (hW _ _).symm
    rw [h1]
    exact (F (n + 1)).sub_starProjection_mem_orthogonal _ _ (hWF n y hy)
  · rw [hPR]
    -- pair with a vector of `F n`
    set z := (F n).starProjection (W (x - (F n).starProjection (x : E))) with hz
    have hzF : z ∈ F n := (F n).starProjection_apply_mem _
    have h1 : ⟪z, z⟫_ℂ = ⟪W z, shell F (n + 1) (x : E)⟫_ℂ := by
      have e1 : ⟪z, z⟫_ℂ = ⟪z, W (x - (F n).starProjection (x : E))⟫_ℂ := by
        conv_lhs => rw [hz, ← hz, ← (F n).inner_starProjection_left_eq_right,
          Submodule.starProjection_eq_self_iff.2 hzF]
      have e2 : ⟪z, W (x - (F n).starProjection (x : E))⟫_ℂ =
          ⟪W z, x - (F n).starProjection (x : E)⟫_ℂ := (hW _ _).symm
      have e3 : ⟪W z, (x : E) - (F (n + 1)).starProjection (x : E)⟫_ℂ = 0 :=
        (F (n + 1)).sub_starProjection_mem_orthogonal _ _ (hWF n z hzF)
      rw [e1, e2, shell, ← sub_add_sub_cancel (x : E) ((F (n + 1)).starProjection (x : E)),
        inner_add_right, e3, zero_add]
    refine norm_le_of_norm_inner_self_le (mul_nonneg (hc n) (norm_nonneg _)) ?_
    rw [h1]
    refine (norm_inner_le_norm _ _).trans ?_
    calc _ ≤ (c n * ‖z‖) * ‖shell F (n + 1) (x : E)‖ := by gcongr; exact hWc n z hzF
      _ = _ := by ring

/-! ### The tail bound -/

namespace IsTridiagonal

variable {c : ℕ → ℝ} {D : Submodule ℂ E} {H : D →ₗ[ℂ] E}

/-- The commutator of `H` with the projection onto `F j`, split into its two blocks. -/
theorem starProjection_apply_sub (h : IsTridiagonal F c H) (j : ℕ) (x : D) :
    (F j).starProjection (H x) - H ⟨_, h.proj_mem j x x.property⟩ =
      (F j).starProjection (H x - H ⟨_, h.proj_mem j x x.property⟩) -
        (H ⟨_, h.proj_mem j x x.property⟩ -
          (F j).starProjection (H ⟨_, h.proj_mem j x x.property⟩)) := by
  rw [map_sub]; abel

/-- **Exponential tail of isolated eigenstates.** Let `H` be block tridiagonal with off-diagonal
blocks of norm at most `c n > 0`, let `𝓔` be a closed subspace of eigenvectors for `ε`, and let
`δ ‖v‖ ≤ ‖(H - ε) v‖` for the `v` in the domain orthogonal to `𝓔`. If the vectors `z ∈ 𝓔` satisfy
`‖z - P_K z‖ ≤ η ‖z‖`, then for every `a > 0` with `η + 2 a < 1` and every `Ψ ∈ 𝓔`
`‖Ψ - P_{K+m} Ψ‖ ≤ ‖Ψ‖ (1 - η - 2a)⁻¹ ∏_{i ≤ m} (1 + a δ / c (K + i))⁻¹`. -/
theorem norm_sub_starProjection_le (h : IsTridiagonal F c H) (hmono : Monotone F)
    (hc : ∀ n, 0 < c n) {𝓔 : Submodule ℂ E} [𝓔.HasOrthogonalProjection] {ε : ℂ} {δ : ℝ}
    (hδ : 0 < δ) (h𝓔D : 𝓔 ≤ D) (h𝓔 : ∀ z (hz : z ∈ 𝓔), H ⟨z, h𝓔D hz⟩ = ε • z)
    (hgap : ∀ v : D, (v : E) ∈ 𝓔ᗮ → δ * ‖(v : E)‖ ≤ ‖H v - ε • (v : E)‖) {K : ℕ} {η : ℝ}
    (hη : ∀ z ∈ 𝓔, ‖z - (F K).starProjection z‖ ≤ η * ‖z‖) {a : ℝ} (ha : 0 < a)
    (haη : η + 2 * a < 1) {Ψ : E} (hΨ : Ψ ∈ 𝓔) (m : ℕ) :
    ‖Ψ - (F (K + m)).starProjection Ψ‖ ≤
      ‖Ψ‖ * (1 - η - 2 * a)⁻¹ * ∏ i ∈ range (m + 1), (1 + a * δ / c (K + i))⁻¹ := by
  -- the weights
  let w : ℕ → ℝ := fun n ↦ ∏ i ∈ range n, (1 + a * δ / c (K + i))
  have hρ : ∀ i, 1 ≤ 1 + a * δ / c (K + i) := fun i ↦ by
    have := hc (K + i); have : 0 ≤ a * δ / c (K + i) := by positivity
    linarith
  have hw0 : ∀ n, 0 < w n := fun n ↦ prod_pos fun i _ ↦ zero_lt_one.trans_le (hρ i)
  have hwsucc : ∀ n, w (n + 1) = w n * (1 + a * δ / c (K + n)) := fun n ↦ prod_range_succ _ _
  have hwle : ∀ n, w n ≤ w (n + 1) := fun n ↦ by
    rw [hwsucc]; exact le_mul_of_one_le_right (hw0 n).le (hρ n)
  set g : ℕ → ℝ := fun n ↦ w (n + 1) - w n with hg
  have hg0 : ∀ n, 0 ≤ g n := fun n ↦ sub_nonneg.2 (hwle n)
  have hgc : ∀ n, g n * c (K + n) = a * δ * w n := fun n ↦ by
    have := (hc (K + n)).ne'
    simp only [hg, hwsucc]
    field_simp
    ring
  -- the weighted eigenvector
  have hΨD : Ψ ∈ D := h𝓔D hΨ
  let Q : ℕ → D := fun i ↦ ⟨Ψ, hΨD⟩ - ⟨_, h.proj_mem (K + i) Ψ hΨD⟩
  have hQ : ∀ i, (Q i : E) = Ψ - (F (K + i)).starProjection Ψ := fun _ ↦ rfl
  let y : D := ⟨Ψ, hΨD⟩ + ∑ i ∈ range (m + 1), (g i : ℂ) • Q i
  have hy : (y : E) = Ψ + ∑ i ∈ range (m + 1), (g i : ℂ) • (Ψ - (F (K + i)).starProjection Ψ) := by
    simp [y, hQ]
  have hsumg : ∀ n, (1 : ℂ) + ∑ i ∈ range n, (g i : ℂ) = w n := fun n ↦ by
    have : ∑ i ∈ range n, g i = w n - w 0 := sum_range_sub w n
    rw [← Complex.ofReal_sum, this]
    simp [w]
  -- its components
  have hshell : ∀ n ≤ m + 1, shell F (K + n) (y : E) = (w n : ℂ) • shell F (K + n) Ψ := by
    intro n hn
    have hadd : ∀ l (u v : E), shell F l (u + v) = shell F l u + shell F l v := fun l u v ↦ by
      cases l <;> simp only [shell, map_add]; abel
    have hsmul : ∀ l (b : ℂ) (u : E), shell F l (b • u) = b • shell F l u := fun l b u ↦ by
      cases l <;> simp only [shell, map_smul, smul_sub]
    have hsum : ∀ l (s : Finset ℕ) (f : ℕ → E),
        shell F l (∑ i ∈ s, f i) = ∑ i ∈ s, shell F l (f i) := fun l s f ↦ by
      cases l <;> simp only [shell, map_sum, sum_sub_distrib]
    rw [hy, hadd, hsum, ← hsumg n, add_smul, one_smul, sum_smul]
    congr 1
    have hi : ∀ i, shell F (K + n) ((g i : ℂ) • (Ψ - (F (K + i)).starProjection Ψ)) =
        if i < n then (g i : ℂ) • shell F (K + n) Ψ else 0 := fun i ↦ by
      rw [hsmul, shell_sub_starProjection hmono]
      simp only [Nat.add_lt_add_iff_left]
      split_ifs <;> simp
    rw [sum_congr rfl fun i _ ↦ hi i, ← sum_filter]
    refine sum_congr ?_ fun _ _ ↦ rfl
    ext i
    simp only [mem_filter, mem_range]
    omega
  have hPK : (F K).starProjection (y : E) = (F K).starProjection Ψ := by
    rw [hy, map_add, map_sum]
    simp only [map_smul, map_sub]
    rw [sum_eq_zero fun i _ ↦ by
      rw [starProjection_apply_of_le hmono (Nat.le_add_right K i), sub_self, smul_zero], add_zero]
  have htail : (y : E) - (F (K + m)).starProjection (y : E) =
      (w (m + 1) : ℂ) • (Ψ - (F (K + m)).starProjection Ψ) := by
    rw [hy, map_add, map_sum, add_sub_add_comm, ← sum_sub_distrib, ← hsumg, add_smul, one_smul,
      sum_smul]
    congr 1
    refine sum_congr rfl fun i hi ↦ ?_
    rw [map_smul, map_sub, starProjection_apply_of_le' hmono
      (Nat.add_le_add_left (Nat.lt_succ_iff.1 (mem_range.1 hi)) K), ← smul_sub]
    congr 1
    abel
  -- the commutator with the weight
  let u : ℕ → E := fun i ↦ (g i : ℂ) • (H ⟨_, h.proj_mem (K + i) Ψ hΨD⟩ -
    (F (K + i)).starProjection (H ⟨_, h.proj_mem (K + i) Ψ hΨD⟩))
  let v : ℕ → E := fun i ↦ (g i : ℂ) •
    (F (K + i)).starProjection (H ⟨Ψ, hΨD⟩ - H ⟨_, h.proj_mem (K + i) Ψ hΨD⟩)
  have hHy : H y - ε • (y : E) = ∑ i ∈ range (m + 1), v i - ∑ i ∈ range (m + 1), u i := by
    have hHΨ := h𝓔 Ψ hΨ
    have hHQ : ∀ i, H (Q i) = ε • (Q i : E) + ((F (K + i)).starProjection
        (H ⟨Ψ, hΨD⟩ - H ⟨_, h.proj_mem (K + i) Ψ hΨD⟩) - (H ⟨_, h.proj_mem (K + i) Ψ hΨD⟩ -
          (F (K + i)).starProjection (H ⟨_, h.proj_mem (K + i) Ψ hΨD⟩))) := fun i ↦ by
      rw [← h.starProjection_apply_sub (K + i) ⟨Ψ, hΨD⟩, hQ, map_sub, hHΨ, map_smul, smul_sub]
      abel
    have h1 : H y = ε • Ψ + ∑ i ∈ range (m + 1), (g i : ℂ) • H (Q i) := by
      simp only [y, map_add, map_sum, map_smul, hHΨ]
    rw [h1, hy, ← sum_sub_distrib, smul_add, smul_sum, add_sub_add_left_eq_sub, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [hHQ, smul_add, smul_comm ε, hQ, add_sub_cancel_left, smul_sub]
  have hnorm : ∀ (b : ℝ) (z : E), 0 ≤ b → ‖(b : ℂ) • z‖ = b * ‖z‖ := fun b z hb ↦ by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hb]
  have hu : ‖∑ i ∈ range (m + 1), u i‖ ≤ a * δ * ‖(y : E)‖ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [norm_sum_range_sq]
    · calc ∑ i ∈ range (m + 1), ‖u i‖ ^ 2
          ≤ ∑ i ∈ range (m + 1), (a * δ) ^ 2 * ‖shell F (K + i) (y : E)‖ ^ 2 := by
            refine sum_le_sum fun i hi ↦ ?_
            rw [← mul_pow]
            refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
            rw [hshell i (mem_range.1 hi).le, hnorm _ _ (hw0 i).le, hnorm _ _ (hg0 i),
              ← mul_assoc, ← hgc, mul_assoc]
            exact mul_le_mul_of_nonneg_left (h.up_le (K + i) ⟨Ψ, hΨD⟩) (hg0 i)
        _ = (a * δ) ^ 2 * ∑ j ∈ (range (m + 1)).map (addLeftEmbedding K),
              ‖shell F j (y : E)‖ ^ 2 := by rw [mul_sum, sum_map]; rfl
        _ ≤ (a * δ) ^ 2 * ‖(y : E)‖ ^ 2 := by
            gcongr; exact sum_norm_shell_sq_le hmono _ _
        _ = _ := by ring
    · intro i j hij
      simp only [u, inner_smul_left, inner_smul_right]
      have : ⟪H ⟨_, h.proj_mem (K + i) Ψ hΨD⟩ -
          (F (K + i)).starProjection (H ⟨_, h.proj_mem (K + i) Ψ hΨD⟩),
          H ⟨_, h.proj_mem (K + j) Ψ hΨD⟩ -
          (F (K + j)).starProjection (H ⟨_, h.proj_mem (K + j) Ψ hΨD⟩)⟫_ℂ = 0 := by
        refine (F (K + j)).sub_starProjection_mem_orthogonal _ _ (hmono (show K + i + 1 ≤ K + j by
          omega) ?_)
        exact (F _).sub_mem (h.up_mem (K + i) ⟨Ψ, hΨD⟩)
          (hmono (Nat.le_succ _) ((F _).starProjection_apply_mem _))
      rw [this, mul_zero, mul_zero]
  have hv : ‖∑ i ∈ range (m + 1), v i‖ ≤ a * δ * ‖(y : E)‖ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [norm_sum_range_sq]
    · calc ∑ i ∈ range (m + 1), ‖v i‖ ^ 2
          ≤ ∑ i ∈ range (m + 1), (a * δ) ^ 2 * ‖shell F (K + (i + 1)) (y : E)‖ ^ 2 := by
            refine sum_le_sum fun i hi ↦ ?_
            rw [← mul_pow]
            refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
            rw [hshell (i + 1) (mem_range.1 hi), hnorm _ _ (hw0 _).le, hnorm _ _ (hg0 i)]
            calc _ ≤ g i * (c (K + i) * ‖shell F (K + i + 1) Ψ‖) :=
                  mul_le_mul_of_nonneg_left (h.down_le (K + i) ⟨Ψ, hΨD⟩) (hg0 i)
              _ = a * δ * (w i * ‖shell F (K + i + 1) Ψ‖) := by rw [← mul_assoc, hgc]; ring
              _ ≤ a * δ * (w (i + 1) * ‖shell F (K + i + 1) Ψ‖) := by gcongr; exact hwle i
        _ = (a * δ) ^ 2 * ∑ j ∈ (range (m + 1)).map (addLeftEmbedding (K + 1)),
              ‖shell F j (y : E)‖ ^ 2 := by
            rw [mul_sum, sum_map]
            refine sum_congr rfl fun i _ ↦ ?_
            rw [addLeftEmbedding_apply, add_right_comm K 1 i, add_assoc K i 1]
        _ ≤ (a * δ) ^ 2 * ‖(y : E)‖ ^ 2 := by
            gcongr; exact sum_norm_shell_sq_le hmono _ _
        _ = _ := by ring
    · intro i j hij
      simp only [v, inner_smul_left, inner_smul_right]
      obtain ⟨l, rfl⟩ : ∃ l, j = l + 1 := ⟨j - 1, by omega⟩
      have : ⟪(F (K + i)).starProjection (H ⟨Ψ, hΨD⟩ - H ⟨_, h.proj_mem (K + i) Ψ hΨD⟩),
          (F (K + (l + 1))).starProjection
            (H ⟨Ψ, hΨD⟩ - H ⟨_, h.proj_mem (K + (l + 1)) Ψ hΨD⟩)⟫_ℂ = 0 :=
        h.down_mem (K + l) ⟨Ψ, hΨD⟩ _ (hmono (show K + i ≤ K + l by omega)
          ((F _).starProjection_apply_mem _))
      rw [this, mul_zero, mul_zero]
  have hcom : ‖H y - ε • (y : E)‖ ≤ 2 * a * δ * ‖(y : E)‖ := by
    rw [hHy]
    exact (norm_sub_le _ _).trans ((add_le_add hv hu).trans_eq (by ring))
  -- the gap bounds the part of the weighted vector orthogonal to the eigenvectors
  set z := 𝓔.starProjection (y : E) with hz
  have hz𝓔 : z ∈ 𝓔 := 𝓔.starProjection_apply_mem _
  have hperp : ‖(y : E) - z‖ ≤ 2 * a * ‖(y : E)‖ := by
    have h1 := hgap (y - ⟨z, h𝓔D hz𝓔⟩) (𝓔.sub_starProjection_mem_orthogonal _)
    have h2 : H (y - ⟨z, h𝓔D hz𝓔⟩) - ε • ((y - ⟨z, h𝓔D hz𝓔⟩ : D) : E) = H y - ε • (y : E) := by
      rw [map_sub, h𝓔 z hz𝓔, Submodule.coe_sub, smul_sub]; abel
    rw [h2] at h1
    have h3 : δ * ‖(y : E) - z‖ ≤ δ * (2 * a * ‖(y : E)‖) :=
      h1.trans (hcom.trans_eq (by ring))
    exact le_of_mul_le_mul_left h3 hδ
  -- the part along the eigenvectors is bounded by its overlap with `F K`
  have hpar : ‖z‖ ≤ ‖Ψ‖ + η * ‖(y : E)‖ := by
    have h1 : ⟪z, z⟫_ℂ = ⟪z, (F K).starProjection Ψ⟫_ℂ +
        ⟪z - (F K).starProjection z, (y : E)⟫_ℂ := by
      have e1 : ⟪z, z⟫_ℂ = ⟪z, (y : E)⟫_ℂ := by
        conv_lhs => rw [hz, ← hz, ← 𝓔.inner_starProjection_left_eq_right,
          Submodule.starProjection_eq_self_iff.2 hz𝓔]
      rw [e1, ← hPK, ← (F K).inner_starProjection_left_eq_right, ← inner_add_left, add_sub_cancel]
    have h0 : 0 ≤ η * ‖(y : E)‖ := by
      rcases (norm_nonneg Ψ).eq_or_lt with h5 | h5
      · rw [hy, norm_eq_zero.1 h5.symm]; simp
      · exact mul_nonneg (nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hη Ψ hΨ)) h5)
          (norm_nonneg _)
    refine norm_le_of_norm_inner_self_le (add_nonneg (norm_nonneg _) h0) ?_
    rw [h1]
    calc _ ≤ ‖z‖ * ‖(F K).starProjection Ψ‖ + ‖z - (F K).starProjection z‖ * ‖(y : E)‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _))
      _ ≤ ‖z‖ * ‖Ψ‖ + η * ‖z‖ * ‖(y : E)‖ := by
          gcongr
          · exact (F K).norm_starProjection_apply_le _
          · exact hη z hz𝓔
      _ = _ := by ring
  have hs : 0 < 1 - η - 2 * a := by linarith
  have hyΨ : ‖(y : E)‖ ≤ ‖Ψ‖ * (1 - η - 2 * a)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hs]
    have : ‖(y : E)‖ ≤ ‖(y : E) - z‖ + ‖z‖ := by
      simpa using norm_add_le ((y : E) - z) z
    nlinarith
  -- conclusion
  have hfin : w (m + 1) * ‖Ψ - (F (K + m)).starProjection Ψ‖ ≤ ‖(y : E)‖ := by
    rw [← hnorm _ _ (hw0 _).le, ← htail]
    have h := (F (K + m))ᗮ.norm_starProjection_apply_le (y : E)
    rwa [Submodule.starProjection_orthogonal_val] at h
  rw [prod_inv_distrib, ← div_eq_mul_inv, le_div_iff₀ (hw0 (m + 1)), mul_comm]
  exact hfin.trans hyΨ

/-- **Exponential tail, in terms of the largest block below the cutoff.** If moreover `c n ≤ C`
for `K ≤ n ≤ K + m`, the tail outside `F (K + m)` is at most
`2 (1 - η)⁻¹ exp (-(m + 1) (1 - η) δ / (4 C + (1 - η) δ))` times the norm. For
`c n = χ (n + 1)^r`, `r < 1`, the exponent grows like `(δ / χ) m^{1-r}`: a tail `ϵ` needs
`Λ^{1-r} = O(K^{1-r} + (χ / δ) log (1 / ϵ))`, where arXiv:2110.06942 (lines 1693–1705)
has `log² (1 / ϵ)`. -/
theorem norm_sub_starProjection_le_exp (h : IsTridiagonal F c H) (hmono : Monotone F)
    (hc : ∀ n, 0 < c n) {𝓔 : Submodule ℂ E} [𝓔.HasOrthogonalProjection] {ε : ℂ} {δ : ℝ}
    (hδ : 0 < δ) (h𝓔D : 𝓔 ≤ D) (h𝓔 : ∀ z (hz : z ∈ 𝓔), H ⟨z, h𝓔D hz⟩ = ε • z)
    (hgap : ∀ v : D, (v : E) ∈ 𝓔ᗮ → δ * ‖(v : E)‖ ≤ ‖H v - ε • (v : E)‖) {K : ℕ} {η : ℝ}
    (hη : ∀ z ∈ 𝓔, ‖z - (F K).starProjection z‖ ≤ η * ‖z‖) (hη1 : η < 1) {Ψ : E} (hΨ : Ψ ∈ 𝓔)
    (m : ℕ) {C : ℝ} (hC : ∀ i ≤ m, c (K + i) ≤ C) :
    ‖Ψ - (F (K + m)).starProjection Ψ‖ ≤
      2 * (1 - η)⁻¹ * Real.exp (-((m + 1) * ((1 - η) * δ / (4 * C + (1 - η) * δ)))) * ‖Ψ‖ := by
  have hη0 : 0 < 1 - η := sub_pos.2 hη1
  have hC0 : 0 < C := (hc _).trans_le (hC 0 (Nat.zero_le m))
  set q := (1 - η) * δ / (4 * C + (1 - η) * δ) with hq
  have hfac : ∀ i ∈ range (m + 1),
      (1 + (1 - η) / 4 * δ / c (K + i))⁻¹ ≤ Real.exp (-q) := fun i hi ↦ by
    have h1 : 1 + (1 - η) / 4 * δ / C ≤ 1 + (1 - η) / 4 * δ / c (K + i) := by
      gcongr
      · exact hc _
      · exact hC i (Nat.lt_succ_iff.1 (mem_range.1 hi))
    calc (1 + (1 - η) / 4 * δ / c (K + i))⁻¹ ≤ (1 + (1 - η) / 4 * δ / C)⁻¹ :=
          inv_anti₀ (by positivity) h1
      _ = -q + 1 := by rw [hq]; field_simp; ring
      _ ≤ Real.exp (-q) := Real.add_one_le_exp _
  have hprod : ∏ i ∈ range (m + 1), (1 + (1 - η) / 4 * δ / c (K + i))⁻¹ ≤
      Real.exp (-((m + 1) * q)) := by
    refine (prod_le_prod₀ (fun i _ ↦ ?_) hfac).trans (le_of_eq ?_)
    · have := hc (K + i); positivity
    · rw [prod_const, card_range, ← Real.exp_natCast_mul]
      congr 1; push_cast; ring
  refine (h.norm_sub_starProjection_le hmono hc hδ h𝓔D h𝓔 hgap hη (a := (1 - η) / 4)
    (by positivity) (by linarith) hΨ m).trans ?_
  have h2 : (1 - η - 2 * ((1 - η) / 4))⁻¹ = 2 * (1 - η)⁻¹ := by
    rw [show 1 - η - 2 * ((1 - η) / 4) = (1 - η) / 2 by ring, inv_div, div_eq_mul_inv]
  rw [h2]
  calc _ ≤ ‖Ψ‖ * (2 * (1 - η)⁻¹) * Real.exp (-((m + 1) * q)) := by gcongr
    _ = _ := by ring

/-- **The tail bound of the source for a simple eigenvalue** (arXiv:2110.06942, theorem
"Quantum number distribution tail bound", lines 1693–1705), with explicit constants. Let `Ψ` be an
eigenvector of `H` for a simple eigenvalue `ε` separated by `δ`: `δ ‖v‖ ≤ ‖(H - ε) v‖` for `v`
orthogonal to `Ψ`. If the mean `∑ n ‖Ψ_n‖²` of the quantum number is at most `μ ‖Ψ‖²`,
`2 μ ≤ K + 1`, and `c n ≤ C` for `K ≤ n ≤ K + m`, then
`‖Ψ - P_{K+m} Ψ‖ ≤ 8 exp (-(m + 1) δ / (16 C + δ)) ‖Ψ‖`. -/
theorem norm_sub_starProjection_le_of_mean [CompleteSpace E] (h : IsTridiagonal F c H)
    (hmono : Monotone F) (hdense : (⨆ n, F n).topologicalClosure = ⊤) (hc : ∀ n, 0 < c n)
    {Ψ : D} {ε : ℂ} (hΨ : H Ψ = ε • (Ψ : E)) {δ : ℝ} (hδ : 0 < δ)
    (hgap : ∀ v : D, ⟪(Ψ : E), v⟫_ℂ = 0 → δ * ‖(v : E)‖ ≤ ‖H v - ε • (v : E)‖) {μ : ℝ}
    (hμ : ∀ N, ∑ n ∈ range N, (n : ℝ) * ‖shell F n (Ψ : E)‖ ^ 2 ≤ μ * ‖(Ψ : E)‖ ^ 2) {K : ℕ}
    (hK : 2 * μ ≤ K + 1) (m : ℕ) {C : ℝ} (hC : ∀ i ≤ m, c (K + i) ≤ C) :
    ‖(Ψ : E) - (F (K + m)).starProjection (Ψ : E)‖ ≤
      8 * Real.exp (-((m + 1) * (δ / (16 * C + δ)))) * ‖(Ψ : E)‖ := by
  have hmarkov : ‖(Ψ : E) - (F K).starProjection (Ψ : E)‖ ≤ 3 / 4 * ‖(Ψ : E)‖ := by
    refine le_of_sq_le_sq ((norm_sub_starProjection_sq_le_of_mean hmono hdense hμ K).trans ?_)
      (by positivity)
    rw [div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg ‖(Ψ : E)‖,
      mul_nonneg (sq_nonneg ‖(Ψ : E)‖) (Nat.cast_nonneg K : (0 : ℝ) ≤ K)]
  have hle : (ℂ ∙ (Ψ : E)) ≤ D := (Submodule.span_singleton_le_iff_mem _ _).2 Ψ.property
  have hC0 : 0 < C := (hc _).trans_le (hC 0 (Nat.zero_le m))
  have h1 := h.norm_sub_starProjection_le_exp hmono hc (𝓔 := ℂ ∙ (Ψ : E)) hδ hle
    (fun z hz ↦ by
      obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 hz
      rw [show (⟨b • (Ψ : E), hle hz⟩ : D) = b • Ψ from rfl, map_smul, hΨ, smul_comm])
    (fun v hv ↦ hgap v (hv _ (Submodule.mem_span_singleton_self _))) (η := 3 / 4)
    (fun z hz ↦ by
      obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 hz
      rw [map_smul, ← smul_sub, norm_smul, norm_smul]
      calc _ ≤ ‖b‖ * (3 / 4 * ‖(Ψ : E)‖) := by gcongr
        _ = _ := by ring)
    (by norm_num) (Submodule.mem_span_singleton_self _) m hC
  refine h1.trans (le_of_eq ?_)
  have h2 : (1 - 3 / 4) * δ / (4 * C + (1 - 3 / 4) * δ) = δ / (16 * C + δ) := by
    rw [div_eq_div_iff (by positivity) (by positivity)]; ring
  rw [h2]
  norm_num

end IsTridiagonal

end Leakage

end ManyBody

end
