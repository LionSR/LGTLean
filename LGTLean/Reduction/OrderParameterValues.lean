/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.EnergyFamily
import LGTLean.Reduction.LowStateHeights
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.Trace

/-!
# The values of an order parameter in two vacua

Let `H = d + T` have a gap `Δ` above two nearly degenerate states with the span `W`
(`LGT.FluxTail.IsGappedGroundSpaceOn`), let a symmetry exchange `A` and `1 - A`, and let the local
operator `A`, `0 ≤ A ≤ 1`, be almost a projection on `W`. Then `A` tells two vacua apart: there is
an orthonormal basis `v₁, v₂` of `W` in which `A` is diagonal, and its two values have a distance
close to one. The basis is not given by the symmetry: for a finite system the eigenvectors of `H` in
`W` can be the even and the odd superposition, in which `A` has the same value `1/2`.

* `LGT.exists_two_values`: the statement for a Hilbert space. The compression `M` of `A` to `W`
  satisfies `M - M² ≤ η`, and the symmetry gives `tr M = 1`. So the eigenvalues are `m` and `1 - m`
  with `(1 - 2 m)² ≥ 1 - 4 η`.
* `LGT.FluxTail.IsGappedGroundSpaceOn.mul_norm_sq_sub_le`: a function `A` of the configuration
  leaves `W` almost invariant, if the double commutator with `T` is small compared to the gap.
* `LGT.FluxTail.IsGappedGroundSpaceOn.exists_separated_values`: the two together, for an operator
  `A'` close to such a function.
* `LGT.PatternGap.double_commutator_le`: for a sum of local terms with small bounds relative to the
  energy, the double commutator with a function of one site is small **uniformly in the number of
  the sites**, in every state in which each of the local energies is bounded.

The file mentions no gauge theory and belongs in QICLean.
-/

open Filter ManyBody Topology LGT.FluxTail LGT.ProductVacuum
open scoped lp InnerProductSpace

noncomputable section

namespace LGT

/-! ### Two values -/

section Values

variable {ℋ J : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [Fintype J]
  {Ψ : J → ℋ} {A U : ℋ →ₗ[ℂ] ℋ} {η : ℝ}

/-- **A self-adjoint operator is diagonal in an orthonormal basis of a finite-dimensional space**,
as a sesquilinear form. The space does not have to be invariant. -/
theorem exists_diagonal_basis [DecidableEq J] (hΨ : Orthonormal ℂ Ψ) (hA : A.IsSymmetric) :
    ∃ (v : J → ℋ) (m : J → ℝ), Orthonormal ℂ v ∧
      Submodule.span ℂ (Set.range v) = Submodule.span ℂ (Set.range Ψ) ∧
      ∀ i j, ⟪v i, A (v j)⟫_ℂ = if i = j then (m j : ℂ) else 0 := by
  set W := Submodule.span ℂ (Set.range Ψ) with hW
  have hfd : FiniteDimensional ℂ W := FiniteDimensional.span_of_finite ℂ (Set.finite_range Ψ)
  let S : W →ₗ[ℂ] W := (W.orthogonalProjectionOnto : ℋ →ₗ[ℂ] W) ∘ₗ A ∘ₗ W.subtype
  have hS : ∀ x y : W, ⟪x, S y⟫_ℂ = ⟪(x : ℋ), A y⟫_ℂ := fun x y ↦
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left x (A y)
  have hsymm : S.IsSymmetric := fun x y ↦ by
    rw [hS, ← inner_conj_symm, hS, inner_conj_symm]
    exact hA x y
  have hcard : Module.finrank ℂ W = Fintype.card J := finrank_span_eq_card hΨ.linearIndependent
  let e := Fintype.equivFin J
  let b := hsymm.eigenvectorBasis hcard
  refine ⟨fun j ↦ (b (e j) : ℋ), fun j ↦ hsymm.eigenvalues hcard (e j), ?_, ?_, fun i j ↦ ?_⟩
  · exact (b.orthonormal.comp e e.injective).comp_linearIsometry W.subtypeₗᵢ
  · have h1 : Set.range (fun j ↦ (b (e j) : ℋ)) = W.subtype '' Set.range b := by
      rw [← Set.range_comp, ← e.surjective.range_comp]
      rfl
    rw [h1, ← Submodule.map_span, ← b.coe_toBasis, b.toBasis.span_eq, Submodule.map_top,
      Submodule.range_subtype]
  · rw [← hS, hsymm.apply_eigenvectorBasis hcard, inner_smul_right, b.inner_eq_ite]
    simp only [e.injective.eq_iff, mul_ite, mul_one, mul_zero]
    rfl

/-- **Two separated values of an operator that a symmetry reflects.** Let `W` be the span of two
orthonormal vectors, let `⟨w, A w⟩ - ‖P_W A w‖² ≤ η` for the normalized `w` in `W`, and let the
isometry `U` map `W` to `W` with `⟨U w, A U w⟩ = 1 - ⟨w, A w⟩`. Then `W` has an orthonormal basis in
which the form of `A` is diagonal, with two values that add up to one and have a distance of at
least `√(1 - 4 η)`. -/
theorem exists_two_values [DecidableEq J] (hJ : Fintype.card J = 2) (hΨ : Orthonormal ℂ Ψ)
    (hA : A.IsSymmetric)
    [(Submodule.span ℂ (Set.range Ψ)).HasOrthogonalProjection]
    (hη : ∀ w ∈ Submodule.span ℂ (Set.range Ψ), ‖w‖ = 1 →
      (⟪w, A w⟫_ℂ).re - ‖(Submodule.span ℂ (Set.range Ψ)).starProjection (A w)‖ ^ 2 ≤ η)
    (hU : ∀ x, ‖U x‖ = ‖x‖) (hUW : ∀ w ∈ Submodule.span ℂ (Set.range Ψ),
      U w ∈ Submodule.span ℂ (Set.range Ψ))
    (hUA : ∀ w ∈ Submodule.span ℂ (Set.range Ψ), ‖w‖ = 1 → ⟪U w, A (U w)⟫_ℂ = 1 - ⟪w, A w⟫_ℂ) :
    ∃ (v : J → ℋ) (m : J → ℝ), Orthonormal ℂ v ∧
      Submodule.span ℂ (Set.range v) = Submodule.span ℂ (Set.range Ψ) ∧
      (∀ i j, ⟪v i, A (v j)⟫_ℂ = if i = j then (m j : ℂ) else 0) ∧
      ∀ i j, i ≠ j → m i + m j = 1 ∧ 1 - 4 * η ≤ |m i - m j| ^ 2 := by
  obtain ⟨v, m, hv, hvW, hvA⟩ := exists_diagonal_basis hΨ hA
  refine ⟨v, m, hv, hvW, hvA, fun i j hij ↦ ?_⟩
  set W := Submodule.span ℂ (Set.range Ψ) with hW
  have hvm : ∀ j, v j ∈ W := fun j ↦ hvW ▸ Submodule.subset_span ⟨j, rfl⟩
  have huniv : (Finset.univ : Finset J) = {i, j} :=
    (Finset.eq_univ_of_card _ (by rw [Finset.card_pair hij, hJ])).symm
  -- the projection of `A v_j`
  have hproj : ∀ j, W.starProjection (A (v j)) = (m j : ℂ) • v j := fun j ↦ by
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (W.smul_mem _ (hvm j))
      fun w hw ↦ ?_
    rw [← hvW] at hw
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hw
    rw [inner_sum]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [inner_smul_right, ← inner_conj_symm, inner_sub_right, hvA, inner_smul_right,
      orthonormal_iff_ite.1 hv k j]
    split_ifs <;> simp
  have h1 : ∀ j, m j - m j ^ 2 ≤ η := fun j ↦ by
    have h2 := hη (v j) (hvm j) (hv.1 j)
    rw [hvA, ite_eq_left rfl, hproj, norm_smul, hv.1 j, mul_one, Complex.norm_real,
      Real.norm_eq_abs, sq_abs, Complex.ofReal_re] at h2
    exact h2
  -- the sum of the two values
  have hsum : m i + m j = 1 := by
    let S : W →ₗ[ℂ] W := (W.orthogonalProjectionOnto : ℋ →ₗ[ℂ] W) ∘ₗ A ∘ₗ W.subtype
    have hS : ∀ x y : W, ⟪x, S y⟫_ℂ = ⟪(x : ℋ), A y⟫_ℂ := fun x y ↦
      Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left x (A y)
    have hfd : FiniteDimensional ℂ W := FiniteDimensional.span_of_finite ℂ (Set.finite_range Ψ)
    have hcard : Fintype.card J = Module.finrank ℂ W :=
      (finrank_span_eq_card hΨ.linearIndependent).symm
    have hon : ∀ (u : J → W), Orthonormal ℂ (fun j ↦ (u j : ℋ)) →
        LinearMap.trace ℂ W S = ∑ j, ⟪(u j : ℋ), A (u j)⟫_ℂ := fun u hu ↦ by
      have hu' : Orthonormal ℂ u := (W.subtypeₗᵢ.orthonormal_comp_iff).1 hu
      have _ : Nonempty J := ⟨i⟩
      have h3 := S.trace_eq_sum_inner
        ((basisOfOrthonormalOfCardEqFinrank hu' hcard).toOrthonormalBasis (by simpa using hu'))
      simpa [hS] using h3
    let Ui : ℋ →ₗᵢ[ℂ] ℋ := ⟨U, hU⟩
    have h3 := hon (fun j ↦ ⟨v j, hvm j⟩) hv
    have h4 := hon (fun j ↦ ⟨U (v j), hUW _ (hvm j)⟩) (hv.comp_linearIsometry Ui)
    rw [h3] at h4
    simp only [hUA _ (hvm _) (hv.1 _), hvA, ite_true, huniv, Finset.sum_pair hij] at h4
    have h5 : ((m i + m j : ℝ) : ℂ) = ((2 - (m i + m j) : ℝ) : ℂ) := by
      push_cast
      linear_combination h4
    have h6 := Complex.ofReal_injective h5
    linarith
  refine ⟨hsum, ?_⟩
  rw [sq_abs]
  have h2 := h1 i
  have h3 : m j = 1 - m i := by linarith
  rw [h3]
  nlinarith

end Values

/-! ### The gap -/

namespace FluxTail

namespace IsGappedGroundSpaceOn

variable {X J : Type*} [Finite J] {d : X → ℝ} {T : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)}
  {K : Submodule ℂ ℓ²(X, ℂ)} {Ψ : J → ℓ²(X, ℂ)} {E : J → ℝ} {E₀ δ Δ : ℝ}
  (h : IsGappedGroundSpaceOn K d T Ψ E E₀ δ Δ) {B : ℕ → Set X}
  (hB : ∀ M, (B M).Finite) (hmono : Monotone B) (hex : ∀ x, ∃ M, x ∈ B M)
  (hBK : ∀ M, ∀ ψ ∈ K, cut (B M) ψ ∈ K)

local notation "𝐖" => Submodule.span ℂ (Set.range Ψ)

include h hB hmono hex hBK in
/-- **A function of the configuration leaves the low space almost invariant**: for `w` in `W`,
`Δ ‖(1 - P_W) A w‖² ≤ ⟨A w, T A w⟩ - Re ⟨A² w, T w⟩ + δ ‖w‖²`. The difference on the right is a
matrix element of the double commutator of `A` with `T`, since `A` commutes with `d`. -/
theorem mul_norm_sq_sub_le (hT : IsSelfAdjoint T) (hδ : 0 ≤ δ) [(𝐖).HasOrthogonalProjection]
    {A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} {f : X → ℝ} (hA : ∀ ψ x, A ψ x = f x * ψ x) (hA1 : ‖A‖ ≤ 1)
    (hAK : ∀ ψ ∈ K, A ψ ∈ K) {w : ℓ²(X, ℂ)} (hw : w ∈ 𝐖) {ν : ℝ}
    (hν : (⟪A w, T (A w)⟫_ℂ).re - (⟪A (A w), T w⟫_ℂ).re ≤ ν) :
    Δ * (‖A w‖ ^ 2 - ‖(𝐖).starProjection (A w)‖ ^ 2) ≤ ν + δ * ‖w‖ ^ 2 := by
  obtain ⟨r, hr, hrw⟩ := h.exists_energy_sub_of_mem_span hδ hw
  have hWK : 𝐖 ≤ K := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact h.mem j
  have hAs : ∀ x y, ⟪A x, y⟫_ℂ = ⟪x, A y⟫_ℂ := fun x y ↦ by
    simp only [lp.inner_eq_tsum, hA]
    refine tsum_congr fun k ↦ ?_
    simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal]
    ring
  have h1 := h.le_inner_of_forall_eq hB hmono hex hBK hT (x := A w)
    (y := (E₀ : ℂ) • A w + A r - A (T w) + T (A w)) (fun k ↦ by
      simp only [lp.coeFn_add, lp.coeFn_sub, lp.coeFn_smul, Pi.add_apply, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul, hA]
      linear_combination (f k : ℂ) * hrw k) (hAK w (hWK hw))
  rw [inner_add_right, inner_sub_right, inner_add_right, inner_smul_right,
    inner_self_eq_norm_sq_to_K, ← hAs (A w) r, ← hAs (A w) (T w)] at h1
  have h2 : ((E₀ : ℂ) * ((‖A w‖ : ℂ)) ^ 2).re = E₀ * ‖A w‖ ^ 2 := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  have h3 : (⟪A (A w), r⟫_ℂ).re ≤ δ * ‖w‖ ^ 2 := by
    have h4 := (Complex.re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) (A (A w)) r)
    have h5 : ∀ x, ‖A x‖ ≤ ‖x‖ := fun x ↦ by
      simpa using A.le_of_opNorm_le hA1 x
    have h6 := mul_le_mul ((h5 (A w)).trans (h5 w)) hr (norm_nonneg _) (norm_nonneg _)
    nlinarith
  simp only [Complex.add_re, Complex.sub_re, Complex.coe_algebraMap] at h1
  rw [h2] at h1
  linarith

include h hB hmono hex hBK in
/-- **Two vacua with separated values of an order parameter.** Let `H = d + T` have a gap `Δ` on `K`
above two states with the span `W`. Let `A` be the multiplication by a function, `‖A‖ ≤ 1`, which
preserves `K`, and for all normalized `w` in `W` let

* `⟨A w, T A w⟩ - Re ⟨A² w, T w⟩ ≤ ν`, a bound of the double commutator;
* `⟨w, A w⟩ - ‖A w‖² ≤ ρ`: on `W` the function takes the values `0` and `1` up to `ρ`.

Let `A'` be self-adjoint with `‖A' - A‖ ≤ ε`, and let a symmetry exchange `A'` and `1 - A'` on `W`.
Then `W` has an orthonormal basis `v` in which the form of `A'` is diagonal, and its two values add
up to one and have a distance of at least `√(1 - 4 ((ν + δ) / Δ + ρ + 3 ε))`. -/
theorem exists_separated_values [Fintype J] [DecidableEq J] (hJ : Fintype.card J = 2)
    (hT : IsSelfAdjoint T) (hδ : 0 ≤ δ) (hΔ : 0 < Δ) {A A' U : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)}
    {f : X → ℝ} (hA : ∀ ψ x, A ψ x = f x * ψ x) (hA1 : ‖A‖ ≤ 1) (hAK : ∀ ψ ∈ K, A ψ ∈ K)
    {ν ρ ε : ℝ}
    (hν : ∀ w ∈ 𝐖, ‖w‖ = 1 → (⟪A w, T (A w)⟫_ℂ).re - (⟪A (A w), T w⟫_ℂ).re ≤ ν)
    (hρ : ∀ w ∈ 𝐖, ‖w‖ = 1 → (⟪w, A w⟫_ℂ).re - ‖A w‖ ^ 2 ≤ ρ)
    (hA' : IsSelfAdjoint A') (hε : ‖A' - A‖ ≤ ε)
    (hU : ∀ x, ‖U x‖ = ‖x‖) (hUW : ∀ w ∈ 𝐖, U w ∈ 𝐖)
    (hUA : ∀ w ∈ 𝐖, ‖w‖ = 1 → ⟪U w, A' (U w)⟫_ℂ = 1 - ⟪w, A' w⟫_ℂ) :
    ∃ (v : J → ℓ²(X, ℂ)) (m : J → ℝ), Orthonormal ℂ v ∧ Submodule.span ℂ (Set.range v) = 𝐖 ∧
      (∀ i j, ⟪v i, A' (v j)⟫_ℂ = if i = j then (m j : ℂ) else 0) ∧
      ∀ i j, i ≠ j → m i + m j = 1 ∧ 1 - 4 * ((ν + δ) / Δ + ρ + 3 * ε) ≤ |m i - m j| ^ 2 := by
  have hfd : FiniteDimensional ℂ 𝐖 := FiniteDimensional.span_of_finite ℂ (Set.finite_range Ψ)
  refine exists_two_values (A := (A' : ℓ²(X, ℂ) →ₗ[ℂ] ℓ²(X, ℂ)))
    (U := (U : ℓ²(X, ℂ) →ₗ[ℂ] ℓ²(X, ℂ))) hJ h.orthonormal
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 hA') (fun w hw hw1 ↦ ?_) hU hUW hUA
  change (⟪w, A' w⟫_ℂ).re - ‖(𝐖).starProjection (A' w)‖ ^ 2 ≤ _
  have h1 := h.mul_norm_sq_sub_le hB hmono hex hBK hT hδ hA hA1 hAK hw (hν w hw hw1)
  rw [hw1, one_pow, mul_one, mul_comm, ← le_div_iff₀ hΔ] at h1
  have h2 := hρ w hw hw1
  have h3 : ‖(A' - A) w‖ ≤ ε := by
    have h4 := (A' - A).le_of_opNorm_le hε w
    rwa [hw1, mul_one] at h4
  have h4 : (⟪w, A' w⟫_ℂ).re ≤ (⟪w, A w⟫_ℂ).re + ε := by
    have h5 := (Complex.re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) w ((A' - A) w))
    rw [hw1, one_mul, sub_apply, inner_sub_right, Complex.sub_re] at h5
    rw [sub_apply] at h3
    linarith
  have h5 : ‖(𝐖).starProjection (A w)‖ ≤ ‖(𝐖).starProjection (A' w)‖ + ε := by
    have h6 : (𝐖).starProjection (A w) =
        (𝐖).starProjection (A' w) - (𝐖).starProjection ((A' - A) w) := by
      rw [← map_sub, sub_apply, sub_sub_cancel]
    rw [h6]
    exact (norm_sub_le _ _).trans
      (add_le_add_right (((𝐖).norm_starProjection_apply_le _).trans h3) _)
  have h6 : ‖(𝐖).starProjection (A w)‖ ≤ 1 := by
    refine ((𝐖).norm_starProjection_apply_le _).trans ?_
    have h7 := A.le_of_opNorm_le hA1 w
    rwa [hw1, mul_one] at h7
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans h3
  have h7 : ‖(𝐖).starProjection (A w)‖ ^ 2 ≤ ‖(𝐖).starProjection (A' w)‖ ^ 2 + 2 * ε := by
    have h8 := norm_nonneg ((𝐖).starProjection (A w))
    have h9 := norm_nonneg ((𝐖).starProjection (A' w))
    by_cases h10 : ε ≤ ‖(𝐖).starProjection (A w)‖
    · nlinarith
    · nlinarith
  linarith

end IsGappedGroundSpaceOn

end FluxTail

/-! ### Local terms -/

namespace PatternGap

variable {𝔼 κ B : Type*} [Fintype 𝔼] [DecidableEq 𝔼] [Fintype B] {h : B → (𝔼 → κ) → ℝ}
  {I : B → Finset 𝔼} {J : ℝ} {V : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
  {v : Finset 𝔼 → ℝ}

/-- **The double commutator with a function of one site.** Let `V_X` be self-adjoint with the bounds
`v_X` relative to the energy, `∑_{X ∋ e} e^{κ₀ |X|} v_X ≤ a`, and let at most `c₁ |X|` of the sets
`I_b` lie in `X`. Let `A` be the multiplication by a function with values in `[-1, 1]` that commutes
with `V_X` if `e ∉ X`. In every normalized `ψ` in which each of the energies `h_b` has a mean of at
most `ρ J`,
`⟨A ψ, V A ψ⟩ - Re ⟨A² ψ, V ψ⟩ ≤ 2 J (1 + ρ c₁ / κ₀) a` for `V = ∑_X V_X`. The bound does not depend
on the number of the sites. -/
theorem double_commutator_le (hJ : 0 ≤ J) (hh : ∀ b x, 0 ≤ h b x)
    (hV : ∀ X, IsSelfAdjoint (V X)) (hv : ∀ X, HasEnergyColumn h I J X (V X) (v X))
    (hv0 : ∀ X, 0 ≤ v X) {κ₀ a : ℝ} (hκ : 0 < κ₀) (hw : HasWeight κ₀ v a) {c₁ : ℝ} (hc₁ : 0 ≤ c₁)
    (hI : ∀ X : Finset 𝔼, (Finset.univ.filter fun b ↦ I b ⊆ X).card ≤ c₁ * X.card) (e : 𝔼)
    {A : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {f : (𝔼 → κ) → ℝ} (hA : ∀ ψ x, A ψ x = f x * ψ x)
    (hf : ∀ x, |f x| ≤ 1) (hcomm : ∀ X, e ∉ X → Commute A (V X)) {ψ : ConfigL2 𝔼 κ}
    (hψ1 : ‖ψ‖ = 1) {ρ : ℝ} (hρ : 0 ≤ ρ) (hs : ∀ b, Summable fun x ↦ h b x * ‖ψ x‖ ^ 2)
    (hψ : ∀ b, ∑' x, h b x * ‖ψ x‖ ^ 2 ≤ ρ * J) :
    (⟪A ψ, (∑ X, V X) (A ψ)⟫_ℂ).re - (⟪A (A ψ), (∑ X, V X) ψ⟫_ℂ).re ≤
      2 * J * (1 + ρ * c₁ / κ₀) * a := by
  classical
  have hAs : ∀ x y, ⟪A x, y⟫_ℂ = ⟪x, A y⟫_ℂ := fun x y ↦ by
    simp only [lp.inner_eq_tsum, hA]
    refine tsum_congr fun k ↦ ?_
    simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal]
    ring
  have hA1 : ∀ χ x, ‖A χ x‖ ≤ ‖χ x‖ := fun χ x ↦ by
    rw [hA, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (hf x)
  -- one set
  have h1 : ∀ X, (⟪A ψ, V X (A ψ)⟫_ℂ).re - (⟪A (A ψ), V X ψ⟫_ℂ).re ≤
      if e ∈ X then 2 * v X * (J + ρ * J * (c₁ * X.card)) else 0 := fun X ↦ by
    split_ifs with he
    · set g : (B → ℝ) → ℝ := fun l ↦ v X * max (labelEnergy l) J with hg
      have hE : ∀ x, labelEnergy (energyLabel h I X x) = ∑ b with I b ⊆ X, h b x := fun x ↦ by
        rw [labelEnergy, Finset.sum_filter]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [energyLabel]
        split_ifs
        exacts [abs_of_nonneg (hh b x), abs_zero]
      have hsq : HasSum (fun x ↦ ‖ψ x‖ ^ 2) 1 := by
        have h2 := (summable_norm_sq ψ).hasSum
        rwa [tsum_norm_sq, hψ1, one_pow] at h2
      have hEs : HasSum (fun x ↦ labelEnergy (energyLabel h I X x) * ‖ψ x‖ ^ 2)
          (∑ b with I b ⊆ X, ∑' x, h b x * ‖ψ x‖ ^ 2) := by
        simp only [hE, Finset.sum_mul]
        exact hasSum_sum fun b _ ↦ (hs b).hasSum
      have hEle : ∑ b with I b ⊆ X, ∑' x, h b x * ‖ψ x‖ ^ 2 ≤ ρ * J * (c₁ * X.card) := by
        refine (Finset.sum_le_card_nsmul _ _ _ fun b _ ↦ hψ b).trans ?_
        rw [nsmul_eq_mul, mul_comm]
        exact mul_le_mul_of_nonneg_left (hI X) (mul_nonneg hρ hJ)
      have hdom := (hEs.add (hsq.mul_left J)).mul_left (v X)
      have hgle : ∀ χ : ConfigL2 𝔼 κ, (∀ x, ‖χ x‖ ≤ ‖ψ x‖) → ∀ x,
          g (energyLabel h I X x) * ‖χ x‖ ^ 2 ≤ v X *
            (labelEnergy (energyLabel h I X x) * ‖ψ x‖ ^ 2 + J * ‖ψ x‖ ^ 2) := fun χ hχ x ↦ by
        have h3 := pow_le_pow_left₀ (norm_nonneg _) (hχ x) 2
        have h4 := labelEnergy_nonneg (energyLabel h I X x)
        rw [hg, mul_assoc, ← add_mul]
        exact mul_le_mul_of_nonneg_left (mul_le_mul (max_le (by linarith) (by linarith)) h3
          (sq_nonneg _) (by positivity)) (hv0 X)
      have hg0 : ∀ x (χ : ConfigL2 𝔼 κ), 0 ≤ g (energyLabel h I X x) * ‖χ x‖ ^ 2 := fun x χ ↦
        mul_nonneg (mul_nonneg (hv0 X) (le_max_of_le_right hJ)) (sq_nonneg _)
      have hsum : ∀ χ : ConfigL2 𝔼 κ, (∀ x, ‖χ x‖ ≤ ‖ψ x‖) →
          Summable (fun x ↦ g (energyLabel h I X x) * ‖χ x‖ ^ 2) ∧
          ∑' x, g (energyLabel h I X x) * ‖χ x‖ ^ 2 ≤ v X * (J + ρ * J * (c₁ * X.card)) :=
        fun χ hχ ↦ by
          have h3 := Summable.of_nonneg_of_le (fun x ↦ hg0 x χ) (hgle χ hχ) hdom.summable
          refine ⟨h3, (h3.tsum_le_tsum (hgle χ hχ) hdom.summable).trans ?_⟩
          rw [hdom.tsum_eq, mul_one]
          exact mul_le_mul_of_nonneg_left (by linarith) (hv0 X)
      have hb : ∀ χ χ' : ConfigL2 𝔼 κ, (∀ x, ‖χ x‖ ≤ ‖ψ x‖) → (∀ x, ‖χ' x‖ ≤ ‖ψ x‖) →
          |(⟪χ, V X χ'⟫_ℂ).re| ≤ v X * (J + ρ * J * (c₁ * X.card)) := fun χ χ' hχ hχ' ↦ by
        refine (Complex.abs_re_le_norm _).trans
          ((HasColumn.norm_inner_le (hV X) (hv X) (hsum χ hχ).1 (hsum χ' hχ').1).trans ?_)
        linarith [(hsum χ hχ).2, (hsum χ' hχ').2]
      have h5 := (abs_le.1 (hb (A ψ) (A ψ) (hA1 ψ) (hA1 ψ))).2
      have h6 := (abs_le.1 (hb (A (A ψ)) ψ (fun x ↦ (hA1 _ x).trans (hA1 ψ x)) fun _ ↦ le_rfl)).1
      linarith
    · have h2 : V X (A ψ) = A (V X ψ) := (DFunLike.congr_fun (hcomm X he) ψ).symm
      rw [h2, ← hAs, sub_self]
  have h2 : (⟪A ψ, (∑ X, V X) (A ψ)⟫_ℂ).re - (⟪A (A ψ), (∑ X, V X) ψ⟫_ℂ).re =
      ∑ X, ((⟪A ψ, V X (A ψ)⟫_ℂ).re - (⟪A (A ψ), V X ψ⟫_ℂ).re) := by
    simp only [sum_apply, inner_sum, Complex.re_sum, Finset.sum_sub_distrib]
  rw [h2]
  refine (Finset.sum_le_sum fun X _ ↦ h1 X).trans ?_
  rw [← Finset.sum_filter]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hw e) (by positivity :
    (0 : ℝ) ≤ 2 * J * (1 + ρ * c₁ / κ₀)))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun X _ ↦ ?_
  have h3 : 1 ≤ Real.exp (κ₀ * X.card) := Real.one_le_exp (by positivity)
  have h4 : (X.card : ℝ) ≤ Real.exp (κ₀ * X.card) / κ₀ := by
    rw [le_div_iff₀ hκ, mul_comm]
    linarith [Real.add_one_le_exp (κ₀ * X.card)]
  have h5 : J + ρ * J * (c₁ * X.card) ≤ J * (1 + ρ * c₁ / κ₀) * Real.exp (κ₀ * X.card) := by
    have h6 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ ρ * J * c₁)
    have h7 := mul_le_mul_of_nonneg_left h3 hJ
    calc J + ρ * J * (c₁ * X.card) = J * 1 + ρ * J * c₁ * X.card := by ring
      _ ≤ J * Real.exp (κ₀ * X.card) + ρ * J * c₁ * (Real.exp (κ₀ * X.card) / κ₀) :=
        add_le_add h7 h6
      _ = _ := by field_simp
  calc 2 * v X * (J + ρ * J * (c₁ * X.card))
      ≤ 2 * v X * (J * (1 + ρ * c₁ / κ₀) * Real.exp (κ₀ * X.card)) :=
        mul_le_mul_of_nonneg_left h5 (mul_nonneg zero_le_two (hv0 X))
    _ = _ := by ring

end PatternGap

end LGT

end
