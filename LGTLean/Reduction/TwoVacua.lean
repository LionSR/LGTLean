/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.OrderParameterValues
import LGTLean.Reduction.PatternBasis

/-!
# The low states above two patterns that a symmetry exchanges

Let `H = ∑_b h_b + ∑_X V_X` be as in the theorem on the gap above several local patterns
(`LGT.PatternGap.exists_isGappedGroundSpaceOn`), with two patterns and a symmetry `Q` of `H` that
exchanges them.

* `LGT.PatternGap.exists_isGappedGroundSpaceOn_energy_le`: the low states with the gap, and a bound
  `ρ J` of the mean of each energy `h_b` in all of them, where `ρ` is small for small `V` and a
  large system, together with the basis of the low states near the patterns.
* `LGT.PatternGap.exists_separated_values_of_isBoundedFamily`: **a function `f` of one site that
  takes almost only the values `0` and `1` in the low states, and that `Q` reflects, tells two vacua
  apart**: there is an orthonormal basis of the low space in which `f` is diagonal with two values
  at a distance close to one, uniformly in the number of sites.
* `LGT.FluxTail.IsGappedGroundSpaceOn.map_mem_span`: a symmetry of the Hamiltonian preserves the low
  space.

The file mentions no gauge theory and belongs in QICLean.
-/

open Filter ManyBody Topology LGT.FluxTail LGT.ProductVacuum LGT.LocalCutoff LGT.UniformTrotter
open scoped lp InnerProductSpace

noncomputable section

namespace LGT

namespace FluxTail

variable {X : Type*}

/-- **An operator and the multiplication by functions**: if `f x = g y` whenever the matrix element
of `U` from `y` to `x` is not zero, then `f · U ψ = U (g · ψ)`, for the `ψ` for which `g · ψ` is
square-summable. -/
theorem apply_eq_mul_of_forall_ne_zero {U : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} {f g : X → ℂ}
    (hU : ∀ x y, U (ketL2 y) x ≠ 0 → f x = g y) {ψ φ : ℓ²(X, ℂ)} (hφ : ∀ y, φ y = g y * ψ y)
    (x : X) : U φ x = f x * U ψ x := by
  have h1 : ∀ χ : ℓ²(X, ℂ), U χ x = ∑' y, U (ketL2 y) x * χ y := fun χ ↦ by
    rw [← inner_ketL2 x (U χ), ← ContinuousLinearMap.adjoint_inner_left, lp.inner_eq_tsum]
    refine tsum_congr fun y ↦ ?_
    rw [RCLike.inner_apply, mul_comm, ← inner_ketL2 y, inner_conj_symm,
      ContinuousLinearMap.adjoint_inner_left, inner_ketL2]
  rw [h1, h1, ← tsum_mul_left]
  refine tsum_congr fun y ↦ ?_
  rw [hφ]
  by_cases h0 : U (ketL2 y) x = 0
  · rw [h0]; ring
  · rw [hU x y h0]; ring

namespace IsGappedGroundSpaceOn

variable {J : Type*} [Finite J] {d : X → ℝ} {T : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)}
  {K : Submodule ℂ ℓ²(X, ℂ)} {Ψ : J → ℓ²(X, ℂ)} {E : J → ℝ} {E₀ δ Δ : ℝ}
  (h : IsGappedGroundSpaceOn K d T Ψ E E₀ δ Δ) {B : ℕ → Set X}
  (hB : ∀ M, (B M).Finite) (hmono : Monotone B) (hex : ∀ x, ∃ M, x ∈ B M)
  (hBK : ∀ M, ∀ ψ ∈ K, cut (B M) ψ ∈ K)

local notation "𝐖" => Submodule.span ℂ (Set.range Ψ)

include h hB hmono hex hBK in
/-- **An eigenvector in `K` with an energy below the gap is in the low space.** -/
theorem mem_span_of_eigen {y : ℓ²(X, ℂ)} (hy : y ∈ K) {E₁ : ℝ}
    (hE₁ : E₁ < E₀ + Δ) (hyE : ∀ k, d k * y k + T y k = E₁ * y k) : y ∈ 𝐖 := by
  have hfd : FiniteDimensional ℂ 𝐖 := FiniteDimensional.span_of_finite ℂ (Set.finite_range Ψ)
  set w := (𝐖).starProjection y with hw
  have hwW : w ∈ 𝐖 := (𝐖).starProjection_apply_mem y
  obtain ⟨v, hvW, hv, -, -⟩ := h.exists_energy_of_mem_span hwW
  set u := y - w with hu
  have huW : ∀ x ∈ 𝐖, ⟪x, u⟫_ℂ = 0 :=
    (Submodule.mem_orthogonal _ _).1 ((𝐖).sub_starProjection_mem_orthogonal y)
  have hWK : 𝐖 ≤ K := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact h.mem j
  have h1 := h.gap_of_forall_eq hB hmono hex hBK (x := u) (y := (E₁ : ℂ) • y - v) (fun k ↦ by
    simp only [hu, map_sub, lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      hv]
    linear_combination -hyE k) (K.sub_mem hy (hWK hwW)) fun j ↦
      huW _ (Submodule.subset_span ⟨j, rfl⟩)
  have h0 : ∀ x ∈ 𝐖, ⟪u, x⟫_ℂ = 0 := fun x hx ↦ by rw [← inner_conj_symm, huW x hx, map_zero]
  have h2 : ⟪u, y⟫_ℂ = (‖u‖ ^ 2 : ℝ) := by
    have e : y = u + w := by rw [hu, sub_add_cancel]
    nth_rw 1 [e]
    rw [inner_add_right, h0 w hwW, add_zero, inner_self_eq_norm_sq_to_K]
    push_cast; rfl
  rw [inner_sub_right, inner_smul_right, h2, h0 v hvW, sub_zero, ← Complex.ofReal_mul,
    Complex.ofReal_re] at h1
  have h3 : ‖u‖ ^ 2 = 0 := le_antisymm (by nlinarith [sq_nonneg ‖u‖]) (sq_nonneg _)
  have h4 : u = 0 := by simpa using h3
  rwa [sub_eq_zero.1 h4]

include h hB hmono hex hBK in
/-- **A symmetry of the Hamiltonian that preserves `K` preserves the low space.** -/
theorem map_mem_span (hδΔ : δ < Δ) {U : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)}
    (hUK : ∀ ψ ∈ K, U ψ ∈ K) (hUT : Commute U T)
    (hUd : ∀ x y, U (ketL2 y) x ≠ 0 → d x = d y) {w : ℓ²(X, ℂ)} (hw : w ∈ 𝐖) : U w ∈ 𝐖 := by
  have h1 : 𝐖 ≤ (𝐖).comap (U : ℓ²(X, ℂ) →ₗ[ℂ] ℓ²(X, ℂ)) := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    refine h.mem_span_of_eigen hB hmono hex hBK (hUK _ (h.mem j)) (E₁ := E j)
      ((h.energy_le j).trans_lt (by linarith)) fun k ↦ ?_
    have h2 := apply_eq_mul_of_forall_ne_zero (U := U) (f := fun x ↦ (d x : ℂ))
      (g := fun x ↦ (d x : ℂ)) (fun x y hxy ↦ by rw [hUd x y hxy]) (ψ := Ψ j)
      (φ := (E j : ℂ) • Ψ j - T (Ψ j)) (fun y ↦ by
        simp only [lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        linear_combination -h.eigen j y) k
    have h3 : T (U (Ψ j)) = U (T (Ψ j)) := (DFunLike.congr_fun hUT.eq (Ψ j)).symm
    simp only [map_sub, map_smul, lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul] at h2
    change (d k : ℂ) * U (Ψ j) k + T (U (Ψ j)) k = _
    rw [h3]
    linear_combination -h2
  exact h1 hw

end IsGappedGroundSpaceOn

/-- **A function that a symmetry reflects**: if `f x + f y = 1` whenever the matrix element of `U`
from `y` to `x` is not zero, and `A` is the multiplication by `f`, then `A U = U (1 - A)`. -/
theorem mul_eq_mul_one_sub {U A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} {f : X → ℝ}
    (hA : ∀ ψ x, A ψ x = f x * ψ x)
    (hUf : ∀ x y, U (ketL2 y) x ≠ 0 → f x + f y = 1) : A * U = U * (1 - A) :=
  ContinuousLinearMap.ext fun ψ ↦ lp.ext (funext fun x ↦ by
    change A (U ψ) x = U (ψ - A ψ) x
    rw [hA]
    refine (apply_eq_mul_of_forall_ne_zero (f := fun x ↦ (f x : ℂ)) (g := fun x ↦ 1 - (f x : ℂ))
      (fun x y hxy ↦ ?_) (fun y ↦ ?_) x).symm
    · rw [← Complex.ofReal_one, ← hUf x y hxy]; push_cast; ring
    · rw [lp.coeFn_sub, Pi.sub_apply, hA]; ring)

end FluxTail

namespace PatternGap

/-- **The low states above several patterns and the local energies in them.** The hypotheses are
those of `LGT.PatternGap.exists_basis_near_patterns`. Let moreover each set `I_b` lie in a
nonempty set `X` of at most `s` sites with `1 ∈ 𝒞_X`, unless `h_b` vanishes on the configurations
that occur in `F`. Then in every normalized low state the mean of each `h_b` is at most `ρ J` with
`ρ = e^{κ₀ s} (C a + 6 η / J)`; the orthonormal basis `φ_i` near the patterns is that of
`LGT.PatternGap.exists_basis_near_patterns`. -/
theorem exists_isGappedGroundSpaceOn_energy_le {κ₀ : ℝ} (hκ : 0 < κ₀) :
    ∃ a₀ C : ℝ, 0 < a₀ ∧ 0 ≤ C ∧ C * a₀ ≤ 1 ∧ ∀ {𝔼 κ B ι : Type*} [Fintype 𝔼] [DecidableEq 𝔼]
      [Fintype B] [Fintype ι] {h : B → (𝔼 → κ) → ℝ} {I : B → Finset 𝔼} {J : ℝ}
      {n₀ : ℕ} {𝒞 : Finset 𝔼 → Submodule ℂ (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)}
      {V : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {v : Finset 𝔼 → ℝ} {a : ℝ},
      0 < J → 0 < n₀ → (∀ b x, h b x = 0 ∨ J ≤ h b x) → (∀ b, (I b).Nonempty) →
      IsPatternSpace h I 𝒞 n₀ → IsBoundedFamily h I J 𝒞 V v → (∀ X, IsSelfAdjoint (V X)) →
      HasWeight κ₀ v a → 0 ≤ a → a ≤ a₀ →
      ∀ {p : ι → 𝔼 → κ} {F : Submodule ℂ (ConfigL2 𝔼 κ)} {d' : (𝔼 → κ) → ℝ} {S : Set (𝔼 → κ)}
        {D : ℕ → Set (𝔼 → κ)} {Δ₀ η : ℝ} {s : ℕ},
      Function.Injective p → (∀ x, (∀ b, h b x = 0) ↔ ∃ i, p i = x) →
      IsClosed (F : Set (ConfigL2 𝔼 κ)) → (∀ i, ketL2 (p i) ∈ F) →
      (∀ X, ∀ T ∈ 𝒞 X, ∀ ψ ∈ F, T ψ ∈ F) →
      (∀ s, ∀ ψ ∈ F, phase (fun x ↦ ∑ b, h b x) s ψ ∈ F) →
      Tendsto d' cofinite atTop → (∀ x ∈ S, d' x = ∑ b, h b x) → (∀ ψ ∈ F, ∀ x ∉ S, ψ x = 0) →
      (∀ M, (D M).Finite) → Monotone D → (∀ x, ∃ M, x ∈ D M) →
      (∀ M, ∀ ψ ∈ F, cut (D M) ψ ∈ F) → 0 ≤ Δ₀ →
      (∀ χ ∈ F, (∀ i, χ (p i) = 0) → Summable (fun x ↦ (∑ b, h b x) * ‖χ x‖ ^ 2) →
        Δ₀ * ‖χ‖ ^ 2 ≤ ∑' x, (∑ b, h b x) * ‖χ x‖ ^ 2) →
      η = 3 * J * Fintype.card 𝔼 * Real.exp (-(κ₀ / 2 * n₀)) → 2 * η < (1 - C * a) * Δ₀ →
      (∀ b, (∃ X : Finset 𝔼, X.Nonempty ∧ 1 ∈ 𝒞 X ∧ I b ⊆ X ∧ X.card ≤ s) ∨
        ∀ ψ ∈ F, ∀ x, h b x * ‖ψ x‖ ^ 2 = 0) →
      ∃ (Ψ : ι → ConfigL2 𝔼 κ) (E : ι → ℝ) (E₀ : ℝ) (φ : ι → ConfigL2 𝔼 κ),
        IsGappedGroundSpaceOn F (fun x ↦ ∑ b, h b x) (∑ X, V X) Ψ E E₀ (2 * η)
          ((1 - C * a) * Δ₀) ∧
        (∀ w ∈ Submodule.span ℂ (Set.range Ψ), ‖w‖ = 1 → ∀ b,
          Summable (fun x ↦ h b x * ‖w x‖ ^ 2) ∧
          ∑' x, h b x * ‖w x‖ ^ 2 ≤ Real.exp (κ₀ * s) * (C * a + 6 * η / J) * J) ∧
        Orthonormal ℂ φ ∧ (∀ i, φ i ∈ Submodule.span ℂ (Set.range Ψ)) ∧
        ∀ (X₀ : Finset 𝔼) (A : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ),
          (∀ X, ¬(X ∩ X₀).Nonempty → ∀ T ∈ 𝒞 X, Commute T A) → ∀ i j,
            ‖⟪φ i, A (φ j)⟫_ℂ - ⟪ketL2 (p i), A (ketL2 (p j))⟫_ℂ‖ ≤
              (C * a * X₀.card + 8 * η / ((1 - C * a) * Δ₀)) * ‖A‖ := by
  obtain ⟨a₀, C, ha₀, hC, hCa, H⟩ := exists_basis_near_patterns hκ
  refine ⟨a₀, C, ha₀, hC, hCa, ?_⟩
  intro 𝔼 κ B ι _ _ _ _ h I J n₀ 𝒞 V v a hJ hn₀ hh hI h𝒞 hV hVs hwt ha0 ha p F d' S D Δ₀ η s
    hp hpat hFc hpF hF𝒞 hphase hd' hdd hFS hD hDmono hDex hDF hΔ₀ hgap hη hηΔ hcov
  obtain ⟨Ψ, E, E₀, φ, hΨ, hφ, hφs, hbasis, hloc⟩ := H hJ hn₀ hh hI h𝒞 hV hVs hwt ha0 ha hp
    hpat hFc hpF hF𝒞 hphase hd' hdd hFS hD hDmono hDex hDF hΔ₀ hgap hη hηΔ
  have hpos : ∀ b x, 0 ≤ h b x := fun b x ↦ by
    rcases hh b x with h0 | h0
    exacts [h0.ge, hJ.le.trans h0]
  have hη0 : 0 ≤ η := by rw [hη]; positivity
  have hΔ : 0 < (1 - C * a) * Δ₀ := by linarith
  set ρ := Real.exp (κ₀ * s) * (C * a + 6 * η / J) with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  have hWF : ∀ w ∈ Submodule.span ℂ (Set.range Ψ), w ∈ F := fun w hw ↦ by
    refine Submodule.span_le.2 ?_ hw
    rintro _ ⟨j, rfl⟩
    exact hΨ.mem j
  -- the local energies
  have hlocal : ∀ w ∈ Submodule.span ℂ (Set.range Ψ), ‖w‖ = 1 → ∀ b,
      Summable (fun x ↦ h b x * ‖w x‖ ^ 2) ∧ ∑' x, h b x * ‖w x‖ ^ 2 ≤ ρ * J := fun w hw hw1 b ↦ by
    rcases hcov b with ⟨X, hXne, hX1, hbX, hXs⟩ | h0
    · obtain ⟨h1, h2⟩ := hloc w hw X hXne hX1
      have h3 : ∀ x, h b x * ‖w x‖ ^ 2 ≤ (∑ b, if I b ⊆ X then h b x else 0) * ‖w x‖ ^ 2 :=
        fun x ↦ by
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          have h4 := Finset.single_le_sum (f := fun b ↦ if I b ⊆ X then h b x else 0)
            (fun b _ ↦ by split_ifs; exacts [hpos b x, le_rfl]) (Finset.mem_univ b)
          rwa [ite_eq_left hbX] at h4
      have h4 := Summable.of_nonneg_of_le (fun x ↦ mul_nonneg (hpos b x) (sq_nonneg _)) h3 h1
      refine ⟨h4, (h4.tsum_le_tsum h3 h1).trans (h2.trans ?_)⟩
      have h5 : ρ * J = Real.exp (κ₀ * s) * (C * a * J + 6 * η) := by rw [hρ]; field_simp
      rw [hw1, one_pow, mul_one, h5]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left
        (by exact_mod_cast hXs) hκ.le)) (by positivity)
    · have h1 : (fun x ↦ h b x * ‖w x‖ ^ 2) = 0 := funext fun x ↦ h0 w (hWF w hw) x
      rw [h1]
      refine ⟨summable_zero, ?_⟩
      rw [show ∑' x, (0 : (𝔼 → κ) → ℝ) x = 0 from tsum_zero]
      positivity
  exact ⟨Ψ, E, E₀, φ, hΨ, hlocal, hφ, hφs, hbasis⟩

section Values

variable {𝔼 κ B ι : Type*} [Fintype 𝔼] [DecidableEq 𝔼] [Fintype B] [Fintype ι] [DecidableEq ι]
  {h : B → (𝔼 → κ) → ℝ} {I : B → Finset 𝔼} {J : ℝ}
  {𝒞 : Finset 𝔼 → Submodule ℂ (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)}
  {V : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {v : Finset 𝔼 → ℝ} {κ₀ a : ℝ}

/-- **The values of an order parameter in the low states above two patterns.** Let `H = ∑_b h_b +
∑_X V_X` have a gap `Δ` on `F` above two states with energies in `[E₀, E₀ + δ]`, `δ < Δ`, and let
the mean of each `h_b` be at most `ρ J` in the normalized states of their span `W`. Let `V_X` have
the bounds `v_X` relative to the energy, with `∑_{X ∋ e} e^{κ₀ |X|} v_X ≤ a`, and let at most
`c₁ |X|` of the sets `I_b` lie in `X`. Let the isometry `Q` preserve `F`, all `V_X` and all `h_b`.
Let `A` be the multiplication by a function `0 ≤ f ≤ 1` that commutes with `V_X` if `e ∉ X`, with
`J (f - f²) ≤ h_{b₀}`, and let `A'` be self-adjoint, `‖A' - A‖ ≤ ε`, `A' Q = Q (1 - A')`. Then `W`
has an orthonormal basis in which the form of `A'` is diagonal, and its two values `m₁`, `m₂`
satisfy `m₁ + m₂ = 1` and

`(m₁ - m₂)² ≥ 1 - 4 ((2 J (1 + ρ c₁ / κ₀) a + δ) / Δ + ρ + 3 ε)`. -/
theorem exists_separated_values_of_isBoundedFamily (hJ : 0 < J) (hpos : ∀ b x, 0 ≤ h b x)
    (hκ : 0 < κ₀) (hV : IsBoundedFamily h I J 𝒞 V v) (hVs : ∀ X, IsSelfAdjoint (V X))
    (hwt : HasWeight κ₀ v a) (hι : Fintype.card ι = 2) {F : Submodule ℂ (ConfigL2 𝔼 κ)}
    {Ψ : ι → ConfigL2 𝔼 κ} {E : ι → ℝ} {E₀ δ Δ : ℝ}
    (hΨ : IsGappedGroundSpaceOn F (fun x ↦ ∑ b, h b x) (∑ X, V X) Ψ E E₀ δ Δ) (hδ : 0 ≤ δ)
    (hδΔ : δ < Δ) {D : ℕ → Set (𝔼 → κ)} (hD : ∀ M, (D M).Finite) (hDmono : Monotone D)
    (hDex : ∀ x, ∃ M, x ∈ D M) (hDF : ∀ M, ∀ ψ ∈ F, cut (D M) ψ ∈ F) {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hlocal : ∀ w ∈ Submodule.span ℂ (Set.range Ψ), ‖w‖ = 1 → ∀ b,
      Summable (fun x ↦ h b x * ‖w x‖ ^ 2) ∧ ∑' x, h b x * ‖w x‖ ^ 2 ≤ ρ * J) {c₁ : ℝ}
    (hc₁ : 0 ≤ c₁)
    (hcount : ∀ X : Finset 𝔼, (Finset.univ.filter fun b ↦ I b ⊆ X).card ≤ c₁ * X.card)
    {Q : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} (hQ : star Q * Q = 1) (hQF : ∀ ψ ∈ F, Q ψ ∈ F)
    (hQV : ∀ X, Commute Q (V X)) (hQh : ∀ b x y, Q (ketL2 y) x ≠ 0 → h b x = h b y) (e : 𝔼)
    {A A' : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {f : (𝔼 → κ) → ℝ} {b₀ : B} {ε : ℝ}
    (hA : ∀ ψ x, A ψ x = f x * ψ x) (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1)
    (hAF : ∀ ψ ∈ F, A ψ ∈ F) (hcomm : ∀ X, e ∉ X → Commute A (V X))
    (hfh : ∀ x, J * (f x - f x ^ 2) ≤ h b₀ x) (hA's : IsSelfAdjoint A') (hε : ‖A' - A‖ ≤ ε)
    (hA'Q : A' * Q = Q * (1 - A')) :
    ∃ (w : ι → ConfigL2 𝔼 κ) (m : ι → ℝ), Orthonormal ℂ w ∧
      Submodule.span ℂ (Set.range w) = Submodule.span ℂ (Set.range Ψ) ∧
      (∀ i j, ⟪w i, A' (w j)⟫_ℂ = if i = j then (m j : ℂ) else 0) ∧
      ∀ i j, i ≠ j → m i + m j = 1 ∧
        1 - 4 * ((2 * J * (1 + ρ * c₁ / κ₀) * a + δ) / Δ + ρ + 3 * ε) ≤ |m i - m j| ^ 2 := by
  have hT : IsSelfAdjoint (∑ X, V X) :=
    isSelfAdjoint_sum (R := ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) _ fun X _ ↦ hVs X
  have hA1 : ‖A‖ ≤ 1 := by
    refine A.opNorm_le_bound zero_le_one fun ψ ↦ ?_
    rw [one_mul]
    refine lp.norm_mono two_ne_zero fun x ↦ ?_
    rw [hA, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hf0 x)]
    exact mul_le_of_le_one_left (norm_nonneg _) (hf1 x)
  have hQi : ∀ ψ φ, ⟪Q ψ, Q φ⟫_ℂ = ⟪ψ, φ⟫_ℂ := fun ψ φ ↦ by
    have h1 : star Q (Q φ) = φ := DFunLike.congr_fun hQ φ
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint, h1]
  have hQn : ∀ ψ, ‖Q ψ‖ = ‖ψ‖ := fun ψ ↦ by
    rw [@norm_eq_sqrt_re_inner ℂ, @norm_eq_sqrt_re_inner ℂ _ _ _ _ ψ, hQi]
  refine hΨ.exists_separated_values hD hDmono hDex hDF hι hT hδ (hδ.trans_lt hδΔ) hA hA1 hAF
    (fun w hw hw1 ↦ ?_) (fun w hw hw1 ↦ ?_) hA's hε hQn (fun w hw ↦ ?_) fun w hw hw1 ↦ ?_
  · exact double_commutator_le hJ.le hpos hVs hV.column hV.nonneg hκ hwt hc₁ hcount e hA
      (fun x ↦ abs_le.2 ⟨by linarith [hf0 x], hf1 x⟩) hcomm hw1 hρ0
      (fun b ↦ (hlocal w hw hw1 b).1) fun b ↦ (hlocal w hw hw1 b).2
  · -- the function is almost a projection
    obtain ⟨h1, h2⟩ := hlocal w hw hw1 b₀
    have h3 : HasSum (fun x ↦ (f x - f x ^ 2) * ‖w x‖ ^ 2) ((⟪w, A w⟫_ℂ).re - ‖A w‖ ^ 2) := by
      have h4 := (Complex.hasSum_re (lp.hasSum_inner (𝕜 := ℂ) w (A w))).sub
        (by simpa only [tsum_norm_sq] using (summable_norm_sq (A w)).hasSum)
      refine h4.congr_fun fun x ↦ ?_
      rw [hA, RCLike.inner_apply, mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        ← Complex.ofReal_mul, Complex.ofReal_re, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        mul_pow, sq_abs]
      ring
    have h4 := h3.mul_left J
    have h5 : J * ((⟪w, A w⟫_ℂ).re - ‖A w‖ ^ 2) ≤ J * ρ := by
      rw [← h4.tsum_eq, mul_comm J ρ]
      refine (h4.summable.tsum_le_tsum (fun x ↦ ?_) h1).trans h2
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hfh x) (sq_nonneg _)
    exact le_of_mul_le_mul_left h5 hJ
  · exact hΨ.map_mem_span hD hDmono hDex hDF hδΔ hQF
      (Commute.sum_right _ _ _ fun X _ ↦ hQV X)
      (fun x y hxy ↦ Finset.sum_congr rfl fun b _ ↦ hQh b x y hxy) hw
  · have h1 : A' (Q w) = Q (w - A' w) := DFunLike.congr_fun hA'Q w
    rw [h1, hQi, inner_sub_right, inner_self_eq_norm_sq_to_K, hw1]
    simp

end Values

end PatternGap

end LGT

end
