/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.BandLocality
import LGTLean.Reduction.BandSpan
import LGTLean.Reduction.PatternLevels
import LGTLean.Reduction.SecondOrderBand

/-!
# An isolated band without a first order

Let `H = H₀ + ∑_X V_X`, `H₀ = ∑_b h_b`, be a Hamiltonian above one pattern `p` as in
`LGT.PatternGap.exists_local_band`, with energies of the scale `J` and local terms of the size `a`
relative to `H₀`. On a closed subspace `F` that the local operators preserve, let the energies of
`H₀` be `0` in the state `1_p`, `J y` in the orthonormal states `u_i`, and at least `J (y + g)` on
the states orthogonal to all of them (`LGT.PatternGap.IsUnperturbedBand`). Suppose that **the
interaction has no matrix elements between the states `u_i`, and none in `1_p`**: a local term
moves every one of these states out of the band. Then `H` has on `F`

* a simple lowest eigenvalue `E_0`;
* exactly as many eigenvalues as there are `u_i`, with multiplicity, in the window
  `|E - E_0 - J y| ≤ K J a²`;
* no others below `E_0 + (1 - K a) J (y + g)`.

The constants depend on the decay rate, `y`, `g`, the distance of `J y` from the other energies,
and a bound of the sums of the decay factors over the `u_i`: not on the size of the system
(`LGT.PatternGap.exists_band_of_first_order_eq_zero`). The `u_i` go over into an orthonormal basis
of the band in which `H` is a hopping matrix with exponential decay, of the second order.

*Proof.* The second order of perturbation theory is quadratic in the interaction. With the
interaction enlarged to the largest admissible size it is bounded by
`LGT.PatternGap.exists_local_band`, with the decay; so it is of the order `a²`.

The file mentions no gauge theory and belongs in QICLean.
-/

open ManyBody LGT.FluxTail LGT.LocalCutoff LGT.ProductVacuum Filter
open scoped lp InnerProductSpace

noncomputable section

namespace LGT

namespace PatternGap

/-! ### Preliminaries -/

section Scaling

variable {𝔼 κ B : Type*} [Fintype 𝔼] [DecidableEq 𝔼] [Fintype B] {h : B → (𝔼 → κ) → ℝ}
  {I : B → Finset 𝔼} {J : ℝ} {𝒞 : Finset 𝔼 → Submodule ℂ (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)}
  {V : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {v : Finset 𝔼 → ℝ}

omit [Fintype 𝔼] in
/-- A multiple of a bounded family. -/
theorem IsBoundedFamily.ofReal_smul (hV : IsBoundedFamily h I J 𝒞 V v) {r : ℝ} (hr : 0 ≤ r) :
    IsBoundedFamily h I J 𝒞 (fun X ↦ (r : ℂ) • V X) fun X ↦ r * v X where
  mem X := Submodule.smul_mem _ _ (hV.mem X)
  nonneg X := mul_nonneg hr (hV.nonneg X)
  column X := by
    have h1 := HasColumn.smul (hV.column X) (r : ℂ)
    rw [Complex.norm_real, Real.norm_of_nonneg hr] at h1
    exact h1.mono fun l ↦ le_of_eq (mul_assoc _ _ _).symm

end Scaling

/-- **A band of an unperturbed energy `d` on a subspace `F`**: the energy is `0` in the state `1_p`,
`ε` in the orthonormal vectors `u_i`, and at least `γ` in the vectors of `F` that are orthogonal to
all of them. -/
structure IsUnperturbedBand {X ι : Type*} (F : Submodule ℂ ℓ²(X, ℂ)) (d : X → ℝ) (p : X)
    (u : ι → ℓ²(X, ℂ)) (ε γ : ℝ) : Prop where
  vacuum_mem : ketL2 p ∈ F
  energy_vacuum : d p = 0
  mem : ∀ i, u i ∈ F
  orthonormal : Orthonormal ℂ u
  energy : ∀ i x, u i x ≠ 0 → d x = ε
  le_energy : ∀ w ∈ F, w p = 0 → (∀ i, ⟪u i, w⟫_ℂ = 0) → ∀ x, w x ≠ 0 → γ ≤ d x

namespace IsUnperturbedBand

variable {X ι : Type*} {F : Submodule ℂ ℓ²(X, ℂ)} {d : X → ℝ} {p : X} {u : ι → ℓ²(X, ℂ)}
  {ε γ : ℝ}

theorem apply_vacuum (hu : IsUnperturbedBand F d p u ε γ) (hε : 0 < ε) (i : ι) : u i p = 0 := by
  by_contra h
  have h1 := hu.energy i p h
  rw [hu.energy_vacuum] at h1
  exact hε.ne h1

/-- The energy is at least `ε` on the vectors that vanish at `p`. -/
theorem le_of_ne_zero [Finite ι] (hu : IsUnperturbedBand F d p u ε γ) (hε : 0 < ε) (hγ : ε ≤ γ)
    {w : ℓ²(X, ℂ)} (hw : w ∈ F) (hwp : w p = 0) {x : X} (hx : w x ≠ 0) : ε ≤ d x := by
  have _ := Fintype.ofFinite ι
  by_contra hlt
  have hux : ∀ i, u i x = 0 := fun i ↦ by
    by_contra h
    exact hlt (hu.energy i x h).ge
  set w' := w - ∑ i, ⟪u i, w⟫_ℂ • u i with hw'
  have h1 : ∀ z, (∀ i, u i z = 0) → w' z = w z := fun z hz ↦ by
    rw [hw', lp.coeFn_sub, Pi.sub_apply, lp.coeFn_sum, Finset.sum_apply,
      Finset.sum_eq_zero fun i _ ↦ ?_, sub_zero]
    change ⟪u i, w⟫_ℂ * u i z = 0
    rw [hz i, mul_zero]
  refine hlt (hγ.trans (hu.le_energy w' (Submodule.sub_mem _ hw (Submodule.sum_mem _ fun i _ ↦
    Submodule.smul_mem _ _ (hu.mem i))) ?_ (fun i ↦ ?_) x ?_))
  · rw [h1 p (hu.apply_vacuum hε), hwp]
  · rw [hw', inner_sub_right, hu.orthonormal.inner_right_fintype, sub_self]
  · rwa [h1 x hux]

/-- The levels of the unperturbed energy. -/
theorem levels {m : ℕ} {u : Fin m → ℓ²(X, ℂ)} (hu : IsUnperturbedBand F d p u ε γ)
    (hd : ∀ x, 0 ≤ d x) (hε : 0 < ε) (hγ : ε ≤ γ) :
    (∀ j ≤ m, (levelBounds F d 0 j).Nonempty) ∧ level F d 0 0 = 0 ∧
      (∀ j, 1 ≤ j → j ≤ m → level F d 0 j = ε) ∧
      ((levelBounds F d 0 (m + 1)).Nonempty → γ ≤ level F d 0 (m + 1)) := by
  classical
  have hvu : ∀ i, ⟪(ketL2 p : ℓ²(X, ℂ)), u i⟫_ℂ = 0 := fun i ↦ by
    rw [inner_ketL2]; exact hu.apply_vacuum hε i
  have hne : (ketL2 p : ℓ²(X, ℂ)) ≠ 0 := fun h0 ↦ by
    have h2 := norm_ketL2_eq_one p
    rw [h0, norm_zero] at h2
    exact zero_ne_one h2
  refine level_of_band hd hε.le hu.vacuum_mem hu.mem ?_ (fun x ↦ ?_) (fun i x ↦ ?_)
    (fun w hw hwv x hx ↦ hu.le_of_ne_zero hε hγ hw (by rwa [inner_ketL2] at hwv) hx)
    fun w hw hwv hwu x hx ↦ hu.le_energy w hw (by rwa [inner_ketL2] at hwv) hwu x hx
  · refine linearIndependent_of_ne_zero_of_inner_eq_zero (𝕜 := ℂ) (fun i ↦ ?_) fun i i' hii ↦ ?_
    · refine Fin.cases ?_ (fun i ↦ ?_) i
      · rw [Fin.cons_zero]; exact hne
      · rw [Fin.cons_succ]; exact hu.orthonormal.ne_zero _
    · induction i using Fin.cases with
      | zero =>
        induction i' using Fin.cases with
        | zero => exact absurd rfl hii
        | succ i' => exact hvu i'
      | succ i =>
        induction i' using Fin.cases with
        | zero => exact inner_eq_zero_symm.1 (hvu i)
        | succ i' => exact hu.orthonormal.2 fun h ↦ hii (congrArg Fin.succ h)
  · by_cases hx : x = p
    · rw [hx, hu.energy_vacuum, Complex.ofReal_zero, zero_mul]
    · rw [ketL2_apply, ite_eq_right hx, mul_zero]
  · by_cases hx : u i x = 0
    · rw [hx, mul_zero, mul_zero]
    · rw [hu.energy i x hx]

end IsUnperturbedBand

/-! ### Eigenvalues of a matrix close to a multiple of the identity -/

/-- **An eigenvector in the span of a frame** in which `H` is a matrix with small rows, up to a
multiple `ε` of the identity, has an eigenvalue close to `ε`. -/
theorem abs_eigenvalue_sub_le {X ι : Type*} [Fintype ι] {d : X → ℝ} {T : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)}
    {Φ : ι → ℓ²(X, ℂ)} (hΦ : Orthonormal ℂ Φ) {t : Matrix ι ι ℂ}
    (ht : ∀ j x, (d x : ℂ) * Φ j x + T (Φ j) x = ∑ i, t i j * Φ i x) {ε r : ℝ} [DecidableEq ι]
    (hr : ∀ i, ∑ j, ‖t i j - if i = j then (ε : ℂ) else 0‖ ≤ r) {ψ : ℓ²(X, ℂ)} {e : ℝ}
    (hψ : ψ ∈ Submodule.span ℂ (Set.range Φ)) (hψ0 : ψ ≠ 0)
    (he : ∀ x, (d x : ℂ) * ψ x + T ψ x = e * ψ x) : |e - ε| ≤ r := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hψ
  -- the eigenvalue equation of the coefficients
  have hc : ∀ i, ∑ j, t i j * c j = e * c i := by
    have h1 : ∑ i, (∑ j, t i j * c j) • Φ i = ∑ i, ((e : ℂ) * c i) • Φ i := by
      refine lp.ext (funext fun x ↦ ?_)
      have h2 := he x
      simp only [map_sum, map_smul, lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply,
        smul_eq_mul] at h2 ⊢
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib] at h2
      have h3 : ∀ j, (d x : ℂ) * (c j * Φ j x) + c j * T (Φ j) x =
          ∑ i, t i j * c j * Φ i x := fun j ↦ by
        rw [mul_left_comm, ← mul_add, ht, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      simp only [h3] at h2
      rw [Finset.sum_comm] at h2
      simp only [Finset.sum_mul, mul_assoc] at h2 ⊢
      exact h2
    intro i
    have h2 := congrArg (fun χ ↦ ⟪Φ i, χ⟫_ℂ) h1
    simpa only [hΦ.inner_right_fintype] using h2
  have hne : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact hψ0 (by simp)
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun i ↦ ‖c i‖) Finset.univ_nonempty
  have hi0 : 0 < ‖c i‖ := by
    refine (norm_nonneg _).lt_of_ne fun h ↦ hψ0 (Finset.sum_eq_zero fun j _ ↦ ?_)
    have h1 := hi j (Finset.mem_univ j)
    rw [← h] at h1
    rw [norm_le_zero_iff.1 h1, zero_smul]
  have h1 : ((e - ε : ℝ) : ℂ) * c i = ∑ j, (t i j - if i = j then (ε : ℂ) else 0) * c j := by
    simp only [sub_mul, Finset.sum_sub_distrib, hc, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    push_cast
    ring
  refine le_of_mul_le_mul_right ?_ hi0
  have h2 := congrArg norm h1
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs] at h2
  rw [h2]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ ↦ ?_).trans_eq
    (Finset.sum_mul _ _ _).symm |>.trans (mul_le_mul_of_nonneg_right (hr i) hi0.le))
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hi j (Finset.mem_univ j)) (norm_nonneg _)

/-! ### The band -/

/-- **An isolated band of `H = d + T` on a subspace `F`**: the lowest eigenvectors `Ψ_0, …, Ψ_m`,
the bound `γ` of the energy on the states of `F` orthogonal to them, and an orthonormal basis `Φ_i`
of the span of `Ψ_1, …, Ψ_m`, in which `H` is the matrix `t`. -/
structure IsIsolatedBand {X ι : Type*} [Fintype ι] {m : ℕ} (F : Submodule ℂ ℓ²(X, ℂ)) (d : X → ℝ)
    (T : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) (Ψ : Fin (m + 1) → ℓ²(X, ℂ)) (E : Fin (m + 1) → ℝ)
    (Φ : ι → ℓ²(X, ℂ)) (t : Matrix ι ι ℂ) (γ : ℝ) : Prop where
  mem : ∀ k, Ψ k ∈ F
  orthonormal : Orthonormal ℂ Ψ
  eigen : ∀ k x, (d x : ℂ) * Ψ k x + T (Ψ k) x = E k * Ψ k x
  gap : ∀ w ∈ F, (∀ k, ⟪Ψ k, w⟫_ℂ = 0) → ∀ z : ℓ²(X, ℂ),
    (∀ x, z x = (d x : ℂ) * w x + T w x) → γ * ‖w‖ ^ 2 ≤ (⟪w, z⟫_ℂ).re
  frame_mem : ∀ i, Φ i ∈ F
  frame_orthonormal : Orthonormal ℂ Φ
  span_eq : Submodule.span ℂ (Set.range Φ) = Submodule.span ℂ (Set.range fun k : Fin m ↦ Ψ k.succ)
  hopping : ∀ j x, (d x : ℂ) * Φ j x + T (Φ j) x = ∑ i, t i j * Φ i x
  isHermitian : t.IsHermitian

namespace IsIsolatedBand

variable {X ι : Type*} [Fintype ι] {m : ℕ} {F : Submodule ℂ ℓ²(X, ℂ)} {d : X → ℝ}
  {T : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} {Ψ : Fin (m + 1) → ℓ²(X, ℂ)} {E : Fin (m + 1) → ℝ}
  {Φ : ι → ℓ²(X, ℂ)} {t : Matrix ι ι ℂ} {γ : ℝ}

theorem mono (h : IsIsolatedBand F d T Ψ E Φ t γ) {γ' : ℝ} (hγ : γ' ≤ γ) :
    IsIsolatedBand F d T Ψ E Φ t γ' :=
  { h with
    gap := fun w hw hwΨ z hz ↦
      (mul_le_mul_of_nonneg_right hγ (sq_nonneg _)).trans (h.gap w hw hwΨ z hz) }

/-- **A change of the energies by a constant** on the configurations that occur in the subspace. -/
theorem shift [DecidableEq ι] (h : IsIsolatedBand F d T Ψ E Φ t γ) {d' : X → ℝ} {z₀ : ℝ}
    (hd : ∀ ψ ∈ F, ∀ x, ψ x ≠ 0 → d' x = d x + z₀) :
    IsIsolatedBand F d' T Ψ (fun k ↦ E k + z₀) Φ (t + (z₀ : ℂ) • 1) (γ + z₀) := by
  have h1 : ∀ ψ ∈ F, ∀ x, (d' x : ℂ) * ψ x = d x * ψ x + z₀ * ψ x := fun ψ hψ x ↦ by
    by_cases hx : ψ x = 0
    · rw [hx]; ring
    · rw [hd ψ hψ x hx]; push_cast; ring
  refine
    { mem := h.mem
      orthonormal := h.orthonormal
      eigen := fun k x ↦ ?_
      gap := fun w hw hwΨ z hz ↦ ?_
      frame_mem := h.frame_mem
      frame_orthonormal := h.frame_orthonormal
      span_eq := h.span_eq
      hopping := fun j x ↦ ?_
      isHermitian := ?_ }
  · rw [h1 _ (h.mem k), add_right_comm, h.eigen]
    push_cast
    ring
  · have h2 := h.gap w hw hwΨ (z - (z₀ : ℂ) • w) fun x ↦ by
      rw [lp.coeFn_sub, Pi.sub_apply, hz, h1 w hw, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
      ring
    have h3 : (⟪w, w⟫_ℂ).re = ‖w‖ ^ 2 := by
      rw [← RCLike.re_eq_complex_re, inner_self_eq_norm_sq]
    rw [inner_sub_right, inner_smul_right, Complex.sub_re, Complex.re_ofReal_mul, h3] at h2
    linarith
  · rw [h1 _ (h.frame_mem j), add_right_comm, h.hopping]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, add_mul,
      Finset.sum_add_distrib, smul_eq_mul, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  · refine h.isHermitian.add ?_
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Complex.star_def,
      Complex.conj_ofReal]

end IsIsolatedBand

/-- The numbers in the proof of `LGT.PatternGap.exists_band_of_first_order_eq_zero`. -/
theorem silent_band_bounds {y g J a C C' : ℝ} (hy : 0 < y) (hg : 0 < g) (hJ : 0 < J) (hC : 0 < C)
    (hC' : 0 ≤ C') (ha0 : 0 < a) (ha1 : a ≤ 1)
    (ha : a ≤ min y g / (2 * (1 + 4 * (y + 1) * C + C' * (y + g)))) :
    J * a ^ 3 + 4 * ((J * y + J) * (C * a)) < J * y ∧
      J * a ^ 3 + 4 * ((J * y + J) * (C * a)) + C' * a * (J * (y + g)) < J * g ∧
        J * a ^ 3 ≤ J * a ^ 2 := by
  have hD : 0 < 1 + 4 * (y + 1) * C + C' * (y + g) := by positivity
  rw [le_div_iff₀ (by positivity)] at ha
  have h1 : a ^ 3 ≤ a := pow_le_of_le_one ha0.le ha1 (by norm_num)
  have h2 : a ^ 3 ≤ a ^ 2 := pow_le_pow_of_le_one ha0.le ha1 (by norm_num)
  have h3 := min_le_left y g
  have h4 := min_le_right y g
  have h5 : 0 < min y g := lt_min hy hg
  have h6 : 0 ≤ C' * (y + g) * a := by positivity
  refine ⟨?_, ?_, mul_le_mul_of_nonneg_left h2 hJ.le⟩
  · have : a ^ 3 + 4 * ((y + 1) * (C * a)) < y := by nlinarith
    calc _ = J * (a ^ 3 + 4 * ((y + 1) * (C * a))) := by ring
      _ < _ := mul_lt_mul_of_pos_left this hJ
  · have : a ^ 3 + 4 * ((y + 1) * (C * a)) + C' * a * (y + g) < g := by nlinarith
    calc _ = J * (a ^ 3 + 4 * ((y + 1) * (C * a)) + C' * a * (y + g)) := by ring
      _ < _ := mul_lt_mul_of_pos_left this hJ

/-- **A local interaction above the pattern `p`, on a subspace `F`**: the hypotheses of
`LGT.PatternGap.exists_local_band` on the energies `h_b`, of the scale `J`, on the spaces `𝒞_X` of
local operators with supports in the class `𝒮`, and on the terms `V_X`, of the size `a` with the
decay rate `κ₀`, all together. The local operators and the functions of `H₀ = ∑_b h_b` preserve the
closed subspace `F`. -/
structure IsLocalInteraction {𝔼 κ B : Type*} [Fintype 𝔼] [DecidableEq 𝔼] [Fintype B]
    (h : B → (𝔼 → κ) → ℝ) (I : B → Finset 𝔼) (J : ℝ) (𝒮 : Set (Finset 𝔼))
    (𝒞 : Finset 𝔼 → Submodule ℂ (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ))
    (V : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (v : Finset 𝔼 → ℝ) (κ₀ a : ℝ) (p : 𝔼 → κ)
    (F : Submodule ℂ (ConfigL2 𝔼 κ)) : Prop where
  pos : 0 < J
  eq_zero_or_le : ∀ b x, h b x = 0 ∨ J ≤ h b x
  nonempty : ∀ b, (I b).Nonempty
  congr : ∀ b x y, (∀ e ∈ I b, x e = y e) → h b x = h b y
  isPatternSpace : ∀ n₀, IsPatternSpace h I 𝒞 n₀
  local_mem : ∀ X, ∀ A ∈ 𝒞 X, ∀ x y, (∃ e ∉ X, x e ≠ y e) → A (ketL2 y) x = 0
  union_mem : ∀ X ∈ 𝒮, ∀ Y ∈ 𝒮, (X ∩ Y).Nonempty → X ∪ Y ∈ 𝒮
  mem_class : ∀ X, ∀ A ∈ 𝒞 X, A ≠ 0 → X ∈ 𝒮
  bounded : IsBoundedFamily h I J 𝒞 V v
  isSelfAdjoint : ∀ X, IsSelfAdjoint (V X)
  weight : HasWeight κ₀ v a
  size_pos : 0 < a
  vacuum : ∀ b, h b p = 0
  isClosed : IsClosed (F : Set (ConfigL2 𝔼 κ))
  apply_mem : ∀ X, ∀ T ∈ 𝒞 X, ∀ ψ ∈ F, T ψ ∈ F
  mulOp_mem : ∀ (G : ℝ → ℝ) (M : ℝ) (hG : ∀ x, |G (∑ b, h b x)| ≤ M), ∀ ψ ∈ F,
    mulOp (fun x ↦ G (∑ b, h b x)) M hG ψ ∈ F

section Local

variable {𝔼 κ B : Type*} [Fintype 𝔼] [DecidableEq 𝔼] [Fintype B] {h : B → (𝔼 → κ) → ℝ}
  {I : B → Finset 𝔼} {J κ₀ a : ℝ} {𝒮 : Set (Finset 𝔼)}
  {𝒞 : Finset 𝔼 → Submodule ℂ (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)}
  {V : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {v : Finset 𝔼 → ℝ} {p : 𝔼 → κ}
  {F : Submodule ℂ (ConfigL2 𝔼 κ)}

/-- A multiple of a local interaction. -/
theorem IsLocalInteraction.ofReal_smul (hV : IsLocalInteraction h I J 𝒮 𝒞 V v κ₀ a p F) {r : ℝ}
    (hr : 0 < r) : IsLocalInteraction h I J 𝒮 𝒞 (fun X ↦ (r : ℂ) • V X) (fun X ↦ r * v X) κ₀
      (r * a) p F := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩ := hV
  have h17 : ∀ X, IsSelfAdjoint ((r : ℂ) • V X) := fun X ↦
    IsSelfAdjoint.smul (Complex.conj_ofReal r) (h10 X)
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9.ofReal_smul hr.le, h17, h11.const_mul hr.le,
    mul_pos hr h12, h13, h14, h15, h16⟩

theorem IsLocalInteraction.nonneg (hV : IsLocalInteraction h I J 𝒮 𝒞 V v κ₀ a p F) (x : 𝔼 → κ) :
    0 ≤ ∑ b, h b x := Finset.sum_nonneg fun b _ ↦ by
  rcases hV.eq_zero_or_le b x with h0 | h0
  exacts [h0.ge, hV.pos.le.trans h0]

theorem IsLocalInteraction.sum_isSelfAdjoint
    (hV : IsLocalInteraction h I J 𝒮 𝒞 V v κ₀ a p F) : IsSelfAdjoint (∑ X, V X) :=
  isSelfAdjoint_sum _ fun X _ ↦ hV.isSelfAdjoint X

theorem IsLocalInteraction.sum_apply_mem (hV : IsLocalInteraction h I J 𝒮 𝒞 V v κ₀ a p F)
    {ψ : ConfigL2 𝔼 κ} (hψ : ψ ∈ F) : (∑ X, V X) ψ ∈ F := by
  rw [_root_.sum_apply]
  exact Submodule.sum_mem _ fun X _ ↦ hV.apply_mem X _ (hV.bounded.mem X) ψ hψ

/-- The phases `e^{-i s H₀}` preserve the subspace. -/
theorem IsLocalInteraction.phase_mem (hV : IsLocalInteraction h I J 𝒮 𝒞 V v κ₀ a p F) (s : ℝ)
    {ψ : ConfigL2 𝔼 κ} (hψ : ψ ∈ F) : UniformTrotter.phase (fun x ↦ ∑ b, h b x) s ψ ∈ F := by
  have h1 := hV.mulOp_mem (fun r ↦ Real.cos (-(s * r))) 1 (fun _ ↦ Real.abs_cos_le_one _) ψ hψ
  have h2 := hV.mulOp_mem (fun r ↦ Real.sin (-(s * r))) 1 (fun _ ↦ Real.abs_sin_le_one _) ψ hψ
  have h3 := F.add_mem h1 (F.smul_mem Complex.I h2)
  refine (congrArg (· ∈ F) (lp.ext (funext fun x ↦ ?_))).mpr h3
  rw [UniformTrotter.phase_apply, Complex.exp_mul_I]
  change _ = ((Real.cos _ : ℝ) : ℂ) * ψ x + Complex.I * (((Real.sin _ : ℝ) : ℂ) * ψ x)
  rw [Complex.ofReal_cos, Complex.ofReal_sin]
  ring

end Local

/-- The unperturbed states of a band and what is needed of them: they are supported on the
configurations that differ from `p` on the sets `A_i`, the interaction `T` has no elements between
them and none in the state `1_p`. -/
structure IsSilent {𝔼 κ ι : Type*} [Fintype 𝔼] (T : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (p : 𝔼 → κ)
    (u : ι → ConfigL2 𝔼 κ) (A : ι → Finset 𝔼) : Prop where
  excited : ∀ i x, u i x ≠ 0 → excitedSites p x = A i
  vacuum : ⟪(ketL2 p : ConfigL2 𝔼 κ), T (ketL2 p)⟫_ℂ = 0
  inner : ∀ i j, ⟪u i, T (u j)⟫_ℂ = 0

/-- The decay factor between two of the states. -/
def bandDecay {𝔼 ι : Type*} [Fintype 𝔼] [DecidableEq 𝔼] (𝒮 : Set (Finset 𝔼)) (κ₀ : ℝ)
    (A : ι → Finset 𝔼) (i j : ι) : ℝ :=
  Real.exp (-(κ₀ / 2 * ((coverSize 𝒮 (A i ∪ A j) : ℝ) - coverSize 𝒮 (A i))))

/-- **The states that local operators create from the state `Ω`** have with the vectors `Φ_i` the
scalar products of the unperturbed states, up to one factor `ζ` and an error of the size `a` that
decays exponentially. The operators are self-adjoint, in `𝒞_X`, with the norm at most `m` and the
bound `α` relative to the energy. -/
def HasCreatedStates {𝔼 κ B ι : Type*} [Fintype 𝔼] [DecidableEq 𝔼] [Fintype B]
    (h : B → (𝔼 → κ) → ℝ) (I : B → Finset 𝔼) (J : ℝ) (𝒮 : Set (Finset 𝔼))
    (𝒞 : Finset 𝔼 → Submodule ℂ (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)) (κ₀ a K m : ℝ) (p : 𝔼 → κ)
    (u Φ : ι → ConfigL2 𝔼 κ) (A : ι → Finset 𝔼) (Ω : ConfigL2 𝔼 κ) : Prop :=
  ∃ ζ : ℂ, 1 / 2 ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ 1 ∧ ∀ X : Finset 𝔼, X.Nonempty → X ∈ 𝒮 → ∀ T ∈ 𝒞 X,
    IsSelfAdjoint T → ‖T‖ ≤ m → ∀ α : ℝ, 0 ≤ α → HasEnergyColumn h I J X T α → ∀ i,
      ‖⟪Φ i, T Ω⟫_ℂ - ζ * ⟪u i, T (ketL2 p)⟫_ℂ‖ ≤
        a * Real.exp (-(κ₀ / 2 * (coverSize 𝒮 (X ∪ A i) : ℝ))) *
          (K * (Real.exp (κ₀ * X.card) * (α * J)) + 1)

theorem HasCreatedStates.mono {𝔼 κ B ι : Type*} [Fintype 𝔼] [DecidableEq 𝔼] [Fintype B]
    {h : B → (𝔼 → κ) → ℝ} {I : B → Finset 𝔼} {J : ℝ} {𝒮 : Set (Finset 𝔼)}
    {𝒞 : Finset 𝔼 → Submodule ℂ (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)} {κ₀ a K K' m : ℝ} {p : 𝔼 → κ}
    {u Φ : ι → ConfigL2 𝔼 κ} {A : ι → Finset 𝔼} {Ω : ConfigL2 𝔼 κ} (hJ : 0 ≤ J) (ha : 0 ≤ a)
    (hK : K ≤ K') (hc : HasCreatedStates h I J 𝒮 𝒞 κ₀ a K m p u Φ A Ω) :
    HasCreatedStates h I J 𝒮 𝒞 κ₀ a K' m p u Φ A Ω := by
  obtain ⟨ζ, h1, h2, H⟩ := hc
  refine ⟨ζ, h1, h2, fun X hX hX' T hT hTs hTm α hα hc i ↦
    (H X hX hX' T hT hTs hTm α hα hc i).trans ?_⟩
  gcongr

/-- The same states, for a smaller bound of the operators. -/
theorem HasCreatedStates.mono_norm {𝔼 κ B ι : Type*} [Fintype 𝔼] [DecidableEq 𝔼] [Fintype B]
    {h : B → (𝔼 → κ) → ℝ} {I : B → Finset 𝔼} {J : ℝ} {𝒮 : Set (Finset 𝔼)}
    {𝒞 : Finset 𝔼 → Submodule ℂ (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)} {κ₀ a K m m' : ℝ} {p : 𝔼 → κ}
    {u Φ : ι → ConfigL2 𝔼 κ} {A : ι → Finset 𝔼} {Ω : ConfigL2 𝔼 κ}
    (hc : HasCreatedStates h I J 𝒮 𝒞 κ₀ a K m p u Φ A Ω) (hm : m' ≤ m) :
    HasCreatedStates h I J 𝒮 𝒞 κ₀ a K m' p u Φ A Ω := by
  obtain ⟨ζ, h1, h2, H⟩ := hc
  exact ⟨ζ, h1, h2, fun X hX hX' T hT hTs hTm ↦ H X hX hX' T hT hTs (hTm.trans hm)⟩

/-- **The frame of a band without a first order.** The matrix elements of the Hamiltonian `k` of the
band are those of a number, up to the second order, and the second order is
`LGT.PatternGap.secondForm`, up to the third. -/
theorem exists_silent_frame {κ₀ : ℝ} (hκ : 0 < κ₀) {y δ : ℝ} (hy : 0 < y) (hδ : 0 < δ) :
    ∃ a₂ C K₂ : ℝ, 0 < a₂ ∧ 0 < C ∧ 0 < K₂ ∧ ∀ m : ℝ, 0 ≤ m →
      ∀ {𝔼 κ B : Type*} [Fintype 𝔼] [DecidableEq 𝔼]
      [Fintype B] {h : B → (𝔼 → κ) → ℝ} {I : B → Finset 𝔼} {J : ℝ} {𝒮 : Set (Finset 𝔼)}
      {𝒞 : Finset 𝔼 → Submodule ℂ (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)}
      {V : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {v : Finset 𝔼 → ℝ} {a : ℝ} {p : 𝔼 → κ}
      {F : Submodule ℂ (ConfigL2 𝔼 κ)}, IsLocalInteraction h I J 𝒮 𝒞 V v κ₀ a p F → a ≤ a₂ →
      a ≤ 1 → (∀ x, ∑ b, h b x = J * y ∨ J * δ ≤ |∑ b, h b x - J * y|) →
      ∀ {ι : Type*} {u : ι → ConfigL2 𝔼 κ} {A : ι → Finset 𝔼} {γ : ℝ},
      IsUnperturbedBand F (fun x ↦ ∑ b, h b x) p u (J * y) γ → IsSilent (∑ X, V X) p u A →
      ∃ (Z k : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (E₁ : ℝ),
        star Z * Z = bandCut (fun x ↦ ∑ b, h b x) (J * y) ∧
        bandCut (fun x ↦ ∑ b, h b x) (J * y) * k = k ∧
        (∀ ψ ∈ F, Z ψ ∈ F) ∧ (∀ ψ ∈ F, k ψ ∈ F) ∧
        (∀ ψ x, ((∑ b, h b x : ℝ) : ℂ) * Z ψ x + (∑ X, V X) (Z ψ) x = Z (k ψ) x) ∧
        |level F (fun x ↦ ∑ b, h b x) (∑ X, V X) 0 - E₁| ≤ J * a ^ 3 ∧
        ‖k - ((E₁ + J * y : ℝ) : ℂ) • bandCut (fun x ↦ ∑ b, h b x) (J * y)‖ ≤
          4 * ((J * y + J) * (C * a)) ∧
        ((∀ x, (∀ b, h b x = 0) → x = p) → ∀ Ω : ConfigL2 𝔼 κ, ‖Ω‖ = 1 →
          (∀ x, ((∑ b, h b x : ℝ) : ℂ) * Ω x + (∑ X, V X) Ω x =
            level F (fun x ↦ ∑ b, h b x) (∑ X, V X) 0 * Ω x) →
          HasCreatedStates h I J 𝒮 𝒞 κ₀ a K₂ m p u (fun i ↦ Z (u i)) A Ω) ∧
        ∀ i j, ‖⟪u i, (k - ((E₁ + J * y : ℝ) : ℂ) •
          bandCut (fun x ↦ ∑ b, h b x) (J * y)) (u j)⟫_ℂ‖ ≤
            K₂ * (J * a ^ 2) * bandDecay 𝒮 κ₀ A i j ∧
          ‖secondForm (fun x ↦ ∑ b, h b x) (J * y) (∑ X, V X) p (u i) (u j)‖ ≤
            K₂ * (J * a ^ 2) * bandDecay 𝒮 κ₀ A i j ∧
          ‖⟪u i, (k - ((E₁ + J * y : ℝ) : ℂ) • bandCut (fun x ↦ ∑ b, h b x) (J * y)) (u j)⟫_ℂ -
            secondForm (fun x ↦ ∑ b, h b x) (J * y) (∑ X, V X) p (u i) (u j)‖ ≤
              K₂ * (J * a ^ 3) * bandDecay 𝒮 κ₀ A i j := by
  obtain ⟨a₀, C, C₂, ha₀, hC, hC₂, H⟩ := exists_local_band hκ
  set Λ : ℝ := (y + 1) * (1 + (y + 1) / δ) with hΛ
  have hΛ0 : 0 < Λ := by positivity
  set a₂ : ℝ := min a₀ (1 / (16 * Λ * C)) with ha₂
  have ha₂0 : 0 < a₂ := by positivity
  set K₀ : ℝ := (4 * ((y + 1) * (C * a₂)) + C₂ * ((y + 1) * (Λ ^ 2 * a₂ ^ 3))) / a₂ ^ 2 with hK₀
  have hK₀0 : 0 < K₀ := by positivity
  refine ⟨a₂, C, K₀ + C₂ * ((y + 1) * Λ ^ 2) + 11 * Λ * C, ha₂0, hC, by positivity, ?_⟩
  intro m hm 𝔼 κ B _ _ _ h I J 𝒮 𝒞 V v a p F hV hal ha1 hgap ι u A γ hu hA
  have hJ := hV.pos
  have ha0 := hV.size_pos
  -- the theorem on the band for a family of an admissible size
  have hΛ1 : (J * y + J) / J * (1 + (J * y + J) / (J * δ)) = Λ := by rw [hΛ]; field_simp
  have key : ∀ {V' : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {v' : Finset 𝔼 → ℝ} {a' : ℝ},
      IsLocalInteraction h I J 𝒮 𝒞 V' v' κ₀ a' p F → a' ≤ a₂ → _ := fun {V' v' a'} hV' hal' ↦
    H (V := V') (v := v') (a := a') hJ hV'.eq_zero_or_le hV'.nonempty hV'.congr hV'.isPatternSpace
      hV'.local_mem hV'.union_mem hV'.mem_class hV'.bounded hV'.isSelfAdjoint hV'.weight
      hV'.size_pos (hal'.trans (min_le_left _ _)) (p := p) (F := F) (ε₀ := J * y) (δ := J * δ)
      hV'.vacuum hV'.isClosed hu.vacuum_mem hV'.apply_mem hV'.mulOp_mem (by positivity)
      (by positivity) hgap (by
        have h1 : a' ≤ 1 / (16 * Λ * C) := hal'.trans (min_le_right _ _)
        rw [le_div_iff₀ (by positivity)] at h1
        calc _ = 16 * ((J * y + J) / J * (1 + (J * y + J) / (J * δ)) * (C * a')) := by ring
          _ = a' * (16 * Λ * C) := by rw [hΛ1]; ring
          _ ≤ 1 := h1) m hm
  have hue : ∀ i x, u i x ≠ 0 → ∑ b, h b x = J * y ∧ excitedSites p x = A i := fun i x hx ↦
    ⟨hu.energy i x hx, hA.excited i x hx⟩
  have he0 : ∀ i j, 0 < bandDecay 𝒮 κ₀ A i j := fun i j ↦ Real.exp_pos _
  -- the second order is quadratic
  have hsec : ∀ i j, ‖secondForm (fun x ↦ ∑ b, h b x) (J * y) (∑ X, V X) p (u i) (u j)‖ ≤
      J * K₀ * a ^ 2 * bandDecay 𝒮 κ₀ A i j := fun i j ↦ by
    set s : ℝ := a₂ / a with hs
    have hs0 : 0 < s := by positivity
    have hsa : s * a = a₂ := by rw [hs]; field_simp
    obtain ⟨-, k', E', -, -, -, -, -, -, -, -, -, h10, h11, -⟩ :=
      key (hV.ofReal_smul hs0) hsa.le
    have h12 := h10 _ _ (u i) (u j) (hA.excited i) (hA.excited j)
    have h13 := h11 _ _ (u i) (u j) (hue i) (hue j)
    rw [← Finset.smul_sum, secondForm_smul, firstForm, hA.inner, hA.vacuum, zero_mul, sub_zero,
      mul_zero, zero_add, sub_zero] at h13
    rw [hu.orthonormal.1, hu.orthonormal.1, mul_one, mul_one, hsa] at h12 h13
    rw [hΛ1] at h13
    set e := bandDecay 𝒮 κ₀ A i j with he
    have h14 : s ^ 2 * ‖secondForm (fun x ↦ ∑ b, h b x) (J * y) (∑ X, V X) p (u i) (u j)‖ ≤
        4 * ((J * y + J) * (C * a₂)) * e + C₂ * ((J * y + J) * (Λ ^ 2 * a₂ ^ 3)) * e := by
      have h16 : s ^ 2 * ‖secondForm (fun x ↦ ∑ b, h b x) (J * y) (∑ X, V X) p (u i) (u j)‖ =
          ‖(s : ℂ) ^ 2 *
            secondForm (fun x ↦ ∑ b, h b x) (J * y) (∑ X, V X) p (u i) (u j)‖ := by
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hs0.le]
      rw [h16]
      exact (norm_le_norm_add_norm_sub _ _).trans (add_le_add h12 h13)
    rw [← le_div_iff₀' (by positivity)] at h14
    refine h14.trans (le_of_eq ?_)
    rw [hK₀, hs]
    field_simp
  obtain ⟨Z, k, E₁, hZ, -, hk, -, hZF, hkF, hH, hE₁, hkn, -, hks, hcr⟩ := key hV hal
  refine ⟨Z, k, E₁, hZ, hk, hZF, hkF, hH, hE₁, hkn, fun hpu Ω hΩ hΩE ↦ ?_, fun i j ↦ ?_⟩
  · obtain ⟨ζ, z1, z2, z3⟩ := hcr hpu Ω hΩ hΩE
    refine ⟨ζ, z1, z2, fun X hX hX' T hT hTs hTm α hα hc i ↦ ?_⟩
    have hQu : bandCut (fun x ↦ ∑ b, h b x) (J * y) (u i) = u i := lp.ext (funext fun x ↦ by
      rw [bandCut_apply]
      split_ifs with h1
      · rfl
      · by_contra h0
        exact h1 (hu.energy i x (Ne.symm h0)))
    have z4 := z3 X hX hX' T hT hTs hTm α hα hc (A i) (u i) hQu (hA.excited i)
    rw [hu.orthonormal.1, mul_one, hΛ1] at z4
    refine z4.trans ?_
    have z5 : 11 * Λ * C ≤ K₀ + C₂ * ((y + 1) * Λ ^ 2) + 11 * Λ * C :=
      le_add_of_nonneg_left (by positivity)
    gcongr
  have h2 := hks _ _ (u i) (u j) (hue i) (hue j)
  rw [hu.orthonormal.1, hu.orthonormal.1, mul_one, mul_one, hΛ1] at h2
  have he := he0 i j
  have h8 : C₂ * ((J * y + J) * (Λ ^ 2 * a ^ 3)) = C₂ * ((y + 1) * Λ ^ 2) * (J * a ^ 3) := by ring
  have h9 : J * K₀ * a ^ 2 = K₀ * (J * a ^ 2) := by ring
  refine ⟨?_, (hsec i j).trans ?_, h2.trans ?_⟩
  rotate_left
  · rw [h9]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by rw [add_assoc]; exact le_add_of_nonneg_right (by positivity)) (by positivity)) he.le
  · rw [h8]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      ((le_add_of_nonneg_left hK₀0.le).trans (le_add_of_nonneg_right (by positivity)))
      (by positivity)) he.le
  refine (norm_le_norm_add_norm_sub' _ _).trans ((add_le_add (hsec i j) h2).trans ?_)
  have h5 : a ^ 3 ≤ a ^ 2 := pow_le_pow_of_le_one ha0.le ha1 (by norm_num)
  have h6 : C₂ * ((J * y + J) * (Λ ^ 2 * a ^ 3)) ≤ C₂ * ((J * y + J) * (Λ ^ 2 * a ^ 2)) := by
    gcongr
  have h7 := mul_le_mul_of_nonneg_right h6 (he0 i j).le
  refine (add_le_add_right h7 _).trans ?_
  have h10 : 0 ≤ 11 * Λ * C * (J * a ^ 2) * bandDecay 𝒮 κ₀ A i j := by positivity
  calc _ = (K₀ + C₂ * ((y + 1) * Λ ^ 2)) * (J * a ^ 2) * bandDecay 𝒮 κ₀ A i j := by ring
    _ ≤ _ := by linarith

/-- A statement without the choice, taken out of the choice. -/
private theorem and_forall_of_forall_exists {α β : Type*} {P : α → β → Prop} {A : Prop}
    {Q : ℝ → α → β → Prop} (h : ∀ m : ℝ, 0 ≤ m → ∃ x y, P x y ∧ A ∧ Q m x y) :
    A ∧ ∀ m : ℝ, 0 ≤ m → ∃ x y, P x y ∧ Q m x y := by
  refine ⟨?_, fun m hm ↦ ?_⟩
  · obtain ⟨-, -, -, h1, -⟩ := h 0 le_rfl
    exact h1
  · obtain ⟨x, y, h1, -, h2⟩ := h m hm
    exact ⟨x, y, h1, h2⟩

universe u₁ u₂ u₃ u₄

/-- **The isolated bands without a first order**, for interactions of a size `a ≤ a₁`, with the
constant `K` in all errors. See `LGT.PatternGap.exists_band_of_first_order_eq_zero`. -/
def HasSilentBands (κ₀ y g δ S a₁ K : ℝ) : Prop :=
  ∀ {𝔼 : Type u₁} {κ : Type u₂} {B : Type u₃} [Fintype 𝔼] [DecidableEq 𝔼]
    [Fintype B] {h : B → (𝔼 → κ) → ℝ} {I : B → Finset 𝔼} {J : ℝ} {𝒮 : Set (Finset 𝔼)}
    {𝒞 : Finset 𝔼 → Submodule ℂ (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)}
    {V : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {v : Finset 𝔼 → ℝ} {a : ℝ} {p : 𝔼 → κ}
    {F : Submodule ℂ (ConfigL2 𝔼 κ)} {d' : (𝔼 → κ) → ℝ} {Sc : Set (𝔼 → κ)},
    IsLocalInteraction h I J 𝒮 𝒞 V v κ₀ a p F → a ≤ a₁ →
    Tendsto d' cofinite atTop → (∀ x ∈ Sc, d' x = ∑ b, h b x) → (∀ ψ ∈ F, ∀ x ∉ Sc, ψ x = 0) →
    (∀ x, ∑ b, h b x = J * y ∨ J * δ ≤ |∑ b, h b x - J * y|) →
    ∀ {ι : Type u₄} [Fintype ι] [DecidableEq ι] {m : ℕ} {u : ι → ConfigL2 𝔼 κ} {A : ι → Finset 𝔼},
    Fintype.card ι = m → IsUnperturbedBand F (fun x ↦ ∑ b, h b x) p u (J * y) (J * (y + g)) →
    IsSilent (∑ X, V X) p u A → (∀ i, ∑ j, bandDecay 𝒮 κ₀ A i j ≤ S) →
    ∃ (Ψ : Fin (m + 1) → ConfigL2 𝔼 κ) (E : Fin (m + 1) → ℝ),
      (∀ k, k ≠ 0 → |E k - (E 0 + J * y)| ≤ K * (J * a ^ 2)) ∧ ∀ m₀ : ℝ, 0 ≤ m₀ →
      ∃ (Φ : ι → ConfigL2 𝔼 κ) (t : Matrix ι ι ℂ),
      IsIsolatedBand F (fun x ↦ ∑ b, h b x) (∑ X, V X) Ψ E Φ t
        (E 0 + (1 - K * a) * (J * (y + g))) ∧
      ((∀ x, (∀ b, h b x = 0) → x = p) →
        HasCreatedStates h I J 𝒮 𝒞 κ₀ a K m₀ p u Φ A (Ψ 0)) ∧
      ∀ i j, ‖t i j - if i = j then ((E 0 + J * y : ℝ) : ℂ) else 0‖ ≤
          K * (J * a ^ 2) * bandDecay 𝒮 κ₀ A i j ∧
        ‖secondForm (fun x ↦ ∑ b, h b x) (J * y) (∑ X, V X) p (u i) (u j)‖ ≤
          K * (J * a ^ 2) * bandDecay 𝒮 κ₀ A i j ∧
        ‖t i j - (if i = j then ((E 0 + J * y : ℝ) : ℂ) else 0) -
          secondForm (fun x ↦ ∑ b, h b x) (J * y) (∑ X, V X) p (u i) (u j)‖ ≤
            K * (J * a ^ 3) * bandDecay 𝒮 κ₀ A i j

/-- **An isolated band without a first order.** Let `V` be a local interaction of the size `a` above
the pattern `p`, on the subspace `F` (`LGT.PatternGap.IsLocalInteraction`). Let `d'` tend to
infinity and agree with `H₀ = ∑_b h_b` on a set of configurations that supports the functions in
`F`. Let the `u_i`, `m` in number, be a band of `H₀` with the energy `J y` below `J (y + g)`, let
`J δ` be a lower bound of the distance of `J y` from the other values of `H₀`, and let the sums of
the decay factors be at most `S`. Let the interaction have no matrix elements between the `u_i`, and
none in the state `1_p`. For `a ≤ a₁` there is an isolated band
`LGT.PatternGap.IsIsolatedBand` above the simple ground state `Ψ_0`, and
`|E_k - E_0 - J y| ≤ K J a²` for `k = 1, …, m`. The matrix of `H` in the band is `E_0 + J y` up to
elements of the size `K J a²` with an exponential decay, and these are the second order
`LGT.PatternGap.secondForm` up to `K J a³`. The numbers `a₁` and `K` depend on `κ₀`,
`y`, `g`, `δ` and `S` only. The eigenvectors do not depend on the bound `m₀` of the local operators,
but the frame `Φ` may. -/
theorem exists_band_of_first_order_eq_zero {κ₀ : ℝ} (hκ : 0 < κ₀) {y g δ S : ℝ} (hy : 0 < y)
    (hg : 0 < g) (hδ : 0 < δ) (hS : 0 ≤ S) :
    ∃ a₁ K : ℝ, 0 < a₁ ∧ 0 < K ∧ HasSilentBands.{u₁, u₂, u₃, u₄} κ₀ y g δ S a₁ K := by
  obtain ⟨a₂, C, K₀, ha₂, hC, hK₀, H⟩ := exists_silent_frame hκ hy hδ
  obtain ⟨a₀', C', ha₀', hC', hCa', H'⟩ := exists_levels hκ
  set K₂ : ℝ := K₀ + 1 with hK₂
  have hK₂0 : 0 < K₂ := by positivity
  set K : ℝ := K₂ * (S + 1) + C' with hK
  refine ⟨min (min a₂ a₀') (min 1 (min y g / (2 * (1 + 4 * (y + 1) * C + C' * (y + g))))), K,
    by positivity, by positivity, ?_⟩
  intro 𝔼 κ B _ _ _ h I J 𝒮 𝒞 V v a p F d' Sc hV ha hd' hdd hFS hgap ι _ _ m u A
    hm hu hA hsum
  have hJ := hV.pos
  have ha0 := hV.size_pos
  have ha1 : a ≤ 1 := ha.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hal' : a ≤ a₀' := ha.trans ((min_le_left _ _).trans (min_le_right _ _))
  obtain ⟨n1, n2, n3⟩ := silent_band_bounds hy hg hJ hC hC' ha0 ha1
    (ha.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have HZ := fun m₀ hm₀ ↦
    H m₀ hm₀ hV (ha.trans ((min_le_left _ _).trans (min_le_left _ _))) ha1 hgap hu hA
  have hlev := fun k ↦ H' hJ hV.eq_zero_or_le hV.nonempty hV.isPatternSpace hV.bounded
    hV.isSelfAdjoint hV.weight ha0.le hal' hV.vacuum hV.isClosed hu.vacuum_mem hV.apply_mem k
  have hd0 := hV.nonneg
  have hTs := hV.sum_isSelfAdjoint
  have hTF : ∀ ψ ∈ F, (∑ X, V X) ψ ∈ F := fun ψ hψ ↦ hV.sum_apply_mem hψ
  have hFph : ∀ s, ∀ ψ ∈ F, UniformTrotter.phase (fun x ↦ ∑ b, h b x) s ψ ∈ F :=
    fun s ψ hψ ↦ hV.phase_mem s hψ
  have := hV.isClosed.completeSpace_coe
  set d : (𝔼 → κ) → ℝ := fun x ↦ ∑ b, h b x with hd
  generalize (∑ X, V X) = T at *
  clear H H' hV
  -- the levels
  let ex := Fintype.equivFinOfCardEq hm
  have hu' : IsUnperturbedBand F d p (u ∘ ex.symm) (J * y) (J * (y + g)) :=
    { hu with
      mem := fun i ↦ hu.mem _
      orthonormal := hu.orthonormal.comp _ ex.symm.injective
      energy := fun i ↦ hu.energy _
      le_energy := fun w hw hwp hwu ↦ hu.le_energy w hw hwp fun i ↦ by simpa using hwu (ex i) }
  have hJy : 0 < J * y := by positivity
  obtain ⟨hne, -, -, habove⟩ := hu'.levels hd0 hJy
    (mul_le_mul_of_nonneg_left (by linarith) hJ.le)
  obtain ⟨Ψ, hΨF, hΨ, hΨE, hΨg⟩ := exists_eigenvectors_level (K := F) (d := d) (T := T) (m := 0)
    (B := fun M : ℕ ↦ {x | d' x ≤ M}) hd0 hd' hdd hFS hTs hTF hFph
    (fun M ↦ by
      have h1 := eventually_cofinite.1 (hd'.eventually_gt_atTop (M : ℝ))
      simpa only [not_lt] using h1)
    (fun M M' h x (hx : _ ≤ (M : ℝ)) ↦ show _ ≤ (M' : ℝ) from hx.trans (Nat.cast_le.2 h))
    (fun x ↦ exists_nat_ge (d' x)) (n := m + 1)
    fun j hj ↦ levelBounds_nonempty (hne j (Nat.lt_succ_iff.1 hj))
  set E : Fin (m + 1) → ℝ := fun k ↦ level F d T k with hE
  have hCa : C' * a ≤ 1 / 4 := (mul_le_mul_of_nonneg_left hal' hC').trans hCa'
  have hγ : ∀ w ∈ F, ∀ z : ConfigL2 𝔼 κ, (∀ x, z x = d x * w x + T w x) →
      (∀ k, ⟪Ψ k, w⟫_ℂ = 0) →
        (E 0 + (1 - C' * a) * (J * (y + g))) * ‖w‖ ^ 2 ≤ (⟪w, z⟫_ℂ).re := by
    intro w hw z hz hwΨ
    by_cases hw0 : w = 0
    · rw [hw0]; simp
    have h1 := levelBounds_nonempty_of_eigen hΨF hΨ hΨE hw hw0 hwΨ hz
    have h2 := (abs_le.1 (hlev (m + 1) h1)).1
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) (hΨg w hw hwΨ z hz)
    have h3 := mul_le_mul_of_nonneg_left (habove h1) (by linarith : 0 ≤ 1 - C' * a)
    change level _ _ _ 0 + _ ≤ _
    linarith
  -- the frame
  refine ⟨Ψ, E, and_forall_of_forall_exists fun m₀ hm₀ ↦ ?_⟩
  obtain ⟨Z, k, E₁, hZ, hk, hZF, hkF, hH, hE₁, hkn, hcr, hks⟩ := HZ m₀ hm₀
  set Q := bandCut d (J * y) with hQ
  have hQu : ∀ i, Q (u i) = u i := fun i ↦ lp.ext (funext fun x ↦ by
    rw [hQ, bandCut_apply]
    split_ifs with h1
    · rfl
    · by_contra h0
      exact h1 (hu.energy i x (Ne.symm h0)))
  have huc : ∀ w ∈ F, Q w = w → (∀ i, ⟪u i, w⟫_ℂ = 0) → w = 0 := fun w hw hQw hwu ↦ by
    have hwx : ∀ x, w x ≠ 0 → d x = J * y := fun x hx ↦ by
      by_contra h1
      refine hx ?_
      rw [← hQw, hQ, bandCut_apply, ite_eq_right h1]
    refine lp.ext (funext fun x ↦ ?_)
    by_contra hx
    have hwp : w p = 0 := by
      by_contra h1
      have h2 := hwx p h1
      rw [hu.energy_vacuum] at h2
      exact hJy.ne h2
    have h1 := hu.le_energy w hw hwp hwu x hx
    rw [hwx x hx] at h1
    have h2 : 0 < J * g := by positivity
    linarith
  obtain ⟨hΦ, ht, hHΦ⟩ := exists_hopping_matrix hTs hZ hk hH hkF hu.mem hu.orthonormal hQu huc
  have hΦcard : Module.finrank ℂ (Submodule.span ℂ (Set.range fun i ↦ Z (u i))) = m := by
    rw [finrank_span_eq_card hΦ.linearIndependent, hm]
  have : FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun i ↦ Z (u i))) :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  have hE₁' := abs_le.1 (show |E 0 - E₁| ≤ J * a ^ 3 from hE₁)
  have hspan := eq_span_of_gap (E := E) (ε := E₁ + J * y) (r := 4 * ((J * y + J) * (C * a))) hTs hΨF
    hΨ hΨE hγ (Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact hZF _ (hu.mem i))) hΦcard
    (fun v hv ↦ exists_energy_of_mem_span hTs hZ hk hH hkF hu.mem hu.orthonormal hQu huc hkn hv)
    (by positivity) (by linarith) (by
      have h1 : (1 - C' * a) * (J * (y + g)) = J * y + J * g - C' * a * (J * (y + g)) := by ring
      rw [h1]
      linarith)
  -- the matrix elements
  have he0 : ∀ i j, 0 < bandDecay 𝒮 κ₀ A i j := fun i j ↦ Real.exp_pos _
  have hdiff : ∀ i j, ⟪u i, k (u j)⟫_ℂ - (if i = j then ((E 0 + J * y : ℝ) : ℂ) else 0) =
      ⟪u i, (k - ((E₁ + J * y : ℝ) : ℂ) • Q) (u j)⟫_ℂ +
        if i = j then ((E₁ - E 0 : ℝ) : ℂ) else 0 := fun i j ↦ by
    change _ = ⟪u i, k (u j) - ((E₁ + J * y : ℝ) : ℂ) • Q (u j)⟫_ℂ + _
    rw [hQu, inner_sub_right, inner_smul_right, orthonormal_iff_ite.1 hu.orthonormal i j]
    split_ifs
    · push_cast
      ring
    · ring
  have hdiag : ∀ i j, ‖(if i = j then ((E₁ - E 0 : ℝ) : ℂ) else 0)‖ ≤
      J * a ^ 3 * bandDecay 𝒮 κ₀ A i j := fun i j ↦ by
    split_ifs with hij
    · have h4 : bandDecay 𝒮 κ₀ A i j = 1 := by
        rw [bandDecay, hij, Finset.union_self, sub_self, mul_zero, neg_zero, Real.exp_zero]
      rw [h4, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
      exact hE₁
    · rw [norm_zero]
      have := he0 i j
      positivity
  have hent : ∀ i j, ‖⟪u i, k (u j)⟫_ℂ - if i = j then ((E 0 + J * y : ℝ) : ℂ) else 0‖ ≤
      K₂ * (J * a ^ 2) * bandDecay 𝒮 κ₀ A i j := fun i j ↦ by
    rw [hdiff]
    refine (norm_add_le _ _).trans ((add_le_add (hks i j).1 ((hdiag i j).trans
      (mul_le_mul_of_nonneg_right n3 (he0 i j).le))).trans (le_of_eq ?_))
    rw [hK₂]
    ring
  have hent₃ : ∀ i j, ‖⟪u i, k (u j)⟫_ℂ - (if i = j then ((E 0 + J * y : ℝ) : ℂ) else 0) -
      secondForm d (J * y) T p (u i) (u j)‖ ≤ K₂ * (J * a ^ 3) * bandDecay 𝒮 κ₀ A i j :=
    fun i j ↦ by
      rw [hdiff, add_sub_right_comm]
      refine (norm_add_le _ _).trans ((add_le_add (hks i j).2.2 (hdiag i j)).trans (le_of_eq ?_))
      rw [hK₂]
      ring
  have hK₂K : K₂ ≤ K := by
    rw [hK]
    nlinarith
  refine ⟨fun i ↦ Z (u i), _,
    { mem := hΨF
      orthonormal := hΨ
      eigen := hΨE
      gap := fun w hw hwΨ z hz ↦ (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)).trans
        (hγ w hw z hz hwΨ)
      frame_mem := fun i ↦ hZF _ (hu.mem i)
      frame_orthonormal := hΦ
      span_eq := hspan
      hopping := hHΦ
      isHermitian := ht }, fun k hk ↦ ?_,
    fun hpu ↦ (hcr hpu (Ψ 0) (hΨ.1 0) (hΨE 0)).mono hJ.le ha0.le (le_trans ?_ hK₂K),
    fun i j ↦ ⟨(hent i j).trans ?_, (hks i j).2.1.trans ?_, (hent₃ i j).trans ?_⟩⟩
  · have h1 : C' ≤ K := by rw [hK]; exact le_add_of_nonneg_left (by positivity)
    gcongr
  · have h1 : Ψ k ∈ Submodule.span ℂ (Set.range fun i ↦ Z (u i)) := by
      rw [hspan]
      obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 hk
      exact Submodule.subset_span ⟨j, rfl⟩
    refine abs_eigenvalue_sub_le hΦ hHΦ (fun i ↦ ?_) h1 (hΨ.ne_zero k) (hΨE k)
    refine (Finset.sum_le_sum fun j _ ↦ hent i j).trans ?_
    rw [← Finset.mul_sum]
    calc _ ≤ K₂ * (J * a ^ 2) * S := mul_le_mul_of_nonneg_left (hsum i) (by positivity)
      _ = K₂ * S * (J * a ^ 2) := by ring
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [hK]
        nlinarith
  · rw [hK₂]; linarith
  · have := he0 i j
    gcongr
  · have := he0 i j
    gcongr
    exact (le_add_of_nonneg_right zero_le_one).trans hK₂K
  · have := he0 i j
    gcongr

end PatternGap

end LGT

end
