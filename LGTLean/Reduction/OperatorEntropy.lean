/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.LocalOperatorEntropy
import LGTLean.Reduction.BoxEntropy
import LGTLean.Reduction.SiteEnergyEntropy

/-!
# The entropy of a set of sites after a local operator, with any number of states of a site

The facts of `LGTLean/Net/LocalOperatorEntropy.lean` for sites with any number of states and the
entropy `LGT.BoxEntropy.configEntropy`, without a cutoff. For a vector `y` that is not normalized
this is `‖y‖²` times the entropy of the normalized vector.

* `LGT.BoxEntropy.configEntropy_apply_le`: an operator `D` on the sites `S` multiplies the entropy
  of a set of sites that is disjoint from `S` by at most `‖D‖²`.
* `LGT.BoxEntropy.configEntropy_compl`, `LGT.BoxEntropy.configEntropy_union_le`: complementary sets
  have the same entropy, and the entropy is subadditive.
* `LGT.BoxEntropy.configEntropy_le_of_energy`: the entropy of the sites of `B` is at most the mean
  energy of these sites and `‖y‖² |B| log z`, `z` a bound of the partition functions of a site.
* `LGT.BoxEntropy.configEntropy_sum_le`: the entropy of a sum of vectors with weights.

The file mentions no gauge theory and belongs in QICLean.
-/

open ManyBody LGT.FluxTail Filter Topology Matrix
open scoped lp ENNReal Matrix.Norms.L2Operator

noncomputable section

namespace LGT

namespace SiteEntropy

variable {X Y : Type*}

/-- The entropy is homogeneous of degree two. -/
theorem entanglementEntropy_smul (z : ℂ) (M : X → Y → ℂ) :
    entanglementEntropy (fun x y ↦ z * M x y) =
      ENNReal.ofReal (‖z‖ ^ 2) * entanglementEntropy M := by
  simp only [entanglementEntropy, ENNReal.mul_iSup]
  refine iSup_congr fun k ↦ iSup_congr fun l ↦ iSup_congr fun f ↦ iSup_congr fun g ↦ ?_
  rw [← ENNReal.ofReal_mul (sq_nonneg _), ← weightedEntropy_smul_complex]
  rfl

/-- **Phases of the rows and of the columns do not increase the entropy.** -/
theorem entanglementEntropy_le_of_phases {M M' : X → Y → ℂ} {u : X → ℂ} {w : Y → ℂ}
    (hu : ∀ x, ‖u x‖ ≤ 1) (hw : ∀ y, ‖w y‖ ≤ 1) (h : ∀ x y, M' x y = u x * M x y * w y) :
    entanglementEntropy M' ≤ entanglementEntropy M := by
  refine entanglementEntropy_le fun k l f g ↦ ?_
  have h1 : (Matrix.of fun i j ↦ M' (f i) (g j)) = diagonal (fun i ↦ u (f i)) *
      (Matrix.of fun i j ↦ M (f i) (g j)) * diagonal fun j ↦ w (g j) := by
    ext i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    exact h _ _
  rw [h1]
  refine (ENNReal.ofReal_le_ofReal ((weightedEntropy_mul_le _ ?_).trans
    (weightedEntropy_mul_left_le _ ?_))).trans (ofReal_weightedEntropy_le M f.injective g.injective)
  · rw [l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j ↦ hw _
  · rw [l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j ↦ hu _

/-- **The entropy of a sum with weights.** For `w_j > 0` with sum at most one and vectors of
coefficients `Ω_j` whose finite sections have norm at most `n_j`,
`S(∑_j Ω_j) ≤ ∑_j w_j⁻¹ S(Ω_j) + 2 ∑_j n_j / √w_j + (∑_j n_j² / w_j)²`. -/
theorem entanglementEntropy_sum_le {J : Type*} [Fintype J] {w n : J → ℝ} (hw : ∀ j, 0 < w j)
    (hw1 : ∑ j, w j ≤ 1) (Ω : J → X → Y → ℂ)
    (hΩ : ∀ j (s : Finset (X × Y)), ∑ p ∈ s, ‖Ω j p.1 p.2‖ ^ 2 ≤ n j ^ 2) :
    entanglementEntropy (fun x y ↦ ∑ j, Ω j x y) ≤
      ∑ j, ENNReal.ofReal (w j)⁻¹ * entanglementEntropy (Ω j) +
        ENNReal.ofReal (2 * ∑ j, √((w j)⁻¹ * n j ^ 2) + (∑ j, (w j)⁻¹ * n j ^ 2) ^ 2) := by
  classical
  refine entanglementEntropy_le fun k l f g ↦ ?_
  let M : J → Matrix (Fin k) (Fin l) ℂ := fun j ↦ .of fun i s ↦ Ω j (f i) (g s)
  have htr : ∀ j, (M j * (M j)ᴴ).trace.re = ∑ i, ∑ s, ‖Ω j (f i) (g s)‖ ^ 2 := fun j ↦ by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, conjTranspose_apply,
      Complex.re_sum, Complex.star_def, Complex.mul_conj', M, of_apply]
    norm_cast
  have hM : ∀ j, (M j * (M j)ᴴ).trace.re ≤ n j ^ 2 := fun j ↦ by
    have h1 := hΩ j (Finset.univ.map (f.prodMap g))
    rw [Finset.sum_map, Fintype.sum_prod_type] at h1
    exact (htr j).le.trans h1
  have hM0 : ∀ j, 0 ≤ (M j * (M j)ᴴ).trace.re := fun j ↦ by
    rw [htr]
    positivity
  have hle : ∀ j, (w j)⁻¹ * (M j * (M j)ᴴ).trace.re ≤ (w j)⁻¹ * n j ^ 2 := fun j ↦
    mul_le_mul_of_nonneg_left (hM j) (inv_pos.2 (hw j)).le
  have h1 := weightedEntropy_sum_le_of_weights hw hw1 M
  have h2 : (∑ j, M j) = .of fun i s ↦ ∑ j, Ω j (f i) (g s) := by
    ext i s
    simp [M, Matrix.sum_apply]
  rw [h2] at h1
  have h3 : 2 * ∑ j, √((w j)⁻¹ * (M j * (M j)ᴴ).trace.re) +
      (∑ j, (w j)⁻¹ * (M j * (M j)ᴴ).trace.re) ^ 2 ≤
        2 * ∑ j, √((w j)⁻¹ * n j ^ 2) + (∑ j, (w j)⁻¹ * n j ^ 2) ^ 2 := by
    refine add_le_add (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦
      Real.sqrt_le_sqrt (hle j)) zero_le_two) (pow_le_pow_left₀ (Finset.sum_nonneg fun j _ ↦
        mul_nonneg (inv_pos.2 (hw j)).le (hM0 j)) (Finset.sum_le_sum fun j _ ↦ hle j) 2)
  refine (ENNReal.ofReal_le_ofReal (h1.trans (add_le_add le_rfl h3))).trans
    (ENNReal.ofReal_add_le.trans (add_le_add ?_ le_rfl))
  refine (Finset.le_sum_of_subadditive ENNReal.ofReal ENNReal.ofReal_zero.le
    (fun _ _ ↦ ENNReal.ofReal_add_le) _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [ENNReal.ofReal_mul (inv_pos.2 (hw j)).le]
  exact mul_le_mul_right (ofReal_weightedEntropy_le (Ω j) f.injective g.injective) _

end SiteEntropy

namespace BoxEntropy

variable {E κ : Type*} [Fintype E] [DecidableEq E]

omit [Fintype E] in
theorem configEntropy_smul (z : ℂ) (Ω : (E → κ) → ℂ) (B : Finset E) :
    configEntropy (fun k ↦ z * Ω k) B = ENNReal.ofReal (‖z‖ ^ 2) * configEntropy Ω B :=
  SiteEntropy.entanglementEntropy_smul z (splitMatrix Ω B)

omit [Fintype E] in
theorem configEntropy_zero (B : Finset E) : configEntropy (fun _ : E → κ ↦ (0 : ℂ)) B = 0 := by
  have h := configEntropy_smul 0 (fun _ : E → κ ↦ (0 : ℂ)) B
  simpa using h

/-- A property of the entropies of a unit vector that scales holds for all vectors. -/
theorem exists_unit_eq (y : ConfigL2 E κ) (hy : y ≠ 0) :
    ∃ y' : ConfigL2 E κ, ‖y'‖ = 1 ∧ (∀ k, y k = (‖y‖ : ℂ) * y' k) ∧
      ∀ B, configEntropy y B = ENNReal.ofReal (‖y‖ ^ 2) * configEntropy y' B := by
  have h0 : ‖y‖ ≠ 0 := norm_ne_zero_iff.2 hy
  have h1 : ∀ k, y k = (‖y‖ : ℂ) * (((‖y‖ : ℂ)⁻¹ • y : ConfigL2 E κ) k) := fun k ↦ by
    rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ (by exact_mod_cast h0)]
  refine ⟨(‖y‖ : ℂ)⁻¹ • y, norm_smul_inv_norm (𝕜 := ℂ) hy, h1, fun B ↦ ?_⟩
  have h2 := configEntropy_smul (‖y‖ : ℂ) (((‖y‖ : ℂ)⁻¹ • y : ConfigL2 E κ)) B
  rw [Complex.norm_real, norm_norm] at h2
  rw [← h2]
  exact congrArg (configEntropy · B) (funext h1)

/-- **Complementary sets of sites have the same entropy.** -/
theorem configEntropy_compl (y : ConfigL2 E κ) (B : Finset E) :
    configEntropy y Bᶜ = configEntropy y B := by
  classical
  by_cases hy : y = 0
  · subst hy
    exact (configEntropy_zero _).trans (configEntropy_zero _).symm
  obtain ⟨y', hy', -, h⟩ := exists_unit_eq y hy
  rw [h, h]
  congr 1
  refine tendsto_nhds_unique (tendsto_regionEntropy_boxState hy' Bᶜ) ?_
  refine (tendsto_regionEntropy_boxState hy' B).congr fun s ↦ ?_
  rw [regionEntropy_compl]

/-- **The entropy is subadditive.** -/
theorem configEntropy_union_le (y : ConfigL2 E κ) {A B : Finset E} (h : Disjoint A B) :
    configEntropy y (A ∪ B) ≤ configEntropy y A + configEntropy y B := by
  classical
  by_cases hy : y = 0
  · subst hy
    exact (configEntropy_zero _).trans_le zero_le
  obtain ⟨y', hy', -, hS⟩ := exists_unit_eq y hy
  rw [hS, hS, hS, ← mul_add]
  refine mul_le_mul_right ?_ _
  refine le_of_tendsto_of_tendsto (tendsto_regionEntropy_boxState hy' (A ∪ B))
    ((tendsto_regionEntropy_boxState hy' A).add (tendsto_regionEntropy_boxState hy' B)) ?_
  have hn := tendsto_norm_cut_box y'
  rw [hy'] at hn
  filter_upwards [hn.eventually (lt_mem_nhds one_pos)] with s hs
  have hunit : ‖boxState y' s‖ = 1 := by
    rw [← (boxIncl (boxConfig s)).norm_map, boxIncl_boxState]
    exact norm_smul_inv_norm (𝕜 := ℂ) (norm_pos_iff.1 hs)
  exact (ENNReal.ofReal_le_ofReal (regionEntropy_union_le _ _ hunit _ _ h)).trans
    ENNReal.ofReal_add_le

/-- **The Araki–Lieb inequality.** -/
theorem configEntropy_le_union_add (y : ConfigL2 E κ) {A B : Finset E} (h : Disjoint A B) :
    configEntropy y A ≤ configEntropy y (A ∪ B) + configEntropy y B := by
  have h1 : Aᶜ = (A ∪ B)ᶜ ∪ B := by
    ext e
    have he : e ∈ A → e ∉ B := fun he ↦ Finset.disjoint_left.1 h he
    simp only [Finset.mem_compl, Finset.mem_union, not_or]
    tauto
  rw [← configEntropy_compl y A, h1, ← configEntropy_compl y (A ∪ B)]
  exact configEntropy_union_le y (disjoint_compl_left_iff.2 Finset.subset_union_right)

omit [Fintype E] in
/-- **Phases that depend on the states inside of `B` only, or outside of `B` only, do not change the
entropy.** -/
theorem configEntropy_eq_of_phases {Ω Ω' : (E → κ) → ℂ} {B : Finset E} {u w : (E → κ) → ℂ}
    (hu : ∀ k, ‖u k‖ = 1) (hw : ∀ k, ‖w k‖ = 1) (hu' : ∀ k k', (∀ e ∈ B, k e = k' e) → u k = u k')
    (hw' : ∀ k k', (∀ e ∉ B, k e = k' e) → w k = w k') (h : ∀ k, Ω' k = u k * w k * Ω k) :
    configEntropy Ω' B = configEntropy Ω B := by
  have key : ∀ {Ω Ω' : (E → κ) → ℂ} {u w : (E → κ) → ℂ}, (∀ k, ‖u k‖ = 1) → (∀ k, ‖w k‖ = 1) →
      (∀ k k', (∀ e ∈ B, k e = k' e) → u k = u k') → (∀ k k', (∀ e ∉ B, k e = k' e) → w k = w k') →
      (∀ k, Ω' k = u k * w k * Ω k) → configEntropy Ω' B ≤ configEntropy Ω B := by
    intro Ω Ω' u w hu hw hu' hw' h
    rcases isEmpty_or_nonempty (E → κ) with h0 | ⟨⟨k₀⟩⟩
    · exact le_of_eq (congrArg (configEntropy · B) (funext fun k ↦ (h0.false k).elim))
    let g : ({e // e ∈ B} → κ) → ({e // e ∉ B} → κ) → E → κ := fun a b e ↦
      if h : e ∈ B then a ⟨e, h⟩ else b ⟨e, h⟩
    refine SiteEntropy.entanglementEntropy_le_of_phases (u := fun a ↦ u (g a fun e ↦ k₀ e))
      (w := fun b ↦ w (g (fun e ↦ k₀ e) b)) (fun _ ↦ (hu _).le) (fun _ ↦ (hw _).le) fun a b ↦ ?_
    change Ω' (g a b) = _ * Ω (g a b) * _
    rw [h, hu' (g a b) (g a fun e ↦ k₀ e) fun e he ↦ by simp only [g, dite_eq_left he],
      hw' (g a b) (g (fun e ↦ k₀ e) b) fun e he ↦ by simp only [g, dite_eq_right he]]
    ring
  refine (key hu hw hu' hw' h).antisymm (key (u := fun k ↦ (u k)⁻¹) (w := fun k ↦ (w k)⁻¹)
    (fun k ↦ by rw [norm_inv, hu, inv_one]) (fun k ↦ by rw [norm_inv, hw, inv_one])
    (fun k k' h' ↦ congrArg _ (hu' k k' h')) (fun k k' h' ↦ congrArg _ (hw' k k' h')) fun k ↦ ?_)
  have h1 : u k ≠ 0 := norm_ne_zero_iff.1 (by rw [hu]; exact one_ne_zero)
  have h2 : w k ≠ 0 := norm_ne_zero_iff.1 (by rw [hw]; exact one_ne_zero)
  rw [h]
  field_simp

/-- **The entropy of the sites of `B` is bounded by their mean energy.** -/
theorem configEntropy_le_of_energy (y : ConfigL2 E κ) {w : E → κ → ℝ} (hw : ∀ i x, 0 ≤ w i x)
    {z : ℝ} (hz : 1 ≤ z) (B : Finset E) (hs : ∀ i ∈ B, Summable fun x ↦ Real.exp (-(w i x)))
    (hwz : ∀ i ∈ B, ∑' x, Real.exp (-(w i x)) ≤ z) :
    configEntropy y B ≤ ∑ i ∈ B, potentialEnergy (fun x : E → κ ↦ w i (x i)) y +
      ENNReal.ofReal (‖y‖ ^ 2 * (B.card * Real.log z)) := by
  by_cases hy : y = 0
  · subst hy
    exact (configEntropy_zero _).trans_le zero_le
  obtain ⟨y', hy', hyk, hS⟩ := exists_unit_eq y hy
  have h1 := siteEntropy_le_of_energy (ψ := fun _ : Unit ↦ y') (p := fun _ ↦ 1)
    (fun _ ↦ zero_le_one) (fun _ ↦ hy') (by simp) hw hz
    B (by simpa using hs) (by simpa using hwz)
  have h2 : siteEntropy (fun _ : Unit ↦ y') (fun _ ↦ 1) B = configEntropy y' B := by
    have h3 := SiteEntropy.entanglementEntropy_comp
      (fun x (q : ({e // e ∉ B} → κ) × Unit) ↦
        marginalFamily (configSplit κ B) (fun _ : Unit ↦ y') (fun _ ↦ 1) q x)
      (i := id) (j := fun b ↦ (b, ())) Function.injective_id (fun b b' h ↦ congrArg Prod.fst h)
      (fun x hx ↦ absurd ⟨x, rfl⟩ hx) (fun q hq ↦ absurd ⟨q.1, rfl⟩ hq)
    rw [siteEntropy, marginalEntropy, ← h3, configEntropy]
    congr 1
    funext x b
    change ((√(1 : ℝ) : ℝ) : ℂ) * y' _ = _
    rw [Real.sqrt_one, Complex.ofReal_one, one_mul]
    rfl
  have h4 : ∀ i, potentialEnergy (fun x : E → κ ↦ w i (x i)) y =
      ENNReal.ofReal (‖y‖ ^ 2) * potentialEnergy (fun x : E → κ ↦ w i (x i)) y' := fun i ↦ by
    rw [potentialEnergy, potentialEnergy, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun x ↦ ?_
    rw [← ENNReal.ofReal_mul (sq_nonneg _), hyk, norm_mul, Complex.norm_real, norm_norm]
    congr 1
    ring
  rw [h2] at h1
  simp only [tsum_fintype, Finset.univ_unique, Finset.sum_singleton, ENNReal.ofReal_one, one_mul]
    at h1
  rw [hS, ENNReal.ofReal_mul (sq_nonneg _)]
  simp only [h4]
  rw [← Finset.mul_sum, ← mul_add]
  exact mul_le_mul_right h1 _

/-- An operator on `S ⊆ A` multiplies the entropy of `A` by at most the square of its norm. -/
theorem configEntropy_apply_le_of_mem {A : Finset E} {D : ConfigL2 E κ →L[ℂ] ConfigL2 E κ}
    (hD : D ∈ (configNet E κ).region A) {d : ℝ} (hd : 0 < d) (hDd : ‖D‖ ≤ d) (y : ConfigL2 E κ) :
    configEntropy (D y) A ≤ ENNReal.ofReal (d ^ 2) * configEntropy y A := by
  classical
  refine SiteEntropy.entanglementEntropy_le fun k l f g ↦ ?_
  let G : ({e // e ∈ A} → κ) → ({e // e ∉ A} → κ) → E → κ := fun a b e ↦
    if h : e ∈ A then a ⟨e, h⟩ else b ⟨e, h⟩
  have hGA : ∀ a b, ∀ e (he : e ∈ A), G a b e = a ⟨e, he⟩ := fun a b e he ↦ dite_eq_left he
  have hGc : ∀ a b, ∀ e (he : e ∉ A), G a b e = b ⟨e, he⟩ := fun a b e he ↦ dite_eq_right he
  have hGinj : ∀ b, Function.Injective (G · b) := fun b a a' h ↦ funext fun e ↦ by
    have h1 := congrFun h e
    simpa only [hGA _ _ _ e.property] using h1
  obtain ⟨hD0, hD1⟩ := mem_configNet_region_iff.1 hD
  -- the coefficients of `D y`
  have hsum : ∀ a b, HasSum (fun a' ↦ D (ketL2 (G a' b)) (G a b) * y (G a' b)) (D y (G a b)) :=
    fun a b ↦ by
      have h1 := ((hasSum_smul_ketL2 y).mapL D).mapL (innerSL ℂ (ketL2 (G a b)))
      simp only [innerSL_apply_apply, inner_ketL2, map_smul, smul_eq_mul] at h1
      have h2 := ((hGinj b).hasSum_iff (f := fun x ↦ y x * D (ketL2 x) (G a b)) fun x hx ↦ ?_).2 h1
      · exact h2.congr_fun fun a' ↦ mul_comm _ _
      · rw [hD0, mul_zero]
        by_contra hcon
        push Not at hcon
        refine hx ⟨fun e ↦ x e, funext fun e ↦ ?_⟩
        by_cases he : e ∈ A
        · exact hGA (fun e ↦ x e) b e he
        · exact (hGc (fun e ↦ x e) b e he).trans ((hGc a b e he).symm.trans (hcon e he))
  rcases isEmpty_or_nonempty (Fin l) with hl | ⟨⟨j₀⟩⟩
  · have h0 : (Matrix.of fun i j ↦ splitMatrix (D y) A (f i) (g j)) =
        (0 : ℂ) • (0 : Matrix (Fin k) (Fin l) ℂ) := by
      ext i j
      exact (hl.false j).elim
    rw [h0, SiteEntropy.weightedEntropy_smul_complex]
    simp
  let b₀ := g j₀
  let K : Finset ({e // e ∈ A} → κ) → Matrix (Fin k) (Fin l) ℂ := fun C ↦
    .of fun i j ↦ ∑ a' ∈ C, D (ketL2 (G a' (g j))) (G (f i) (g j)) * y (G a' (g j))
  have hK : Tendsto K atTop (𝓝 (.of fun i j ↦ splitMatrix (D y) A (f i) (g j))) :=
    tendsto_pi_nhds.2 fun i ↦ tendsto_pi_nhds.2 fun j ↦ hsum (f i) (g j)
  refine le_of_tendsto (ENNReal.tendsto_ofReal
    ((SiteEntropy.continuous_weightedEntropy.tendsto _).comp hK)) ?_
  filter_upwards [eventually_ge_atTop (Finset.univ.image f)] with C hC
  let jC : C ↪ (E → κ) := ⟨fun a ↦ G a b₀, fun a a' h ↦ Subtype.ext (hGinj b₀ h)⟩
  let M : Matrix C (Fin l) ℂ := .of fun a j ↦ splitMatrix y A a (g j)
  let r : Fin k → C := fun i ↦ ⟨f i, hC (Finset.mem_image_of_mem f (Finset.mem_univ i))⟩
  have hr : Function.Injective r := fun i i' h ↦ f.injective (congrArg Subtype.val h)
  have h1 : K C = ((d : ℂ) • (((d⁻¹ : ℝ) : ℂ) • compressMatrix jC D * M)).submatrix r id := by
    ext i j
    rw [Matrix.smul_mul, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hd.ne',
      Complex.ofReal_one, one_smul, submatrix_apply, Matrix.mul_apply, id_eq]
    change ∑ a' ∈ C, _ = _
    rw [← Finset.sum_coe_sort]
    refine Finset.sum_congr rfl fun a' _ ↦ ?_
    rw [compressMatrix_apply]
    congr 1
    refine hD1 _ _ _ _ (fun e he ↦ ?_) (fun e he ↦ ?_) (fun e he ↦ ?_) fun e he ↦ ?_
    · exact (hGA _ _ _ he).trans (hGA _ _ _ he).symm
    · exact (hGA _ _ _ he).trans (hGA _ _ _ he).symm
    · exact (hGc _ _ _ he).trans (hGc _ _ _ he).symm
    · exact (hGc _ _ _ he).trans (hGc _ _ _ he).symm
  rw [Function.comp_apply, h1]
  refine (ENNReal.ofReal_le_ofReal
    (SiteEntropy.entropy_submatrix_le _ hr Function.injective_id)).trans ?_
  rw [SiteEntropy.weightedEntropy_smul_complex, Complex.norm_real, Real.norm_of_nonneg hd.le,
    ENNReal.ofReal_mul (sq_nonneg _)]
  refine mul_le_mul_right ((ENNReal.ofReal_le_ofReal
    (SiteEntropy.weightedEntropy_mul_left_le M ?_)).trans ?_) _
  · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ hd,
      mul_one]
    exact (norm_compressMatrix_le jC D).trans hDd
  · exact SiteEntropy.ofReal_weightedEntropy_le (splitMatrix y A) Subtype.val_injective g.injective

/-- **An operator away from `B`** multiplies the entropy of `B` by at most the square of its
norm. -/
theorem configEntropy_apply_le {S B : Finset E} (hSB : Disjoint S B)
    {D : ConfigL2 E κ →L[ℂ] ConfigL2 E κ} (hD : D ∈ (configNet E κ).region S) {d : ℝ} (hd : 0 < d)
    (hDd : ‖D‖ ≤ d) (y : ConfigL2 E κ) :
    configEntropy (D y) B ≤ ENNReal.ofReal (d ^ 2) * configEntropy y B := by
  rw [← configEntropy_compl, ← configEntropy_compl y]
  exact configEntropy_apply_le_of_mem ((configNet E κ).mono
    (fun x hx ↦ Finset.mem_compl.2 (Finset.disjoint_left.1 hSB hx)) hD) hd hDd y

/-- **The entropy of a sum of vectors with weights.** -/
theorem configEntropy_sum_le {J : Type*} [Fintype J] {w n : J → ℝ} (hw : ∀ j, 0 < w j)
    (hw1 : ∑ j, w j ≤ 1) (y : J → ConfigL2 E κ) (hy : ∀ j, ‖y j‖ ≤ n j) (B : Finset E) :
    configEntropy (∑ j, y j : ConfigL2 E κ) B ≤
      ∑ j, ENNReal.ofReal (w j)⁻¹ * configEntropy (y j) B +
        ENNReal.ofReal (2 * ∑ j, √((w j)⁻¹ * n j ^ 2) + (∑ j, (w j)⁻¹ * n j ^ 2) ^ 2) := by
  have key : ∀ j (s : Finset (({e // e ∈ B} → κ) × ({e // e ∉ B} → κ))),
      ∑ p ∈ s, ‖splitMatrix (y j) B p.1 p.2‖ ^ 2 ≤ n j ^ 2 := fun j s ↦ by
    let G : ({e // e ∈ B} → κ) × ({e // e ∉ B} → κ) → E → κ := fun q e ↦
      if h : e ∈ B then q.1 ⟨e, h⟩ else q.2 ⟨e, h⟩
    have hinj : Function.Injective G := fun q q' h ↦ by
      refine Prod.ext (funext fun e ↦ ?_) (funext fun e ↦ ?_)
      · simpa only [G, dite_eq_left e.property] using congrFun h e
      · simpa only [G, dite_eq_right e.property] using congrFun h e
    calc ∑ p ∈ s, ‖splitMatrix (y j) B p.1 p.2‖ ^ 2 = ∑ k ∈ s.map ⟨G, hinj⟩, ‖y j k‖ ^ 2 := by
          rw [Finset.sum_map]
          rfl
      _ ≤ ‖y j‖ ^ 2 := by
          rw [← tsum_norm_sq]
          exact (FluxTail.summable_norm_sq (y j)).sum_le_tsum _ fun _ _ ↦ sq_nonneg _
      _ ≤ _ := pow_le_pow_left₀ (norm_nonneg _) (hy j) 2
  have h2 : splitMatrix (∑ j, y j : ConfigL2 E κ) B =
      fun a b ↦ ∑ j, splitMatrix (y j) B a b := by
    funext a b
    rw [splitMatrix, lp.coeFn_sum, Finset.sum_apply]
    rfl
  rw [configEntropy, h2]
  exact SiteEntropy.entanglementEntropy_sum_le hw hw1 (fun j ↦ splitMatrix (y j) B) key

end BoxEntropy

end LGT

end
