/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.InvariantFilter.Stationarity
import QICLean.ManyBody.Entropy.Filter.PatchStationarity

/-!
# Stationarity of invariant patch filters

QICLean's `Entropy.patch_stationarity` is about density matrices `x_j` on nested regions that
minimize the norm of the product of the filters `(x_j + b)^(-a_j/2)` applied to a vector `Ω`. Here
the minimum is taken **over the invariant density matrices** of an on-site symmetry
(`ManyBody.OnsiteSymmetry.IsInvariantPatchMinimizer`), and `Ω` is invariant. The conclusions are
those of QICLean:

* `x_j` commutes with the state `ρ_j` of the normalized output on its region, and `ρ_j ≤ x_j + b`
  (`ManyBody.OnsiteSymmetry.invariantPatch_stationarity`);
* `Re tr(ρ_j (x_j + b)⁻¹ y) ≤ Re tr(ρ_j (x_j + b)⁻¹ x_j)` for **every** density matrix `y`, not only
  for the invariant ones (`ManyBody.OnsiteSymmetry.re_trace_variation_le_of_invariantPatch`).

*Proof.* The output and its states are invariant. The conjugations by invariant unitary matrices
give the commutation (`ManyBody.OnsiteSymmetry.commute_regionState_of_invariant_extr`), and the
segments between invariant density matrices give the second inequality for invariant `y`. The matrix
`G = ρ_j (x_j + b)⁻¹` is invariant, and so is the projection onto its eigenspace of the largest
eigenvalue. So the inequality for this projection bounds the largest eigenvalue of `G`, and with it
`Re tr(G y)` for all density matrices `y`.

The statements mention no gauge theory and belong in QICLean.

## References

* OpenAI, *Polynomial PEPS approximation of gapped square-grid ground states*, September 24, 2026,
  Proposition 4.1, as formalized in QICLean, for the theorem without a symmetry. The manuscript was
  not consulted for this file.
-/

open Matrix Entropy
open scoped InnerProductSpace ComplexOrder MatrixOrder Matrix.Norms.L2Operator

noncomputable section

namespace Matrix

variable {k : Type*} [Fintype k] [DecidableEq k]

/-- **The largest eigenvalue is attained on a function of the matrix.** For a Hermitian matrix `G`
there is a function `f ≥ 0` such that `f(G)` has trace `1` and `Re tr(G y) ≤ Re tr(G f(G))` for
every density matrix `y`. -/
theorem IsHermitian.exists_cfc_re_trace_mul_le [Nonempty k] {G : Matrix k k ℂ}
    (hG : G.IsHermitian) :
    ∃ f : ℝ → ℝ, (cfc f G).PosSemidef ∧ (cfc f G).trace = 1 ∧
      ∀ y : Matrix k k ℂ, y.PosSemidef → y.trace = 1 →
        (G * y).trace.re ≤ (G * cfc f G).trace.re := by
  obtain ⟨U, d, -, hU, hU', hGU, -⟩ := exists_unitary_diagonal_of_commute hG hG rfl
  obtain ⟨i₀, hi₀⟩ := Finite.exists_max d
  set S := Finset.univ.filter fun i ↦ d i = d i₀ with hS
  have hS0' : 0 < S.card := Finset.card_pos.2 ⟨i₀, by simp [hS]⟩
  have hS0 : (0 : ℝ) < S.card := by exact_mod_cast hS0'
  set f : ℝ → ℝ := fun t ↦ if t = d i₀ then (S.card : ℝ)⁻¹ else 0 with hf
  have hf0 : ∀ i, 0 ≤ f (d i) := fun i ↦ by
    simp only [hf]; split_ifs <;> [exact (inv_pos.2 hS0).le; exact le_rfl]
  have hf1 : ∑ i, f (d i) = 1 := by
    simp only [hf]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hS0.ne']
  have hcfc : cfc f G = U * diagonal (fun i ↦ (f (d i) : ℂ)) * Uᴴ := by
    rw [hGU, cfc_conj_diagonal hU]
  have htr : ∀ g : k → ℂ, (U * diagonal g * Uᴴ).trace = ∑ i, g i := fun g ↦ by
    rw [trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul, trace_diagonal]
  have hpsd : ∀ g : k → ℝ, (∀ i, 0 ≤ g i) →
      (U * diagonal (fun i ↦ (g i : ℂ)) * Uᴴ).PosSemidef := fun g hg ↦
    (posSemidef_diagonal_iff.mpr fun i ↦
      Complex.zero_le_real.mpr (hg i)).mul_mul_conjTranspose_same U
  have hval : (G * cfc f G).trace.re = d i₀ := by
    have h1 : G * cfc f G = U * diagonal (fun i ↦ ((d i * f (d i) : ℝ) : ℂ)) * Uᴴ := by
      rw [hcfc]
      nth_rewrite 1 [hGU]
      rw [show U * diagonal (fun i ↦ (d i : ℂ)) * Uᴴ * (U * diagonal (fun i ↦ (f (d i) : ℂ)) * Uᴴ) =
          U * (diagonal (fun i ↦ (d i : ℂ)) * (Uᴴ * U) * diagonal (fun i ↦ (f (d i) : ℂ))) * Uᴴ by
        simp only [Matrix.mul_assoc], hU, Matrix.mul_one, diagonal_mul_diagonal]
      simp only [Complex.ofReal_mul]
    have h2 : ∀ i, d i * f (d i) = d i₀ * f (d i) := fun i ↦ by
      by_cases h : d i = d i₀
      · rw [h]
      · simp [hf, h]
    rw [h1, htr, ← Complex.ofReal_sum, Complex.ofReal_re, Finset.sum_congr rfl fun i _ ↦ h2 i,
      ← Finset.mul_sum, hf1, mul_one]
  refine ⟨f, by rw [hcfc]; exact hpsd _ hf0, ?_, fun y hy hyt ↦ ?_⟩
  · rw [hcfc, htr, ← Complex.ofReal_sum, hf1, Complex.ofReal_one]
  · have h1 : (d i₀ • (1 : Matrix k k ℂ) - G).PosSemidef := by
      have h2 := hpsd (fun i ↦ d i₀ - d i) fun i ↦ sub_nonneg.2 (hi₀ i)
      have h3 : diagonal (fun i ↦ ((d i₀ - d i : ℝ) : ℂ)) =
          d i₀ • (1 : Matrix k k ℂ) - diagonal (fun i ↦ (d i : ℂ)) := by
        ext i j
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij]
      rwa [h3, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        hU', ← hGU] at h2
    have h4 := (Complex.nonneg_iff.1 (h1.trace_mul_nonneg hy)).1
    rw [Matrix.sub_mul, trace_sub, Matrix.smul_mul, Matrix.one_mul, trace_smul, hyt,
      Complex.sub_re, Complex.smul_re, Complex.one_re, smul_eq_mul, mul_one] at h4
    rw [hval]
    linarith

end Matrix

namespace ManyBody

namespace OnsiteSymmetry

variable {V : Type*} [Fintype V] [DecidableEq V] {n : V → ℕ}
  {G : OnsiteSymmetry fun v ↦ Fin (n v)}

/-- The shifted powers of an invariant positive matrix are invariant. -/
theorem IsInvariant.add_smul_one_rpow {D : Finset V}
    {x : Matrix (RegionConfig (fun v ↦ Fin (n v)) D) (RegionConfig (fun v ↦ Fin (n v)) D) ℂ}
    (h : G.IsInvariant D x) (hx : x.PosSemidef) {b : ℝ} (hb : 0 ≤ b) (r : ℝ) :
    G.IsInvariant D ((x + b • 1) ^ r) := by
  have h1 : (x + b • (1 : Matrix _ _ ℂ)).PosSemidef := hx.add (PosSemidef.one.smul hb)
  have h2 : G.IsInvariant D (x + b • 1) := by
    have h3 := h.add ((IsInvariant.one (G := G) (D := D)).smul (b : ℂ))
    rwa [Complex.coe_smul] at h3
  rw [CFC.rpow_eq_cfc_real h1.nonneg]
  exact h2.cfc h1.isHermitian _

variable (G) in
/-- `l` minimizes the ordered patch objective among the lists with the same regions and exponents
whose matrices are **invariant** density matrices. -/
def IsInvariantPatchMinimizer (b : ℝ) (l : List (PatchFactor n))
    (Ω : EuclideanSpace ℂ (∀ v, Fin (n v))) : Prop :=
  ∀ l' : List (PatchFactor n), l'.map PatchFactor.region = l.map PatchFactor.region →
    l'.map PatchFactor.exponent = l.map PatchFactor.exponent →
    (∀ f ∈ l', (f.density.PosSemidef ∧ f.density.trace = 1) ∧ G.IsInvariant f.region f.density) →
    ‖patchOutput b l Ω‖ ≤ ‖patchOutput b l' Ω‖

/-- The output of invariant filters on an invariant vector is invariant. -/
theorem isInvariantVector_patchOutput {b : ℝ} (hb : 0 ≤ b) {Ω : EuclideanSpace ℂ (∀ v, Fin (n v))}
    (hΩ : G.IsInvariantVector Ω) : ∀ {l : List (PatchFactor n)},
    (∀ f ∈ l, (f.density.PosSemidef ∧ f.density.trace = 1) ∧ G.IsInvariant f.region f.density) →
      G.IsInvariantVector (patchOutput b l Ω)
  | [], _ => by
    rw [patchOutput, List.map_nil, liftProd_nil, toLpLin_one]
    exact hΩ
  | f :: l, hl => by
    have h1 := isInvariantVector_patchOutput hb hΩ (l := l) fun g hg ↦
      hl g (List.mem_cons_of_mem _ hg)
    obtain ⟨⟨h2, -⟩, h3⟩ := hl f List.mem_cons_self
    have h4 := patchOutput_append_cons b [] l f Ω
    rw [List.nil_append, List.map_nil, liftProd_nil, Matrix.one_mul,
      Matrix.toEuclideanLin_mul_apply] at h4
    rw [h4]
    exact (h3.add_smul_one_rpow h2 hb _).place_apply h1

section Coordinate

variable {D : Finset V}
  {x : Matrix (RegionConfig (fun v ↦ Fin (n v)) D) (RegionConfig (fun v ↦ Fin (n v)) D) ℂ}
  (hx : x.PosSemidef) (hxt : x.trace = 1) (hxG : G.IsInvariant D x) {a b : ℝ} (ha : 0 < a)
  (hb : 0 < b) {outer : List (RegionFilter fun v ↦ Fin (n v))} (C : Matrix (∀ v, Fin (n v)) (∀ v, Fin (n v)) ℂ)
  (w : EuclideanSpace ℂ (∀ v, Fin (n v))) (σ₀ : (∀ v, Fin (n v)))
  (hmin : ∀ y : Matrix (RegionConfig (fun v ↦ Fin (n v)) D) (RegionConfig (fun v ↦ Fin (n v)) D) ℂ,
    y.PosSemidef → y.trace = 1 → G.IsInvariant D y →
    ‖toEuclideanLin (liftProd outer * place D ((x + b • 1) ^ (-a / 2)) * C) w‖ ≤
      ‖toEuclideanLin (liftProd outer * place D ((y + b • 1) ^ (-a / 2)) * C) w‖)
  (hψG : G.IsInvariantVector
    (toEuclideanLin (liftProd outer * place D ((x + b • 1) ^ (-a / 2)) * C) w))
  (hchain : IsDescendingChain
    (toEuclideanLin (liftProd outer * place D ((x + b • 1) ^ (-a / 2)) * C) w) outer)
  (hsub : ∀ p ∈ outer, D ⊆ p.1)

include hx hxt hxG ha hb hmin hψG hchain hsub σ₀

/-- **Commutation for one factor**, if `x` minimizes among the invariant density matrices. -/
theorem invariantPatchFilter_commute :
    Commute ((x + b • 1) ^ (-a / 2)) (regionState (toEuclideanLin (liftProd outer *
        place D ((x + b • 1) ^ (-a / 2)) * C) w) D) ∧
      Commute x (regionState (toEuclideanLin (liftProd outer *
        place D ((x + b • 1) ^ (-a / 2)) * C) w) D) := by
  have hK : (x + b • (1 : Matrix _ _ ℂ)).PosDef := hx.add_smul_one_posDef hb
  have hL : ((x + b • (1 : Matrix _ _ ℂ)) ^ (-a / 2)).PosDef :=
    Matrix.isStrictlyPositive_iff_posDef.mp
      (IsStrictlyPositive.rpow _ (-a / 2) hK.isStrictlyPositive)
  have hc := commute_regionState_of_invariant_extr hL (hxG.add_smul_one_rpow hx hb.le _) C w σ₀
    (.inr fun U hU hUG ↦ by
      have hU' : U * Uᴴ = 1 := mul_eq_one_comm.mp hU
      have hUu : U ∈ unitary (Matrix (RegionConfig (fun v ↦ Fin (n v)) D)
          (RegionConfig (fun v ↦ Fin (n v)) D) ℂ) := Unitary.mem_iff.mpr
        ⟨by simpa [star_eq_conjTranspose] using hU, by simpa [star_eq_conjTranspose] using hU'⟩
      have hconj := rpow_conj_unitary hK.posSemidef (-a / 2) ⟨U, hUu⟩
      simp only [star_eq_conjTranspose] at hconj
      have hUK : U * (x + b • 1) * Uᴴ = U * x * Uᴴ + b • (1 : Matrix _ _ ℂ) := by
        rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU']
      rw [← hconj, hUK]
      refine hmin _ (hx.mul_mul_conjTranspose_same U) ?_ ((hUG.mul hxG).mul hUG.conjTranspose)
      rw [trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul, hxt]) hψG hchain hsub
  exact ⟨hc, (hx.commute_of_commute_shifted_inverse_power ha hb (Eq.symm hc)).symm⟩

omit hψG in
/-- **The first-order condition for one factor**, for an invariant density matrix `y` that commutes
with `x`. -/
theorem re_trace_variation_le_of_invariant
    (y : Matrix (RegionConfig (fun v ↦ Fin (n v)) D) (RegionConfig (fun v ↦ Fin (n v)) D) ℂ)
    (hy : y.PosSemidef) (hyt : y.trace = 1) (hyG : G.IsInvariant D y) (hxy : Commute x y) :
    (regionState (toEuclideanLin (liftProd outer * place D ((x + b • 1) ^ (-a / 2)) * C) w) D *
        (x + b • 1) ^ (-1 : ℝ) * y).trace.re ≤
      (regionState (toEuclideanLin (liftProd outer * place D ((x + b • 1) ^ (-a / 2)) * C) w) D *
        (x + b • 1) ^ (-1 : ℝ) * x).trace.re := by
  set K := x + b • (1 : Matrix (RegionConfig (fun v ↦ Fin (n v)) D)
    (RegionConfig (fun v ↦ Fin (n v)) D) ℂ) with hKdef
  set r : ℝ := -a / 2 with hr
  have hr0 : r < 0 := by rw [hr]; linarith
  have hK : K.PosDef := hx.add_smul_one_posDef hb
  set h := y - x with hhdef
  have hh : h.IsHermitian := hy.isHermitian.sub hx.isHermitian
  have hxh : x * h = h * x := by rw [hhdef, Matrix.mul_sub, Matrix.sub_mul, hxy.eq]
  have hg := hx.hasDerivAt_add_smul_add_smul_one_rpow_of_commute hh hxh hb r
  set Φ := (LinearMap.mulRight ℂ C) ∘ₗ (placeHom (X := fun v ↦ Fin (n v)) D).toLinearMap
  have hΦ : ∀ M, liftProd outer * Φ M = liftProd outer * place D M * C := fun M ↦ by
    simp [Φ, Matrix.mul_assoc]
  have hF := hasDerivAt_norm_sq_mulApply Φ (liftProd outer) w hg
  simp only [zero_smul, add_zero, hΦ] at hF
  have hseg : IsMinOn (fun s : ℝ ↦ ‖toEuclideanLin (liftProd outer *
      Φ ((x + s • h + b • (1 : Matrix _ _ ℂ)) ^ r)) w‖ ^ 2) (Set.Icc 0 1) 0 := by
    refine isMinOn_iff.mpr fun s hs ↦ ?_
    simp only [hΦ, zero_smul, add_zero]
    have hxs : x + s • h = (1 - s) • x + s • y := by
      rw [hhdef, smul_sub, sub_smul, one_smul]; abel
    refine pow_le_pow_left₀ (norm_nonneg _) (hmin _ ?_ ?_ ?_) 2
    · rw [hxs]
      exact (hx.smul (sub_nonneg.mpr hs.2)).add (hy.smul hs.1)
    · rw [hxs, trace_add, trace_smul, trace_smul, hxt, hyt]
      simp
    · have h1 := hxG.add ((hyG.sub hxG).smul (s : ℂ))
      rwa [Complex.coe_smul] at h1
  have hseg01 : segment ℝ (0 : ℝ) 1 ⊆ Set.Icc 0 1 :=
    (convex_Icc (0 : ℝ) 1).segment_subset (Set.left_mem_Icc.mpr zero_le_one)
      (Set.right_mem_Icc.mpr zero_le_one)
  have hF' := hF
  rw [show (fun s : ℝ ↦ ‖toEuclideanLin (liftProd outer *
      place D ((x + s • h + b • (1 : Matrix _ _ ℂ)) ^ r) * C) w‖ ^ 2) =
      (fun s : ℝ ↦ ‖toEuclideanLin (liftProd outer *
        Φ ((x + s • h + b • (1 : Matrix _ _ ℂ)) ^ r)) w‖ ^ 2) by simp only [hΦ]] at hF'
  have h0 := hseg.isLocalMinOn.hasFDerivWithinAt_nonneg hF'.hasFDerivAt.hasFDerivWithinAt
    (sub_mem_posTangentConeAt_of_segment_subset hseg01)
  simp only [sub_zero, ContinuousLinearMap.toSpanSingleton_apply, one_smul] at h0
  have hLu : IsUnit (K ^ r).det := (Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.isStrictlyPositive_iff_posDef.mp
      (IsStrictlyPositive.rpow K r hK.isStrictlyPositive)).isUnit
  rw [inner_mulLocalLift_eq_trace hLu C w σ₀ hchain hsub] at h0
  have hLinv : (K ^ r)⁻¹ = K ^ (-r) :=
    Matrix.inv_eq_right_inv (CFC.rpow_mul_rpow_neg r hK.isStrictlyPositive)
  have hhK : Commute (K ^ (-r)) h :=
    (hx.commute_add_smul_one_rpow_iff hb (by rw [hr]; linarith : -r ≠ 0)).mpr hxh
  have hexp : K ^ (r - 1) * K ^ (-r) = K ^ (-1 : ℝ) := by
    rw [← CFC.rpow_add hK.isUnit]; congr 1; ring
  have hM : r • (K ^ (r - 1) * h) * (K ^ r)⁻¹ = r • (K ^ (-1 : ℝ) * h) := by
    rw [hLinv, Matrix.smul_mul, Matrix.mul_assoc, ← hhK.eq, ← Matrix.mul_assoc, hexp]
  rw [hM, Matrix.mul_smul, trace_smul, Complex.smul_re, smul_eq_mul, hhdef, Matrix.mul_sub,
    Matrix.mul_sub, trace_sub, Complex.sub_re] at h0
  simp only [← Matrix.mul_assoc] at h0
  nlinarith

/-- **The first-order condition for one factor**, for every density matrix `y`. -/
theorem re_trace_variation_le_of_invariant_min
    (y : Matrix (RegionConfig (fun v ↦ Fin (n v)) D) (RegionConfig (fun v ↦ Fin (n v)) D) ℂ)
    (hy : y.PosSemidef) (hyt : y.trace = 1) :
    (regionState (toEuclideanLin (liftProd outer * place D ((x + b • 1) ^ (-a / 2)) * C) w) D *
        (x + b • 1) ^ (-1 : ℝ) * y).trace.re ≤
      (regionState (toEuclideanLin (liftProd outer * place D ((x + b • 1) ^ (-a / 2)) * C) w) D *
        (x + b • 1) ^ (-1 : ℝ) * x).trace.re := by
  obtain ⟨-, hcx⟩ := invariantPatchFilter_commute hx hxt hxG ha hb C w σ₀ hmin hψG hchain hsub
  have hvar := re_trace_variation_le_of_invariant hx hxt hxG ha hb C w σ₀ hmin hchain hsub
  set ρ := regionState (toEuclideanLin (liftProd outer *
    place D ((x + b • 1) ^ (-a / 2)) * C) w) D with hρ
  have hρG : G.IsInvariant D ρ := hψG.regionState D
  have hρ0 : ρ.PosSemidef := regionState_posSemidef _ _
  set Ki := (x + b • (1 : Matrix (RegionConfig (fun v ↦ Fin (n v)) D)
    (RegionConfig (fun v ↦ Fin (n v)) D) ℂ)) ^ (-1 : ℝ) with hKi
  have hKi0 : Ki.PosSemidef := nonneg_iff_posSemidef.mp CFC.rpow_nonneg
  have hKix : Commute Ki x :=
    (hx.commute_add_smul_one_rpow_iff hb (by norm_num)).mpr (Commute.refl x)
  have hKiρ : Commute Ki ρ := (hx.commute_add_smul_one_rpow_iff hb (by norm_num)).mpr hcx
  have hG0 : (ρ * Ki).PosSemidef := hρ0.mul_of_commute hKi0 hKiρ.symm.eq
  have hGx : Commute (ρ * Ki) x := hcx.symm.mul_left hKix
  have hGG : G.IsInvariant D (ρ * Ki) := hρG.mul (hxG.add_smul_one_rpow hx hb.le _)
  have : Nonempty (RegionConfig (fun v ↦ Fin (n v)) D) := ⟨fun v ↦ σ₀ v⟩
  obtain ⟨f, hf0, hf1, hf⟩ := hG0.isHermitian.exists_cfc_re_trace_mul_le
  refine (hf y hy hyt).trans (hvar _ hf0 hf1 (hGG.cfc hG0.isHermitian f) ?_)
  exact (hGx.cfc_real f).symm

end Coordinate

/-- **Stationarity of one factor**, for the unnormalized output. -/
theorem invariantPatchFactor_stationary {b : ℝ} (hb : 0 < b) {pre post : List (PatchFactor n)}
    {f : PatchFactor n} {Ω : EuclideanSpace ℂ (∀ v, Fin (n v))} (hΩ : G.IsInvariantVector Ω)
    (σ₀ : (∀ v, Fin (n v))) (hexp : 0 < f.exponent)
    (hden : ∀ g ∈ pre ++ f :: post,
      (g.density.PosSemidef ∧ g.density.trace = 1) ∧ G.IsInvariant g.region g.density)
    (hnest : (pre ++ f :: post).Pairwise fun g g' ↦ g'.region ⊆ g.region)
    (hmin : G.IsInvariantPatchMinimizer b (pre ++ f :: post) Ω)
    (hchain : IsDescendingChain (patchOutput b (pre ++ f :: post) Ω)
      (pre.map (PatchFactor.filter b))) :
    Commute ((f.density + b • 1) ^ (-f.exponent / 2))
        (regionState (patchOutput b (pre ++ f :: post) Ω) f.region) ∧
      Commute f.density (regionState (patchOutput b (pre ++ f :: post) Ω) f.region) ∧
      ∀ y : Matrix (RegionConfig (fun v ↦ Fin (n v)) f.region)
          (RegionConfig (fun v ↦ Fin (n v)) f.region) ℂ, y.PosSemidef → y.trace = 1 →
        (regionState (patchOutput b (pre ++ f :: post) Ω) f.region *
            (f.density + b • 1) ^ (-1 : ℝ) * y).trace.re ≤
          (regionState (patchOutput b (pre ++ f :: post) Ω) f.region *
            (f.density + b • 1) ^ (-1 : ℝ) * f.density).trace.re := by
  obtain ⟨⟨hx, hxt⟩, hxG⟩ := hden f (by simp)
  have hsub : ∀ p ∈ pre.map (PatchFactor.filter b), f.region ⊆ p.1 := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact (List.pairwise_append.mp hnest).2.2 q hq f (by simp)
  have hmin' : ∀ y : Matrix (RegionConfig (fun v ↦ Fin (n v)) f.region)
      (RegionConfig (fun v ↦ Fin (n v)) f.region) ℂ,
      y.PosSemidef → y.trace = 1 → G.IsInvariant f.region y →
      ‖patchOutput b (pre ++ f :: post) Ω‖ ≤
        ‖patchOutput b (pre ++ ⟨f.region, f.exponent, y⟩ :: post) Ω‖ := by
    intro y hy hyt hyG
    refine hmin _ (by simp) (by simp) fun g hg ↦ ?_
    rcases List.mem_append.mp hg with h | h
    · exact hden g (List.mem_append_left _ h)
    · rcases List.mem_cons.mp h with h | h
      · subst h; exact ⟨⟨hy, hyt⟩, hyG⟩
      · exact hden g (List.mem_append_right _ (List.mem_cons_of_mem _ h))
  have hψG := isInvariantVector_patchOutput hb.le hΩ hden
  simp only [patchOutput_append_cons] at hmin' hchain hψG ⊢
  obtain ⟨h1, h2⟩ :=
    invariantPatchFilter_commute hx hxt hxG hexp hb _ Ω σ₀ hmin' hψG hchain hsub
  exact ⟨h1, h2, re_trace_variation_le_of_invariant_min hx hxt hxG hexp hb _ Ω σ₀ hmin' hψG
    hchain hsub⟩

/-- Along a minimizer among invariant density matrices, every initial segment of the list is a
descending chain for the output. -/
theorem isDescendingChain_of_invariantPatch {b : ℝ} (hb : 0 < b) {l : List (PatchFactor n)}
    {Ω : EuclideanSpace ℂ (∀ v, Fin (n v))} (hΩ : G.IsInvariantVector Ω) (σ₀ : (∀ v, Fin (n v)))
    (hexp : ∀ f ∈ l, 0 < f.exponent)
    (hden : ∀ f ∈ l,
      (f.density.PosSemidef ∧ f.density.trace = 1) ∧ G.IsInvariant f.region f.density)
    (hnest : l.Pairwise fun g g' ↦ g'.region ⊆ g.region)
    (hmin : G.IsInvariantPatchMinimizer b l Ω) :
    ∀ pre rest, l = pre ++ rest →
      IsDescendingChain (patchOutput b l Ω) (pre.map (PatchFactor.filter b)) := by
  intro pre
  induction pre using List.reverseRecOn with
  | nil => intro _ _; trivial
  | append_singleton pre f ih =>
    intro rest hl
    have hl' : l = pre ++ f :: rest := by simpa using hl
    have hc := ih (f :: rest) hl'
    subst hl'
    have hst := invariantPatchFactor_stationary hb hΩ σ₀ (hexp f (by simp)) hden hnest hmin hc
    obtain ⟨⟨hx, -⟩, -⟩ := hden f (by simp)
    have hL : (f.density + b • 1) ^ (-f.exponent / 2) |>.PosDef :=
      Matrix.isStrictlyPositive_iff_posDef.mp (IsStrictlyPositive.rpow _ _
        (hx.add_smul_one_posDef hb).isStrictlyPositive)
    rw [List.map_append, List.map_singleton]
    refine isDescendingChain_append_singleton ((Matrix.isUnit_iff_isUnit_det _).mp hL.isUnit)
      hst.1.eq hc fun q hq ↦ ?_
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hq
    exact (List.pairwise_append.mp hnest).2.2 g hg f (by simp)

/-- **Stationarity at a minimizer among invariant density matrices.** For the state `ρ` of the
normalized output on the region of the factor with density `x`: `x` commutes with `ρ`, and
`Re tr(ρ (x + b)⁻¹ y) ≤ Re tr(ρ (x + b)⁻¹ x)` for every density matrix `y`. -/
theorem invariantPatch_stationarity {b : ℝ} (hb : 0 < b) {l : List (PatchFactor n)}
    {Ω : EuclideanSpace ℂ (∀ v, Fin (n v))} (hΩ : G.IsInvariantVector Ω)
    (hexp : ∀ f ∈ l, 0 < f.exponent)
    (hden : ∀ f ∈ l,
      (f.density.PosSemidef ∧ f.density.trace = 1) ∧ G.IsInvariant f.region f.density)
    (hnest : l.Pairwise fun g g' ↦ g'.region ⊆ g.region)
    (hmin : G.IsInvariantPatchMinimizer b l Ω) :
    ∀ f ∈ l, Commute f.density (regionState (patchState b l Ω) f.region) ∧
      ∀ y : Matrix (RegionConfig (fun v ↦ Fin (n v)) f.region)
          (RegionConfig (fun v ↦ Fin (n v)) f.region) ℂ, y.PosSemidef → y.trace = 1 →
        (regionState (patchState b l Ω) f.region *
            (f.density + b • 1) ^ (-1 : ℝ) * y).trace.re ≤
          (regionState (patchState b l Ω) f.region *
            (f.density + b • 1) ^ (-1 : ℝ) * f.density).trace.re := by
  intro f hf
  rcases isEmpty_or_nonempty (∀ v, Fin (n v)) with hne | ⟨⟨σ₀⟩⟩
  · have h0 : regionState (patchState b l Ω) f.region = 0 := by
      rw [Subsingleton.elim (patchState b l Ω) ((0 : ℂ) • patchState b l Ω), regionState_smul]
      simp
    rw [h0]
    exact ⟨Commute.zero_right _, fun y _ _ ↦ by simp⟩
  obtain ⟨pre, post, hl⟩ := List.append_of_mem hf
  have hc := isDescendingChain_of_invariantPatch hb hΩ σ₀ hexp hden hnest hmin pre (f :: post) hl
  subst hl
  obtain ⟨-, hcx, hvar⟩ :=
    invariantPatchFactor_stationary hb hΩ σ₀ (hexp f hf) hden hnest hmin hc
  have hst : regionState (patchState b (pre ++ f :: post) Ω) f.region =
      (‖patchOutput b (pre ++ f :: post) Ω‖⁻¹ ^ 2) •
        regionState (patchOutput b (pre ++ f :: post) Ω) f.region := by
    rw [patchState, regionState_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), Complex.coe_smul]
  rw [hst]
  refine ⟨hcx.smul_right _, fun y hy hyt ↦ ?_⟩
  simpa only [Matrix.smul_mul, Matrix.trace_smul, Complex.smul_re, smul_eq_mul] using
    mul_le_mul_of_nonneg_left (hvar y hy hyt)
      (sq_nonneg ‖patchOutput b (pre ++ f :: post) Ω‖⁻¹)

end OnsiteSymmetry

end ManyBody

end
