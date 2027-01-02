/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.GaussPenaltyBound
import LGTLean.Reduction.SchriefferWolffSpectrum

/-!
# The Gauss-law penalty to second order, with an error per term

For the penalty `H_G = λ Σ_n G_n²` with commuting symmetric Gauss generators with integer
eigenvalues and a perturbation `V = Σ_k V_k` of hops that shift the generators by `δ_k ≠ 0`,
`Σ_n δ_{k,n}² = c`, the bounds of `LGT.GaussPenaltyBound` hold for `‖V‖` small compared with `λ`,
hence only for lattices of size at most of order `λ / J`. Here the conditions are local: every hop
fails to commute with, or shifts a generator shifted by, at most `z` others, and `‖V_k‖ ≤ J`
(`LocalHops`). For `z J ≤ λ` there is a unitary `W` with
```
‖W (H_G + V) W⁻¹ - (H_G + T)‖ ≤ 300 |κ| z² J³ / λ²,
```
where `T` commutes with `H_G` and is `-(λ c)⁻¹ P V² P` on the gauge-invariant subspace: an error
for each hop, independent of the size of the lattice.

For the eigenvalues, with `ε` the right side: the sorted eigenvalues of `H_G + V` and `H_G + T`
agree within `ε`; the `j`-th lowest eigenvalue of `H_G + V` is at most the `j`-th lowest one of
`-(λ c)⁻¹ P V² P` on the gauge-invariant subspace plus `ε`, and in particular the ground energy per
hop is at most the effective one plus `300 z² J³ / λ²`; and the two ground energies agree within
`ε` if the ground state of `H_G + T` is gauge invariant, for instance if
`z J + π |κ| z J² / λ ≤ λ`. The last condition limits the size to order `λ² / J²`. For a
`ℤ_m` Gauss law it can be dropped, see `LGTLean.Examples.PenaltyPlaquetteZN`. For general `G_n`
nothing is claimed here about the ground state of `H_G + T` for every size.

**Scope restriction (finite-dimensional space, bounded hops):** as in `LGT.GaussPenaltyBound`, the
bosonic Fock space of the source is replaced by a finite-dimensional space, such as at most `M`
atoms on every link (`LGTLean.Examples.PenaltyPlaquetteUniform`). See
`docs/paper-gaps/zcr16_penalty_second_order.tex`.

Source: Zohar, Cirac and Reznik, arXiv:1503.02312, `eq:HG` (lines 1749–1760, "an effective
Hamiltonian for the ground sector") and lines 1815–1834 (second-order processes); the source gives
neither a formula for the second-order term nor an error. For the relation to arXiv:1105.0675 see
`LGTLean.Reduction.SchriefferWolff` and `LGTLean.Reduction.SchriefferWolffGround`; its theorems, for
sums of single-spin terms, do not apply to `H_G`.

## Main definitions

* `LGT.GaussPenaltyUniform.LocalHops` — the hypotheses.
* `LGT.GaussPenaltyUniform.effective` — the operator `T`.

## Main results

* `LGT.GaussPenaltyUniform.LocalHops.exists_isometry` — the unitary equivalence, with
  `LocalHops.commute_effective` and `LocalHops.effective_apply` for the properties of `T`.
* `LGT.GaussPenaltyUniform.LocalHops.abs_eigenvalues_sub_le`,
  `LGT.GaussPenaltyUniform.LocalHops.exists_hasEigenvalue_abs_sub_le`,
  `LGT.GaussPenaltyUniform.LocalHops.eigenvalues_le_effectiveOn`,
  `LGT.GaussPenaltyUniform.LocalHops.abs_sub_le_of_forall_le`,
  `LGT.GaussPenaltyUniform.LocalHops.abs_sub_le_of_card_le` — the eigenvalues.
-/

namespace LGT

namespace GaussPenaltyUniform

open GaussPenalty GaussPenaltyBound SchriefferWolff Module.End

open scoped InnerProductSpace Real

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- **Local hops against a Gauss-law penalty.** The Gauss generators `G_n` are symmetric, commute
and have integer eigenvalues; `V_k` shifts them by `δ_k ≠ 0`; the sum of the `V_k` is symmetric;
`V_k` and `V_l` commute and shift different generators unless `l` is one of the at most `z`
neighbours `nb k` of `k`, among them `k` itself since `δ_k ≠ 0`; and `‖V_k‖ ≤ J`. -/
structure LocalHops (G : ι → Module.End ℂ E) (V : κ → Module.End ℂ E) (δ : κ → ι → ℂ)
    (nb : κ → Finset κ) (z : ℕ) (J : ℝ) : Prop where
  /-- The generators are symmetric. -/
  isSymmetric_gauss : ∀ n, (G n).IsSymmetric
  /-- The generators commute. -/
  commute_gauss : ∀ m n, Commute (G m) (G n)
  /-- The generators have integer eigenvalues. -/
  exists_int : ∀ n (μ : ℝ), HasEigenvalue (G n) (μ : ℂ) → ∃ m : ℤ, μ = m
  /-- `V_k` shifts the generators. -/
  shifts : ∀ k, Shifts G (V k) (δ k)
  /-- `V_k` violates the Gauss law somewhere. -/
  shift_ne_zero : ∀ k, δ k ≠ 0
  /-- `V` is symmetric. -/
  isSymmetric_sum : (∑ k, V k).IsSymmetric
  /-- Terms that are not neighbours commute. -/
  commute : ∀ k, ∀ l ∉ nb k, Commute (V k) (V l)
  /-- Terms that are not neighbours shift different generators. -/
  disjoint : ∀ k, ∀ l ∉ nb k, ∀ n, δ k n = 0 ∨ δ l n = 0
  /-- Neighbourhood is symmetric. -/
  symm : ∀ k l, l ∈ nb k → k ∈ nb l
  /-- A term has at most `z` neighbours. -/
  card_le : ∀ k, (nb k).card ≤ z
  /-- The strength of a term. -/
  norm_le : ∀ k x, ‖V k x‖ ≤ J * ‖x‖
  /-- The strength is nonnegative. -/
  nonneg : 0 ≤ J

/-- The term `G_n²` of the penalty, as a bounded operator. -/
noncomputable def square (G : ι → Module.End ℂ E) (n : ι) : E →L[ℂ] E :=
  LinearMap.toContinuousLinearMap (G n * G n)

/-- A term `V_k`, as a bounded operator. -/
noncomputable def hop (V : κ → Module.End ℂ E) (k : κ) : E →L[ℂ] E :=
  LinearMap.toContinuousLinearMap (V k)

open Classical in
/-- The generators changed by `V_k`. -/
noncomputable def support (δ : κ → ι → ℂ) (k : κ) : Finset ι :=
  Finset.univ.filter fun n ↦ δ k n ≠ 0

omit [Fintype ι] [Fintype κ] in
@[simp]
theorem square_apply (G : ι → Module.End ℂ E) (n : ι) (x : E) : square G n x = G n (G n x) := rfl

omit [Fintype κ] in
@[simp]
theorem hop_apply (V : κ → Module.End ℂ E) (k : κ) (x : E) : hop V k x = V k x := rfl

omit [Fintype κ] in
theorem mem_support {δ : κ → ι → ℂ} {k : κ} {n : ι} : n ∈ support δ k ↔ δ k n ≠ 0 := by
  simp [support]

/-- `V = Σ_k V_k` as a bounded operator. -/
theorem coe_sum_hop (V : κ → Module.End ℂ E) :
    ((∑ k, hop V k : E →L[ℂ] E) : E →ₗ[ℂ] E) = ∑ k, V k := by
  ext x
  simp [LinearMap.sum_apply]

theorem sum_hop_apply (V : κ → Module.End ℂ E) (x : E) : (∑ k, hop V k) x = (∑ k, V k) x := by
  rw [← coe_sum_hop]
  rfl

/-- The penalty as a bounded operator. -/
theorem smul_sum_square_apply (G : ι → Module.End ℂ E) (l : ℝ) (x : E) :
    (l • ∑ n, square G n) x = penalty G (l : ℂ) x := by
  simp [penalty, LinearMap.sum_apply]

/-- `λ Σ_n G_n² + V` as a bounded operator. -/
theorem coe_hamiltonian (G : ι → Module.End ℂ E) (V : κ → Module.End ℂ E) (l : ℝ) :
    ((l • ∑ n, square G n + ∑ k, hop V k : E →L[ℂ] E) : E →ₗ[ℂ] E) =
      penalty G (l : ℂ) + ∑ k, V k := by
  ext x
  change (l • ∑ n, square G n) x + (∑ k, hop V k) x = _
  rw [smul_sum_square_apply, sum_hop_apply]
  rfl

/-- **The effective Hamiltonian of the penalty to second order**, `T = 𝒟(V) + T₂` with the
average `𝒟` over the period of `Σ_n G_n²` (`LGT.SchriefferWolff.effectiveTerm`). On gauge-invariant
vectors it is `-(λ c)⁻¹ P V² P` (`LGT.GaussPenaltyUniform.LocalHops.effective_apply`). -/
noncomputable def effective (G : ι → Module.End ℂ E) (V : κ → Module.End ℂ E) (l : ℝ) :
    Module.End ℂ E :=
  let _ := FiniteDimensional.completeSpace ℂ E
  (effectiveTerm (∑ n, square G n) (∑ k, hop V k) l : E →L[ℂ] E)

variable {G : ι → Module.End ℂ E} {V : κ → Module.End ℂ E} {δ : κ → ι → ℂ} {nb : κ → Finset κ}
  {z : ℕ} {J l c : ℝ}

namespace LocalHops

variable (L : LocalHops G V δ nb z J)
include L

omit [Fintype ι] in
theorem square_apply_eq_zero_iff {n : ι} {x : E} : square G n x = 0 ↔ G n x = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [square_apply, h, map_zero]⟩
  have h1 : ⟪G n x, G n x⟫_ℂ = 0 := by
    rw [L.isSymmetric_gauss n x (G n x)]
    exact h ▸ inner_zero_right x
  exact inner_self_eq_zero.mp h1

omit [Fintype ι] in
/-- The terms `G_n²` have eigenvalues in `ℕ`. -/
theorem isPenalty : IsPenalty (square G) where
  isSymmetric n x y := by
    change ⟪G n (G n x), y⟫_ℂ = ⟪x, G n (G n y)⟫_ℂ
    rw [L.isSymmetric_gauss, L.isSymmetric_gauss]
  commute m n := by
    ext x
    have h := (((L.commute_gauss m n).mul_right (L.commute_gauss m n)).mul_left
      ((L.commute_gauss m n).mul_right (L.commute_gauss m n))).eq
    exact LinearMap.congr_fun h x
  exists_nat n μ hμ := by
    obtain ⟨x, hx⟩ := hμ.exists_hasEigenvector
    obtain ⟨y, hy, hy0, t, ht⟩ := exists_forall_apply_eq_smul_of_commute
      (T := fun _ : Unit ↦ G n) (fun _ ↦ L.isSymmetric_gauss n) (fun _ _ ↦ Commute.refl _)
      (W := eigenspace (square G n : E →ₗ[ℂ] E) (μ : ℂ)) (fun _ y hy ↦ mem_eigenspace_iff.mpr (by
        have h1 : G n (G n y) = (μ : ℂ) • y := mem_eigenspace_iff.mp hy
        change G n (G n (G n y)) = _ • G n y
        rw [h1, map_smul])) hx.1 hx.2
    obtain ⟨m, hm⟩ := L.exists_int n (t ())
      (hasEigenvalue_of_hasEigenvector ⟨mem_eigenspace_iff.mpr (ht ()), hy0⟩)
    refine ⟨m.natAbs ^ 2, ?_⟩
    have h1 : G n (G n y) = (μ : ℂ) • y := mem_eigenspace_iff.mp hy
    rw [ht (), map_smul, ht (), smul_smul, hm] at h1
    have h2 := smul_left_injective ℂ hy0 h1
    have h3 : (m : ℝ) * m = μ := by exact_mod_cast h2
    have h4 : ((m.natAbs : ℤ) : ℝ) ^ 2 = (m : ℝ) ^ 2 := by exact_mod_cast Int.natAbs_sq m
    rw [← h3, ← sq, ← h4]
    push_cast
    simp

/-- **The penalty and the hops are local terms** in the sense of
`LGT.SchriefferWolff.LocalTerms`. -/
theorem localTerms [CompleteSpace E] :
    LocalTerms (square G) (hop V) (support δ) nb z J where
  isSelfAdjoint_h n := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric).mpr
    (L.isPenalty.isSymmetric n)
  commute_h := L.isPenalty.commute
  periodic := L.isPenalty.periodic
  isSelfAdjoint_V := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric).mpr
    (by rw [coe_sum_hop]; exact L.isSymmetric_sum)
  commute_V_h k n hn := by
    have h0 : δ k n = 0 := by
      by_contra h
      exact hn (mem_support.mpr h)
    have h1 := L.shifts k n
    rw [h0, zero_smul, add_zero] at h1
    have h2 : Commute (V k) (G n) := h1.symm
    ext x
    exact LinearMap.congr_fun (h2.mul_right h2).eq x
  commute_V k m hm := by
    ext x
    exact LinearMap.congr_fun (L.commute k m hm).eq x
  disjoint k m hm := Finset.disjoint_left.mpr fun n hn hn' ↦
    (L.disjoint k m hm n).elim (mem_support.mp hn) (mem_support.mp hn')
  symm := L.symm
  card_le := L.card_le
  norm_le k := ContinuousLinearMap.opNorm_le_bound _ L.nonneg (L.norm_le k)

/-- **Every hop violates the Gauss law** at the generators that it shifts. -/
theorem isOffDiagonal : IsOffDiagonal (square G) (hop V) (support δ) := fun k ↦ by
  constructor
  · obtain ⟨n, hn⟩ := Function.ne_iff.mp (L.shift_ne_zero k)
    exact ⟨n, mem_support.mpr hn⟩
  · intro n hn x y hx hy
    rw [L.square_apply_eq_zero_iff] at hx hy
    have h1 : G n (V k x) = δ k n • V k x := by
      have h := LinearMap.congr_fun (L.shifts k n) x
      simp only [mul_apply_eq_comp, LinearMap.add_apply, LinearMap.smul_apply,
        one_apply_eq_self, hx, zero_add, map_smul] at h
      exact h
    have h2 := L.isSymmetric_gauss n y (V k x)
    rw [hy, inner_zero_left, h1, inner_smul_right] at h2
    exact (mul_eq_zero.mp h2.symm).resolve_left (mem_support.mp hn)

omit [Fintype ι] in
private theorem mem_iff (x : E) : x ∈ gaugeInvariant G ↔ ∀ n, square G n x = 0 := by
  rw [mem_gaugeInvariant]
  exact forall_congr' fun n ↦ L.square_apply_eq_zero_iff.symm

private theorem resolvent (hlc : l * c ≠ 0) (hc : ∀ k, ∑ n, δ k n ^ 2 = (c : ℂ)) :
    ∀ x ∈ gaugeInvariant G,
      (((l * c : ℝ) : ℂ)⁻¹ • 1 : Module.End ℂ E) ((∑ k, hop V k) x) ∈ (gaugeInvariant G)ᗮ ∧
        l • (∑ n, square G n) ((((l * c : ℝ) : ℂ)⁻¹ • 1 : Module.End ℂ E) ((∑ k, hop V k) x)) =
          (∑ k, hop V k) x := fun x hx ↦ by
  have h := resolvent_spec L.isSymmetric_gauss hlc L.shifts hc x hx
  rw [sum_hop_apply]
  exact ⟨h.1, (smul_sum_square_apply G l _).trans h.2⟩

/-- **On gauge-invariant vectors `T = -(λ c)⁻¹ P V² P`.** Source: arXiv:1503.02312, lines
1815–1834 (the second-order processes). -/
theorem effective_apply (hl : 0 < l) (hc0 : c ≠ 0) (hc : ∀ k, ∑ n, δ k n ^ 2 = (c : ℂ)) {x : E}
    (hx : x ∈ gaugeInvariant G) :
    effective G V l x = -(((l * c : ℝ) : ℂ)⁻¹ •
      (gaugeInvariant G).starProjection ((∑ k, V k) ((∑ k, V k) x))) := by
  let _ := FiniteDimensional.completeSpace ℂ E
  have h := L.localTerms.effectiveTerm_apply_of_mem L.isOffDiagonal L.isPenalty L.mem_iff
    (L.resolvent (mul_ne_zero hl.ne' hc0) hc) hl hx
  rw [coe_sum_hop, Feshbach.effective_smul_one_apply,
    Submodule.starProjection_eq_self_iff.mpr hx] at h
  exact h

/-- `T` is symmetric. -/
theorem isSymmetric_effective : (effective G V l).IsSymmetric := by
  let _ := FiniteDimensional.completeSpace ℂ E
  exact ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
    L.localTerms.isSelfAdjoint_effectiveTerm

/-- **`T` commutes with the penalty.** -/
theorem commute_effective : Commute (effective G V l) (penalty G (l : ℂ)) := by
  let _ := FiniteDimensional.completeSpace ℂ E
  have h := (L.localTerms.commute_effectiveTerm (lam := l)).symm.smul_right l
  refine LinearMap.ext fun x ↦ ?_
  have h1 := congrArg (fun Z : E →L[ℂ] E ↦ Z x) h.eq
  change effective G V l ((l • ∑ n, square G n) x) =
    (l • ∑ n, square G n) (effective G V l x) at h1
  rwa [smul_sum_square_apply, smul_sum_square_apply] at h1

/-- **The Gauss-law penalty to second order, with an error per term.** For `z J ≤ λ` there is a
unitary `W` with
`‖W (λ Σ_n G_n² + V) W⁻¹ - (λ Σ_n G_n² + T)‖ ≤ 300 |κ| z² J³ / λ²`,
where `T` commutes with the penalty and equals `-(λ c)⁻¹ P V² P` on the gauge-invariant subspace.
The error per term does not depend on the number of terms or of vertices. Source:
arXiv:1503.02312, lines 1749–1760 and 1815–1834, which gives the effective Hamiltonian and no
error bound. -/
theorem exists_isometry (hl : 0 < l) (hzJ : z * J ≤ l) :
    ∃ W : E ≃ₗᵢ[ℂ] E, ∀ x,
      ‖W ((penalty G (l : ℂ) + ∑ k, V k) (W.symm x)) -
          (penalty G (l : ℂ) + effective G V l) x‖ ≤
        300 * Fintype.card κ * z ^ 2 * J ^ 3 / l ^ 2 * ‖x‖ := by
  let _ := FiniteDimensional.completeSpace ℂ E
  obtain ⟨W, hW⟩ := L.localTerms.exists_isometry hl hzJ
  refine ⟨W, fun x ↦ ?_⟩
  have h := hW (W.symm x)
  rw [W.apply_symm_apply, W.symm.norm_map, norm_sub_rev, _root_.add_apply, _root_.add_apply,
    smul_sum_square_apply, smul_sum_square_apply,
    sum_hop_apply] at h
  exact h

omit [FiniteDimensional ℂ E] in
/-- `λ Σ_n G_n² + V` is symmetric. -/
theorem isSymmetric_hamiltonian (l : ℝ) : (penalty G (l : ℂ) + ∑ k, V k).IsSymmetric :=
  (isSymmetric_penalty L.isSymmetric_gauss l).add L.isSymmetric_sum

/-- `λ Σ_n G_n² + T` is symmetric. -/
theorem isSymmetric_penalty_add_effective :
    (penalty G (l : ℂ) + effective G V l).IsSymmetric :=
  (isSymmetric_penalty L.isSymmetric_gauss l).add L.isSymmetric_effective

/-- **All eigenvalues of `λ Σ_n G_n² + V` and of `λ Σ_n G_n² + T` agree within
`300 |κ| z² J³ / λ²`**, both sorted with multiplicity. -/
theorem abs_eigenvalues_sub_le (hl : 0 < l) (hzJ : z * J ≤ l) {d : ℕ}
    (hd : Module.finrank ℂ E = d) (i : Fin d) :
    |(L.isSymmetric_hamiltonian l).eigenvalues hd i -
        (L.isSymmetric_penalty_add_effective (l := l)).eigenvalues hd i| ≤
      300 * Fintype.card κ * z ^ 2 * J ^ 3 / l ^ 2 := by
  obtain ⟨W, hW⟩ := L.exists_isometry hl hzJ
  refine Perturbation.abs_eigenvalues_sub_le_of_isometry _ _ hd W (fun x ↦ ?_) i
  have h := hW (W x)
  rwa [W.symm_apply_apply, W.norm_map, norm_sub_rev] at h

omit [Fintype ι] in
/-- The effective Hamiltonian of the gauge-invariant subspace is symmetric. -/
theorem isSymmetric_effectiveOn (l c : ℝ) :
    (Feshbach.effectiveOn (gaugeInvariant G) (∑ k, V k)
      (((l * c : ℝ) : ℂ)⁻¹ • 1)).IsSymmetric :=
  Feshbach.isSymmetric_effectiveOn_smul_one L.isSymmetric_sum (by simp)

section Spectrum

variable (hl : 0 < l) (hc0 : c ≠ 0) (hc : ∀ k, ∑ n, δ k n ^ 2 = (c : ℂ))
include hl hc0 hc

/-- **Every eigenvalue of `-(λ c)⁻¹ P V² P` on the gauge-invariant subspace is an eigenvalue of
`λ Σ_n G_n² + V` within `300 |κ| z² J³ / λ²`.** -/
theorem exists_hasEigenvalue_abs_sub_le (hzJ : z * J ≤ l) {μ : ℝ}
    (hμ : HasEigenvalue (Feshbach.effectiveOn (gaugeInvariant G) (∑ k, V k)
      (((l * c : ℝ) : ℂ)⁻¹ • 1)) (μ : ℂ)) :
    ∃ e : ℝ, HasEigenvalue (penalty G (l : ℂ) + ∑ k, V k) (e : ℂ) ∧
      |μ - e| ≤ 300 * Fintype.card κ * z ^ 2 * J ^ 3 / l ^ 2 := by
  let _ := FiniteDimensional.completeSpace ℂ E
  have h := L.localTerms.exists_hasEigenvalue_abs_sub_le (μ := μ) L.isOffDiagonal L.isPenalty
    L.mem_iff (L.resolvent (mul_ne_zero hl.ne' hc0) hc) hl hzJ
  rw [coe_hamiltonian, coe_sum_hop] at h
  exact h hμ

/-- **Upper bounds for the low eigenvalues, with multiplicity**: the `j`-th lowest eigenvalue of
`λ Σ_n G_n² + V` is at most the `j`-th lowest eigenvalue of `-(λ c)⁻¹ P V² P` on the
gauge-invariant subspace plus `300 |κ| z² J³ / λ²`, for any number of terms (`j = m - i`). The
reverse inequality is not claimed: it needs the low-lying states to be gauge invariant. -/
theorem eigenvalues_le_effectiveOn (hzJ : z * J ≤ l) {d m : ℕ} (hd : Module.finrank ℂ E = d)
    (hm : Module.finrank ℂ (gaugeInvariant G) = m) (i : Fin m) (hi : d - m + i < d) :
    (L.isSymmetric_hamiltonian l).eigenvalues hd ⟨d - m + i, hi⟩ ≤
      (L.isSymmetric_effectiveOn l c).eigenvalues hm i +
        300 * Fintype.card κ * z ^ 2 * J ^ 3 / l ^ 2 := by
  let _ := FiniteDimensional.completeSpace ℂ E
  have h := L.localTerms.eigenvalues_le_effectiveOn L.isOffDiagonal L.isPenalty L.mem_iff
    (L.resolvent (mul_ne_zero hl.ne' hc0) hc) hl hzJ hd hm i hi
  simp only [coe_hamiltonian, coe_sum_hop] at h
  exact h

/-- **The ground energy for `|κ| J² ≲ λ²`**: if `z J + π |κ| z J² / λ ≤ λ`, the lowest eigenvalue
of `λ Σ_n G_n² + V` and that of `-(λ c)⁻¹ P V² P` on the gauge-invariant subspace differ by at
most `300 |κ| z² J³ / λ²`. -/
theorem abs_sub_le_of_card_le (hzJ : z * J + π * Fintype.card κ * z * J ^ 2 / l ≤ l) {e μ : ℝ}
    (he : IsLeast {e : ℝ | HasEigenvalue (penalty G (l : ℂ) + ∑ k, V k) (e : ℂ)} e)
    (hμ : IsLeast {μ : ℝ | HasEigenvalue (Feshbach.effectiveOn (gaugeInvariant G) (∑ k, V k)
      (((l * c : ℝ) : ℂ)⁻¹ • 1)) (μ : ℂ)} μ) :
    |e - μ| ≤ 300 * Fintype.card κ * z ^ 2 * J ^ 3 / l ^ 2 := by
  let _ := FiniteDimensional.completeSpace ℂ E
  have h := L.localTerms.abs_sub_le_of_card_le (e := e) (μ := μ) L.isOffDiagonal L.isPenalty
    L.mem_iff (L.resolvent (mul_ne_zero hl.ne' hc0) hc) L.nonneg hl hzJ
  rw [coe_hamiltonian, coe_sum_hop] at h
  exact h he hμ

/-- **The ground energy when the ground state of `λ Σ_n G_n² + T` is gauge invariant**: if the
lowest eigenvalue `μ` of `-(λ c)⁻¹ P V² P` on the gauge-invariant subspace is a lower bound of
`λ Σ_n G_n² + T` on the whole space, it is the lowest eigenvalue of `λ Σ_n G_n² + V` within
`300 |κ| z² J³ / λ²`. -/
theorem abs_sub_le_of_forall_le (hzJ : z * J ≤ l) {e μ : ℝ}
    (he : IsLeast {e : ℝ | HasEigenvalue (penalty G (l : ℂ) + ∑ k, V k) (e : ℂ)} e)
    (hμ : IsLeast {μ : ℝ | HasEigenvalue (Feshbach.effectiveOn (gaugeInvariant G) (∑ k, V k)
      (((l * c : ℝ) : ℂ)⁻¹ • 1)) (μ : ℂ)} μ)
    (hlow : ∀ x, μ * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, (penalty G (l : ℂ) + effective G V l) x⟫_ℂ) :
    |e - μ| ≤ 300 * Fintype.card κ * z ^ 2 * J ^ 3 / l ^ 2 := by
  let _ := FiniteDimensional.completeSpace ℂ E
  have h := L.localTerms.abs_sub_le_of_forall_le (e := e) (μ := μ) L.isOffDiagonal L.isPenalty
    L.mem_iff (L.resolvent (mul_ne_zero hl.ne' hc0) hc) hl hzJ
  rw [coe_hamiltonian, coe_sum_hop] at h
  refine h he hμ fun x ↦ (hlow x).trans_eq ?_
  rw [LinearMap.add_apply, ← smul_sum_square_apply]
  rfl

end Spectrum

end LocalHops

end GaussPenaltyUniform

end LGT
