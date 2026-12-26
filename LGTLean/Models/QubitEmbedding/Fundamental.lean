/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.QubitEmbedding.Algebra
import LGTLean.Realization.SpecialUnitaryGap
import LGTLean.Realization.UnitaryLinkHaar
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# The embedding algebra of the fundamental representation and its conjugate

The regularization `Q = {1, N, N̄}` of an `SU(N)` link in arXiv:2112.02090v1 keeps the
constants, the matrix entries `U_{ij}` and their conjugates, a space `H_Q` of dimension `2N² + 1`
(`LGT.QubitEmbedding.finrank_fundamentalSpace`). The source conjectures that for `N ≥ 4` the
embedding algebra is that of `SO(2N² + 1)`. **This holds for every `N ≥ 4`**
(`LGT.QubitEmbedding.embeddingAlgebra_fundamentalSpace`,
`LGT.QubitEmbedding.nonempty_embeddingAlgebra_equiv_so`).

## Proof

Let `⟨f⟩ = ∫ f dg` for the normalized Haar measure and

  `J(f, h) = 2 ⟨f⟩ ⟨h⟩ - ⟨f h⟩`

on `H_Q`: the form `-∫ f h` with the sign of the constants reversed. It is symmetric and
nondegenerate. The centre of `SU(N)` contains `ω = e^{2πi/N}`, and `ω, ω³ ≠ 1` for `N ≥ 4`, so
that the integral of one entry of `U` or `U†` and of a product of three of them vanishes. Hence for
`w` an entry of `U` or `U†` the projected multiplication operator is

  `P_Q w P_Q = w ∧ 1`, `f ↦ ⟨f⟩ w + ⟨w f⟩ 1`,

in terms of the rank-two operators `x ∧ y = J(y, ·) x - J(x, ·) y` of `so(J)`. The electric fields
are skew for `J` by invariance of the measure, so that the algebra is contained in `so(J)`. Since
`[x ∧ 1, y ∧ 1] = -x ∧ y` for `x, y` of mean zero, it contains all `x ∧ y`, which span `so(J)`.

For `N = 3` the integral of `U_{ij} U_{kl} U_{mn}` is not zero, and the source finds the algebra of
`SU(19)`.

## Reference

* H. Liu, S. Chandrasekharan, arXiv:2112.02090v1, `body.tex`, line 621.
-/

open Matrix ManyBody MeasureTheory Module

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LGT

namespace QubitEmbedding

open RepFunctions

variable {N : ℕ}

/-- The defining representation of `SU(N)`. -/
local notation "𝐃" => specialUnitaryHom (Fin N)

/-! ### The regularized link space -/

variable (N) in
/-- The entries of `U` and of `U†`. -/
def entries : Set (Space 𝐃) :=
  Set.range (fun p : Fin N × Fin N ↦ coeff 𝐃 p.1 p.2) ∪
    Set.range (fun p : Fin N × Fin N ↦ coeffInv 𝐃 p.1 p.2)

variable (N) in
/-- **The regularized link space `H_Q`** for `Q = {1, N, N̄}`: the span of the constants, of the
entries of `U` and of the entries of `U†`. -/
def fundamentalSpace : Submodule ℂ (Space 𝐃) :=
  Submodule.span ℂ (insert 1 (entries N))

instance : FiniteDimensional ℂ (fundamentalSpace N) :=
  FiniteDimensional.span_of_finite ℂ
    (((Set.finite_range _).union (Set.finite_range _)).insert _)

theorem one_mem_fundamentalSpace : (1 : Space 𝐃) ∈ fundamentalSpace N :=
  Submodule.subset_span (Set.mem_insert _ _)

theorem mem_fundamentalSpace {w : Space 𝐃} (hw : w ∈ entries N) : w ∈ fundamentalSpace N :=
  Submodule.subset_span (Set.mem_insert_of_mem _ hw)

theorem conj_mem_fundamentalSpace {f : Space 𝐃} (hf : f ∈ fundamentalSpace N) :
    conj specialUnitaryHom_mem_unitaryGroup f ∈ fundamentalSpace N := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    rcases hf with rfl | ⟨p, rfl⟩ | ⟨p, rfl⟩
    · rw [show conj specialUnitaryHom_mem_unitaryGroup (1 : Space 𝐃) = 1 from
        RepFunctions.ext fun g ↦ by simp]
      exact one_mem_fundamentalSpace
    · rw [conj_coeff]
      exact mem_fundamentalSpace (.inr ⟨(_, _), rfl⟩)
    · rw [conj_coeffInv]
      exact mem_fundamentalSpace (.inl ⟨(_, _), rfl⟩)
  | zero =>
    rw [show conj specialUnitaryHom_mem_unitaryGroup (0 : Space 𝐃) = 0
      from RepFunctions.ext fun g ↦ by simp]
    exact Submodule.zero_mem _
  | add f h _ _ hf hh =>
    rw [conj_add]
    exact Submodule.add_mem _ hf hh
  | smul r f _ hf =>
    rw [conj_smul]
    exact Submodule.smul_mem _ _ hf

/-! ### The centre -/

/-- The scalar matrix of a root of unity, an element of the centre of `SU(N)`. -/
def centre {ω : ℂ} (hω : ω ^ N = 1) (hω' : ω * star ω = 1) : specialUnitaryGroup (Fin N) ℂ :=
  ⟨ω • 1, mem_specialUnitaryGroup_iff.2
    ⟨mem_unitaryGroup_iff.2 (by
      simp [smul_smul, mul_comm _ ω, show ω * (starRingEnd ℂ) ω = 1 from hω']), by simp [hω]⟩⟩

section Centre

variable {ω : ℂ} (hω : ω ^ N = 1) (hω' : ω * star ω = 1)

theorem leftHom_centre_coeff (a b : Fin N) :
    leftHom 𝐃 (centre hω hω') (coeff 𝐃 a b) = star ω • coeff 𝐃 a b := by
  refine RepFunctions.ext fun g ↦ ?_
  have h : ((centre hω hω')⁻¹ * g).val = star ω • g.val := by
    change star (ω • (1 : Matrix (Fin N) (Fin N) ℂ)) * g.val = _
    simp
  rw [leftHom_apply, leftTranslate_apply, RepFunctions.smul_apply, coeff_apply, coeff_apply,
    specialUnitaryHom_apply, h]
  rfl

theorem leftHom_centre_coeffInv (a b : Fin N) :
    leftHom 𝐃 (centre hω hω') (coeffInv 𝐃 a b) = ω • coeffInv 𝐃 a b := by
  refine RepFunctions.ext fun g ↦ ?_
  have h : ((centre hω hω')⁻¹ * g)⁻¹.val = ω • g⁻¹.val := by
    rw [_root_.mul_inv_rev, inv_inv]
    change g⁻¹.val * (ω • (1 : Matrix (Fin N) (Fin N) ℂ)) = _
    simp
  rw [leftHom_apply, leftTranslate_apply, RepFunctions.smul_apply, coeffInv_apply, coeffInv_apply,
    specialUnitaryHom_apply, h]
  rfl

theorem exists_leftHom_centre {w : Space 𝐃} (hw : w ∈ entries N) :
    ∃ c, (c = ω ∨ c = star ω) ∧ leftHom 𝐃 (centre hω hω') w = c • w := by
  rcases hw with ⟨p, rfl⟩ | ⟨p, rfl⟩
  · exact ⟨_, .inr rfl, leftHom_centre_coeff hω hω' _ _⟩
  · exact ⟨_, .inl rfl, leftHom_centre_coeffInv hω hω' _ _⟩

end Centre

/-- For `k` not divisible by `N` there is a central element `ω` with `ω^k ≠ 1`: the primitive
root of unity. -/
theorem exists_centre (hN : N ≠ 0) :
    ∃ ω : ℂ, ω ^ N = 1 ∧ ω * star ω = 1 ∧ ∀ k, 0 < k → k < N → ω ^ k ≠ 1 := by
  have h := Complex.isPrimitiveRoot_exp N hN
  refine ⟨_, h.pow_eq_one, ?_, fun k hk hk' ↦ h.pow_ne_one_of_pos_of_lt hk.ne' hk'⟩
  have h1 := Complex.norm_eq_one_of_pow_eq_one h.pow_eq_one hN
  have h2 := Complex.mul_conj' (Complex.exp (2 * Real.pi * Complex.I / N))
  rw [h1] at h2
  simpa using h2

/-! ### The dimension -/

/-- **The matrix entries of `SU(N)` are linearly independent functions** for `N ≥ 3`: the second
derivatives at `1` in the directions `E_{ij}` and `E_{jk}` with `j ≠ i, k` isolate the coefficient
of `U_{ik}`. -/
theorem eq_zero_of_sum_coeff (hN : 3 ≤ N) {c : Fin N × Fin N → ℂ}
    (h : ∑ p, c p • coeff 𝐃 p.1 p.2 = 0) : c = 0 := by
  refine funext fun ⟨i, k⟩ ↦ ?_
  obtain ⟨j, hj⟩ : ∃ j : Fin N, j ∉ ({i, k} : Finset (Fin N)) := by
    by_contra! hall
    have h1 := Finset.card_le_card (fun j _ ↦ hall j : Finset.univ ⊆ ({i, k} : Finset (Fin N)))
    have h2 := Finset.card_le_two (a := i) (b := k)
    rw [Finset.card_univ, Fintype.card_fin] at h1
    omega
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
  have hv : ∀ X Y : lieAlgebra 𝐃, ∀ a b,
      (leftGen 𝐃 Y (leftGen 𝐃 X (coeff 𝐃 a b))).val 1 = (X.val * Y.val) a b := fun X Y a b ↦ by
    rw [leftGen_coeff, map_neg, map_sum, RepFunctions.neg_apply, RepFunctions.sum_apply,
      Matrix.mul_apply, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [map_smul, RepFunctions.smul_apply, leftGen_coeff_apply, map_one, mul_one]
    ring
  have h1 := congrArg (fun f ↦ (leftGen 𝐃 (tracelessUnit j k)
    (leftGen 𝐃 (tracelessUnit i j) f)).val 1) h
  have hij : (tracelessUnit i j).val * (tracelessUnit j k).val = Matrix.single i k (1 : ℂ) := by
    simp [tracelessUnit, Ne.symm hj.1, hj.2]
  simp only [map_sum, map_smul, RepFunctions.sum_apply, RepFunctions.smul_apply, hv, hij,
    map_zero] at h1
  rw [Finset.sum_eq_single (i, k)] at h1
  · simpa using h1
  · intro p _ hp
    rw [Matrix.single_apply, ite_eq_right_iff.2, mul_zero]
    rintro ⟨rfl, rfl⟩
    exact absurd rfl hp
  · simp

/-- The constants and the entries of `U` and `U†`, as a family of functions. -/
def family : Option (Fin N × Fin N ⊕ Fin N × Fin N) → Space 𝐃
  | none => 1
  | some (.inl p) => coeff 𝐃 p.1 p.2
  | some (.inr p) => coeffInv 𝐃 p.1 p.2

theorem range_family : Set.range (family (N := N)) = insert 1 (entries N) := by
  ext f
  constructor
  · rintro ⟨_ | p | p, rfl⟩
    · exact .inl rfl
    · exact .inr (.inl ⟨p, rfl⟩)
    · exact .inr (.inr ⟨p, rfl⟩)
  · rintro (rfl | ⟨p, rfl⟩ | ⟨p, rfl⟩)
    · exact ⟨none, rfl⟩
    · exact ⟨some (.inl p), rfl⟩
    · exact ⟨some (.inr p), rfl⟩

/-- The constants and the entries of `U` and `U†` are linearly independent for `N ≥ 3`. -/
theorem linearIndependent_family (hN : 3 ≤ N) : LinearIndependent ℂ (family (N := N)) := by
  refine Fintype.linearIndependent_iff.2 fun c hc ↦ ?_
  rw [Fintype.sum_option, Fintype.sum_sum_type] at hc
  obtain ⟨ω, h1, h2, h3⟩ := exists_centre (N := N) (by omega)
  have h4 := h3 1 one_pos (by omega)
  have h5 := h3 2 two_pos (by omega)
  rw [pow_one] at h4
  let f₁ : Space 𝐃 := ∑ p, c (some (.inl p)) • coeff 𝐃 p.1 p.2
  let f₂ : Space 𝐃 := ∑ p, c (some (.inr p)) • coeffInv 𝐃 p.1 p.2
  let Z := leftHom 𝐃 (centre h1 h2)
  have hZ₁ : Z f₁ = star ω • f₁ := by
    simp only [Z, f₁, map_sum, map_smul, leftHom_centre_coeff, Finset.smul_sum, smul_comm (star ω)]
  have hZ₂ : Z f₂ = ω • f₂ := by
    simp only [Z, f₂, map_sum, map_smul, leftHom_centre_coeffInv, Finset.smul_sum, smul_comm ω]
  have hZ₀ : Z 1 = 1 := by
    simp only [Z, leftHom_apply, map_one]
  have e0 : c none • (1 : Space 𝐃) + (f₁ + f₂) = 0 := hc
  have e1 : c none • (1 : Space 𝐃) + (star ω • f₁ + ω • f₂) = 0 := by
    have := congrArg Z e0
    simpa only [map_add, map_smul, hZ₀, hZ₁, hZ₂, map_zero] using this
  have e2 : c none • (1 : Space 𝐃) + (star ω • star ω • f₁ + ω • ω • f₂) = 0 := by
    have := congrArg Z e1
    simpa only [map_add, map_smul, hZ₀, hZ₁, hZ₂, map_zero] using this
  have hf₂ : f₂ = 0 := by
    have h : ((ω - 1) * (ω - star ω)) • f₂ = 0 := by
      linear_combination (norm := module) e2 - e1 - star ω • (e1 - e0)
    refine (smul_eq_zero.1 h).resolve_left (mul_ne_zero (sub_ne_zero.2 h4) (sub_ne_zero.2 ?_))
    intro h
    rw [← h] at h2
    exact h5 (by rw [sq, h2])
  have hf₁ : f₁ = 0 := by
    have h : (star ω - 1) • f₁ = 0 := by
      rw [hf₂] at e0 e1
      linear_combination (norm := module) e1 - e0
    refine (smul_eq_zero.1 h).resolve_left (sub_ne_zero.2 fun h ↦ h4 ?_)
    rw [h, mul_one] at h2
    exact h2
  have hc₀ : c none = 0 := by
    rw [hf₁, hf₂, add_zero, add_zero] at e0
    have := congrArg (fun f : Space 𝐃 ↦ f.val 1) e0
    simpa using this
  have hf₂' : ∑ p : Fin N × Fin N, c (some (.inr p)) • coeff 𝐃 p.1 p.2 = 0 := by
    have := congrArg (inversion 𝐃) hf₂
    simpa only [f₂, map_sum, map_smul, inversion_coeffInv, map_zero] using this
  rintro (_ | p | p)
  · exact hc₀
  · exact congrFun (eq_zero_of_sum_coeff hN hf₁) p
  · exact congrFun (eq_zero_of_sum_coeff hN hf₂') p

/-- **`dim H_Q = 2N² + 1`** for `Q = {1, N, N̄}` and `N ≥ 3`. -/
theorem finrank_fundamentalSpace (hN : 3 ≤ N) :
    finrank ℂ (fundamentalSpace N) = 2 * N ^ 2 + 1 := by
  rw [fundamentalSpace, ← range_family, finrank_span_eq_card (linearIndependent_family hN)]
  simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

/-! ### Integrals -/

variable [MeasurableSpace (specialUnitaryGroup (Fin N) ℂ)]
  [BorelSpace (specialUnitaryGroup (Fin N) ℂ)] (μ : Measure (specialUnitaryGroup (Fin N) ℂ))
  [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]

/-- The mean value `⟨f⟩ = ∫ f dg` over `SU(N)`. -/
local notation "𝐄" => RepFunctions.integral μ (continuous_specialUnitaryHom (n := Fin N))

theorem integral_eq_zero_of_leftHom {f : Space 𝐃} {g : specialUnitaryGroup (Fin N) ℂ} {c : ℂ}
    (h : leftHom 𝐃 g f = c • f) (hc : c ≠ 1) : 𝐄 f = 0 := by
  have h1 := integral_leftHom μ continuous_specialUnitaryHom g f
  rw [h, map_smul, smul_eq_mul] at h1
  have h2 : (c - 1) * 𝐄 f = 0 := by rw [sub_mul, h1, one_mul, sub_self]
  exact (mul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 hc)

omit [μ.IsMulLeftInvariant] in
theorem integral_one : 𝐄 1 = 1 := by
  rw [integral_apply]
  change ∫ _, (1 : ℂ) ∂μ = 1
  simp

/-- The mean value of an entry of `U` or `U†` vanishes. -/
theorem integral_entry (hN : 4 ≤ N) {w : Space 𝐃} (hw : w ∈ entries N) : 𝐄 w = 0 := by
  obtain ⟨ω, h1, h2, h3⟩ := exists_centre (N := N) (by omega)
  have h4 := h3 1 one_pos (by omega)
  rw [pow_one] at h4
  obtain ⟨c, hc, h⟩ := exists_leftHom_centre h1 h2 hw
  refine integral_eq_zero_of_leftHom μ h ?_
  rcases hc with rfl | rfl
  · exact h4
  · intro h5
    rw [h5, mul_one] at h2
    exact h4 h2

/-- The mean value of a product of three entries of `U` or `U†` vanishes for `N ≥ 4`. -/
theorem integral_three (hN : 4 ≤ N) {w w' w'' : Space 𝐃} (hw : w ∈ entries N)
    (hw' : w' ∈ entries N) (hw'' : w'' ∈ entries N) : 𝐄 (w * w' * w'') = 0 := by
  obtain ⟨ω, h1, h2, h3⟩ := exists_centre (N := N) (by omega)
  have h4 := h3 1 one_pos (by omega)
  have h5 := h3 3 (by omega) (by omega)
  rw [pow_one] at h4
  obtain ⟨c, hc, h⟩ := exists_leftHom_centre h1 h2 hw
  obtain ⟨c', hc', h'⟩ := exists_leftHom_centre h1 h2 hw'
  obtain ⟨c'', hc'', h''⟩ := exists_leftHom_centre h1 h2 hw''
  refine integral_eq_zero_of_leftHom μ (g := centre h1 h2) (c := c * c' * c'') ?_ ?_
  · rw [leftHom_apply] at h h' h'' ⊢
    rw [map_mul, map_mul, h, h', h'']
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
    congr 1
    ring
  · have h6 : star ω ≠ 1 := fun h ↦ h4 (by rw [h, mul_one] at h2; exact h2)
    have h7 : star ω * star ω * star ω ≠ 1 := fun h ↦ h5 (by
      calc ω ^ 3 = ω ^ 3 * (star ω * star ω * star ω) := by rw [h, mul_one]
        _ = (ω * star ω) ^ 3 := by ring
        _ = 1 := by rw [h2, one_pow])
    have h8 : ω * ω * ω ≠ 1 := fun h ↦ h5 (by rw [← h]; ring)
    rcases hc with hc | hc <;> rcases hc' with hc' | hc' <;> rcases hc'' with hc'' | hc'' <;>
      rw [hc, hc', hc''] <;>
      first
      | exact h8
      | exact h7
      | (intro h; apply h4; linear_combination h - ω * h2)
      | (intro h; apply h6; linear_combination h - star ω * h2)

/-- The identity `⟨f⟩⟨h w⟩ + ⟨w f⟩⟨h⟩ = ⟨h w f⟩` for `f, h ∈ H_Q` and an entry `w` of `U` or
`U†`. -/
theorem integral_mul_entry (hN : 4 ≤ N) {w f h : Space 𝐃} (hw : w ∈ entries N)
    (hf : f ∈ fundamentalSpace N) (hh : h ∈ fundamentalSpace N) :
    𝐄 (h * (w * f)) = 𝐄 f * 𝐄 (h * w) + 𝐄 (w * f) * 𝐄 h := by
  induction hf using Submodule.span_induction with
  | zero => simp
  | add f f' _ _ hf hf' =>
    simp only [mul_add, map_add, hf, hf']
    ring
  | smul r f _ hf =>
    simp only [mul_smul_comm, map_smul, hf, smul_eq_mul]
    ring
  | mem f hf =>
    induction hh using Submodule.span_induction with
    | zero => simp
    | add h h' _ _ hh hh' =>
      simp only [add_mul, map_add, hh, hh']
      ring
    | smul r h _ hh =>
      simp only [smul_mul_assoc, map_smul, hh, smul_eq_mul]
      ring
    | mem h hh =>
      rcases hf with rfl | hf <;> rcases hh with rfl | hh
      · simp [integral_one, integral_entry μ hN hw]
      · simp [integral_one, integral_entry μ hN hw]
      · simp [integral_one, integral_entry μ hN hw]
      · rw [← mul_assoc, integral_three μ hN hh hw hf, integral_entry μ hN hf,
          integral_entry μ hN hh]
        simp

/-! ### The form -/

/-- The form `J(f, h) = 2⟨f⟩⟨h⟩ - ⟨f h⟩` on `H_Q`. -/
def meanForm : LinearMap.BilinForm ℂ (fundamentalSpace N) :=
  ((2 : ℂ) • (LinearMap.mul ℂ ℂ).compl₁₂ 𝐄 𝐄 - (LinearMap.mul ℂ (Space 𝐃)).compr₂ 𝐄).compl₁₂
    (fundamentalSpace N).subtype (fundamentalSpace N).subtype

omit [μ.IsMulLeftInvariant] in
theorem meanForm_apply (f h : fundamentalSpace N) :
    meanForm μ f h = 2 * (𝐄 f * 𝐄 h) - 𝐄 (f.val * h.val) :=
  rfl

omit [μ.IsMulLeftInvariant] in
theorem meanForm_symm (f h : fundamentalSpace N) : meanForm μ f h = meanForm μ h f := by
  rw [meanForm_apply, meanForm_apply, mul_comm f.val, mul_comm (𝐄 f)]

variable [μ.IsOpenPosMeasure]

omit [μ.IsMulLeftInvariant] in
theorem meanForm_nondegenerate (f : fundamentalSpace N) (h : ∀ h, meanForm μ f h = 0) :
    f = 0 := by
  have h0 : 𝐄 f = 0 := by
    have := h ⟨1, one_mem_fundamentalSpace⟩
    rw [meanForm_apply, mul_one, integral_one] at this
    linear_combination this
  have h1 := h ⟨_, conj_mem_fundamentalSpace f.property⟩
  rw [meanForm_apply, h0, zero_mul, mul_zero, zero_sub, neg_eq_zero, mul_comm] at h1
  exact Subtype.ext ((haarInner_self_eq_zero μ continuous_specialUnitaryHom
    specialUnitaryHom_mem_unitaryGroup).1 h1)

/-- The constant function as an element of `H_Q`. -/
def one : fundamentalSpace N :=
  ⟨1, one_mem_fundamentalSpace⟩

/-- The projected operator `A_Q` on `H_Q`. -/
local notation "𝐏" => compress μ continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup
  (fundamentalSpace N)

/-- **The projected link variables have rank two**: `P_Q w P_Q = w ∧ 1` for an entry `w` of `U` or
`U†` and `N ≥ 4`. -/
theorem compress_mul_entry (hN : 4 ≤ N) {w : Space 𝐃} (hw : w ∈ entries N)
    {A : Module.End ℂ (Space 𝐃)} (hA : ∀ f, A f = w * f) :
    𝐏 A = wedge (meanForm μ) ⟨w, mem_fundamentalSpace hw⟩ one := by
  refine LinearMap.ext fun f ↦ ?_
  rw [compress_apply]
  refine proj_eq μ _ _ _ fun h hh ↦ ?_
  have h1 := integral_mul_entry μ hN hw f.property
    (conj_mem_fundamentalSpace hh)
  have h2 : (wedge (meanForm μ) ⟨w, mem_fundamentalSpace hw⟩ one f : fundamentalSpace N).val =
      𝐄 f • w + 𝐄 (w * f) • 1 := by
    rw [wedge_apply, meanForm_apply, meanForm_apply]
    simp only [one, one_mul, integral_one, integral_entry μ hN hw, Submodule.coe_sub,
      Submodule.coe_smul]
    module
  rw [h2, hA, haarInner, haarInner, h1, mul_add, map_add, mul_smul_comm, mul_smul_comm, map_smul,
    map_smul, mul_one, smul_eq_mul, smul_eq_mul]

theorem compress_linkU (hN : 4 ≤ N) (a b : Fin N) : 𝐏 (linkU 𝐃 a b) =
    wedge (meanForm μ) ⟨coeff 𝐃 a b, mem_fundamentalSpace (.inl ⟨(a, b), rfl⟩)⟩ one :=
  compress_mul_entry μ hN (.inl ⟨(a, b), rfl⟩) fun f ↦ linkU_apply _ a b f

theorem compress_linkUrev (hN : 4 ≤ N) (a b : Fin N) : 𝐏 (linkUrev 𝐃 a b) =
    wedge (meanForm μ) ⟨coeffInv 𝐃 a b, mem_fundamentalSpace (.inr ⟨(a, b), rfl⟩)⟩ one :=
  compress_mul_entry μ hN (.inr ⟨(a, b), rfl⟩) fun f ↦ linkUrev_apply _ a b f

omit [μ.IsMulLeftInvariant] in
/-- A projected operator that is skew for `∫ f h` and maps into functions of mean zero is skew
for `J`. -/
theorem compress_mem_skewAdjoint_meanForm {A : Module.End ℂ (Space 𝐃)} (h0 : ∀ f, 𝐄 (A f) = 0)
    (hA : ∀ f h, 𝐄 (A f * h) = -𝐄 (f * A h)) :
    𝐏 A ∈ skewAdjointLieSubalgebra (meanForm μ) := by
  have key : ∀ f, ∀ h ∈ fundamentalSpace N, 𝐄 ((proj μ continuous_specialUnitaryHom
      specialUnitaryHom_mem_unitaryGroup (fundamentalSpace N) f : Space 𝐃) * h) = 𝐄 (f * h) :=
    fun f h hh ↦ by
      rw [mul_comm, ← haarInner_conj μ _ specialUnitaryHom_mem_unitaryGroup,
        haarInner_proj μ _ _ _ (conj_mem_fundamentalSpace hh), haarInner_conj, mul_comm]
  have key1 : ∀ f, 𝐄 (proj μ continuous_specialUnitaryHom
      specialUnitaryHom_mem_unitaryGroup (fundamentalSpace N) f : Space 𝐃) = 𝐄 f := fun f ↦ by
    simpa using key f 1 one_mem_fundamentalSpace
  refine mem_skewAdjointLieSubalgebra.2 fun f h ↦ ?_
  rw [meanForm_symm μ f, meanForm_apply, meanForm_apply, compress_apply, compress_apply, key1,
    key1, h0, h0, key _ _ h.property, key _ _ f.property, hA, mul_comm f.val]
  ring

/-! ### The embedding algebra -/

/-- The embedding algebra of `Q = {1, N, N̄}`. -/
local notation "𝐐" => embeddingAlgebra μ continuous_specialUnitaryHom
  specialUnitaryHom_mem_unitaryGroup (fundamentalSpace N)

theorem embeddingAlgebra_le_meanForm [μ.IsMulRightInvariant] (hN : 4 ≤ N) :
    𝐐 ≤ skewAdjointLieSubalgebra (meanForm μ) := by
  refine LieSubalgebra.lieSpan_le.2 ?_
  rintro _ ((⟨X, rfl⟩ | ⟨X, rfl⟩) | (⟨p, rfl⟩ | ⟨p, rfl⟩))
  · refine compress_mem_skewAdjoint_meanForm μ (integral_leftGen μ _ X) fun f h ↦ ?_
    have := integral_leftGen μ (continuous_specialUnitaryHom (n := Fin N)) X (f * h)
    rw [leftGen_mul, map_add, mul_comm h] at this
    exact eq_neg_of_add_eq_zero_right this
  · refine compress_mem_skewAdjoint_meanForm μ (integral_rightGen μ _ X) fun f h ↦ ?_
    have := integral_rightGen μ (continuous_specialUnitaryHom (n := Fin N)) X (f * h)
    rw [rightGen_mul, map_add, mul_comm h] at this
    exact eq_neg_of_add_eq_zero_right this
  · change 𝐏 (linkU 𝐃 p.1 p.2) ∈ _
    rw [compress_linkU μ hN]
    exact wedge_mem (meanForm_symm μ) _ _
  · change 𝐏 (linkUrev 𝐃 p.1 p.2) ∈ _
    rw [compress_linkUrev μ hN]
    exact wedge_mem (meanForm_symm μ) _ _

/-- The operators `x ∧ 1` belong to the embedding algebra. -/
theorem wedge_one_mem (hN : 4 ≤ N) (x : fundamentalSpace N) :
    wedge (meanForm μ) x one ∈ 𝐐 := by
  refine wedge_mem_of_span (W := (𝐐).toSubmodule) (fun w hw ↦ ?_) x
  rcases hw with rfl | ⟨p, rfl⟩ | ⟨p, rfl⟩
  · exact (wedge_self (J := meanForm μ) one).symm ▸ zero_mem _
  · have h : 𝐏 (linkU 𝐃 p.1 p.2) ∈ 𝐐 := LieSubalgebra.subset_lieSpan (.inr (.inl ⟨p, rfl⟩))
    rw [compress_linkU μ hN] at h
    exact h
  · have h : 𝐏 (linkUrev 𝐃 p.1 p.2) ∈ 𝐐 := LieSubalgebra.subset_lieSpan (.inr (.inr ⟨p, rfl⟩))
    rw [compress_linkUrev μ hN] at h
    exact h

/-- **The embedding algebra of `Q = {1, N, N̄}` for `N ≥ 4` is `so(J)`** for the form
`J(f, h) = 2⟨f⟩⟨h⟩ - ⟨f h⟩` on `H_Q`. -/
theorem embeddingAlgebra_fundamentalSpace [μ.IsMulRightInvariant] (hN : 4 ≤ N) :
    𝐐 = skewAdjointLieSubalgebra (meanForm μ) := by
  refine le_antisymm (embeddingAlgebra_le_meanForm μ hN) ?_
  refine skewAdjoint_le_of_wedge_unit_mem (meanForm_symm μ) (meanForm_nondegenerate μ) (e := one)
    ?_ (wedge_one_mem μ hN)
  rw [meanForm_apply]
  simp only [one, mul_one, integral_one]
  norm_num

/-- **The conjecture of arXiv:2112.02090v1 on `Q = {1, N, N̄}` holds**: for `N ≥ 4` the qubit
embedding algebra is the Lie algebra of `SO(2N² + 1)`, the antisymmetric matrices of this size,
over the complex numbers. The source states the conjecture in `body.tex`, line 621. -/
theorem nonempty_embeddingAlgebra_equiv_so [μ.IsMulRightInvariant] (hN : 4 ≤ N) :
    Nonempty (𝐐 ≃ₗ⁅ℂ⁆ LieAlgebra.Orthogonal.so (Fin (2 * N ^ 2 + 1)) ℂ) := by
  have h := nonempty_equiv_so (meanForm_symm μ) (meanForm_nondegenerate μ)
  rw [finrank_fundamentalSpace (by omega)] at h
  exact embeddingAlgebra_fundamentalSpace μ hN ▸ h

end QubitEmbedding

end LGT

end
