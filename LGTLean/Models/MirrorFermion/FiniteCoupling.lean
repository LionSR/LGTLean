/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.MirrorFermion.Determinant
import LGTLean.Models.MirrorFermion.Pfaffian
import Mathlib.Topology.Instances.Matrix

/-!
# Mirror fermions of a Yukawa–Higgs model at finite Yukawa coupling: a sign problem

J. Giedt and E. Poppitz, arXiv:hep-lat/0701004v2, study mirror Ginsparg–Wilson fermions coupled to
a unitary Higgs field in two dimensions. At infinite Yukawa coupling `y` the kinetic term drops
out, and the fermion determinant has one sign for all Higgs fields if the ratio `h` of the
Majorana to the Dirac coupling is at least `1`
(`LGT.MirrorFermion.exists_det_neuberger_eq_ofReal`). At finite `y` the weight is a Pfaffian. The
source reports (`chilatt3.tex`, lines 1636–1672) that for `y = 10` its complex
phase fluctuates in the fourth digit, which is "hardly" a complex phase problem. It makes no claim
for small `y`.

This file shows that the sign property does not extend to all `y`. On every `N × N` lattice with
`N ≥ 3` and for every `h ≠ ±1`, the Pfaffians for the constant Higgs field and for the plane wave
`φ_x = e^{2πi x₁/N}` have a quotient with negative real part at
small `y`:

  `Pf(wave) / (y² Pf(constant)) → -(h² + 1)/4 · cot²(π/N)` as `y → 0`

(`LGT.MirrorFermion.tendsto_pfaffian_wave_div`,
`LGT.MirrorFermion.eventually_re_pfaffian_wave_div_neg`). The fermion measure of the source
multiplies both Pfaffians by the same factor, and the order of the variables changes both by the
same sign, so the quotient does not depend on them.

## Proof

At `y = 0` the only zero modes are the four variables with momentum `0`. Eliminating the others
gives an effective matrix of size four. For the constant field it is the Yukawa matrix of the zero
modes, of first order in `y`, with Pfaffian `y² (h² - 1)`. The wave has no component of momentum
zero, so its effective matrix is of second order, from the exchange of one mode of momentum `±q`.
-/

open Matrix ComplexConjugate Filter Topology

noncomputable section

namespace LGT

namespace MirrorFermion

variable {N : ℕ} [NeZero N]

/-! ### The matrix at finite coupling -/

/-- The variables `((α, ᾱ), (β, β̄))` of the mirror fermions in momentum space. -/
abbrev MirrorIndex (N : ℕ) : Type :=
  (Site N ⊕ Site N) ⊕ (Site N ⊕ Site N)

/-- The antisymmetric matrix of the kinetic term `∑_k λ_k ᾱ_k α_k`. Source: `mirrorkinetic`. -/
def kineticMatrix (lam : Site N → ℂ) : Matrix (Site N ⊕ Site N) (Site N ⊕ Site N) ℂ :=
  fromBlocks 0 (-diagonal lam) (diagonal lam) 0

/-- The antisymmetric matrix of the Yukawa terms at `y = 1`. -/
def yukawaMatrix (lam e : Site N → ℂ) (h : ℝ) (η : Site N → ℝ) :
    Matrix (MirrorIndex N) (MirrorIndex N) ℂ :=
  fromBlocks 0 (mirrorMatrix lam e h η) (-(mirrorMatrix lam e h η)ᵀ) 0

/-- **The matrix `𝓜` of the mirror fermions at the Yukawa coupling `y`**: the action is
`½ v^T 𝓜 v` for the vector `v = ((α, ᾱ), (β, β̄))`. Source: `mirrorkinetic`, `diracmirror`. -/
def fullMatrix (lam e : Site N → ℂ) (y h : ℝ) (η : Site N → ℝ) :
    Matrix (MirrorIndex N) (MirrorIndex N) ℂ :=
  fromBlocks (kineticMatrix lam) 0 0 (kineticMatrix lam) + (y : ℂ) • yukawaMatrix lam e h η

variable (lam e : Site N → ℂ) (y h : ℝ) (η : Site N → ℝ)

theorem fullMatrix_transpose : (fullMatrix lam e y h η)ᵀ = -fullMatrix lam e y h η := by
  have h1 : (kineticMatrix lam)ᵀ = -kineticMatrix lam := by
    rw [kineticMatrix, fromBlocks_transpose, fromBlocks_neg]
    simp
  rw [fullMatrix, transpose_add, transpose_smul, fromBlocks_transpose, h1, yukawaMatrix,
    fromBlocks_transpose, neg_add, ← smul_neg, fromBlocks_neg, fromBlocks_neg]
  simp

theorem fullMatrix_self (i : MirrorIndex N) : fullMatrix lam e y h η i i = 0 := by
  rcases i with (k | k) | (k | k) <;> simp [fullMatrix, kineticMatrix, yukawaMatrix]

/-! ### Zero modes and the others -/

/-- The four variables of momentum zero. -/
def zeroMode : Fin 4 → MirrorIndex N :=
  ![.inl (.inl 0), .inl (.inr 0), .inr (.inl 0), .inr (.inr 0)]

/-- The momenta different from zero. -/
abbrev NonzeroSite (N : ℕ) : Type :=
  {k : Site N // k ≠ 0}

/-- The labels of the variables of momentum different from zero. -/
abbrev MassiveIndex (N : ℕ) : Type :=
  (NonzeroSite N ⊕ NonzeroSite N) ⊕ (NonzeroSite N ⊕ NonzeroSite N)

/-- The variables of momentum different from zero. -/
def massive : MassiveIndex N → MirrorIndex N :=
  Sum.map (Sum.map Subtype.val Subtype.val) (Sum.map Subtype.val Subtype.val)

/-- The massive variables in the order `α_k, ᾱ_k, …, β_k, β̄_k, …`. -/
def massiveList (N : ℕ) [NeZero N] : List (MirrorIndex N) :=
  (Finset.univ : Finset (NonzeroSite N)).toList.flatMap
      (fun k ↦ [.inl (.inl k.val), .inl (.inr k.val)]) ++
    (Finset.univ : Finset (NonzeroSite N)).toList.flatMap
      (fun k ↦ [.inr (.inl k.val), .inr (.inr k.val)])

theorem massive_mem (j : MassiveIndex N) : massive j ∈ massiveList N := by
  rcases j with (k | k) | (k | k) <;> simp [massive, massiveList]

theorem exists_massive_eq {i : MirrorIndex N} (hi : i ∈ massiveList N) :
    ∃ j, massive j = i := by
  simp only [massiveList, List.mem_append, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ,
    true_and, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with ⟨k, rfl | rfl⟩ | ⟨k, rfl | rfl⟩
  · exact ⟨.inl (.inl k), rfl⟩
  · exact ⟨.inl (.inr k), rfl⟩
  · exact ⟨.inr (.inl k), rfl⟩
  · exact ⟨.inr (.inr k), rfl⟩

/-- All variables, the zero modes first. -/
def modeList (N : ℕ) [NeZero N] : List (MirrorIndex N) :=
  (List.finRange 4).map zeroMode ++ massiveList N

theorem mem_modeList (i : MirrorIndex N) : i ∈ modeList N := by
  have h4 : ∀ a : Fin 4, (zeroMode a : MirrorIndex N) ∈ modeList N := fun a ↦
    List.mem_append_left _ (List.mem_map_of_mem (List.mem_finRange a))
  rcases i with (k | k) | (k | k) <;> by_cases hk : k = 0
  · exact hk ▸ h4 0
  · exact List.mem_append_right _ (massive_mem (.inl (.inl ⟨k, hk⟩)))
  · exact hk ▸ h4 1
  · exact List.mem_append_right _ (massive_mem (.inl (.inr ⟨k, hk⟩)))
  · exact hk ▸ h4 2
  · exact List.mem_append_right _ (massive_mem (.inr (.inl ⟨k, hk⟩)))
  · exact hk ▸ h4 3
  · exact List.mem_append_right _ (massive_mem (.inr (.inr ⟨k, hk⟩)))

theorem length_modeList : (modeList N).length = Fintype.card (MirrorIndex N) := by
  have h1 : Fintype.card (NonzeroSite N) + 1 = Fintype.card (Site N) := by
    have := Fintype.card_subtype_compl (fun k : Site N ↦ k = 0)
    rw [Fintype.card_subtype_eq] at this
    have h2 : 0 < Fintype.card (Site N) := Fintype.card_pos
    change Fintype.card {k : Site N // ¬k = 0} + 1 = _
    omega
  simp only [modeList, massiveList, List.length_append, List.length_map, List.length_finRange,
    List.length_flatMap, List.length_cons, List.length_nil, Fintype.card_sum, List.map_const',
    List.sum_replicate, Finset.length_toList, Finset.card_univ, smul_eq_mul]
  omega

theorem nodup_modeList : (modeList N).Nodup := by
  classical
  have h1 : (modeList N).toFinset = Finset.univ :=
    Finset.eq_univ_of_forall fun i ↦ List.mem_toFinset.2 (mem_modeList i)
  rw [← Multiset.coe_nodup, ← Multiset.toFinset_card_eq_card_iff_nodup]
  change (modeList N).toFinset.card = (modeList N).length
  rw [h1, Finset.card_univ, length_modeList]

/-! ### The massive block -/

/-- The massive block. -/
def massiveBlock : Matrix (MassiveIndex N) (MassiveIndex N) ℂ :=
  (fullMatrix lam e y h η).submatrix massive massive

/-- The inverse of the kinetic matrix of the massive modes. -/
def massiveInverse : Matrix (MassiveIndex N) (MassiveIndex N) ℂ :=
  fromBlocks
    (fromBlocks 0 (diagonal fun k ↦ (lam k.val)⁻¹) (-diagonal fun k ↦ (lam k.val)⁻¹) 0) 0 0
    (fromBlocks 0 (diagonal fun k ↦ (lam k.val)⁻¹) (-diagonal fun k ↦ (lam k.val)⁻¹) 0)

variable {lam}

theorem massiveBlock_zero_mul_inverse (hlam : ∀ k, k ≠ 0 → lam k ≠ 0) :
    massiveBlock lam e 0 h η * massiveInverse lam = 1 := by
  have h1 : massiveBlock lam e 0 h η = fromBlocks
      (fromBlocks 0 (-diagonal fun k : NonzeroSite N ↦ lam k.val)
        (diagonal fun k ↦ lam k.val) 0) 0 0
      (fromBlocks 0 (-diagonal fun k ↦ lam k.val) (diagonal fun k ↦ lam k.val) 0) := by
    ext i j
    rcases i with (k | k) | (k | k) <;> rcases j with (l | l) | (l | l) <;>
      simp [massiveBlock, massive, fullMatrix, kineticMatrix, diagonal_apply, Subtype.ext_iff]
  have h2 : (diagonal fun k : NonzeroSite N ↦ lam k.val) *
      (diagonal fun k ↦ (lam k.val)⁻¹) = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    exact congrArg diagonal (funext fun k ↦ mul_inv_cancel₀ (hlam k.val k.property))
  have h3 : fromBlocks 0 (-diagonal fun k : NonzeroSite N ↦ lam k.val)
      (diagonal fun k : NonzeroSite N ↦ lam k.val) 0 *
      fromBlocks 0 (diagonal fun k : NonzeroSite N ↦ (lam k.val)⁻¹)
        (-diagonal fun k : NonzeroSite N ↦ (lam k.val)⁻¹) 0 = 1 := by
    rw [fromBlocks_multiply]
    simp only [zero_mul, mul_zero, neg_mul, mul_neg, neg_neg, add_zero, zero_add, h2]
    exact fromBlocks_one
  rw [h1, massiveInverse, fromBlocks_multiply, h3]
  simp only [zero_mul, mul_zero, add_zero, zero_add]
  exact fromBlocks_one

variable (lam)

theorem continuous_fullMatrix (i j : MirrorIndex N) :
    Continuous fun y : ℝ ↦ fullMatrix lam e y h η i j := by
  simp only [fullMatrix, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  fun_prop

theorem continuous_massiveBlock : Continuous fun y : ℝ ↦ massiveBlock lam e y h η :=
  continuous_matrix fun _ _ ↦ continuous_fullMatrix lam e h η _ _

variable {lam}

theorem isUnit_det_massiveBlock_zero (hlam : ∀ k, k ≠ 0 → lam k ≠ 0) :
    IsUnit (massiveBlock lam e 0 h η).det :=
  isUnit_det_of_right_inverse (massiveBlock_zero_mul_inverse e h η hlam)

theorem eventually_isUnit_det (hlam : ∀ k, k ≠ 0 → lam k ≠ 0) :
    ∀ᶠ y : ℝ in 𝓝 0, IsUnit (massiveBlock lam e y h η).det := by
  have h1 : Tendsto (fun y : ℝ ↦ (massiveBlock lam e y h η).det) (𝓝 0)
      (𝓝 (massiveBlock lam e 0 h η).det) :=
    (continuous_massiveBlock lam e h η).matrix_det.tendsto 0
  filter_upwards [h1.eventually_ne (isUnit_det_massiveBlock_zero e h η hlam).ne_zero] with y hy
  exact isUnit_iff_ne_zero.2 hy

theorem tendsto_massiveBlock_inv (hlam : ∀ k, k ≠ 0 → lam k ≠ 0) :
    Tendsto (fun y : ℝ ↦ (massiveBlock lam e y h η)⁻¹) (𝓝 0) (𝓝 (massiveInverse lam)) := by
  have h0 := isUnit_det_massiveBlock_zero e h η hlam
  have h1 : massiveInverse lam = (massiveBlock lam e 0 h η).det⁻¹ •
      (massiveBlock lam e 0 h η).adjugate := by
    rw [← inv_eq_right_inv (massiveBlock_zero_mul_inverse e h η hlam), inv_def,
      Ring.inverse_eq_inv']
  have h2 : (fun y : ℝ ↦ (massiveBlock lam e y h η)⁻¹) = fun y : ℝ ↦
      (massiveBlock lam e y h η).det⁻¹ • (massiveBlock lam e y h η).adjugate := by
    funext y
    rw [inv_def, Ring.inverse_eq_inv']
  rw [h1, h2]
  have hc := continuous_massiveBlock lam e h η
  exact ((hc.matrix_det.tendsto 0).inv₀ h0.ne_zero).smul (hc.matrix_adjugate.tendsto 0)

theorem pfaffianList_massive_zero_ne_zero (hlam : ∀ k, k ≠ 0 → lam k ≠ 0) :
    pfaffianList (fullMatrix lam e 0 h η) (massiveList N) ≠ 0 := by
  have hn : (Finset.univ : Finset (NonzeroSite N)).toList.Nodup := Finset.nodup_toList _
  have hz : ∀ k ∈ (Finset.univ : Finset (NonzeroSite N)).toList, -lam k.val ≠ 0 := fun k _ ↦
    neg_ne_zero.2 (hlam k.val k.property)
  refine ne_of_eq_of_ne (pfaffianList_append _ _ _ ?_) (mul_ne_zero
    (ne_of_eq_of_ne (pfaffianList_flatMap_pair _ (fun k : NonzeroSite N ↦ Sum.inl (Sum.inl k.val))
      (fun k ↦ Sum.inl (Sum.inr k.val)) _ hn ?_) ?_)
    (ne_of_eq_of_ne (pfaffianList_flatMap_pair _ (fun k : NonzeroSite N ↦ Sum.inr (Sum.inl k.val))
      (fun k ↦ Sum.inr (Sum.inr k.val)) _ hn ?_) ?_))
  · intro a ha b hb
    obtain ⟨k, -, hk⟩ := List.mem_flatMap.1 ha
    obtain ⟨l, -, hl⟩ := List.mem_flatMap.1 hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk hl
    rcases hk with rfl | rfl <;> rcases hl with rfl | rfl <;> simp [fullMatrix]
  · intro a b hab
    have hab' : a.val ≠ b.val := fun h ↦ hab (Subtype.ext h)
    simp [fullMatrix, kineticMatrix, hab']
  · refine List.prod_ne_zero fun h0 ↦ ?_
    obtain ⟨k, hk, hk0⟩ := List.mem_map.1 h0
    exact hz k hk (by simpa [fullMatrix, kineticMatrix] using hk0)
  · intro a b hab
    have hab' : a.val ≠ b.val := fun h ↦ hab (Subtype.ext h)
    simp [fullMatrix, kineticMatrix, hab']
  · refine List.prod_ne_zero fun h0 ↦ ?_
    obtain ⟨k, hk, hk0⟩ := List.mem_map.1 h0
    exact hz k hk (by simpa [fullMatrix, kineticMatrix] using hk0)

/-! ### The effective matrix of the zero modes -/

variable (lam)

/-- The coupling of the zero modes to the massive modes. -/
def zeroRow : Matrix (Fin 4) (MassiveIndex N) ℂ :=
  (yukawaMatrix lam e h η).submatrix zeroMode massive

/-- The coupling of the massive modes to the zero modes. -/
def zeroCol : Matrix (MassiveIndex N) (Fin 4) ℂ :=
  (yukawaMatrix lam e h η).submatrix massive zeroMode

variable {lam}

theorem fullMatrix_zeroMode_massive (a : Fin 4) (j : MassiveIndex N) :
    fullMatrix lam e y h η (zeroMode a) (massive j) = y * zeroRow lam e h η a j := by
  have hk : ∀ k : NonzeroSite N, (0 : Site N) ≠ k.val := fun k ↦ k.property.symm
  fin_cases a <;> rcases j with (k | k) | (k | k) <;>
    simp [fullMatrix, zeroMode, massive, kineticMatrix, zeroRow, hk k]

theorem fullMatrix_massive_zeroMode (a : Fin 4) (j : MassiveIndex N) :
    fullMatrix lam e y h η (massive j) (zeroMode a) = y * zeroCol lam e h η j a := by
  have hk : ∀ k : NonzeroSite N, k.val ≠ (0 : Site N) := fun k ↦ k.property
  fin_cases a <;> rcases j with (k | k) | (k | k) <;>
    simp [fullMatrix, zeroMode, massive, kineticMatrix, zeroCol, hk k]

theorem fullMatrix_zeroMode (h0 : lam 0 = 0) (a b : Fin 4) :
    fullMatrix lam e y h η (zeroMode a) (zeroMode b) =
      y * yukawaMatrix lam e h η (zeroMode a) (zeroMode b) := by
  fin_cases a <;> fin_cases b <;>
    simp [fullMatrix, zeroMode, kineticMatrix, h0]

/-- The elimination of the massive modes. -/
theorem pfaffianList_modeList (h0 : lam 0 = 0) (hu : IsUnit (massiveBlock lam e y h η).det) :
    pfaffianList (fullMatrix lam e y h η) (modeList N) =
      pfaffianList (fun a b ↦ y * yukawaMatrix lam e h η (zeroMode a) (zeroMode b) -
        y ^ 2 * (zeroRow lam e h η * (massiveBlock lam e y h η)⁻¹ * zeroCol lam e h η) a b)
          (List.finRange 4) * pfaffianList (fullMatrix lam e y h η) (massiveList N) := by
  let c : Matrix (Fin 4) (MassiveIndex N) ℂ :=
    -((y : ℂ) • (zeroRow lam e h η * (massiveBlock lam e y h η)⁻¹))
  have hc : (y : ℂ) • zeroRow lam e h η + c * massiveBlock lam e y h η = 0 := by
    simp only [c]
    rw [Matrix.neg_mul, Matrix.smul_mul, Matrix.mul_assoc, nonsing_inv_mul _ hu, Matrix.mul_one,
      add_neg_cancel]
  rw [modeList, pfaffianList_schur (fullMatrix_transpose lam e y h η) (fullMatrix_self lam e y h η)
    zeroMode massive _ _ massive_mem (fun i hi ↦ exists_massive_eq hi) c]
  · congr 1
    refine pfaffianList_congr fun a _ b _ ↦ ?_
    rw [fullMatrix_zeroMode e y h η h0, sub_eq_add_neg]
    congr 1
    have h1 : ∀ i, c a i * fullMatrix lam e y h η (massive i) (zeroMode b) =
        -((y : ℂ) ^ 2 * ((zeroRow lam e h η * (massiveBlock lam e y h η)⁻¹) a i *
          zeroCol lam e h η i b)) := fun i ↦ by
      rw [fullMatrix_massive_zeroMode]
      simp only [c, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [Finset.sum_congr rfl fun i _ ↦ h1 i, Finset.sum_neg_distrib, ← Finset.mul_sum,
      Matrix.mul_apply (M := zeroRow lam e h η * (massiveBlock lam e y h η)⁻¹)]
  · intro a j
    have := congrFun (congrFun hc a) j
    rw [Matrix.add_apply, Matrix.mul_apply] at this
    rw [fullMatrix_zeroMode_massive]
    exact this

/-! ### Plane waves of the Higgs field -/

/-- The Higgs field `φ_x = e^{iη_x} = e^{2πi q·x/N}`. -/
def planeField (q x : Site N) : ℝ :=
  2 * Real.pi * (q.1.val * x.1.val + q.2.val * x.2.val) / N

theorem exp_planeField (q x : Site N) :
    Complex.exp (Complex.I * planeField q x) = wave q x := by
  have h1 : wave q x = Complex.exp (2 * Real.pi * Complex.I *
      ((q.1.val * x.1.val + q.2.val * x.2.val : ℕ) : ℤ) / N) := by
    rw [← ZMod.stdAddChar_coe, wave]
    push_cast
    simp only [ZMod.natCast_zmod_val]
  rw [h1, planeField]
  congr 1
  push_cast
  ring

theorem higgs_planeField (q k : Site N) :
    higgs (planeField q) k = if k = q then 1 else 0 := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  have h1 : ∀ x, wave (-k) x * Complex.exp (Complex.I * planeField q x) = wave x (q - k) :=
    fun x ↦ by rw [exp_planeField, wave_mul_wave, wave_comm, neg_add_eq_sub]
  rw [higgs, Finset.sum_congr rfl fun x _ ↦ h1 x, sum_wave]
  by_cases h : k = q
  · rw [ite_eq_left h, ite_eq_left (sub_eq_zero.2 h.symm)]
    field_simp
  · rw [ite_eq_right h, ite_eq_right (sub_ne_zero.2 (Ne.symm h)), mul_zero]

theorem higgsStar_planeField (q k : Site N) :
    higgsStar (planeField q) k = if k = -q then 1 else 0 := by
  have h1 : conj (higgsStar (planeField q) k) = if k = -q then 1 else 0 := by
    rw [conj_higgsStar, higgs_planeField]
    exact if_congr neg_eq_iff_eq_neg rfl rfl
  have h2 := congrArg conj h1
  rw [Complex.conj_conj] at h2
  rw [h2]
  split_ifs <;> simp

/-! ### The constant field -/

theorem zeroRow_constant : zeroRow lam e h (planeField 0) = 0 := by
  ext a j
  have h1 : ∀ k : NonzeroSite N, k.val ≠ 0 := fun k ↦ k.property
  fin_cases a <;> rcases j with (k | k) | (k | k) <;>
    simp [zeroRow, yukawaMatrix, mirrorMatrix, zeroMode, massive, higgs_planeField,
      higgsStar_planeField, h1 k]

theorem pfaffianList_constant (h0 : lam 0 = 0) (e0 : e 0 = 1)
    (hu : IsUnit (massiveBlock lam e y h (planeField 0)).det) :
    pfaffianList (fullMatrix lam e y h (planeField 0)) (modeList N) =
      (y : ℂ) ^ 2 * (h ^ 2 - 1) *
        pfaffianList (fullMatrix lam e y h (planeField 0)) (massiveList N) := by
  rw [pfaffianList_modeList e y h _ h0 hu, zeroRow_constant, Matrix.zero_mul, Matrix.zero_mul]
  congr 1
  have hl : List.finRange 4 = [0, 1, 2, 3] := rfl
  rw [hl, pfaffianList_four]
  simp [yukawaMatrix, mirrorMatrix, zeroMode, higgs_planeField, higgsStar_planeField, h0, e0]
  linear_combination (-(y : ℂ) ^ 2 * h ^ 2) * Complex.I_sq

/-! ### A wave -/

variable {q : Site N}

theorem yukawaMatrix_zeroMode_wave (hq : q ≠ 0) (a b : Fin 4) :
    yukawaMatrix lam e h (planeField q) (zeroMode a) (zeroMode b) = 0 := by
  fin_cases a <;> fin_cases b <;>
    simp [yukawaMatrix, mirrorMatrix, zeroMode, higgs_planeField, higgsStar_planeField, hq, hq.symm]

/-- The Pfaffian of the effective matrix for a wave at `y = 0`, without the factor `y⁴`. -/
theorem pfaffianList_wave_limit (h0 : lam 0 = 0) (e0 : e 0 = 1) (hq : q ≠ 0)
    (hlq : lam q ≠ 0) (hl : lam (-q) = lam q) (heq : e q ≠ 0) (he : e (-q) = -e q) :
    pfaffianList (fun a b ↦ -(zeroRow lam e h (planeField q) * massiveInverse lam *
      zeroCol lam e h (planeField q)) a b) (List.finRange 4) =
        (h ^ 2 - 1) * ((h ^ 2 + 1) * ((2 - lam q) / (2 * lam q)) ^ 2) := by
  have hq' : -q ≠ 0 := neg_ne_zero.2 hq
  have hT : ∀ a b, (zeroRow lam e h (planeField q) * massiveInverse lam *
      zeroCol lam e h (planeField q)) a b =
      ∑ k : NonzeroSite N, (lam k.val)⁻¹ *
        (zeroRow lam e h (planeField q) a (.inl (.inl k)) *
            zeroCol lam e h (planeField q) (.inl (.inr k)) b -
          zeroRow lam e h (planeField q) a (.inl (.inr k)) *
            zeroCol lam e h (planeField q) (.inl (.inl k)) b +
          (zeroRow lam e h (planeField q) a (.inr (.inl k)) *
            zeroCol lam e h (planeField q) (.inr (.inr k)) b -
          zeroRow lam e h (planeField q) a (.inr (.inr k)) *
            zeroCol lam e h (planeField q) (.inr (.inl k)) b)) := fun a b ↦ by
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    simp only [Fintype.sum_sum_type, Matrix.mul_apply, massiveInverse, fromBlocks_apply₁₁,
      fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul,
      Matrix.neg_apply, diagonal_apply, ite_mul, neg_mul, Finset.sum_const_zero, zero_add,
      add_zero, Finset.sum_neg_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hqq : q ≠ -q := fun h1 ↦ heq (by
    have h2 := he
    rw [← h1] at h2
    linear_combination h2 / 2)
  have hsum : ∀ (F : NonzeroSite N → ℂ), (∀ k, k.val ≠ q → k.val ≠ -q → F k = 0) →
      ∑ k, F k = F ⟨q, hq⟩ + F ⟨-q, hq'⟩ := fun F hF ↦ by
    classical
    have hne : (⟨q, hq⟩ : NonzeroSite N) ≠ ⟨-q, hq'⟩ := fun h1 ↦ hqq (congrArg Subtype.val h1)
    rw [← Finset.sum_pair hne]
    refine (Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_).symm
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    exact hF k (fun h1 ↦ hk.1 (Subtype.ext h1)) fun h1 ↦ hk.2 (Subtype.ext h1)
  have t01 : (zeroRow lam e h (planeField q) * massiveInverse lam *
      zeroCol lam e h (planeField q)) 0 1 =
      -((h ^ 2 + 1) * ((2 - lam q) / (2 * lam q)) / e q) := by
    rw [hT, hsum _ fun k h1 h2 ↦ ?_]
    · simp [zeroRow, zeroCol, yukawaMatrix, mirrorMatrix, zeroMode, massive, higgs_planeField,
        higgsStar_planeField, h0, e0, hl, he, hqq, hqq.symm]
      field_simp
      ring_nf
      simp only [Complex.I_sq]
      ring
    · have h3 : ¬-k.val = q := fun h3 ↦ h2 (neg_eq_iff_eq_neg.1 h3)
      simp [zeroRow, zeroCol, yukawaMatrix, mirrorMatrix, zeroMode, massive, higgs_planeField,
        higgsStar_planeField, h1, h2, h3]
  have t23 : (zeroRow lam e h (planeField q) * massiveInverse lam *
      zeroCol lam e h (planeField q)) 2 3 =
      -((h ^ 2 - 1) * ((2 - lam q) / (2 * lam q)) * e q) := by
    rw [hT, hsum _ fun k h1 h2 ↦ ?_]
    · simp [zeroRow, zeroCol, yukawaMatrix, mirrorMatrix, zeroMode, massive, higgs_planeField,
        higgsStar_planeField, h0, e0, hl, he, hqq, hqq.symm]
      field_simp
      ring_nf
      simp only [Complex.I_sq]
      ring
    · have h3 : ¬-k.val = q := fun h3 ↦ h2 (neg_eq_iff_eq_neg.1 h3)
      simp [zeroRow, zeroCol, yukawaMatrix, mirrorMatrix, zeroMode, massive, higgs_planeField,
        higgsStar_planeField, h2, h3]
  have t02 : ∀ a b : Fin 2, (zeroRow lam e h (planeField q) * massiveInverse lam *
      zeroCol lam e h (planeField q)) (Fin.castAdd 2 a) (Fin.natAdd 2 b) = 0 := fun a b ↦ by
    rw [hT]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    fin_cases a <;> fin_cases b <;> simp [zeroRow, zeroCol, yukawaMatrix, zeroMode, massive]
  have hl4 : List.finRange 4 = [0, 1, 2, 3] := rfl
  have z1 := t02 0 0
  have z2 := t02 0 1
  change (zeroRow lam e h (planeField q) * massiveInverse lam *
    zeroCol lam e h (planeField q)) 0 2 = 0 at z1
  change (zeroRow lam e h (planeField q) * massiveInverse lam *
    zeroCol lam e h (planeField q)) 0 3 = 0 at z2
  rw [hl4, pfaffianList_four, t01, t23, z1, z2]
  field_simp
  ring

/-! ### The quotient of the two Pfaffians -/

theorem pfaffianList_wave (h0 : lam 0 = 0) (hq : q ≠ 0)
    (hu : IsUnit (massiveBlock lam e y h (planeField q)).det) :
    pfaffianList (fullMatrix lam e y h (planeField q)) (modeList N) =
      (y : ℂ) ^ 4 * pfaffianList (fun a b ↦ -(zeroRow lam e h (planeField q) *
        (massiveBlock lam e y h (planeField q))⁻¹ * zeroCol lam e h (planeField q)) a b)
          (List.finRange 4) *
        pfaffianList (fullMatrix lam e y h (planeField q)) (massiveList N) := by
  have hl4 : List.finRange 4 = [0, 1, 2, 3] := rfl
  rw [pfaffianList_modeList e y h _ h0 hu]
  congr 1
  simp only [yukawaMatrix_zeroMode_wave e h hq, hl4, pfaffianList_four]
  ring

/-- **The quotient of the Pfaffians of a wave and of the constant field** at small Yukawa coupling,
for general eigenvalues and phases and for any order `l` of the variables. -/
theorem tendsto_pfaffianList_div (hlam : ∀ k, k ≠ 0 → lam k ≠ 0) (h0 : lam 0 = 0) (e0 : e 0 = 1)
    (hq : q ≠ 0) (hl : lam (-q) = lam q) (heq : e q ≠ 0) (he : e (-q) = -e q) (hh : h ^ 2 ≠ 1)
    {l : List (MirrorIndex N)} (hn : l.Nodup) (hall : ∀ i, i ∈ l) :
    Tendsto (fun y : ℝ ↦ pfaffianList (fullMatrix lam e y h (planeField q)) l /
        ((y : ℂ) ^ 2 * pfaffianList (fullMatrix lam e y h (planeField 0)) l)) (𝓝[≠] 0)
      (𝓝 ((h ^ 2 + 1) * ((2 - lam q) / (2 * lam q)) ^ 2)) := by
  obtain ⟨s, hs, hperm⟩ := exists_pfaffianList_perm (R := ℂ)
    ((List.perm_ext_iff_of_nodup hn nodup_modeList).2 fun i ↦ ⟨fun _ ↦ mem_modeList i,
      fun _ ↦ hall i⟩)
  have hs0 : s ≠ 0 := left_ne_zero_of_mul_eq_one hs
  have hh' : (h : ℂ) ^ 2 - 1 ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hh)
  let T : ℝ → Fin 4 → Fin 4 → ℂ := fun y a b ↦ -(zeroRow lam e h (planeField q) *
    (massiveBlock lam e y h (planeField q))⁻¹ * zeroCol lam e h (planeField q)) a b
  let P : Site N → ℝ → ℂ := fun r y ↦
    pfaffianList (fullMatrix lam e y h (planeField r)) (massiveList N)
  have hP : ∀ r, Tendsto (P r) (𝓝 0) (𝓝 (P r 0)) := fun r ↦
    tendsto_pfaffianList (fun a b ↦ (continuous_fullMatrix lam e h (planeField r) a b).tendsto 0) _
  have hP0 : P q 0 = P 0 0 := by
    simp only [P]
    refine pfaffianList_congr fun a _ b _ ↦ ?_
    simp [fullMatrix]
  have hne : P 0 0 ≠ 0 := pfaffianList_massive_zero_ne_zero e h (planeField 0) hlam
  have hT : Tendsto (fun y ↦ pfaffianList (T y) (List.finRange 4)) (𝓝 0)
      (𝓝 ((h ^ 2 - 1) * ((h ^ 2 + 1) * ((2 - lam q) / (2 * lam q)) ^ 2))) := by
    rw [← pfaffianList_wave_limit e h h0 e0 hq (hlam q hq) hl heq he]
    refine tendsto_pfaffianList (fun a b ↦ ?_) _
    have hc : Continuous fun X : Matrix (MassiveIndex N) (MassiveIndex N) ℂ ↦
        -(zeroRow lam e h (planeField q) * X * zeroCol lam e h (planeField q)) a b :=
      (((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).matrix_elem
        a b).neg
    exact (hc.tendsto _).comp (tendsto_massiveBlock_inv e h (planeField q) hlam)
  have hlim : Tendsto (fun y ↦ pfaffianList (T y) (List.finRange 4) / (h ^ 2 - 1) *
      (P q y / P 0 y)) (𝓝[≠] 0) (𝓝 ((h ^ 2 + 1) * ((2 - lam q) / (2 * lam q)) ^ 2)) := by
    have h1 := (hT.div_const ((h : ℂ) ^ 2 - 1)).mul ((hP q).div (hP 0) hne)
    rw [hP0, div_self hne, mul_one, mul_div_cancel_left₀ _ hh'] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  have e1 := eventually_isUnit_det e h (planeField q) hlam
  have e2 := eventually_isUnit_det e h (planeField 0) hlam
  have e3 := (hP 0).eventually_ne hne
  filter_upwards [nhdsWithin_le_nhds e1, nhdsWithin_le_nhds e2, nhdsWithin_le_nhds e3,
    self_mem_nhdsWithin] with y h1 h2 h3 h4
  have hy : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h4
  have h5 := hperm _ (fullMatrix_transpose lam e y h (planeField q))
    (fullMatrix_self lam e y h (planeField q))
  have h6 := hperm _ (fullMatrix_transpose lam e y h (planeField 0))
    (fullMatrix_self lam e y h (planeField 0))
  rw [h5, h6, pfaffianList_wave e y h h0 hq h1, pfaffianList_constant e y h h0 e0 h2]
  change pfaffianList (T y) (List.finRange 4) / (h ^ 2 - 1) * (P q y / P 0 y) =
    s * ((y : ℂ) ^ 4 * pfaffianList (T y) (List.finRange 4) * P q y) /
      ((y : ℂ) ^ 2 * (s * ((y : ℂ) ^ 2 * (h ^ 2 - 1) * P 0 y)))
  field_simp

/-! ### The Neuberger operator of the source -/

omit [NeZero N] in
theorem neubergerEigenvalue_zero : neubergerEigenvalue (0 : Site N) = 0 := by
  simp [neubergerEigenvalue, neubergerA, neubergerB, neubergerC]

omit [NeZero N] in
theorem neubergerPhase_zero : neubergerPhase (0 : Site N) = 1 := by
  simp [neubergerPhase, neubergerB, neubergerC]

/-- The only zero mode has momentum zero. -/
theorem neubergerEigenvalue_ne_zero {k : Site N} (hk : k ≠ 0) : neubergerEigenvalue k ≠ 0 := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  intro h
  have hre : neubergerA k = 0 := by
    have := congrArg Complex.re h
    simpa [neubergerEigenvalue] using this
  have him : neubergerB k ^ 2 + neubergerC k ^ 2 = 0 := by
    have := congrArg Complex.im h
    have h1 : √(neubergerB k ^ 2 + neubergerC k ^ 2) = 0 := by
      simpa [neubergerEigenvalue] using this
    exact (Real.sqrt_eq_zero (by positivity)).1 h1
  have hB : neubergerB k = 0 := by nlinarith [sq_nonneg (neubergerB k), sq_nonneg (neubergerC k)]
  have hC : neubergerC k = 0 := by nlinarith [sq_nonneg (neubergerB k), sq_nonneg (neubergerC k)]
  have hsin : ∀ n : ZMod N, Real.sin (Real.pi * n.val / N) = 0 → n = 0 := fun n hn ↦ by
    have h1 : Real.pi * n.val / N < Real.pi := by
      rw [div_lt_iff₀ hN]
      exact mul_lt_mul_of_pos_left (by exact_mod_cast ZMod.val_lt n) Real.pi_pos
    by_contra h2
    have h3 : (0 : ℝ) < n.val := by
      exact_mod_cast Nat.pos_of_ne_zero fun h ↦ h2 ((ZMod.val_eq_zero n).1 h)
    exact (Real.sin_pos_of_pos_of_lt_pi (by positivity) h1).ne' hn
  have e1 := Real.sin_sq_add_cos_sq (Real.pi * k.1.val / N)
  have e2 := Real.sin_sq_add_cos_sq (Real.pi * k.2.val / N)
  have key : Real.sin (Real.pi * k.1.val / N) = 0 ∧ Real.sin (Real.pi * k.2.val / N) = 0 := by
    rw [neubergerA] at hre
    rw [neubergerB] at hB
    rw [neubergerC] at hC
    generalize Real.sin (Real.pi * k.1.val / N) = s₁ at *
    generalize Real.sin (Real.pi * k.2.val / N) = s₂ at *
    generalize Real.cos (Real.pi * k.1.val / N) = c₁ at *
    generalize Real.cos (Real.pi * k.2.val / N) = c₂ at *
    have hr : 0 < √(1 + 8 * s₁ ^ 2 * s₂ ^ 2) := Real.sqrt_pos.2 (by positivity)
    have h1 : 0 < 1 - 2 * s₁ ^ 2 - 2 * s₂ ^ 2 := by
      have h2 := (sub_eq_zero.1 hre).symm
      rw [div_eq_one_iff_eq hr.ne'] at h2
      rwa [h2]
    have h3 := (div_eq_zero_iff.1 hB).resolve_right hr.ne'
    have h4 := (div_eq_zero_iff.1 hC).resolve_right hr.ne'
    have hc₁ : c₁ ≠ 0 := fun h ↦ by rw [h] at e1; nlinarith [sq_nonneg s₂]
    have hc₂ : c₂ ≠ 0 := fun h ↦ by rw [h] at e2; nlinarith [sq_nonneg s₁]
    exact ⟨by simpa [hc₁] using h4, by simpa [hc₂] using h3⟩
  exact hk (Prod.ext (hsin _ key.1) (hsin _ key.2))

section Wave

variable (hN : 3 ≤ N)

include hN

omit [NeZero N] in
private theorem val_one_eq : ((1 : ZMod N).val : ℝ) = 1 := by
  have : Fact (1 < N) := ⟨by omega⟩
  rw [ZMod.val_one, Nat.cast_one]

private theorem angle_neg : Real.pi * ((-1 : ZMod N).val : ℝ) / N = Real.pi - Real.pi / N := by
  have : Fact (1 < N) := ⟨by omega⟩
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  have h1 : (-1 : ZMod N).val = N - 1 := by
    rw [ZMod.neg_val, ite_eq_right one_ne_zero, ZMod.val_one]
  rw [h1, Nat.cast_sub (by omega), Nat.cast_one]
  field_simp

omit [NeZero N] in
private theorem sin_pos_wave : 0 < Real.sin (Real.pi / N) := by
  have h1 : (3 : ℝ) ≤ N := by exact_mod_cast hN
  exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (div_lt_self Real.pi_pos (by linarith))

omit [NeZero N] in
private theorem cos_pos_wave : 0 < Real.cos (Real.pi / N) := by
  have h1 : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have h2 : Real.pi / N < Real.pi / 2 :=
    div_lt_div_of_pos_left Real.pi_pos two_pos (by linarith)
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, show 0 < Real.pi / N by positivity], h2⟩

private theorem neuberger_wave :
    neubergerEigenvalue ((1, 0) : Site N) = 2 * Real.sin (Real.pi / N) *
        (Real.sin (Real.pi / N) + Complex.I * Real.cos (Real.pi / N)) ∧
      neubergerEigenvalue (-(1, 0) : Site N) = neubergerEigenvalue ((1, 0) : Site N) ∧
      neubergerPhase ((1, 0) : Site N) = 1 ∧ neubergerPhase (-(1, 0) : Site N) = -1 := by
  have hs := sin_pos_wave hN
  have hc := cos_pos_wave hN
  have a1 : Real.sin (Real.pi * ((1 : ZMod N).val : ℝ) / N) = Real.sin (Real.pi / N) := by
    rw [val_one_eq hN, mul_one]
  have a2 : Real.cos (Real.pi * ((1 : ZMod N).val : ℝ) / N) = Real.cos (Real.pi / N) := by
    rw [val_one_eq hN, mul_one]
  have a3 : Real.sin (Real.pi * ((-1 : ZMod N).val : ℝ) / N) = Real.sin (Real.pi / N) := by
    rw [angle_neg hN, Real.sin_pi_sub]
  have a4 : Real.cos (Real.pi * ((-1 : ZMod N).val : ℝ) / N) = -Real.cos (Real.pi / N) := by
    rw [angle_neg hN, Real.cos_pi_sub]
  have a5 : Real.sin (Real.pi * ((0 : ZMod N).val : ℝ) / N) = 0 := by simp
  have hA : neubergerA ((1, 0) : Site N) = 2 * Real.sin (Real.pi / N) ^ 2 := by
    simp only [neubergerA, a1, a5]
    simp
  have hB : neubergerB ((1, 0) : Site N) = 0 := by
    simp only [neubergerB, a5]
    simp
  have hC : neubergerC ((1, 0) : Site N) = 2 * Real.sin (Real.pi / N) * Real.cos (Real.pi / N) := by
    simp only [neubergerC, a1, a2, a5]
    simp
  have hneg : (-(1, 0) : Site N) = (-1, 0) := by
    rw [Prod.neg_mk, neg_zero]
  have hA' : neubergerA (-(1, 0) : Site N) = 2 * Real.sin (Real.pi / N) ^ 2 := by
    rw [hneg]
    simp only [neubergerA, a3, a5]
    simp
  have hB' : neubergerB (-(1, 0) : Site N) = 0 := by
    rw [hneg]
    simp only [neubergerB, a5]
    simp
  have hC' : neubergerC (-(1, 0) : Site N) =
      -(2 * Real.sin (Real.pi / N) * Real.cos (Real.pi / N)) := by
    rw [hneg]
    simp only [neubergerC, a3, a4, a5]
    simp
  have hp : 0 < 2 * Real.sin (Real.pi / N) * Real.cos (Real.pi / N) := by positivity
  have hr : √((0 : ℝ) ^ 2 + (2 * Real.sin (Real.pi / N) * Real.cos (Real.pi / N)) ^ 2) =
      2 * Real.sin (Real.pi / N) * Real.cos (Real.pi / N) := by
    rw [zero_pow two_ne_zero, zero_add, Real.sqrt_sq hp.le]
  have hr0 : (0 : ℝ) ^ 2 + (2 * Real.sin (Real.pi / N) * Real.cos (Real.pi / N)) ^ 2 ≠ 0 := by
    positivity
  have hpc : ((2 * Real.sin (Real.pi / N) * Real.cos (Real.pi / N) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 hp.ne'
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [neubergerEigenvalue, hA, hB, hC, hr]
    push_cast
    ring
  · rw [neubergerEigenvalue, neubergerEigenvalue, hA, hB, hC, hA', hB', hC', neg_sq]
  · rw [neubergerPhase, hB, hC, ite_eq_right hr0, hr, Complex.ofReal_zero, mul_zero, zero_add,
      div_self hpc]
  · rw [neubergerPhase, hB', hC', neg_sq, ite_eq_right hr0, hr, Complex.ofReal_zero, mul_zero,
      zero_add, Complex.ofReal_neg, neg_div, div_self hpc]

/-- **The Pfaffians of the wave `φ_x = e^{2πi x₁/N}` and of the constant field `φ = 1`**: for the
Neuberger operator of the source, on every `N × N` lattice with `N ≥ 3`, for `h² ≠ 1` and every
order `l` of the variables,
`Pf(wave) / (y² Pf(constant)) → -(h² + 1)/4 · cot²(π/N)` as `y → 0`. -/
theorem tendsto_pfaffian_wave_div (hh : h ^ 2 ≠ 1) {l : List (MirrorIndex N)} (hn : l.Nodup)
    (hall : ∀ i, i ∈ l) :
    Tendsto (fun y : ℝ ↦
        pfaffianList (fullMatrix neubergerEigenvalue neubergerPhase y h (planeField (1, 0))) l /
        ((y : ℂ) ^ 2 *
          pfaffianList (fullMatrix neubergerEigenvalue neubergerPhase y h (planeField 0)) l))
      (𝓝[≠] 0)
      (𝓝 ((-((h ^ 2 + 1) / 4 * (Real.cos (Real.pi / N) / Real.sin (Real.pi / N)) ^ 2) : ℝ) : ℂ)) :=
    by
  obtain ⟨w1, w2, w3, w4⟩ := neuberger_wave hN
  have : Fact (1 < N) := ⟨by omega⟩
  have hq : ((1, 0) : Site N) ≠ 0 := fun h ↦ one_ne_zero (congrArg Prod.fst h)
  have h1 := tendsto_pfaffianList_div neubergerPhase h (q := ((1, 0) : Site N))
    (fun k hk ↦ neubergerEigenvalue_ne_zero hk) neubergerEigenvalue_zero neubergerPhase_zero hq w2
    (by rw [w3]; exact one_ne_zero) (by rw [w3, w4]) hh hn hall
  convert h1 using 2
  have hs := (sin_pos_wave hN).ne'
  have hlw := neubergerEigenvalue_ne_zero hq
  rw [w1] at hlw ⊢
  have e1 : (Real.sin (Real.pi / N) : ℂ) ^ 2 + (Real.cos (Real.pi / N) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq (Real.pi / N)
  have hs' : (Real.sin (Real.pi / N) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs
  push_cast [-Complex.ofReal_sin, -Complex.ofReal_cos] at hlw ⊢
  generalize (Real.sin (Real.pi / N) : ℂ) = s at *
  generalize (Real.cos (Real.pi / N) : ℂ) = c at *
  have h2 : s + Complex.I * c ≠ 0 := right_ne_zero_of_mul hlw
  have h3 : (2 - 2 * s * (s + Complex.I * c)) / (2 * (2 * s * (s + Complex.I * c))) =
      -Complex.I * c / (2 * s) := by
    rw [div_eq_div_iff (mul_ne_zero two_ne_zero hlw) (mul_ne_zero two_ne_zero hs')]
    linear_combination (-4 * s) * e1 + (4 * s * c ^ 2) * Complex.I_sq
  rw [h3]
  field_simp
  linear_combination (-4 * (h ^ 2 + 1) * c ^ 2) * Complex.I_sq

/-- **The sign problem at finite Yukawa coupling.** For every `N ≥ 3` and `h² ≠ 1` there is `y₀ > 0`
such that for `0 < y < y₀` the quotient of the Pfaffians of the wave `φ_x = e^{2πi x₁/N}` and of the
constant field has a negative real part. At infinite `y` and `h > 1` all Higgs fields have the same
sign (`LGT.MirrorFermion.exists_det_neuberger_eq_ofReal`). -/
theorem eventually_re_pfaffian_wave_div_neg (hh : h ^ 2 ≠ 1) {l : List (MirrorIndex N)}
    (hn : l.Nodup) (hall : ∀ i, i ∈ l) :
    ∃ y₀ : ℝ, 0 < y₀ ∧ ∀ y : ℝ, 0 < y → y < y₀ →
      (pfaffianList (fullMatrix neubergerEigenvalue neubergerPhase y h (planeField (1, 0))) l /
        pfaffianList (fullMatrix neubergerEigenvalue neubergerPhase y h (planeField 0)) l).re
          < 0 := by
  have h1 := (Complex.continuous_re.tendsto _).comp (tendsto_pfaffian_wave_div h hN hh hn hall)
  have hs := sin_pos_wave hN
  have hc := cos_pos_wave hN
  have h2 : -((h ^ 2 + 1) / 4 * (Real.cos (Real.pi / N) / Real.sin (Real.pi / N)) ^ 2) < 0 :=
    neg_neg_of_pos (by positivity)
  rw [Complex.ofReal_re] at h1
  have h3 := h1.eventually (gt_mem_nhds h2)
  have h4 := h3.filter_mono (nhdsWithin_mono (0 : ℝ) (s := Set.Ioi 0) fun _ hy ↦ ne_of_gt hy)
  obtain ⟨y₀, hy₀, hy⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h4
  refine ⟨y₀, hy₀, fun y hy1 hy2 ↦ ?_⟩
  have h5 := hy ⟨hy1, hy2⟩
  simp only [Set.mem_ofPred_eq, Function.comp_apply] at h5
  rw [mul_comm ((y : ℂ) ^ 2), ← div_div, show (y : ℂ) ^ 2 = ((y ^ 2 : ℝ) : ℂ) by push_cast; rfl,
    Complex.div_ofReal_re] at h5
  exact (div_neg_iff.1 h5).resolve_left (fun h ↦ (h.2.trans (by positivity)).false) |>.1

end Wave

end MirrorFermion

end LGT

end
