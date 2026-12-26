/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.QubitEmbedding.Fundamental
import LGTLean.Models.QubitEmbedding.Minors
import LGTLean.Models.QubitEmbedding.TupleMinors

/-!
# The link variables on the antisymmetric representations

On the space `H_Q` of the minors of size less than `N` the projected link variable `U_{ij}` acts by

  `P_Q (U_{ij} M(I; J)) = (k + 1)⁻¹ M(i,I; j,J)`

for the minor of size `k < N` with the rows `I` and the columns `J`
(`LGT.QubitEmbedding.compress_linkU_tupleMinor`); the right side is a constant for `k = N - 1`.

Indeed for a minor `M'` of size `k + 1`, an eigenfunction of the electric energy with the same
eigenvalue `λ` as `M(i,I; j,J)`,

  `λ ⟨M', U_{ij} M⟩ = ⟨M', E² (U_{ij} M)⟩ = (λ + 2(k+1)) ⟨M', U_{ij} M⟩ - 2 ⟨M', M(i,I; j,J)⟩`.

Minors of other sizes are orthogonal to both sides by the action of the centre. The minors with
increasing rows and columns are orthogonal and nonzero, so that `H_Q` has dimension
`binom(2N, N) - 1` (`LGT.QubitEmbedding.finrank_minorSpace`).
-/

open Matrix ManyBody MeasureTheory Module

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LGT

namespace QubitEmbedding

open RepFunctions

variable {N k : ℕ}

/-- The defining representation of `SU(N)`. -/
local notation "𝐃" => specialUnitaryHom (Fin N)

/-! ### Minors with arbitrary tuples -/

theorem tupleMinor_eq_zero_left {I : Fin k → Fin N} (hI : ¬ Function.Injective I)
    (J : Fin k → Fin N) : tupleMinor I J = 0 := by
  simp only [Function.Injective, not_forall] at hI
  obtain ⟨a, b, hab, hne⟩ := hI
  exact det_zero_of_row_eq hne (funext fun c ↦ by simp [hab])

theorem tupleMinor_eq_zero_right (I : Fin k → Fin N) {J : Fin k → Fin N}
    (hJ : ¬ Function.Injective J) : tupleMinor I J = 0 := by
  simp only [Function.Injective, not_forall] at hJ
  obtain ⟨a, b, hab, hne⟩ := hJ
  exact det_zero_of_column_eq hne fun c ↦ by simp [hab]

/-- Permutations of the rows and of the columns change a minor by a sign. -/
theorem tupleMinor_perm (I J : Fin k → Fin N) (σ τ : Equiv.Perm (Fin k)) :
    ∃ s : ℤˣ, tupleMinor (I ∘ σ) (J ∘ τ) = ((s : ℤ) : ℂ) • tupleMinor I J := by
  refine ⟨Equiv.Perm.sign τ * Equiv.Perm.sign σ, ?_⟩
  have h1 := det_permute σ ((Matrix.of (coeff 𝐃)).submatrix I J)
  have h2 := det_permute' τ (((Matrix.of (coeff 𝐃)).submatrix I J).submatrix σ id)
  rw [h1] at h2
  refine (h2.trans ?_)
  rw [Units.val_mul, Int.cast_mul, Algebra.smul_def, map_mul, map_intCast, map_intCast, mul_assoc]
  rfl

theorem exists_eq_emb_comp {I : Fin k → Fin N} (hI : Function.Injective I) :
    ∃ (I' : CompoundIndex N k) (σ : Equiv.Perm (Fin k)), I = compoundEmb I' ∘ σ := by
  let I' : CompoundIndex N k := ⟨Finset.univ.image I, by
    rw [Finset.card_image_of_injective _ hI, Finset.card_univ, Fintype.card_fin]⟩
  have h : ∀ a, ∃ b, compoundEmb I' b = I a := fun a ↦ by
    have : I a ∈ Set.range (compoundEmb I') := by
      rw [compoundEmb, Finset.range_orderEmbOfFin]
      simp [I']
    exact this
  choose σ hσ using h
  have hσi : Function.Injective σ := fun a b hab ↦ hI (by rw [← hσ, ← hσ, hab])
  exact ⟨I', Equiv.ofBijective σ (Finite.injective_iff_bijective.1 hσi),
    funext fun a ↦ (hσ a).symm⟩

theorem tupleMinor_id : tupleMinor (id : Fin N → Fin N) id = 1 := by
  refine RepFunctions.ext fun g ↦ ?_
  change eval g (tupleMinor id id) = _
  rw [tupleMinor, AlgHom.map_det]
  exact (mem_specialUnitaryGroup_iff.1 g.property).2

/-- A minor of size `N` with injective tuples is a sign. -/
theorem tupleMinor_eq_sign {I J : Fin N → Fin N} (hI : Function.Injective I)
    (hJ : Function.Injective J) : ∃ s : ℤˣ, tupleMinor I J = ((s : ℤ) : ℂ) • 1 := by
  obtain ⟨s, hs⟩ := tupleMinor_perm id id
    (Equiv.ofBijective I (Finite.injective_iff_bijective.1 hI))
    (Equiv.ofBijective J (Finite.injective_iff_bijective.1 hJ))
  exact ⟨s, hs.trans (by rw [tupleMinor_id])⟩

theorem one_mem_minorSpace (hN : 0 < N) : (1 : Space 𝐃) ∈ minorSpace N := by
  have h : minor (N := N) (k := 0) ⟨∅, rfl⟩ ⟨∅, rfl⟩ = 1 := det_isEmpty
  exact h ▸ minor_mem hN _ _

theorem tupleMinor_mem (hk : k ≤ N) (hN : 0 < N) (I J : Fin k → Fin N) :
    tupleMinor I J ∈ minorSpace N := by
  by_cases hI : Function.Injective I
  swap
  · rw [tupleMinor_eq_zero_left hI]
    exact Submodule.zero_mem _
  by_cases hJ : Function.Injective J
  swap
  · rw [tupleMinor_eq_zero_right I hJ]
    exact Submodule.zero_mem _
  rcases hk.lt_or_eq with hk | rfl
  · obtain ⟨I', σ, rfl⟩ := exists_eq_emb_comp hI
    obtain ⟨J', τ, rfl⟩ := exists_eq_emb_comp hJ
    obtain ⟨s, hs⟩ := tupleMinor_perm (compoundEmb I') (compoundEmb J') σ τ
    rw [hs]
    exact Submodule.smul_mem _ _ (minor_mem hk I' J')
  · obtain ⟨s, hs⟩ := tupleMinor_eq_sign hI hJ
    rw [hs]
    exact Submodule.smul_mem _ _ (one_mem_minorSpace hN)

/-- A property of the elements of `H_Q` that is linear holds if it holds for the minors. -/
theorem minorSpace_induction {p : Space 𝐃 → Prop} (hz : p 0) (ha : ∀ f h, p f → p h → p (f + h))
    (hs : ∀ (c : ℂ) f, p f → p (c • f))
    (hm : ∀ k < N, ∀ I J : Fin k → Fin N, p (tupleMinor I J)) {f : Space 𝐃}
    (hf : f ∈ minorSpace N) : p f := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨⟨k, I, J⟩, rfl⟩ := hf
    exact hm k k.isLt _ _
  | zero => exact hz
  | add f h _ _ hf hh => exact ha _ _ hf hh
  | smul r f _ hf => exact hs _ _ hf

/-! ### The action of the centre -/

/-- `f` has level `m` if the central element `ω` acts on it by `ω̄^m`. -/
def HasLevel (f : Space 𝐃) (m : ℕ) : Prop :=
  ∀ (ω : ℂ) (h : ω ^ N = 1) (h' : ω * star ω = 1),
    leftHom 𝐃 (centre h h') f = (star ω) ^ m • f

theorem HasLevel.mul {f h : Space 𝐃} {m l : ℕ} (hf : HasLevel f m) (hh : HasLevel h l) :
    HasLevel (f * h) (m + l) := fun ω h1 h2 ↦ by
  have e1 := hf ω h1 h2
  have e2 := hh ω h1 h2
  rw [leftHom_apply] at e1 e2 ⊢
  rw [map_mul, e1, e2, smul_mul_smul_comm, pow_add]

theorem HasLevel.smul {f : Space 𝐃} {m : ℕ} (hf : HasLevel f m) (c : ℂ) :
    HasLevel (c • f) m := fun ω h1 h2 ↦ by
  rw [map_smul, hf ω h1 h2, smul_comm]

theorem hasLevel_one : HasLevel (1 : Space 𝐃) 0 := fun ω h1 h2 ↦ by
  rw [leftHom_apply, map_one, pow_zero, one_smul]

theorem hasLevel_one' : HasLevel (1 : Space 𝐃) N := fun ω h1 h2 ↦ by
  rw [leftHom_apply, map_one, ← star_pow, h1, star_one, one_smul]

theorem hasLevel_coeff (i j : Fin N) : HasLevel (coeff 𝐃 i j) 1 := fun ω h1 h2 ↦ by
  rw [leftHom_centre_coeff, pow_one]

theorem hasLevel_coeffInv (i j : Fin N) : HasLevel (coeffInv 𝐃 i j) (N - 1) := fun ω h1 h2 ↦ by
  have hN : N - 1 + 1 = N := Nat.sub_add_cancel (Fin.pos i)
  have h3 : (star ω) ^ (N - 1) = ω := by
    calc (star ω) ^ (N - 1) = (star ω) ^ (N - 1) * (ω * star ω) := by rw [h2, mul_one]
      _ = (star ω) ^ (N - 1 + 1) * ω := by ring
      _ = ω := by rw [hN, ← star_pow, h1, star_one, one_mul]
  rw [leftHom_centre_coeffInv, h3]

theorem hasLevel_tupleMinor (I J : Fin k → Fin N) : HasLevel (tupleMinor I J) k := fun ω h1 h2 ↦ by
  rw [leftHom_apply, tupleMinor, AlgHom.map_det]
  have h : (leftTranslate (centre h1 h2)).mapMatrix ((Matrix.of (coeff 𝐃)).submatrix I J) =
      algebraMap ℂ (Space 𝐃) (star ω) • (Matrix.of (coeff 𝐃)).submatrix I J := by
    ext a b : 1
    have := leftHom_centre_coeff h1 h2 (I a) (J b)
    rw [leftHom_apply] at this
    simpa [Algebra.smul_def] using this
  rw [h, det_smul, Fintype.card_fin, Algebra.smul_def, map_pow]

variable [MeasurableSpace (specialUnitaryGroup (Fin N) ℂ)]
  [BorelSpace (specialUnitaryGroup (Fin N) ℂ)] (μ : Measure (specialUnitaryGroup (Fin N) ℂ))
  [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]

/-- The mean value `⟨f⟩ = ∫ f dg` over `SU(N)`. -/
local notation "𝐄" => RepFunctions.integral μ (continuous_specialUnitaryHom (n := Fin N))

/-- The inner product `∫ conj f h dg`. -/
local notation "𝐈" => haarInner μ (continuous_specialUnitaryHom (n := Fin N))
  specialUnitaryHom_mem_unitaryGroup

theorem HasLevel.integral_eq_zero {f : Space 𝐃} {m : ℕ} (hf : HasLevel f m) (h0 : 0 < m)
    (hm : m < N) : 𝐄 f = 0 := by
  obtain ⟨ω, h1, h2, h3⟩ := exists_centre (N := N) (by omega)
  refine integral_eq_zero_of_leftHom μ (hf ω h1 h2) fun h ↦ h3 m h0 hm ?_
  rw [← star_pow] at h
  rw [← star_star (ω ^ m), h, star_one]

/-- Functions of different levels are orthogonal. -/
theorem HasLevel.haarInner_eq_zero {f h : Space 𝐃} {l m : ℕ} (hf : HasLevel f l)
    (hh : HasLevel h m) (hl : l < N) (hm : m ≤ N) (hlm : l ≠ m) (h0 : ¬ (l = 0 ∧ m = N)) :
    𝐈 f h = 0 := by
  obtain ⟨ω, h1, h2, h3⟩ := exists_centre (N := N) (by omega)
  have h4 := haarInner_leftHom μ continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup
    (centre h1 h2) f h
  rw [hf ω h1 h2, hh ω h1 h2, haarInner, conj_smul, smul_mul_smul_comm, map_smul, smul_eq_mul]
    at h4
  change _ * 𝐈 f h = 𝐈 f h at h4
  have h5 : star (star ω ^ l) * star ω ^ m ≠ 1 := by
    rw [star_pow, star_star]
    intro h
    have h6 : ω ^ l = ω ^ m := by
      calc ω ^ l = ω ^ l * (ω * star ω) ^ m := by rw [h2, one_pow, mul_one]
        _ = ω ^ l * star ω ^ m * ω ^ m := by ring
        _ = ω ^ m := by rw [h, one_mul]
    have hω : ω ≠ 0 := by
      rintro rfl
      simp at h2
    rcases Nat.lt_or_gt_of_ne hlm with hlt | hlt
    · refine h3 (m - l) (by omega) (by omega) ?_
      rw [pow_sub₀ _ hω hlt.le, ← h6, mul_inv_cancel₀ (pow_ne_zero _ hω)]
    · refine h3 (l - m) (by omega) (by omega) ?_
      rw [pow_sub₀ _ hω hlt.le, h6, mul_inv_cancel₀ (pow_ne_zero _ hω)]
  have h7 : (star (star ω ^ l) * star ω ^ m - 1) * 𝐈 f h = 0 := by rw [sub_mul, h4]; ring
  exact (mul_eq_zero.1 h7).resolve_left (sub_ne_zero.2 h5)

/-! ### The projected link variables -/

/-- The electric energy is symmetric. -/
theorem haarInner_energy (f h : Space 𝐃) : 𝐈 (energy N f) h = 𝐈 f (energy N h) := by
  obtain ⟨m, T, hT', hT⟩ := exists_isColourBasis_specialUnitary (n := Fin N)
  have h1 : ∀ f, energy N f = (2 : ℂ) • casimir T f := fun f ↦ by
    rw [casimir_eq_units hT, smul_smul, energy_apply]
    norm_num
  have h2 := haarInner_casimir_comm μ continuous_specialUnitaryHom
    specialUnitaryHom_mem_unitaryGroup hT' f h
  rw [haarInner, haarInner] at h2 ⊢
  rw [h1, h1, conj_smul, smul_mul_assoc, mul_smul_comm, map_smul, map_smul, h2]
  simp

/-- The inner products of `U_{ij} M(I; J)` with minors of size `k + 1`. -/
theorem haarInner_tupleMinor_coeff_mul (hN : N ≠ 0) (I' J' : Fin (k + 1) → Fin N) (i j : Fin N)
    (I J : Fin k → Fin N) :
    𝐈 (tupleMinor I' J') (coeff 𝐃 i j * tupleMinor I J) =
      ((k + 1 : ℕ) : ℂ)⁻¹ * 𝐈 (tupleMinor I' J') (tupleMinor
        (Fin.cons i I : Fin (k + 1) → Fin N) (Fin.cons j J : Fin (k + 1) → Fin N)) := by
  have h := haarInner_energy μ (tupleMinor I' J') (coeff 𝐃 i j * tupleMinor I J)
  rw [energy_tupleMinor hN, energy_coeff_mul_tupleMinor hN, haarInner, haarInner, conj_smul,
    mul_sub, map_sub, smul_mul_assoc, mul_smul_comm, mul_smul_comm, map_smul, map_smul, map_smul,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, Complex.star_def, Complex.conj_ofReal] at h
  change _ * 𝐈 _ _ = _ * 𝐈 _ _ - _ * 𝐈 _ _ at h
  have hk : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 k.succ_ne_zero
  rw [eq_inv_mul_iff_mul_eq₀ hk]
  push_cast at h ⊢
  linear_combination (-1 / 2 : ℂ) * h

variable [μ.IsOpenPosMeasure]

/-- The projected operator `A_Q` on `H_Q`. -/
local notation "𝐏" => compress μ (continuous_specialUnitaryHom (n := Fin N))
  specialUnitaryHom_mem_unitaryGroup (minorSpace N)

/-- **The projected link variable adds one row and one column to a minor**:
`P_Q (U_{ij} M(I; J)) = (k + 1)⁻¹ M(i,I; j,J)` for `k < N`. -/
theorem compress_linkU_tupleMinor (hk : k + 1 ≤ N) (i j : Fin N) (I J : Fin k → Fin N) :
    (𝐏 (linkU 𝐃 i j) ⟨tupleMinor I J, tupleMinor_mem (by omega) (by omega) I J⟩).val =
      ((k + 1 : ℕ) : ℂ)⁻¹ • tupleMinor (Fin.cons i I : Fin (k + 1) → Fin N)
        (Fin.cons j J : Fin (k + 1) → Fin N) := by
  have hN : N ≠ 0 := by omega
  have hmem := Submodule.smul_mem (minorSpace N) ((k + 1 : ℕ) : ℂ)⁻¹
    (tupleMinor_mem hk (by omega) (Fin.cons i I : Fin (k + 1) → Fin N)
      (Fin.cons j J : Fin (k + 1) → Fin N))
  rw [compress_apply]
  refine congrArg Subtype.val (proj_eq μ _ _ _ (f' := ⟨_, hmem⟩) fun h hh ↦ ?_)
  have hs : ∀ f : Space 𝐃, 𝐈 f (((k + 1 : ℕ) : ℂ)⁻¹ • tupleMinor
      (Fin.cons i I : Fin (k + 1) → Fin N) (Fin.cons j J : Fin (k + 1) → Fin N)) =
      ((k + 1 : ℕ) : ℂ)⁻¹ * 𝐈 f (tupleMinor (Fin.cons i I : Fin (k + 1) → Fin N)
        (Fin.cons j J : Fin (k + 1) → Fin N)) := fun f ↦ by
    rw [haarInner, mul_smul_comm, map_smul, smul_eq_mul]
    rfl
  rw [linkU_apply]
  change 𝐈 h (_ • _) = _
  rw [hs]
  refine minorSpace_induction (p := fun h ↦ _ * 𝐈 h _ = 𝐈 h _) ?_ ?_ ?_ ?_ hh
  · have h0 : ∀ f, 𝐈 0 f = 0 := fun f ↦ by
      rw [haarInner, show conj specialUnitaryHom_mem_unitaryGroup (0 : Space 𝐃) = 0 from
        RepFunctions.ext fun g ↦ by simp, zero_mul, map_zero]
    rw [h0, h0, mul_zero]
  · intro f f' hf hf'
    simp only [haarInner, conj_add, add_mul, map_add, mul_add] at hf hf' ⊢
    rw [hf, hf']
  · intro c f hf
    simp only [haarInner, conj_smul, smul_mul_assoc, map_smul, smul_eq_mul] at hf ⊢
    rw [← hf]
    ring
  · intro l hl I' J'
    by_cases hlk : l = k + 1
    · subst hlk
      exact (haarInner_tupleMinor_coeff_mul μ hN I' J' i j I J).symm
    by_cases h0 : l = 0 ∧ k + 1 = N
    · obtain ⟨rfl, rfl⟩ := h0
      have h1 : tupleMinor I' J' = tupleMinor (id : Fin (k + 1) → Fin (k + 1)) id := by
        rw [tupleMinor_id]
        exact det_isEmpty
      rw [h1]
      exact (haarInner_tupleMinor_coeff_mul μ hN id id i j I J).symm
    · rw [(hasLevel_tupleMinor I' J').haarInner_eq_zero μ (hasLevel_tupleMinor _ _) hl hk hlk h0,
        (hasLevel_tupleMinor I' J').haarInner_eq_zero μ
          (((hasLevel_coeff i j).mul (hasLevel_tupleMinor I J))) hl (by omega) (by omega)
          (by omega), mul_zero]

end QubitEmbedding

end LGT

end
