/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.QubitEmbedding.MinorDimension
import LGTLean.Models.QubitEmbedding.RankTwo

/-!
# The embedding algebra of all antisymmetric representations of `SU(N)`

Let `Q = {1, N, ⋀²N, …, ⋀^{N-1}N}` and `D = dim H_Q = binom(2N, N) - 1`. arXiv:2112.02090v1,
`body.tex`, line 621, conjectures that the qubit embedding algebra is that of `SU(D)`. The answer
depends on the parity of `N`:

* **for odd `N ≥ 3` it is `sl(D)`**, as conjectured
  (`LGT.QubitEmbedding.nonempty_embeddingAlgebra_equiv_sl`);
* **for even `N` it is `so(D)`**
  (`LGT.QubitEmbedding.nonempty_embeddingAlgebra_equiv_so_minorSpace`), so that the conjecture is
  false (`LGT.QubitEmbedding.isEmpty_embeddingAlgebra_equiv_sl`).

## Proof

Let `B(f, h) = ⟨f h⟩` be the mean value of the product. The projected link variables are symmetric
for `B` and add one row and one column to a minor
(`LGT.QubitEmbedding.compress_linkU_tupleMinor`).

* `[U_{ij}, U_{i'j'}]` vanishes on the minors of size `k < N - 1`, since the order of the two
  additions does not matter; for `k = N - 1` they pass through the constants. So it is the operator
  `w ⟨w' ·⟩ - w' ⟨w ·⟩` of rank two, with `w = U_{ij}` and `w' = U_{i'j'}`
  (`LGT.QubitEmbedding.lie_compress_linkU`).
* Its commutator with `(U_{ij})†` is a multiple of `R⁺_{w'} f = ⟨f⟩ w' + ⟨w' f⟩ 1`.
* Commutators with the `U_{ij}` give `R^ε_u f = ⟨f⟩ u + ε ⟨u f⟩ 1` for every minor `u` of size `k`,
  `0 < k < N`, with the sign `ε = (-1)^{k+1}` (`LGT.QubitEmbedding.rankTwo_mem`).
* For even `N` these are the operators `u ∧ 1` of `so(J)`, `J(f, h) = ∫ f(g) h(-g) dg`, and
  generate it.
* For odd `N` the minors of size `N - 1`, which are the conjugates of the entries `w`, have
  `ε = -1`, and `[[R⁻_u, R⁺_w], R⁺_w] = 3 ⟨u w⟩ R⁻_w` gives the entries `w` with the opposite sign.
  Repeating the third step, both signs occur for every minor, and the algebra contains all operators
  of trace zero.

The argument was not found in the literature.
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

variable [MeasurableSpace (specialUnitaryGroup (Fin N) ℂ)]
  [BorelSpace (specialUnitaryGroup (Fin N) ℂ)] (μ : Measure (specialUnitaryGroup (Fin N) ℂ))
  [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure]

/-- The mean value `⟨f⟩ = ∫ f dg` over `SU(N)`. -/
local notation "𝐄" => RepFunctions.integral μ (continuous_specialUnitaryHom (n := Fin N))

/-- The projection `P_Q`. -/
local notation "𝐩" => proj μ (continuous_specialUnitaryHom (n := Fin N))
  specialUnitaryHom_mem_unitaryGroup (minorSpace N)

/-- The projected operator `A_Q` on `H_Q`. -/
local notation "𝐏" => compress μ (continuous_specialUnitaryHom (n := Fin N))
  specialUnitaryHom_mem_unitaryGroup (minorSpace N)

/-- The embedding algebra. -/
local notation "𝐐" => embeddingAlgebra μ (continuous_specialUnitaryHom (n := Fin N))
  specialUnitaryHom_mem_unitaryGroup (minorSpace N)

/-! ### The pairing -/

/-- The symmetric form `B(f, h) = ⟨f h⟩` on `H_Q`. -/
def pairing : LinearMap.BilinForm ℂ (minorSpace N) :=
  ((LinearMap.mul ℂ (Space 𝐃)).compr₂ 𝐄).compl₁₂ (minorSpace N).subtype (minorSpace N).subtype

omit [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] in
theorem pairing_apply (f h : minorSpace N) : pairing μ f h = 𝐄 (f.val * h.val) :=
  rfl

omit [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] in
theorem pairing_symm (f h : minorSpace N) : pairing μ f h = pairing μ h f := by
  rw [pairing_apply, pairing_apply, mul_comm]

omit [μ.IsMulLeftInvariant] in
theorem pairing_nondegenerate (f : minorSpace N) (h : ∀ h, pairing μ f h = 0) : f = 0 := by
  have h1 := h ⟨_, conj_mem_minorSpace f.property⟩
  rw [pairing_apply, mul_comm] at h1
  exact Subtype.ext ((haarInner_self_eq_zero μ continuous_specialUnitaryHom
    specialUnitaryHom_mem_unitaryGroup).1 h1)

omit [μ.IsMulLeftInvariant] in
theorem integral_proj_mul (f : Space 𝐃) {h : Space 𝐃} (hh : h ∈ minorSpace N) :
    𝐄 ((𝐩 f : Space 𝐃) * h) = 𝐄 (f * h) := by
  rw [mul_comm, ← haarInner_conj μ _ specialUnitaryHom_mem_unitaryGroup,
    haarInner_proj μ _ _ _ (conj_mem_minorSpace hh), haarInner_conj, mul_comm]

omit [μ.IsMulLeftInvariant] in
/-- A multiplication operator remains symmetric after the projection. -/
theorem pairing_compress_mul {A : Module.End ℂ (Space 𝐃)} {w : Space 𝐃} (hA : ∀ f, A f = w * f)
    (f h : minorSpace N) : pairing μ (𝐏 A f) h = pairing μ f (𝐏 A h) := by
  rw [pairing_symm μ f, pairing_apply, pairing_apply, compress_apply, compress_apply,
    integral_proj_mul μ _ h.property, integral_proj_mul μ _ f.property, hA, hA]
  congr 1
  ring

omit [μ.IsMulLeftInvariant] in
/-- An operator that is skew for `⟨f h⟩` remains so after the projection. -/
theorem compress_mem_skewAdjoint_pairing {A : Module.End ℂ (Space 𝐃)}
    (hA : ∀ f h, 𝐄 (A f * h) = -𝐄 (f * A h)) :
    𝐏 A ∈ skewAdjointLieSubalgebra (pairing μ) := by
  refine mem_skewAdjointLieSubalgebra.2 fun f h ↦ ?_
  rw [pairing_symm μ f, pairing_apply, pairing_apply, compress_apply, compress_apply,
    integral_proj_mul μ _ h.property, integral_proj_mul μ _ f.property, hA, mul_comm f.val]

/-! ### The vectors -/

/-- The constant function as an element of `H_Q`. -/
def unit (hN : 0 < N) : minorSpace N :=
  ⟨1, one_mem_minorSpace hN⟩

/-- A minor of size at most `N` as an element of `H_Q`. -/
def vec (hN : 0 < N) (hk : k ≤ N) (I J : Fin k → Fin N) : minorSpace N :=
  ⟨tupleMinor I J, tupleMinor_mem hk hN I J⟩

omit [MeasurableSpace (specialUnitaryGroup (Fin N) ℂ)]
  [BorelSpace (specialUnitaryGroup (Fin N) ℂ)] in
/-- A subspace that contains the minors of size less than `N` is everything. -/
theorem eq_top_of_vec_mem (hN : 0 < N) {W : Submodule ℂ (minorSpace N)}
    (h : ∀ k (hk : k < N) (I J : Fin k → Fin N), vec hN hk.le I J ∈ W) : W = ⊤ := by
  refine Submodule.eq_top_iff'.2 fun ⟨f, hf⟩ ↦ ?_
  have h1 : f ∈ W.map (minorSpace N).subtype :=
    minorSpace_induction (p := fun f ↦ f ∈ W.map (minorSpace N).subtype) (Submodule.zero_mem _)
      (fun _ _ ↦ Submodule.add_mem _) (fun c _ ↦ Submodule.smul_mem _ c)
      (fun k hk I J ↦ ⟨_, h k hk I J, rfl⟩) hf
  obtain ⟨x, hx, hx'⟩ := h1
  rwa [show (⟨f, hf⟩ : minorSpace N) = x from Subtype.ext hx'.symm]

omit [MeasurableSpace (specialUnitaryGroup (Fin N) ℂ)]
  [BorelSpace (specialUnitaryGroup (Fin N) ℂ)] in
/-- Linear maps on `H_Q` that agree on the minors of size less than `N` are equal. -/
theorem linearMap_ext_vec {V : Type*} [AddCommGroup V] [Module ℂ V] (hN : 0 < N)
    {A C : minorSpace N →ₗ[ℂ] V}
    (h : ∀ k (hk : k < N) (I J : Fin k → Fin N), A (vec hN hk.le I J) = C (vec hN hk.le I J)) :
    A = C :=
  LinearMap.eqLocus_eq_top.1 (eq_top_of_vec_mem hN h)

omit [MeasurableSpace (specialUnitaryGroup (Fin N) ℂ)]
  [BorelSpace (specialUnitaryGroup (Fin N) ℂ)] in
theorem vec_zero (hN : 0 < N) (I J : Fin 0 → Fin N) : vec hN (Nat.zero_le N) I J = unit hN :=
  Subtype.ext det_isEmpty

omit [MeasurableSpace (specialUnitaryGroup (Fin N) ℂ)]
  [BorelSpace (specialUnitaryGroup (Fin N) ℂ)] in
theorem coeff_eq_tupleMinor (i j : Fin N) :
    coeff 𝐃 i j = tupleMinor (fun _ : Fin 1 ↦ i) fun _ ↦ j :=
  (det_unique ((Matrix.of (coeff 𝐃)).submatrix (fun _ : Fin 1 ↦ i) fun _ ↦ j)).symm

/-- An entry of `U` as an element of `H_Q`. -/
def entryVec (hN : 0 < N) (i j : Fin N) : minorSpace N :=
  ⟨coeff 𝐃 i j, coeff_eq_tupleMinor i j ▸ tupleMinor_mem hN hN _ _⟩

omit [MeasurableSpace (specialUnitaryGroup (Fin N) ℂ)]
  [BorelSpace (specialUnitaryGroup (Fin N) ℂ)] in
theorem entryVec_eq (hN : 0 < N) (i j : Fin N) :
    entryVec hN i j = vec hN hN (fun _ : Fin 1 ↦ i) fun _ ↦ j :=
  Subtype.ext (coeff_eq_tupleMinor i j)

omit [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] in
theorem pairing_unit (hN : 0 < N) (f : minorSpace N) : pairing μ (unit hN) f = 𝐄 f := by
  rw [pairing_apply, unit, one_mul]

omit [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] in
theorem pairing_unit_unit (hN : 0 < N) : pairing μ (unit hN) (unit hN) = 1 :=
  (pairing_unit μ hN _).trans (integral_one μ)

omit [μ.IsMulLeftInvariant] in
theorem proj_of_mem {f : Space 𝐃} (hf : f ∈ minorSpace N) : 𝐩 f = ⟨f, hf⟩ :=
  proj_eq μ _ _ _ fun _ _ ↦ rfl

omit [μ.IsMulLeftInvariant] in
theorem compress_linkU_unit (hN : 0 < N) (i j : Fin N) :
    𝐏 (linkU 𝐃 i j) (unit hN) = entryVec hN i j := by
  rw [compress_apply, linkU_apply, unit, mul_one]
  exact proj_of_mem μ (entryVec hN i j).property

/-- `U_{ij}` adds one row and one column. -/
theorem compress_linkU_vec (hN : 0 < N) (hk : k + 1 ≤ N) (i j : Fin N) (I J : Fin k → Fin N) :
    𝐏 (linkU 𝐃 i j) (vec hN (by omega) I J) =
      ((k + 1 : ℕ) : ℂ)⁻¹ • vec hN hk (Fin.cons i I) (Fin.cons j J) :=
  Subtype.ext (compress_linkU_tupleMinor μ hk i j I J)

/-- The projection of a function of level `N` is its mean value. -/
theorem proj_of_hasLevel (hN : 0 < N) {f : Space 𝐃} (hf : HasLevel f N) :
    𝐩 f = 𝐄 f • unit hN := by
  refine sub_eq_zero.1 (pairing_nondegenerate μ _ fun h ↦ ?_)
  suffices h0 : pairing μ (𝐩 f - 𝐄 f • unit hN) = 0 by rw [h0, LinearMap.zero_apply]
  refine linearMap_ext_vec hN fun k hk I J ↦ ?_
  rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, pairing_unit, pairing_apply,
    integral_proj_mul μ f (vec hN hk.le I J).property, LinearMap.zero_apply, smul_eq_mul]
  change 𝐄 (f * tupleMinor I J) - 𝐄 f * 𝐄 (tupleMinor I J) = 0
  rcases Nat.eq_zero_or_pos k with rfl | h0
  · have h1 : tupleMinor I J = 1 := det_isEmpty
    rw [h1, mul_one, integral_one, mul_one, sub_self]
  · have h1 : HasLevel (f * tupleMinor I J) k := fun ω h1 h2 ↦ by
      rw [(hf.mul (hasLevel_tupleMinor I J)) ω h1 h2, pow_add, ← star_pow, h1, star_one, one_mul]
    rw [h1.integral_eq_zero μ h0 hk, (hasLevel_tupleMinor I J).integral_eq_zero μ h0 hk, mul_zero,
      sub_zero]

/-! ### The commutator of two link variables -/

omit [MeasurableSpace (specialUnitaryGroup (Fin N) ℂ)]
  [BorelSpace (specialUnitaryGroup (Fin N) ℂ)] in
theorem exists_vec_eq_smul_unit (hN : 0 < N) (hk : k = N) (I J : Fin k → Fin N) :
    ∃ s : ℂ, vec hN hk.le I J = s • unit hN := by
  subst hk
  by_cases hI : Function.Injective I
  swap
  · exact ⟨0, Subtype.ext ((tupleMinor_eq_zero_left hI J).trans (by simp))⟩
  by_cases hJ : Function.Injective J
  swap
  · exact ⟨0, Subtype.ext ((tupleMinor_eq_zero_right I hJ).trans (by simp))⟩
  · obtain ⟨s, hs⟩ := tupleMinor_eq_sign hI hJ
    exact ⟨_, Subtype.ext hs⟩

omit [μ.IsMulLeftInvariant] in
theorem pairing_entryVec (hN : 0 < N) (i j : Fin N) (f : minorSpace N) :
    pairing μ (entryVec hN i j) f = 𝐄 (𝐏 (linkU 𝐃 i j) f) := by
  have h := integral_proj_mul μ (linkU 𝐃 i j f) (one_mem_minorSpace hN)
  rw [mul_one, mul_one] at h
  rw [compress_apply, h, linkU_apply]
  rfl

/-- **The commutator of two projected link variables** is the operator `w ⟨w' ·⟩ - w' ⟨w ·⟩` of
rank two, with `w = U_{ij}` and `w' = U_{i'j'}`. -/
theorem lie_compress_linkU (hN : 0 < N) (i j i' j' : Fin N) :
    ⁅𝐏 (linkU 𝐃 i j), 𝐏 (linkU 𝐃 i' j')⁆ =
      (pairing μ (entryVec hN i' j')).smulRight (entryVec hN i j) -
        (pairing μ (entryVec hN i j)).smulRight (entryVec hN i' j') := by
  refine linearMap_ext_vec hN fun k hk I J ↦ ?_
  simp only [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smulRight_apply,
    pairing_entryVec]
  rw [compress_linkU_vec μ hN hk, compress_linkU_vec μ hN hk, map_smul, map_smul]
  rcases Nat.lt_or_ge (k + 1) N with hk1 | hk1
  · -- the two additions commute
    have h1 : ∀ I J : Fin (k + 1) → Fin N,
        𝐄 ((((k + 1 : ℕ) : ℂ)⁻¹ • vec hN hk I J : minorSpace N) : Space 𝐃) = 0 := fun I J ↦ by
      rw [Submodule.coe_smul, map_smul]
      change _ • 𝐄 (tupleMinor I J) = 0
      rw [(hasLevel_tupleMinor I J).integral_eq_zero μ k.succ_pos hk1, smul_zero]
    have h2 : vec hN hk1 (Fin.cons i (Fin.cons i' I) : Fin (k + 1 + 1) → Fin N)
        (Fin.cons j (Fin.cons j' J) : Fin (k + 1 + 1) → Fin N) =
        vec hN hk1 (Fin.cons i' (Fin.cons i I)) (Fin.cons j' (Fin.cons j J)) := by
      have h3 : ∀ (a b : Fin N) (I : Fin k → Fin N),
          (Fin.cons a (Fin.cons b I : Fin (k + 1) → Fin N) : Fin (k + 1 + 1) → Fin N) ∘
            Equiv.swap 0 1 = Fin.cons b (Fin.cons a I : Fin (k + 1) → Fin N) := by
        intro a b I
        funext x
        refine Fin.cases ?_ (fun x ↦ ?_) x
        · rw [Function.comp_apply, Equiv.swap_apply_left]
          rfl
        · refine Fin.cases ?_ (fun x ↦ ?_) x
          · rw [Function.comp_apply, show (0 : Fin (k + 1)).succ = 1 from rfl,
              Equiv.swap_apply_right]
            rfl
          · rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)]
            · rfl
            · exact fun h ↦ Fin.succ_ne_zero x (Fin.succ_injective _ h)
      refine Subtype.ext ?_
      change tupleMinor _ _ = tupleMinor _ _
      rw [← h3 i i' I, ← h3 j j' J, tupleMinor_comp]
    rw [h1, h1, compress_linkU_vec μ hN hk1, compress_linkU_vec μ hN hk1, h2]
    simp
  · -- the passage through the constants
    have hkN : k + 1 = N := by omega
    obtain ⟨s, hs⟩ := exists_vec_eq_smul_unit hN hkN (Fin.cons i I) (Fin.cons j J)
    obtain ⟨s', hs'⟩ := exists_vec_eq_smul_unit hN hkN (Fin.cons i' I) (Fin.cons j' J)
    have h1 : ∀ c s : ℂ, 𝐄 ((c • s • unit hN : minorSpace N) : Space 𝐃) = c * s := fun c s ↦ by
      rw [Submodule.coe_smul, Submodule.coe_smul, map_smul, map_smul]
      change c * (s * 𝐄 1) = _
      rw [integral_one, mul_one]
    rw [hs, hs', h1, h1, map_smul, map_smul, compress_linkU_unit, compress_linkU_unit, smul_smul,
      smul_smul]

/-! ### The operators of rank two -/

omit [μ.IsOpenPosMeasure] in
theorem integral_vec (hN : 0 < N) (h0 : 0 < k) (hk : k < N) (I J : Fin k → Fin N) :
    pairing μ (unit hN) (vec hN hk.le I J) = 0 :=
  (pairing_unit μ hN _).trans ((hasLevel_tupleMinor I J).integral_eq_zero μ h0 hk)

omit [μ.IsOpenPosMeasure] in
theorem pairing_vec_entryVec (hN : 0 < N) (hk : k + 1 < N) (I J : Fin k → Fin N) (i j : Fin N) :
    pairing μ (vec hN (by omega) I J) (entryVec hN i j) = 0 :=
  ((hasLevel_tupleMinor I J).mul (hasLevel_coeff i j)).integral_eq_zero μ k.succ_pos hk

omit [μ.IsOpenPosMeasure] in
theorem integral_entryVec (hN : 0 < N) (h2 : 2 ≤ N) (i j : Fin N) :
    pairing μ (unit hN) (entryVec hN i j) = 0 :=
  (pairing_unit μ hN _).trans ((hasLevel_coeff i j).integral_eq_zero μ one_pos (by omega))

/-- `P_Q ((U†)_{ji} U_{i'j'})` is a constant. -/
theorem compress_linkUrev_entryVec (hN : 0 < N) (i j i' j' : Fin N) :
    𝐏 (linkUrev 𝐃 j i) (entryVec hN i' j') =
      haarInner μ (continuous_specialUnitaryHom (n := Fin N)) specialUnitaryHom_mem_unitaryGroup
        (coeff 𝐃 i j) (coeff 𝐃 i' j') • unit hN := by
  have h := (hasLevel_coeffInv j i).mul (hasLevel_coeff i' j')
  rw [Nat.sub_add_cancel hN] at h
  rw [compress_apply, linkUrev_apply, haarInner, conj_coeff]
  exact proj_of_hasLevel μ hN h

theorem haarInner_coeff_self_ne_zero (i j : Fin N) :
    haarInner μ (continuous_specialUnitaryHom (n := Fin N)) specialUnitaryHom_mem_unitaryGroup
      (coeff 𝐃 i j) (coeff 𝐃 i j) ≠ 0 := by
  rw [Ne, haarInner_self_eq_zero, coeff_eq_tupleMinor]
  exact tupleMinor_ne_zero_aux μ (N - 1) (by have := i.isLt; omega)
    (Function.injective_of_subsingleton _) (Function.injective_of_subsingleton _)

theorem haarInner_coeff_of_ne {i j i' j' : Fin N} (h : (i, j) ≠ (i', j')) :
    haarInner μ (continuous_specialUnitaryHom (n := Fin N)) specialUnitaryHom_mem_unitaryGroup
      (coeff 𝐃 i j) (coeff 𝐃 i' j') = 0 := by
  have := isMulRightInvariant_of_compactSpace μ
  rw [coeff_eq_tupleMinor, coeff_eq_tupleMinor]
  by_cases hi : i = i'
  · have hj : j ≠ j' := fun hj ↦ h (by rw [hi, hj])
    exact haarInner_tupleMinor_right μ _ _ (p := j) (by simp [hj])
  · exact haarInner_tupleMinor_left μ _ _ (p := i) (by simp [hi])

omit [μ.IsMulLeftInvariant] in
theorem compress_linkU_mem (i j : Fin N) : 𝐏 (linkU 𝐃 i j) ∈ 𝐐 :=
  LieSubalgebra.subset_lieSpan (.inr (.inl ⟨(i, j), rfl⟩))

omit [μ.IsMulLeftInvariant] in
theorem compress_linkUrev_mem (i j : Fin N) : 𝐏 (linkUrev 𝐃 i j) ∈ 𝐐 :=
  LieSubalgebra.subset_lieSpan (.inr (.inr ⟨(i, j), rfl⟩))

/-- **The operators `f ↦ ⟨f⟩ w + ⟨w f⟩ 1`** belong to the embedding algebra for the entries `w`
of `U`. -/
theorem rankTwo_entryVec_mem (hN : 0 < N) (h2 : 2 ≤ N) (i j : Fin N) :
    rankTwo (pairing μ) (unit hN) 1 (entryVec hN i j) ∈ 𝐐 := by
  obtain ⟨i', hi'⟩ : ∃ i' : Fin N, i' ≠ i := by
    have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 h2
    exact exists_ne i
  have h1 := lie_antisymm (B := pairing μ) (e := unit hN)
    (pairing_compress_mul μ fun f ↦ linkUrev_apply (D := 𝐃) j i' f)
    (compress_linkUrev_entryVec μ hN i' j i' j)
    ((compress_linkUrev_entryVec μ hN i' j i j).trans (by
      rw [haarInner_coeff_of_ne μ fun h ↦ hi' (Prod.ext_iff.1 h).1, zero_smul]))
  rw [← lie_compress_linkU] at h1
  have h3 := (𝐐).lie_mem (compress_linkUrev_mem μ j i')
    ((𝐐).lie_mem (compress_linkU_mem μ i' j) (compress_linkU_mem μ i j))
  rw [h1] at h3
  have h4 := (𝐐).smul_mem (haarInner μ (continuous_specialUnitaryHom (n := Fin N))
    specialUnitaryHom_mem_unitaryGroup (coeff 𝐃 i' j) (coeff 𝐃 i' j))⁻¹ h3
  rwa [inv_smul_smul₀ (haarInner_coeff_self_ne_zero μ i' j)] at h4

/-- **From the entries to all minors**: the size of the minor increases by one and the sign
changes under a commutator with a link variable. -/
theorem rankTwo_mem (hN : 0 < N) (h2 : 2 ≤ N) {ε : ℂ}
    (h : ∀ i j, rankTwo (pairing μ) (unit hN) ε (entryVec hN i j) ∈ 𝐐) (m : ℕ)
    (hm : m + 1 < N) (I J : Fin (m + 1) → Fin N) :
    rankTwo (pairing μ) (unit hN) (ε * (-1) ^ m) (vec hN hm.le I J) ∈ 𝐐 := by
  induction m with
  | zero =>
    have hI : ∀ I : Fin 1 → Fin N, I = fun _ ↦ I 0 := fun I ↦
      funext fun a ↦ by rw [Subsingleton.elim a 0]
    rw [pow_zero, mul_one, hI I, hI J, ← entryVec_eq]
    exact h _ _
  | succ m ih =>
    obtain ⟨i, I, rfl⟩ : ∃ i I', I = (Fin.cons i I' : Fin (m + 1 + 1) → Fin N) :=
      ⟨I 0, Fin.tail I, (Fin.cons_self_tail I).symm⟩
    obtain ⟨j, J, rfl⟩ : ∃ j J', J = (Fin.cons j J' : Fin (m + 1 + 1) → Fin N) :=
      ⟨J 0, Fin.tail J, (Fin.cons_self_tail J).symm⟩
    have hAe := compress_linkU_unit μ hN i j
    have h1 := lie_rankTwo (B := pairing μ) (e := unit hN) (pairing_symm μ)
      (pairing_unit_unit μ hN) (pairing_compress_mul μ fun f ↦ linkU_apply (D := 𝐃) i j f)
      (ε := ε * (-1) ^ m) (u := vec hN (by omega) I J)
      (integral_vec μ hN m.succ_pos (by omega) I J)
      (by rw [hAe]; exact integral_entryVec μ hN h2 i j)
      (by rw [hAe, pairing_vec_entryVec μ hN hm, mul_zero])
    rw [hAe, compress_linkU_vec μ hN hm.le, rankTwo_smul] at h1
    have h3 := ih (by omega) I J
    have h4 := add_mem ((𝐐).lie_mem (compress_linkU_mem μ i j) h3)
      ((𝐐).lie_mem h3 (rankTwo_entryVec_mem μ hN h2 i j))
    rw [h1] at h4
    have h5 := (𝐐).smul_mem ((m + 1 + 1 : ℕ) : ℂ) h4
    rw [smul_inv_smul₀ (Nat.cast_ne_zero.2 (Nat.succ_ne_zero _))] at h5
    rwa [pow_succ, mul_neg_one, mul_neg]

/-! ### Even `N` -/

/-- For even `N` the embedding algebra is `so(J)` for the form `J(f, h) = ∫ f(g) h(-g) dg`. -/
theorem embeddingAlgebra_minorSpace_of_even (hN : 0 < N) (he : Even N) :
    𝐐 = skewAdjointLieSubalgebra
      (form μ (continuous_specialUnitaryHom (n := Fin N)) (minorSpace N) (negOne he)) := by
  have := isMulRightInvariant_of_compactSpace μ
  have h2 : 2 ≤ N := by
    obtain ⟨m, hm⟩ := he
    omega
  refine le_antisymm (embeddingAlgebra_le_skewAdjoint_minorSpace μ he) ?_
  have hz : ∀ (k : ℕ) (I J : Fin k → Fin N), leftHom 𝐃 (negOne he) (tupleMinor I J) =
      (-1 : ℂ) ^ k • tupleMinor I J := fun k I J ↦ by
    have h1 : negOne he = centre (N := N) (ω := -1) he.neg_one_pow (by simp) :=
      Subtype.ext (by simp [negOne, centre])
    rw [h1, hasLevel_tupleMinor I J (-1) he.neg_one_pow (by simp), star_neg, star_one]
  have hs := form_symm (F := minorSpace N) μ (continuous_specialUnitaryHom (n := Fin N))
    (specialUnitaryHom_negOne he)
  have hform : ∀ (k : ℕ) (hk : k ≤ N) (I J : Fin k → Fin N) (f : minorSpace N),
      form μ (continuous_specialUnitaryHom (n := Fin N)) (minorSpace N) (negOne he)
        (vec hN hk I J) f = (-1) ^ k * pairing μ (vec hN hk I J) f := fun k hk I J f ↦ by
    rw [hs, form_apply]
    change 𝐄 (f.val * leftHom 𝐃 (negOne he) (tupleMinor I J)) = _
    rw [hz, mul_smul_comm, map_smul, smul_eq_mul, mul_comm f.val]
    rfl
  have hunit : ∀ f, form μ (continuous_specialUnitaryHom (n := Fin N)) (minorSpace N) (negOne he)
      (unit hN) f = pairing μ (unit hN) f := fun f ↦ by
    have := hform 0 (Nat.zero_le N) Fin.elim0 Fin.elim0 f
    rwa [vec_zero, pow_zero, one_mul] at this
  refine skewAdjoint_le_of_wedge_unit_mem hs
    (form_nondegenerate μ _ specialUnitaryHom_mem_unitaryGroup (specialUnitaryHom_negOne he)
      (fun _ ↦ conj_mem_minorSpace) fun _ ↦ leftHom_mem_minorSpace he) (e := unit hN)
    ((hunit _).trans (pairing_unit_unit μ hN)) fun x ↦ ?_
  let W : Submodule ℂ (minorSpace N) :=
    { carrier := {x | wedge (form μ (continuous_specialUnitaryHom (n := Fin N)) (minorSpace N)
        (negOne he)) x (unit hN) ∈ 𝐐}
      add_mem' := fun {x y} hx hy ↦ by
        change wedge _ (x + y) _ ∈ 𝐐
        rw [wedge_add_left]
        exact add_mem hx hy
      zero_mem' := by
        change wedge _ 0 _ ∈ 𝐐
        rw [← zero_smul ℂ (0 : minorSpace N), wedge_smul_left, zero_smul]
        exact zero_mem _
      smul_mem' := fun c x hx ↦ by
        change wedge _ (c • x) _ ∈ 𝐐
        rw [wedge_smul_left]
        exact (𝐐).smul_mem c hx }
  have hW : W = ⊤ := eq_top_of_vec_mem hN fun k hk I J ↦ by
    change wedge _ (vec hN hk.le I J) (unit hN) ∈ 𝐐
    rcases k with _ | m
    · rw [vec_zero, wedge_self]
      exact zero_mem _
    · have h3 := rankTwo_mem μ hN h2 (rankTwo_entryVec_mem μ hN h2) m hk I J
      convert h3 using 1
      refine LinearMap.ext fun f ↦ ?_
      rw [wedge_apply, rankTwo_apply, hunit, hform, pow_succ]
      module
  have hx : x ∈ W := by rw [hW]; exact Submodule.mem_top
  exact hx

/-- **The embedding algebra of all antisymmetric representations for even `N`** is `so(D)` with
`D = binom(2N, N) - 1`. This corrects the conjecture of arXiv:2112.02090v1, `body.tex`,
line 621. -/
theorem nonempty_embeddingAlgebra_equiv_so_minorSpace (hN : 0 < N) (he : Even N) :
    Nonempty (𝐐 ≃ₗ⁅ℂ⁆ LieAlgebra.Orthogonal.so (Fin ((2 * N).choose N - 1)) ℂ) := by
  have h := nonempty_equiv_so
    (form_symm (F := minorSpace N) μ (continuous_specialUnitaryHom (n := Fin N))
      (specialUnitaryHom_negOne he))
    (form_nondegenerate μ _ specialUnitaryHom_mem_unitaryGroup (specialUnitaryHom_negOne he)
      (fun _ ↦ conj_mem_minorSpace) fun _ ↦ leftHom_mem_minorSpace he)
  rw [finrank_minorSpace] at h
  exact embeddingAlgebra_minorSpace_of_even μ hN he ▸ h

/-! ### Odd `N` -/

/-- The mean value of an entry with some minor of size `N - 1` does not vanish. -/
theorem exists_pairing_entryVec_ne_zero (hN : 0 < N) (i j : Fin N) :
    ∃ I J : Fin (N - 1) → Fin N,
      pairing μ (vec hN (Nat.sub_le N 1) I J) (entryVec hN i j) ≠ 0 := by
  by_contra! h
  have h0 : pairing μ (entryVec hN i j) = 0 := linearMap_ext_vec hN fun k hk I J ↦ by
    rw [pairing_symm, LinearMap.zero_apply]
    rcases Nat.lt_or_ge (k + 1) N with hk1 | hk1
    · exact pairing_vec_entryVec μ hN hk1 I J i j
    · obtain rfl : k = N - 1 := by omega
      exact h I J
  have h1 := pairing_nondegenerate μ (entryVec hN i j) fun x ↦ by rw [h0, LinearMap.zero_apply]
  exact haarInner_coeff_self_ne_zero μ i j ((haarInner_self_eq_zero μ _ _).2
    (congrArg Subtype.val h1))

/-- **For odd `N ≥ 3` the entries also occur with the opposite sign**: the operators
`f ↦ ⟨f⟩ w - ⟨w f⟩ 1` belong to the embedding algebra. -/
theorem rankTwo_neg_entryVec_mem (h3 : 3 ≤ N) (ho : Odd N) (i j : Fin N) :
    rankTwo (pairing μ) (unit (by omega)) (-1) (entryVec (by omega) i j) ∈ 𝐐 := by
  have hN : 0 < N := by omega
  have h2 : 2 ≤ N := by omega
  obtain ⟨I, J, hIJ⟩ := exists_pairing_entryVec_ne_zero μ hN i j
  obtain ⟨m, hm⟩ : ∃ m, N - 1 = m + 1 := ⟨N - 2, by omega⟩
  have hu : ∀ (k : ℕ) (hk : k = m + 1) (hk' : k ≤ N) (I J : Fin k → Fin N),
      rankTwo (pairing μ) (unit hN) (-1) (vec hN hk' I J) ∈ 𝐐 := by
    rintro _ rfl hk' I J
    have h := rankTwo_mem μ hN h2 (rankTwo_entryVec_mem μ hN h2) m (by omega) I J
    have hodd : Odd m := by
      obtain ⟨l, hl⟩ := ho
      exact ⟨l - 1, by omega⟩
    rwa [hodd.neg_one_pow, one_mul] at h
  have h1 := lie_lie_rankTwo (B := pairing μ) (e := unit hN) (pairing_symm μ)
    (pairing_unit_unit μ hN) (u := vec hN (Nat.sub_le N 1) I J) (w := entryVec hN i j)
    (integral_vec μ hN (by omega) (by omega) I J) (integral_entryVec μ hN h2 i j)
    (by
      nth_rewrite 1 [entryVec_eq]
      exact pairing_vec_entryVec μ hN (by omega) _ _ i j)
  have hw := rankTwo_entryVec_mem μ hN h2 i j
  have h4 := (𝐐).lie_mem ((𝐐).lie_mem (hu _ hm (Nat.sub_le N 1) I J) hw) hw
  rw [h1] at h4
  have h5 := (𝐐).smul_mem (3 * pairing μ (vec hN (Nat.sub_le N 1) I J) (entryVec hN i j))⁻¹ h4
  rwa [inv_smul_smul₀ (mul_ne_zero three_ne_zero hIJ)] at h5

/-- For odd `N ≥ 3` the operators `f ↦ ⟨f⟩ x ± ⟨x f⟩ 1` belong to the embedding algebra for every
`x` of mean value zero. -/
theorem rankTwo_mem_of_odd (h3 : 3 ≤ N) (ho : Odd N) {ε : ℂ} (hε : ε = 1 ∨ ε = -1)
    (x : minorSpace N) (hx : pairing μ (unit (by omega)) x = 0) :
    rankTwo (pairing μ) (unit (by omega)) ε x ∈ 𝐐 := by
  have hN : 0 < N := by omega
  have h2 : 2 ≤ N := by omega
  have hentry : ∀ ε : ℂ, ε = 1 ∨ ε = -1 → ∀ i j,
      rankTwo (pairing μ) (unit hN) ε (entryVec hN i j) ∈ 𝐐 := by
    rintro ε (rfl | rfl) i j
    · exact rankTwo_entryVec_mem μ hN h2 i j
    · exact rankTwo_neg_entryVec_mem μ h3 ho i j
  let T : minorSpace N →ₗ[ℂ] Module.End ℂ (minorSpace N) :=
    { toFun := fun x ↦ rankTwo (pairing μ) (unit hN) ε (x - pairing μ (unit hN) x • unit hN)
      map_add' := fun x y ↦ by
        rw [← rankTwo_add, map_add]
        congr 1
        module
      map_smul' := fun c x ↦ by
        rw [RingHom.id_apply, ← rankTwo_smul, map_smul, smul_eq_mul]
        congr 1
        module }
  have hW : (𝐐).toSubmodule.comap T = ⊤ := eq_top_of_vec_mem hN fun k hk I J ↦ by
    change rankTwo (pairing μ) (unit hN) ε
      (vec hN hk.le I J - pairing μ (unit hN) (vec hN hk.le I J) • unit hN) ∈ 𝐐
    rcases k with _ | m
    · rw [vec_zero, pairing_unit_unit, one_smul, sub_self,
        ← zero_smul ℂ (0 : minorSpace N), rankTwo_smul, zero_smul]
      exact zero_mem _
    · rw [integral_vec μ hN m.succ_pos hk, zero_smul, sub_zero]
      have hs : ((-1 : ℂ)) ^ m = 1 ∨ (-1 : ℂ) ^ m = -1 := neg_one_pow_eq_or ℂ m
      have h4 := rankTwo_mem μ hN h2 (hentry (ε * (-1) ^ m) (by
        rcases hε with rfl | rfl <;> rcases hs with hs | hs <;> rw [hs] <;> simp)) m hk I J
      rwa [mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, mul_one] at h4
  have h5 : x ∈ (𝐐).toSubmodule.comap T := by rw [hW]; exact Submodule.mem_top
  have h6 : rankTwo (pairing μ) (unit hN) ε (x - pairing μ (unit hN) x • unit hN) ∈ 𝐐 := h5
  rwa [hx, zero_smul, sub_zero] at h6

/-! ### The trace -/

omit [MeasurableSpace (specialUnitaryGroup (Fin N) ℂ)]
  [BorelSpace (specialUnitaryGroup (Fin N) ℂ)] in
theorem leftHom_centre_mem {ω : ℂ} (h : ω ^ N = 1) (h' : ω * star ω = 1) {f : Space 𝐃}
    (hf : f ∈ minorSpace N) : leftHom 𝐃 (centre h h') f ∈ minorSpace N :=
  minorSpace_induction (p := fun f ↦ leftHom 𝐃 (centre h h') f ∈ minorSpace N)
    (by rw [map_zero]; exact Submodule.zero_mem _)
    (fun _ _ h1 h2 ↦ by rw [map_add]; exact Submodule.add_mem _ h1 h2)
    (fun _ _ h1 ↦ by rw [map_smul]; exact Submodule.smul_mem _ _ h1)
    (fun k hk I J ↦ by
      rw [hasLevel_tupleMinor I J ω h h']
      exact Submodule.smul_mem _ _ (tupleMinor_mem hk.le (by omega) I J)) hf

/-- The projected multiplication operator of a function of level `m`, `0 < m < N`, has trace
zero. -/
theorem trace_compress_mul (hN : 0 < N) {A : Module.End ℂ (Space 𝐃)} {w : Space 𝐃}
    (hA : ∀ f, A f = w * f) {m : ℕ} (hw : HasLevel w m) (h0 : 0 < m) (hm : m < N) :
    LinearMap.trace ℂ _ (𝐏 A) = 0 := by
  obtain ⟨ω, h1, h2, h3⟩ := exists_centre (N := N) (by omega)
  have h1' : (star ω) ^ N = 1 := by rw [← star_pow, h1, star_one]
  have h2' : star ω * star (star ω) = 1 := by rw [star_star, mul_comm, h2]
  let Z : Module.End ℂ (minorSpace N) :=
    (leftHom 𝐃 (centre h1 h2)).restrict fun f ↦ leftHom_centre_mem h1 h2
  let Z' : Module.End ℂ (minorSpace N) :=
    (leftHom 𝐃 (centre h1' h2')).restrict fun f ↦ leftHom_centre_mem h1' h2'
  have hZ : Z' * Z = 1 := linearMap_ext_vec hN fun k hk I J ↦ Subtype.ext <| by
    change leftHom 𝐃 (centre h1' h2') (leftHom 𝐃 (centre h1 h2) (tupleMinor I J)) = tupleMinor I J
    rw [hasLevel_tupleMinor I J ω h1 h2, map_smul, hasLevel_tupleMinor I J _ h1' h2', smul_smul,
      star_star, ← mul_pow, mul_comm, h2, one_pow, one_smul]
  have hZA : Z * 𝐏 A = (star ω) ^ m • (𝐏 A * Z) := by
    refine LinearMap.ext fun f ↦ (sub_eq_zero.1 (pairing_nondegenerate μ _ fun h ↦ ?_))
    suffices h0 : pairing μ ((Z * 𝐏 A) f - ((star ω) ^ m • (𝐏 A * Z)) f) = 0 by
      rw [h0, LinearMap.zero_apply]
    refine linearMap_ext_vec hN fun k hk I J ↦ ?_
    rw [map_sub, LinearMap.sub_apply, LinearMap.zero_apply, sub_eq_zero, LinearMap.smul_apply,
      map_smul, LinearMap.smul_apply, pairing_apply, pairing_apply, mul_apply_eq_comp,
      mul_apply_eq_comp, compress_apply μ _ _ _ A (Z f),
      integral_proj_mul μ _ (vec hN hk.le I J).property, hA]
    change 𝐄 (leftHom 𝐃 (centre h1 h2) (𝐏 A f).val * tupleMinor I J) =
      _ • 𝐄 (w * leftHom 𝐃 (centre h1 h2) f.val * tupleMinor I J)
    have h4 : tupleMinor I J = ω ^ k • leftHom 𝐃 (centre h1 h2) (tupleMinor I J) := by
      rw [hasLevel_tupleMinor I J ω h1 h2, smul_smul, ← mul_pow, h2, one_pow, one_smul]
    have h5 : ∀ x y : Space 𝐃, 𝐄 (leftHom 𝐃 (centre h1 h2) x * leftHom 𝐃 (centre h1 h2) y) =
        𝐄 (x * y) := fun x y ↦ by
      have := integral_leftHom μ (continuous_specialUnitaryHom (n := Fin N)) (centre h1 h2) (x * y)
      rwa [leftHom_apply, map_mul] at this
    have h6 : (star ω) ^ m • (w * leftHom 𝐃 (centre h1 h2) f.val) =
        leftHom 𝐃 (centre h1 h2) (w * f.val) := by
      have := hw ω h1 h2
      rw [leftHom_apply] at this ⊢
      rw [leftHom_apply, map_mul, this, smul_mul_assoc]
    rw [← map_smul, ← smul_mul_assoc, h6, h4, mul_smul_comm, mul_smul_comm, map_smul, map_smul,
      h5, h5, compress_apply, integral_proj_mul μ _ (tupleMinor_mem hk.le hN I J), hA]
  have h7 : LinearMap.trace ℂ _ (𝐏 A) = (star ω) ^ m * LinearMap.trace ℂ _ (𝐏 A) := by
    calc LinearMap.trace ℂ _ (𝐏 A) = LinearMap.trace ℂ _ (Z' * (Z * 𝐏 A)) := by
          rw [← mul_assoc, hZ, one_mul]
      _ = (star ω) ^ m * LinearMap.trace ℂ _ (Z' * (𝐏 A * Z)) := by
          rw [hZA, mul_smul_comm, map_smul, smul_eq_mul]
      _ = (star ω) ^ m * LinearMap.trace ℂ _ (𝐏 A) := by
          rw [LinearMap.trace_mul_comm, mul_assoc, mul_eq_one_comm.1 hZ, mul_one]
  have h8 : ((star ω) ^ m - 1) * LinearMap.trace ℂ _ (𝐏 A) = 0 := by
    rw [sub_mul, ← h7, one_mul, sub_self]
  refine (mul_eq_zero.1 h8).resolve_left (sub_ne_zero.2 fun h ↦ h3 m h0 hm ?_)
  rw [← star_star (ω ^ m), star_pow, h, star_one]

/-- The operators of the embedding algebra have trace zero. -/
theorem trace_eq_zero_of_mem (h2 : 2 ≤ N) {T : Module.End ℂ (minorSpace N)} (hT : T ∈ 𝐐) :
    LinearMap.trace ℂ _ T = 0 := by
  have hN : 0 < N := by omega
  have := isMulRightInvariant_of_compactSpace μ
  let K : LieSubalgebra ℂ (Module.End ℂ (minorSpace N)) :=
    { LinearMap.ker (LinearMap.trace ℂ (minorSpace N)) with
      lie_mem' := fun {x y} _ _ ↦ by
        change LinearMap.trace ℂ _ (x * y - y * x) = 0
        rw [map_sub, LinearMap.trace_mul_comm, sub_self] }
  suffices h : 𝐐 ≤ K from h hT
  refine LieSubalgebra.lieSpan_le.2 ?_
  rintro _ ((⟨X, rfl⟩ | ⟨X, rfl⟩) | (⟨p, rfl⟩ | ⟨p, rfl⟩))
  · refine trace_eq_zero_of_mem_skewAdjoint (pairing_symm μ) (pairing_nondegenerate μ)
      (compress_mem_skewAdjoint_pairing μ fun f h ↦ ?_)
    have := integral_leftGen μ (continuous_specialUnitaryHom (n := Fin N)) X (f * h)
    rw [leftGen_mul, map_add, mul_comm h] at this
    exact eq_neg_of_add_eq_zero_right this
  · refine trace_eq_zero_of_mem_skewAdjoint (pairing_symm μ) (pairing_nondegenerate μ)
      (compress_mem_skewAdjoint_pairing μ fun f h ↦ ?_)
    have := integral_rightGen μ (continuous_specialUnitaryHom (n := Fin N)) X (f * h)
    rw [rightGen_mul, map_add, mul_comm h] at this
    exact eq_neg_of_add_eq_zero_right this
  · exact trace_compress_mul μ hN (fun f ↦ linkU_apply _ _ _ f) (hasLevel_coeff p.1 p.2) one_pos
      (by omega)
  · exact trace_compress_mul μ hN (fun f ↦ linkUrev_apply _ _ _ f) (hasLevel_coeffInv p.1 p.2)
      (by omega) (by omega)

/-- **For odd `N ≥ 3` the embedding algebra consists of all operators of trace zero** on
`H_Q`. -/
theorem mem_embeddingAlgebra_minorSpace_of_odd (h3 : 3 ≤ N) (ho : Odd N)
    (T : Module.End ℂ (minorSpace N)) : T ∈ 𝐐 ↔ LinearMap.trace ℂ _ T = 0 :=
  ⟨trace_eq_zero_of_mem μ (by omega), mem_of_trace_eq_zero (pairing_symm μ)
    (pairing_nondegenerate μ) (pairing_unit_unit μ (by omega))
    (rankTwo_mem_of_odd μ h3 ho (.inl rfl)) (rankTwo_mem_of_odd μ h3 ho (.inr rfl))⟩

/-- **The conjecture of arXiv:2112.02090v1 holds for every odd `N ≥ 3`**: the qubit embedding
algebra of `Q = {1, N, ⋀²N, …, ⋀^{N-1}N}` is the Lie algebra of `SU(D)`, `D = binom(2N, N) - 1`,
over the complex numbers. The source states it in `body.tex`, line 621, from numerical results at
`N = 3`, for all `N`; for even `N` it is false
(`LGT.QubitEmbedding.nonempty_embeddingAlgebra_equiv_so_minorSpace`). -/
theorem nonempty_embeddingAlgebra_equiv_sl (h3 : 3 ≤ N) (ho : Odd N) :
    Nonempty (𝐐 ≃ₗ⁅ℂ⁆ LieAlgebra.SpecialLinear.sl (Fin ((2 * N).choose N - 1)) ℂ) := by
  have h := nonempty_equiv_sl (mem_embeddingAlgebra_minorSpace_of_odd μ h3 ho)
  rwa [finrank_minorSpace] at h

end QubitEmbedding

end LGT

end
