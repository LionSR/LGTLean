/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.OneLink.PartitionSum
import LGTLean.Examples.OneLink.UnitaryCharacter
import LGTLean.Realization.SpecialUnitaryGroup
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.RingTheory.RootsOfUnity.Complex
import QICLean.Spectral.Eigenvalue.MatrixSpectralDecomp

/-!
# The moments of the trace over `SU(N)`

Equation `Q_def_app` of arXiv:2008.00773, with equation `QSUN`: for the Haar measure of `SU(N)`,
`∫ (Tr U)^{r + q N} conj (Tr U)^r dU = Σ_{λ ⊢ r} d(λ) d(λ + q^N) = Q_N(r, q)`
(`LGT.OneLink.integral_trace_pow`), and the moment `∫ (Tr U)^a conj (Tr U)^b dU` vanishes if
`a ≢ b` modulo `N` (`LGT.OneLink.integral_trace_pow_eq_zero`).

By `(Tr U)^k = Σ_λ d_λ χ_λ(U)` and the orthogonality of characters of equal degree
(`LGTLean.Examples.OneLink.UnitaryCharacter`) it remains to compare characters of the degrees `r`
and `r + q N`: the Weyl character formula gives `χ_{λ + q^N}(U) = (det U)^q χ_λ(U)`
(`TensorPower.unitaryChar_shift`), which is `χ_λ(U)` on `SU(N)`.
-/

open Finset Matrix PermutationRepresentation MeasureTheory

open scoped Nat Topology

namespace TensorPower

variable {N k k' : ℕ}

/-! ### Adding full columns -/

private theorem alternant_shift (p : Fin N → ℕ) (q : ℕ) (y : Fin N → ℂ) :
    Partition.alternant (Partition.shiftedPart fun i ↦ p i + q) y =
      (∏ i, y i) ^ q * Partition.alternant (Partition.shiftedPart p) y := by
  rw [Partition.alternant, Partition.alternant, ← prod_pow, ← det_mul_column]
  congr 1
  ext i j
  simp only [of_apply, Partition.shiftedPart]
  rw [← pow_add]
  congr 1
  ring

private theorem alternant_ne_zero {y : Fin N → ℂ} (hy : Function.Injective y) :
    Partition.alternant (Partition.shiftedPart (0 : Fin N → ℕ)) y ≠ 0 := by
  have h1 : Partition.alternant (Partition.shiftedPart (0 : Fin N → ℕ)) y =
      ((vandermonde y).submatrix id Fin.revPerm).det := by
    rw [Partition.alternant]
    congr 1
    ext i j
    simp only [of_apply, submatrix_apply, vandermonde_apply, id, Fin.revPerm_apply, Fin.val_rev,
      Partition.shiftedPart, Pi.zero_apply, zero_add]
    congr 1
    omega
  rw [h1, det_permute']
  refine mul_ne_zero ?_ (det_vandermonde_ne_zero_iff.mpr hy)
  exact_mod_cast (Equiv.Perm.sign Fin.revPerm).ne_zero

theorem continuous_glChar (l : IrrepLabel (Equiv.Perm (Fin k))) :
    Continuous fun y : Fin N → ℂ ↦ glChar N l y := by
  unfold glChar
  refine Continuous.matrix_trace (Continuous.matrix_mul continuous_const ?_)
  refine continuous_matrix fun x z ↦ ?_
  simp only [tensorPow_apply]
  exact continuous_finsetProd _ fun j _ ↦ (continuous_id.matrix_diagonal).matrix_elem _ _

/-- Adding `q` full columns multiplies the character by `(∏ y_i)^q`. -/
theorem glChar_shift {l : IrrepLabel (Equiv.Perm (Fin k))} {l' : IrrepLabel (Equiv.Perm (Fin k'))}
    (hl : HasRows N l) (hl' : HasRows N l') {q : ℕ} (h : part N l' = fun i ↦ part N l i + q)
    (y : Fin N → ℂ) : glChar N l' y = (∏ i, y i) ^ q * glChar N l y := by
  -- for distinct entries, by the Weyl character formula
  have key (y : Fin N → ℂ) (hy : Function.Injective y) :
      glChar N l' y = (∏ i, y i) ^ q * glChar N l y := by
    apply mul_left_cancel₀ (alternant_ne_zero hy)
    rw [alternant_mul_glChar hl', h, alternant_shift, ← alternant_mul_glChar hl]
    ring
  -- in general, by continuity along `y + t (0, 1, …, N - 1)`
  let z : ℂ → Fin N → ℂ := fun t i ↦ y i + t * (i : ℕ)
  have hz : Continuous z := by fun_prop
  have hinj : ∀ᶠ t in 𝓝[≠] (0 : ℂ), Function.Injective (z t) := by
    have h1 : ∀ i j : Fin N, i ≠ j → ∀ᶠ t in 𝓝[≠] (0 : ℂ), z t i ≠ z t j := by
      intro i j hij
      have hd : ((i : ℕ) : ℂ) - (j : ℕ) ≠ 0 := by
        rw [sub_ne_zero]; exact_mod_cast fun h ↦ hij (Fin.ext h)
      -- at most one value of `t` is excluded
      have h2 : ∀ t, z t i = z t j → t = (y j - y i) / (((i : ℕ) : ℂ) - (j : ℕ)) := by
        intro t ht
        rw [eq_div_iff hd]
        simp only [z] at ht
        linear_combination ht
      by_cases h0 : (y j - y i) / (((i : ℕ) : ℂ) - (j : ℕ)) = 0
      · filter_upwards [self_mem_nhdsWithin] with t ht hcon
        exact ht ((h2 t hcon).trans h0)
      · filter_upwards [nhdsWithin_le_nhds (isOpen_ne.mem_nhds (Ne.symm h0))] with t ht hcon
        exact ht (h2 t hcon)
    have h3 := (Filter.eventually_all.mpr fun i ↦ Filter.eventually_all.mpr fun j ↦
      (by by_cases hij : i = j
          · exact Filter.Eventually.of_forall fun t h ↦ absurd hij h
          · filter_upwards [h1 i j hij] with t ht _ using ht :
        ∀ᶠ t in 𝓝[≠] (0 : ℂ), i ≠ j → z t i ≠ z t j))
    filter_upwards [h3] with t ht i j hij
    by_contra hne
    exact ht i j hne hij
  have hz0 : z 0 = y := by ext i; simp [z]
  have c1 := (((continuous_glChar l').comp hz).tendsto 0).mono_left
    (nhdsWithin_le_nhds (s := {0}ᶜ))
  have c2 := ((((continuous_finsetProd univ fun i _ ↦ (continuous_apply i).comp hz).pow q).mul
    ((continuous_glChar l).comp hz)).tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  have h4 := tendsto_nhds_unique c1 (c2.congr' (hinj.mono fun t ht ↦ (key _ ht).symm))
  change glChar N l' (z 0) = (∏ i, z 0 i) ^ q * glChar N l (z 0) at h4
  rwa [hz0] at h4

/-- A unitary matrix is diagonal in an orthonormal basis. -/
theorem exists_unitary_diagonal {U : Matrix (Fin N) (Fin N) ℂ} (hU : U ∈ unitaryGroup (Fin N) ℂ) :
    ∃ (V : Matrix (Fin N) (Fin N) ℂ) (y : Fin N → ℂ), Vᴴ * V = 1 ∧ V * Vᴴ = 1 ∧
      U = V * diagonal y * Vᴴ := by
  have h1 : U * Uᴴ = 1 := mem_unitaryGroup_iff.mp hU
  have h2 : Uᴴ * U = 1 := mem_unitaryGroup_iff'.mp hU
  let A : Matrix (Fin N) (Fin N) ℂ := U + Uᴴ
  let B : Matrix (Fin N) (Fin N) ℂ := Complex.I • (Uᴴ - U)
  have hA : A.IsHermitian := by
    simp only [IsHermitian, A, conjTranspose_add, conjTranspose_conjTranspose, add_comm]
  have hB : B.IsHermitian := by
    simp only [IsHermitian, B, conjTranspose_smul, conjTranspose_sub, conjTranspose_conjTranspose,
      Complex.star_def, Complex.conj_I]
    rw [neg_smul, ← smul_neg, neg_sub]
  have hAB : A * B = B * A := by
    have h3 : (U + Uᴴ) * (Uᴴ - U) = (Uᴴ - U) * (U + Uᴴ) := by
      rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add,
        Matrix.mul_add, h1, h2]
      abel
    simp only [A, B, mul_smul_comm, smul_mul_assoc, h3]
  obtain ⟨V, a, b, hV1, hV2, eA, eB⟩ := exists_unitary_diagonal_of_commute hA hB hAB
  refine ⟨V, fun i ↦ ((a i : ℂ) + Complex.I * b i) / 2, hV1, hV2, ?_⟩
  have e : U = (1 / 2 : ℂ) • (A + Complex.I • B) := by
    simp only [A, B, smul_smul, Complex.I_mul_I]
    ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]
    ring
  have e2 : diagonal (fun i ↦ ((a i : ℂ) + Complex.I * b i) / 2) = (1 / 2 : ℂ) •
      (diagonal (fun i ↦ (a i : ℂ)) + Complex.I • diagonal fun i ↦ (b i : ℂ)) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp; ring
    · simp [hij]
  rw [e2]
  conv_lhs => rw [e, eA, eB]
  simp only [mul_smul_comm, smul_mul_assoc, Matrix.mul_add, Matrix.add_mul]

theorem unitaryChar_conj (l : IrrepLabel (Equiv.Perm (Fin k))) {V : Matrix (Fin N) (Fin N) ℂ}
    (hV : Vᴴ * V = 1) (y : Fin N → ℂ) :
    unitaryChar l (V * diagonal y * Vᴴ) = glChar N l y := by
  have hcomm : Commute (unitOp N l) (tensorPow V) :=
    commute_unitOp (commute_permOp_copyPerm_tensorPow V) l
  have e : unitOp N l * tensorPow (V * diagonal y * Vᴴ) =
      tensorPow V * (unitOp N l * tensorPow (diagonal y)) * tensorPow Vᴴ := by
    rw [tensorPow_mul, tensorPow_mul]
    simp only [← Matrix.mul_assoc, hcomm.eq]
  rw [unitaryChar, e, trace_mul_comm, ← Matrix.mul_assoc, ← tensorPow_mul, hV, tensorPow_one,
    Matrix.one_mul, glChar]

/-- `χ_{λ + q^N}(U) = (det U)^q χ_λ(U)` for unitary `U`. -/
theorem unitaryChar_shift {l : IrrepLabel (Equiv.Perm (Fin k))}
    {l' : IrrepLabel (Equiv.Perm (Fin k'))} (hl : HasRows N l) (hl' : HasRows N l') {q : ℕ}
    (h : part N l' = fun i ↦ part N l i + q) {U : Matrix (Fin N) (Fin N) ℂ}
    (hU : U ∈ unitaryGroup (Fin N) ℂ) :
    unitaryChar l' U = U.det ^ q * unitaryChar l U := by
  obtain ⟨V, y, hV1, hV2, rfl⟩ := exists_unitary_diagonal hU
  rw [unitaryChar_conj l' hV1, unitaryChar_conj l hV1, glChar_shift hl hl' h]
  congr 2
  rw [det_mul, det_mul, det_diagonal, mul_right_comm, ← det_mul, hV2, det_one, one_mul]

/-- The dimension of a label is that of its partition. -/
theorem dim_eq_dimSym {l : IrrepLabel (Equiv.Perm (Fin k))} (hl : HasRows N l) :
    (l.dim : ℝ) = LGT.OneLink.dimSym (part N l) := by
  rw [dim_eq_hookFormula_of_rows l hl, Partition.hookFormula, LGT.OneLink.dimSym]
  congr 1
  congr 1
  rw [prod_sigma', Partition.rowPairs]
  refine prod_nbij' (fun p ↦ ⟨p.1, p.2⟩) (fun p ↦ (p.1, p.2)) ?_ ?_ ?_ ?_ ?_
  · intro p hp; simpa using hp
  · rintro ⟨i, j⟩ hp; simpa using hp
  · intro p _; rfl
  · rintro ⟨i, j⟩ _; rfl
  · rintro ⟨i, j⟩ _
    have hi := i.2
    have hj := j.2
    have e1 : ((N - 1 - (i : ℕ) : ℕ) : ℝ) = N - 1 - (i : ℕ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
    have e2 : ((N - 1 - (j : ℕ) : ℕ) : ℝ) = N - 1 - (j : ℕ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
    simp only [Partition.shiftedPart]
    push_cast [e1, e2]
    ring

end TensorPower

namespace LGT.OneLink

open TensorPower

variable {N : ℕ}

/-! ### The group `SU(N)` -/

/-- `SU(N)`. -/
abbrev SUN (N : ℕ) := specialUnitaryGroup (Fin N) ℂ

/-- The inclusion of `SU(N)` in the matrices. -/
noncomputable def incl (N : ℕ) : SUN N →* Matrix (Fin N) (Fin N) ℂ :=
  (specialUnitaryGroup (Fin N) ℂ).subtype

theorem continuous_incl : Continuous (incl N) := continuous_subtype_val

theorem incl_mem (g : SUN N) : incl N g ∈ unitaryGroup (Fin N) ℂ := g.2.1

theorem det_incl (g : SUN N) : (incl N g).det = 1 := g.2.2

theorem hasFullCommutant_incl (hN : 0 < N) : HasFullCommutant (incl N) := by
  intro k X hX U hU
  -- `U = z V` with `z^N = det U` and `V ∈ SU(N)`
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq U.det hN
  have hdet : ‖U.det‖ = 1 := by
    have h1 := congrArg Matrix.det (mem_unitaryGroup_iff.mp hU)
    rw [det_mul, star_eq_conjTranspose, det_conjTranspose, det_one, Complex.star_def,
      Complex.mul_conj, Complex.normSq_eq_norm_sq] at h1
    have h2 : ‖U.det‖ ^ 2 = 1 := by exact_mod_cast h1
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h2
  have hz1 : ‖z‖ = 1 := by
    have h1 := congrArg norm hz
    rw [norm_pow, hdet] at h1
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hN.ne').mp h1
  have hz0 : z ≠ 0 := by intro h; rw [h, norm_zero] at hz1; exact zero_ne_one hz1
  have hzz : z⁻¹ * star z⁻¹ = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_inv, hz1]; simp
  let V : Matrix (Fin N) (Fin N) ℂ := z⁻¹ • U
  have hV : V ∈ specialUnitaryGroup (Fin N) ℂ := by
    rw [mem_specialUnitaryGroup_iff]
    constructor
    · rw [mem_unitaryGroup_iff]
      simp only [V, star_smul, smul_mul_smul_comm, hzz, mem_unitaryGroup_iff.mp hU, one_smul]
    · simp only [V, det_smul, Fintype.card_fin, ← hz, ← mul_pow, inv_mul_cancel₀ hz0, one_pow]
  have h1 := hX ⟨V, hV⟩
  have h2 : tensorPow (k := k) U = z ^ k • tensorPow (k := k) V := by
    ext x y
    simp only [tensorPow_apply, Matrix.smul_apply, V, smul_eq_mul, prod_mul_distrib, prod_const,
      card_univ, Fintype.card_fin]
    rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hz0, one_pow, one_mul]
  rw [h2]
  exact h1.smul_right _

section Moments

/-- The label with `q` more full columns. -/
theorem exists_shift {r : ℕ} (q : ℕ) (l : IrrepLabel (Equiv.Perm (Fin r)))
    (hl : HasRows N l) : ∃ l' : IrrepLabel (Equiv.Perm (Fin (r + q * N))), HasRows N l' ∧
      part N l' = fun i ↦ part N l i + q := by
  refine exists_part_eq (fun i j hij ↦ Nat.add_le_add_right (antitone_part l hij) q) ?_
  rw [sum_add_distrib, sum_part hl]
  simp [mul_comm]

/-- The moments of the trace over a compact group with the full commutant, if
`(det D(g))^q = 1`. -/
theorem integral_trace_pow_of {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    [ContinuousMul G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsProbabilityMeasure μ]
    [μ.IsMulLeftInvariant] {D : G →* Matrix (Fin N) (Fin N) ℂ} (hD : Continuous D)
    (hU : ∀ g, D g ∈ unitaryGroup (Fin N) ℂ) (hC : HasFullCommutant D) (r q : ℕ)
    (hdet : ∀ g, (D g).det ^ q = 1) :
    ∫ g, (D g).trace ^ (r + q * N) * star ((D g).trace ^ r) ∂μ = (coeffQ N r q : ℂ) := by
  classical
  have hcont {k : ℕ} (l : IrrepLabel (Equiv.Perm (Fin k))) :
      Continuous fun g : G ↦ unitaryChar l (D g) :=
    (continuous_const.matrix_mul (continuous_tensorPow hD)).matrix_trace
  have : Nonempty (IrrepLabel (Equiv.Perm (Fin (r + q * N)))) := by
    obtain ⟨l, -⟩ := exists_part_eq (q := 1) (k := r + q * N) (p := fun _ ↦ r + q * N)
      (fun _ _ _ ↦ le_rfl) (by simp)
    exact ⟨l⟩
  -- the shifted label
  choose! sh hsh1 hsh2 using exists_shift (N := N) (r := r) q
  have hchar (l : IrrepLabel (Equiv.Perm (Fin r))) (hl : HasRows N l) (g : G) :
      unitaryChar l (D g) = unitaryChar (sh l) (D g) := by
    rw [unitaryChar_shift hl (hsh1 l hl) (hsh2 l hl) (hU g), hdet g, one_mul]
  have h1 (g : G) : (D g).trace ^ (r + q * N) * star ((D g).trace ^ r) =
      ∑ κ : IrrepLabel (Equiv.Perm (Fin (r + q * N))), ∑ l : IrrepLabel (Equiv.Perm (Fin r)),
        ((κ.dim : ℂ) * l.dim) * (unitaryChar κ (D g) * star (unitaryChar l (D g))) := by
    rw [trace_pow_eq_sum, trace_pow_eq_sum r, star_sum, sum_mul_sum]
    refine sum_congr rfl fun κ _ ↦ sum_congr rfl fun l _ ↦ ?_
    rw [star_mul', star_natCast]
    ring
  have hint (κ : IrrepLabel (Equiv.Perm (Fin (r + q * N)))) (l : IrrepLabel (Equiv.Perm (Fin r))) :
      Integrable (fun g : G ↦ ((κ.dim : ℂ) * l.dim) *
        (unitaryChar κ (D g) * star (unitaryChar l (D g)))) μ :=
    integrable_of_continuous' μ (continuous_const.mul ((hcont κ).mul (hcont l).star))
  simp only [h1]
  rw [integral_finsetSum _ fun κ _ ↦ integrable_finsetSum _ fun l _ ↦ hint κ l]
  simp only [integral_finsetSum _ fun l _ ↦ hint _ l, integral_const_mul]
  rw [sum_comm]
  -- the inner sum
  have h2 (l : IrrepLabel (Equiv.Perm (Fin r))) :
      ∑ κ : IrrepLabel (Equiv.Perm (Fin (r + q * N))), ((κ.dim : ℂ) * l.dim) *
        ∫ g : G, unitaryChar κ (D g) * star (unitaryChar l (D g)) ∂μ =
      if HasRows N l then ((sh l).dim : ℂ) * l.dim else 0 := by
    split_ifs with hl
    · simp only [hchar l hl]
      rw [sum_eq_single (sh l)]
      · rw [integral_unitaryChar_mul_star μ hD hU hC (hsh1 l hl)]
        simp
      · intro κ _ hκ
        by_cases hκr : HasRows N κ
        · rw [integral_unitaryChar_mul_star μ hD hU hC hκr,
            ite_eq_right hκ, mul_zero]
        · simp [unitaryChar_of_not_hasRows hκr]
      · simp
    · simp [unitaryChar_of_not_hasRows hl]
  simp only [h2]
  rw [← sum_filter]
  -- labels against partitions
  have h3 : (coeffQ N r q : ℂ) = ∑ l ∈ univ.filter fun l : IrrepLabel (Equiv.Perm (Fin r)) ↦
      HasRows N l, ((sh l).dim : ℂ) * l.dim := by
    have h4 : coeffQ N r q = ∑ l ∈ univ.filter fun l : IrrepLabel (Equiv.Perm (Fin r)) ↦
        HasRows N l, ((sh l).dim : ℝ) * l.dim := by
      rw [coeffQ]
      symm
      refine sum_bij (fun l _ ↦ part N l) ?_ ?_ ?_ ?_
      · intro l hl
        have hl' := (mem_filter.mp hl).2
        simp only [mem_filter, mem_piAntidiag, mem_univ, implies_true, and_true]
        exact ⟨sum_part hl', antitone_part l⟩
      · intro l hl l' hl' h
        have a1 := (mem_filter.mp hl).2
        have a2 := (mem_filter.mp hl').2
        refine labelPart_injective (funext fun a ↦ ?_)
        by_cases ha : a < N
        · exact congrFun h ⟨a, ha⟩
        · rw [a1 a (not_lt.mp ha), a2 a (not_lt.mp ha)]
      · intro lam hlam
        simp only [mem_filter, mem_piAntidiag, mem_univ, implies_true, and_true] at hlam
        obtain ⟨l, hl, e⟩ := exists_part_eq hlam.2 hlam.1
        exact ⟨l, mem_filter.mpr ⟨mem_univ _, hl⟩, e⟩
      · intro l hl
        have hl' := (mem_filter.mp hl).2
        rw [dim_eq_dimSym hl', dim_eq_dimSym (hsh1 l hl'), hsh2 l hl', mul_comm]
    rw [h4]; push_cast; rfl
  exact h3.symm

section SU

variable [MeasurableSpace (SUN N)] [BorelSpace (SUN N)] (μ : Measure (SUN N))
  [μ.IsMulLeftInvariant]

/-- **The moments of the trace over `SU(N)`**, equation `Q_def_app` of arXiv:2008.00773:
`∫ (Tr U)^{r + q N} conj (Tr U)^r dU = Q_N(r, q)`. -/
theorem integral_trace_pow [IsProbabilityMeasure μ] (hN : 0 < N) (r q : ℕ) :
    ∫ g : SUN N, (incl N g).trace ^ (r + q * N) * star ((incl N g).trace ^ r) ∂μ =
      (coeffQ N r q : ℂ) :=
  integral_trace_pow_of μ continuous_incl incl_mem (hasFullCommutant_incl hN) r q
    fun g ↦ by rw [det_incl, one_pow]

/-- The moments with `a ≢ b` modulo `N` of two functions of opposite charge under the center of
`SU(N)` vanish. -/
theorem integral_pow_mul_pow_eq_zero (hN : 0 < N) {f k : SUN N → ℂ}
    (hf : ∀ (c g : SUN N) (ζ : ℂ), incl N c = ζ • 1 → f (c * g) = ζ * f g)
    (hk : ∀ (c g : SUN N) (ζ : ℂ), incl N c = ζ • 1 → k (c * g) = star ζ * k g)
    {a b : ℕ} (hab : ¬ a ≡ b [MOD N]) : ∫ g : SUN N, f g ^ a * k g ^ b ∂μ = 0 := by
  have hprim := Complex.isPrimitiveRoot_exp N hN.ne'
  set ζ := Complex.exp (2 * Real.pi * Complex.I / N) with hζ
  have hζN : ζ ^ N = 1 := hprim.pow_eq_one
  have hζ1 : ‖ζ‖ = 1 := by
    have h1 := congrArg norm hζN
    rw [norm_pow, norm_one] at h1
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hN.ne').mp h1
  have hζζ : ζ * star ζ = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hζ1]; simp
  have hc : ζ • (1 : Matrix (Fin N) (Fin N) ℂ) ∈ specialUnitaryGroup (Fin N) ℂ := by
    rw [mem_specialUnitaryGroup_iff]
    constructor
    · rw [mem_unitaryGroup_iff]
      simp only [star_smul, star_one, smul_mul_smul_comm, hζζ, mul_one, one_smul]
    · simp [hζN]
  let c : SUN N := ⟨ζ • 1, hc⟩
  set I := ∫ g : SUN N, f g ^ a * k g ^ b ∂μ with hI
  have h1 : I = ζ ^ a * star ζ ^ b * I := by
    have h2 := integral_mul_left_eq_self (μ := μ)
      (fun g : SUN N ↦ f g ^ a * k g ^ b) c
    calc I = _ := h2.symm
      _ = ζ ^ a * star ζ ^ b * I := by
        rw [hI, ← integral_const_mul]
        congr 1
        funext g
        rw [hf c g ζ rfl, hk c g ζ rfl, mul_pow, mul_pow]
        ring
  have hne : ζ ^ a * star ζ ^ b ≠ 1 := by
    intro h2
    have h3 : ζ ^ a = ζ ^ b := by
      have h4 : star ζ ^ b * ζ ^ b = 1 := by rw [← mul_pow, mul_comm, hζζ, one_pow]
      calc ζ ^ a = ζ ^ a * (star ζ ^ b * ζ ^ b) := by rw [h4, mul_one]
        _ = ζ ^ b := by rw [← mul_assoc, h2, one_mul]
    have hζ0 : ζ ≠ 0 := by intro h; rw [h, norm_zero] at hζ1; exact zero_ne_one hζ1
    have h5 : ζ ^ ((b : ℤ) - a) = 1 := by
      rw [zpow_sub₀ hζ0, zpow_natCast, zpow_natCast, ← h3, div_self (pow_ne_zero a hζ0)]
    exact hab (Nat.modEq_iff_dvd.mpr ((hprim.zpow_eq_one_iff_dvd _).mp h5))
  have h5 : (ζ ^ a * star ζ ^ b - 1) * I = 0 := by linear_combination -h1
  exact (mul_eq_zero.mp h5).resolve_left (sub_ne_zero.mpr hne)

/-- The moments with `a ≢ b` modulo `N` vanish: the center of `SU(N)`. -/
theorem integral_trace_pow_eq_zero (hN : 0 < N) {a b : ℕ} (hab : ¬ a ≡ b [MOD N]) :
    ∫ g : SUN N, (incl N g).trace ^ a * star ((incl N g).trace ^ b) ∂μ = 0 := by
  have htr (c g : SUN N) (ζ : ℂ) (h : incl N c = ζ • 1) :
      (incl N (c * g)).trace = ζ * (incl N g).trace := by
    rw [map_mul, h, smul_mul_assoc, Matrix.one_mul, trace_smul, smul_eq_mul]
  simp only [star_pow]
  exact integral_pow_mul_pow_eq_zero μ hN htr
    (k := fun g ↦ star (incl N g).trace) (fun c g ζ h ↦ by rw [htr c g ζ h, star_mul']) hab

end SU

end Moments

end LGT.OneLink
