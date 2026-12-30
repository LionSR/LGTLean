/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.BandMatching
import LGTLean.Reduction.ParityMatrix

/-!
# Matching the energies of an exchanged pair of subspaces

Let a symmetry act on an orthonormal family by exchanging two states
over each point, up to a common phase. For each of the two parities,
compare the Hamiltonian on that part of the span with a Hermitian
matrix. A bound on the absolute row sums of the difference bounds the
errors of all the energies within that parity, including multiplicity.
-/

open Matrix ManyBody
open scoped InnerProductSpace lp

noncomputable section

namespace LGT.YangMills

variable {X P : Type*} [Fintype P] [DecidableEq P]

/-- The combination `(Φ_{p, +} ± Φ_{p, -}) / √2`. -/
def parityState (Φ : P × Bool → ℓ²(X, ℂ)) (r : Bool) (p : P) : ℓ²(X, ℂ) :=
  ((Real.sqrt 2)⁻¹ : ℂ) • (Φ (p, false) + (bandSign r : ℂ) • Φ (p, true))

omit [Fintype P] [DecidableEq P] in
theorem apply_parityState {C : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} {z : ℂ} {Φ : P × Bool → ℓ²(X, ℂ)}
    (hC : ∀ p s, C (Φ (p, s)) = z • Φ (p, !s)) (r : Bool) (p : P) :
    C (parityState Φ r p) = ((bandSign r : ℂ) * z) • parityState Φ r p := by
  have h1 : (bandSign r : ℂ) * bandSign r = 1 := by exact_mod_cast bandSign_mul_self r
  rw [parityState, map_smul, map_add, map_smul, hC, hC, Bool.not_false, Bool.not_true]
  match_scalars
  · linear_combination -((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * z * h1
  · ring

omit [Fintype P] [DecidableEq P] in
theorem orthonormal_parityState {Φ : P × Bool → ℓ²(X, ℂ)} (hΦ : Orthonormal ℂ Φ) (r : Bool) :
    Orthonormal ℂ (parityState Φ r) := by
  classical
  refine orthonormal_iff_ite.2 fun p q ↦ ?_
  have h1 : (bandSign r : ℂ) * bandSign r = 1 := by exact_mod_cast bandSign_mul_self r
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 1 / 2 := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt zero_le_two]
    norm_num
  have h3 := orthonormal_iff_ite.1 hΦ
  simp only [parityState, inner_smul_left, inner_smul_right, inner_add_left, inner_add_right, h3,
    Prod.mk.injEq, map_inv₀, Complex.conj_ofReal, and_true, and_false, ite_false,
    Bool.false_eq_true, reduceCtorEq]
  split_ifs
  · linear_combination h2 * 2 + ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * h1
  · ring

omit [Fintype P] [DecidableEq P] in
/-- The two parts together span the band. -/
theorem mem_span_parityState (Φ : P × Bool → ℓ²(X, ℂ)) (i : P × Bool) :
    Φ i ∈ Submodule.span ℂ (Set.range fun j : P × Bool ↦ parityState Φ j.2 j.1) := by
  obtain ⟨p, s⟩ := i
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 zero_lt_two).ne'
  have h3 : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 1 := mul_inv_cancel₀ h2
  have h4 : Φ (p, s) = (((Real.sqrt 2 : ℝ) : ℂ) / 2) • (parityState Φ false p +
      (bandSign s : ℂ) • parityState Φ true p) := by
    simp only [parityState, bandSign]
    cases s
    · simp only [Bool.false_eq_true, ite_false, ite_true, Complex.ofReal_one, Complex.ofReal_neg]
      match_scalars <;> first | linear_combination h3 | linear_combination -h3 | ring
    · simp only [Bool.false_eq_true, ite_false, ite_true, Complex.ofReal_one, Complex.ofReal_neg]
      match_scalars <;> first | linear_combination h3 | linear_combination -h3 | ring
  rw [h4]
  exact Submodule.smul_mem _ _ (Submodule.add_mem _ (Submodule.subset_span ⟨(p, false), rfl⟩)
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨(p, true), rfl⟩)))

omit [DecidableEq P] in
/-- **The Hamiltonian on one of the two parts.** -/
theorem energy_parityState {d : X → ℝ} {B : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} {Φ : P × Bool → ℓ²(X, ℂ)}
    {t : Matrix (P × Bool) (P × Bool) ℂ}
    (hHΦ : ∀ j x, (d x : ℂ) * Φ j x + B (Φ j) x = ∑ i, t i j * Φ i x)
    (hflip : ∀ p s q s', t (p, !s) (q, !s') = t (p, s) (q, s')) (r : Bool) (q : P) (x : X) :
    (d x : ℂ) * parityState Φ r q x + B (parityState Φ r q) x =
      ∑ p, parityMatrix t r p q * parityState Φ r p x := by
  have h1 : (bandSign r : ℂ) * bandSign r = 1 := by exact_mod_cast bandSign_mul_self r
  have h2 : ∀ p, parityState Φ r p x = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
      (Φ (p, false) x + bandSign r * Φ (p, true) x) := fun p ↦ rfl
  have h3 : B (parityState Φ r q) x = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
      (B (Φ (q, false)) x + bandSign r * B (Φ (q, true)) x) := by
    rw [parityState, map_smul, map_add, map_smul]
    rfl
  have h4 := hHΦ (q, false) x
  have h5 := hHΦ (q, true) x
  rw [h2, h3]
  have h6 : (d x : ℂ) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
      (Φ (q, false) x + bandSign r * Φ (q, true) x)) + ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
        (B (Φ (q, false)) x + bandSign r * B (Φ (q, true)) x) = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
          (∑ i, t i (q, false) * Φ i x + bandSign r * ∑ i, t i (q, true) * Φ i x) := by
    rw [← h4, ← h5]
    ring
  rw [h6, Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.mul_sum, ← Finset.sum_add_distrib,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [h2, Fintype.sum_bool, Fintype.sum_bool, parityMatrix, Matrix.of_apply]
  have h7 : t (p, true) (q, false) = t (p, false) (q, true) := hflip p false q true
  have h8 : t (p, true) (q, true) = t (p, false) (q, false) := hflip p false q false
  rw [h7, h8]
  linear_combination -((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * t (p, false) (q, true) * Φ (p, true) x * h1

/-- **Matching within each symmetry sector.** The two comparison matrices
may have overlapping spectra. The enumeration of the predicted levels
is specified by the characteristic polynomial in each sector. -/
theorem exists_matching_parity_states {d : X → ℝ} {B C : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)}
    {Φ : P × Bool → ℓ²(X, ℂ)} (hΦ : Orthonormal ℂ Φ) {t : Matrix (P × Bool) (P × Bool) ℂ}
    (hHΦ : ∀ j x, (d x : ℂ) * Φ j x + B (Φ j) x = ∑ i, t i j * Φ i x) (ht : t.IsHermitian)
    (hflip : ∀ p s q s', t (p, !s) (q, !s') = t (p, s) (q, s'))
    (hCi : ∀ u v, ⟪C u, C v⟫_ℂ = ⟪u, v⟫_ℂ) {z : ℂ} (hz : ‖z‖ = 1)
    (hC : ∀ p s, C (Φ (p, s)) = z • Φ (p, !s))
    {A : Bool → Matrix P P ℂ} (hA : ∀ r, (A r).IsHermitian)
    {e : P × Bool → ℝ} (hχ : ∀ r, (A r).charpoly =
      ∏ p, (Polynomial.X - Polynomial.C (e (p, r) : ℂ)))
    {b η : ℝ} (hη : 0 ≤ η)
    (hrow : ∀ r p, ∑ q, ‖(parityMatrix t r - (b : ℂ) • 1 - A r) p q‖ ≤ η) :
    ∃ (Ψ : P × Bool → ℓ²(X, ℂ)) (E : P × Bool → ℝ), Orthonormal ℂ Ψ ∧
      Submodule.span ℂ (Set.range Ψ) = Submodule.span ℂ (Set.range Φ) ∧
      (∀ i x, (d x : ℂ) * Ψ i x + B (Ψ i) x = E i * Ψ i x) ∧
      (∀ p r, C (Ψ (p, r)) = ((bandSign r : ℂ) * z) • Ψ (p, r)) ∧ ∀ i, |E i - b - e i| ≤ η := by
  have key : ∀ r : Bool, ∃ (Ψ : P → ℓ²(X, ℂ)) (τ : P → ℝ), Orthonormal ℂ Ψ ∧
      Submodule.span ℂ (Set.range Ψ) = Submodule.span ℂ (Set.range (parityState Φ r)) ∧
      (∀ i x, (d x : ℂ) * Ψ i x + B (Ψ i) x = τ i * Ψ i x) ∧
        ∀ p, |τ p - b - e (p, r)| ≤ η := fun r ↦ by
    exact exists_matching_eigenstates (orthonormal_parityState hΦ r)
      (energy_parityState hHΦ hflip r) (isHermitian_parityMatrix ht hflip r)
      (hA r) (lam := fun p ↦ e (p, r)) (hχ r) hη (hrow r)
  choose Ψ τ h1 h2 h3 h4 using key
  have h5 : ∀ r, ∀ u ∈ Submodule.span ℂ (Set.range (parityState Φ r)),
      C u = ((bandSign r : ℂ) * z) • u := fun r u hu ↦ by
    induction hu using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨p, rfl⟩ := hu
      exact apply_parityState hC r p
    | zero => rw [map_zero, smul_zero]
    | add u v _ _ h h' => rw [map_add, h, h', smul_add]
    | smul k u _ h => rw [map_smul, h, smul_comm]
  have h6 : ∀ r p, C (Ψ r p) = ((bandSign r : ℂ) * z) • Ψ r p := fun r p ↦
    h5 r _ (h2 r ▸ Submodule.subset_span ⟨p, rfl⟩)
  refine ⟨fun i ↦ Ψ i.2 i.1, fun i ↦ τ i.2 i.1, orthonormal_iff_ite.2 ?_, le_antisymm ?_ ?_,
    fun i ↦ h3 i.2 i.1, fun p r ↦ h6 r p, fun i ↦ h4 i.2 i.1⟩
  · rintro ⟨p, r⟩ ⟨q, s⟩
    by_cases hrs : r = s
    · subst hrs
      simpa using orthonormal_iff_ite.1 (h1 r) p q
    · rw [ite_eq_right fun h ↦ hrs (congrArg Prod.snd h)]
      have h7 := hCi (Ψ r p) (Ψ s q)
      have h8 : (bandSign r : ℂ) * bandSign s = -1 := by
        cases r <;> cases s <;> simp [bandSign] at hrs ⊢
      have h9 : starRingEnd ℂ z * z = 1 := by rw [Complex.conj_mul', hz]; norm_num
      rw [h6, h6, inner_smul_left, inner_smul_right, map_mul, Complex.conj_ofReal] at h7
      have h10 : ⟪Ψ r p, Ψ s q⟫_ℂ = -⟪Ψ r p, Ψ s q⟫_ℂ := by
        linear_combination -h7 + starRingEnd ℂ z * z * ⟪Ψ r p, Ψ s q⟫_ℂ * h8 -
          ⟪Ψ r p, Ψ s q⟫_ℂ * h9
      exact self_eq_neg.1 h10
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨⟨p, r⟩, rfl⟩
    have h7 : Ψ r p ∈ Submodule.span ℂ (Set.range (parityState Φ r)) :=
      h2 r ▸ Submodule.subset_span ⟨p, rfl⟩
    refine Submodule.span_le.2 ?_ h7
    rintro _ ⟨q, rfl⟩
    exact Submodule.smul_mem _ _ (Submodule.add_mem _ (Submodule.subset_span ⟨_, rfl⟩)
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)))
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨i, rfl⟩
    refine Submodule.span_le.2 ?_ (mem_span_parityState Φ i)
    rintro _ ⟨⟨p, r⟩, rfl⟩
    have h7 : parityState Φ r p ∈ Submodule.span ℂ (Set.range (Ψ r)) :=
      (h2 r).symm ▸ Submodule.subset_span ⟨p, rfl⟩
    refine Submodule.span_mono ?_ h7
    rintro _ ⟨q, rfl⟩
    exact ⟨(q, r), rfl⟩

/-- **A band of pairs of states that a symmetry exchanges.** Let `H = d + B` have the matrix `t` in
the orthonormal states `Φ_{p, ±}`, and let the symmetry `C` exchange `Φ_{p, +}` and `Φ_{p, -}` up to
a phase `z`. If the matrices of `H` on the two parts `C = ± z` are close to the numbers `e_{p, ±}`,
then `H` has orthonormal eigenvectors with these parities and with energies close to `e_{p, ±}`,
and they have the same span as the `Φ`. The column bound in this diagonal version is
redundant by Hermiticity and is retained for compatibility. -/
theorem exists_parity_eigenstates {d : X → ℝ} {B C : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)}
    {Φ : P × Bool → ℓ²(X, ℂ)} (hΦ : Orthonormal ℂ Φ) {t : Matrix (P × Bool) (P × Bool) ℂ}
    (hHΦ : ∀ j x, (d x : ℂ) * Φ j x + B (Φ j) x = ∑ i, t i j * Φ i x) (ht : t.IsHermitian)
    (hflip : ∀ p s q s', t (p, !s) (q, !s') = t (p, s) (q, s'))
    (hCi : ∀ u v, ⟪C u, C v⟫_ℂ = ⟪u, v⟫_ℂ) {z : ℂ} (hz : ‖z‖ = 1)
    (hC : ∀ p s, C (Φ (p, s)) = z • Φ (p, !s)) {e : P × Bool → ℝ} {η : ℝ} (hη : 0 ≤ η)
    (hrow : ∀ r p, ∑ q, ‖(parityMatrix t r - Matrix.diagonal fun p ↦ (e (p, r) : ℂ)) p q‖ ≤ η)
    (_hcol : ∀ r q, ∑ p, ‖(parityMatrix t r - Matrix.diagonal fun p ↦ (e (p, r) : ℂ)) p q‖ ≤ η) :
    ∃ (Ψ : P × Bool → ℓ²(X, ℂ)) (E : P × Bool → ℝ), Orthonormal ℂ Ψ ∧
      Submodule.span ℂ (Set.range Ψ) = Submodule.span ℂ (Set.range Φ) ∧
      (∀ i x, (d x : ℂ) * Ψ i x + B (Ψ i) x = E i * Ψ i x) ∧
      (∀ p r, C (Ψ (p, r)) = ((bandSign r : ℂ) * z) • Ψ (p, r)) ∧ ∀ i, |E i - e i| ≤ η := by
  let A (r : Bool) := Matrix.diagonal fun p ↦ (e (p, r) : ℂ)
  have hA (r : Bool) : (A r).IsHermitian :=
    Matrix.isHermitian_diagonal_of_self_adjoint _ (funext fun p ↦ Complex.conj_ofReal _)
  have hr (r : Bool) (p : P) : ∑ q, ‖(parityMatrix t r - ((0 : ℝ) : ℂ) • 1 - A r) p q‖ ≤ η := by
    simpa only [Complex.ofReal_zero, zero_smul, sub_zero, A] using hrow r p
  simpa only [sub_zero] using exists_matching_parity_states hΦ hHΦ ht hflip hCi hz hC
    hA (e := e) (fun _ ↦ Matrix.charpoly_diagonal _) hη hr

/-- Compression to either parity preserves a bound on the absolute
row sums of the error. This uses all orientations of the column index. -/
theorem sum_norm_parityMatrix_sub_le {t A : Matrix (P × Bool) (P × Bool) ℂ} {b η : ℝ}
    (h : ∀ i, ∑ j, ‖t i j - (if i = j then (b : ℂ) else 0) - A i j‖ ≤ η)
    (r : Bool) (p : P) :
    ∑ q, ‖(parityMatrix t r - (b : ℂ) • 1 - parityMatrix A r) p q‖ ≤ η := by
  refine le_trans ?_ (h (p, false))
  rw [Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun q _ ↦ ?_
  let f := fun j ↦ t (p, false) j -
    (if (p, false) = j then (b : ℂ) else 0) - A (p, false) j
  have he : (parityMatrix t r - (b : ℂ) • 1 - parityMatrix A r) p q =
      (bandSign r : ℂ) * f (q, true) + f (q, false) := by
    simp [parityMatrix, Matrix.one_apply, f]
    ring
  rw [he, Fintype.sum_bool]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, show ‖(bandSign r : ℂ)‖ = 1 by cases r <;> simp [bandSign], one_mul]

end LGT.YangMills
