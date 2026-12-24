/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.GroundStateBox
import LGTLean.States.GroundStateMPS.LocalConstraint
import LGTLean.States.GroundStateMPS.OnsiteBond
import QICLean.ManyBody.Hamiltonian.KroneckerSum

/-!
# Matrix product states for ground states with infinitely many local levels

Let `H = d + T` on `ℓ²(X)` have a normalized ground state `Ω` with gap `Δ`, where `d` is an
unbounded diagonal term and `T` is bounded and self-adjoint, `‖T‖ ≤ τ`. Let the weight of `Ω`
outside a finite box of configurations be at most `η²`, and let the Hamiltonian truncated to the box
be a sum of on-site terms and of terms `b_l`, `‖b_l‖ ≤ J`, on the bonds of an open chain of `L + 1`
sites with local dimension `q`. Let `Ω` be supported in a set `A` of configurations whose indicator
is a matrix product state of bond dimension `F` on the box. If `8 η (1 + 2 τ/Δ) ≤ ε ≤ 1`, there is a
function `Ψ` on `X`, `‖Ψ‖ = 1`, that vanishes outside the box and outside `A`, is a matrix product
state on the chain of bond dimension

`F ⌊exp(C(q) (1 + 2J/Δ) + 64 √((1 + 2J/Δ) B(q)) log(8 (L + 1) c / ε))⌋`

and satisfies `‖Ψ - Ω‖ ≤ ε` (`LGT.GroundStateMPS.exists_isOpenMPS_of_box`). In a lattice gauge
theory `A` is the set of configurations that satisfy Gauss' law, `d` contains the electric energy
and `T` is the hopping.

The configurations of the chain are identified with the box times a register `R` with one digit at
some site: in an open chain with a link variable to the right of every site, the last site has no
link, and its digit is not used. The truncated Hamiltonian acts as the identity on the register;
the energy `Δ` for a register that is not in its reference state makes the ground state unique
again.

## Main results

* `LGT.GroundStateMPS.exists_isOpenMPS_of_box` — **matrix product states for the ground state of a
  Hamiltonian that is local on a finite box**.
-/

open Matrix ManyBody
open scoped Matrix.Norms.L2Operator lp Kronecker InnerProductSpace

noncomputable section

namespace LGT

namespace GroundStateMPS

open FluxTail TNLean.MPS.AreaLaw

variable {X I R : Type*} [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]

/-! ### The register of the last site -/

/-- The energy `Δ` of the register outside its reference state. -/
def registerPenalty (r₀ : R) (Δ : ℝ) : Matrix R R ℂ :=
  diagonal fun r ↦ ((if r = r₀ then 0 else Δ : ℝ) : ℂ)

omit [Fintype R] in
theorem isHermitian_registerPenalty (r₀ : R) (Δ : ℝ) : (registerPenalty r₀ Δ).IsHermitian :=
  isHermitian_diagonal_of_self_adjoint _ (funext fun _ ↦ Complex.conj_ofReal _)

theorem isGapped_registerPenalty (r₀ : R) (Δ : ℝ) : IsGapped (registerPenalty r₀ Δ) 0 Δ := by
  refine (isGapped_diagonal_iff _).2 ⟨⟨r₀, by simp⟩, fun r ↦ ?_⟩
  by_cases h : r = r₀ <;> simp [h]

theorem groundSpace_registerPenalty (r₀ : R) {Δ : ℝ} (hΔ : Δ ≠ 0) :
    groundSpace (registerPenalty r₀ Δ) 0 =
      Submodule.span ℂ {EuclideanSpace.single r₀ (1 : ℂ)} := by
  ext ψ
  rw [registerPenalty, mem_groundSpace_diagonal_iff, Submodule.mem_span_singleton]
  constructor
  · intro h
    refine ⟨ψ r₀, ?_⟩
    ext r
    by_cases hr : r = r₀
    · subst hr
      simp
    · have h1 := h r (by simpa [hr] using hΔ)
      simp [hr, h1]
  · rintro ⟨a, rfl⟩ r hr
    have h1 : r ≠ r₀ := fun h ↦ hr (by simp [h])
    simp [h1]

/-! ### The theorem -/

variable {L q F : ℕ} {e : I ↪ X} {d : X → ℝ} {T : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)}

/-- **Matrix product states for the ground state of a Hamiltonian that is local on a finite box.**
Let `Ω` be a normalized ground state of `H = d + T` on `ℓ²(X)` with energy `E₀` and gap `Δ > 0`,
`d` a diagonal term and `T` bounded and self-adjoint with `‖T‖ ≤ τ`. Assume the following.

* The weight of `Ω` outside the box, the range of `e : I ↪ X`, is at most `η²`, and
  `8 η (1 + 2 τ/Δ) ≤ ε ≤ 1`.
* `code` identifies the configurations of an open chain of `L + 1` sites with local dimension `q`
  with the box times a register `R`; the register is a function of the digit at the site `v₀`, and
  setting it to `r₀` is a map `reset` of the digits.
* On the chain, the truncated Hamiltonian is `Σ_v a_v + Σ_l b_l`, with Hermitian terms `a_v` on the
  sites, of arbitrary norm, and Hermitian terms `b_l`, `‖b_l‖ ≤ J`, on the bonds `{l, l + 1}`.
* `Ω` is supported in the set `A`, whose indicator is on the chain a matrix product state of bond
  dimension `F`.

Then there is `Ψ ∈ ℓ²(X)` with `‖Ψ‖ = 1` and `‖Ψ - Ω‖ ≤ ε` that vanishes outside the box and
outside `A` and is on the chain a matrix product state of bond dimension
`F · areaLawBondDim (L + 1) q (2J/Δ) (ε/4)`. The library's own statement. -/
theorem exists_isOpenMPS_of_box (hT : IsSelfAdjoint T) {τ : ℝ} (hτ : ‖T‖ ≤ τ) {Ω : ℓ²(X, ℂ)}
    {E₀ Δ : ℝ} (hΔ : 0 < Δ) (hΩ : IsGappedGroundState d T Ω E₀ Δ) {η ε : ℝ}
    (hη : ‖cut (Set.range e)ᶜ Ω‖ ≤ η) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hηε : 8 * η * (1 + 2 * τ / Δ) ≤ ε) (hq : 1 ≤ q)
    (code : (Fin (L + 1) → Fin q) ≃ I × R) (r₀ : R) {v₀ : Fin (L + 1)}
    (hv₀ : ∀ c c' : Fin (L + 1) → Fin q, c v₀ = c' v₀ → (code c).2 = (code c').2)
    {reset : Fin (L + 1) → Fin q → Fin q}
    (hreset : ∀ c, code.symm ((code c).1, r₀) = fun v ↦ reset v (c v))
    {a : Fin (L + 1) → Matrix (Fin (L + 1) → Fin q) (Fin (L + 1) → Fin q) ℂ}
    (ha : ∀ v, IsSupportedOn (X := fun _ ↦ Fin q) (a v) {v}) (haH : ∀ v, (a v).IsHermitian)
    {b : Fin L → Matrix (Fin (L + 1) → Fin q) (Fin (L + 1) → Fin q) ℂ}
    (hb : ∀ l, IsSupportedOn (X := fun _ ↦ Fin q) (b l) {l.castSucc, l.succ})
    (hbH : ∀ l, (b l).IsHermitian) {J : ℝ} (hJ : 0 < J) (hbJ : ∀ l, ‖b l‖ ≤ J)
    (hsum : ∑ v, a v + ∑ l, b l = (boxMatrix e d T ⊗ₖ (1 : Matrix R R ℂ)).submatrix code code)
    {A : Set X} [DecidablePred (· ∈ A)] (hΩA : ∀ x ∉ A, Ω x = 0)
    (hA : IsOpenMPS (L + 1) q F fun c ↦ if e (code c).1 ∈ A then 1 else 0) :
    ∃ Ψ : ℓ²(X, ℂ), ‖Ψ‖ = 1 ∧ (∀ x ∉ Set.range e, Ψ x = 0) ∧ (∀ x ∉ A, Ψ x = 0) ∧
      IsOpenMPS (L + 1) q (F * areaLawBondDim (L + 1) q (2 * J / Δ) (ε / 4))
        (fun c ↦ Ψ (e (code c).1)) ∧ ‖Ψ - Ω‖ ≤ ε := by
  have hη0 : 0 ≤ η := (norm_nonneg _).trans hη
  have hτ0 : 0 ≤ τ := (norm_nonneg _).trans hτ
  have hτη : 0 ≤ η * (2 * τ / Δ) := mul_nonneg hη0 (by positivity)
  -- the ground state on the box
  obtain ⟨E, Φ, -, hΦ, hgap, hspan, hdist⟩ :=
    exists_isGapped_boxMatrix (e := e) hT hτ hΔ hΩ hη (by nlinarith) (by
      have h1 : 16 * (η * τ) ≤ Δ := by
        have h2 : 8 * (η * (2 * τ / Δ)) ≤ 1 := by nlinarith
        rwa [show 8 * (η * (2 * τ / Δ)) = 16 * (η * τ) / Δ by ring, div_le_one hΔ] at h2
      nlinarith [mul_nonneg hη0 hτ0])
  -- the Hamiltonian on the chain
  set M : Matrix (I × R) (I × R) ℂ := boxMatrix e d T ⊗ₖ (1 : Matrix R R ℂ) +
    (1 : Matrix I I ℂ) ⊗ₖ registerPenalty r₀ Δ with hM
  have hgM : IsGapped M (E + 0) (Δ / 2) := by
    have h1 := hgap.kronecker_add (isHermitian_boxMatrix hT) (isHermitian_registerPenalty r₀ Δ)
      (isGapped_registerPenalty r₀ Δ) (Or.inr hΔ.le)
    rwa [min_eq_left (by linarith)] at h1
  have hsM := groundSpace_kronecker_add_eq_span (isHermitian_boxMatrix hT)
    (isHermitian_registerPenalty r₀ Δ) hgap (isGapped_registerPenalty r₀ Δ) (by linarith) hΔ.le
    hspan (groundSpace_registerPenalty r₀ hΔ.ne')
  rw [← hM] at hsM
  set Ω' : EuclideanSpace ℂ (Fin (L + 1) → Fin q) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ code.symm
      (WithLp.toLp 2 fun p : I × R ↦ Φ p.1 * EuclideanSpace.single r₀ (1 : ℂ) p.2) with hΩ'def
  have hΩ'a (c : Fin (L + 1) → Fin q) :
      Ω' c = Φ (code c).1 * if (code c).2 = r₀ then 1 else 0 := by
    rw [hΩ'def, LinearIsometryEquiv.piLpCongrLeft_apply]
    simp [Equiv.piCongrLeft'_apply]
  have hΩ'n : ‖Ω'‖ = 1 := by
    rw [hΩ'def, LinearIsometryEquiv.norm_map]
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 ?_
    have h1 : (1 : ℝ) ^ 2 = ∑ i, ‖Φ i‖ ^ 2 := by rw [← EuclideanSpace.norm_sq_eq, hΦ]
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, h1]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [apply_ite]
  have hgM' : IsGapped (M.submatrix code code) (E + 0) (Δ / 2) :=
    (isGapped_submatrix_iff code).2 hgM
  have hsM' : groundSpace (M.submatrix code code) (E + 0) = Submodule.span ℂ {Ω'} :=
    groundSpace_submatrix_eq_span code hsM
  -- the penalty is an on-site term
  set pen : Matrix (Fin (L + 1) → Fin q) (Fin (L + 1) → Fin q) ℂ :=
    diagonal fun c ↦ ((if (code c).2 = r₀ then 0 else Δ : ℝ) : ℂ) with hpen
  have hpenS : IsSupportedOn (X := fun _ ↦ Fin q) pen {v₀} :=
    diagonal_mem_supportedOperators (X := fun _ : Fin (L + 1) ↦ Fin q) (D := {v₀}) fun c c' h ↦ by
      rw [hv₀ c c' (h v₀ (Finset.mem_singleton_self _))]
  have hpenH : pen.IsHermitian :=
    isHermitian_diagonal_of_self_adjoint _ (funext fun _ ↦ Complex.conj_ofReal _)
  have hsub : M.submatrix code code =
      ∑ v, (a v + if v = v₀ then pen else 0) + ∑ l, b l := by
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ v₀, ite_eq_left (Finset.mem_univ _),
      add_right_comm, hsum, hM]
    ext c c'
    rw [submatrix_apply, Matrix.add_apply, Matrix.add_apply, submatrix_apply]
    congr 1
    rw [kronecker_apply, registerPenalty, hpen, one_apply, diagonal_apply, diagonal_apply]
    by_cases hcc : c = c'
    · subst hcc
      simp
    · have h1 : ¬((code c).1 = (code c').1 ∧ (code c).2 = (code c').2) := fun h ↦
        hcc (code.injective (Prod.ext h.1 h.2))
      by_cases h2 : (code c).1 = (code c').1
      · rw [ite_eq_right (fun h ↦ h1 ⟨h2, h⟩), mul_zero, ite_eq_right hcc]
      · rw [ite_eq_right h2, zero_mul, ite_eq_right hcc]
  -- the matrix product state on the chain
  rw [hsub] at hgM' hsM'
  obtain ⟨Φ', -, hΦ'M, hΦ'd⟩ := exists_isOpenMPS_of_onsite_add_bond hq hJ (half_pos hΔ)
    (fun v ↦ by
      by_cases hv : v = v₀
      · subst hv
        rw [ite_eq_left rfl]
        exact (supportedOperators (fun _ : Fin (L + 1) ↦ Fin q) {v}).add_mem (ha v) hpenS
      · simpa [hv] using ha v)
    (fun v ↦ (haH v).add (by split_ifs; exacts [hpenH, isHermitian_zero])) hb hbH hbJ hΩ'n
    hgM' hsM' (ε := ε / 4) (by positivity) (by linarith)
  rw [show J / (Δ / 2) = 2 * J / Δ by field_simp] at hΦ'M
  -- the state on the box, projected to `A`
  set Φ'' : EuclideanSpace ℂ I := WithLp.toLp 2 fun i ↦ Φ' (code.symm (i, r₀)) with hΦ''
  have hΦ''d : ‖Φ'' - Φ‖ ≤ ε / 4 := by
    refine le_trans ?_ hΦ'd
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      ← code.symm.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum
      (f := fun r ↦ ‖(Φ' - Ω') (code.symm (i, r))‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
      (Finset.mem_univ r₀))
    simp [hΦ'', hΩ'a]
  set Ψ₁ : ℓ²(X, ℂ) := cut A (boxIncl e Φ'') with hΨ₁
  have hcutΩ : cut A Ω = Ω := lp.ext <| funext fun x ↦ by
    by_cases hx : x ∈ A
    · exact cut_apply_of_mem hx _
    · rw [cut_apply_of_notMem hx, hΩA x hx]
  have hΨ₁d : ‖Ψ₁ - Ω‖ ≤ ε / 2 := by
    calc ‖Ψ₁ - Ω‖ = ‖cut A (boxIncl e Φ'' - Ω)‖ := by rw [map_sub, hcutΩ]
      _ ≤ ‖boxIncl e Φ'' - Ω‖ := norm_cut_apply_le _ _
      _ ≤ ‖boxIncl e Φ'' - boxIncl e Φ‖ + ‖boxIncl e Φ - Ω‖ := norm_sub_le_norm_sub_add_norm_sub ..
      _ ≤ ε / 4 + ε / 4 := by
        rw [← map_sub, LinearIsometry.norm_map, norm_sub_rev (boxIncl e Φ)]
        exact add_le_add hΦ''d (hdist.trans (by linarith))
      _ = ε / 2 := by ring
  have hΨ₁0 : Ψ₁ ≠ 0 := fun h ↦ by
    rw [h, zero_sub, norm_neg, hΩ.norm_eq_one] at hΨ₁d
    linarith
  have hval (x : X) : ((‖Ψ₁‖ : ℂ)⁻¹ • Ψ₁) x = (‖Ψ₁‖ : ℂ)⁻¹ * Ψ₁ x := rfl
  refine ⟨(‖Ψ₁‖ : ℂ)⁻¹ • Ψ₁, ?_, fun x hx ↦ ?_, fun x hx ↦ ?_, ?_, ?_⟩
  · rw [norm_smul, norm_inv, Complex.norm_real, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hΨ₁0)]
  · rw [hval]
    by_cases hxA : x ∈ A
    · rw [hΨ₁, cut_apply_of_mem hxA, boxIncl_apply_of_notMem e _ hx, mul_zero]
    · rw [hΨ₁, cut_apply_of_notMem hxA, mul_zero]
  · rw [hval, hΨ₁, cut_apply_of_notMem hx, mul_zero]
  · have h1 := ((hA.mul (hΦ'M.comp_site reset)).smul (‖Ψ₁‖ : ℂ)⁻¹)
    refine (iff_of_eq (congrArg _ (funext fun c ↦ ?_))).2 h1
    rw [hval, ← hreset c]
    congr 1
    by_cases hxA : e (code c).1 ∈ A
    · rw [hΨ₁, cut_apply_of_mem hxA, boxIncl_apply_self, ite_eq_left hxA, one_mul]
    · rw [hΨ₁, cut_apply_of_notMem hxA, ite_eq_right hxA, zero_mul]
  · exact (norm_inv_norm_smul_sub_le_two_mul hΩ.norm_eq_one hΨ₁0).trans (by linarith)

end GroundStateMPS

end LGT
