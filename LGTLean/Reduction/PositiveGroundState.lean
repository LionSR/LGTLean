/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.ConstrainedGap
import LGTLean.Reduction.GroundStateSector

/-!
# Unique ground states of Hamiltonians with negative hopping amplitudes

A Hermitian matrix whose elements outside the diagonal are nonpositive, after multiplication of the
basis vectors by phases, and connect all basis vectors has a unique ground state, and the ground
state vanishes on no basis vector (`LGT.FluxPotential.exists_isGapped_of_connected`). This is the
theorem of Perron and Frobenius; the proof is variational. If `v` is a ground state, so is `|v|`
with the opposite phases, whose energy is not larger. If `v_i = 0`, the eigenvalue equation at `i`
for `|v|` is a vanishing sum of nonpositive numbers, so that `v_j = 0` for all `j` connected to `i`,
and `v = 0`. Of two independent ground states some combination vanishes at a given basis vector.

For a Hamiltonian on `ℓ²(X)` with an unbounded diagonal term and hopping terms, the statement holds
in every finite set of configurations that the hopping terms preserve
(`LGT.FluxTail.HopData.exists_isGappedGroundStateOn`): such a sector has a ground state with a gap
in the sense of `LGT.FluxTail.HopData.IsGappedGroundStateOn`.

The statements mention no gauge theory; the file moves to QICLean.

## Main results

* `LGT.FluxPotential.exists_isGapped_of_connected` — unique ground states of matrices.
* `LGT.FluxTail.HopData.exists_isGappedGroundStateOn` — **unique ground states of finite sectors**.
-/

open Matrix ManyBody
open scoped ComplexConjugate InnerProductSpace ComplexOrder lp

noncomputable section

namespace LGT

namespace FluxPotential

/-! ### Matrices -/

section Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [Fintype n] [DecidableEq n] in
/-- A real function on a finite set takes its least value, and a next one. -/
private theorem exists_gap_eigenvalues [Finite n] [Nonempty n] (f : n → ℝ) :
    ∃ E Δ : ℝ, 0 < Δ ∧ (∃ k, f k = E) ∧ (∀ k, E ≤ f k) ∧ ∀ k, f k = E ∨ E + Δ ≤ f k := by
  obtain ⟨k₀, hk₀⟩ := Finite.exists_min f
  by_cases h : ∃ k, f k ≠ f k₀
  · obtain ⟨k, hk⟩ := h
    have : Nonempty {k // f k ≠ f k₀} := ⟨⟨k, hk⟩⟩
    obtain ⟨k₁, hk₁⟩ := Finite.exists_min fun k : {k // f k ≠ f k₀} ↦ f k
    refine ⟨f k₀, f k₁ - f k₀, sub_pos.2 (lt_of_le_of_ne (hk₀ _) k₁.2.symm), ⟨k₀, rfl⟩, hk₀,
      fun k ↦ ?_⟩
    by_cases hk : f k = f k₀
    · exact Or.inl hk
    · refine Or.inr ?_
      have := hk₁ ⟨k, hk⟩
      simp only at this
      linarith
  · push Not at h
    exact ⟨f k₀, 1, one_pos, ⟨k₀, rfl⟩, hk₀, fun k ↦ Or.inl (h k)⟩

/-- **The ground state of a Hermitian matrix with nonpositive elements outside the diagonal is
unique, and positive** (Perron–Frobenius), up to phases: let `φ_i M_{ij} φ_j^* = -|M_{ij}|`
for `i ≠ j` with numbers `φ_i` of modulus one, and let every nonempty set of indices that contains
with `i` all `j` with `M_{ij} ≠ 0` be the set of all indices. Then the ground state is unique, and
can be chosen with `φ_i Φ_i > 0` for all `i`; in particular it vanishes nowhere. -/
theorem exists_isGapped_of_connected [Nonempty n] {M : Matrix n n ℂ} (hM : M.IsHermitian)
    {φ : n → ℂ} (hφ : ∀ i, ‖φ i‖ = 1)
    (hneg : ∀ i j, i ≠ j → φ i * M i j * conj (φ j) = -(‖M i j‖ : ℂ))
    (hconn : ∀ Z : Set n, Z.Nonempty → (∀ i ∈ Z, ∀ j, M i j ≠ 0 → j ∈ Z) → Z = Set.univ) :
    ∃ (E Δ : ℝ) (Φ : EuclideanSpace ℂ n), 0 < Δ ∧ ‖Φ‖ = 1 ∧ IsGapped M E Δ ∧
      groundSpace M E = Submodule.span ℂ {Φ} ∧ ∀ i, 0 < φ i * Φ i := by
  obtain ⟨E, Δ, hΔ, ⟨k₀, hk₀⟩, hE, hgap⟩ := exists_gap_eigenvalues hM.eigenvalues
  have hpos := hM.posSemidef_sub_smul_one_of_le_eigenvalues hE
  have hφ' (i) : conj (φ i) * φ i = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hφ, one_pow, Complex.ofReal_one]
  have hsub (u : EuclideanSpace ℂ n) :
      toEuclideanLin (M - (E : ℂ) • 1) u = toEuclideanLin M u - (E : ℂ) • u := by
    rw [map_sub, map_smul, toLpLin_one, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.id_apply]
  have hform (u : EuclideanSpace ℂ n) :
      (⟪u, toEuclideanLin (M - (E : ℂ) • 1) u⟫_ℂ).re = form M u - E * ‖u‖ ^ 2 := by
    rw [hsub, inner_sub_right, inner_smul_right, Complex.sub_re, Complex.re_ofReal_mul,
      re_inner_toEuclideanLin, inner_self_eq_norm_sq_to_K]
    norm_num [← Complex.ofReal_pow]
  -- the ground space consists of the vectors of least energy
  have hground (u : EuclideanSpace ℂ n) (hu : form M u ≤ E * ‖u‖ ^ 2) : u ∈ groundSpace M E := by
    rw [mem_groundSpace_iff, ← sub_eq_zero, ← hsub]
    have hp := isPositive_toEuclideanLin_iff.2 hpos
    have h1 := hp.re_inner_nonneg_right u
    have h2 : (⟪u, toEuclideanLin (M - (E : ℂ) • 1) u⟫_ℂ).re = 0 :=
      le_antisymm (by rw [hform]; linarith) h1
    have h3 : ⟪u, toEuclideanLin (M - (E : ℂ) • 1) u⟫_ℂ = 0 :=
      Complex.ext h2 (hp.isSymmetric.im_inner_self_apply u)
    have h4 : star u.ofLp ⬝ᵥ (M - (E : ℂ) • 1) *ᵥ u.ofLp = 0 := by
      rw [← h3, PiLp.inner_apply, dotProduct]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    rw [toLpLin_apply, hpos.dotProduct_mulVec_zero_iff.1 h4]
    rfl
  -- the vector of the absolute values with the opposite phases is a ground state as well
  have habs (v : EuclideanSpace ℂ n) (hv : v ∈ groundSpace M E) :
      ‖(WithLp.toLp 2 fun i ↦ conj (φ i) * ‖v i‖ : EuclideanSpace ℂ n)‖ = ‖v‖ ∧
        (WithLp.toLp 2 fun i ↦ conj (φ i) * ‖v i‖ : EuclideanSpace ℂ n) ∈ groundSpace M E := by
    set w : EuclideanSpace ℂ n := WithLp.toLp 2 fun i ↦ conj (φ i) * ‖v i‖ with hw
    have hwn : ‖w‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change ‖conj (φ i) * (‖v i‖ : ℂ)‖ ^ 2 = _
      rw [norm_mul, RCLike.norm_conj, hφ, one_mul, Complex.norm_real, norm_norm]
    refine ⟨(sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hwn, hground w ?_⟩
    have h1 : form M v = E * ‖v‖ ^ 2 := by
      have h2 := hform v
      rw [hsub, mem_groundSpace_iff.1 hv, sub_self, inner_zero_right, Complex.zero_re] at h2
      linarith
    rw [hwn, ← h1, form, form, Complex.re_sum, Complex.re_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Complex.re_sum, Complex.re_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    change (conj (conj (φ i) * (‖v i‖ : ℂ)) * M i j * (conj (φ j) * (‖v j‖ : ℂ))).re ≤ _
    by_cases hij : i = j
    · subst hij
      refine le_of_eq (congrArg Complex.re ?_)
      have h2 : conj (v i) * v i = (‖v i‖ : ℂ) * ‖v i‖ := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, sq, Complex.ofReal_mul]
      calc _ = (conj (φ i) * φ i) * M i i * ((‖v i‖ : ℂ) * ‖v i‖) := by
            rw [map_mul, Complex.conj_conj, Complex.conj_ofReal]
            ring
        _ = conj (v i) * M i i * v i := by rw [hφ', ← h2]; ring
    · have h2 : conj (conj (φ i) * (‖v i‖ : ℂ)) * M i j * (conj (φ j) * (‖v j‖ : ℂ)) =
          ((-(‖v i‖ * ‖M i j‖ * ‖v j‖) : ℝ) : ℂ) := by
        calc _ = (φ i * M i j * conj (φ j)) * (‖v i‖ * ‖v j‖) := by
              rw [map_mul, Complex.conj_conj, Complex.conj_ofReal]
              ring
          _ = _ := by
              rw [hneg i j hij]
              push_cast
              ring
      rw [h2, Complex.ofReal_re]
      have h3 := (Complex.abs_re_le_norm (conj (v i) * M i j * v j))
      rw [norm_mul, norm_mul, RCLike.norm_conj] at h3
      exact (abs_le.1 h3).1
  -- a nonzero ground state vanishes nowhere
  have hne (v : EuclideanSpace ℂ n) (hv : v ∈ groundSpace M E) (i : n) (hi : v i = 0) : v = 0 := by
    obtain ⟨-, hw1⟩ := habs v hv
    set w : EuclideanSpace ℂ n := WithLp.toLp 2 fun i ↦ conj (φ i) * ‖v i‖ with hw
    have hZ : {i | v i = 0} = Set.univ := by
      refine hconn _ ⟨i, hi⟩ fun i hi j hij ↦ ?_
      have h1 := congrArg (fun u : EuclideanSpace ℂ n ↦ φ i * u i) (mem_groundSpace_iff.1 hw1)
      change φ i * (M *ᵥ w.ofLp) i = φ i * ((E : ℂ) * (conj (φ i) * ‖v i‖)) at h1
      rw [show v i = 0 from hi, norm_zero, Complex.ofReal_zero, mul_zero, mul_zero, mul_zero,
        mulVec, dotProduct, Finset.mul_sum] at h1
      have h2 (j) : φ i * (M i j * w j) = -((‖M i j‖ * ‖v j‖ : ℝ) : ℂ) := by
        change φ i * (M i j * (conj (φ j) * ‖v j‖)) = _
        by_cases hij : i = j
        · subst hij
          rw [show v i = 0 from hi]
          simp
        · rw [show φ i * (M i j * (conj (φ j) * ‖v j‖)) = φ i * M i j * conj (φ j) * ‖v j‖ by ring,
            hneg i j hij]
          push_cast
          ring
      simp only [h2] at h1
      rw [Finset.sum_neg_distrib, neg_eq_zero, ← Complex.ofReal_sum, Complex.ofReal_eq_zero,
        Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ by positivity] at h1
      have h3 := h1 j (Finset.mem_univ j)
      rcases mul_eq_zero.1 h3 with h4 | h4
      · exact absurd (norm_eq_zero.1 h4) hij
      · exact norm_eq_zero.1 h4
    ext j
    exact (hZ.ge (Set.mem_univ j) : v j = 0)
  have hmem' : hM.eigenvectorBasis k₀ ∈ groundSpace M E := eigenvectorBasis_mem_groundSpace hM hk₀
  obtain ⟨hnorm, hmem⟩ := habs _ hmem'
  have hΦpos (i) : 0 < φ i * (conj (φ i) * ‖hM.eigenvectorBasis k₀ i‖ : ℂ) := by
    rw [← mul_assoc, mul_comm (φ i), hφ', one_mul, Complex.zero_lt_real, norm_pos_iff]
    refine fun hi ↦ hM.eigenvectorBasis.orthonormal.ne_zero k₀ (hne _ hmem' i hi)
  set Φ : EuclideanSpace ℂ n := WithLp.toLp 2 fun i ↦ conj (φ i) * ‖hM.eigenvectorBasis k₀ i‖
    with hΦ
  have hΦ1 : ‖Φ‖ = 1 := hnorm.trans (hM.eigenvectorBasis.norm_eq_one k₀)
  have hΦ0 : Φ ≠ 0 := fun h ↦ by simp [h] at hΦ1
  have hΦne (i) : Φ i ≠ 0 := right_ne_zero_of_mul (hΦpos i).ne'
  refine ⟨E, Δ, Φ, hΔ, hΦ1, (isGapped_iff_eigenvalues hM).2 ⟨fun h ↦ ?_, hgap⟩, ?_, hΦpos⟩
  · rw [h] at hmem
    exact hΦ0 ((Submodule.mem_bot ℂ).1 hmem)
  · refine le_antisymm (fun v hv ↦ ?_) ((Submodule.span_singleton_le_iff_mem _ _).2 hmem)
    obtain ⟨i⟩ := ‹Nonempty n›
    have h1 := hne (v - (v i / Φ i) • Φ) (Submodule.sub_mem _ hv (Submodule.smul_mem _ _ hmem)) i
      (by change v i - v i / Φ i * Φ i = 0; rw [div_mul_cancel₀ _ (hΦne i), sub_self])
    rw [sub_eq_zero.1 h1]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

end Matrix

end FluxPotential

namespace FluxTail

open FluxPotential

variable {X K : Type*} [Fintype K]

/-- **The ground state of a finite sector is unique if the hopping amplitudes are negative.** Let
`A` be a finite nonempty set of configurations that the hopping terms preserve. Let the hopping
amplitudes be negative on `A` after multiplication of the configurations by phases `φ`, and let
every two configurations of `A` be connected by hops: a nonempty subset `Z` of `A` that contains,
for every hop with nonzero amplitude, both ends or none, is `A`. Then the Hamiltonian has among the
functions supported in `A` a normalized ground state with a gap `Δ > 0`, and this ground state
vanishes nowhere on `A`. -/
theorem HopData.exists_isGappedGroundStateOn (𝓗 : HopData X K) {A : Set X} (hfin : A.Finite)
    (hne : A.Nonempty) (hA : ∀ k x, 𝓗.perm k x ∈ A ↔ x ∈ A) {φ : X → ℂ} (hφ : ∀ x, ‖φ x‖ = 1)
    (hneg : ∀ k, ∀ x ∈ A, φ x * 𝓗.coeff k x * conj (φ (𝓗.perm k x)) = -(‖𝓗.coeff k x‖ : ℂ))
    (hconn : ∀ Z ⊆ A, Z.Nonempty →
      (∀ k, ∀ x ∈ A, 𝓗.coeff k x ≠ 0 → (x ∈ Z ↔ 𝓗.perm k x ∈ Z)) → Z = A) :
    ∃ (Ω : ℓ²(X, ℂ)) (E₀ Δ : ℝ), 0 < Δ ∧ 𝓗.IsGappedGroundStateOn A Ω E₀ Δ ∧ ∀ x ∈ A, Ω x ≠ 0 := by
  classical
  have := hfin.fintype
  have : Nonempty A := hne.to_subtype
  set e : A ↪ X := Function.Embedding.subtype _ with he
  have hrange (x : X) : x ∈ Set.range e ↔ x ∈ A := by simp [he]
  set M := boxMatrix e 𝓗.diag (hoppingPart 𝓗) with hMdef
  have hM : M.IsHermitian := isHermitian_boxMatrix (isSelfAdjoint_hoppingPart 𝓗)
  -- the sum of the moduli of the amplitudes of the hops between two configurations
  set a : A → A → ℝ := fun i j ↦ ∑ k, ((if 𝓗.perm k (e i) = e j then ‖𝓗.coeff k (e i)‖ else 0) +
    if 𝓗.perm k (e j) = e i then ‖𝓗.coeff k (e j)‖ else 0) with ha
  have ha0 (i j) (k) : 0 ≤ (if 𝓗.perm k (e i) = e j then ‖𝓗.coeff k (e i)‖ else 0) +
      if 𝓗.perm k (e j) = e i then ‖𝓗.coeff k (e j)‖ else 0 := by
    split_ifs <;> positivity
  have hMa (i j : A) (hij : i ≠ j) : φ i * M i j * conj (φ j) = -(a i j : ℂ) := by
    rw [hMdef, boxMatrix_hoppingPart_apply, ite_eq_right hij, zero_add, ha, Complex.ofReal_sum,
      ← Finset.sum_neg_distrib, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have h1 : φ i * (if 𝓗.perm k (e i) = e j then 𝓗.coeff k (e i) else 0) * conj (φ j) =
        -((if 𝓗.perm k (e i) = e j then ‖𝓗.coeff k (e i)‖ else 0 : ℝ) : ℂ) := by
      split_ifs with h
      · have := hneg k (e i) i.2
        rw [h] at this
        exact this
      · simp
    have h2 : φ i * (if 𝓗.perm k (e j) = e i then conj (𝓗.coeff k (e j)) else 0) * conj (φ j) =
        -((if 𝓗.perm k (e j) = e i then ‖𝓗.coeff k (e j)‖ else 0 : ℝ) : ℂ) := by
      split_ifs with h
      · have := congrArg conj (hneg k (e j) j.2)
        rw [h, map_mul, map_mul, Complex.conj_conj, map_neg, Complex.conj_ofReal] at this
        rw [← this]
        change φ i * conj (𝓗.coeff k (e j)) * conj (φ j) =
          conj (φ j) * conj (𝓗.coeff k (e j)) * φ i
        ring
      · simp
    rw [mul_add, add_mul, h1, h2]
    push_cast
    ring
  have hMn (i j : A) (hij : i ≠ j) : ‖M i j‖ = a i j := by
    have h1 := congrArg norm (hMa i j hij)
    rwa [norm_mul, norm_mul, RCLike.norm_conj, hφ, hφ, one_mul, mul_one, norm_neg,
      Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun k _ ↦ ha0 i j k)] at h1
  obtain ⟨E, Δ, Φ, hΔ, hΦ, hgap, hspan, hΦ0⟩ := exists_isGapped_of_connected hM
    (φ := fun i ↦ φ i) (fun i ↦ hφ i) (fun i j hij ↦ by rw [hMa i j hij, hMn i j hij])
    fun Z hZ hZM ↦ by
      -- a hop with nonzero amplitude is a nonzero matrix element
      have hstep (k) (i j : A) (hk : 𝓗.coeff k (e i) ≠ 0) (hj : 𝓗.perm k (e i) = e j) :
          i ∈ Z ↔ j ∈ Z := by
        by_cases hij : i = j
        · rw [hij]
        · have h1 : 0 < a i j := by
            refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun k _ ↦ ha0 i j k)
              (Finset.mem_univ k))
            rw [ite_eq_left hj]
            have := norm_pos_iff.2 hk
            split_ifs <;> positivity
          have h2 : M i j ≠ 0 := norm_ne_zero_iff.1 (by rw [hMn i j hij]; exact h1.ne')
          have h3 : M j i ≠ 0 := by
            rw [← hM.apply]
            exact star_ne_zero.2 h2
          exact ⟨fun h ↦ hZM i h j h2, fun h ↦ hZM j h i h3⟩
      have h1 : e '' Z = A := by
        refine hconn _ (fun x hx ↦ ?_) (hZ.image e) fun k x hx hk ↦ ?_
        · obtain ⟨i, -, rfl⟩ := hx
          exact i.2
        · have h2 := hstep k ⟨x, hx⟩ ⟨𝓗.perm k x, (hA k x).2 hx⟩ hk rfl
          rw [show x = e ⟨x, hx⟩ from rfl, e.injective.mem_set_image, h2,
            show 𝓗.perm k (e ⟨x, hx⟩) = e ⟨𝓗.perm k x, (hA k x).2 hx⟩ from rfl,
            e.injective.mem_set_image]
      refine Set.eq_univ_of_forall fun i ↦ ?_
      have h2 : e i ∈ e '' Z := h1.ge i.2
      exact (e.injective.mem_set_image).1 h2
  have hmem : Φ ∈ groundSpace M E := hspan ▸ Submodule.mem_span_singleton_self Φ
  refine ⟨boxIncl e Φ, E, Δ, hΔ, ⟨by rw [LinearIsometry.norm_map, hΦ], fun x ↦ ?_, fun x hx ↦
    boxIncl_apply_of_notMem e _ ((hrange x).not.2 hx), fun y hy horth ↦ ?_⟩, fun x hx ↦ ?_⟩
  · rw [act_eq]
    by_cases hx : x ∈ A
    · have h1 := congrArg (fun u : EuclideanSpace ℂ A ↦ u ⟨x, hx⟩) (mem_groundSpace_iff.1 hmem)
      simp only [hMdef, toEuclideanLin_boxMatrix] at h1
      change _ = (E : ℂ) * Φ ⟨x, hx⟩ at h1
      have h2 : boxIncl e Φ x = Φ ⟨x, hx⟩ := boxIncl_apply_self e Φ ⟨x, hx⟩
      rw [h2]
      exact h1
    · have h0 (z) (hz : z ∉ A) : boxIncl e Φ z = 0 :=
        boxIncl_apply_of_notMem e _ ((hrange z).not.2 hz)
      rw [h0 x hx, mul_zero, mul_zero, zero_add, hoppingPart_apply]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [h0 _ ((hA k x).not.2 hx), h0 _ fun h ↦ hx (by simpa using (hA k _).2 h), mul_zero,
        mul_zero, add_zero]
  · set u : EuclideanSpace ℂ A := WithLp.toLp 2 fun i ↦ y (e i) with hu
    have hyu : (y : X → ℂ) = boxIncl e u := by
      funext x
      by_cases hx : x ∈ A
      · exact (boxIncl_apply_self e u ⟨x, hx⟩).symm
      · rw [hy x hx, boxIncl_apply_of_notMem e _ ((hrange x).not.2 hx)]
    have h1 := le_form_of_isGapped hM hΔ hΦ hgap hspan u
    have h2 : ⟪Φ, u⟫_ℂ = 0 := by
      have h3 : y.support ⊆ Finset.univ.map e := fun x hx ↦ by
        have hxA : x ∈ A := by
          by_contra h
          exact Finsupp.mem_support_iff.1 hx (hy x h)
        exact Finset.mem_map.2 ⟨⟨x, hxA⟩, Finset.mem_univ _, rfl⟩
      rw [← horth, Finset.sum_subset h3 fun x _ hx ↦ by
        rw [Finsupp.notMem_support_iff.1 hx, mul_zero], Finset.sum_map, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [boxIncl_apply_self, RCLike.inner_apply, mul_comm]
    rw [h2, norm_zero, ← re_inner_toEuclideanLin, re_inner_boxMatrix, ← form_eq, ← hyu] at h1
    rw [hyu, tsum_norm_sq, LinearIsometry.norm_map, ← hyu]
    linarith
  · exact (boxIncl_apply_self e Φ ⟨x, hx⟩).trans_ne (right_ne_zero_of_mul (hΦ0 ⟨x, hx⟩).ne')

end FluxTail

end LGT
