/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.SectorPerturbation

/-!
# Ground states with couplings in a box only

Let a system with the configurations `X` contain a box with the configurations `Z`: an injective map
`j : Z → X`, the extension by a fixed configuration outside the box. Let the terms `h_k` of a finite
set of couplings in the box map the extended states to the extensions of their images under the
operators `w_k` of the box, and let the ground state without couplings be an extended state.

* `LGT.FluxTail.eq_zero_of_couplings_in_box`: **the ground state of the sector with the couplings in
  the box is an extended state**, if every intermediate set of couplings has the gap `m` and the
  terms have norm at most `m / 4`.
* `LGT.FluxTail.exists_eq_smul_of_same_box`: **two systems that contain the same box** have the same
  ground state in the box, up to a phase. The systems may be of different size.
* `LGT.FluxTail.IsSectorGroundState.transfer`: the gap of a sector passes from a system to another
  one, finite or infinite, for the extensions of the states of the same box.

*Proof.* The projection on the extended states commutes with the Hamiltonian, and the ground state
of the sector is unique. Two consecutive ground states have a scalar product of at least `1/2`, so
the projection of the second one is not zero, and it is a multiple of the second one. For the second
statement the ground state of the one system, moved to the other, is an eigenvector there, and the
energy of neither can be lower.

The statements mention no gauge theory; the file moves to QICLean with `LGT.FluxTail`.
-/

open Filter Finset InnerProductSpace ManyBody MeasureTheory Topology
open scoped ComplexConjugate lp Real

noncomputable section

namespace LGT

open UniformTrotter LocalNet

namespace FluxTail

variable {X Z : Type*} {d : X → ℝ} {V V' P : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} {ψ ψ' : ℓ²(X, ℂ)}
  {E E' m : ℝ}

/-- **Two ground states of a sector overlap** if the difference of the Hamiltonians is small
compared with the gap. -/
theorem IsSectorGroundState.half_le_norm_inner (h : IsSectorGroundState P d V ψ E m)
    (h' : IsSectorGroundState P d V' ψ' E' m) (hP : IsSector P d) (hPV : Commute P V)
    (hPV' : Commute P V') {c : ℝ} (hc : ∀ x, c ≤ d x) (hV' : IsSelfAdjoint V') (hm : 0 < m)
    (hVm : 4 * ‖V' - V‖ ≤ m) : 1 / 2 ≤ ‖inner ℂ ψ ψ'‖ := by
  set C := max (E + m - c + ‖V‖) (E' + m - c + ‖V'‖) with hC
  refine (h.isGappedGroundState hP hPV hc (le_max_left _ _) (C := C)).half_le_norm_inner
    (h'.isGappedGroundState hP hPV' hc (le_max_right _ _)) (hP.isSelfAdjoint_addPenalty hV' C) hm ?_
  rwa [show addPenalty V' P C - addPenalty V P C = V' - V from add_sub_add_right_eq_sub _ _ _]

/-- **The ground state of a sector is unique**: an eigenvector in the sector with an energy below
`E + m` is a multiple of the ground state. -/
theorem IsSectorGroundState.eq_smul_of_eigen (h : IsSectorGroundState P d V ψ E m) {φ : ℓ²(X, ℂ)}
    (hφ : P φ = φ) (hφE : ∀ x, d x * φ x + V φ x = E' * φ x) (hE : E' < E + m) :
    φ = (inner ℂ ψ φ : ℂ) • ψ := by
  set c : ℂ := inner ℂ ψ φ with hc
  have h1 : inner ℂ ψ ψ = (1 : ℂ) := by rw [inner_self_eq_norm_sq_to_K, h.norm_eq_one]; simp
  set w := φ - c • ψ with hw
  have h2 : inner ℂ ψ w = (0 : ℂ) := by
    rw [hw, inner_sub_right, inner_smul_right, h1, mul_one, sub_self]
  have h2' : inner ℂ w ψ = (0 : ℂ) := by rw [← inner_conj_symm, h2, map_zero]
  have h3 := h.gap w ((E' : ℂ) • φ - (c * E) • ψ)
    (by rw [hw, map_sub, map_smul, hφ, h.apply_eq]) h2 fun x ↦ by
      rw [hw, map_sub, map_smul]
      change (E' : ℂ) * φ x - c * E * ψ x = d x * (φ x - c * ψ x) + (V φ x - c * V ψ x)
      linear_combination c * h.eigen x - hφE x
  have h4 : (inner ℂ w ((E' : ℂ) • φ - (c * E) • ψ) : ℂ).re = E' * ‖w‖ ^ 2 := by
    have h5 : inner ℂ w φ = (inner ℂ w w : ℂ) := by
      conv_rhs => rw [hw, inner_sub_right, inner_smul_right, ← hw, h2', mul_zero, sub_zero]
    rw [inner_sub_right, inner_smul_right, inner_smul_right, h2', mul_zero, sub_zero, h5,
      Complex.re_ofReal_mul,
      show (inner ℂ w w : ℂ).re = ‖w‖ ^ 2 from inner_self_eq_norm_sq (𝕜 := ℂ) w]
  rw [h4] at h3
  have h5 : ‖w‖ = 0 := by
    by_contra h6
    have h7 : 0 < ‖w‖ ^ 2 := by positivity
    nlinarith
  exact sub_eq_zero.1 (norm_eq_zero.1 h5)

/-- A phase does not change the mean values. -/
theorem vectorFunctional_eq_of_smul {φ : ℓ²(X, ℂ)} {z : ℂ} (hz : ‖z‖ = 1) (h : φ = z • ψ)
    (A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) : vectorFunctional φ A = vectorFunctional ψ A := by
  rw [vectorFunctional_apply, vectorFunctional_apply, h, map_smul, inner_smul_left,
    inner_smul_right, ← mul_assoc, Complex.conj_mul', hz]
  simp

/-! ### The states of a box -/

/-- **The system contains a box**: `j` extends the configurations of the box, the energies are the
same, and the operator `V` maps the extended states to the extensions of their images under `W`. -/
structure ContainsBox (j : Z ↪ X) (d : X → ℝ) (dZ : Z → ℝ) (V : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ))
    (W : ℓ²(Z, ℂ) →L[ℂ] ℓ²(Z, ℂ)) : Prop where
  /-- The energies. -/
  energy : ∀ z, d (j z) = dZ z
  /-- The interaction. -/
  apply : ∀ φ, V (embedL2 j φ) = embedL2 j (W φ)

variable {j : Z ↪ X} {dZ : Z → ℝ} {W : ℓ²(Z, ℂ) →L[ℂ] ℓ²(Z, ℂ)}

theorem embedL2_apply_of_notMem_range (φ : ℓ²(Z, ℂ)) {x : X} (hx : x ∉ Set.range j) :
    embedL2 j φ x = 0 :=
  embedL2_apply_of_notMem _ _ fun z hz ↦ hx ⟨z, hz⟩

/-- A state that vanishes outside the box is an extended state. -/
theorem exists_eq_embedL2 (hψ : ∀ x ∉ Set.range j, ψ x = 0) : ∃ φ, embedL2 j φ = ψ := by
  refine ⟨ContinuousLinearMap.adjoint (embedL2 j).toContinuousLinearMap ψ,
    lp.ext (funext fun x ↦ ?_)⟩
  by_cases hx : x ∈ Set.range j
  · obtain ⟨z, rfl⟩ := hx
    rw [embedL2_apply_map, inner_embedL2_ketL2]
  · rw [embedL2_apply_of_notMem_range _ hx, hψ x hx]

/-- The eigenvectors in the box and the extended ones. -/
theorem ContainsBox.eigen_iff (h : ContainsBox j d dZ V W) (φ : ℓ²(Z, ℂ)) (e : ℝ) :
    (∀ x, d x * embedL2 j φ x + V (embedL2 j φ) x = e * embedL2 j φ x) ↔
      ∀ z, dZ z * φ z + W φ z = e * φ z := by
  rw [h.apply]
  refine ⟨fun h1 z ↦ ?_, fun h1 x ↦ ?_⟩
  · have h2 := h1 (j z)
    rwa [embedL2_apply_map, embedL2_apply_map, h.energy] at h2
  · by_cases hx : x ∈ Set.range j
    · obtain ⟨z, rfl⟩ := hx
      rw [embedL2_apply_map, embedL2_apply_map, h.energy, h1]
    · rw [embedL2_apply_of_notMem_range _ hx, embedL2_apply_of_notMem_range _ hx]
      ring

/-- An operator that maps the extended states to extended states, together with its adjoint,
commutes with the projection on them. -/
theorem apply_cut_range (h : ∀ φ, ∃ χ, V (embedL2 j φ) = embedL2 j χ)
    (h' : ∀ φ, ∃ χ, star V (embedL2 j φ) = embedL2 j χ) (ψ : ℓ²(X, ℂ)) :
    V (cut (Set.range j) ψ) = cut (Set.range j) (V ψ) := by
  refine lp.ext (funext fun x ↦ ?_)
  by_cases hx : x ∈ Set.range j
  · obtain ⟨z, rfl⟩ := hx
    rw [cut_apply_of_mem (Set.mem_range_self z)]
    have h3 : V (ψ - cut (Set.range j) ψ) (j z) = 0 := by
      obtain ⟨χ, hχ⟩ := h' (ketL2 z)
      rw [← inner_ketL2, ← embedL2_ketL2, ← ContinuousLinearMap.adjoint_inner_left,
        ← ContinuousLinearMap.star_eq_adjoint, hχ, lp.inner_eq_tsum]
      refine (tsum_congr fun y ↦ ?_).trans tsum_zero
      by_cases hy : y ∈ Set.range j
      · rw [lp.coeFn_sub, Pi.sub_apply, cut_apply_of_mem hy, sub_self, inner_zero_right]
      · rw [embedL2_apply_of_notMem_range _ hy, inner_zero_left]
    rw [map_sub, lp.coeFn_sub, Pi.sub_apply] at h3
    exact (sub_eq_zero.1 h3).symm
  · obtain ⟨φ, hφ⟩ := exists_eq_embedL2 (j := j) (ψ := cut (Set.range j) ψ)
      fun x hx ↦ cut_apply_of_notMem hx _
    obtain ⟨χ, hχ⟩ := h φ
    rw [← hφ, hχ, embedL2_apply_of_notMem_range _ hx, cut_apply_of_notMem hx]

/-- The same for a self-adjoint operator. -/
theorem commute_cut_range (hV : IsSelfAdjoint V) (h : ∀ φ, V (embedL2 j φ) = embedL2 j (W φ))
    (ψ : ℓ²(X, ℂ)) : V (cut (Set.range j) ψ) = cut (Set.range j) (V ψ) :=
  apply_cut_range (fun φ ↦ ⟨_, h φ⟩) (fun φ ↦ ⟨_, by rw [hV.star_eq]; exact h φ⟩) ψ

/-- **The ground state with one more coupling in the box is an extended state** if the one before
is. -/
theorem IsSectorGroundState.eq_zero_of_box (h : IsSectorGroundState P d V ψ E m)
    (h' : IsSectorGroundState P d V' ψ' E' m) (hP : IsSector P d) (hPV : Commute P V)
    (hPV' : Commute P V') {c : ℝ} (hc : ∀ x, c ≤ d x) (hV' : IsSelfAdjoint V') (hm : 0 < m)
    (hVm : 4 * ‖V' - V‖ ≤ m) (hW : ∀ φ, V' (embedL2 j φ) = embedL2 j (W φ))
    (hPj : ∀ φ, P (cut (Set.range j) φ) = cut (Set.range j) (P φ))
    (hψ : ∀ x ∉ Set.range j, ψ x = 0) : ∀ x ∉ Set.range j, ψ' x = 0 := by
  have h1 := h.half_le_norm_inner h' hP hPV hPV' hc hV' hm hVm
  set χ := cut (Set.range j) ψ' with hχ
  -- the projection of the ground state is an eigenvector
  have h2 := h'.eq_smul_of_eigen (E' := E') (φ := χ) (by rw [hχ, hPj, h'.apply_eq]) (fun x ↦ by
    rw [hχ, commute_cut_range hV' hW]
    by_cases hx : x ∈ Set.range j
    · rw [cut_apply_of_mem hx, cut_apply_of_mem hx, h'.eigen]
    · rw [cut_apply_of_notMem hx, cut_apply_of_notMem hx]
      ring) (by linarith)
  -- it is not zero
  have h3 : inner ℂ ψ ψ' = (inner ℂ ψ χ : ℂ) := by
    rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
    refine tsum_congr fun x ↦ ?_
    by_cases hx : x ∈ Set.range j
    · rw [hχ, cut_apply_of_mem hx]
    · rw [hψ x hx, inner_zero_left, inner_zero_left]
  have h4 : (inner ℂ ψ' χ : ℂ) ≠ 0 := fun h0 ↦ by
    rw [h0, zero_smul] at h2
    rw [h3, h2, inner_zero_right, norm_zero] at h1
    linarith
  intro x hx
  have h5 := congrArg (fun φ : ℓ²(X, ℂ) ↦ φ x) h2
  dsimp only at h5
  rw [hχ, cut_apply_of_notMem hx, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] at h5
  exact (mul_eq_zero.1 h5.symm).resolve_left h4

/-- **The ground states of two systems that contain the same box**, if both are extended states:
they are the same state of the box, up to a phase. The two sectors contain the extensions of the
same states of the box. -/
theorem exists_eq_smul_of_same_box {X₁ X₂ : Type*} {d₁ : X₁ → ℝ} {d₂ : X₂ → ℝ}
    {V₁ P₁ : ℓ²(X₁, ℂ) →L[ℂ] ℓ²(X₁, ℂ)} {V₂ P₂ : ℓ²(X₂, ℂ) →L[ℂ] ℓ²(X₂, ℂ)} {E₁ E₂ m₁ m₂ : ℝ}
    {j₁ : Z ↪ X₁} {j₂ : Z ↪ X₂} {φ₁ φ₂ : ℓ²(Z, ℂ)} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (h₁ : IsSectorGroundState P₁ d₁ V₁ (embedL2 j₁ φ₁) E₁ m₁)
    (h₂ : IsSectorGroundState P₂ d₂ V₂ (embedL2 j₂ φ₂) E₂ m₂) (hb₁ : ContainsBox j₁ d₁ dZ V₁ W)
    (hb₂ : ContainsBox j₂ d₂ dZ V₂ W)
    (hP : ∀ φ, P₁ (embedL2 j₁ φ) = embedL2 j₁ φ ↔ P₂ (embedL2 j₂ φ) = embedL2 j₂ φ) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ φ₂ = c • φ₁ := by
  have k₁ := (hb₁.eigen_iff φ₁ E₁).1 h₁.eigen
  have k₂ := (hb₂.eigen_iff φ₂ E₂).1 h₂.eigen
  have n₁ : ‖φ₁‖ = 1 := by rw [← (embedL2 j₁).norm_map, h₁.norm_eq_one]
  have n₂ : ‖φ₂‖ = 1 := by rw [← (embedL2 j₂).norm_map, h₂.norm_eq_one]
  -- the state of the one system is an eigenvector of the other
  have key : (∃ c : ℂ, φ₂ = c • φ₁) ∨ ∃ c : ℂ, φ₁ = c • φ₂ := by
    rcases le_total E₂ E₁ with hE | hE
    · left
      have h3 := h₁.eq_smul_of_eigen ((hP φ₂).2 h₂.apply_eq) ((hb₁.eigen_iff φ₂ E₂).2 k₂)
        (by linarith)
      exact ⟨_, (embedL2 j₁).injective (h3.trans (map_smul _ _ _).symm)⟩
    · right
      have h3 := h₂.eq_smul_of_eigen ((hP φ₁).1 h₁.apply_eq) ((hb₂.eigen_iff φ₁ E₁).2 k₁)
        (by linarith)
      exact ⟨_, (embedL2 j₂).injective (h3.trans (map_smul _ _ _).symm)⟩
  rcases key with ⟨c, hc⟩ | ⟨c, hc⟩
  · refine ⟨c, ?_, hc⟩
    have h3 := congrArg norm hc
    rwa [norm_smul, n₁, n₂, mul_one, eq_comm] at h3
  · have h3 : ‖c‖ = 1 := by
      have h4 := congrArg norm hc
      rwa [norm_smul, n₁, n₂, mul_one, eq_comm] at h4
    have h4 : c ≠ 0 := norm_ne_zero_iff.1 (by rw [h3]; exact one_ne_zero)
    exact ⟨c⁻¹, by rw [norm_inv, h3, inv_one], by rw [hc, smul_smul, inv_mul_cancel₀ h4, one_smul]⟩

/-! ### The sector of a box in another system -/

/-- The components of the adjoint of the extension. -/
theorem adjoint_embedL2_apply (j : Z ↪ X) (ψ : ℓ²(X, ℂ)) (z : Z) :
    ContinuousLinearMap.adjoint (embedL2 j).toContinuousLinearMap ψ z = ψ (j z) := by
  have h1 := ContinuousLinearMap.adjoint_inner_right (embedL2 j).toContinuousLinearMap (ketL2 z) ψ
  rw [inner_ketL2] at h1
  rw [h1]
  change inner ℂ (embedL2 j (ketL2 z)) ψ = _
  rw [embedL2_ketL2, inner_ketL2]

theorem adjoint_embedL2_embedL2 (j : Z ↪ X) (χ : ℓ²(Z, ℂ)) :
    ContinuousLinearMap.adjoint (embedL2 j).toContinuousLinearMap (embedL2 j χ) = χ :=
  lp.ext (funext fun z ↦ by rw [adjoint_embedL2_apply, embedL2_apply_map])

/-- **The projection on the extensions of the range of a projection `R`** of the box. -/
def extendProj (j : Z ↪ X) (R : ℓ²(Z, ℂ) →L[ℂ] ℓ²(Z, ℂ)) : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ) :=
  (embedL2 j).toContinuousLinearMap ∘L R ∘L
    ContinuousLinearMap.adjoint (embedL2 j).toContinuousLinearMap

theorem extendProj_apply (j : Z ↪ X) (R : ℓ²(Z, ℂ) →L[ℂ] ℓ²(Z, ℂ)) (ψ : ℓ²(X, ℂ)) :
    extendProj j R ψ = embedL2 j
      (R (ContinuousLinearMap.adjoint (embedL2 j).toContinuousLinearMap ψ)) := rfl

theorem extendProj_embedL2 (j : Z ↪ X) (R : ℓ²(Z, ℂ) →L[ℂ] ℓ²(Z, ℂ)) (χ : ℓ²(Z, ℂ)) :
    extendProj j R (embedL2 j χ) = embedL2 j (R χ) := by
  rw [extendProj_apply, adjoint_embedL2_embedL2]

variable {R : ℓ²(Z, ℂ) →L[ℂ] ℓ²(Z, ℂ)}

/-- The extended projection is a sector for energies that differ on the box by a constant. -/
theorem IsSector.extendProj (hR : IsSector R dZ) {a : ℝ} (hd : ∀ z, d (j z) = dZ z + a) :
    IsSector (extendProj j R) d where
  isSelfAdjoint := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro φ χ
    have h1 : ∀ (x : ℓ²(Z, ℂ)) (y : ℓ²(X, ℂ)), inner ℂ (embedL2 j x) y =
        (inner ℂ x (ContinuousLinearMap.adjoint (embedL2 j).toContinuousLinearMap y) : ℂ) :=
      fun x y ↦ (ContinuousLinearMap.adjoint_inner_right
        (embedL2 j).toContinuousLinearMap x y).symm
    change inner ℂ (FluxTail.extendProj j R φ) χ =
      (inner ℂ φ (FluxTail.extendProj j R χ) : ℂ)
    rw [extendProj_apply, extendProj_apply, h1, hR.inner_apply_left, ← inner_conj_symm φ,
      h1, inner_conj_symm]
  mul_self := ContinuousLinearMap.ext fun ψ ↦ by
    change FluxTail.extendProj j R (FluxTail.extendProj j R ψ) = FluxTail.extendProj j R ψ
    rw [extendProj_apply j R ψ, extendProj_embedL2, hR.apply_apply]
  commute_phase t := by
    have h1 : ∀ ψ, ContinuousLinearMap.adjoint (embedL2 j).toContinuousLinearMap (phase d t ψ) =
        Complex.exp (((-(t * a) : ℝ) : ℂ) * Complex.I) • phase dZ t
          (ContinuousLinearMap.adjoint (embedL2 j).toContinuousLinearMap ψ) := fun ψ ↦
      lp.ext (funext fun z ↦ by
        rw [adjoint_embedL2_apply, phase_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
          phase_apply, adjoint_embedL2_apply, ← mul_assoc, ← Complex.exp_add, hd]
        congr 2
        push_cast
        ring)
    have h2 : ∀ χ, phase d t (embedL2 j χ) =
        embedL2 j (Complex.exp (((-(t * a) : ℝ) : ℂ) * Complex.I) • phase dZ t χ) := fun χ ↦ by
      refine lp.ext (funext fun x ↦ ?_)
      by_cases hx : x ∈ Set.range j
      · obtain ⟨z, rfl⟩ := hx
        rw [phase_apply, embedL2_apply_map, embedL2_apply_map, lp.coeFn_smul, Pi.smul_apply,
          smul_eq_mul, phase_apply, ← mul_assoc, ← Complex.exp_add, hd]
        congr 2
        push_cast
        ring
      · rw [phase_apply, embedL2_apply_of_notMem_range _ hx, embedL2_apply_of_notMem_range _ hx,
          mul_zero]
    refine ContinuousLinearMap.ext fun ψ ↦ ?_
    change FluxTail.extendProj j R (phase d t ψ) = phase d t (FluxTail.extendProj j R ψ)
    rw [extendProj_apply, extendProj_apply, h1, h2, map_smul]
    congr 2
    exact DFunLike.congr_fun (hR.commute_phase t).eq _

/-- The operator of the box is self-adjoint with the operator of the system. -/
theorem isSelfAdjoint_of_embedL2 (hV : IsSelfAdjoint V)
    (h : ∀ φ, V (embedL2 j φ) = embedL2 j (W φ)) : IsSelfAdjoint W := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro φ χ
  have h1 := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 hV (embedL2 j φ) (embedL2 j χ)
  change inner ℂ (V (embedL2 j φ)) (embedL2 j χ) = inner ℂ (embedL2 j φ) (V (embedL2 j χ)) at h1
  rw [h, h, (embedL2 j).inner_map_map, (embedL2 j).inner_map_map] at h1
  exact h1

/-- It commutes with an operator that maps the extended states as an operator of the box that
commutes with `R`. -/
theorem commute_extendProj (hV : IsSelfAdjoint V) (hW : IsSelfAdjoint W) (hRW : Commute R W)
    (h : ∀ φ, V (embedL2 j φ) = embedL2 j (W φ)) : Commute (extendProj j R) V := by
  have h1 : ∀ ψ, ContinuousLinearMap.adjoint (embedL2 j).toContinuousLinearMap (V ψ) =
      W (ContinuousLinearMap.adjoint (embedL2 j).toContinuousLinearMap ψ) := fun ψ ↦ by
    refine ext_inner_left ℂ fun χ ↦ ?_
    have hV' := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 hV (embedL2 j χ) ψ
    have hW' := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 hW χ
      (ContinuousLinearMap.adjoint (embedL2 j).toContinuousLinearMap ψ)
    rw [ContinuousLinearMap.adjoint_inner_right]
    refine Eq.trans hV'.symm (Eq.trans ?_ hW')
    rw [ContinuousLinearMap.adjoint_inner_right]
    exact congrArg (fun v ↦ (inner ℂ v ψ : ℂ)) (h χ)
  refine ContinuousLinearMap.ext fun ψ ↦ ?_
  change extendProj j R (V ψ) = V (extendProj j R ψ)
  rw [extendProj_apply, extendProj_apply, h1, h]
  exact congrArg _ (DFunLike.congr_fun hRW.eq _)

/-- **The gap of a sector passes from one system to another** that contains the same box, for the
extensions of the states of the box in the range of a projection `R`. The energies on the box may
differ by a constant `a`. -/
theorem IsSectorGroundState.transfer {X₁ X₂ : Type*} {d₁ : X₁ → ℝ} {d₂ : X₂ → ℝ}
    {V₁ P₁ : ℓ²(X₁, ℂ) →L[ℂ] ℓ²(X₁, ℂ)} {V₂ : ℓ²(X₂, ℂ) →L[ℂ] ℓ²(X₂, ℂ)} {E₁ a : ℝ}
    {j₁ : Z ↪ X₁} {j₂ : Z ↪ X₂} {φ : ℓ²(Z, ℂ)}
    (h : IsSectorGroundState P₁ d₁ V₁ (embedL2 j₁ φ) E₁ m) (hb : ContainsBox j₁ d₁ dZ V₁ W)
    (hd : ∀ z, d₂ (j₂ z) = dZ z + a) (hV : ∀ χ, V₂ (embedL2 j₂ χ) = embedL2 j₂ (W χ))
    (hR : IsSector R dZ) (hRP : ∀ χ, R χ = χ ↔ P₁ (embedL2 j₁ χ) = embedL2 j₁ χ) :
    IsSectorGroundState (FluxTail.extendProj j₂ R) d₂ V₂ (embedL2 j₂ φ) (E₁ + a) m where
  apply_eq := by rw [extendProj_embedL2, (hRP φ).2 h.apply_eq]
  norm_eq_one := by rw [(embedL2 j₂).norm_map, ← (embedL2 j₁).norm_map, h.norm_eq_one]
  eigen x := by
    by_cases hx : x ∈ Set.range j₂
    · obtain ⟨z, rfl⟩ := hx
      have h1 := (hb.eigen_iff φ E₁).1 h.eigen z
      rw [hV, embedL2_apply_map, embedL2_apply_map, hd]
      push_cast
      linear_combination h1
    · rw [hV, embedL2_apply_of_notMem_range _ hx, embedL2_apply_of_notMem_range _ hx]
      ring
  gap w z hw hw0 hz := by
    obtain ⟨χ, rfl, hχ⟩ : ∃ χ, embedL2 j₂ χ = w ∧ R χ = χ := by
      refine ⟨_, hw, ?_⟩
      exact hR.apply_apply _
    obtain ⟨ζ, rfl⟩ := exists_eq_embedL2 (j := j₂) (ψ := z) fun x hx ↦ by
      rw [hz, hV, embedL2_apply_of_notMem_range _ hx, embedL2_apply_of_notMem_range _ hx, mul_zero,
        add_zero]
    have h1 : ∀ y, ζ y = (dZ y + a) * χ y + W χ y := fun y ↦ by
      have h2 := hz (j₂ y)
      rw [hV, embedL2_apply_map, embedL2_apply_map, embedL2_apply_map, hd] at h2
      exact_mod_cast h2
    have h2 := h.gap (embedL2 j₁ χ) (embedL2 j₁ (ζ - (a : ℂ) • χ)) ((hRP χ).1 hχ)
      (by rwa [(embedL2 j₁).inner_map_map, ← (embedL2 j₂).inner_map_map]) fun x ↦ by
        by_cases hx : x ∈ Set.range j₁
        · obtain ⟨y, rfl⟩ := hx
          rw [hb.apply, embedL2_apply_map, embedL2_apply_map, embedL2_apply_map, hb.energy]
          change ζ y - a * χ y = _
          rw [h1]
          ring
        · rw [hb.apply, embedL2_apply_of_notMem_range _ hx, embedL2_apply_of_notMem_range _ hx,
            embedL2_apply_of_notMem_range _ hx, mul_zero, add_zero]
    rw [(embedL2 j₁).inner_map_map, (embedL2 j₁).norm_map, inner_sub_right, inner_smul_right,
      Complex.sub_re, Complex.re_ofReal_mul,
      show (inner ℂ χ χ : ℂ).re = ‖χ‖ ^ 2 from inner_self_eq_norm_sq (𝕜 := ℂ) χ] at h2
    rw [(embedL2 j₂).inner_map_map, (embedL2 j₂).norm_map]
    linarith

end FluxTail

section Net

open FluxTail

variable {X Z V K : Type*} {𝔄 : LocalNet ℂ V (ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ))} {S : K → Finset V}
  {Φ : 𝔄.Interaction S} {d : X → ℝ} {J m : ℝ}
  {P : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)}

/-- **The ground state of a sector with couplings in a box only is an extended state of the box.**
The gap `m` on the sector holds for every set of couplings of the box, the terms have norm at most
`m / 4`, and the ground state without couplings is an extended state. -/
theorem eq_zero_of_couplings_in_box {j : Z ↪ X} {ψ : Finset K → ℓ²(X, ℂ)} (hP : IsSector P d)
    (hPΦ : ∀ k, Commute P (Φ.term k)) {c : ℝ} (hc : ∀ x, c ≤ d x)
    (hψ : ∀ F, ∃ E, IsSectorGroundState P d (Φ.hamiltonianOn F) (ψ F) E m) (hm : 0 < m)
    (hsa : ∀ k, IsSelfAdjoint (Φ.term k)) (hJ : ∀ k, ‖Φ.term k‖ ≤ J) (hJm : 4 * J ≤ m)
    (hPj : ∀ φ, P (cut (Set.range j) φ) = cut (Set.range j) (P φ))
    (h0 : ∀ x ∉ Set.range j, ψ ∅ x = 0) {w : K → ℓ²(Z, ℂ) →L[ℂ] ℓ²(Z, ℂ)} {F : Finset K}
    (hw : ∀ k ∈ F, ∀ φ, Φ.term k (embedL2 j φ) = embedL2 j (w k φ)) :
    ∀ x ∉ Set.range j, ψ F x = 0 := by
  classical
  have hsum : ∀ F' ⊆ F, ∀ φ, Φ.hamiltonianOn F' (embedL2 j φ) =
      embedL2 j ((∑ k ∈ F', w k) φ) := fun F' hF' φ ↦ by
    rw [LocalNet.Interaction.hamiltonianOn, _root_.sum_apply, _root_.sum_apply, map_sum]
    exact Finset.sum_congr rfl fun k hk ↦ hw k (hF' hk) φ
  suffices key : ∀ F' ⊆ F, ∀ x ∉ Set.range j, ψ F' x = 0 from key F subset_rfl
  intro F'
  induction F' using Finset.induction_on with
  | empty => exact fun _ ↦ h0
  | insert k F' hk ih =>
    intro hF'
    obtain ⟨E, h1⟩ := hψ F'
    obtain ⟨E', h2⟩ := hψ (insert k F')
    refine h1.eq_zero_of_box h2 hP (commute_hamiltonianOn hPΦ _) (commute_hamiltonianOn hPΦ _) hc
      (LocalNet.Interaction.isSelfAdjoint_hamiltonianOn hsa _) hm ?_ (hsum _ hF') hPj
      (ih ((subset_insert k F').trans hF'))
    have h3 : Φ.hamiltonianOn (insert k F') - Φ.hamiltonianOn F' = Φ.term k := by
      rw [LocalNet.Interaction.hamiltonianOn, LocalNet.Interaction.hamiltonianOn, sum_insert hk,
        add_sub_cancel_right]
    rw [h3]
    linarith [hJ k]

end Net

end LGT

end
