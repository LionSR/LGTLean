/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.InfiniteVolumeRegister

/-!
# The dynamics of a register as the exponential of a finite matrix

If only finitely many states of a site have height at most `N`, the register of
`LGTLean.Net.InfiniteVolumeRegister` has finitely many configurations `ManyBody.RegisterConfig`.

* `ManyBody.registerMatrix`: the Hamiltonian of the register, a finite matrix, Hermitian by
  `ManyBody.isHermitian_registerMatrix` and independent of the configuration outside the register by
  `ManyBody.registerMatrix_eq`.
* `ManyBody.registerFlow_finiteL2`: on the states of the register, `ManyBody.registerFlow` is
  `exp(-i t H)` with this matrix `H`.
-/

open Filter Topology LGT
open scoped InnerProductSpace lp Matrix

noncomputable section

namespace ManyBody

variable {𝔼 κ : Type*} {f : 𝔼 → κ → ℕ} {Φ : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}

variable (f) in
/-- **The configurations of the register**: a state of height at most `N` for every site of `Λ`. -/
abbrev RegisterConfig (Λ : Finset 𝔼) (N : ℕ) : Type _ := (x : Λ) → {a : κ // f x a ≤ N}

open Classical in
variable (f) in
/-- The configuration of the infinite system that is `a` on `Λ` and `o` outside. -/
def registerEmb (Λ : Finset 𝔼) (N : ℕ) (o : 𝔼 → κ) : RegisterConfig f Λ N ↪ (𝔼 → κ) where
  toFun a x := if h : x ∈ Λ then (a ⟨x, h⟩).val else o x
  inj' a a' h := funext fun x ↦ Subtype.ext (by simpa [x.property] using congrFun h x)

variable {Λ : Finset 𝔼} {N : ℕ} {o : 𝔼 → κ}

theorem registerEmb_apply_of_mem (a : RegisterConfig f Λ N) {x : 𝔼} (h : x ∈ Λ) :
    registerEmb f Λ N o a x = (a ⟨x, h⟩).val := dite_eq_left h

theorem registerEmb_apply_of_notMem (a : RegisterConfig f Λ N) {x : 𝔼} (h : x ∉ Λ) :
    registerEmb f Λ N o a x = o x := dite_eq_right h

/-- The configurations that are not in the register. -/
theorem exists_of_forall_registerEmb_ne {k : 𝔼 → κ} (hk : ∀ a, registerEmb f Λ N o a ≠ k) :
    (∃ x ∈ Λ, ¬f x (k x) ≤ N) ∨ ∃ x ∉ Λ, k x ≠ o x := by
  by_contra! h
  refine hk (fun x ↦ ⟨k x, h.1 x x.property⟩) (funext fun x ↦ ?_)
  by_cases hx : x ∈ Λ
  · rw [registerEmb_apply_of_mem _ hx]
  · rw [registerEmb_apply_of_notMem _ hx, h.2 x hx]

theorem starProjection_registerSpace_apply_of_forall (ψ : ConfigL2 𝔼 κ) {k : 𝔼 → κ}
    (hk : ∀ x ∈ Λ, f x (k x) ≤ N) : (registerSpace f Λ N).starProjection ψ k = ψ k := by
  classical
  exact (starProjection_cutoffSpace_apply (fun k : 𝔼 → κ ↦ ∀ x ∈ Λ, f x (k x) ≤ N) ψ k).trans
    (ite_eq_left hk)

theorem starProjection_registerSpace_apply_of_not (ψ : ConfigL2 𝔼 κ) {k : 𝔼 → κ}
    (hk : ¬∀ x ∈ Λ, f x (k x) ≤ N) : (registerSpace f Λ N).starProjection ψ k = 0 := by
  classical
  exact (starProjection_cutoffSpace_apply (fun k : 𝔼 → κ ↦ ∀ x ∈ Λ, f x (k x) ≤ N) ψ k).trans
    (ite_eq_right hk)

variable [Fintype (RegisterConfig f Λ N)]

theorem finiteL2_mem_registerSpace (φ : RegisterConfig f Λ N → ℂ) :
    finiteL2 (registerEmb f Λ N o) φ ∈ registerSpace f Λ N := fun k hk ↦
  finiteL2_apply_of_notMem _ _ fun a ha ↦ hk fun x hx ↦ by
    rw [← ha, registerEmb_apply_of_mem _ hx]
    exact (a ⟨x, hx⟩).property

/-- An operator on the sites of `Λ`, compressed to the register, acts on the states of the register
by its matrix. -/
theorem starProjection_apply_finiteL2 {X : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
    (hX : X ∈ (configNet 𝔼 κ).region Λ) (φ : RegisterConfig f Λ N → ℂ) :
    (registerSpace f Λ N).starProjection (X (finiteL2 (registerEmb f Λ N o) φ)) =
      finiteL2 (registerEmb f Λ N o) ((compressMatrix (registerEmb f Λ N o) X).mulVec φ) := by
  classical
  refine lp.ext (funext fun k ↦ ?_)
  by_cases hk : ∃ a, registerEmb f Λ N o a = k
  · obtain ⟨a, rfl⟩ := hk
    rw [starProjection_registerSpace_apply_of_forall _ fun x hx ↦ by
      rw [registerEmb_apply_of_mem _ hx]; exact (a ⟨x, hx⟩).property, apply_finiteL2,
      finiteL2_apply]
  · push Not at hk
    rw [finiteL2_apply_of_notMem _ _ hk]
    rcases exists_of_forall_registerEmb_ne hk with ⟨x, hx, h⟩ | ⟨x, hx, h⟩
    · exact starProjection_registerSpace_apply_of_not _ fun h' ↦ h (h' x hx)
    · by_cases hk' : ∀ x ∈ Λ, f x (k x) ≤ N
      swap
      · exact starProjection_registerSpace_apply_of_not _ hk'
      rw [starProjection_registerSpace_apply_of_forall _ hk']
      refine apply_mem_cutoffSpace_of_mem_region hX hx (fun a ↦ a = o x) (fun k' hk' ↦ ?_) k h
      exact finiteL2_apply_of_notMem _ _ fun a ha ↦ hk' (by
        rw [← ha]
        exact registerEmb_apply_of_notMem _ hx)

variable (E : 𝔼 → κ → ℝ) (hΦs : star Φ = Φ)

variable (f Φ Λ N o) in
open Classical in
/-- **The Hamiltonian of the register**, a finite Hermitian matrix: the on-site energies on the
diagonal and the matrix elements of the terms of the potential in `Λ`. -/
def registerMatrix : Matrix (RegisterConfig f Λ N) (RegisterConfig f Λ N) ℂ :=
  Matrix.diagonal (fun a ↦ ((∑ x ∈ Λ, E x (registerEmb f Λ N o a x) : ℝ) : ℂ)) +
    compressMatrix (registerEmb f Λ N o) (Potential.totalOn Λ Φ)

theorem finiteL2_add {A B : Type*} [Fintype A] (j : A ↪ B) (φ φ' : A → ℂ) :
    finiteL2 j (φ + φ') = finiteL2 j φ + finiteL2 j φ' := by
  simp only [finiteL2, Pi.add_apply, add_smul, Finset.sum_add_distrib]

theorem finiteL2_smul {A B : Type*} [Fintype A] (j : A ↪ B) (c : ℂ) (φ : A → ℂ) :
    finiteL2 j (c • φ) = c • finiteL2 j φ := by
  simp only [finiteL2, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]

/-- The generator of a diagonal unitary group on finitely many basis vectors. -/
theorem finiteL2_mem_generatorGraph_diagonalFlow {A B : Type*} [Fintype A] (j : A ↪ B) (g : B → ℝ)
    (φ : A → ℂ) : (finiteL2 j φ, -Complex.I • finiteL2 j fun a ↦ (g (j a) : ℂ) * φ a) ∈
      (diagonalFlow g).generatorGraph := by
  have h1 : ∀ b : B, (ketL2 b, -Complex.I • (g b : ℂ) • ketL2 b) ∈
      (diagonalFlow g).generatorGraph := fun b ↦ by
    classical
    let e := Finsupp.basisSingleOne (R := ℂ) (ι := B)
    have h2 := isGeneratedBy_diagonalFlow (b := e) (ω := g)
      (D := diagonalEnd e fun k ↦ (g k : ℂ)) (fun k ↦ diagonalEnd_basis _ k) (e b)
    have h3 : toL2 e (e b) = ketL2 b := lp.ext (funext fun b' ↦ by
      rw [toL2_apply, e.repr_self, ketL2_apply, Finsupp.single_apply]
      exact if_congr eq_comm rfl rfl)
    rw [diagonalEnd_basis, map_smul, h3] at h2
    exact h2
  have h2 := Submodule.sum_mem _ fun a (_ : a ∈ Finset.univ) ↦
    (diagonalFlow g).generatorGraph.smul_mem (φ a) (h1 (j a))
  convert h2 using 1
  refine Prod.ext ?_ ?_
  · rw [Prod.fst_sum]
    rfl
  · rw [Prod.snd_sum]
    simp only [finiteL2, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [Prod.smul_snd, smul_smul]
    congr 1
    ring

theorem finiteL2_mem_generatorGraph_registerFlow (hΦ : Potential.IsLocal (configNet 𝔼 κ) Φ)
    (φ : RegisterConfig f Λ N → ℂ) :
    (finiteL2 (registerEmb f Λ N o) φ,
      finiteL2 (registerEmb f Λ N o) ((-Complex.I • registerMatrix f Φ Λ N o E).mulVec φ)) ∈
        (registerFlow f E hΦs Λ N).generatorGraph := by
  classical
  have h1 := UnitaryFlow.mem_generatorGraph_perturb
    (Leakage.isSymmetric_compress (registerSpace f Λ N) (isSymmetric_totalOn hΦs Λ))
    (finiteL2_mem_generatorGraph_diagonalFlow (registerEmb f Λ N o)
      (fun k ↦ ∑ x ∈ Λ, E x (k x)) φ)
  rw [Leakage.compress_apply _ (finiteL2_mem_registerSpace φ),
    starProjection_apply_finiteL2 (hΦ.totalOn_mem Λ)] at h1
  have h2 : finiteL2 (registerEmb f Λ N o) ((-Complex.I • registerMatrix f Φ Λ N o E).mulVec φ) =
      -Complex.I • finiteL2 (registerEmb f Λ N o) (fun a ↦
        ((∑ x ∈ Λ, E x (registerEmb f Λ N o a x) : ℝ) : ℂ) * φ a) -
      Complex.I • finiteL2 (registerEmb f Λ N o)
        ((compressMatrix (registerEmb f Λ N o) (Potential.totalOn Λ Φ)).mulVec φ) := by
    have h3 : (Matrix.diagonal fun a ↦
        ((∑ x ∈ Λ, E x (registerEmb f Λ N o a x) : ℝ) : ℂ)).mulVec φ = fun a ↦
          ((∑ x ∈ Λ, E x (registerEmb f Λ N o a x) : ℝ) : ℂ) * φ a :=
      funext fun a ↦ Matrix.mulVec_diagonal _ _ _
    rw [registerMatrix, Matrix.smul_mulVec, Matrix.add_mulVec, h3, finiteL2_smul, finiteL2_add,
      smul_add, neg_smul Complex.I (finiteL2 _ ((compressMatrix _ _).mulVec φ)), ← sub_eq_add_neg]
  rw [h2]
  exact h1

open scoped Matrix.Norms.L2Operator in
open Classical in
/-- **The dynamics on the register is the exponential of a finite matrix.** -/
theorem registerFlow_finiteL2 (hΦ : Potential.IsLocal (configNet 𝔼 κ) Φ)
    (φ : RegisterConfig f Λ N → ℂ) (t : ℝ) :
    registerFlow f E hΦs Λ N t (finiteL2 (registerEmb f Λ N o) φ) =
      finiteL2 (registerEmb f Λ N o)
        ((NormedSpace.exp (t • (-Complex.I • registerMatrix f Φ Λ N o E))).mulVec φ) := by
  set H := -Complex.I • registerMatrix f Φ Λ N o E with hH
  set U := registerFlow f E hΦs Λ N with hU
  let L : Matrix (RegisterConfig f Λ N) (RegisterConfig f Λ N) ℂ →ₗ[ℝ] ConfigL2 𝔼 κ :=
    { toFun := fun A ↦ finiteL2 (registerEmb f Λ N o) (A.mulVec φ)
      map_add' := fun A B ↦ by rw [Matrix.add_mulVec, finiteL2_add]
      map_smul' := fun r A ↦ by
        have h1 : r • A = (r : ℂ) • A := (Complex.coe_smul r A).symm
        rw [RingHom.id_apply, h1, Matrix.smul_mulVec, finiteL2_smul]
        exact Complex.coe_smul r _ }
  have hd : ∀ s : ℝ, HasDerivAt (fun s : ℝ ↦ L (NormedSpace.exp (s • H)))
      (L (H * NormedSpace.exp (s • H))) s := fun s ↦
    (LinearMap.toContinuousLinearMap L).hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_exp_smul_const' (𝕂 := ℝ) H s)
  have hg : ∀ s : ℝ, (L (NormedSpace.exp (s • H)), L (H * NormedSpace.exp (s • H))) ∈
      U.generatorGraph := fun s ↦ by
    have h1 := finiteL2_mem_generatorGraph_registerFlow (o := o) E hΦs hΦ
      ((NormedSpace.exp (s • H)).mulVec φ)
    rw [← hH, Matrix.mulVec_mulVec] at h1
    exact h1
  have hc : ∀ s, HasDerivAt (fun s ↦ U (-1 * s) (L (NormedSpace.exp (s • H)))) 0 s := fun s ↦ by
    have h1 := UnitaryFlow.hasDerivAt_apply_comp (V := U) (hd s) (hg s) (-1)
    refine h1.congr_deriv ((congrArg _ ?_).trans (map_zero _))
    exact (congrArg (· + L (H * NormedSpace.exp (s • H))) (neg_one_smul ℝ _)).trans
      (neg_add_cancel _)
  have h2 := is_const_of_deriv_eq_zero (fun s ↦ (hc s).differentiableAt) (fun s ↦ (hc s).deriv) t 0
  simp only [neg_one_mul, neg_zero, UnitaryFlow.map_zero, zero_smul, NormedSpace.exp_zero] at h2
  have h3 : L 1 = finiteL2 (registerEmb f Λ N o) φ :=
    congrArg (finiteL2 _) (Matrix.one_mulVec φ)
  rw [← h3, ← h2, U.apply_neg_apply]
  rfl

omit [Fintype (RegisterConfig f Λ N)] in
/-- **The register does not refer to the infinite system**: its matrices do not depend on the
configuration `o` outside `Λ`. -/
theorem compressMatrix_registerEmb_eq {X : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
    (hX : X ∈ (configNet 𝔼 κ).region Λ) (o o' : 𝔼 → κ) :
    compressMatrix (registerEmb f Λ N o) X = compressMatrix (registerEmb f Λ N o') X := by
  ext a b
  refine (mem_configNet_region_iff.1 hX).2 _ _ _ _ (fun x hx ↦ ?_) (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    fun x hx ↦ ?_
  · rw [registerEmb_apply_of_mem _ hx, registerEmb_apply_of_mem _ hx]
  · rw [registerEmb_apply_of_mem _ hx, registerEmb_apply_of_mem _ hx]
  · rw [registerEmb_apply_of_notMem _ hx, registerEmb_apply_of_notMem _ hx]
  · rw [registerEmb_apply_of_notMem _ hx, registerEmb_apply_of_notMem _ hx]

omit [Fintype (RegisterConfig f Λ N)] in
theorem registerMatrix_eq (hΦ : Potential.IsLocal (configNet 𝔼 κ) Φ) (o o' : 𝔼 → κ) :
    registerMatrix f Φ Λ N o E = registerMatrix f Φ Λ N o' E := by
  rw [registerMatrix, registerMatrix, compressMatrix_registerEmb_eq (hΦ.totalOn_mem Λ) o o']
  congr 2
  funext a
  refine congrArg _ (Finset.sum_congr rfl fun x hx ↦ ?_)
  rw [registerEmb_apply_of_mem _ hx, registerEmb_apply_of_mem _ hx]

include hΦs in
omit [Fintype (RegisterConfig f Λ N)] in
/-- **The Hamiltonian of the register is Hermitian.** -/
theorem isHermitian_registerMatrix : (registerMatrix f Φ Λ N o E).IsHermitian := by
  classical
  refine Matrix.IsHermitian.add ?_ ?_
  · exact Matrix.isHermitian_diagonal_of_self_adjoint _ (funext fun a ↦ Complex.conj_ofReal _)
  · ext a b
    have h := isSymmetric_totalOn hΦs Λ (ketL2 (registerEmb f Λ N o a))
      (ketL2 (registerEmb f Λ N o b))
    rw [Matrix.conjTranspose_apply, compressMatrix_apply, compressMatrix_apply, ← inner_ketL2,
      ← inner_ketL2, Complex.star_def, inner_conj_symm]
    exact h

end ManyBody

end
