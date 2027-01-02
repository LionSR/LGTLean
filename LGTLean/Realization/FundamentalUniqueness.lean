/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.CompactFourier
import LGTLean.Realization.InvariantTensor
import LGTLean.Realization.IrrepBasis
import LGTLean.Realization.SpecialUnitaryGap
import LGTLean.Realization.UnitaryLinkHaar
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# The fundamental representation is the only one with its Casimir number and its triality

Let `z` be the element `e^{2πi/N} 1` of the centre of `SU(N)`, `N ≥ 2`. An irreducible
representation `J` of `SU(N)` with the electric energy `C_F = (N² - 1)/(2N)` on which `z` acts by
`e^{2πi/N}` is the defining representation (`LGT.RepFunctions.eq_fundamental_of_casimir_eq`).

*Proof.* Let `A` be the space of the matrix elements of `J`, on which the left electric fields act,
and `B` that of the functions `U_{ab}`, on which `z` acts by `e^{-2πi/N}`. The weights of a function
are determined modulo integers by the action of `z` (`LGT.RepFunctions.iSup_weight_inf_centre`), so
those of `A ⊗ B` are integers. The Casimir numbers add up to `2 C_F = N - 1/N < N`. By
`LGT.SpecialLinear.exists_invariant_tensor` there is a nonzero invariant tensor in `A ⊗ B`. As a
function `F(g, g')` it depends only on `g⁻¹ g'`, and this makes a function in `A` a combination of
the `(U⁻¹)_{ab}`, which are matrix elements of the conjugate of the defining representation, as
those of `J` are of the conjugate of `J`.

No theorem on highest weights is needed. The file mentions no gauge theory except for its names, and
belongs in QICLean.
-/

open Matrix Module LGT.CompactGroup LGT.SpecialLinear
open scoped TensorProduct

noncomputable section

namespace LGT

namespace RepFunctions

section Isotypic

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {ι : Type*} {d : ι → Type*} [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] {R : IrrepFamily G d}
  {b : Module.Basis (Σ J, d J × d J) ℂ (Space D)}

/-- **The matrix elements of one irreducible representation.** -/
def isotypic (b : Module.Basis (Σ J, d J × d J) ℂ (Space D)) (J : ι) : Submodule ℂ (Space D) :=
  Submodule.span ℂ (b '' {k | k.1 = J})

theorem mem_isotypic_iff {J : ι} {f : Space D} :
    f ∈ isotypic b J ↔ ∀ k, b.repr f k ≠ 0 → k.1 = J := by
  rw [isotypic, Module.Basis.mem_span_image]
  exact ⟨fun h k hk ↦ h (Finsupp.mem_support_iff.2 hk),
    fun h k hk ↦ h k (Finsupp.mem_support_iff.1 hk)⟩

theorem basis_mem_isotypic (k : Σ J, d J × d J) : b k ∈ isotypic b k.1 :=
  Submodule.subset_span ⟨k, rfl, rfl⟩

instance (J : ι) : FiniteDimensional ℂ (isotypic b J) := by
  classical
  have h1 : {k : Σ J, d J × d J | k.1 = J} = Set.range fun p : d J × d J ↦ ⟨J, p⟩ := by
    ext ⟨K, p⟩
    constructor
    · rintro rfl
      exact ⟨p, rfl⟩
    · rintro ⟨q, hq⟩
      exact (congrArg Sigma.fst hq).symm
  rw [isotypic, h1]
  exact FiniteDimensional.span_of_finite ℂ ((Set.finite_range _).image _)

/-- Schur's lemma for the matrices of two members of a family. -/
theorem _root_.LGT.CompactGroup.IrrepFamily.eq_zero_of_intertwine (R : IrrepFamily G d) {J K : ι}
    (hJK : J ≠ K) {S : Matrix (d K) (d J) ℂ} (h : ∀ g, R.rep K g * S = S * R.rep J g) : S = 0 := by
  have := R.irreducible J
  have := R.irreducible K
  have := R.inequivalent hJK
  exact FiniteFourier.eq_zero_of_isEmpty_equiv (R.rep J) (R.rep K) h

/-- **The left electric fields preserve the irreducible representation.** -/
theorem leftGen_mem_isotypic (hb : IsIrrepBasis R b) (X : lieAlgebra D) {J : ι} {f : Space D}
    (hf : f ∈ isotypic b J) : leftGen D X f ∈ isotypic b J := by
  classical
  have key : ∀ k ∈ {k : Σ J, d J × d J | k.1 = J}, leftGen D X (b k) ∈ isotypic b J := by
    rintro ⟨J, a, c⟩ rfl
    rw [mem_isotypic_iff]
    rintro ⟨K, a', c'⟩ hne
    by_contra hJK
    refine hne ?_
    -- the coordinates intertwine the right translations
    set S : Matrix (d K) (d J) ℂ := Matrix.of fun c' c ↦
      star (b.repr (leftGen D X (b ⟨J, a, c⟩)) ⟨K, a', c'⟩) with hS
    have h1 : S = 0 := R.eq_zero_of_intertwine (fun h ↦ hJK h.symm) fun g ↦ by
      ext c' c
      have h2 := congrArg (fun f ↦ b.repr f ⟨K, a', c'⟩)
        (LinearMap.congr_fun (commute_leftGen_rightHom (D := D) X g).eq (b ⟨J, a, c⟩))
      simp only [mul_apply_eq_comp, hb.rightHom_apply, map_sum, map_smul, Finsupp.finsetSum_apply,
        Finsupp.smul_apply, smul_eq_mul] at h2
      have h3 : b.repr (rightHom D g (leftGen D X (b ⟨J, a, c⟩))) ⟨K, a', c'⟩ =
          ∑ c₂, b.repr (leftGen D X (b ⟨J, a, c⟩)) ⟨K, a', c₂⟩ * star (R.rep K g c' c₂) := by
        have h4 : ∀ f : Space D, b.repr (rightHom D g f) ⟨K, a', c'⟩ =
            ∑ c₂, b.repr f ⟨K, a', c₂⟩ * star (R.rep K g c' c₂) := fun f ↦ by
          let L₁ : Space D →ₗ[ℂ] ℂ :=
            (Finsupp.lapply ⟨K, a', c'⟩) ∘ₗ b.repr.toLinearMap ∘ₗ rightHom D g
          let L₂ : Space D →ₗ[ℂ] ℂ := ∑ c₂, star (R.rep K g c' c₂) •
            ((Finsupp.lapply ⟨K, a', c₂⟩) ∘ₗ b.repr.toLinearMap)
          have h5 : L₁ = L₂ := b.ext fun ⟨L, x, y⟩ ↦ by
            change b.repr (rightHom D g (b ⟨L, x, y⟩)) ⟨K, a', c'⟩ = _
            simp only [L₂, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
              Finsupp.lapply_apply, LinearEquiv.coe_coe]
            rw [hb.rightHom_apply]
            simp only [map_sum, map_smul, Finsupp.finsetSum_apply,
              Finsupp.smul_apply, smul_eq_mul, Module.Basis.repr_self]
            by_cases hL : L = K
            · subst hL
              by_cases hx : x = a'
              · subst hx
                simp [Finsupp.single_apply]
              · simp [Finsupp.single_apply, hx]
            · simp [Finsupp.single_apply, hL]
          refine (LinearMap.congr_fun h5 f).trans ?_
          simp only [L₂, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
            Finsupp.lapply_apply, LinearEquiv.coe_coe, smul_eq_mul]
          exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
        exact h4 _
      rw [h3] at h2
      have h5 := congrArg star h2
      rw [Matrix.mul_apply, Matrix.mul_apply]
      simp only [star_sum, star_mul', star_star] at h5
      simp only [hS, Matrix.of_apply]
      rw [Finset.sum_congr rfl fun c₂ _ ↦ mul_comm _ _, ← h5]
      exact Finset.sum_congr rfl fun c₂ _ ↦ mul_comm _ _
    have h6 := congrFun (congrFun h1 c') c
    simpa [hS] using h6
  have h2 : isotypic b J ≤ (isotypic b J).comap (leftGen D X) :=
    Submodule.span_le.2 (by
      rintro _ ⟨k, hk, rfl⟩
      exact key k hk)
  exact h2 hf

end Isotypic

/-! ### Weights and the centre -/

variable {N : ℕ} [NeZero N]

/-- The number `e^{2πi/N}`. -/
def rootN (N : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / N)

theorem isPrimitiveRoot_rootN : IsPrimitiveRoot (rootN N) N :=
  Complex.isPrimitiveRoot_exp N (NeZero.ne N)

variable {z₀ : specialUnitaryGroup (Fin N) ℂ} (hz₀ : specialUnitaryHom (Fin N) z₀ = rootN N • 1)

local notation "D₀" => specialUnitaryHom (Fin N)

omit [NeZero N] in
theorem rootN_ne_zero : rootN N ≠ 0 := Complex.exp_ne_zero _

include hz₀ in
theorem apply_centre_inv : D₀ z₀⁻¹ = (rootN N)⁻¹ • 1 := by
  have h1 : D₀ z₀ * D₀ z₀⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  rw [hz₀, Matrix.smul_mul, one_mul] at h1
  rw [← h1, smul_smul, inv_mul_cancel₀ rootN_ne_zero, one_smul]

include hz₀ in
/-- **The weights and the centre**: the space of the functions is the sum of the subspaces on which
the diagonal field `e_{ii}` is `k/N` and the central element `z` is `e^{-2πi k/N}`, `k ∈ ℤ`. -/
theorem iSup_weight_inf_centre (i : Fin N) :
    ⨆ k : ℤ, (leftGen D₀ (tracelessUnit i i)).eigenspace ((k : ℂ) / N) ⊓
      (leftHom D₀ z₀).eigenspace (rootN N ^ (-k)) = ⊤ := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  have hω := isPrimitiveRoot_rootN (N := N)
  have hω0 : rootN N ≠ 0 := rootN_ne_zero
  have hωN : rootN N ^ (N : ℤ) = 1 := by rw [zpow_natCast]; exact hω.pow_eq_one
  set W : ℤ → Submodule ℂ (Space D₀) := fun k ↦
    (leftGen D₀ (tracelessUnit i i)).eigenspace ((k : ℂ) / N) ⊓
      (leftHom D₀ z₀).eigenspace (rootN N ^ (-k)) with hW
  have hle : ∀ k, W k ≤ ⨆ k, W k := le_iSup W
  have hval : ∀ a c, (tracelessUnit i i).val a c =
      if a = c then ((if a = i then 1 else 0) - (N : ℂ)⁻¹) else 0 := fun a c ↦ by
    rw [tracelessUnit]
    simp only [ite_true, Fintype.card_fin, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.single_apply, smul_eq_mul]
    by_cases hac : a = c
    · subst hac
      simp [eq_comm]
    · have h1 : ¬(i = a ∧ i = c) := fun h ↦ hac (h.1.symm.trans h.2)
      simp [hac, h1]
  have key : ∀ f : Space D₀, f ∈ ⨆ k, W k := fun f ↦ by
    induction f using induction with
    | coeff a c =>
      refine hle (1 - N * if a = i then 1 else 0)
        ⟨Module.End.mem_eigenspace_iff.2 ?_, Module.End.mem_eigenspace_iff.2 ?_⟩
      · rw [leftGen_coeff]
        simp only [hval, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
        rw [← neg_smul]
        congr 1
        split_ifs <;> push_cast <;> field_simp <;> ring
      · rw [leftHom_apply, leftTranslate_coeff,
          apply_centre_inv hz₀]
        simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
          ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
        congr 1
        rw [neg_sub, zpow_sub₀ hω0, zpow_one]
        split_ifs <;> simp [hωN]
    | coeffInv a c =>
      refine hle (N * (if c = i then 1 else 0) - 1)
        ⟨Module.End.mem_eigenspace_iff.2 ?_, Module.End.mem_eigenspace_iff.2 ?_⟩
      · rw [leftGen_coeffInv]
        simp only [hval, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        congr 1
        split_ifs <;> push_cast <;> field_simp <;> ring
      · rw [leftHom_apply, leftTranslate_coeffInv, hz₀]
        simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
          ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        congr 1
        rw [neg_sub, zpow_sub₀ hω0, zpow_one]
        split_ifs <;> simp [hωN]
    | algebraMap r =>
      refine hle 0 ⟨Module.End.mem_eigenspace_iff.2 ?_, Module.End.mem_eigenspace_iff.2 ?_⟩
      · rw [leftGen_algebraMap]
        simp
      · refine ext fun g ↦ ?_
        simp [leftHom_apply]
    | add f f' hf hf' => exact add_mem hf hf'
    | mul f f' hf hf' =>
      refine (?_ : (⨆ k, W k) * (⨆ k, W k) ≤ _) (Submodule.mul_mem_mul hf hf')
      rw [Submodule.iSup_mul]
      refine iSup_le fun k ↦ ?_
      rw [Submodule.mul_iSup]
      refine iSup_le fun l ↦ Submodule.mul_le.2 fun x hx y hy ↦ hle (k + l)
        ⟨Module.End.mem_eigenspace_iff.2 ?_, Module.End.mem_eigenspace_iff.2 ?_⟩
      · have h1 := Module.End.mem_eigenspace_iff.1 hx.1
        have h2 := Module.End.mem_eigenspace_iff.1 hy.1
        rw [leftGen_mul, h1, h2, mul_smul_comm, mul_smul_comm,
          mul_comm y, ← add_smul]
        push_cast
        congr 1
        ring
      · have h1 := Module.End.mem_eigenspace_iff.1 hx.2
        have h2 := Module.End.mem_eigenspace_iff.1 hy.2
        rw [leftHom_apply] at h1 h2 ⊢
        rw [map_mul, h1, h2, smul_mul_smul_comm, ← zpow_add₀ hω0]
        congr 2
        ring
  exact (Submodule.eq_top_iff').2 key

/-- A joint eigenvector has one of the pairs of eigenvalues of a decomposition. -/
theorem exists_joint_eigenvalue {M : Type*} [AddCommGroup M] [Module ℂ M] {P Q : Module.End ℂ M}
    {p q : ℤ → ℂ} (hp : Function.Injective p)
    (h : ⨆ k, P.eigenspace (p k) ⊓ Q.eigenspace (q k) = ⊤) {v : M} (hv : v ≠ 0) {z w : ℂ}
    (hP : P v = z • v) (hQ : Q v = w • v) : ∃ k, z = p k ∧ w = q k := by
  have h1 := (Module.End.eigenspaces_iSupIndep P) z
  have hvz : v ∈ P.eigenspace z := Module.End.mem_eigenspace_iff.2 hP
  by_cases hz : ∃ k, z = p k
  · obtain ⟨k₀, hk₀⟩ := hz
    refine ⟨k₀, hk₀, ?_⟩
    have h2 : (⊤ : Submodule ℂ M) ≤ (⨆ w, ⨆ _ : w ≠ z, P.eigenspace w) ⊔
        P.eigenspace (p k₀) ⊓ Q.eigenspace (q k₀) := by
      rw [← h]
      refine iSup_le fun k ↦ ?_
      by_cases hk : k = k₀
      · rw [hk]
        exact le_sup_right
      · refine le_sup_of_le_left (inf_le_left.trans (le_iSup₂_of_le (p k) ?_ le_rfl))
        rw [hk₀]
        exact fun h ↦ hk (hp h)
    obtain ⟨u, hu, y, hy, huy⟩ := Submodule.mem_sup.1 (h2 (Submodule.mem_top (x := v)))
    have h3 : u = 0 := by
      refine Submodule.disjoint_def.1 h1 u ?_ hu
      rw [← eq_sub_iff_add_eq] at huy
      rw [huy]
      exact sub_mem hvz (hk₀ ▸ hy.1)
    rw [h3, zero_add] at huy
    have h4 := Module.End.mem_eigenspace_iff.1 hy.2
    rw [huy, hQ, ← sub_eq_zero, ← sub_smul] at h4
    exact sub_eq_zero.1 ((smul_eq_zero.1 h4).resolve_right hv)
  · push Not at hz
    refine absurd (Submodule.disjoint_def.1 h1 v hvz ?_) hv
    have h2 : (⊤ : Submodule ℂ M) ≤ ⨆ w, ⨆ _ : w ≠ z, P.eigenspace w := by
      rw [← h]
      exact iSup_le fun k ↦ inf_le_left.trans (le_iSup₂_of_le (p k) (hz k).symm le_rfl)
    exact h2 Submodule.mem_top

/-- A decomposition into joint eigenspaces gives one of the tensor square. -/
theorem iSup_joint_eigenspace_tensor {M : Type*} [AddCommGroup M] [Module ℂ M]
    {P Q : Module.End ℂ M} {p q : ℤ → ℂ} (hp : ∀ k l, p (k + l) = p k + p l)
    (hq : ∀ k l, q (k + l) = q k * q l) (h : ⨆ k, P.eigenspace (p k) ⊓ Q.eigenspace (q k) = ⊤) :
    ⨆ k, Module.End.eigenspace (TensorProduct.map P 1 + TensorProduct.map 1 P :
      Module.End ℂ (M ⊗[ℂ] M)) (p k) ⊓
        Module.End.eigenspace (TensorProduct.map Q Q : Module.End ℂ (M ⊗[ℂ] M)) (q k) = ⊤ := by
  set V : ℤ → Submodule ℂ (M ⊗[ℂ] M) := fun k ↦
    Module.End.eigenspace (TensorProduct.map P 1 + TensorProduct.map 1 P :
      Module.End ℂ (M ⊗[ℂ] M)) (p k) ⊓
        Module.End.eigenspace (TensorProduct.map Q Q : Module.End ℂ (M ⊗[ℂ] M)) (q k) with hV
  have h1 : ∀ (k l : ℤ) (f w : M), f ∈ P.eigenspace (p k) ⊓ Q.eigenspace (q k) →
      w ∈ P.eigenspace (p l) ⊓ Q.eigenspace (q l) → f ⊗ₜ[ℂ] w ∈ ⨆ k, V k := fun k l f w hf hw ↦ by
    refine le_iSup V (k + l) ⟨Module.End.mem_eigenspace_iff.2 ?_,
      Module.End.mem_eigenspace_iff.2 ?_⟩
    · change P f ⊗ₜ[ℂ] w + f ⊗ₜ[ℂ] P w = _
      rw [Module.End.mem_eigenspace_iff.1 hf.1, Module.End.mem_eigenspace_iff.1 hw.1,
        ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, ← add_smul, hp]
    · change Q f ⊗ₜ[ℂ] Q w = _
      rw [Module.End.mem_eigenspace_iff.1 hf.2, Module.End.mem_eigenspace_iff.1 hw.2,
        TensorProduct.smul_tmul_smul, hq]
  have h2 : ∀ (l : ℤ) (f w : M), w ∈ P.eigenspace (p l) ⊓ Q.eigenspace (q l) →
      f ⊗ₜ[ℂ] w ∈ ⨆ k, V k := fun l f w hw ↦ by
    have h3 : (⊤ : Submodule ℂ M) ≤ (⨆ k, V k).comap ((TensorProduct.mk ℂ M M).flip w) := by
      rw [← h]
      exact iSup_le fun k f hf ↦ h1 k l f w hf hw
    exact h3 (Submodule.mem_top (x := f))
  have h3 : ∀ f w : M, f ⊗ₜ[ℂ] w ∈ ⨆ k, V k := fun f w ↦ by
    have h4 : (⊤ : Submodule ℂ M) ≤ (⨆ k, V k).comap (TensorProduct.mk ℂ M M f) := by
      rw [← h]
      exact iSup_le fun l w hw ↦ h2 l f w hw
    exact h4 (Submodule.mem_top (x := w))
  refine (Submodule.eq_top_iff').2 fun t ↦ ?_
  induction t using TensorProduct.induction_on with
  | zero => exact zero_mem _
  | tmul f w => exact h3 f w
  | add x y hx hy => exact add_mem hx hy

/-- The electric field on the tensors of two functions. -/
def diagField (X : lieAlgebra D₀) : Module.End ℂ (Space D₀ ⊗[ℂ] Space D₀) :=
  TensorProduct.map (leftGen D₀ X) 1 + TensorProduct.map 1 (leftGen D₀ X)

/-- The value of a tensor of two functions at two points. -/
def evalTensor (g g' : specialUnitaryGroup (Fin N) ℂ) : Space D₀ ⊗[ℂ] Space D₀ →ₗ[ℂ] ℂ :=
  TensorProduct.lift (LinearMap.mk₂ ℂ (fun f w : Space D₀ ↦ f.val g * w.val g')
    (fun _ _ _ ↦ add_mul _ _ _) (fun _ _ _ ↦ mul_assoc _ _ _) (fun _ _ _ ↦ mul_add _ _ _)
    fun _ _ _ ↦ mul_left_comm _ _ _)

omit [NeZero N] in
theorem evalTensor_tmul (g g' : specialUnitaryGroup (Fin N) ℂ) (f w : Space D₀) :
    evalTensor g g' (f ⊗ₜ w) = f.val g * w.val g' := rfl

omit [NeZero N] in
/-- A tensor of functions is determined by its values. -/
theorem eq_zero_of_evalTensor {κ : Type*} (b : Module.Basis κ ℂ (Space D₀))
    {t : Space D₀ ⊗[ℂ] Space D₀} (h : ∀ g g', evalTensor g g' t = 0) : t = 0 := by
  classical
  obtain ⟨c, rfl⟩ := (TensorProduct.equivFinsuppOfBasisRight b).symm.surjective t
  have h0 : (TensorProduct.equivFinsuppOfBasisRight (M := Space D₀) b).symm c =
      ∑ k ∈ c.support, c k ⊗ₜ b k := by
    rw [TensorProduct.equivFinsuppOfBasisRight_symm_apply]
    rfl
  have h1 : ∀ g, ∑ k ∈ c.support, (c k).val g • b k = 0 := fun g ↦ ext fun g' ↦ by
    have h2 := h g g'
    rw [h0, map_sum] at h2
    rw [sum_smul_apply]
    exact h2
  have h2 : c = 0 := by
    refine Finsupp.ext fun k ↦ ext fun g ↦ ?_
    by_cases hk : k ∈ c.support
    · exact linearIndependent_iff'.1 b.linearIndependent c.support _ (h1 g) k hk
    · rw [Finsupp.notMem_support_iff.1 hk]
      rfl
  rw [h2, LinearEquiv.map_zero]

/-- The product of a function with a right translate of another one. -/
def mulTranslate (h : specialUnitaryGroup (Fin N) ℂ) : Space D₀ ⊗[ℂ] Space D₀ →ₗ[ℂ] Space D₀ :=
  LinearMap.mul' ℂ (Space D₀) ∘ₗ TensorProduct.map 1 (rightHom D₀ h)

omit [NeZero N] in
theorem mulTranslate_apply (h g : specialUnitaryGroup (Fin N) ℂ) (t : Space D₀ ⊗[ℂ] Space D₀) :
    (mulTranslate h t).val g = evalTensor g (g * h) t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul f w => rfl
  | add x y hx hy =>
    rw [map_add, map_add, ← hx, ← hy]
    rfl

omit [NeZero N] in
theorem leftGen_mulTranslate (X : lieAlgebra D₀) (h : specialUnitaryGroup (Fin N) ℂ)
    (t : Space D₀ ⊗[ℂ] Space D₀) : leftGen D₀ X (mulTranslate h t) =
      mulTranslate h (diagField X t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul f w =>
    have h1 := LinearMap.congr_fun (commute_leftGen_rightHom (D := D₀) X h).eq w
    rw [mul_apply_eq_comp, mul_apply_eq_comp] at h1
    change leftGen D₀ X (f * rightHom D₀ h w) = leftGen D₀ X f * rightHom D₀ h w +
      f * rightHom D₀ h (leftGen D₀ X w)
    rw [leftGen_mul, h1, mul_comm (rightHom D₀ h w), add_comm]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The matrix elements of the inverse belong to the fundamental representation of a family. -/
theorem coeffInv_mem_isotypic {ι : Type*} {d : ι → Type*} [∀ J, Fintype (d J)]
    [∀ J, DecidableEq (d J)] {R : IrrepFamily (specialUnitaryGroup (Fin N) ℂ) d}
    {b : Module.Basis (Σ J, d J × d J) ℂ (Space D₀)} (hb : IsIrrepBasis R b) {A : ι}
    (φ : (mulVecRepresentation D₀).Equiv (mulVecRepresentation (R.rep A))) (i j : Fin N) :
    coeffInv D₀ i j ∈ isotypic b A := by
  let _ : MeasurableSpace (specialUnitaryGroup (Fin N) ℂ) := borel _
  have : BorelSpace (specialUnitaryGroup (Fin N) ℂ) := ⟨rfl⟩
  have hs := R.sqrtDim_ne_zero A
  have h1 : coeffInv D₀ i j = ∑ x, ∑ y, (φ.toLinearEquiv.symm (Pi.single x 1) i *
      φ.toLinearEquiv (Pi.single j 1) y * (sqrtDim d A)⁻¹) • b ⟨A, y, x⟩ := by
    refine ext fun g ↦ ?_
    have h2 : D₀ g⁻¹ *ᵥ Pi.single j 1 =
        φ.toLinearEquiv.symm (R.rep A g⁻¹ *ᵥ φ.toLinearEquiv (Pi.single j 1)) := by
      rw [LinearEquiv.eq_symm_apply]
      exact LinearMap.congr_fun (φ.toIntertwiningMap.isIntertwining' g⁻¹) _
    have h3 : (coeffInv D₀ i j).val g = (D₀ g⁻¹ *ᵥ Pi.single j 1) i := by
      rw [Matrix.mulVec_single_one]
      rfl
    have h4 : ∀ v : d A → ℂ, φ.toLinearEquiv.symm v i =
        ∑ x, v x * φ.toLinearEquiv.symm (Pi.single x 1) i := fun v ↦ by
      conv_lhs => rw [pi_eq_sum_univ' v]
      simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [h3, h2, h4, RepFunctions.sum_apply]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [sum_smul_apply, Matrix.mulVec, dotProduct, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have h5 : R.rep A g⁻¹ x y = star (R.rep A g y x) := (R.star_rep_inv A g⁻¹ y x).symm.trans (by
      rw [inv_inv]
      rfl)
    rw [hb.val_eq, h5]
    field_simp
  rw [h1]
  exact Submodule.sum_mem _ fun x _ ↦ Submodule.sum_mem _ fun y _ ↦
    Submodule.smul_mem _ _ (basis_mem_isotypic ⟨A, y, x⟩)

/-- The span of the matrix elements `U_{ab}`. -/
def coeffSpace (N : ℕ) : Submodule ℂ (Space (specialUnitaryHom (Fin N))) :=
  Submodule.span ℂ (Set.range fun p : Fin N × Fin N ↦ coeff (specialUnitaryHom (Fin N)) p.1 p.2)

instance : FiniteDimensional ℂ (coeffSpace N) :=
  FiniteDimensional.span_of_finite ℂ (Set.finite_range _)

omit [NeZero N] in
theorem leftGen_mem_coeffSpace (X : lieAlgebra D₀) {f : Space D₀} (hf : f ∈ coeffSpace N) :
    leftGen D₀ X f ∈ coeffSpace N := by
  have h1 : coeffSpace N ≤ (coeffSpace N).comap (leftGen D₀ X) := Submodule.span_le.2 (by
    rintro _ ⟨p, rfl⟩
    change leftGen D₀ X (coeff D₀ p.1 p.2) ∈ coeffSpace N
    rw [leftGen_coeff]
    exact neg_mem (Submodule.sum_mem _ fun c _ ↦ Submodule.smul_mem _ _
      (Submodule.subset_span ⟨(c, p.2), rfl⟩)))
  exact h1 hf

/-- **An invariant tensor of two spaces of functions** with the Casimir number `C_F`, on which the
centre acts by inverse numbers. -/
theorem exists_invariant_tensor_functions (hN : 2 ≤ N) {κ : Type*} [Fintype κ]
    [DecidableEq κ] {T : κ → lieAlgebra D₀} (hT : IsColourBasis T) (hz₀ : D₀ z₀ = rootN N • 1)
    {p q : Submodule ℂ (Space D₀)} [FiniteDimensional ℂ p] [FiniteDimensional ℂ q] [Nontrivial p]
    [Nontrivial q] (hA : ∀ i j, ∀ f ∈ p, leftGen D₀ (tracelessUnit i j) f ∈ p)
    (hB : ∀ i j, ∀ f ∈ q, leftGen D₀ (tracelessUnit i j) f ∈ q)
    (hcasA : ∀ f ∈ p, casimir T f = ((fundamentalCasimir (Fin N) : ℝ) : ℂ) • f)
    (hcasB : ∀ f ∈ q, casimir T f = ((fundamentalCasimir (Fin N) : ℝ) : ℂ) • f)
    (hzA : ∀ f ∈ p, leftHom D₀ z₀ f = rootN N • f)
    (hzB : ∀ f ∈ q, leftHom D₀ z₀ f = (rootN N)⁻¹ • f) :
    ∃ t : p ⊗[ℂ] q, tensorIncl p q t ≠ 0 ∧
      ∀ i j, diagField (tracelessUnit i j) (tensorIncl p q t) = 0 := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  have hshift : ∀ t, TensorProduct.map (leftHom D₀ z₀) (leftHom D₀ z₀) (tensorIncl p q t) =
      (1 : ℂ) • tensorIncl p q t := fun t ↦ by
    induction t using TensorProduct.induction_on with
    | zero => rw [LinearMap.map_zero, LinearMap.map_zero, smul_zero]
    | tmul f w =>
      change leftHom D₀ z₀ f.val ⊗ₜ[ℂ] leftHom D₀ z₀ w.val = (1 : ℂ) • (f.val ⊗ₜ[ℂ] w.val)
      rw [hzA _ f.2, hzB _ w.2, TensorProduct.smul_tmul_smul, mul_inv_cancel₀ rootN_ne_zero]
    | add x y hx hy => rw [LinearMap.map_add, LinearMap.map_add, hx, hy, smul_add]
  refine exists_invariant_tensorIncl (isUnits_tracelessUnit (n := Fin N))
    (sum_leftGen_tracelessUnit (n := Fin N)) hA hB
    (fun f hf ↦ by rw [← casimir_eq_units hT, hcasA f hf])
    (fun f hf ↦ by rw [← casimir_eq_units hT, hcasB f hf]) ?_ fun i t ht0 w hw ↦ ?_
  · have h1 : (2 : ℝ) ≤ N := by exact_mod_cast hN
    rw [fundamentalCasimir, Fintype.card_fin, ← two_mul, mul_div_assoc',
      div_lt_iff₀ (by positivity)]
    nlinarith
  · obtain ⟨k, hk, hk'⟩ := exists_joint_eigenvalue (p := fun k : ℤ ↦ (k : ℂ) / N)
      (q := fun k : ℤ ↦ rootN N ^ (-k)) (fun k l h ↦ by
        have h2 := (div_left_inj' hN0).1 h
        exact_mod_cast h2) (iSup_joint_eigenspace_tensor (fun k l ↦ by push_cast; ring)
          (fun k l ↦ by rw [← zpow_add₀ rootN_ne_zero, neg_add]) (iSup_weight_inf_centre hz₀ i))
      ht0 hw (hshift t)
    obtain ⟨l, hl⟩ := (isPrimitiveRoot_rootN.zpow_eq_one_iff_dvd _).1 hk'.symm
    refine ⟨-l, ?_⟩
    rw [hk, div_eq_iff hN0]
    have h3 : k = -l * N := by linarith
    rw [h3]
    push_cast
    ring

omit [NeZero N] in
/-- **An invariant tensor of functions depends on `g⁻¹ g'` only.** -/
theorem evalTensor_mul_left {κ : Type*} [Fintype κ]
    [DecidableEq κ] {T : κ → lieAlgebra D₀} (hT : IsColourBasis T) {t : Space D₀ ⊗[ℂ] Space D₀}
    (ht : ∀ i j, diagField (tracelessUnit i j) t = 0) (g h : specialUnitaryGroup (Fin N) ℂ) :
    evalTensor g (g * h) t = evalTensor 1 h t := by
  have h1 : ∀ i j, leftGen D₀ (tracelessUnit i j) (mulTranslate h t) = 0 := fun i j ↦ by
    rw [leftGen_mulTranslate, ht, map_zero]
  have h2 : casimir T (mulTranslate h t) = 0 := by
    rw [casimir_eq_units hT]
    simp only [h1, map_zero, Finset.sum_const_zero, smul_zero]
  obtain ⟨m, T', hTh, hT'⟩ := exists_isColourBasis_specialUnitary (n := Fin N)
  rw [← casimir_eq_casimir hT hT', casimir_eq_zero_iff_specialUnitary hT' hTh] at h2
  obtain ⟨c, hc⟩ := h2
  have h3 := mulTranslate_apply h 1 t
  rw [one_mul] at h3
  rw [← mulTranslate_apply, ← h3, hc]
  rfl

/-- An invariant tensor of the matrix elements of `J` and the `U_{ab}` makes `J` fundamental. -/
theorem eq_fundamental_of_tensor {ι : Type*} {d : ι → Type*}
    [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)]
    {R : IrrepFamily (specialUnitaryGroup (Fin N) ℂ) d}
    {b : Module.Basis (Σ J, d J × d J) ℂ (Space D₀)} (hb : IsIrrepBasis R b) {A J : ι}
    (φ : (mulVecRepresentation D₀).Equiv (mulVecRepresentation (R.rep A)))
    {p q : Submodule ℂ (Space D₀)} (hp : p ≤ isotypic b J) (hq : q ≤ coeffSpace N) {t : p ⊗[ℂ] q}
    (ht0 : tensorIncl p q t ≠ 0)
    (hinv : ∀ g h, evalTensor g (g * h) (tensorIncl p q t) =
      evalTensor 1 h (tensorIncl p q t)) : J = A := by
  classical
  obtain ⟨g₀, g₁, hg⟩ : ∃ g g', evalTensor g g' (tensorIncl p q t) ≠ 0 := by
    by_contra! h
    exact ht0 (eq_zero_of_evalTensor b h)
  -- the function `g ↦ F(g, g₁)` belongs to both representations
  have h1 : ∀ t, ∃ θ ∈ isotypic b J, ∀ g, θ.val g = evalTensor g g₁ (tensorIncl p q t) := fun t ↦ by
    induction t using TensorProduct.induction_on with
    | zero => exact ⟨0, zero_mem _, fun g ↦ by rw [LinearMap.map_zero, LinearMap.map_zero]; rfl⟩
    | tmul f w => exact ⟨w.val.val g₁ • f.val, Submodule.smul_mem _ _ (hp f.2),
      fun g ↦ mul_comm _ _⟩
    | add x y hx hy =>
      obtain ⟨θ, hθ, h2⟩ := hx
      obtain ⟨θ', hθ', h3⟩ := hy
      exact ⟨θ + θ', add_mem hθ hθ', fun g ↦ by
        rw [LinearMap.map_add, LinearMap.map_add, ← h2, ← h3]; rfl⟩
  have h2 : ∀ w ∈ coeffSpace N, ∃ θ ∈ isotypic b A, ∀ g, θ.val g = w.val (g⁻¹ * g₁) :=
    fun w hw ↦ by
      induction hw using Submodule.span_induction with
      | mem w hw =>
        obtain ⟨p, rfl⟩ := hw
        refine ⟨∑ c, D₀ g₁ c p.2 • coeffInv D₀ p.1 c, Submodule.sum_mem _ fun c _ ↦
          Submodule.smul_mem _ _ (coeffInv_mem_isotypic hb φ _ _), fun g ↦ ?_⟩
        rw [sum_smul_apply, coeff_apply, map_mul, Matrix.mul_apply]
        exact Finset.sum_congr rfl fun c _ ↦ mul_comm _ _
      | zero => exact ⟨0, zero_mem _, fun g ↦ rfl⟩
      | add x y _ _ hx hy =>
        obtain ⟨θ, hθ, h2⟩ := hx
        obtain ⟨θ', hθ', h3⟩ := hy
        exact ⟨θ + θ', add_mem hθ hθ', fun g ↦ by rw [add_apply, add_apply, h2, h3]⟩
      | smul r x _ hx =>
        obtain ⟨θ, hθ, h2⟩ := hx
        exact ⟨r • θ, Submodule.smul_mem _ _ hθ, fun g ↦ by rw [smul_apply, smul_apply, h2]⟩
  have h3 : ∀ t, ∃ θ ∈ isotypic b A, ∀ g, θ.val g = evalTensor 1 (g⁻¹ * g₁) (tensorIncl p q t) :=
      fun t ↦ by
    induction t using TensorProduct.induction_on with
    | zero => exact ⟨0, zero_mem _, fun g ↦ by rw [LinearMap.map_zero, LinearMap.map_zero]; rfl⟩
    | tmul f w =>
      obtain ⟨θ, hθ, h4⟩ := h2 w.val (hq w.2)
      exact ⟨f.val.val 1 • θ, Submodule.smul_mem _ _ hθ, fun g ↦ by rw [smul_apply, h4]; rfl⟩
    | add x y hx hy =>
      obtain ⟨θ, hθ, h2⟩ := hx
      obtain ⟨θ', hθ', h3⟩ := hy
      exact ⟨θ + θ', add_mem hθ hθ', fun g ↦ by
        rw [LinearMap.map_add, LinearMap.map_add, ← h2, ← h3]; rfl⟩
  obtain ⟨θ, hθ, h4⟩ := h1 t
  obtain ⟨θ', hθ', h5⟩ := h3 t
  have h6 : θ = θ' := ext fun g ↦ by
    rw [h4, h5, ← hinv g (g⁻¹ * g₁), mul_inv_cancel_left]
  have h7 : θ ≠ 0 := fun h ↦ hg (by rw [← h4, h]; rfl)
  obtain ⟨k, hk⟩ : ∃ k, b.repr θ k ≠ 0 := by
    by_contra! h
    exact h7 (b.repr.map_eq_zero_iff.1 (Finsupp.ext h))
  let _ : MeasurableSpace (specialUnitaryGroup (Fin N) ℂ) := borel _
  have : BorelSpace (specialUnitaryGroup (Fin N) ℂ) := ⟨rfl⟩
  rw [← mem_isotypic_iff.1 hθ k hk, mem_isotypic_iff.1 (h6 ▸ hθ') k hk]

instance : Nontrivial (coeffSpace N) := ⟨⟨⟨coeff D₀ 0 0, Submodule.subset_span ⟨(0, 0), rfl⟩⟩, 0,
    fun h ↦ by
      have h1 := congrArg (fun f : Space D₀ ↦ f.val 1) (congrArg Subtype.val h)
      have h2 : (coeff D₀ (0 : Fin N) 0).val 1 = 1 := by simp
      rw [h2] at h1
      exact one_ne_zero h1⟩⟩

omit [NeZero N] in
theorem casimir_of_mem_coeffSpace [Nonempty (Fin N)] {κ : Type*} [Fintype κ] [DecidableEq κ]
    {T : κ → lieAlgebra D₀} (hT : IsColourBasis T) :
    ∀ f ∈ coeffSpace N, casimir T f = ((fundamentalCasimir (Fin N) : ℝ) : ℂ) • f := by
  have h1 : coeffSpace N ≤ (casimir T).eigenspace ((fundamentalCasimir (Fin N) : ℝ) : ℂ) :=
    Submodule.span_le.2 (by
      rintro _ ⟨p, rfl⟩
      exact Module.End.mem_eigenspace_iff.2
        (casimir_coeff_of_eq_smul hT.sum_mul_self_eq_fundamentalCasimir _ _))
  exact fun f hf ↦ Module.End.mem_eigenspace_iff.1 (h1 hf)

theorem leftHom_centre_of_mem_coeffSpace (hz₀ : D₀ z₀ = rootN N • 1) :
    ∀ f ∈ coeffSpace N, leftHom D₀ z₀ f = (rootN N)⁻¹ • f := by
  have h1 : coeffSpace N ≤ (leftHom D₀ z₀).eigenspace (rootN N)⁻¹ := Submodule.span_le.2 (by
    rintro _ ⟨p, rfl⟩
    refine Module.End.mem_eigenspace_iff.2 ?_
    rw [leftHom_apply, leftTranslate_coeff, apply_centre_inv hz₀]
    simp [Matrix.one_apply, ite_smul])
  exact fun f hf ↦ Module.End.mem_eigenspace_iff.1 (h1 hf)

theorem casimir_of_mem_isotypic {ι : Type*} {d : ι → Type*} [∀ J, Fintype (d J)]
    {b : Module.Basis (Σ J, d J × d J) ℂ (Space D₀)} {κ : Type*} [Fintype κ]
    {T : κ → lieAlgebra D₀} {C : ι → ℝ} (hC : ∀ k, casimir T (b k) = (C k.1 : ℂ) • b k) {J : ι}
    (hJ : C J = fundamentalCasimir (Fin N)) :
    ∀ f ∈ isotypic b J, casimir T f = ((fundamentalCasimir (Fin N) : ℝ) : ℂ) • f := by
  have h1 : isotypic b J ≤ (casimir T).eigenspace ((fundamentalCasimir (Fin N) : ℝ) : ℂ) :=
    Submodule.span_le.2 (by
      rintro _ ⟨k, hk, rfl⟩
      refine Module.End.mem_eigenspace_iff.2 ?_
      rw [hC, show k.1 = J from hk, hJ])
  exact fun f hf ↦ Module.End.mem_eigenspace_iff.1 (h1 hf)

theorem leftHom_centre_of_mem_isotypic {ι : Type*} {d : ι → Type*} [∀ J, Fintype (d J)]
    [∀ J, DecidableEq (d J)] {R : IrrepFamily (specialUnitaryGroup (Fin N) ℂ) d}
    {b : Module.Basis (Σ J, d J × d J) ℂ (Space D₀)} (hb : IsIrrepBasis R b) {J : ι}
    (hz : R.rep J z₀ = rootN N • 1) : ∀ f ∈ isotypic b J, leftHom D₀ z₀ f = rootN N • f := by
  let _ : MeasurableSpace (specialUnitaryGroup (Fin N) ℂ) := borel _
  have : BorelSpace (specialUnitaryGroup (Fin N) ℂ) := ⟨rfl⟩
  have h1 : isotypic b J ≤ (leftHom D₀ z₀).eigenspace (rootN N) := Submodule.span_le.2 (by
    rintro _ ⟨⟨J', a, c⟩, hk, rfl⟩
    obtain rfl : J' = J := hk
    refine Module.End.mem_eigenspace_iff.2 ?_
    rw [hb.leftHom_apply, hz]
    simp [Matrix.one_apply, ite_smul])
  exact fun f hf ↦ Module.End.mem_eigenspace_iff.1 (h1 hf)

theorem eq_fundamental_of_spaces (hN : 2 ≤ N) {ι : Type*} {d : ι → Type*}
    [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)]
    {R : IrrepFamily (specialUnitaryGroup (Fin N) ℂ) d}
    {b : Module.Basis (Σ J, d J × d J) ℂ (Space D₀)} (hb : IsIrrepBasis R b) {κ : Type*} [Fintype κ]
    [DecidableEq κ] {T : κ → lieAlgebra D₀} (hT : IsColourBasis T) {A J : ι}
    (φ : (mulVecRepresentation D₀).Equiv (mulVecRepresentation (R.rep A)))
    (hz₀ : D₀ z₀ = rootN N • 1) {p q : Submodule ℂ (Space D₀)} [FiniteDimensional ℂ p]
    [FiniteDimensional ℂ q] [Nontrivial q] (hp : p ≤ isotypic b J) (hq : q ≤ coeffSpace N)
    (hA : ∀ i j, ∀ f ∈ p, leftGen D₀ (tracelessUnit i j) f ∈ p)
    (hB : ∀ i j, ∀ f ∈ q, leftGen D₀ (tracelessUnit i j) f ∈ q)
    (hcasA : ∀ f ∈ p, casimir T f = ((fundamentalCasimir (Fin N) : ℝ) : ℂ) • f)
    (hcasB : ∀ f ∈ q, casimir T f = ((fundamentalCasimir (Fin N) : ℝ) : ℂ) • f)
    (hzA : ∀ f ∈ p, leftHom D₀ z₀ f = rootN N • f)
    (hzB : ∀ f ∈ q, leftHom D₀ z₀ f = (rootN N)⁻¹ • f) {f₀ : Space D₀} (hf₀ : f₀ ∈ p)
    (hf₀' : f₀ ≠ 0) : J = A := by
  have : Nontrivial p := ⟨⟨⟨f₀, hf₀⟩, 0, fun h ↦ hf₀' (congrArg Subtype.val h)⟩⟩
  obtain ⟨t, ht0, ht⟩ := exists_invariant_tensor_functions hN hT hz₀ hA hB hcasA hcasB hzA hzB
  exact eq_fundamental_of_tensor hb φ hp hq ht0 fun g h ↦ evalTensor_mul_left hT ht g h

/-- **The fundamental representation is determined by its Casimir number and its triality.** Let
`N ≥ 2`, and let `A` be the member of a complete family of irreducible representations of `SU(N)`
that is equivalent to the defining one. A member `J` with the electric energy `C_F` on which the
central element `z = e^{2πi/N} 1` acts by `e^{2πi/N}` is `A`. -/
theorem eq_fundamental_of_casimir_eq (hN : 2 ≤ N) {ι : Type*} {d : ι → Type*}
    [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)]
    {R : IrrepFamily (specialUnitaryGroup (Fin N) ℂ) d}
    {b : Module.Basis (Σ J, d J × d J) ℂ (Space D₀)} (hb : IsIrrepBasis R b) {κ : Type*} [Fintype κ]
    [DecidableEq κ] {T : κ → lieAlgebra D₀} (hT : IsColourBasis T) {C : ι → ℝ}
    (hC : ∀ k, casimir T (b k) = (C k.1 : ℂ) • b k) {A J : ι}
    (φ : (mulVecRepresentation D₀).Equiv (mulVecRepresentation (R.rep A)))
    (hJ : C J = fundamentalCasimir (Fin N)) (hz₀ : D₀ z₀ = rootN N • 1)
    (hz : R.rep J z₀ = rootN N • 1) : J = A := by
  let _ : MeasurableSpace (specialUnitaryGroup (Fin N) ℂ) := borel _
  have : BorelSpace (specialUnitaryGroup (Fin N) ℂ) := ⟨rfl⟩
  obtain ⟨x₀⟩ := nonempty_of_isIrreducible _ (R.irreducible J)
  refine eq_fundamental_of_spaces hN hb hT φ hz₀ (p := isotypic b J) (q := coeffSpace N) le_rfl
    le_rfl (fun i j f hf ↦ leftGen_mem_isotypic hb _ hf)
    (fun i j f hf ↦ leftGen_mem_coeffSpace _ hf)
    (casimir_of_mem_isotypic hC hJ) (casimir_of_mem_coeffSpace hT)
    (leftHom_centre_of_mem_isotypic hb hz) (leftHom_centre_of_mem_coeffSpace hz₀)
    (basis_mem_isotypic ⟨J, x₀, x₀⟩) (b.ne_zero _)

end RepFunctions

end LGT

end
