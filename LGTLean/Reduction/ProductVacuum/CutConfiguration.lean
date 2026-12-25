/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ConfigurationSpace
import LGTLean.Reduction.ProductVacuum.OperatorNorm
import LGTLean.Reduction.ProductVacuum.Subsystem

/-!
# Local operators of an infinite system on the states of a finite one

Let the sites of a finite system `F` be sites of a system `E`, finite or infinite, by an injective
map `σ`, let every site have the basis `κ`, finite or infinite, with the vacuum `o`, and let `s` be
a finite subset of `κ` that contains `o`. A configuration of the states in `s` on `F` is extended by
the vacuum to a configuration on `E` (`LGT.ProductVacuum.cutConfig`). The matrix `compressMatrix
(cutConfig σ s o) O` of a bounded operator `O` of the system `E` on these configurations has the
following properties.

* It is supported on the sites of `F` in `A`, if `O` is an operator on the sites of `A`
  (`LGT.ProductVacuum.compressMatrix_mem_supportedOperators`).
* It is multiplicative for operators on disjoint sets of sites
  (`LGT.ProductVacuum.compressMatrix_mul`).
* Its norm for the block norm with exponent two is at most `2^{|A|/2} ‖O‖`
  (`LGT.ProductVacuum.blockOpNorm_compressMatrix_le`).
* The matrix of a part of the system is a submatrix
  (`LGT.ProductVacuum.compressMatrix_submatrix_extend`).
-/

open ManyBody
open scoped ENNReal Matrix Matrix.Norms.L2Operator

noncomputable section

namespace LGT

namespace ProductVacuum

variable {E F F' κ : Type*} (σ : F ↪ E) (s : Finset κ) (o : s)

/-- **The configurations of states in `s` on the sites of `F`**, extended by the vacuum. -/
def cutConfig : (F → s) ↪ (E → κ) :=
  ⟨fun y ↦ extend (X := fun _ ↦ κ) (fun _ ↦ (o : κ)) σ fun f ↦ (y f : κ), fun _ _ h ↦
    funext fun f ↦ Subtype.ext (congrFun (extend_injective _ _ h) f)⟩

@[simp]
theorem cutConfig_apply (y : F → s) (f : F) : cutConfig σ s o y (σ f) = y f :=
  extend_apply (X := fun _ ↦ κ) (fun _ ↦ (o : κ)) σ (fun f ↦ (y f : κ)) f

theorem cutConfig_of_notMem (y : F → s) {e : E} (h : ∀ f, σ f ≠ e) : cutConfig σ s o y e = o :=
  extend_of_notMem (X := fun _ ↦ κ) (fun _ ↦ (o : κ)) σ (fun f ↦ (y f : κ)) h

theorem mem_range_cutConfig_iff {x : E → κ} : x ∈ Set.range (cutConfig σ s o) ↔
    (∀ f, x (σ f) ∈ s) ∧ ∀ e, (∀ f, σ f ≠ e) → x e = o := by
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨fun f ↦ by simp, fun e he ↦ cutConfig_of_notMem σ s o y he⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun f ↦ ⟨x (σ f), h1 f⟩, funext fun e ↦ ?_⟩
    by_cases he : ∃ f, σ f = e
    · obtain ⟨f, rfl⟩ := he
      rw [cutConfig_apply]
    · have he' : ∀ f, σ f ≠ e := by simpa using he
      rw [cutConfig_of_notMem σ s o _ he', h2 e he']

/-- The configurations of a part of the system. -/
theorem cutConfig_extend (τ : F' ↪ F) (y : F' → s) :
    cutConfig σ s o (extend (X := fun _ ↦ s) (fun _ ↦ o) τ y) = cutConfig (τ.trans σ) s o y := by
  funext e
  by_cases he : ∃ f, σ f = e
  · obtain ⟨f, rfl⟩ := he
    rw [cutConfig_apply]
    by_cases hf : ∃ f', τ f' = f
    · obtain ⟨f', rfl⟩ := hf
      rw [extend_apply]
      exact (cutConfig_apply (τ.trans σ) s o y f').symm
    · have hf' : ∀ f', τ f' ≠ f := by simpa using hf
      rw [extend_of_notMem _ _ _ hf', cutConfig_of_notMem]
      exact fun f' h ↦ hf' f' (σ.injective h)
  · have he' : ∀ f, σ f ≠ e := by simpa using he
    rw [cutConfig_of_notMem σ s o _ he', cutConfig_of_notMem]
    exact fun f' ↦ he' (τ f')

variable [Fintype F] (O : ConfigL2 E κ →L[ℂ] ConfigL2 E κ)

omit [Fintype F] in
/-- **The matrix of a part of the system is a submatrix.** -/
theorem compressMatrix_submatrix_extend (τ : F' ↪ F) :
    (compressMatrix (cutConfig σ s o) O).submatrix (extend (X := fun _ ↦ s) (fun _ ↦ o) τ)
        (extend (X := fun _ ↦ s) (fun _ ↦ o) τ) = compressMatrix (cutConfig (τ.trans σ) s o) O := by
  ext x y
  rw [Matrix.submatrix_apply, compressMatrix_apply, compressMatrix_apply, cutConfig_extend,
    cutConfig_extend]

variable {O}

/-- **The matrix of an operator on the sites of `A`** is supported on the sites of `F` in `A`. -/
theorem compressMatrix_mem_supportedOperators [DecidableEq F] [DecidableEq κ] {A : Finset E}
    (hO : O ∈ (configNet E κ).region A) :
    compressMatrix (cutConfig σ s o) O ∈
      supportedOperators (fun _ : F ↦ s) (A.preimage σ σ.injective.injOn) := by
  rw [mem_configNet_region_iff] at hO
  rw [mem_supportedOperators_iff]
  constructor
  · rintro x y ⟨f, hf, hne⟩
    refine hO.1 _ _ ⟨σ f, by simpa using hf, fun h ↦ hne (Subtype.ext ?_)⟩
    simpa using h
  · intro x y x' y' hx hy hxy hxy'
    have key : ∀ (B : Set E) (z z' : F → s), (∀ f, σ f ∈ B → z f = z' f) → ∀ e ∈ B,
        cutConfig σ s o z e = cutConfig σ s o z' e := fun B z z' h e he ↦ by
      by_cases hf : ∃ f, σ f = e
      · obtain ⟨f, rfl⟩ := hf
        rw [cutConfig_apply, cutConfig_apply, h f he]
      · have hf' : ∀ f, σ f ≠ e := by simpa using hf
        rw [cutConfig_of_notMem σ s o _ hf', cutConfig_of_notMem σ s o _ hf']
    exact hO.2 _ _ _ _ (key A _ _ fun f hf ↦ hx f (by simpa using hf))
      (key A _ _ fun f hf ↦ hy f (by simpa using hf))
      (key (A : Set E)ᶜ _ _ fun f hf ↦ hxy f (by simpa using hf))
      (key (A : Set E)ᶜ _ _ fun f hf ↦ hxy' f (by simpa using hf))

/-- **The matrices are multiplicative** for operators on disjoint sets of sites. -/
theorem compressMatrix_mul [DecidableEq F] {A A' : Finset E} (hA : Disjoint A A')
    {O' : ConfigL2 E κ →L[ℂ] ConfigL2 E κ} (hO : O ∈ (configNet E κ).region A)
    (hO' : O' ∈ (configNet E κ).region A') :
    compressMatrix (cutConfig σ s o) (O * O') =
      compressMatrix (cutConfig σ s o) O * compressMatrix (cutConfig σ s o) O' := by
  classical
  ext x y
  set x' := cutConfig σ s o x with hx'
  set y' := cutConfig σ s o y with hy'
  -- the only intermediate configuration
  set z : F → s := (A.preimage σ σ.injective.injOn).piecewise y x with hz
  have hzz : cutConfig σ s o z = A.piecewise y' x' := by
    funext e
    by_cases he : ∃ f, σ f = e
    · obtain ⟨f, rfl⟩ := he
      by_cases hf : σ f ∈ A <;> simp [hz, hx', hy', Finset.piecewise, hf]
    · have he' : ∀ f, σ f ≠ e := by simpa using he
      by_cases hf : e ∈ A <;>
        simp [hx', hy', Finset.piecewise, hf, cutConfig_of_notMem σ s o _ he']
  have h1 := configNet_mul_apply hA hO hO' x' y'
  rw [compressMatrix_apply, Matrix.mul_apply]
  refine h1.trans ?_
  rw [Finset.sum_eq_single z]
  · rw [compressMatrix_apply, compressMatrix_apply, hzz]
  · intro w _ hw
    rw [compressMatrix_apply, compressMatrix_apply]
    rw [mem_configNet_region_iff] at hO hO'
    obtain ⟨f, hf⟩ := Function.ne_iff.1 hw
    by_cases hfA : σ f ∈ A
    · have h2 : z f = y f := by simp [hz, hfA]
      rw [hO'.1 _ _ ⟨σ f, Finset.disjoint_left.1 hA hfA, fun h ↦ hf ?_⟩, mul_zero]
      rw [h2]
      exact Subtype.ext (by simpa using h)
    · have h2 : z f = x f := by simp [hz, hfA]
      rw [hO.1 _ _ ⟨σ f, hfA, fun h ↦ hf ?_⟩, zero_mul]
      rw [h2]
      exact Subtype.ext (by simpa using h.symm)
  · exact fun h ↦ absurd (Finset.mem_univ z) h

/-- **The norm for the block norm with exponent two.** -/
theorem blockOpNorm_compressMatrix_le [DecidableEq F] [DecidableEq κ] {A : Finset E}
    (hO : O ∈ (configNet E κ).region A) :
    blockOpNorm 2 (fun _ : F ↦ o) (ofMatrix (compressMatrix (cutConfig σ s o) O)) ≤
      √2 ^ A.card * ‖O‖ := by
  refine blockOpNorm_le 2 _ (by positivity) fun f ↦ ?_
  have h1 := blockNorm_two_mulVec_le (fun _ : F ↦ o)
    (isLocal_of_mem_supportedOperators
      (compressMatrix_mem_supportedOperators σ s o hO)).excited_iff (k := A.card) ?_
    (norm_compressMatrix_le (cutConfig σ s o) O) (WithLp.ofLp f)
  · refine le_trans (le_of_eq (congrArg _ (funext fun x ↦ ?_))) h1
    rw [ofMatrix_apply]
  · rw [← Finset.card_map σ]
    refine Finset.card_le_card fun e he ↦ ?_
    obtain ⟨f, hf, rfl⟩ := Finset.mem_map.1 he
    simpa using hf

end ProductVacuum

end LGT

end
