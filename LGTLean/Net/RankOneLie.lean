/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.Lie.Subalgebra
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing

/-!
# Lie algebras of matrices that contain two elements of rank one

Let `𝔤` be a Lie algebra of operators on a finite-dimensional space `V`, and let `a, b ∈ V` and
the functionals `α, β` be dual to each other. Let `𝔤` contain the operators `a ⊗ β` and `b ⊗ α` of
rank one and an operator `M` with the eigenvectors `a` and `b`. Suppose that `𝔤` contains
operators `T`, each of which either has `a, b, α, β` as eigenvectors or moves them to vectors
which `M` separates from them, that no proper subspace invariant under these operators contains
`a` and `b`, and that no proper subspace of functionals invariant under their transposes contains
`α` and `β`. Then `𝔤` contains every operator of trace zero
(`ManyBody.RankOneLie.Data.mem_of_trace_eq_zero`).

This is a criterion for the controllability of a quantum system; it replaces the
classification of the irreducible Lie algebras that contain an operator of rank one.

The file mentions no gauge theory and is to be moved to QICLean.
-/

attribute [local instance 100] LieRing.ofAssociativeRing

open Module

noncomputable section

namespace ManyBody.RankOneLie

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The operator `v ⊗ f` of rank one, `x ↦ f(x) v`. -/
def ket (v : V) (f : Dual ℂ V) : End ℂ V :=
  f.smulRight v

@[simp]
theorem ket_apply (v : V) (f : Dual ℂ V) (x : V) : ket v f x = f x • v :=
  rfl

theorem ket_lie_ket (v w : V) (f g : Dual ℂ V) :
    ⁅ket v f, ket w g⁆ = f w • ket v g - g v • ket w f := by
  refine LinearMap.ext fun x ↦ ?_
  simp only [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, ket_apply, map_smul,
    LinearMap.smul_apply]
  module

theorem lie_ket (T : End ℂ V) (v : V) (f : Dual ℂ V) :
    ⁅T, ket v f⁆ = ket (T v) f - ket v (f ∘ₗ T) := by
  refine LinearMap.ext fun x ↦ ?_
  simp [Ring.lie_def]

theorem ket_add_left (v w : V) (f : Dual ℂ V) : ket (v + w) f = ket v f + ket w f :=
  LinearMap.ext fun x ↦ by simp

theorem ket_smul_left (r : ℂ) (v : V) (f : Dual ℂ V) : ket (r • v) f = r • ket v f :=
  LinearMap.ext fun x ↦ smul_comm (f x) r v

theorem ket_add_right (v : V) (f g : Dual ℂ V) : ket v (f + g) = ket v f + ket v g :=
  LinearMap.ext fun x ↦ by simp [add_smul]

theorem ket_smul_right (r : ℂ) (v : V) (f : Dual ℂ V) : ket v (r • f) = r • ket v f :=
  LinearMap.ext fun x ↦ by simp [mul_smul]

/-- An operator with the eigenvectors `a, b, α, β`. -/
structure Fixes (a b : V) (α β : Dual ℂ V) (T : End ℂ V) : Prop where
  left : ∃ r : ℂ, T a = r • a ∧ α ∘ₗ T = r • α
  right : ∃ r : ℂ, T b = r • b ∧ β ∘ₗ T = r • β

/-- An operator that moves `a, b, α, β` out of their span, to eigenvectors of `M` with the
eigenvalue `ν`. -/
structure Moves (a b : V) (α β : Dual ℂ V) (M : End ℂ V) (ν : ℂ) (T : End ℂ V) : Prop where
  aa : α (T a) = 0
  ba : β (T a) = 0
  ab : α (T b) = 0
  bb : β (T b) = 0
  left : M (T a) = ν • T a
  right : M (T b) = ν • T b
  left' : (α ∘ₗ T) ∘ₗ M = ν • (α ∘ₗ T)
  right' : (β ∘ₗ T) ∘ₗ M = ν • (β ∘ₗ T)

/-- The hypotheses of the criterion. -/
structure Data (𝔤 : LieSubalgebra ℂ (End ℂ V)) (a b : V) (α β : Dual ℂ V) (M : End ℂ V)
    (μ ν : ℂ) (S : Set (End ℂ V)) : Prop where
  aa : α a = 1
  ab : α b = 0
  ba : β a = 0
  bb : β b = 1
  ket_ab : ket a β ∈ 𝔤
  ket_ba : ket b α ∈ 𝔤
  mem_M : M ∈ 𝔤
  Ma : M a = μ • a
  Mb : M b = μ • b
  Ma' : α ∘ₗ M = μ • α
  Mb' : β ∘ₗ M = μ • β
  ne : μ ≠ ν
  mem : ∀ T ∈ S, T ∈ 𝔤
  cases : ∀ T ∈ S, Fixes a b α β T ∨ Moves a b α β M ν T
  span : ∀ U : Submodule ℂ V, a ∈ U → b ∈ U → (∀ T ∈ S, ∀ v ∈ U, T v ∈ U) → U = ⊤

variable {𝔤 : LieSubalgebra ℂ (End ℂ V)} {a b : V} {α β : Dual ℂ V} {M : End ℂ V} {μ ν : ℂ}
  {S : Set (End ℂ V)}

namespace Data

variable (D : Data 𝔤 a b α β M μ ν S)

include D

/-- `M` separates the two terms of `[T, a ⊗ β]`. -/
theorem separate {T : End ℂ V} (hT : T ∈ 𝔤) {v : V} {f : Dual ℂ V} (hv : M v = μ • v)
    (hf : f ∘ₗ M = μ • f) (h1 : M (T v) = ν • T v) (h2 : (f ∘ₗ T) ∘ₗ M = ν • (f ∘ₗ T))
    (h : ket v f ∈ 𝔤) : ket (T v) f ∈ 𝔤 ∧ ket v (f ∘ₗ T) ∈ 𝔤 := by
  have e1 := 𝔤.lie_mem hT h
  have e2 := 𝔤.lie_mem D.mem_M e1
  rw [lie_ket] at e1 e2
  rw [lie_sub, lie_ket, lie_ket, h1, h2, hv, hf, ket_smul_left, ket_smul_left, ket_smul_right,
    ket_smul_right] at e2
  have hn : μ - ν ≠ 0 := sub_ne_zero.2 D.ne
  have h3 : ket (T v) f + ket v (f ∘ₗ T) ∈ 𝔤 := by
    have h4 := 𝔤.smul_mem (-(μ - ν)⁻¹) e2
    convert h4 using 1
    have h5 : ν • ket (T v) f - μ • ket (T v) f - (μ • ket v (f ∘ₗ T) - ν • ket v (f ∘ₗ T)) =
        (-(μ - ν)) • (ket (T v) f + ket v (f ∘ₗ T)) := by module
    rw [h5, smul_smul, neg_mul_neg, inv_mul_cancel₀ hn, one_smul]
  constructor
  · have h4 := 𝔤.smul_mem (1 / 2) (𝔤.add_mem h3 e1)
    convert h4 using 1
    module
  · have h4 := 𝔤.smul_mem (1 / 2) (𝔤.sub_mem h3 e1)
    convert h4 using 1
    module

theorem ket_diff : ket a α - ket b β ∈ 𝔤 := by
  have h := 𝔤.lie_mem D.ket_ab D.ket_ba
  rwa [ket_lie_ket, D.bb, D.aa, one_smul, one_smul] at h

/-- Every `v` with `α(v) = β(v) = 0` gives elements `v ⊗ α` and `v ⊗ β`. -/
theorem ket_mem {v : V} (h1 : α v = 0) (h2 : β v = 0) : ket v α ∈ 𝔤 ∧ ket v β ∈ 𝔤 := by
  -- the vectors whose part outside the span of `a` and `b` has this property
  let p : V →ₗ[ℂ] V := LinearMap.id - ket a α - ket b β
  have hp : ∀ x, p x = x - α x • a - β x • b := fun x ↦ rfl
  let U : Submodule ℂ V :=
    { carrier := {x | ket (p x) α ∈ 𝔤 ∧ ket (p x) β ∈ 𝔤}
      add_mem' := fun {x y} hx hy ↦ by
        simp only [Set.mem_ofPred_eq, map_add, ket_add_left]
        exact ⟨𝔤.add_mem hx.1 hy.1, 𝔤.add_mem hx.2 hy.2⟩
      zero_mem' := by
        have h0 : ∀ f : Dual ℂ V, ket (0 : V) f = 0 := fun f ↦ LinearMap.ext fun x ↦ by simp
        simp only [Set.mem_ofPred_eq, map_zero, h0]
        exact ⟨𝔤.zero_mem, 𝔤.zero_mem⟩
      smul_mem' := fun r x hx ↦ by
        simp only [Set.mem_ofPred_eq, map_smul, ket_smul_left]
        exact ⟨𝔤.smul_mem r hx.1, 𝔤.smul_mem r hx.2⟩ }
  have h0 : ∀ f : Dual ℂ V, ket (0 : V) f = 0 := fun f ↦ LinearMap.ext fun x ↦ by simp
  have mk : ∀ x, ket (p x) α ∈ 𝔤 → x ∈ U := fun x hx ↦ by
    refine ⟨hx, ?_⟩
    have h := 𝔤.lie_mem hx D.ket_ab
    have h3 : β (p x) = 0 := by rw [hp]; simp [D.ba, D.bb]
    rwa [ket_lie_ket, D.aa, h3, one_smul, zero_smul, sub_zero] at h
  have hU : U = ⊤ := by
    have ha : a ∈ U := mk a (by
      rw [show p a = 0 by rw [hp]; simp [D.aa, D.ba], h0]; exact 𝔤.zero_mem)
    have hb : b ∈ U := mk b (by
      rw [show p b = 0 by rw [hp]; simp [D.ab, D.bb], h0]; exact 𝔤.zero_mem)
    refine D.span U ha hb fun T hT x hx ↦ ?_
    have hT' := D.mem T hT
    -- it is enough to treat `a`, `b` and the vectors with `p x = x`
    have hd : x = p x + α x • a + β x • b := by rw [hp]; module
    have hTa : T a ∈ U := by
      rcases D.cases T hT with hF | hM
      · obtain ⟨r, hr, -⟩ := hF.left
        rw [hr]; exact U.smul_mem r ha
      · have h := (D.separate hT' D.Ma D.Mb' hM.left hM.right' D.ket_ab).1
        have h3 := 𝔤.lie_mem h D.ket_ba
        rw [ket_lie_ket, D.bb, hM.aa, one_smul, zero_smul, sub_zero] at h3
        refine mk _ ?_
        rwa [show p (T a) = T a by rw [hp, hM.aa, hM.ba]; simp]
    have hTb : T b ∈ U := by
      rcases D.cases T hT with hF | hM
      · obtain ⟨r, hr, -⟩ := hF.right
        rw [hr]; exact U.smul_mem r hb
      · have h := (D.separate hT' D.Mb D.Ma' hM.right hM.left' D.ket_ba).1
        refine mk _ ?_
        rwa [show p (T b) = T b by rw [hp, hM.ab, hM.bb]; simp]
    have hTp : T (p x) ∈ U := by
      set y := p x with hy
      have hy1 : α y = 0 := by rw [hy, hp]; simp [D.aa, D.ab]
      have hyα : ket y α ∈ 𝔤 := hx.1
      refine mk _ ?_
      have h3 := 𝔤.lie_mem hT' hyα
      rw [lie_ket] at h3
      have h5 := 𝔤.smul_mem (β (T y)) D.ket_ba
      rcases D.cases T hT with hF | hM
      · obtain ⟨r, -, hr⟩ := hF.left
        have h6 : α (T y) = 0 := by
          have := LinearMap.congr_fun hr y
          simpa [hy1] using this
        rw [hr, ket_smul_right] at h3
        have h7 := 𝔤.sub_mem (𝔤.add_mem h3 (𝔤.smul_mem r hyα)) h5
        convert h7 using 1
        rw [hp, h6]
        refine LinearMap.ext fun z ↦ ?_
        simp
        module
      · have h8 : ket a (α ∘ₗ T) ∈ 𝔤 := by
          have h := (D.separate hT' D.Mb D.Ma' hM.right hM.left' D.ket_ba).2
          have h9 := 𝔤.lie_mem D.ket_ab h
          have h10 : (α ∘ₗ T) a = 0 := hM.aa
          rwa [ket_lie_ket, D.bb, h10, one_smul, zero_smul, sub_zero] at h9
        have h9 := 𝔤.lie_mem hyα h8
        rw [ket_lie_ket, D.aa, one_smul] at h9
        have h7 := 𝔤.sub_mem (𝔤.add_mem h3 h9) h5
        convert h7 using 1
        rw [hp]
        refine LinearMap.ext fun z ↦ ?_
        simp
        module
    rw [hd, map_add, map_add, map_smul, map_smul]
    exact U.add_mem (U.add_mem hTp (U.smul_mem _ hTa)) (U.smul_mem _ hTb)
  have hv : v ∈ U := hU ▸ Submodule.mem_top
  have h3 : p v = v := by rw [hp, h1, h2]; simp
  have h4 : ket (p v) α ∈ 𝔤 ∧ ket (p v) β ∈ 𝔤 := hv
  rwa [h3] at h4

end Data

/-! ### The transposed operators -/

/-- `T ↦ -Tᵗ` as a homomorphism of Lie algebras. -/
def negDual : End ℂ V →ₗ⁅ℂ⁆ End ℂ (Dual ℂ V) where
  toFun T := -T.dualMap
  map_add' T T' := LinearMap.ext fun f ↦ LinearMap.ext fun x ↦ by simp; ring
  map_smul' r T := LinearMap.ext fun f ↦ LinearMap.ext fun x ↦ by simp
  map_lie' {T T'} := LinearMap.ext fun f ↦ LinearMap.ext fun x ↦ by simp [Ring.lie_def]

theorem negDual_injective : Function.Injective (negDual (V := V)) := by
  intro T T' h
  refine LinearMap.ext fun x ↦ ?_
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro f
  have h1 := LinearMap.congr_fun (LinearMap.congr_fun h f) x
  change -(f (T x)) = -(f (T' x)) at h1
  rw [map_sub, neg_inj.1 h1, sub_self]

theorem mem_of_dualMap_mem {T : End ℂ V} (h : T.dualMap ∈ 𝔤.map negDual) : T ∈ 𝔤 := by
  obtain ⟨T', hT', h1⟩ := h
  have h2 : T = -T' := by
    refine negDual_injective ?_
    rw [map_neg]
    change -T.dualMap = -(negDual T')
    exact congrArg Neg.neg h1.symm
  rw [h2]
  exact 𝔤.neg_mem hT'

theorem dualMap_mem {T : End ℂ V} (h : T ∈ 𝔤) : T.dualMap ∈ 𝔤.map negDual :=
  ⟨-T, 𝔤.neg_mem h, by change negDual (-T) = _; rw [map_neg]; exact neg_neg _⟩

theorem dualMap_ket (v : V) (f : Dual ℂ V) :
    (ket v f).dualMap = ket f (Dual.eval ℂ V v) :=
  LinearMap.ext fun g ↦ LinearMap.ext fun x ↦ by
    change g (f x • v) = g v * f x
    rw [map_smul, smul_eq_mul, mul_comm]

/-- The data for the dual space. -/
theorem Data.dual (D : Data 𝔤 a b α β M μ ν S)
    (cospan : ∀ U : Submodule ℂ (Dual ℂ V), α ∈ U → β ∈ U →
      (∀ T ∈ S, ∀ f ∈ U, f ∘ₗ T ∈ U) → U = ⊤) :
    Data (𝔤.map negDual) α β (Dual.eval ℂ V a) (Dual.eval ℂ V b) M.dualMap μ ν
      ((fun T ↦ T.dualMap) '' S) where
  aa := D.aa
  ab := D.ba
  ba := D.ab
  bb := D.bb
  ket_ab := dualMap_ket b α ▸ dualMap_mem D.ket_ba
  ket_ba := dualMap_ket a β ▸ dualMap_mem D.ket_ab
  mem_M := dualMap_mem D.mem_M
  Ma := D.Ma'
  Mb := D.Mb'
  Ma' := LinearMap.ext fun f ↦ by
    change f (M a) = μ * f a
    rw [D.Ma, map_smul, smul_eq_mul]
  Mb' := LinearMap.ext fun f ↦ by
    change f (M b) = μ * f b
    rw [D.Mb, map_smul, smul_eq_mul]
  ne := D.ne
  mem := by
    rintro _ ⟨T, hT, rfl⟩
    exact dualMap_mem (D.mem T hT)
  cases := by
    rintro _ ⟨T, hT, rfl⟩
    rcases D.cases T hT with hF | hM
    · left
      obtain ⟨r, h1, h2⟩ := hF.left
      obtain ⟨r', h1', h2'⟩ := hF.right
      refine ⟨⟨r, h2, LinearMap.ext fun f ↦ ?_⟩, ⟨r', h2', LinearMap.ext fun f ↦ ?_⟩⟩
      · change f (T a) = r * f a
        rw [h1, map_smul, smul_eq_mul]
      · change f (T b) = r' * f b
        rw [h1', map_smul, smul_eq_mul]
    · right
      refine ⟨hM.aa, hM.ab, hM.ba, hM.bb, hM.left', hM.right', LinearMap.ext fun f ↦ ?_,
        LinearMap.ext fun f ↦ ?_⟩
      · change f (M (T a)) = ν * f (T a)
        rw [hM.left, map_smul, smul_eq_mul]
      · change f (M (T b)) = ν * f (T b)
        rw [hM.right, map_smul, smul_eq_mul]
  span U h1 h2 h3 := cospan U h1 h2 fun T hT f hf ↦ h3 _ ⟨T, hT, rfl⟩ f hf

/-- **The criterion.** Under the hypotheses of `ManyBody.RankOneLie.Data`, and if no proper subspace
of functionals that contains `α, β` is invariant, `𝔤` contains every operator of trace zero. -/
theorem Data.mem_of_trace_eq_zero [FiniteDimensional ℂ V] (D : Data 𝔤 a b α β M μ ν S)
    (cospan : ∀ U : Submodule ℂ (Dual ℂ V), α ∈ U → β ∈ U →
      (∀ T ∈ S, ∀ f ∈ U, f ∘ₗ T ∈ U) → U = ⊤)
    {X : End ℂ V} (hX : LinearMap.trace ℂ V X = 0) : X ∈ 𝔤 := by
  have h1 : ∀ v, α v = 0 → ket v α ∈ 𝔤 := by
    intro v hv
    have h := (D.ket_mem (v := v - β v • b) (by simp [hv, D.ab]) (by simp [D.bb])).1
    have h2 := 𝔤.add_mem h (𝔤.smul_mem (β v) D.ket_ba)
    rwa [← ket_smul_left, ← ket_add_left, sub_add_cancel] at h2
  have h2 : ∀ f : Dual ℂ V, f a = 0 → ket a f ∈ 𝔤 := by
    intro f hf
    have h := ((D.dual cospan).ket_mem (v := f - f b • β) (by simp [hf, D.ba])
      (by simp [D.bb])).1
    have h3 : ket a (f - f b • β) ∈ 𝔤 := by
      refine mem_of_dualMap_mem ?_
      convert h using 1
      refine LinearMap.ext fun g ↦ LinearMap.ext fun x ↦ ?_
      change g ((f - f b • β) x • a) = g a * (f - f b • β) x
      rw [map_smul, smul_eq_mul, mul_comm]
    have h4 := 𝔤.add_mem h3 (𝔤.smul_mem (f b) D.ket_ab)
    rwa [← ket_smul_right, ← ket_add_right, sub_add_cancel] at h4
  have h3 : ∀ v f, ket v f - f v • ket a α ∈ 𝔤 := by
    intro v f
    have e1 := h1 (v - α v • a) (by simp [D.aa])
    have e2 := h2 (f - f a • α) (by simp [D.aa])
    have e3 := 𝔤.lie_mem e1 e2
    rw [ket_lie_ket, D.aa, one_smul] at e3
    have e4 := 𝔤.add_mem (𝔤.add_mem e3 (𝔤.smul_mem (f a) e1)) (𝔤.smul_mem (α v) e2)
    convert e4 using 1
    refine LinearMap.ext fun x ↦ ?_
    simp [D.aa]
    module
  let e := Module.finBasis ℂ V
  have h4 : X = ∑ i, ket (X (e i)) (e.coord i) := by
    refine e.ext fun j ↦ ?_
    simp [LinearMap.sum_apply, Finsupp.single_apply]
  have h5 : LinearMap.trace ℂ V X = ∑ i, e.coord i (X (e i)) := by
    rw [LinearMap.trace_eq_matrix_trace ℂ e, Matrix.trace]
    simp [LinearMap.toMatrix_apply]
  have h6 : X = ∑ i, (ket (X (e i)) (e.coord i) - e.coord i (X (e i)) • ket a α) := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_smul, ← h5, hX, zero_smul, sub_zero, ← h4]
  rw [h6]
  exact 𝔤.toSubmodule.sum_mem fun i _ ↦ h3 _ _

end ManyBody.RankOneLie
