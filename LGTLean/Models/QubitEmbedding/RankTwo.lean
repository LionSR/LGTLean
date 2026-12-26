/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.QubitEmbedding.SkewAdjoint
import Mathlib.LinearAlgebra.Trace

/-!
# Lie algebras generated from operators of rank two at a vector

Let `B` be a symmetric bilinear form on `E` and `e` a vector with `B(e, e) = 1`. For a vector `u`
and a sign `ε` let

  `R^ε_u = u B(e, ·) + ε e B(u, ·)` (`LGT.QubitEmbedding.rankTwo`).

For `ε = 1` it is symmetric for `B` and for `ε = -1` it is skew. If `A` is symmetric for `B`, with
`w = A e` orthogonal to `e`, then `[A, R^ε_u] + [R^ε_u, R⁺_w] = R^{-ε}_{A u}` for `u` orthogonal to
`e`, and to `w` if `ε = -1` (`LGT.QubitEmbedding.lie_rankTwo`). If a Lie algebra contains `R^ε_u`
for both signs and all `u` orthogonal to `e`, then it contains all operators of trace zero
(`LGT.QubitEmbedding.mem_of_trace_eq_zero`), for a nondegenerate form.

These statements mention no gauge theory and belong in QICLean.
-/

open Module

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LGT

namespace QubitEmbedding

variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E]

/-- The operator `R^ε_u = u B(e, ·) + ε e B(u, ·)`. -/
def rankTwo (B : LinearMap.BilinForm K E) (e : E) (ε : K) (u : E) : Module.End K E :=
  (B e).smulRight u + ε • (B u).smulRight e

variable {B : LinearMap.BilinForm K E} {e : E}

theorem rankTwo_apply (ε : K) (u f : E) :
    rankTwo B e ε u f = B e f • u + ε • B u f • e :=
  rfl

theorem rankTwo_add (ε : K) (u v : E) :
    rankTwo B e ε (u + v) = rankTwo B e ε u + rankTwo B e ε v :=
  LinearMap.ext fun f ↦ by
    simp only [rankTwo_apply, map_add, LinearMap.add_apply]
    module

theorem rankTwo_smul (ε r : K) (u : E) : rankTwo B e ε (r • u) = r • rankTwo B e ε u :=
  LinearMap.ext fun f ↦ by
    simp only [rankTwo_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
    module

/-- **The commutator with a symmetric operator** moves `u` to `A u` and changes the sign. -/
theorem lie_rankTwo (hs : ∀ x y, B x y = B y x) (he : B e e = 1) {A : Module.End K E}
    (hA : ∀ x y, B (A x) y = B x (A y)) {ε : K} {u : E} (hu : B e u = 0)
    (hw : B e (A e) = 0) (h : (ε - 1) * B u (A e) = 0) :
    ⁅A, rankTwo B e ε u⁆ + ⁅rankTwo B e ε u, rankTwo B e 1 (A e)⁆ =
      rankTwo B e (-ε) (A u) := by
  refine LinearMap.ext fun f ↦ ?_
  have h1 : B e (A f) = B (A e) f := (hA e f).symm
  have h2 : B u (A f) = B (A u) f := (hA u f).symm
  have h3 : ε * B u (A e) = B u (A e) := by linear_combination h
  have hw' : B (A e) e = 0 := by rw [hs, hw]
  simp only [Ring.lie_def, LinearMap.add_apply, LinearMap.sub_apply, mul_apply_eq_comp,
    rankTwo_apply, map_add, map_smul, hu, hw, he, h1, h2,
    hs (A e) u, hs u e, hw']
  match_scalars <;> first
    | ring1
    | linear_combination (B e f) * h3

/-- **Isolation of `R⁺`**: the commutator of a symmetric operator `A` with `A w = c e`, `A w' = 0`
and `w B(w', ·) - w' B(w, ·)` is `c R⁺_{w'}`. -/
theorem lie_antisymm {A : Module.End K E} (hA : ∀ x y, B (A x) y = B x (A y)) {w w' : E} {c : K}
    (hw : A w = c • e) (hw' : A w' = 0) :
    ⁅A, (B w').smulRight w - (B w).smulRight w'⁆ = c • rankTwo B e 1 w' := by
  refine LinearMap.ext fun f ↦ ?_
  have h1 : B w (A f) = c * B e f := by rw [← hA, hw, map_smul]; rfl
  have h2 : B w' (A f) = 0 := by rw [← hA, hw', map_zero]; rfl
  simp only [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smulRight_apply,
    map_sub, map_smul, h1, h2, hw, hw', LinearMap.smul_apply, rankTwo_apply]
  module

/-- **The change of sign**: `[[R⁻_u, R⁺_w], R⁺_w] = 3 B(u, w) R⁻_w` for `w` isotropic. -/
theorem lie_lie_rankTwo (hs : ∀ x y, B x y = B y x) (he : B e e = 1) {u w : E}
    (hu : B e u = 0) (hw : B e w = 0) (hww : B w w = 0) :
    ⁅⁅rankTwo B e (-1) u, rankTwo B e 1 w⁆, rankTwo B e 1 w⁆ =
      (3 * B u w) • rankTwo B e (-1) w := by
  refine LinearMap.ext fun f ↦ ?_
  simp only [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, rankTwo_apply, map_add,
    map_sub, map_smul, LinearMap.smul_apply, hu, hw, hww, he, hs u e, hs w e, hs w u]
  module

/-- **A Lie algebra that contains `R^±_u` for all `u` orthogonal to `e`** contains every operator
of trace zero. -/
theorem mem_of_trace_eq_zero [CharZero K] [FiniteDimensional K E] (hs : ∀ x y, B x y = B y x)
    (hn : ∀ x, (∀ y, B x y = 0) → x = 0) (he : B e e = 1)
    {𝔤 : LieSubalgebra K (Module.End K E)}
    (h1 : ∀ u, B e u = 0 → rankTwo B e 1 u ∈ 𝔤) (h2 : ∀ u, B e u = 0 → rankTwo B e (-1) u ∈ 𝔤)
    {T : Module.End K E} (hT : LinearMap.trace K E T = 0) : T ∈ 𝔤 := by
  have htr : ∀ x y, LinearMap.trace K E ((B y).smulRight x) = B y x := fun x y ↦ by
    simp
  -- the operators of the Lie algebra with trace zero
  let W : Submodule K (Module.End K E) := 𝔤.toSubmodule ⊓ LinearMap.ker (LinearMap.trace K E)
  have ha : ∀ u, B e u = 0 → (B e).smulRight u ∈ W := fun u hu ↦ by
    refine ⟨?_, LinearMap.mem_ker.2 (by rw [htr, hu])⟩
    have h : (B e).smulRight u = (2 : K)⁻¹ • (rankTwo B e 1 u + rankTwo B e (-1) u) := by
      refine LinearMap.ext fun f ↦ ?_
      simp only [LinearMap.smul_apply, LinearMap.add_apply, rankTwo_apply,
        LinearMap.smulRight_apply]
      match_scalars <;> field_simp <;> ring
    rw [h]
    exact 𝔤.smul_mem _ (add_mem (h1 u hu) (h2 u hu))
  have hb : ∀ u, B e u = 0 → (B u).smulRight e ∈ W := fun u hu ↦ by
    refine ⟨?_, LinearMap.mem_ker.2 (by rw [htr, hs, hu])⟩
    have h : (B u).smulRight e = (2 : K)⁻¹ • (rankTwo B e 1 u - rankTwo B e (-1) u) := by
      refine LinearMap.ext fun f ↦ ?_
      simp only [LinearMap.smul_apply, LinearMap.sub_apply, rankTwo_apply,
        LinearMap.smulRight_apply]
      match_scalars <;> field_simp <;> ring
    rw [h]
    exact 𝔤.smul_mem _ (sub_mem (h1 u hu) (h2 u hu))
  have hc : ∀ u v, B e u = 0 → B e v = 0 →
      (B v).smulRight u - B v u • (B e).smulRight e ∈ W := fun u v hu hv ↦ by
    have h : (B v).smulRight u - B v u • (B e).smulRight e =
        ⁅(B e).smulRight u, (B v).smulRight e⁆ := by
      refine LinearMap.ext fun f ↦ ?_
      simp only [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smulRight_apply,
        map_smul, LinearMap.smul_apply, he]
      module
    refine ⟨?_, LinearMap.mem_ker.2 (by rw [map_sub, map_smul, htr, htr, he]; simp)⟩
    rw [h]
    exact 𝔤.lie_mem (ha u hu).1 (hb v hv).1
  have hd : ∀ x y, (B y).smulRight x - B y x • (B e).smulRight e ∈ W := fun x y ↦ by
    have hx : B e (x - B e x • e) = 0 := by simp [he]
    have hy : B e (y - B e y • e) = 0 := by simp [he]
    have h := W.add_mem (W.add_mem (hc _ _ hx hy) (W.smul_mem (B e x) (hb _ hy)))
      (W.smul_mem (B e y) (ha _ hx))
    convert h using 1
    refine LinearMap.ext fun f ↦ ?_
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smulRight_apply, map_sub,
      map_smul, LinearMap.smul_apply, he, smul_eq_mul, hs y e]
    module
  have hnd : B.Nondegenerate := (LinearMap.IsRefl.nondegenerate_iff_separatingLeft
    (fun x y h ↦ by rw [hs, h])).2 hn
  let b := finBasis K E
  let c := LinearMap.BilinForm.dualBasis B hnd b
  have key : T = ∑ i, (B (c i)).smulRight (T (b i)) := b.ext fun j ↦ by
    simp [LinearMap.sum_apply, c, LinearMap.BilinForm.apply_dualBasis_left]
  have h0 : ∑ i, B (c i) (T (b i)) = 0 := by
    have := hT
    rw [key, map_sum] at this
    simpa only [htr] using this
  have h3 := W.sum_mem fun i (_ : i ∈ Finset.univ) ↦ hd (T (b i)) (c i)
  rw [Finset.sum_sub_distrib, ← key, ← Finset.sum_smul, h0, zero_smul, sub_zero] at h3
  exact h3.1

/-- An operator that is skew for a nondegenerate symmetric form has trace zero. -/
theorem trace_eq_zero_of_mem_skewAdjoint [IsAlgClosed K] [CharZero K] [FiniteDimensional K E]
    (hs : ∀ x y, B x y = B y x) (hn : ∀ x, (∀ y, B x y = 0) → x = 0) {A : Module.End K E}
    (hA : A ∈ skewAdjointLieSubalgebra B) : LinearMap.trace K E A = 0 := by
  obtain ⟨b, hb⟩ := exists_orthonormal_basis hs hn
  rw [LinearMap.trace_eq_matrix_trace K b]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
  have h : ∀ x, B x (b i) = b.repr x i := fun x ↦ by
    have h : B (∑ j, b.repr x j • b j) (b i) = b.repr x i := by
      rw [map_sum, LinearMap.sum_apply]
      simp [hb]
    rw [← h, b.sum_repr]
  have h1 := mem_skewAdjointLieSubalgebra.1 hA (b i) (b i)
  rw [hs (b i)] at h1
  rw [← h]
  exact self_eq_neg.1 h1

/-- **The operators of trace zero** on a space of dimension `d` form the Lie algebra `sl(d)`. -/
theorem nonempty_equiv_sl [FiniteDimensional K E] {𝔤 : LieSubalgebra K (Module.End K E)}
    (h : ∀ T, T ∈ 𝔤 ↔ LinearMap.trace K E T = 0) :
    Nonempty (𝔤 ≃ₗ⁅K⁆ LieAlgebra.SpecialLinear.sl (Fin (finrank K E)) K) := by
  let b := finBasis K E
  let e := (LinearMap.toMatrixAlgEquiv b).toLieEquiv
  have hmem : ∀ A : Module.End K E,
      A ∈ 𝔤 ↔ e A ∈ LieAlgebra.SpecialLinear.sl (Fin (finrank K E)) K := fun A ↦ by
    rw [h, LinearMap.trace_eq_matrix_trace K b]
    rfl
  refine ⟨LieEquiv.ofSubalgebras _ _ e (LieSubalgebra.ext _ _ fun M ↦ ?_)⟩
  rw [LieSubalgebra.mem_map]
  constructor
  · rintro ⟨A, hA, rfl⟩
    exact (hmem A).1 hA
  · intro hM
    exact ⟨e.symm M, (hmem _).2 (by simpa using hM), by simp⟩

end QubitEmbedding

end LGT

end
