/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.EffectiveEmbedding
import LGTLean.Reduction.ProductVacuum.InfiniteFermionNet

/-!
# Local operators on a part of the sites

Let `φ : 𝔼' → 𝔼` be a part of the sites `𝔼`, and extend the configurations of `𝔼'` by a fixed
configuration `y` outside. A bounded operator `O` on the functions of the configurations of `𝔼` has
a compression `J* O J` to those of `𝔼'` (`LGT.PatternGap.compressTo`), with the matrix elements of
`O` between extended configurations.

* `LGT.PatternGap.extends_compressTo`: if `O` is an operator on finitely many sites, all in `𝔼'`, it
  maps the extended functions to the extensions of their images under the compression.
* `LGT.PatternGap.compressTo_mem_stringRegion`: **the compression of an even operator of fermions on
  the sites `Y'` is an even operator on `Y'`**, if the strings of the sites of `Y'` are the same in
  `𝔼'` and in `𝔼`.

So an even local operator of an infinite lattice acts in every finite system that contains its sites
and their strings, such as a large torus. The file mentions no gauge theory and belongs in QICLean.
-/

open ManyBody LGT.FluxTail LGT.ProductVacuum
open scoped lp InnerProductSpace

noncomputable section

namespace LGT

namespace PatternGap

variable {𝔼 𝔼' κ : Type*} {φ : 𝔼' ↪ 𝔼} {y : 𝔼 → κ}

variable (φ y) in
/-- **The compression of an operator to the configurations of a part of the sites.** -/
def compressTo (O : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) : ConfigL2 𝔼' κ →L[ℂ] ConfigL2 𝔼' κ :=
  ContinuousLinearMap.adjoint (extendL2ᵢ φ y).toContinuousLinearMap ∘L O ∘L
    (extendL2ᵢ φ y).toContinuousLinearMap

theorem inner_compressTo (O : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (f g : ConfigL2 𝔼' κ) :
    ⟪f, compressTo φ y O g⟫_ℂ = ⟪extendL2ᵢ φ y f, O (extendL2ᵢ φ y g)⟫_ℂ := by
  have h1 := ContinuousLinearMap.adjoint_inner_right (extendL2ᵢ φ y).toContinuousLinearMap f
    (O (extendL2ᵢ φ y g))
  exact h1

/-- The matrix elements. -/
theorem compressTo_ketL2_apply (O : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (a c : 𝔼' → κ) :
    compressTo φ y O (ketL2 c) a = O (ketL2 (extendEmb φ y c)) (extendEmb φ y a) := by
  rw [← inner_ketL2, inner_compressTo]
  change ⟪embedL2 (extendEmb φ y) (ketL2 a), O (embedL2 (extendEmb φ y) (ketL2 c))⟫_ℂ = _
  rw [embedL2_ketL2, embedL2_ketL2, inner_ketL2]

theorem star_compressTo (O : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) :
    star (compressTo φ y O) = compressTo φ y (star O) := by
  refine ContinuousLinearMap.ext fun g ↦ ext_inner_left ℂ fun f ↦ ?_
  rw [inner_compressTo, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm, inner_compressTo, inner_conj_symm,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]

theorem norm_compressTo_le (O : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) : ‖compressTo φ y O‖ ≤ ‖O‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun g ↦ by
    have h1 : ‖ContinuousLinearMap.adjoint (extendL2ᵢ φ y).toContinuousLinearMap‖ ≤ 1 := by
      rw [LinearIsometryEquiv.norm_map]
      exact (extendL2ᵢ φ y).norm_toContinuousLinearMap_le
    calc _ ≤ ‖ContinuousLinearMap.adjoint (extendL2ᵢ φ y).toContinuousLinearMap‖ *
          ‖O (extendL2ᵢ φ y g)‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * (‖O‖ * ‖extendL2ᵢ φ y g‖) := by
          gcongr
          exact O.le_opNorm _
      _ = _ := by rw [one_mul, LinearIsometry.norm_map]

/-- A configuration that is not an extended one differs from them outside the part. -/
theorem exists_ne_of_notMem_range {x : 𝔼 → κ} (hx : x ∉ Set.range (extendEmb φ y)) (z : 𝔼' → κ) :
    ∃ e ∉ Set.range φ, x e ≠ extendEmb φ y z e := by
  by_contra! h
  refine hx ⟨fun c ↦ x (φ c), funext fun e ↦ ?_⟩
  by_cases he : ∃ c, φ c = e
  · obtain ⟨c, rfl⟩ := he
    exact extendEmb_apply φ y _ c
  · rw [extendEmb_apply_of_notMem φ y _ he, h e he, extendEmb_apply_of_notMem φ y _ he]

/-- **An operator that does not change the sites outside the part** maps the extended functions to
the extensions of their images under the compression. -/
theorem extends_compressTo {O : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
    (hO : ∀ x z : 𝔼 → κ, (∃ e ∉ Set.range φ, x e ≠ z e) → O (ketL2 z) x = 0) :
    Extends φ y O (compressTo φ y O) := by
  have key : ∀ O' : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ,
      (∀ x z : 𝔼 → κ, (∃ e ∉ Set.range φ, x e ≠ z e) → O' (ketL2 z) x = 0) → ∀ g,
        O' (extendL2ᵢ φ y g) = extendL2ᵢ φ y (compressTo φ y O' g) := fun O' hO' g ↦ by
    have h1 : O' ∘L (extendL2ᵢ φ y).toContinuousLinearMap =
        (extendL2ᵢ φ y).toContinuousLinearMap ∘L compressTo φ y O' := by
      refine ext_ketL2 fun c ↦ lp.ext (funext fun x ↦ ?_)
      change O' (embedL2 (extendEmb φ y) (ketL2 c)) x =
        embedL2 (extendEmb φ y) (compressTo φ y O' (ketL2 c)) x
      rw [embedL2_ketL2]
      by_cases hx : x ∈ Set.range (extendEmb φ y)
      · obtain ⟨a, rfl⟩ := hx
        rw [embedL2_apply_map, compressTo_ketL2_apply]
      · rw [embedL2_apply_of_notMem _ _ fun z hz ↦ hx ⟨z, hz⟩]
        exact hO' _ _ (exists_ne_of_notMem_range hx c)
    exact DFunLike.congr_fun h1 g
  refine ⟨key O hO, fun g ↦ ?_⟩
  rw [star_compressTo]
  refine key (star O) (fun x z hxz ↦ ?_) g
  rw [← inner_ketL2, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
    ← inner_conj_symm, inner_ketL2, hO z x (hxz.imp fun e he ↦ ⟨he.1, he.2.symm⟩), map_zero]

variable [DecidableEq 𝔼] [DecidableEq 𝔼'] {p : 𝔼 → κ → ZMod 2} {p' : 𝔼' → κ → ZMod 2}
  {N : 𝔼 → Finset 𝔼} {N' : 𝔼' → Finset 𝔼'}

omit [DecidableEq 𝔼] [DecidableEq 𝔼'] in
theorem parityOn_extend (hp : ∀ c a, p (φ c) a = p' c a) (S : Finset 𝔼') (z : 𝔼' → κ) :
    parityOn p (S.map φ) (extendEmb φ y z) = parityOn p' S z := by
  rw [parityOn, parityOn, Finset.sum_map]
  exact Finset.sum_congr rfl fun c _ ↦ by rw [extendEmb_apply, hp]

theorem stringExponent_extend (hp : ∀ c a, p (φ c) a = p' c a) {S : Finset 𝔼'}
    (hN : ∀ c ∈ S, N (φ c) = (N' c).map φ) (z : 𝔼' → κ) :
    stringExponent p N (S.map φ) (extendEmb φ y z) = stringExponent p' N' S z := by
  have h1 : (S.map φ).biUnion N \ S.map φ = (S.biUnion N' \ S).map φ := by
    rw [Finset.map_sdiff]
    congr 1
    ext e
    simp only [Finset.mem_biUnion, Finset.mem_map]
    constructor
    · rintro ⟨_, ⟨c, hc, rfl⟩, he⟩
      rw [hN c hc, Finset.mem_map] at he
      obtain ⟨c', hc', rfl⟩ := he
      exact ⟨c', ⟨c, hc, hc'⟩, rfl⟩
    · rintro ⟨c', ⟨c, hc, hc'⟩, rfl⟩
      exact ⟨φ c, ⟨c, hc, rfl⟩, by rw [hN c hc]; exact Finset.mem_map_of_mem _ hc'⟩
  rw [stringExponent, stringExponent, pairExponent, pairExponent, h1, Finset.sum_map]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Finset.sum_map]
  refine Finset.sum_congr rfl fun c' hc' ↦ ?_
  have h2 : inString N (φ c') (φ c) ↔ inString N' c' c := by
    rw [inString, inString, hN c' hc', Finset.mem_map' φ]
  simp only [h2, extendEmb_apply, hp]

/-- **The compression of an even operator on the sites `S` of the part** is one of the part. -/
theorem compressTo_mem_stringRegion (hp : ∀ c a, p (φ c) a = p' c a) {S : Finset 𝔼'}
    (hN : ∀ c ∈ S, N (φ c) = (N' c).map φ) {O : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
    (hO : O ∈ stringRegion p N (S.map φ)) : compressTo φ y O ∈ stringRegion p' N' S := by
  rw [mem_stringRegion, mem_configNet_region_iff, commute_signOp_iff] at hO ⊢
  obtain ⟨⟨h1, h2⟩, h3⟩ := hO
  have key : ∀ a c : 𝔼' → κ, (signOp (stringExponent p' N' S) * compressTo φ y O *
      signOp (stringExponent p' N' S)) (ketL2 c) a =
        (signOp (stringExponent p N (S.map φ)) * O * signOp (stringExponent p N (S.map φ)))
          (ketL2 (extendEmb φ y c)) (extendEmb φ y a) := fun a c ↦ by
    rw [signOp_mul_mul_apply, signOp_mul_mul_apply, compressTo_ketL2_apply,
      stringExponent_extend hp hN, stringExponent_extend hp hN]
  refine ⟨⟨fun a c ⟨e, he, hac⟩ ↦ ?_, fun a c a' c' k1 k2 k3 k4 ↦ ?_⟩, fun a c hac ↦ ?_⟩
  · rw [key]
    exact h1 _ _ ⟨φ e, fun h ↦ he ((Finset.mem_map' φ).1 h), by
      rwa [extendEmb_apply, extendEmb_apply]⟩
  · rw [key, key]
    have h4 : ∀ {b b' : 𝔼' → κ}, (∀ e ∈ S, b e = b' e) → ∀ e ∈ S.map φ,
        extendEmb φ y b e = extendEmb φ y b' e := fun h e he ↦ by
      obtain ⟨c, hc, rfl⟩ := Finset.mem_map.1 he
      rw [extendEmb_apply, extendEmb_apply, h c hc]
    have h5 : ∀ {b b' : 𝔼' → κ}, (∀ e ∉ S, b e = b' e) → ∀ e ∉ S.map φ,
        extendEmb φ y b e = extendEmb φ y b' e := fun h e he ↦ by
      by_cases hc : ∃ c, φ c = e
      · obtain ⟨c, rfl⟩ := hc
        rw [extendEmb_apply, extendEmb_apply, h c fun h' ↦ he (Finset.mem_map_of_mem _ h')]
      · rw [extendEmb_apply_of_notMem φ y _ hc, extendEmb_apply_of_notMem φ y _ hc]
    exact h2 _ _ _ _ (h4 k1) (h4 k2) (h5 k3) (h5 k4)
  · rw [compressTo_ketL2_apply] at hac
    have h4 := h3 _ _ hac
    rwa [parityOn_extend hp, parityOn_extend hp] at h4

end PatternGap

end LGT

end
