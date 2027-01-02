/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.NeutralNetSymmetry
import LGTLean.Examples.QuarkHopFrame
import LGTLean.Models.YangMills.GlueballDispersion

/-!
# The translations of `ℤ^d` and of the tori on the operators of fermions

The translation of `ℤ^d` by `v` acts on the states by the permutation of the sites and the sign of
the change of the order of the vertices (`LGT.YangMills.MatterSites.latticeSymmetry`).

`LGT.YangMills.MatterSites.toTorus_latticeSymmetry_conj`: **on the operators near the origin it is
the translation of a large torus.** The sign on `ℤ^d` is fixed up to a choice for each class of
configurations that differ on finitely many sites, and the operators do not depend on this choice.
-/

open ManyBody LGT.FluxTail LGT.LocalCutoff LGT.PatternGap LGT.ProductVacuum
open scoped lp TensorProduct InnerProductSpace

noncomputable section

namespace LGT

/-! ### The vertices of `ℤ^d` on the torus -/

section Vertices

variable {d k L : ℕ}

/-- The maximum norm of a sum. -/
theorem cubeNorm_add_le (x y : Fin d → ZMod L) : cubeNorm (x + y) ≤ cubeNorm x + cubeNorm y :=
  cubeNorm_le_iff.2 fun i ↦ by
    have h1 := ZMod.natAbs_valMinAbs_add_le (x i) (y i)
    have h2 := Int.natAbs_add_le (x i).valMinAbs (y i).valMinAbs
    have h3 := natAbs_le_cubeNorm x i
    have h4 := natAbs_le_cubeNorm y i
    change (x i + y i).valMinAbs.natAbs ≤ _
    omega

/-- The vertex of the torus with the coordinates of a vertex of `ℤ^d`. -/
def castVertex (L : ℕ) (v : Fin d → ZMod 0) : Fin d → ZMod L := fun i ↦
  Int.cast (R := ZMod L) (show ℤ from v i)

theorem castVertex_add (v w : Fin d → ZMod 0) :
    castVertex L (v + w) = castVertex L v + castVertex L w :=
  funext fun i ↦ Int.cast_add (R := ZMod L) (v i) (w i)

theorem castVertex_neg (v : Fin d → ZMod 0) : castVertex L (-v) = -castVertex L v :=
  funext fun i ↦ Int.cast_neg (R := ZMod L) (v i)

theorem castVertex_cubeLift (x : Fin d → ZMod L) : castVertex L (cubeLift d L x) = x :=
  funext fun i ↦ ZMod.coe_valMinAbs (x i)

theorem cubeLift_castVertex (h : CubeFits k L) {v : Fin d → ZMod 0} (hv : cubeNorm v ≤ k) :
    cubeLift d L (castVertex L v) = v := by
  obtain ⟨x, rfl⟩ := exists_centredVertex cubeFits_zero hv
  rw [← cubeLift_centredVertex h, castVertex_cubeLift]

theorem cubeNorm_castVertex (h : CubeFits k L) {v : Fin d → ZMod 0} (hv : cubeNorm v ≤ k) :
    cubeNorm (castVertex L v) = cubeNorm v := by
  rw [← cubeNorm_cubeLift, cubeLift_castVertex h hv]

/-- **The representatives of a sum**, close to the origin. -/
theorem cubeLift_add_castVertex (h : CubeFits k L) {x : Fin d → ZMod L} {v : Fin d → ZMod 0}
    (hx : cubeNorm x + cubeNorm v ≤ k) :
    cubeLift d L (x + castVertex L v) = cubeLift d L x + v := by
  nth_rw 1 [← castVertex_cubeLift x]
  rw [← castVertex_add, cubeLift_castVertex h]
  exact (cubeNorm_add_le _ _).trans (by rwa [cubeNorm_cubeLift])

end Vertices

namespace YangMills

namespace MatterSites

open RepFunctions GaugeSystem FermionFock

variable {d L k : ℕ}

/-- The translation of the sites. -/
abbrev siteShift (v : Fin d → ZMod L) : Equiv.Perm (TorusSite L d) :=
  MatterLattice.siteEquiv (Equiv.addRight v) (torusLinkShift v)

theorem siteBase_siteShift (v : Fin d → ZMod L) (c : TorusSite L d) :
    siteBase (siteShift v c) = siteBase c + v := by
  rcases c with l | w <;> rfl

/-- **The translations of the torus and of `ℤ^d`** near the origin. -/
theorem liftSite_siteShift (h : CubeFits k L) {v : Fin d → ZMod 0} {c : TorusSite L d}
    (hc : cubeNorm (siteBase c) + cubeNorm v ≤ k) :
    liftSite d L (siteShift (castVertex L v) c) = siteShift v (liftSite d L c) := by
  rcases c with l | w
  · exact congrArg (fun x ↦ Sum.inl (x, l.2)) (cubeLift_add_castVertex h (x := l.1) hc)
  · exact congrArg Sum.inr (cubeLift_add_castVertex h (x := w) hc)

/-- The moved order on the torus and on `ℤ^d` near the origin. -/
theorem movedRank_cubeLift (h : CubeFits k L) (r : (Fin d → ZMod 0) ↪ ℕ) {v : Fin d → ZMod 0}
    {x : Fin d → ZMod L} (hx : cubeNorm x + cubeNorm v ≤ k) :
    movedRank ((cubeLift d L).trans r) (Equiv.addRight (castVertex L v)) x =
      movedRank r (Equiv.addRight v) (cubeLift d L x) := by
  change r (cubeLift d L (x + -castVertex L v)) = r (cubeLift d L x + -v)
  rw [← castVertex_neg, cubeLift_add_castVertex h (by rwa [cubeNorm_neg])]

/-- The strings in the two orders stay near the origin. -/
theorem stringHull_subset {r : (Fin d → ZMod L) ↪ ℕ}
    (hr : ∀ v w, cubeNorm v < cubeNorm w → r v < r w) {v : Fin d → ZMod L}
    {S : Finset (TorusSite L d)} {q R : ℕ} (hS : ∀ c ∈ S, cubeNorm (siteBase c) ≤ q)
    (hR : q + 2 * cubeNorm v ≤ R) :
    stringHull (vertexStrings _ (rankStrings (movedRank r (Equiv.addRight v))))
      (vertexStrings _ (rankStrings r)) S ⊆ originSites L d R := fun c hc ↦ by
  rw [mem_originSites]
  rcases Finset.mem_union.1 hc with hc | hc
  · exact (hS c hc).trans (by omega)
  obtain ⟨c', hc', h1⟩ := Finset.mem_biUnion.1 hc
  have h2 := hS c' hc'
  rcases c' with l | x
  · simp [vertexStrings] at h1
  change cubeNorm x ≤ q at h2
  have h3 : ∀ N : (Fin d → ZMod L) → Finset (Fin d → ZMod L),
      c ∈ vertexStrings ((Fin d → ZMod L) × Fin d) N (.inr x) → ∃ w ∈ N x, c = .inr w :=
      fun N h ↦ by
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 h
    exact ⟨w, hw, rfl⟩
  rcases Finset.mem_union.1 h1 with h1 | h1
  · obtain ⟨w, hw, rfl⟩ := h3 _ h1
    have h4 := mem_rankStrings.1 hw
    change r (w + -v) < r (x + -v) at h4
    have h5 : cubeNorm (w + -v) ≤ cubeNorm (x + -v) := by
      by_contra h
      exact (hr _ _ (not_le.1 h)).not_gt h4
    have h6 := cubeNorm_add_le x (-v)
    have h7 := cubeNorm_add_le (w + -v) v
    rw [neg_add_cancel_right] at h7
    rw [cubeNorm_neg] at h6
    change cubeNorm w ≤ R
    omega
  · obtain ⟨w, hw, rfl⟩ := h3 _ h1
    have h4 : r w < r x := mem_rankStrings.1 hw
    have h5 : cubeNorm w ≤ cubeNorm x := by
      by_contra h
      exact (hr _ _ (not_le.1 h)).not_gt h4
    change cubeNorm w ≤ R
    omega

/-- The pairs in a different order, on a part of the sites. -/
theorem reorderSum_map {𝔼 𝔼' κ : Type*} [DecidableEq 𝔼] [DecidableEq 𝔼'] {p : 𝔼 → κ → ZMod 2}
    {p' : 𝔼' → κ → ZMod 2} {N₁ N₂ : 𝔼 → Finset 𝔼} {N₁' N₂' : 𝔼' → Finset 𝔼'} (φ : 𝔼' ↪ 𝔼)
    {T : Finset 𝔼'} (hp : ∀ c a, p (φ c) a = p' c a)
    (h₁ : ∀ c ∈ T, ∀ c' ∈ T, φ c' ∈ N₁ (φ c) ↔ c' ∈ N₁' c)
    (h₂ : ∀ c ∈ T, ∀ c' ∈ T, φ c' ∈ N₂ (φ c) ↔ c' ∈ N₂' c) (x : 𝔼 → κ) :
    reorderSum p N₁ N₂ (T.map φ) x = reorderSum p' N₁' N₂' T (x ∘ φ) := by
  rw [reorderSum, reorderSum, Finset.sum_map]
  refine Finset.sum_congr rfl fun c hc ↦ ?_
  rw [Finset.sum_map]
  refine Finset.sum_congr rfl fun c' hc' ↦ ?_
  simp only [hp, Function.comp_apply, h₁ c hc c' hc', h₂ c' hc' c hc]

section Compare

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [LinearOrder n] {D : G →* Matrix n n ℂ}
  {κ : Type*} {b : Module.Basis κ ℂ (Space D)} {o : κ} {r : (Fin d → ZMod 0) ↪ ℕ}
  (hr : ∀ v w, cubeNorm v < cubeNorm w → r v < r w) {v : Fin d → ZMod 0}
  {a : (TorusSite 0 d → κ × Finset n) → ZMod 2} (ha : IsMovedExponent r (Equiv.addRight v) a)
  {a' : (TorusSite L d → κ × Finset n) → ZMod 2}
  (ha' : IsMovedExponent ((cubeLift d L).trans r) (Equiv.addRight (castVertex L v)) a')
include hr ha ha'

omit [LinearOrder n] in
/-- **The signs of the translations of `ℤ^d` and of a large torus** agree for configurations that
differ near the origin only. -/
theorem movedExponent_lift (h : CubeFits k L) (c : ZMod 2) {q : ℕ}
    (hq : q + 4 * cubeNorm v + 1 ≤ k) {x y : TorusSite L d → κ × Finset n}
    (hxy : ∀ s, q + cubeNorm v < cubeNorm (siteBase s) → x s = y s) :
    a (liftConfig n d L o c x) + a (liftConfig n d L o c y) = a' x + a' y := by
  classical
  set R := q + 3 * cubeNorm v with hR
  have hcast := cubeNorm_castVertex h (v := v) (by omega)
  have hmap := map_originSites (L := L) (d := d) (q := R) (k := k) (by omega) h
  have hlift : ∀ (x : TorusSite L d → κ × Finset n) s, liftConfig n d L o c x (liftSite d L s) =
      x s := fun x s ↦ extendEmb_apply _ _ _ s
  have hL : ∀ x : TorusSite L d → κ × Finset n, liftConfig n d L o c x ∘ liftSite d L = x :=
    fun x ↦ funext (hlift x)
  -- the two sums over the pairs of a cube
  have key := fun x : TorusSite L d → κ × Finset n ↦ reorderSum_map (κ := κ × Finset n)
    (p := vertexParity (E := (Fin d → ZMod 0) × Fin d) (κ := κ) (fockSign _ n) ∅)
    (p' := vertexParity (E := (Fin d → ZMod L) × Fin d) (κ := κ) (fockSign _ n) ∅)
    (N₁ := vertexStrings _ (rankStrings (movedRank r (Equiv.addRight v))))
    (N₂ := vertexStrings _ (rankStrings r))
    (N₁' := vertexStrings _ (rankStrings (movedRank ((cubeLift d L).trans r)
      (Equiv.addRight (castVertex L v)))))
    (N₂' := vertexStrings _ (rankStrings ((cubeLift d L).trans r)))
    (liftSite d L) (T := originSites L d R)
    (fun s a ↦ by rcases s with l | w <;> rfl) (fun s hs s' hs' ↦ by
      rcases s with l | w <;> rcases s' with l' | w'
      · simp [vertexStrings]
      · simp [vertexStrings]
      · simp [vertexStrings]
      · have h1 := movedRank_cubeLift h r (v := v) (x := w)
          (by have := mem_originSites.1 hs; change cubeNorm w ≤ R at this; omega)
        have h2 := movedRank_cubeLift h r (v := v) (x := w')
          (by have := mem_originSites.1 hs'; change cubeNorm w' ≤ R at this; omega)
        change Sum.inr (cubeLift d L w') ∈ (rankStrings _ (cubeLift d L w)).map _ ↔
          Sum.inr w' ∈ (rankStrings _ w).map _
        simp only [Finset.mem_map, mem_rankStrings, Function.Embedding.inr_apply, Sum.inr.injEq,
          exists_eq_right, h1, h2])
    (fun s hs s' hs' ↦ by
      rcases s with l | w <;> rcases s' with l' | w'
      · simp [vertexStrings]
      · simp [vertexStrings]
      · simp [vertexStrings]
      · change Sum.inr (cubeLift d L w') ∈ (rankStrings _ (cubeLift d L w)).map _ ↔
          Sum.inr w' ∈ (rankStrings _ w).map _
        simp only [Finset.mem_map, mem_rankStrings, Function.Embedding.inr_apply, Sum.inr.injEq,
          exists_eq_right]
        exact Iff.rfl) (liftConfig n d L o c x)
  have h1 := ha.add_eq (S := originSites 0 d (q + cubeNorm v)) (T := originSites 0 d R)
    (stringHull_subset hr (fun s hs ↦ mem_originSites.1 hs) (by omega))
    (x := liftConfig n d L o c x) (y := liftConfig n d L o c y) fun s hs ↦ by
      by_cases h2 : ∃ s', liftSite d L s' = s
      · obtain ⟨s', rfl⟩ := h2
        rw [hlift, hlift]
        refine hxy s' ?_
        rw [mem_originSites, not_le] at hs
        rcases s' with l | w <;> exact hs
      · rw [liftConfig, extendStaggered, extendEmb_apply_of_notMem _ _ _ h2,
          extendEmb_apply_of_notMem _ _ _ h2]
  have h2 := ha'.add_eq (S := originSites L d (q + cubeNorm v)) (T := originSites L d R)
    (stringHull_subset (rank_lift hr) (fun s hs ↦ mem_originSites.1 hs) (by omega))
    (x := x) (y := y) fun s hs ↦ hxy s (by rwa [mem_originSites, not_le] at hs)
  rw [h1, h2, ← hmap, key, key, hL, hL]

/-- **The translation of `ℤ^d` is that of a large torus** on the operators near the origin. -/
theorem toTorus_latticeSymmetry_conj (h : CubeFits k L) (c : ZMod 2) {q : ℕ}
    (hq : q + 4 * cubeNorm v + 1 ≤ k) {Y : Finset (TorusSite 0 d)}
    (hY : ∀ s ∈ Y, cubeNorm (siteBase s) ≤ q)
    {A : ConfigL2 (TorusSite 0 d) (κ × Finset n) →L[ℂ] ConfigL2 (TorusSite 0 d) (κ × Finset n)}
    (hA : A ∈ (neutralNet b (hypercubicTorus 0 d) (mem_rankStrings_iff_notMem r) o).region Y) :
    toTorus L o c (latticeSymmetry a (Equiv.addRight v) (torusLinkShift v) * A *
        star (latticeSymmetry a (Equiv.addRight v) (torusLinkShift v))) =
      latticeSymmetry a' (Equiv.addRight (castVertex L v)) (torusLinkShift (castVertex L v)) *
        toTorus L o c A *
          star (latticeSymmetry a' (Equiv.addRight (castVertex L v))
            (torusLinkShift (castVertex L v))) := by
  classical
  have hcast := cubeNorm_castVertex h (v := v) (by omega)
  have hlift : ∀ (x : TorusSite L d → κ × Finset n) s, liftConfig n d L o c x (liftSite d L s) =
      x s := fun x s ↦ extendEmb_apply _ _ _ s
  have hA' := mem_configNet_region_iff.1 (mem_configNet_of_mem_neutralNet _ hA)
  have hA0 := fun x y ↦ apply_eq_zero_of_mem_stringRegion ((mem_neutralNet _).1 hA).1 (x := x)
    (y := y)
  -- the sites near the origin
  have hnear : ∀ s : TorusSite 0 d, cubeNorm (siteBase s) ≤ q → ∃ s', liftSite d L s' = s ∧
      cubeNorm (siteBase s') ≤ q := fun s hs ↦ by
    have h1 := map_originSites (L := L) (d := d) (q := q) (k := k) (by omega) h
    obtain ⟨s', h2, h3⟩ := Finset.mem_map.1 (h1 ▸ mem_originSites.2 hs)
    exact ⟨s', h3, mem_originSites.1 h2⟩
  have hshift : ∀ (x : TorusSite L d → κ × Finset n) s, cubeNorm (siteBase s) ≤ q →
      liftConfig n d L o c x (siteShift v (liftSite d L s)) =
        x (siteShift (castVertex L v) s) := fun x s hs ↦ by
    rw [← liftSite_siteShift h (by omega), hlift]
  refine ext_ketL2_apply fun x y ↦ ?_
  rw [latticeSymmetry_conj_apply, compressTo_ketL2_apply, compressTo_ketL2_apply,
    latticeSymmetry_conj_apply]
  change paritySign (a (liftConfig n d L o c x) + a (liftConfig n d L o c y)) *
      A (ketL2 (liftConfig n d L o c y ∘ siteShift v)) (liftConfig n d L o c x ∘ siteShift v) =
    paritySign (a' x + a' y) * A (ketL2 (liftConfig n d L o c (y ∘ siteShift (castVertex L v))))
      (liftConfig n d L o c (x ∘ siteShift (castVertex L v)))
  by_cases hxy : ∃ s, liftSite d L s ∉ Y ∧
      x (siteShift (castVertex L v) s) ≠ y (siteShift (castVertex L v) s)
  · obtain ⟨s, hs, hne⟩ := hxy
    rw [hA0 (liftConfig n d L o c (x ∘ _)) _ ⟨liftSite d L s, hs, by rw [hlift, hlift]; exact hne⟩]
    have h1 : (siteShift v).symm (liftSite d L (siteShift (castVertex L v) s)) ∉ Y := fun h2 ↦ by
      obtain ⟨s', h3, h4⟩ := hnear _ (hY _ h2)
      have h5 : liftSite d L (siteShift (castVertex L v) s') =
          liftSite d L (siteShift (castVertex L v) s) := by
        rw [liftSite_siteShift h (by omega), h3, Equiv.apply_symm_apply]
      rw [(siteShift _).injective ((liftSite d L).injective h5)] at h3
      exact hs (h3 ▸ h2)
    rw [hA0 (liftConfig n d L o c x ∘ siteShift v) _ ⟨_, h1, by
      rw [Function.comp_apply, Function.comp_apply, Equiv.apply_symm_apply, hlift, hlift]
      exact hne⟩, mul_zero, mul_zero]
  · have hxy' : ∀ s, liftSite d L s ∉ Y → x (siteShift (castVertex L v) s) =
        y (siteShift (castVertex L v) s) := fun s hs ↦ by_contra fun h1 ↦ hxy ⟨s, hs, h1⟩
    congr 1
    · congr 1
      refine movedExponent_lift hr ha ha' h c hq fun s hs ↦ ?_
      obtain ⟨s, rfl⟩ := (siteShift (castVertex L v)).surjective s
      refine hxy' s fun h1 ↦ ?_
      have h2 := hY _ h1
      have h3 : cubeNorm (siteBase s) ≤ q := by rcases s with l | w <;> exact h2
      rw [siteBase_siteShift] at hs
      have h4 := cubeNorm_add_le (siteBase s) (castVertex L v)
      omega
    · have hst : ∀ s ∈ actionSites (rankStrings r) Y, cubeNorm (siteBase s) ≤ q := fun s hs ↦ by
        rcases Finset.mem_union.1 hs with hs | hs
        · obtain ⟨s', h1, h2⟩ := Finset.mem_biUnion.1 hs
          exact mem_originSites.1 (stringHull_subset (v := 0) (R := q) hr hY
            (by simp [cubeNorm]) (mem_stringHull_right h1 h2))
        · exact hY s hs
      have hoff : ∀ s ∉ Y, liftConfig n d L o c x (siteShift v s) =
          liftConfig n d L o c y (siteShift v s) := fun s hs ↦ by
        by_cases h1 : ∃ s', liftSite d L s' = siteShift v s
        · obtain ⟨s', h2⟩ := h1
          rw [← h2, hlift, hlift]
          obtain ⟨s', rfl⟩ := (siteShift (castVertex L v)).surjective s'
          refine hxy' s' fun h3 ↦ hs ?_
          have h4 : cubeNorm (siteBase s') ≤ q := by
            have h5 := hY _ h3
            rcases s' with l | w <;> exact h5
          rw [liftSite_siteShift h (by omega)] at h2
          exact (siteShift v).injective h2 ▸ h3
        · rw [liftConfig, extendStaggered, extendEmb_apply_of_notMem _ _ _ h1,
            extendEmb_apply_of_notMem _ _ _ h1]
      have hoff' : ∀ s ∉ Y, liftConfig n d L o c (x ∘ siteShift (castVertex L v)) s =
          liftConfig n d L o c (y ∘ siteShift (castVertex L v)) s := fun s hs ↦ by
        by_cases h1 : ∃ s', liftSite d L s' = s
        · obtain ⟨s', rfl⟩ := h1
          rw [hlift, hlift]
          exact hxy' s' hs
        · rw [liftConfig, extendStaggered, extendEmb_apply_of_notMem _ _ _ h1,
            extendEmb_apply_of_notMem _ _ _ h1]
      have hin : ∀ (x : TorusSite L d → κ × Finset n), ∀ s ∈ actionSites (rankStrings r) Y,
          (liftConfig n d L o c x ∘ siteShift v) s =
            liftConfig n d L o c (x ∘ siteShift (castVertex L v)) s := fun x s hs ↦ by
        obtain ⟨s', rfl, h1⟩ := hnear s (hst s hs)
        rw [hlift]
        exact hshift x s' h1
      have hsub : ∀ s ∉ actionSites (rankStrings r) Y, s ∉ Y := fun s hs h1 ↦
        hs (Finset.mem_union_right _ h1)
      exact hA'.2 _ _ _ _ (hin x) (hin y) (fun s hs ↦ hoff s (hsub s hs))
        fun s hs ↦ hoff' s (hsub s hs)

end Compare

end MatterSites

end YangMills

end LGT

end
