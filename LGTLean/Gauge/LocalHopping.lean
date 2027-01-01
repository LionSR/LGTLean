/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.SignDressing
import LGTLean.Gauge.StringEnergy

/-!
# Hopping terms with a string over a part of the vertices

The hopping term of fermions from `x` to `y` is, up to a sign, the hopping term `h` without strings
times the string over the interval `I` between `x` and `y`. For any set `A` of vertices the string
over `I` is that over the symmetric difference `J = I ∆ A` times that over `A`. If the vertices have
positions, and `A` consists of the vertices at the positions between those of `x` and `y`, then `J`
has only vertices at the positions of `x` and `y` (`LGT.GaugeSystem.mem_symmDiff_interval`), and
`h` times the string over `J` is a local operator.

* `LGT.GaugeSystem.jwStringOn_symmDiff` — the string over a symmetric difference.
* `LGT.GaugeSystem.jwStringOn_mul_hopping` — a string anticommutes with a hopping term if it
  contains exactly one of its two ends.
* `LGT.GaugeSystem.exists_fermionHopping_eq_symmDiff` — the hopping term of fermions as `h` times
  the strings over `J` and `A`, up to a sign.
-/

open scoped Matrix

namespace LGT

namespace GaugeSystem

variable {𝕜 : Type*} [CommRing 𝕜] {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n]
  {V E : Type*} {Λ : Lattice V E} {D : G →* Matrix n n 𝕜} {AL : E → Type*}
  {AM : V → Type*} {𝒜 : Type*} [∀ e, Ring (AL e)] [∀ e, Algebra 𝕜 (AL e)] [∀ v, Ring (AM v)]
  [∀ v, Algebra 𝕜 (AM v)] [Ring 𝒜] [Algebra 𝕜 𝒜]
  (S : GaugeSystem Λ D AL AM 𝒜) (τ : ∀ v, AM v)

section Strings

variable [DecidableEq V]

/-- **The string over a symmetric difference** is the product of the strings. -/
theorem jwStringOn_symmDiff (hτ : ∀ v, τ v * τ v = 1) (s t : Finset V) :
    S.jwStringOn τ (symmDiff s t) = S.jwStringOn τ s * S.jwStringOn τ t := by
  have h1 : S.jwStringOn τ s = S.jwStringOn τ (s \ t) * S.jwStringOn τ (s ∩ t) := by
    rw [← S.jwStringOn_union τ (Finset.disjoint_sdiff_inter s t), Finset.sdiff_union_inter]
  have h2 : S.jwStringOn τ t = S.jwStringOn τ (s ∩ t) * S.jwStringOn τ (t \ s) := by
    rw [Finset.inter_comm, ← S.jwStringOn_union τ (Finset.disjoint_sdiff_inter t s).symm,
      Finset.union_comm, Finset.sdiff_union_inter]
  have h3 : symmDiff s t = (s \ t) ∪ (t \ s) := symmDiff_def s t
  rw [h3, S.jwStringOn_union τ disjoint_sdiff_sdiff, h1, h2, mul_assoc, ← mul_assoc _ _
    (S.jwStringOn τ (t \ s)), S.jwStringOn_mul_self τ hτ, one_mul]

/-- A string and an operator of a vertex that anticommutes with the string element. -/
theorem jwStringOn_mul_matterEmb {v : V} {a : AM v} (ha : τ v * a = -(a * τ v)) (s : Finset V) :
    S.jwStringOn τ s * S.matterEmb v a =
      (if v ∈ s then (-1 : 𝕜) else 1) • (S.matterEmb v a * S.jwStringOn τ s) := by
  split_ifs with h
  · have h1 := S.jwStringOn_union τ (Finset.disjoint_singleton_left.2 (Finset.notMem_erase v s))
    rw [← Finset.insert_eq, Finset.insert_erase h, jwStringOn_singleton] at h1
    have h2 := S.commute_jwStringOn_matterEmb τ (Finset.notMem_erase v s) a
    rw [h1, mul_assoc, h2.eq, ← mul_assoc, ← map_mul, ha, map_neg, map_mul, neg_mul, mul_assoc,
      neg_one_smul]
  · rw [one_smul]
    exact S.commute_jwStringOn_matterEmb τ h a

/-- **A string and a hopping term without strings.** -/
theorem jwStringOn_mul_hopping (hτ : ∀ v, (S.matter v).IsJWString (τ v)) {x y : V}
    (p : Λ.Path x y) (s : Finset V) : S.jwStringOn τ s * S.hopping p =
      ((if x ∈ s then (-1 : 𝕜) else 1) * if y ∈ s then (-1 : 𝕜) else 1) •
        (S.hopping p * S.jwStringOn τ s) := by
  have hW : ∀ i j, Commute (S.jwStringOn τ s) (S.wilsonLine p i j) := fun i j ↦
    (Finset.noncommProd_commute _ _ _ _ fun l _ ↦
      (S.commute_matterEmb_wilsonLine l (τ l) p i j).symm).symm
  simp only [hopping, dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  have h1 := S.jwStringOn_mul_matterEmb τ ((hτ x).anticomm_ψdag a) s
  have h2 := S.jwStringOn_mul_matterEmb τ ((hτ y).anticomm_ψ b) s
  change S.jwStringOn τ s * (S.matterEmb x ((S.matter x).ψdag a) * (S.wilsonLine p a b *
    S.matterEmb y ((S.matter y).ψ b))) = _ • (S.matterEmb x ((S.matter x).ψdag a) *
      (S.wilsonLine p a b * S.matterEmb y ((S.matter y).ψ b)) * S.jwStringOn τ s)
  rw [← mul_assoc, h1, smul_mul_assoc, mul_assoc, ← mul_assoc (S.jwStringOn τ s), (hW a b).eq,
    mul_assoc (S.wilsonLine p a b), h2, mul_smul_comm, mul_smul_comm, smul_smul]
  simp only [mul_assoc]

end Strings

section Order

variable [LinearOrder V] [Fintype V]

/-- **The hopping term of fermions in terms of a string over a part of the vertices**: the string
over the interval between the two ends is that over `I ∆ A` times that over `A`. -/
theorem exists_fermionHopping_eq_symmDiff (hτ : ∀ v, (S.matter v).IsJWString (τ v)) {x y : V}
    (hxy : x ≠ y) (p : Λ.Path x y) (A : Finset V) : ∃ c : 𝕜, c * c = 1 ∧
      S.fermionHopping τ p = c • (S.hopping p * S.jwStringOn τ
        (symmDiff (Finset.univ.filter fun l ↦ min x y ≤ l ∧ l < max x y) A) *
          S.jwStringOn τ A) := by
  have hτ2 : ∀ v, τ v * τ v = 1 := fun v ↦ (hτ v).mul_self
  obtain ⟨c, hc, h1⟩ := S.exists_fermionHopping_eq τ hτ hxy p
  refine ⟨c, hc, ?_⟩
  rw [h1, mul_assoc, S.jwStringOn_symmDiff τ hτ2, mul_assoc, S.jwStringOn_mul_self τ hτ2, mul_one]

variable {P : Type*} [LinearOrder P]

/-- **Only the vertices at the positions of the ends remain** in the symmetric difference of the
interval between two vertices and the vertices at the positions between them, for an order of the
vertices in which the positions are sorted. -/
theorem mem_symmDiff_interval {pos : V → P} (hpos : ∀ v w, pos v < pos w → v < w) {x y l : V}
    (hl : l ∈ symmDiff (Finset.univ.filter fun l ↦ min x y ≤ l ∧ l < max x y)
      (Finset.univ.filter fun l ↦ min (pos x) (pos y) ≤ pos l ∧ pos l < max (pos x) (pos y))) :
    pos l = pos x ∨ pos l = pos y := by
  have hmono : ∀ v w, v ≤ w → pos v ≤ pos w := fun v w h ↦ not_lt.1 fun h1 ↦
    (hpos _ _ h1).not_ge h
  by_contra! hne
  obtain ⟨h1, h2⟩ := hne
  have key : ∀ v, pos l ≠ pos v → ((v ≤ l ↔ pos v ≤ pos l) ∧ (l < v ↔ pos l < pos v)) :=
    fun v hv ↦ ⟨⟨hmono _ _, fun h ↦ (hpos _ _ (lt_of_le_of_ne h hv.symm)).le⟩,
      ⟨fun h ↦ lt_of_le_of_ne (hmono _ _ h.le) hv, hpos _ _⟩⟩
  rw [Finset.mem_symmDiff] at hl
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, min_le_iff, lt_max_iff,
    (key x h1).1, (key x h1).2, (key y h2).1, (key y h2).2] at hl
  tauto

end Order

end GaugeSystem

end LGT
