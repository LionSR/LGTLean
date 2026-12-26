/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.RepresentationLabels
import LGTLean.Models.YangMills.VacuumState
import LGTLean.Realization.IrrepBasis

/-!
# A link basis labelled by the irreducible representations

The representation basis `√(d_J) conj D^J_{ac}` of a link is an orthonormal eigenbasis of the
electric energy with one state without flux (`LGT.YangMills.exists_isLinkBasis_irrep`), so the
theorems for `LGT.YangMills.IsLinkBasis` apply to it. In addition its vectors carry the label `J`,
and numbers that separate the representations (`LGT.YangMills.IsIrrepLabel`).
The labels are finer than the energies: a representation and its complex conjugate have the same
electric energy.
-/

open MeasureTheory LGT.CompactGroup

noncomputable section

namespace LGT

namespace YangMills

open RepFunctions

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G]
  {ι : Type*} {d : ι → Type*} [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] [DecidableEq ι]

/-- **Labels of the irreducible representations** of a link basis: numbers `ℓ(K)`, `0` for the state
without flux and between `c/4` and `c/2` for the others, not larger than the electric energy `C(K)`,
which are different for different representations, such that a link variable or its inverse reaches
at most `M` representations from a given one. -/
structure IsIrrepLabel (b : Module.Basis (Σ J, d J × d J) ℂ (Space D)) (C ℓ : ι → ℝ) (O : ι) (c : ℝ)
    (M : ℕ) : Prop where
  vacuum : ℓ O = 0
  energy_vacuum : C O = 0
  le : ∀ K ≠ O, c / 4 ≤ ℓ K
  le_energy : ∀ K, ℓ K ≤ C K
  le_half : ∀ K, ℓ K ≤ c / 2
  injective : Function.Injective ℓ
  reach : ∀ J, ∃ S : Finset ι, S.card ≤ M ∧ ∀ (i j : n) (k l : Σ J, d J × d J), l.1 = J →
    (b.repr (linkU D i j (b l)) k ≠ 0 ∨ b.repr (linkUrev D i j (b l)) k ≠ 0) → k.1 ∈ S

/-- These numbers are labels in the sense of `LGT.YangMills.IsFluxLabel`. -/
theorem IsIrrepLabel.isFluxLabel {b : Module.Basis (Σ J, d J × d J) ℂ (Space D)} {C ℓ : ι → ℝ}
    {o : Σ J, d J × d J} {c : ℝ} {M : ℕ} (h : IsIrrepLabel b C ℓ o.1 c M)
    (ho : Subsingleton (d o.1)) :
    IsFluxLabel b (fun x ↦ C x.1) o c M fun x ↦ ℓ x.1 where
  vacuum := h.vacuum
  le k hk := h.le _ fun h1 ↦ hk (by
    obtain ⟨K, αβ⟩ := k
    obtain rfl : K = o.1 := h1
    exact Sigma.ext rfl (heq_of_eq (Subsingleton.elim _ _)))
  le_half k := h.le_half _
  energy_eq k l hkl := by rw [h.injective hkl]
  reach r := by
    classical
    by_cases hr : ∃ J, ℓ J = r
    · obtain ⟨J, rfl⟩ := hr
      obtain ⟨S, hS, hS'⟩ := h.reach J
      exact ⟨S.image ℓ, Finset.card_image_le.trans hS, fun i j k l hl hkl ↦
        Finset.mem_image_of_mem ℓ (hS' i j k l (h.injective hl) hkl)⟩
    · exact ⟨∅, by simp, fun _ _ k l hl _ ↦ (hr ⟨_, hl⟩).elim⟩

/-- **The representation basis is a link basis**, for a faithful unitary representation of a compact
group with a gap `c` of the electric energy of a link. The energy `C₂(J)` depends only on the
irreducible representation. -/
theorem exists_isLinkBasis_irrep {κ : Type*} [Fintype κ] [DecidableEq κ] (μ : Measure G)
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] (hD : Continuous D)
    (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ) (hinj : Function.Injective D) (R : IrrepFamily G d)
    {T : κ → lieAlgebra D} (hT : IsColourBasis T) {c : ℝ} (hc : HasLinkGap T c) :
    ∃ (b : Module.Basis (Σ J, d J × d J) ℂ (Space D)) (C₂ ℓ : ι → ℝ) (o : Σ J, d J × d J),
      IsIrrepBasis R b ∧ IsLinkBasis μ hD hU T b (fun x ↦ C₂ x.1) o c ∧
        IsIrrepLabel b C₂ ℓ o.1 c (2 * Fintype.card n ^ 2) := by
  classical
  obtain ⟨C₂, hC⟩ := exists_casimir_repBasis μ hD hU hinj R hT
  obtain ⟨o, hb⟩ := exists_isLinkBasis_of_eigen μ hD hU hT hc
    (haarInner_eq_repBasis μ hD R hU hinj) hC
  have hne : ∀ J : ι, ∃ k : Σ J, d J × d J, k.1 = J := fun J ↦ by
    obtain ⟨a⟩ := nonempty_of_isIrreducible _ (R.irreducible J)
    exact ⟨⟨J, a, a⟩, rfl⟩
  have hC₂ : ∀ K ≠ o.1, c ≤ C₂ K := fun K hK ↦ by
    obtain ⟨k, rfl⟩ := hne K
    exact hb.le_ev k fun h ↦ hK (by rw [h])
  -- the irreducible representations are countable
  have hcount : Countable ι := by
    have h1 : (Set.univ : Set (Σ J, d J × d J)).Countable := by
      refine (Set.countable_iUnion fun m : ℕ ↦ (hb.finite m).countable).mono fun k _ ↦ ?_
      obtain ⟨m, hm⟩ := exists_nat_ge (C₂ k.1)
      exact Set.mem_iUnion.2 ⟨m, hm⟩
    have := Set.countable_univ_iff.1 h1
    exact Function.Surjective.countable (f := Sigma.fst) hne
  obtain ⟨enc, henc⟩ := exists_injective_nat ι
  have hc0 := hc.pos
  let ℓ : ι → ℝ := fun K ↦ if K = o.1 then 0 else c / 4 * (1 + 1 / (1 + enc K))
  have hf : ∀ K, 0 < 1 / (1 + (enc K : ℝ)) ∧ 1 / (1 + (enc K : ℝ)) ≤ 1 := fun K ↦
    ⟨by positivity, (div_le_one (by positivity)).2 (by linarith [Nat.cast_nonneg (α := ℝ) (enc K)])⟩
  have hℓ : ∀ K ≠ o.1, c / 4 ≤ ℓ K := fun K hK ↦ by
    simp only [ℓ, ite_eq_right hK]
    nlinarith [hf K]
  refine ⟨_, C₂, ℓ, o, isIrrepBasis_repBasis μ hD R hU hinj, hb,
    ⟨ite_eq_left rfl, hb.ev_vacuum, hℓ, fun K ↦ ?_, fun K ↦ ?_, fun J K hJK ↦ ?_,
      fun J ↦ ?_⟩⟩
  · by_cases hK : K = o.1
    · rw [hK, show C₂ o.1 = 0 from hb.ev_vacuum]
      exact (ite_eq_left rfl).le
    · refine le_trans ?_ (hC₂ K hK)
      simp only [ℓ, ite_eq_right hK]
      nlinarith [hf K]
  · by_cases hK : K = o.1
    · rw [hK, show ℓ o.1 = 0 from ite_eq_left rfl]
      positivity
    · simp only [ℓ, ite_eq_right hK]
      nlinarith [hf K]
  · by_cases hJ : J = o.1
    · by_contra hne'
      have h1 := hℓ K fun h ↦ hne' (hJ.trans h.symm)
      rw [← hJK, hJ, show ℓ o.1 = 0 from ite_eq_left rfl] at h1
      linarith
    · by_cases hK : K = o.1
      · have h1 := hℓ J hJ
        rw [hJK, hK, show ℓ o.1 = 0 from ite_eq_left rfl] at h1
        linarith
      · simp only [ℓ, ite_eq_right hJ, ite_eq_right hK] at hJK
        have h1 := add_left_cancel (mul_left_cancel₀ (by positivity) hJK)
        rw [one_div, one_div, _root_.inv_inj] at h1
        exact henc (by exact_mod_cast add_left_cancel h1)
  · exact exists_finset_reach μ hD hU hinj R J

end YangMills

end LGT

end
