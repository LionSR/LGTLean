/-
Copyright (c) 2027 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.WilsonDegree
import LGTLean.Models.YangMills.LocalMultiplier
import LGTLean.Models.YangMills.WilsonConjugation
import LGTLean.Rep.LoopPolynomial

/-!
# Inserting a Wilson polynomial on free links

The multiplier of a Wilson polynomial `A` is the wave function of `A 1`.
Thus `A` acts by a scalar multiple of an isometry on states that are constant
on the support of the polynomial. Conversely, given a polynomial in a holonomy
we construct the operator and control its degree in each link.

This is the passage from one loop to a lattice in the question of
arXiv:1701.06941, §4.2, lines 1757–1768.
-/

open Matrix ManyBody MeasureTheory
open scoped TensorProduct

noncomputable section

namespace LGT.YangMills

open RepFunctions

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] {Λ : Lattice V E}
variable {d : E → ℕ} {S : Finset E}
  {A : Module.End ℂ ((⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D))}
  {φ ψ : (⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)}

theorem wave_of_wilsonDegree (h : (system Λ (noMatter V D)).WilsonDegree d A)
    (ψ : (⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) (u : E → G) :
    wave (A ψ) u = wave (A (pureVacuum D V E)) u * wave ψ u := by
  induction h generalizing ψ with
  | one => rw [one_apply_eq_self, one_apply_eq_self, wave_pureVacuum, one_mul]
  | zero => simp [wave]
  | line p i j =>
    have h (φ : (⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) :
        wave ((system Λ (noMatter V D)).wilsonLine p i j φ) u =
          D (p.holonomy u) i j * wave φ u :=
      evalConfig_wilsonLine Λ (noMatter V D) _ u p i j φ
    rw [h, h, wave_pureVacuum, mul_one]
  | add _ _ h h' =>
    simp only [wave, LinearMap.add_apply, map_add, add_mul] at h h' ⊢
    rw [h ψ, h' ψ]
  | smul _ c h =>
    simp only [wave, LinearMap.smul_apply, map_smul, smul_eq_mul] at h ⊢
    rw [h ψ, mul_assoc]
  | mul _ _ h h' =>
    rw [mul_apply_eq_comp, mul_apply_eq_comp]
    conv_rhs => rw [h]
    rw [h, h', mul_assoc]
  | mono _ _ h => exact h ψ

omit [Fintype V] [Fintype E] in
theorem wilsonDegree_mem_constantOnLinks (h : (system Λ (noMatter V D)).WilsonDegree d A)
    (hd : ∀ e ∈ S, d e = 0) (hφ : φ ∈ constantOnLinks D Λ S) :
    A φ ∈ constantOnLinks D Λ S := by
  intro e he K hK
  rw [← mul_apply_eq_comp, (h.commute_linkEmb (hd e he) K).eq, mul_apply_eq_comp,
    hφ e he K hK, map_zero]

/-- On inputs constant on the supporting links, the norm factor depends only on
the polynomial. -/
theorem latticeInner_of_wilsonDegree [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsProbabilityMeasure μ]
    (hD : Continuous D) (h : (system Λ (noMatter V D)).WilsonDegree d A)
    (hd : ∀ e ∉ S, d e = 0) (hφ : φ ∈ constantOnLinks D Λ S)
    (hψ : ψ ∈ constantOnLinks D Λ S) :
    latticeInner (noMatterBasis V) μ (A φ) (A ψ) =
      ((latticeInner (noMatterBasis V) μ (A (pureVacuum D V E)) (A (pureVacuum D V E))).re : ℂ) *
      latticeInner (noMatterBasis V) μ φ ψ := by
  refine latticeInner_of_mul_constantOnLinks μ hD (wave_of_wilsonDegree h) ?_ hφ hψ
  intro u v huv
  have hc := wilsonDegree_mem_constantOnLinks (S := Sᶜ) h
    (fun e he ↦ hd e (Finset.mem_compl.mp he)) pureVacuum_mem_constantOnLinks
  exact wave_eq_of_mem_constantOnLinks hc (fun e he ↦ huv e (by simpa using he))

variable {x y : V} (p : Λ.Path x y)

private theorem exists_wilson_monomial (k : ℕ) (i j : Fin k → n) :
    ∃ B, (system Λ (noMatter V D)).WilsonDegree (fun e ↦ k * p.linkList.count e) B ∧
      ∀ φ u, wave (B φ) u = (∏ l, D (p.holonomy u) (i l) (j l)) * wave φ u := by
  induction k with
  | zero =>
    refine ⟨1, GaugeSystem.WilsonDegree.one.mono (fun e ↦ Nat.zero_le _), fun φ u ↦ ?_⟩
    rw [one_apply_eq_self, Fintype.prod_empty, one_mul]
  | succ k ih =>
    obtain ⟨B, hB, h⟩ := ih (fun l ↦ i l.succ) (fun l ↦ j l.succ)
    refine ⟨_, ((GaugeSystem.WilsonDegree.line p (i 0) (j 0)).mul hB).mono ?_, fun φ u ↦ ?_⟩
    · intro e
      simp only [Pi.add_apply, Nat.succ_mul, add_comm]
      exact le_rfl
    · rw [mul_apply_eq_comp, Fin.prod_univ_succ, mul_assoc, ← h]
      exact evalConfig_wilsonLine Λ (noMatter V D) _ u p _ _ _

/-- A polynomial of degree `r` in the holonomy of a path costs at most `r`
per traversal of each link. -/
theorem exists_wilsonDegree_of_mem_loopPolynomials {r : ℕ} {f : G → ℂ}
    (hf : f ∈ loopPolynomials D r) :
    ∃ B, (system Λ (noMatter V D)).WilsonDegree (fun e ↦ r * p.linkList.count e) B ∧
      ∀ φ u, wave (B φ) u = f (p.holonomy u) * wave φ u := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨k, hk, i, j, rfl⟩ := hf
    obtain ⟨B, hB, h⟩ := exists_wilson_monomial (D := D) p k i j
    exact ⟨B, hB.mono (fun _ ↦ Nat.mul_le_mul_right _ hk), h⟩
  | zero => exact ⟨0, .zero _, fun φ u ↦ by simp [wave]⟩
  | add f g _ _ ih ih' =>
    obtain ⟨B, hB, h⟩ := ih
    obtain ⟨B', hB', h'⟩ := ih'
    refine ⟨_, hB.add hB', fun φ u ↦ ?_⟩
    simp only [wave, LinearMap.add_apply, map_add, Pi.add_apply, add_mul] at h h' ⊢
    rw [h, h']
  | smul c f _ ih =>
    obtain ⟨B, hB, h⟩ := ih
    refine ⟨_, hB.smul c, fun φ u ↦ ?_⟩
    simp only [wave, LinearMap.smul_apply, map_smul, Pi.smul_apply, smul_eq_mul] at h ⊢
    rw [h, mul_assoc]

end LGT.YangMills
