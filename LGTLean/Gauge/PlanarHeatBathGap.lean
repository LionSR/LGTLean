/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.PlanarHeatBathStar
import LGTLean.Net.HeatBathComparison
import LGTLean.Net.HeatBathHamiltonian

/-!
# A volume-independent Arrhenius bound for planar heat baths

An arbitrary compact second countable Hausdorff group, a continuous positive class
function with ratio at most `r`, a planar chart, and any rectangle in it. For the links
inside the rectangle the continuous-time single-link heat bath has inverse gap at most
`32 r²`. The side lengths, the boundary conditions and the group do not enter the bound.

First keep the links crossed by a path in the dual graph that visits every face in turn.
The faces then give a chain of two-site interactions. Next insert the omitted links one
at a time using `PlanarChart.poincare_insert_of_vertexStar`. This second step costs nothing
and requires no boundary mixing estimate.

The path and the insertion step can also be used in the presence of extra active boundary
links, as needed for periodic boundary conditions.

For finite groups the same estimate holds for the complex matrix Hamiltonian, by the
ground-state transform. This is a relaxation gap of the Euclidean heat bath. The spectrum
of the Kogut–Susskind Hamiltonian and the continuum limit are separate questions.
-/

noncomputable section

open MeasureTheory Finset

namespace LGT.PlanarChart

open HeatBath

variable {E G : Type*} [Group G] [TopologicalSpace G] {w : G → ℝ} {W : Weight E G}
  {M N : ℕ} (C : PlanarChart W.val w M N) {i₀ i₁ j₀ j₁ i t : ℕ}

/-! ### A dual path, going up the even columns and down the odd columns -/

private def turn (j₀ j₁ i : ℕ) : ℕ := if i % 2 = 0 then j₀ else j₁ - 1

private def level (j₀ j₁ i t : ℕ) : ℕ := if i % 2 = 0 then j₀ + t else j₁ - t

private def step (j₀ j₁ : ℕ) (p : ℕ × ℕ) : E :=
  if p.2 = 0 then C.v p.1 (turn j₀ j₁ p.1) else C.h p.1 (level j₀ j₁ p.1 p.2)

private def steps (i₀ i₁ j₀ j₁ : ℕ) : Finset (ℕ × ℕ) :=
  (Ico i₀ i₁ ×ˢ range (j₁ - j₀)).erase (i₀, 0)

private theorem mem_steps :
    (i, t) ∈ steps i₀ i₁ j₀ j₁ ↔ i₀ ≤ i ∧ i < i₁ ∧ t < j₁ - j₀ ∧ (t = 0 → i₀ < i) := by
  simp only [steps, mem_erase, mem_product, mem_Ico, mem_range, ne_eq, Prod.mk.injEq]
  omega

private theorem turn_bounds (h : j₀ < j₁) (i : ℕ) :
    j₀ ≤ turn j₀ j₁ i ∧ turn j₀ j₁ i < j₁ := by
  unfold turn
  split <;> omega

private theorem level_bounds (ht₀ : t ≠ 0) (ht : t < j₁ - j₀) (i : ℕ) :
    j₀ < level j₀ j₁ i t ∧ level j₀ j₁ i t < j₁ := by
  unfold level
  split <;> omega

private theorem step_inj (hi : i₁ ≤ M) (hj : j₁ ≤ N) :
    Set.InjOn (C.step j₀ j₁) (steps i₀ i₁ j₀ j₁) := by
  rintro ⟨i, s⟩ hs ⟨k, t⟩ ht h
  obtain ⟨_, hi', hs, his⟩ := mem_steps.mp hs
  obtain ⟨_, hk, ht, hkt⟩ := mem_steps.mp ht
  have hu := turn_bounds (by omega : j₀ < j₁) i
  have hv := turn_bounds (by omega : j₀ < j₁) k
  by_cases hs₀ : s = 0
  · by_cases ht₀ : t = 0
    · simp only [step, hs₀, ht₀, ite_true] at h
      have he := C.v_inj (hi'.trans_le hi).le (hu.2.trans_le hj) (by omega)
        (hk.trans_le hi) (hv.2.trans_le hj) h
      simp [he.1, hs₀, ht₀]
    · have hl := level_bounds ht₀ ht k
      simp only [step, hs₀, ht₀, ite_true, ite_false] at h
      exact (C.v_ne_h (hi'.trans_le hi).le (hu.2.trans_le hj) (hk.trans_le hi)
        (by omega) (hl.2.trans_le hj) h).elim
  have hl := level_bounds hs₀ hs i
  by_cases ht₀ : t = 0
  · simp only [step, hs₀, ht₀, ite_true, ite_false] at h
    exact (C.h_ne_v (hi'.trans_le hi) (hl.2.trans_le hj).le (by omega)
      (hk.trans_le hi) (hv.2.trans_le hj) h).elim
  have hl' := level_bounds ht₀ ht k
  simp only [step, hs₀, ht₀, ite_false] at h
  obtain ⟨rfl, hst⟩ := C.h_inj (hi'.trans_le hi) (hl.2.trans_le hj).le (hk.trans_le hi)
    (by omega) (hl'.2.trans_le hj) h
  refine Prod.ext rfl ?_
  change s = t
  unfold level at hst
  split at hst <;> omega

variable [DecidableEq E]

/-- The links crossed by the dual path through all faces of a rectangle. -/
def dualPath (i₀ i₁ j₀ j₁ : ℕ) : Finset E :=
  (steps i₀ i₁ j₀ j₁).image (C.step j₀ j₁)

/-- Restricting the set of columns preserves the order of traversal and
omits only links outside the smaller rectangle. -/
theorem dualPath_mono {k₀ k₁ : ℕ} (hl : k₀ ≤ i₀) (hr : i₁ ≤ k₁) :
    C.dualPath i₀ i₁ j₀ j₁ ⊆ C.dualPath k₀ k₁ j₀ j₁ := by
  refine image_subset_image fun p hp ↦ ?_
  obtain ⟨s, t⟩ := p
  rw [mem_steps] at hp ⊢
  omega

theorem dualPath_subset_region (hi : i₁ ≤ M) (hj : j₁ ≤ N) :
    C.dualPath i₀ i₁ j₀ j₁ ⊆ C.region i₀ i₁ j₀ j₁ := by
  intro e he
  obtain ⟨⟨i, t⟩, hp, rfl⟩ := mem_image.mp he
  obtain ⟨hil, hir, ht, h⟩ := mem_steps.mp hp
  by_cases ht₀ : t = 0
  · have hu := turn_bounds (by omega : j₀ < j₁) i
    simp only [step, ht₀, ite_true]
    exact (C.v_mem_region hi hj (by omega) (hu.2.trans_le hj)).mpr ⟨h ht₀, hir, hu⟩
  · have hu := level_bounds ht₀ ht i
    simp only [step, ht₀, ite_false]
    exact (C.h_mem_region hi hj (by omega) (hu.2.trans_le hj).le).mpr ⟨hil, hir, hu⟩

theorem h_mem_dualPath {j : ℕ} (hil : i₀ ≤ i) (hir : i < i₁) (hjl : j₀ < j)
    (hjr : j < j₁) : C.h i j ∈ C.dualPath i₀ i₁ j₀ j₁ := by
  by_cases h : i % 2 = 0
  · refine mem_image.mpr ⟨(i, j - j₀), mem_steps.mpr (by omega), ?_⟩
    simp only [step, level, h, show j - j₀ ≠ 0 by omega, ite_false, ite_true]
    congr 1
    omega
  · refine mem_image.mpr ⟨(i, j₁ - j), mem_steps.mpr (by omega), ?_⟩
    simp only [step, level, h, show j₁ - j ≠ 0 by omega, ite_false]
    congr 1
    omega

private theorem v_mem_dualPath (hil : i₀ < i) (hir : i < i₁) (h : j₀ < j₁) :
    C.v i (turn j₀ j₁ i) ∈ C.dualPath i₀ i₁ j₀ j₁ :=
  mem_image.mpr ⟨(i, 0), mem_steps.mpr (by omega), by simp [step]⟩

/-! ### Numbering faces and links -/

private theorem unique_digits {n i k s t : ℕ} (hs : s < n) (ht : t < n)
    (h : i * n + s = k * n + t) : i = k ∧ s = t := by
  rcases lt_trichotomy i k with hl | rfl | hg
  · have hh := Nat.mul_le_mul_right n hl
    rw [Nat.succ_mul] at hh
    omega
  · exact ⟨rfl, Nat.add_left_cancel h⟩
  · have hh := Nat.mul_le_mul_right n hg
    rw [Nat.succ_mul] at hh
    omega

/-- Position of a face in the alternating vertical traversal. -/
def faceIndex (j₀ j₁ : ℕ) (p : ℕ × ℕ) : ℕ :=
  p.1 * (j₁ - j₀) + if p.1 % 2 = 0 then p.2 - j₀ else j₁ - 1 - p.2

private theorem order_inj (i₀ i₁ j₀ j₁ : ℕ) :
    Set.InjOn (faceIndex j₀ j₁) ↑(Ico i₀ i₁ ×ˢ Ico j₀ j₁) := by
  rintro ⟨i, s⟩ hs ⟨k, t⟩ ht h
  simp only [mem_coe, mem_product, mem_Ico] at hs ht
  simp only [faceIndex] at h
  obtain ⟨rfl, hst⟩ := unique_digits (by split <;> omega) (by split <;> omega) h
  refine Prod.ext rfl ?_
  change s = t
  split at hst <;> omega

private theorem step_incident (hi : i₁ ≤ M) (hj : j₁ ≤ N) (hs : (i, t) ∈ steps i₀ i₁ j₀ j₁)
    {k l : ℕ} (hp : (k, l) ∈ Ico i₀ i₁ ×ˢ Ico j₀ j₁)
    (he : C.step j₀ j₁ (i, t) ∈ C.face (k, l)) :
    faceIndex j₀ j₁ (k, l) ≤ i * (j₁ - j₀) + t ∧
    i * (j₁ - j₀) + t ≤ faceIndex j₀ j₁ (k, l) + 1 := by
  obtain ⟨hil, hir, ht, h⟩ := mem_steps.mp hs
  simp only [mem_product, mem_Ico] at hp
  by_cases ht₀ : t = 0
  · have hu := turn_bounds (by omega : j₀ < j₁) i
    simp only [step, ht₀, ite_true] at he
    obtain ⟨hk, rfl⟩ := (C.v_mem_face (by omega) (hir.trans_le hi)
      (hu.2.trans_le hj) (by omega) (by omega)).mp he
    rcases hk with rfl | rfl <;>
      simp only [faceIndex, turn, Nat.succ_mul] <;> split_ifs <;> omega
  · have hu := level_bounds ht₀ ht i
    simp only [step, ht₀, ite_false] at he
    obtain ⟨rfl, hl⟩ := (C.h_mem_face (hir.trans_le hi) (by omega)
      (hu.2.trans_le hj) (by omega) (by omega)).mp he
    unfold level at hl
    simp only [faceIndex]
    split_ifs at * <;> omega

private theorem next_step {k l : ℕ} (hb : (k, l) ∈ Ico i₀ i₁ ×ˢ Ico j₀ j₁)
    (hlt : faceIndex j₀ j₁ (k, l) + 1 < i₁ * (j₁ - j₀)) :
    ∃ b ∈ steps i₀ i₁ j₀ j₁, b.1 * (j₁ - j₀) + b.2 = faceIndex j₀ j₁ (k, l) + 1 ∧
      C.step j₀ j₁ b ∈ C.face (k, l) := by
  simp only [mem_product, mem_Ico] at hb
  let s := if k % 2 = 0 then l - j₀ else j₁ - 1 - l
  have ho : faceIndex j₀ j₁ (k, l) = k * (j₁ - j₀) + s := rfl
  rw [ho] at hlt ⊢
  have hs : s < j₁ - j₀ := by unfold s; split <;> omega
  by_cases ht : s + 1 < j₁ - j₀
  · refine ⟨(k, s + 1), mem_steps.mpr (by omega), (add_assoc _ _ _).symm, ?_⟩
    simp only [step, Nat.succ_ne_zero, ite_false, level]
    unfold s
    split_ifs
    · rw [show j₀ + (l - j₀ + 1) = l + 1 by omega]
      simp [face]
    · rw [show j₁ - (j₁ - 1 - l + 1) = l by omega]
      simp [face]
  · have hki : k + 1 < i₁ := by
      by_contra! h
      have hi := Nat.mul_le_mul_right (j₁ - j₀) h
      rw [Nat.succ_mul] at hi
      omega
    refine ⟨(k + 1, 0), mem_steps.mpr (by omega), ?_, ?_⟩
    · rw [Nat.succ_mul]
      omega
    · have hu : turn j₀ j₁ (k + 1) = l := by
        unfold turn
        unfold s at ht
        split_ifs at * <;> omega
      simp [step, hu, face]

/-- There are injective orders on the path and on the faces such that face `k` can only
meet path links numbered `k` and `k + 1`. Every nonterminal face meets the latter. -/
theorem dualPath_order (hi : i₁ ≤ M) (hj : j₁ ≤ N) (i₀ j₀ : ℕ) :
    ∃ (p : E → ℕ) (q : ℕ × ℕ → ℕ), q = faceIndex j₀ j₁ ∧
      (∀ e ∈ C.dualPath i₀ i₁ j₀ j₁, p e < i₁ * (j₁ - j₀)) ∧ Set.InjOn p (C.dualPath i₀ i₁ j₀ j₁) ∧
      Set.InjOn q ↑(Ico i₀ i₁ ×ˢ Ico j₀ j₁) ∧
      (∀ b ∈ Ico i₀ i₁ ×ˢ Ico j₀ j₁, ∀ e ∈ C.dualPath i₀ i₁ j₀ j₁,
        e ∈ C.face b → q b ≤ p e ∧ p e ≤ q b + 1) ∧
      ∀ b ∈ Ico i₀ i₁ ×ˢ Ico j₀ j₁, q b < max ((C.dualPath i₀ i₁ j₀ j₁).sup p)
        ((Ico i₀ i₁ ×ˢ Ico j₀ j₁).sup q) →
        ∃ e ∈ C.dualPath i₀ i₁ j₀ j₁, p e = q b + 1 ∧ e ∈ C.face b := by
  let pos := Function.invFunOn (C.step j₀ j₁) (steps i₀ i₁ j₀ j₁)
  let p (e : E) := (pos e).1 * (j₁ - j₀) + (pos e).2
  have hp (b : ℕ × ℕ) (hb : b ∈ steps i₀ i₁ j₀ j₁) :
      p (C.step j₀ j₁ b) = b.1 * (j₁ - j₀) + b.2 := by
    unfold p pos
    rw [(C.step_inj hi hj).leftInvOn_invFunOn hb]
  have bound {i t : ℕ} (hi : i < i₁) (ht : t < j₁ - j₀) :
      i * (j₁ - j₀) + t < i₁ * (j₁ - j₀) := by
    have hu := Nat.mul_le_mul_right (j₁ - j₀) (Nat.succ_le_of_lt hi)
    rw [Nat.succ_mul] at hu
    omega
  refine ⟨p, faceIndex j₀ j₁, rfl, ?_, ?_, order_inj _ _ _ _, ?_, ?_⟩
  · intro e he
    obtain ⟨⟨i, t⟩, ht, rfl⟩ := mem_image.mp he
    rw [hp _ ht]
    exact bound (mem_steps.mp ht).2.1 (mem_steps.mp ht).2.2.1
  · intro e he f hf h
    obtain ⟨⟨i, s⟩, hs, rfl⟩ := mem_image.mp he
    obtain ⟨⟨k, t⟩, ht, rfl⟩ := mem_image.mp hf
    rw [hp _ hs, hp _ ht] at h
    obtain ⟨rfl, rfl⟩ := unique_digits (mem_steps.mp hs).2.2.1 (mem_steps.mp ht).2.2.1 h
    rfl
  · rintro ⟨k, l⟩ hb e he h
    obtain ⟨⟨i, t⟩, ht, rfl⟩ := mem_image.mp he
    rw [hp _ ht]
    exact C.step_incident hi hj ht hb h
  · rintro ⟨k, l⟩ hb h
    have hlt : faceIndex j₀ j₁ (k, l) + 1 < i₁ * (j₁ - j₀) := by
      rcases lt_max_iff.mp h with h | h
      · obtain ⟨e, he, hl⟩ := Finset.lt_sup_iff.mp h
        obtain ⟨⟨i, t⟩, ht, rfl⟩ := mem_image.mp he
        rw [hp _ ht] at hl
        exact lt_of_le_of_lt hl (bound (mem_steps.mp ht).2.1 (mem_steps.mp ht).2.2.1)
      · obtain ⟨⟨i, j⟩, hij, hl⟩ := Finset.lt_sup_iff.mp h
        simp only [mem_product, mem_Ico] at hij
        exact lt_of_le_of_lt hl (bound hij.1.2 (by split <;> omega))
    obtain ⟨b, hs, he, hf⟩ := C.next_step hb hlt
    exact ⟨C.step j₀ j₁ b, mem_image_of_mem _ hs, (hp _ hs).trans he, hf⟩

/-! ### Filling in all the other links of the rectangle -/

/-- A set containing the dual path and closed under completion of a vertex star
contains the entire interior. No boundary identification changes this argument. -/
theorem region_subset_of_dualPath {S : Finset E} (hp : C.dualPath i₀ i₁ j₀ j₁ ⊆ S)
    (hadd : ∀ i j, i₀ ≤ i → i + 1 < i₁ → j₀ ≤ j → j + 1 < j₁ →
      ∀ e ∈ C.vertexStar i j, C.vertexStar i j ⊆ insert e S → e ∈ S) :
    C.region i₀ i₁ j₀ j₁ ⊆ S := by
  intro e he
  obtain ⟨i, j, ⟨hil, hir, hjl, hjr⟩, rfl⟩ | ⟨i, j, ⟨hil, hir, hjl, hjr⟩, rfl⟩ :=
    C.exists_of_mem_region he
  · exact hp (C.h_mem_dualPath hil hir hjl hjr)
  obtain _ | i := i
  · omega
  have heq (s : ℕ) (hsl : j₀ ≤ s) (hsr : s + 1 < j₁) :
      C.v (i + 1) s ∈ S ↔ C.v (i + 1) (s + 1) ∈ S := by
    have h₁ := hp (C.h_mem_dualPath (by omega : i₀ ≤ i) (by omega) (by omega : j₀ < s + 1) hsr)
    have h₂ := hp (C.h_mem_dualPath hil.le hir (by omega : j₀ < s + 1) hsr)
    have add := hadd i s (by omega) hir hsl hsr
    constructor <;> intro hv <;> apply add <;>
      simp [vertexStar_eq, insert_subset_iff, singleton_subset_iff, h₁, h₂, hv]
  have column (t : ℕ) (ht : j₀ ≤ t) :
      t < j₁ → (C.v (i + 1) j₀ ∈ S ↔ C.v (i + 1) t ∈ S) := by
    induction t, ht using Nat.le_induction with
    | base => exact fun _ ↦ Iff.rfl
    | succ s hsl ih => exact fun hsr ↦ (ih (by omega)).trans (heq s hsl hsr)
  have hu := turn_bounds (by omega : j₀ < j₁) (i + 1)
  exact (column j hjl hjr).mp ((column _ hu.1 hu.2).mpr
    (hp (C.v_mem_dualPath hil hir (by omega))))

/-- Complete a dual path by stars, for any property stable under the individual
insertions. Extra links can be present from the start. -/
theorem extend_dualPath (hi : i₁ ≤ M) (hj : j₁ ≤ N) {A : Finset E}
    {P : Finset E → Prop} (h : P (C.dualPath i₀ i₁ j₀ j₁ ∪ A))
    (hstar : ∀ i j, i + 1 < M → j + 1 < N → ∀ S e, e ∈ C.vertexStar i j →
      C.vertexStar i j ⊆ insert e S → P S → P (insert e S)) :
    P (C.region i₀ i₁ j₀ j₁ ∪ A) := by
  refine Weight.extend_by_insert h
    (union_subset_union (C.dualPath_subset_region hi hj) subset_rfl) ?_
  intro S hS _ hs hmax
  obtain ⟨hp, ha⟩ := union_subset_iff.mp hS
  refine union_subset (C.region_subset_of_dualPath hp ?_) ha
  intro i j hil hir hjl hjr e he hm
  have his := hir.trans_le hi
  have hjs := hjr.trans_le hj
  have hsub := C.vertexStar_subset_region his hjs hi hj hil hir hjl hjr
  exact hmax e (mem_union_left _ (hsub he)) (hstar i j his hjs S e he hm hs)

variable [IsTopologicalGroup G] [Fintype E] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (ν : Measure G) [IsProbabilityMeasure ν] [ν.IsHaarMeasure] {a r : ℝ}
  (hw : PlaquetteBounds w a r)

include hw in
/-- Haar integration of the dual path already gives the full marginal of the
rectangle. The remaining gauge variables contribute a factor one. -/
theorem marginal_dualPath (hi : i₁ ≤ M) (hj : j₁ ≤ N) (i₀ j₀ : ℕ) :
    W.marginal (fun _ ↦ ν) (C.dualPath i₀ i₁ j₀ j₁) =
      W.marginal (fun _ ↦ ν) (C.region i₀ i₁ j₀ j₁) := by
  let J := C.dualPath i₀ i₁ j₀ j₁
  have h : Off (C.region i₀ i₁ j₀ j₁) (W.marginal (fun _ ↦ ν) J).val := by
    rw [← union_empty (C.region _ _ _ _)]
    refine C.extend_dualPath hi hj (P := fun S ↦ Off S (W.marginal (fun _ ↦ ν) J).val)
      ?_ (fun _ _ h₁ h₂ _ _ he hm ↦ C.off_marginal_of_vertexStar hw ν h₁ h₂ he hm)
    rw [union_empty]
    exact resample_off _ _ _
  have h' := resample_fixed (fun _ ↦ ν) h
  change resample _ _ (resample _ _ W.val) = _ at h'
  rw [resample_resample, union_eq_left.mpr (C.dualPath_subset_region hi hj)] at h'
  exact Weight.ext h'.symm

include C hw in
/-- Starting with a bound on the dual path and any extra links `A`, fill in all interior
links without changing the bound. -/
theorem poincare_extend_dualPath (hi : i₁ ≤ M) (hj : j₁ ≤ N) {A : Finset E} {K : ℝ}
    (hK : 16 * r ^ 2 ≤ K) (h : W.Poincare (fun _ ↦ ν) (C.dualPath i₀ i₁ j₀ j₁ ∪ A) K) :
    W.Poincare (fun _ ↦ ν) (C.region i₀ i₁ j₀ j₁ ∪ A) K := by
  exact C.extend_dualPath hi hj (P := fun S ↦ W.Poincare (fun _ ↦ ν) S K) h
    (fun _ _ h₁ h₂ _ _ he hm ↦ C.poincare_insert_of_vertexStar hw ν h₁ h₂ he hm hK)

include hw in
/-- The path order, single-bond cuts and finite scans used with either a
pointwise bound or an averaged strip bound. -/
theorem dualPath_scan (hi : i₁ ≤ M) (hj : j₁ ≤ N) (i₀ j₀ : ℕ) :
    let A := C.dualPath i₀ i₁ j₀ j₁
    let I := Ico i₀ i₁ ×ˢ Ico j₀ j₁
    let q := faceIndex j₀ j₁
    ∃ p : E → ℕ, Set.InjOn p A ∧ (∀ e ∈ A, p e < i₁ * (j₁ - j₀)) ∧
      Set.InjOn q I ∧ (∀ b ∈ I, ∀ e ∈ A, e ∈ C.face b → q b ≤ p e ∧ p e ≤ q b + 1) ∧
      (∀ k, W.Cut (A.filter fun e ↦ k ≤ p e) (A.filter fun e ↦ p e < k) r) ∧
      (∀ k, W.Cut (A.filter fun e ↦ k + 1 ≤ p e) (A.filter fun e ↦ p e < k) 1) ∧
      W.ScanBound (fun _ ↦ ν) (fun k ↦ A.filter fun e ↦ k ≤ p e) r := by
  obtain ⟨p, q, hpos, hbound, hp, hq, hb, hnext⟩ := C.dualPath_order hi hj i₀ j₀
  obtain ⟨u, hu, hoff, he⟩ := C.factorization hw (i₀ := i₀) (j₀ := j₀) hi hj
  let A := C.dualPath i₀ i₁ j₀ j₁
  let I := Ico i₀ i₁ ×ˢ Ico j₀ j₁
  have hs : ∀ b ∈ I, Off (A.filter fun e ↦ p e < 1 * q b ∨ 1 * q b + 1 < p e)
      (C.factor hw b) := by
    intro b hb'
    apply C.off_factor
    refine disjoint_left.mpr fun e he hface ↦ ?_
    obtain ⟨he, hbad⟩ := mem_filter.mp he
    have h := hb b hb' e he hface
    omega
  have hbal : ∀ b ∈ I, 1 * q b + 1 ≤ A.sup p →
      ∃ e ∈ A, p e = 1 * q b + 1 ∧ Off A (resample (fun _ ↦ ν) {e} (C.factor hw b)) := by
    rintro ⟨k, l⟩ h hle
    rw [one_mul] at hle ⊢
    obtain ⟨e, he, hp, hf⟩ := hnext _ h (lt_max_iff.mpr (.inl hle))
    simp only [I, mem_product, mem_Ico] at h
    exact ⟨e, he, hp, C.off_resample_factor hw ν hi hj (h.1.2.trans_le hi)
      (h.2.2.trans_le hj) (C.dualPath_subset_region hi hj he) hf⟩
  have hu' := hoff.subset (C.dualPath_subset_region hi hj)
  obtain ⟨hc, hs'⟩ := W.interval_cuts A p hw.one_le I q hq hu hu' he (d := 1)
    (a := fun _ ↦ a) (fun _ _ ↦ hw.lower_pos) (fun _ _ _ ↦ hw.bounds _) hs
  dsimp only
  rw [← hpos]
  refine ⟨p, hp, hbound, hq, hb, ?_, hs', ?_⟩
  · intro k
    obtain ⟨L, R, _, hl, hr, he⟩ := hc k
    exact Weight.Cut.symm ⟨L, R, hl, hr, he⟩
  · exact W.scanBound_of_balanced_intervals (fun _ ↦ ν) A p hp hw.one_le (d := 1)
      (by decide) I q hq hu hu' he (a := fun _ ↦ a) (fun _ _ ↦ hw.lower_pos)
      (fun _ _ _ ↦ hw.bounds _) hs hbal

include hw in
private theorem dualPath_estimates (hi : i₁ ≤ M) (hj : j₁ ≤ N) (i₀ j₀ : ℕ) :
    W.Poincare (fun _ ↦ ν) (C.dualPath i₀ i₁ j₀ j₁) (32 * r ^ 2) ∧
    W.Tensorizes (fun _ ↦ ν) (C.dualPath i₀ i₁ j₀ j₁) (15360 * r ^ 2 * (1 + Real.log r) ^ 2) := by
  obtain ⟨p, hp, -, -, -, hc, hs, hb⟩ := C.dualPath_scan ν hw hi hj i₀ j₀
  constructor
  · intro f
    simpa only [Nat.cast_one, mul_one, pow_two, mul_assoc] using
      W.energy_le_of_order_of_scan (fun _ ↦ ν) _ p hp hw.one_le hc (d := 1) (by decide)
        hs (zero_le_one.trans hw.one_le) hb f
  · simpa only [Nat.cast_one, mul_one, pow_two, mul_assoc] using
      W.tensorizes_of_order_of_scan (fun _ ↦ ν) _ p hp hw.one_le hc (d := 1) (by decide)
        hs le_rfl hb

include hw in
/-- **Uniform planar Poincaré inequality.** The inverse gap of the rate-one single-link heat
bath inside any rectangle is at most `32 r²`, uniformly in its dimensions, exterior and
compact gauge group. Each face factor takes values between `a` and `r a`, with `a > 0`. -/
theorem poincare_region (hi : i₁ ≤ M) (hj : j₁ ≤ N) (i₀ j₀ : ℕ) :
    W.Poincare (fun _ ↦ ν) (C.region i₀ i₁ j₀ j₁) (32 * r ^ 2) := by
  rw [← union_empty (C.region _ _ _ _)]
  apply C.poincare_extend_dualPath ν hw hi hj
    (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _))
  rw [union_empty]
  exact (C.dualPath_estimates ν hw hi hj i₀ j₀).1

omit [ν.IsHaarMeasure] [IsTopologicalGroup G] in
/-- Extend arbitrary entropy estimates from the path. Only the entropy
increment for completing a star is needed, and every link is charged at
most twice. -/
theorem tensorizes_extend_dualPath (hi : i₁ ≤ M) (hj : j₁ ≤ N) {K L : ℝ}
    (hK : 0 ≤ K) (hL : 0 ≤ L)
    (h : W.Tensorizes (fun _ ↦ ν) (C.dualPath i₀ i₁ j₀ j₁) K)
    (hinc : ∀ i j, i + 1 < M → j + 1 < N → ∀ e ∈ C.vertexStar i j,
      ∀ S, C.vertexStar i j ⊆ insert e S → ∀ F,
      W.entropy (fun _ ↦ ν) (insert e S) F ≤ W.entropy (fun _ ↦ ν) S F +
        L * ∑ b ∈ C.vertexStar i j, W.entropy (fun _ ↦ ν) {b} F) :
    W.Tensorizes (fun _ ↦ ν) (C.region i₀ i₁ j₀ j₁) (K + L * 2) := by
  let I := Ico i₀ (i₁ - 1) ×ˢ Ico j₀ (j₁ - 1)
  let U := fun b : ℕ × ℕ ↦ C.vertexStar b.1 b.2
  have hd (b) (hb : b ∈ I) : b.1 + 1 < M ∧ b.2 + 1 < N := by
    simp only [I, mem_product, mem_Ico] at hb
    omega
  have hsub (b) (hb : b ∈ I) : U b ⊆ C.region i₀ i₁ j₀ j₁ := by
    obtain ⟨hi', hj'⟩ := hd b hb
    simp only [I, mem_product, mem_Ico] at hb
    exact C.vertexStar_subset_region hi' hj' hi hj hb.1.1 (by omega) hb.2.1 (by omega)
  have ha := h.extend_of_increments hK (C.dualPath_subset_region hi hj) I U hsub hL
    (fun b hb ↦ hinc b.1 b.2 (hd b hb).1 (hd b hb).2)
    (D := 2) (fun e _ ↦ C.card_vertexStars_le_two I hd e) (by
      intro S hp hclose
      apply C.region_subset_of_dualPath hp
      intro i j hil hir hjl hjr
      exact hclose (i, j) (by simp [I]; omega))
  simpa only [Nat.cast_ofNat] using ha

include hw in
/-- **Uniform planar entropy tensorization.** For strictly positive continuous densities,
the entropy on the entire interior is bounded by the sum of the single-link entropies
times `17920 r² (1 + log r)²`, independently of the rectangle and its boundary. -/
theorem tensorizes_region (hi : i₁ ≤ M) (hj : j₁ ≤ N) (i₀ j₀ : ℕ) :
    W.Tensorizes (fun _ ↦ ν) (C.region i₀ i₁ j₀ j₁)
      (17920 * r ^ 2 * (1 + Real.log r) ^ 2) := by
  have hl := Real.log_nonneg hw.one_le
  have h := (C.dualPath_estimates ν hw hi hj i₀ j₀).2
  refine (C.tensorizes_extend_dualPath ν hi hj (by positivity)
    (L := 1280 * r ^ 2 * (1 + 2 * Real.log r)) (by positivity) h ?_).mono ?_
  · intro i j hi' hj' e he S hm F
    exact (C.entropy_insert_of_vertexStar hw ν hi' hj' he hm F).trans
      (add_le_add le_rfl (C.tensorizes_vertexStar hw ν hi' hj' F))
  · nlinarith only [_root_.sq_nonneg (r * Real.log r)]

/-! ### Beyond the heat bath -/

include hw in
omit [Fintype E] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
/-- At a single interior link, at most two plaquettes change. Both comparison factors
in this cut are independent of the link. -/
theorem cut_singleton (hi : i₁ ≤ M) (hj : j₁ ≤ N) {e : E}
    (he : e ∈ C.region i₀ i₁ j₀ j₁) : W.Cut {e} {e} (r ^ 2) := by
  obtain ⟨u, hu, hoff, hw'⟩ := C.factorization hw (i₀ := i₀) (j₀ := j₀) hi hj
  obtain ⟨p, q, hp⟩ : ∃ p q : ℕ × ℕ, ∀ b ∈ Ico i₀ i₁ ×ˢ Ico j₀ j₁,
      e ∈ C.face b → b = p ∨ b = q := by
    obtain ⟨i, j, h, rfl⟩ | ⟨i, j, h, rfl⟩ := C.exists_of_mem_region he
    · refine ⟨(i, j), (i, j - 1), ?_⟩
      rintro ⟨k, l⟩ hb
      simp only [mem_product, mem_Ico] at hb
      rw [C.h_mem_face (by omega) (by omega) (by omega) (by omega) (by omega)]
      simp only [Prod.mk.injEq]
      omega
    · refine ⟨(i, j), (i - 1, j), ?_⟩
      rintro ⟨k, l⟩ hb
      simp only [mem_product, mem_Ico] at hb
      rw [C.v_mem_face (by omega) (by omega) (by omega) (by omega) (by omega)]
      simp only [Prod.mk.injEq]
      omega
  refine Weight.cut_of_product _ {p, q} ((card_insert_le _ _).trans (by simp)) hu
    (hoff.subset (by simpa using he)) hw' hw.one_le (a := fun _ ↦ a)
    (fun _ _ ↦ hw.lower_pos) (fun _ _ _ ↦ hw.bounds _) ?_
  exact fun b hb hn ↦ .inl (C.off_factor hw (disjoint_singleton_left.mpr fun hf ↦
    hn (by simpa using hp b hb hf)))

include hw in
/-- Transfer any reference Haar variance bound on one-coordinate slices, with cost
`32 r⁴` on a rectangle. -/
theorem energy_region_of_singleSite (hi : i₁ ≤ M) (hj : j₁ ≤ N)
    {f : C(E → G, ℝ)} {q : E → C(E → G, ℝ)}
    (hq : ∀ e ∈ C.region i₀ i₁ j₀ j₁, 0 ≤ q e)
    (hsite : ∀ e ∈ C.region i₀ i₁ j₀ j₁, ∀ x,
      referenceVariance ν (fun t ↦ f (Function.update x e t)) ≤
        ∫ t, q e (Function.update x e t) ∂ν) :
    W.energy (fun _ ↦ ν) (C.region i₀ i₁ j₀ j₁) f ≤
      32 * r ^ 4 * ∑ e ∈ C.region i₀ i₁ j₀ j₁, W.mass (fun _ ↦ ν) (q e) := by
  rw [show 32 * r ^ 4 = 32 * r ^ 2 * r ^ 2 by ring]
  exact (C.poincare_region ν hw hi hj i₀ j₀).of_singleSite (by positivity) (sq_nonneg _)
    (fun _ he ↦ C.cut_singleton hw hi hj he) hq hsite

include hw in
/-- Transfer a one-site entropy bound on the reference Haar measure, for example the
gradient log-Sobolev inequality, at cost `17920 r⁴ (1 + log r)²` in a rectangle. -/
theorem entropyOf_region_of_singleSite (hi : i₁ ≤ M) (hj : j₁ ≤ N)
    {f : C(E → G, ℝ)} (hf : 0 ≤ f) {q : E → C(E → G, ℝ)}
    (hq : ∀ e ∈ C.region i₀ i₁ j₀ j₁, 0 ≤ q e)
    (hsite : ∀ e ∈ C.region i₀ i₁ j₀ j₁, ∀ x,
      referenceEntropy ν (fun t ↦ f (Function.update x e t)) ≤
        ∫ t, q e (Function.update x e t) ∂ν) :
    W.entropyOf (fun _ ↦ ν) (C.region i₀ i₁ j₀ j₁) f ≤
      17920 * r ^ 4 * (1 + Real.log r) ^ 2 *
        ∑ e ∈ C.region i₀ i₁ j₀ j₁, W.mass (fun _ ↦ ν) (q e) := by
  rw [show 17920 * r ^ 4 * (1 + Real.log r) ^ 2 =
    17920 * r ^ 2 * (1 + Real.log r) ^ 2 * r ^ 2 by ring]
  exact (C.tensorizes_region ν hw hi hj i₀ j₀).of_singleSite (by positivity) (sq_nonneg _)
    (fun _ he ↦ C.cut_singleton hw hi hj he) hf hq hsite

end LGT.PlanarChart

/-! ### Finite gauge groups, in the matrix formulation -/

namespace LGT

open HeatBath

/-- The matrix gap in a rectangle with an explicit bound independent of the finite group,
the exterior interactions, the boundary data, and both side lengths. -/
theorem PlanarChart.hasHeatBathGap_region {E G : Type*} [Group G] [Fintype G]
    [DecidableEq G] [Fintype E] [DecidableEq E] {W : (E → G) → ℝ} {w : G → ℝ} {M N : ℕ}
    (C : PlanarChart W w M N) {a r : ℝ} (ha : 0 < a) (hb : ∀ g, a ≤ w g ∧ w g ≤ r * a)
    (hclass : ∀ g h, w (h * g * h⁻¹) = w g) {i₁ j₁ : ℕ} (hi : i₁ ≤ M) (hj : j₁ ≤ N)
    (i₀ j₀ : ℕ) : HasHeatBathGap W (C.region i₀ i₁ j₀ j₁) (32 * r ^ 2)⁻¹ := by
  let : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  let : MeasurableSpace G := borel G
  have : BorelSpace G := ⟨rfl⟩
  let ν : Measure G := Measure.haarMeasure ⊤
  have : IsProbabilityMeasure ν := ⟨by simpa using Measure.haarMeasure_self (G := G) (K₀ := ⊤)⟩
  have hw : PlaquetteBounds w a r := ⟨continuous_of_discreteTopology, hclass, ha, hb⟩
  let U : Weight E G := ⟨⟨W, continuous_of_discreteTopology⟩, C.weight_pos hw.pos⟩
  let D : PlanarChart U.val w M N := C
  have hr := hw.one_le
  exact (D.poincare_region ν hw hi hj i₀ j₀).hasHeatBathGap (by positivity)

/-- **A gap at every coupling in two space-time dimensions.** Let `G` be a finite gauge group and
`w` a positive class function on `G`. There is `γ > 0`, depending on `w` only, such that for the
links inside every rectangle of plaquettes with the Boltzmann factor `w`, in every finite system,
the heat-bath operator has the gap `γ`,
```
γ (1 - P_R) ≤ ∑ e ∈ R, (1 - P_{e}),
```
uniformly in the size and the shape of the rectangle, the configuration on its boundary and the rest
of the system. A torus is `LGT.exists_forall_hasHeatBathGap_torus`. -/
theorem exists_forall_hasHeatBathGap_region.{u, v} {G : Type u} [Group G] [Fintype G]
    [DecidableEq G] {w : G → ℝ} (hw : ∀ g, 0 < w g) (hclass : ∀ g h, w (h * g * h⁻¹) = w g) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ (E : Type v) [Fintype E] [DecidableEq E] (W : (E → G) → ℝ) (M N : ℕ)
      (C : PlanarChart W w M N) (i₀ i₁ j₀ j₁ : ℕ), i₁ ≤ M → j₁ ≤ N →
        HasHeatBathGap W (C.region i₀ i₁ j₀ j₁) γ := by
  let : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  obtain ⟨a, r, hb⟩ := PlaquetteBounds.exists_of_pos continuous_of_discreteTopology hw hclass
  have hr := hb.one_le
  exact ⟨(32 * r ^ 2)⁻¹, by positivity, fun _ _ _ _ _ _ C i₀ _ j₀ _ hi hj ↦
    C.hasHeatBathGap_region hb.lower_pos hb.bounds hclass hi hj i₀ j₀⟩

end LGT
