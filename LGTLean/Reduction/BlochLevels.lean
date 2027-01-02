/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.BlochMatrixLimit
import LGTLean.Reduction.BlochBasis
import Mathlib.Analysis.Matrix.Spectrum

/-!
# Ordered energies of a continuous Bloch matrix

An infinite-volume Bloch matrix need not itself be Hermitian. Its
characteristic polynomial is that of a Hermitian matrix at each real
momentum. A continuous choice of Hermitian representatives would be a
stronger hypothesis than we need.

On a bounded energy interval the nonincreasing lists of a fixed length
form a compact set. Their monic polynomials distinguish them, so the
ordered energies are continuous even at crossings. A change in the trace
then forces an entire interval of energies in the union of the spectra.
-/

open Matrix Polynomial Topology

noncomputable section

namespace LGT

section Lists

variable {n : ℕ}

private theorem sort_list_of_antitone {E : Fin n → ℝ} (hE : Antitone E) :
    (((Multiset.map (fun i ↦ (E i : ℂ)) Finset.univ.val).map Complex.re).sort (· ≥ ·)) =
      List.ofFn E := by
  simp_rw [Fin.univ_val_map, Multiset.map_coe, List.map_ofFn, Function.comp_def,
    Complex.ofReal_re, Multiset.coe_sort]
  apply List.mergeSort_of_pairwise
  simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]
  exact hE.sortedGE_ofFn

private theorem sort_roots_of_antitone {E : Fin n → ℝ} (hE : Antitone E) :
    (((∏ i, (X - C (E i : ℂ))).roots.map Complex.re).sort (· ≥ ·)) = List.ofFn E := by
  have he : (∏ i, (X - C (E i : ℂ))).roots =
      Multiset.map (fun i ↦ (E i : ℂ)) Finset.univ.val := by
    rw [Polynomial.roots_prod]
    · simp
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  rw [he, sort_list_of_antitone hE]

private theorem isCompact_ordered_lists (l u : ℝ) :
    IsCompact {E : Fin n → ℝ | (∀ i, E i ∈ Set.Icc l u) ∧ Antitone E} := by
  have ha : IsClosed {E : Fin n → ℝ | Antitone E} := by
    have eq : {E : Fin n → ℝ | Antitone E} =
        ⋂ i, ⋂ j, ⋂ (_ : i ≤ j), {E : Fin n → ℝ | E j ≤ E i} := by
      ext E
      simp only [Set.mem_ofPred, Set.mem_iInter, Antitone]
    rw [eq]
    exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
      isClosed_le (continuous_apply j) (continuous_apply i)
  have hb : IsCompact {E : Fin n → ℝ | ∀ i, E i ∈ Set.Icc l u} := by
    have hc := isCompact_univ_pi fun _ : Fin n ↦ isCompact_Icc (a := l) (b := u)
    simpa only [Set.pi, Set.mem_univ, forall_const] using hc
  exact hb.inter_right ha

/-- Continuity of a bounded list of real characteristic roots in
nonincreasing order, without choosing eigenvectors continuously. -/
private theorem continuous_ordered_list {P : Type*} [TopologicalSpace P] {E : P → Fin n → ℝ}
    {l u : ℝ} (ho : ∀ k, Antitone (E k)) (hb : ∀ k i, E k i ∈ Set.Icc l u)
    (hc : ∀ z : ℂ, Continuous (fun k ↦ ∏ i, (z - E k i))) : Continuous E := by
  let S := {v : Fin n → ℝ | (∀ i, v i ∈ Set.Icc l u) ∧ Antitone v}
  let f : P → S := fun k ↦ ⟨E k, hb k, ho k⟩
  let F : S → ℂ → ℂ := fun v z ↦ ∏ i, (z - v.val i)
  have : CompactSpace S := isCompact_iff_compactSpace.1 (isCompact_ordered_lists l u)
  have hi : Function.Injective F := by
    intro v w h
    have hpoly : ∏ i, (X - C (v.val i : ℂ)) = ∏ i, (X - C (w.val i : ℂ)) := by
      refine Polynomial.funext fun z ↦ ?_
      simpa only [Polynomial.eval_prod, eval_sub, eval_X, eval_C] using
        (show ∏ i, (z - v.val i) = ∏ i, (z - w.val i) from congrFun h z)
    apply Subtype.ext
    rw [← List.ofFn_inj, ← sort_roots_of_antitone v.property.2,
      ← sort_roots_of_antitone w.property.2, hpoly]
  have hF : Continuous F := by
    apply continuous_pi
    intro z
    exact continuous_finsetProd _ fun i _ ↦ continuous_const.sub
      (Complex.continuous_ofReal.comp ((continuous_apply i).comp continuous_subtypeVal))
  have hf : Continuous f :=
    (hF.isClosedEmbedding hi).toIsInducing.continuous_iff.2 (continuous_pi hc)
  exact continuous_subtypeVal.comp hf

end Lists

section Levels

variable {P Q : Type*} [TopologicalSpace P] [Fintype Q] [DecidableEq Q]
    {M : P → Matrix Q Q ℂ} {E : P → Fin (Fintype.card Q) → ℝ}

/-- The real energies in nonincreasing order, retaining every multiplicity. -/
structure IsOrderedBlochSpectrum (M : P → Matrix Q Q ℂ)
    (E : P → Fin (Fintype.card Q) → ℝ) : Prop where
  continuous : Continuous E
  ordered (k) : Antitone (E k)
  roots (k) : (M k).charpoly.roots =
    Multiset.map (fun i ↦ (E k i : ℂ)) Finset.univ.val

theorem IsOrderedBlochSpectrum.mem_iff (h : IsOrderedBlochSpectrum M E) (k : P) (z : ℂ) :
    z ∈ spectrum ℂ (M k) ↔ ∃ i, (E k i : ℂ) = z := by
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly,
    ← Polynomial.mem_roots (M k).charpoly_monic.ne_zero, h.roots, Multiset.mem_map]
  simp

theorem IsOrderedBlochSpectrum.eq_of_charpoly_eq (h : IsOrderedBlochSpectrum M E)
    {k k' : P} (he : (M k).charpoly = (M k').charpoly) : E k = E k' := by
  rw [← List.ofFn_inj, ← sort_list_of_antitone (h.ordered k),
    ← sort_list_of_antitone (h.ordered k'), ← h.roots, ← h.roots, he]

/-- The nonincreasing list is also the ordered spectrum of every
Hermitian representative with this characteristic polynomial. -/
theorem IsOrderedBlochSpectrum.eq_eigenvalues₀ (h : IsOrderedBlochSpectrum M E)
    {k : P} {A : Matrix Q Q ℂ} (hA : A.IsHermitian) (he : A.charpoly = (M k).charpoly) :
    E k = hA.eigenvalues₀ := by
  rw [← List.ofFn_inj, ← sort_list_of_antitone (h.ordered k),
    ← sort_list_of_antitone hA.eigenvalues₀_antitone, ← h.roots, ← he,
    hA.roots_charpoly_eq_eigenvalues₀]
  rfl

theorem IsOrderedBlochSpectrum.trace_re (h : IsOrderedBlochSpectrum M E) (k : P) :
    (M k).trace.re = ∑ i, E k i :=
  trace_re_eq_sum_of_roots (h.roots k)

/-- Bounded real levels represented pointwise by Hermitian matrices
vary continuously after sorting. -/
theorem exists_orderedBlochSpectrum (hc : Continuous M)
    (hH : ∀ k, ∃ A : Matrix Q Q ℂ, A.IsHermitian ∧ A.charpoly = (M k).charpoly)
    {l u : ℝ} (hb : ∀ k, ∀ z ∈ spectrum ℂ (M k), z.re ∈ Set.Icc l u) :
    ∃ E, IsOrderedBlochSpectrum M E := by
  choose A hA he using hH
  let e := fun k ↦ (hA k).eigenvalues₀
  have ho : ∀ k, Antitone (e k) := fun k ↦ (hA k).eigenvalues₀_antitone
  have hroot (k : P) : (M k).charpoly.roots =
      Multiset.map (fun i ↦ (e k i : ℂ)) Finset.univ.val := by
    rw [← he]
    exact (hA k).roots_charpoly_eq_eigenvalues₀
  refine ⟨e, continuous_ordered_list (l := l) (u := u) ho ?_ ?_, ho, hroot⟩
  · intro k i
    apply hb k (e k i)
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly,
      ← Polynomial.mem_roots (M k).charpoly_monic.ne_zero, hroot]
    exact Multiset.mem_map.2 ⟨i, by simp, rfl⟩
  intro z
  have hf (k : P) : ∏ i, (z - e k i) = (Matrix.scalar Q z - M k).det := by
    rw [← Matrix.eval_charpoly, ← he, (hA k).charpoly_eq, Polynomial.eval_prod]
    simp only [eval_sub, eval_X, eval_C]
    exact Fintype.prod_equiv (Fintype.equivOfCardEq (Fintype.card_fin _)) _ _
      (fun i ↦ by simp [e, IsHermitian.eigenvalues])
  simp_rw [hf]
  exact (continuous_const.sub hc).matrix_det

/-- **An interval from a trace difference.** At least one ordered level
moves upwards by the mean change in energy or more. Every intervening
energy occurs, even if the level crosses another level. -/
theorem IsOrderedBlochSpectrum.exists_interval [PreconnectedSpace P] [Nonempty Q]
    (h : IsOrderedBlochSpectrum M E) (k k' : P) :
    ∃ i, (M k').trace.re - (M k).trace.re ≤ Fintype.card Q * (E k' i - E k i) ∧
      ∀ e ∈ Set.Icc (E k i) (E k' i), ∃ p, E p i = e ∧ (e : ℂ) ∈ spectrum ℂ (M p) := by
  have : NeZero (Fintype.card Q) := ⟨Fintype.card_pos.ne'⟩
  obtain ⟨i, hi⟩ := exists_le_card_mul_sub (a := E k) (b := E k')
  rw [Fintype.card_fin] at hi
  refine ⟨i, by rw [h.trace_re, h.trace_re]; exact hi, fun e he ↦ ?_⟩
  have hc : Continuous (fun p ↦ E p i) := (continuous_apply i).comp h.continuous
  obtain ⟨p, hp⟩ := intermediate_value_univ k k' hc he
  exact ⟨p, hp, (h.mem_iff p e).2 ⟨i, congrArg Complex.ofReal hp⟩⟩

end Levels

section Intervals

variable {D : ℕ} {Q : Type*} [Fintype Q] [DecidableEq Q]
    {M : (Fin D → ℝ) → Matrix Q Q ℂ} {E : (Fin D → ℝ) → Fin (Fintype.card Q) → ℝ}

/-- **A periodic band is a finite union of compact intervals.** Each
ordered energy fills its interval, including both endpoints. Intervals
may overlap or reduce to a point. -/
theorem IsOrderedBlochSpectrum.exists_intervals (h : IsOrderedBlochSpectrum M E)
    (hp : ∀ k (n : Fin D → ℤ), M (fun ν ↦ k ν + 2 * Real.pi * n ν) = M k) :
    ∃ l u : Fin (Fintype.card Q) → ℝ, (∀ i, l i ≤ u i) ∧
      (∀ i, Set.range (fun k ↦ E k i) = Set.Icc (l i) (u i)) ∧
      ∀ e : ℝ, (∃ k, (e : ℂ) ∈ spectrum ℂ (M k)) ↔ ∃ i, e ∈ Set.Icc (l i) (u i) := by
  let S := Set.Icc (0 : Fin D → ℝ) (fun _ ↦ 2 * Real.pi)
  have hc : IsCompact S := isCompact_Icc
  have hn : S.Nonempty := Set.nonempty_Icc.2 (fun _ ↦ by
    change (0 : ℝ) ≤ 2 * Real.pi
    positivity)
  have hs (k : Fin D → ℝ) : ∃ k' ∈ S, E k' = E k := by
    choose n hn using fun ν ↦
      (existsUnique_sub_zsmul_mem_Ico (by positivity : 0 < 2 * Real.pi) (k ν) 0).exists
    let k' := fun ν ↦ k ν - n ν • (2 * Real.pi)
    refine ⟨k', ⟨fun ν ↦ (hn ν).1, fun ν ↦ ?_⟩, ?_⟩
    · simpa only [zero_add] using (hn ν).2.le
    · have he : (fun ν ↦ k' ν + 2 * Real.pi * n ν) = k := by
        funext ν
        dsimp only [k']
        rw [zsmul_eq_mul, mul_comm (2 * Real.pi), sub_add_cancel]
      have ht := hp k' n
      rw [he] at ht
      exact h.eq_of_charpoly_eq (congrArg Matrix.charpoly ht.symm)
  have hi (i : Fin (Fintype.card Q)) : ∃ l u : ℝ, l ≤ u ∧
      Set.range (fun k ↦ E k i) = Set.Icc l u := by
    have hcont : Continuous fun k ↦ E k i := (continuous_apply i).comp h.continuous
    obtain ⟨x, hx, hmin⟩ := hc.exists_isMinOn hn hcont.continuousOn
    obtain ⟨y, hy, hmax⟩ := hc.exists_isMaxOn hn hcont.continuousOn
    refine ⟨_, _, hmin hy, Set.Subset.antisymm ?_ (intermediate_value_univ x y hcont)⟩
    rintro _ ⟨k, rfl⟩
    obtain ⟨k', hk', he⟩ := hs k
    change E k i ∈ _
    rw [← he]
    exact ⟨hmin hk', hmax hk'⟩
  choose l u hlu hr using hi
  refine ⟨l, u, hlu, hr, fun e ↦ ?_⟩
  simp only [h.mem_iff, ← hr, Set.mem_range, Complex.ofReal_inj]
  exact exists_comm

end Intervals

end LGT
