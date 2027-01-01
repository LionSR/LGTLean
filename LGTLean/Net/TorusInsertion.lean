/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ShellInsertion
import LGTLean.Net.ShellScales
import LGTLean.Net.TorusGroupClusters

/-!
# Good shells on a torus cut off

The random clusters of a finite abelian group on a three-dimensional torus
(`LGTLean/Net/TorusGroupClusters.lean`) and a box in it, with two sub-boxes `K ⊂ K'` that do not
touch the surface of the box.

* `LGT.CubicCells.hasCutoff_of_isGood`: if the shell between `K` and `K'` is good, it cuts off in
  the sense of `LGT.GroupClusters.HasCutoff`: every configuration of the torus that satisfies the
  open conditions in the shell can be changed outside of `K` such that it vanishes outside of `K'`.
* `LGT.CubicCells.sum_influence_le`: the influence of the outside of the box on the elements of a
  set, by that of the surface of the box.
* `LGT.CubicCells.mean_not_hasCutoff_le`: the probability that a shell does not cut off, by the one
  in the box with free links and this influence.

This file mentions no quantum model; it belongs in QICLean.
-/

open Finset

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.CubicCells

open GroupClusters SpinClusters

variable {N n : Fin 3 → ℕ} {B : Type*} [AddCommGroup B]

variable (N B) in
/-- The conditions of the plaquettes and links of the torus. -/
def torusHom : (TorusVertex N × Fin 3) ⊕ TorusLink N → (TorusLink N → B) →+ B
  | .inl p => torusFlux B p
  | .inr l => Pi.evalAddMonoidHom (fun _ : TorusLink N ↦ B) l

theorem kernels_torusHom : kernels (torusHom N B) = torusConstraint B :=
  funext fun e ↦ by rcases e with p | l <;> rfl

theorem torusHom_eq_zero_iff {e : (TorusVertex N × Fin 3) ⊕ TorusLink N} {σ : TorusLink N → B} :
    torusHom N B e σ = 0 ↔ σ ∈ torusConstraint B e := by
  rw [← kernels_torusHom]; exact Iff.rfl

/-- The conditions of the elements of a sub-box are about the values on its links. -/
theorem torusHom_congr (hn : ∀ j, n j + 1 ≤ N j) (o : TorusVertex N) {lo hi : Fin 3 → ℕ} :
    ∀ e ∈ (cellsIn lo hi).map (cellPlace hn o), ∀ σ σ' : TorusLink N → B,
      (∀ v ∈ linkPlace hn o '' linksIn lo hi, σ v = σ' v) →
        torusHom N B e σ = torusHom N B e σ' := by
  intro e he σ σ' h
  obtain ⟨e, he₀, rfl⟩ := mem_map.1 he
  rw [← sub_eq_zero, ← map_sub, torusHom_eq_zero_iff, mem_torusConstraint_place]
  refine constraint_congr he₀ (σ := 0) (fun l hl ↦ ?_) (zero_mem _)
  change (0 : B) = σ (linkPlace hn o l) - σ' (linkPlace hn o l)
  rw [h _ ⟨l, hl, rfl⟩, sub_self]

variable [∀ j, NeZero (N j)] [Finite B]

open scoped Classical in
/-- **A good shell cuts off.** -/
theorem hasCutoff_of_isGood (hn : ∀ j, n j + 1 ≤ N j) (o : TorusVertex N)
    {lo hi lo' hi' : Fin 3 → ℕ} (hbox : ∀ j, 0 < lo' j ∧ hi' j < n j)
    (hK : ∀ j, lo' j < lo j ∧ hi j < hi' j) {O : Finset ((TorusVertex N × Fin 3) ⊕ TorusLink N)}
    (hgood : (univ.filter fun e ↦ cellPlace hn o e ∈ O) ∩ (cellsIn lo' hi' \ cellsIn lo hi) ∈
      goodShells (n := n) lo hi lo' hi') :
    HasCutoff (torusHom N B) ((cellsIn lo hi).map (cellPlace hn o))
      ((cellsIn lo' hi').map (cellPlace hn o)) (linkPlace hn o '' linksIn lo hi)
        (linkPlace hn o '' linksIn lo' hi') O := by
  intro τ hτ
  set ι := cellPlace hn o with hι
  set j := linkPlace hn o with hj
  set O₀ : Finset (BoxPlaq n ⊕ BoxLink n) := univ.filter fun e ↦ ι e ∈ O with hO₀
  set Q : Finset (BoxPlaq n ⊕ BoxLink n) := cellsIn lo' hi' \ cellsIn lo hi with hQ
  have hsub : cellsIn (n := n) lo hi ⊆ cellsIn lo' hi' :=
    cellsIn_mono (fun j ↦ (hK j).1.le) fun j ↦ (hK j).2.le
  have hQQ : (O₀ ∩ Q) ∩ Q = O₀ ∩ Q := by rw [inter_assoc, inter_self]
  -- the configuration in the box
  have h1 : τ ∘ j ∈ solutions (constraint B) ((O₀ ∩ Q) \ cellsIn lo hi) :=
    mem_solutions.2 fun e he ↦ by
      obtain ⟨h2, h3⟩ := mem_inter.1 (mem_sdiff.1 he).1
      obtain ⟨h4, h5⟩ := mem_sdiff.1 h3
      have h6 := hτ (ι e) (mem_filter.1 h2).2 (mem_map_of_mem ι h4) fun h ↦ h5 ((mem_map' ι).1 h)
      rwa [torusHom_eq_zero_iff, mem_torusConstraint_place] at h6
  obtain ⟨σ, h2, h3⟩ := exists_solution_of_isGood (B := B) (η := O₀ ∩ Q)
    (η' := (O₀ ∩ Q) ∪ (cellsIn lo' hi')ᶜ) (fun j ↦ (hbox j).2.le) hK (by rwa [← hQ, hQQ]) (by
      rw [← hQ, union_inter_distrib_right, hQQ]
      have : (cellsIn (n := n) lo' hi')ᶜ ∩ Q = ∅ := by
        rw [← disjoint_iff_inter_eq_empty]
        exact disjoint_left.2 fun e he he' ↦ mem_compl.1 he (mem_sdiff.1 he').1
      rw [this, union_empty]) h1
  have hout : ∀ e ∉ cellsIn (n := n) lo' hi', σ ∈ constraint B e := fun e he ↦
    mem_solutions.1 h2 e (mem_sdiff.2 ⟨mem_union_right _ (mem_compl.2 he), fun h ↦ he (hsub h)⟩)
  let z : TorusLink N → B := 0
  have hψ : ∀ u, Function.extend j σ z (j u) = σ u := fun u ↦ j.injective.extend_apply σ z u
  have hψ' : Function.extend j σ z ∘ j = σ := funext hψ
  have hψ0 : ∀ v ∉ j '' linksIn lo' hi', Function.extend j σ z v = 0 := fun v hv ↦ by
    by_cases h : ∃ u, j u = v
    · obtain ⟨u, rfl⟩ := h
      rw [hψ]
      exact hout (.inr u) fun h ↦ hv ⟨u, mem_cellsIn_inr.1 h, rfl⟩
    · exact Function.extend_apply' σ z v h
  refine ⟨Function.extend j σ z, ?_, fun e he he' heK ↦ ?_, fun e he ↦ ?_, hψ0⟩
  · rintro _ ⟨l, hl, rfl⟩
    rw [hψ]
    exact h3 l hl
  · obtain ⟨e, h4, rfl⟩ := mem_map.1 he'
    rw [torusHom_eq_zero_iff, mem_torusConstraint_place, ← hj, hψ']
    have h5 : e ∉ cellsIn lo hi := fun h ↦ heK (mem_map_of_mem ι h)
    exact mem_solutions.1 h2 e (mem_sdiff.2 ⟨mem_union_left _ (mem_inter.2
      ⟨mem_filter.2 ⟨mem_univ _, he⟩, mem_sdiff.2 ⟨h4, h5⟩⟩), h5⟩)
  · by_cases h : ∃ e', ι e' = e
    · obtain ⟨e', rfl⟩ := h
      rw [torusHom_eq_zero_iff, mem_torusConstraint_place, ← hj, hψ']
      exact hout e' fun h ↦ he (mem_map_of_mem ι h)
    · push Not at h
      rcases e with q | l
      · -- the links of a plaquette outside of the box
        have h0 : ∀ l ∈ torusSet N (.inl q), Function.extend j σ z l = 0 := fun l hl ↦ by
          refine hψ0 l ?_
          rintro ⟨u, hu, rfl⟩
          obtain ⟨i, hi₁, hi₂⟩ := isBoundary_of_mem hn o q h u hl
          have h4 := hu i
          have h5 := hbox i
          rw [ite_eq_right hi₁] at h4
          omega
        have h1 := h0 (q.1, q.2 + 1) (mem_insert_self _ _)
        have h2 := h0 (torusShift q.1 (q.2 + 1), q.2 + 2)
          (mem_insert_of_mem (mem_insert_self _ _))
        have h3 := h0 (torusShift q.1 (q.2 + 2), q.2 + 1)
          (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))
        have h4 := h0 (q.1, q.2 + 2)
          (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))))
        change (Function.extend j σ z _ - Function.extend j σ z _) +
          (Function.extend j σ z _ - Function.extend j σ z _) = (0 : B)
        rw [h1, h2, h3, h4, sub_zero, add_zero]
      · refine hψ0 _ ?_
        rintro ⟨u, -, rfl⟩
        exact h (.inr u) rfl

open scoped Classical in
/-- **The influence of the outside of the box** on the elements of a set in the box, by that of the
surface. -/
theorem sum_influence_le (hn : ∀ j, n j + 1 ≤ N j) (o : TorusVertex N)
    {p : (TorusVertex N × Fin 3) ⊕ TorusLink N → ℝ} (hp : ∀ e, 0 ≤ p e) (hp1 : ∀ e, p e ≤ 1)
    {p₀ : BoxPlaq n ⊕ BoxLink n → ℝ} (hp₀ : ∀ e, p (cellPlace hn o e) = p₀ e)
    (A : Finset (BoxPlaq n ⊕ BoxLink n)) (η : Finset ((TorusVertex N × Fin 3) ⊕ TorusLink N)) :
    ∑ e ∈ A.map (cellPlace hn o),
      (FactorClusters.openProb (torusFactor N B)
          (outerValues (univ.map (cellPlace hn o)) p η) e -
        FactorClusters.openProb (torusFactor N B)
          (outerValues (univ.map (cellPlace hn o)) p ∅) e) ≤
      ∑ e ∈ A, (FactorClusters.openProb (groupFactor n B)
          (fun e ↦ if IsBoundaryCell e then 1 else p₀ e) e -
        FactorClusters.openProb (groupFactor n B) p₀ e) := by
  rw [sum_map]
  refine sum_le_sum fun e _ ↦ ?_
  have hv : ∀ ζ e, outerValues (univ.map (cellPlace hn o)) p ζ (cellPlace hn o e) = p₀ e :=
    fun ζ e ↦ (ite_eq_left (mem_map_of_mem _ (mem_univ e))).trans (hp₀ e)
  have h1 := torus_openProb_mem_Icc (B := B) hn o (outerValues_nonneg _ hp η)
    (outerValues_le_one _ hp1 η) (hv η) e
  have h2 := torus_openProb_mem_Icc (B := B) hn o (outerValues_nonneg _ hp ∅)
    (outerValues_le_one _ hp1 ∅) (hv ∅) e
  linarith [h1.2, h2.1]

open scoped Classical in
/-- **The probability that a shell does not cut off**, by the same in the box with free links and
the influence of the surface of the box. -/
theorem mean_not_hasCutoff_le (hn : ∀ j, n j + 1 ≤ N j) (o : TorusVertex N)
    {p : (TorusVertex N × Fin 3) ⊕ TorusLink N → ℝ} (hp : ∀ e, 0 ≤ p e) (hp1 : ∀ e, p e ≤ 1)
    {p₀ : BoxPlaq n ⊕ BoxLink n → ℝ} (hp₀ : ∀ e, p (cellPlace hn o e) = p₀ e)
    {lo hi lo' hi' : Fin 3 → ℕ} (hbox : ∀ j, 0 < lo' j ∧ hi' j < n j)
    (hK : ∀ j, lo' j < lo j ∧ hi j < hi' j) {β ι : ℝ}
    (hβ : ∀ η, FactorClusters.mean (groupFactor n B) (outerValues (cellsIn lo' hi') p₀ η)
      (fun O ↦ if O ∩ (cellsIn lo' hi' \ cellsIn lo hi) ∈ goodShells lo hi lo' hi' then 0
        else 1) ≤ β)
    (hι : ∑ e ∈ cellsIn lo' hi', (FactorClusters.openProb (groupFactor n B)
        (fun e ↦ if IsBoundaryCell e then 1 else p₀ e) e -
      FactorClusters.openProb (groupFactor n B) p₀ e) ≤ ι) :
    FactorClusters.mean (torusFactor N B) p (fun O ↦ if HasCutoff (torusHom N B)
      ((cellsIn lo hi).map (cellPlace hn o)) ((cellsIn lo' hi').map (cellPlace hn o))
        (linkPlace hn o '' linksIn lo hi) (linkPlace hn o '' linksIn lo' hi') O then 0 else 1) ≤
      β + ι := by
  have hp₀0 : ∀ e, 0 ≤ p₀ e := fun e ↦ hp₀ e ▸ hp _
  have hp₀1 : ∀ e, p₀ e ≤ 1 := fun e ↦ hp₀ e ▸ hp1 _
  set K : Finset ((TorusVertex N × Fin 3) ⊕ TorusLink N) := univ.map (cellPlace hn o) with hKd
  let g₀ : Finset (BoxPlaq n ⊕ BoxLink n) → ℝ := fun O ↦
    if O ∩ (cellsIn lo' hi' \ cellsIn lo hi) ∈ goodShells lo hi lo' hi' then 0 else 1
  let g : Finset ((TorusVertex N × Fin 3) ⊕ TorusLink N) → ℝ := fun O ↦
    g₀ (univ.filter fun e ↦ cellPlace hn o e ∈ O)
  have hg0 : ∀ O, 0 ≤ g O := fun O ↦ by simp only [g, g₀]; split_ifs <;> norm_num
  have hg1 : ∀ O, g O ≤ 1 := fun O ↦ by simp only [g, g₀]; split_ifs <;> norm_num
  -- the box with free links
  have hfree : FactorClusters.mean (torusFactor N B) (outerValues K p ∅) g ≤ β := by
    rw [torus_mean_free (B := B) hn o hp₀ (F₀ := g₀) fun O ↦ by
      simp only [g, mem_map']
      congr 1
      ext e
      simp]
    have hZ := FactorClusters.sum_weight_pos_of_mem (f := groupFactor n B) hp₀0 hp₀1
    rw [FactorClusters.mean, div_le_iff₀ hZ,
      FactorClusters.sum_mul_weight_eq_outer (cellsIn lo' hi') hp₀0 hp₀1, mul_sum]
    exact sum_le_sum fun O _ ↦ mul_le_mul_of_nonneg_right (hβ _)
      (FactorClusters.weight_nonneg hp₀0 hp₀1 O)
  -- all values outside
  have hcond : ∀ η, FactorClusters.mean (torusFactor N B) (outerValues K p η) g ≤ β + ι :=
    fun η ↦ by
      have h1 := FactorClusters.sum_shell_le (f := torusFactor N B)
        (p := outerValues K p ∅) (p' := outerValues K p η) (outerValues_nonneg K hp _)
        (outerValues_le_one K hp1 _) (outerValues_mono K (empty_subset _))
        (Q := (cellsIn lo' hi').map (cellPlace hn o)) hg0 hg1 fun O O' h ↦ by
          have h2 : ∀ O : Finset ((TorusVertex N × Fin 3) ⊕ TorusLink N),
              (univ.filter fun e ↦ cellPlace hn o e ∈ O) ∩
                (cellsIn (n := n) lo' hi' \ cellsIn lo hi) = (univ.filter fun e ↦ cellPlace hn o e ∈
                  O ∩ (cellsIn lo' hi').map (cellPlace hn o)) ∩ (cellsIn lo' hi' \ cellsIn lo hi) :=
            fun O ↦ by
              ext e
              simp only [mem_inter, mem_filter, mem_univ, true_and, mem_map', mem_sdiff]
              tauto
          simp only [g, g₀]
          rw [h2 O, h2 O', h]
      have h3 := (sum_influence_le (B := B) hn o hp hp1 hp₀ (cellsIn lo' hi') η).trans hι
      linarith
  have hZ := FactorClusters.sum_weight_pos_of_mem (f := torusFactor N B) hp hp1
  refine (FactorClusters.mean_mono hp hp1 (G := g) fun O ↦ ?_).trans ?_
  · by_cases h : (univ.filter fun e ↦ cellPlace hn o e ∈ O) ∩ (cellsIn lo' hi' \ cellsIn lo hi) ∈
        goodShells (n := n) lo hi lo' hi'
    · rw [ite_eq_left (hasCutoff_of_isGood hn o hbox hK h)]
      exact hg0 O
    · have h1 : g O = 1 := ite_eq_right h
      rw [h1]
      split_ifs <;> norm_num
  · rw [FactorClusters.mean, div_le_iff₀ hZ, FactorClusters.sum_mul_weight_eq_outer K hp hp1,
      mul_sum]
    exact sum_le_sum fun O _ ↦ mul_le_mul_of_nonneg_right (hcond _)
      (FactorClusters.weight_nonneg hp hp1 O)

end LGT.CubicCells

end
