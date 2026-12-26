/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.HopRepresentation
import LGTLean.Reduction.SpinHalfChainFock

/-!
# Hops and colour charges of fermions with any number of colours

For fermion operators `c†_{v,i}`, `c_{v,i}` with the vertices `v` and the colours `i` let

`E_{pq} = Σ_i c†_{p,i} c_{q,i}` (`LGT.ColourChain.colourHop`),
`Q_{ij} = Σ_{p < m} c†_{p,i} c_{p,j}` (`LGT.ColourChain.partialCharge`)

be the hops and the colour charges of the first `m` vertices. Both satisfy the relations of matrix
units, and they commute with each other when `p, q < m`. The squares of the two are related by
`LGT.ColourChain.sum_charge_mul_charge`:

`Σ_{ij} Q_{ij} Q_{ji} + Σ_{p,q<m} E_{pq} E_{qp} = (N + m) Σ_{p<m} n_p`.

So on a state that the hops to the left annihilate, the square of the charge is a function of the
numbers (`LGT.ColourChain.sum_charge_mul_charge_apply`).

The statements mention no gauge theory; the file moves to QICLean.
-/

open Finset ManyBody

namespace LGT

namespace ColourChain

noncomputable section

variable {F V α κ : Type*} [AddCommGroup F] [Module ℂ F] [Fintype α]
  {cd c : V → α → Module.End ℂ F} {Ω : F} {e : ℕ → V} {m n p q r s : ℕ}

/-- The hop from the vertex `v` to the vertex `u`, for all colours. -/
def colourHop (cd c : V → α → Module.End ℂ F) (u v : V) : Module.End ℂ F := ∑ i, cd u i * c v i

/-- The colour charge of the first `m` vertices. -/
def partialCharge (cd c : V → α → Module.End ℂ F) (e : ℕ → V) (m : ℕ) (i j : α) :
    Module.End ℂ F := ∑ p ∈ range m, cd (e p) i * c (e p) j

section

variable (h : SpinHalfChain.IsFermion cd c Ω)
include h

omit [Fintype α] in
/-- **The commutator of two one-body operators.** -/
theorem oneBody_commutator [DecidableEq V] [DecidableEq α] (u v u' v' : V) (i j k l : α) :
    cd u i * c v j * (cd u' k * c v' l) = cd u' k * c v' l * (cd u i * c v j) +
      ((if v = u' ∧ j = k then cd u i * c v' l else 0) -
        if u = v' ∧ i = l then cd u' k * c v j else 0) := by
  have key : ∀ u v a a', c u a * cd v a' = (if u = v ∧ a = a' then 1 else 0) - cd v a' * c u a :=
    fun u v a a' ↦ by
      split_ifs with h1
      · obtain ⟨rfl, rfl⟩ := h1
        exact h.c_cd_self _ _
      · rw [zero_sub]
        exact h.c_cd _ _ _ _ (by tauto)
  have h1 : cd u i * c v j * (cd u' k * c v' l) =
      (if v = u' ∧ j = k then cd u i * c v' l else 0) - cd u i * cd u' k * (c v j * c v' l) := by
    calc _ = cd u i * (c v j * cd u' k) * c v' l := by noncomm_ring
      _ = _ := by rw [key]; split_ifs <;> noncomm_ring
  have h2 : cd u' k * c v' l * (cd u i * c v j) =
      (if u = v' ∧ i = l then cd u' k * c v j else 0) - cd u' k * cd u i * (c v' l * c v j) := by
    calc _ = cd u' k * (c v' l * cd u i) * c v j := by noncomm_ring
      _ = _ := by
        rw [key, if_congr (and_congr (eq_comm (a := v')) (eq_comm (a := l))) rfl rfl]
        split_ifs <;> noncomm_ring
  rw [h1, h2, h.cd_cd u u' i k, h.c_c v v' j l]
  noncomm_ring

/-- **The relations of the hops.** -/
theorem colourHop_commutator [DecidableEq V] (u v u' v' : V) :
    colourHop cd c u v * colourHop cd c u' v' = colourHop cd c u' v' * colourHop cd c u v +
      ((if v = u' then colourHop cd c u v' else 0) -
        if u = v' then colourHop cd c u' v else 0) := by
  classical
  have h1 : colourHop cd c u' v' * colourHop cd c u v =
      ∑ i, ∑ k, cd u' k * c v' k * (cd u i * c v i) := by
    rw [colourHop, colourHop, sum_mul_sum, sum_comm]
  rw [h1, colourHop, colourHop, sum_mul_sum,
    sum_congr rfl fun i _ ↦ sum_congr rfl fun k _ ↦ oneBody_commutator h u v u' v' i i k k]
  simp only [sum_add_distrib, sum_sub_distrib]
  congr 2
  · by_cases h2 : v = u' <;> simp [h2, colourHop]
  · by_cases h2 : u = v' <;> simp [h2, colourHop]

/-- A one-body operator with one vertex commutes with the hops that do not meet the vertex, and the
sum over the vertices commutes with the hops between them. -/
theorem partialCharge_commute (he : Set.InjOn e (Set.Iio n)) (hm : m ≤ n) (hp : p < n) (hq : q < n)
    (hpq : (p < m ↔ q < m)) (i j : α) :
    partialCharge cd c e m i j * colourHop cd c (e p) (e q) =
      colourHop cd c (e p) (e q) * partialCharge cd c e m i j := by
  classical
  have h1 : ∀ r ∈ range m, cd (e r) i * c (e r) j * colourHop cd c (e p) (e q) =
      colourHop cd c (e p) (e q) * (cd (e r) i * c (e r) j) +
        ((if r = p then cd (e p) i * c (e q) j else 0) -
          if r = q then cd (e p) i * c (e q) j else 0) := fun r hr ↦ by
    have hr := mem_range.1 hr
    have e1 : (e r = e p) = (r = p) := propext ⟨fun h' ↦ he (by simp; omega) (by simpa) h',
      fun h' ↦ h' ▸ rfl⟩
    have e2 : (e r = e q) = (r = q) := propext ⟨fun h' ↦ he (by simp; omega) (by simpa) h',
      fun h' ↦ h' ▸ rfl⟩
    rw [colourHop, mul_sum, sum_mul]
    rw [sum_congr rfl fun k _ ↦ oneBody_commutator h (e r) (e r) (e p) (e q) i j k k]
    simp only [sum_add_distrib, sum_sub_distrib, e1, e2]
    congr 2
    · by_cases h2 : r = p
      · subst h2
        simp
      · simp [h2]
    · by_cases h2 : r = q
      · subst h2
        simp
      · simp [h2]
  rw [partialCharge, sum_mul, mul_sum, sum_congr rfl h1, sum_add_distrib, sum_sub_distrib,
    sum_ite_eq', sum_ite_eq']
  simp only [mem_range, hpq, sub_self, add_zero]

/-- The charges of an initial part commute with the numbers. -/
theorem partialCharge_commute_number (he : Set.InjOn e (Set.Iio n)) (hm : m ≤ n) (hp : p < n)
    (i j : α) : partialCharge cd c e m i j * colourHop cd c (e p) (e p) =
      colourHop cd c (e p) (e p) * partialCharge cd c e m i j :=
  partialCharge_commute h he hm hp hp Iff.rfl i j

/-- The numbers commute. -/
theorem colourHop_self_commute (u v : V) : colourHop cd c u u * colourHop cd c v v =
    colourHop cd c v v * colourHop cd c u u := by
  classical
  rw [colourHop_commutator h]
  by_cases h1 : u = v
  · simp [h1]
  · simp [h1]

/-- **The squares of the charges and of the hops.** -/
theorem sum_charge_mul_charge (he : Set.InjOn e (Set.Iio n)) (hm : m ≤ n) :
    ∑ i, ∑ j, partialCharge cd c e m i j * partialCharge cd c e m j i +
      ∑ p ∈ range m, ∑ q ∈ range m, colourHop cd c (e p) (e q) * colourHop cd c (e q) (e p) =
      ((Fintype.card α : ℂ) + m) • ∑ p ∈ range m, colourHop cd c (e p) (e p) := by
  classical
  have key : ∀ u v a a', c u a * cd v a' = (if u = v ∧ a = a' then 1 else 0) - cd v a' * c u a :=
    fun u v a a' ↦ by
      split_ifs with h1
      · obtain ⟨rfl, rfl⟩ := h1
        exact h.c_cd_self _ _
      · rw [zero_sub]
        exact h.c_cd _ _ _ _ (by tauto)
  have hinj : ∀ p ∈ range m, ∀ q ∈ range m, (e p = e q) = (p = q) := fun p hp q hq ↦
    propext ⟨fun h' ↦ he (Set.mem_Iio.2 ((mem_range.1 hp).trans_le hm))
      (Set.mem_Iio.2 ((mem_range.1 hq).trans_le hm)) h', fun h' ↦ h' ▸ rfl⟩
  have h1 : ∀ p ∈ range m, ∀ q ∈ range m, ∀ i j,
      cd (e p) i * c (e p) j * (cd (e q) j * c (e q) i) +
        cd (e p) i * c (e q) i * (cd (e q) j * c (e p) j) =
      (if p = q then cd (e p) i * c (e p) i else 0) +
        if i = j then cd (e p) i * c (e p) i else 0 := fun p hp q hq i j ↦ by
    have e1 : cd (e p) i * c (e p) j * (cd (e q) j * c (e q) i) =
        (if p = q then cd (e p) i * c (e p) i else 0) -
          cd (e p) i * cd (e q) j * (c (e p) j * c (e q) i) := by
      calc _ = cd (e p) i * (c (e p) j * cd (e q) j) * c (e q) i := by noncomm_ring
        _ = _ := by
          rw [key]
          simp only [and_true, hinj p hp q hq]
          split_ifs with h2
          · subst h2
            noncomm_ring
          · noncomm_ring
    have e2 : cd (e p) i * c (e q) i * (cd (e q) j * c (e p) j) =
        (if i = j then cd (e p) i * c (e p) i else 0) -
          cd (e p) i * cd (e q) j * (c (e q) i * c (e p) j) := by
      calc _ = cd (e p) i * (c (e q) i * cd (e q) j) * c (e p) j := by noncomm_ring
        _ = _ := by
          rw [key]
          simp only [true_and]
          split_ifs with h2
          · subst h2
            noncomm_ring
          · noncomm_ring
    rw [e1, e2, h.c_c (e p) (e q) j i]
    noncomm_ring
  have h2 : ∑ i, ∑ j, partialCharge cd c e m i j * partialCharge cd c e m j i =
      ∑ p ∈ range m, ∑ q ∈ range m, ∑ i, ∑ j,
        cd (e p) i * c (e p) j * (cd (e q) j * c (e q) i) := by
    simp only [partialCharge, sum_mul_sum]
    rw [sum_congr rfl fun i _ ↦ sum_comm, sum_comm]
    refine sum_congr rfl fun p _ ↦ ?_
    rw [sum_congr rfl fun i _ ↦ sum_comm, sum_comm]
  have h3 : ∑ p ∈ range m, ∑ q ∈ range m, colourHop cd c (e p) (e q) * colourHop cd c (e q) (e p) =
      ∑ p ∈ range m, ∑ q ∈ range m, ∑ i, ∑ j,
        cd (e p) i * c (e q) i * (cd (e q) j * c (e p) j) := by
    simp only [colourHop, sum_mul_sum]
  rw [h2, h3, ← sum_add_distrib, smul_sum]
  refine sum_congr rfl fun p hp ↦ ?_
  rw [← sum_add_distrib]
  have h4 : ∀ q ∈ range m, ∑ i, ∑ j, cd (e p) i * c (e p) j * (cd (e q) j * c (e q) i) +
      ∑ i, ∑ j, cd (e p) i * c (e q) i * (cd (e q) j * c (e p) j) =
      (if p = q then (Fintype.card α : ℂ) • colourHop cd c (e p) (e p) else 0) +
        colourHop cd c (e p) (e p) := fun q hq ↦ by
    rw [← sum_add_distrib]
    simp only [← sum_add_distrib, h1 p hp q hq]
    simp only [sum_add_distrib, sum_ite_eq, mem_univ, ite_true, sum_const, card_univ]
    congr 1
    split_ifs
    · rw [← smul_sum, ← Nat.cast_smul_eq_nsmul ℂ, colourHop]
    · simp
  rw [sum_congr rfl h4, sum_add_distrib, sum_ite_eq, ite_eq_left hp, sum_const, card_range,
    ← Nat.cast_smul_eq_nsmul ℂ, add_smul]

/-- **The square of the charge on a state that the hops to the left annihilate** is a function of
the numbers. -/
theorem sum_charge_mul_charge_apply (he : Set.InjOn e (Set.Iio n)) (hm : m ≤ n) {ψ : F}
    (hψ : ∀ p q, p < q → q < m → colourHop cd c (e p) (e q) ψ = 0) :
    (∑ i, ∑ j, partialCharge cd c e m i j * partialCharge cd c e m j i) ψ =
      ((Fintype.card α : ℂ) + m) • (∑ p ∈ range m, colourHop cd c (e p) (e p)) ψ -
        (∑ p ∈ range m, colourHop cd c (e p) (e p) * colourHop cd c (e p) (e p)) ψ -
        (∑ p ∈ range m, ((m : ℂ) - 1 - 2 * p) • colourHop cd c (e p) (e p)) ψ := by
  classical
  have h1 := LinearMap.congr_fun (sum_charge_mul_charge h he hm) ψ
  rw [LinearMap.add_apply, LinearMap.smul_apply, ← eq_sub_iff_add_eq] at h1
  rw [h1, sub_sub]
  congr 1
  have hinj : ∀ p < m, ∀ q < m, e p = e q → p = q := fun p hp q hq h' ↦
    he (Set.mem_Iio.2 (hp.trans_le hm)) (Set.mem_Iio.2 (hq.trans_le hm)) h'
  -- the products of the hops, one pair of vertices after the other
  have h2 : ∀ p ∈ range m, ∀ q ∈ range m,
      (colourHop cd c (e p) (e q) * colourHop cd c (e q) (e p)) ψ =
        (if p = q then (colourHop cd c (e p) (e p) * colourHop cd c (e p) (e p)) ψ else 0) +
          if p < q then (colourHop cd c (e p) (e p) - colourHop cd c (e q) (e q)) ψ else 0 :=
    fun p hp q hq ↦ by
      have hp := mem_range.1 hp
      have hq := mem_range.1 hq
      rcases lt_trichotomy p q with h3 | rfl | h3
      · rw [colourHop_commutator h, ite_eq_left rfl, ite_eq_left rfl, ite_eq_right h3.ne,
          ite_eq_left h3, zero_add, LinearMap.add_apply, mul_apply_eq_comp, hψ p q h3 hq, map_zero,
          zero_add]
      · simp
      · rw [mul_apply_eq_comp, hψ q p h3 hp, map_zero, ite_eq_right h3.ne',
          ite_eq_right (by omega), add_zero]
  simp only [LinearMap.sum_apply]
  rw [sum_congr rfl fun p hp ↦ sum_congr rfl (h2 p hp)]
  simp only [sum_add_distrib, sum_ite_eq, LinearMap.sub_apply, LinearMap.smul_apply]
  congr 1
  · exact sum_congr rfl fun p hp ↦ by rw [ite_eq_left hp]
  · -- count the pairs
    have h3 : ∀ N : ℕ → F, ∑ p ∈ range m, ∑ q ∈ range m, (if p < q then N p - N q else 0) =
        ∑ p ∈ range m, ((m : ℂ) - 1 - 2 * p) • N p := fun N ↦ by
      clear h1 h2 hψ hm hinj
      induction m with
      | zero => simp
      | succ m ih =>
        rw [sum_range_succ, sum_range_succ (fun p ↦ (((m + 1 : ℕ) : ℂ) - 1 - 2 * p) • N p)]
        simp only [sum_range_succ (fun q ↦ if _ < q then N _ - N q else 0)]
        rw [sum_add_distrib, ih]
        have e1 : ∑ p ∈ range m, (if p < m then N p - N m else 0) =
            ∑ p ∈ range m, N p - (m : ℂ) • N m := by
          rw [sum_congr rfl fun p hp ↦ ite_eq_left (mem_range.1 hp), sum_sub_distrib, sum_const,
            card_range, Nat.cast_smul_eq_nsmul ℂ]
        have e2 : ∑ q ∈ range m, (if m < q then N m - N q else 0) = 0 :=
          sum_eq_zero fun q hq ↦ ite_eq_right (by have := mem_range.1 hq; omega)
        rw [e1, e2, ite_eq_right (lt_irrefl m), add_zero, add_zero, ← add_sub_assoc,
          ← sum_add_distrib, sub_eq_add_neg, ← neg_smul]
        congr 1
        · refine sum_congr rfl fun p _ ↦ ?_
          push_cast
          module
        · push_cast
          congr 1
          ring
    exact h3 fun p ↦ colourHop cd c (e p) (e p) ψ

end

end

end ColourChain

end LGT
