/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.CycleDecomposition
import Mathlib.Data.ZMod.Basic

/-!
# Fluxes with prescribed divergence

The Gauss law of a `U(1)` gauge theory with static charges `q : V → ℤ` selects, in the flux basis,
the integer fluxes `l : E → ℤ` with `div l = q`; that of a `ℤ_N` theory selects the fluxes
`u : E → ZMod N` with `div u ≡ q (mod N)`. This file compares the two selections on a finite
lattice.

*Existence.* The divergences of a flux sum to zero over every connected component, in any abelian
group (`LGT.Lattice.sum_divergence_reachable`). Conversely, an integer charge distribution that
sums to zero over every component is the divergence of an integer flux: a vertex of nonzero
charge has, in its component, a vertex of charge of the opposite sign, and the flow of a path
between them lowers `Σ_v |q_v|` by two. Modulo `N`, a flux `u` with `div u ≡ q` makes the charge of
every component vanish modulo `N`, hence vanish once `Σ_v |q_v| < N`: for large `N` the `ℤ_N`
Gauss law is solvable exactly when the `U(1)` one is.

*Uniqueness.* A divergence-free flux with values in an abelian group is a sum of flows of closed
paths weighted by group elements (`LGT.Lattice.IsDivergenceFree.exists_eq_sum_zsmul_flow`). On a
lattice where every closed path has zero flow, a forest, it is therefore zero, with values in `ℤ`
and in every `ZMod N` alike: the Gauss law then has at most one solution.

Source: Zohar, Cirac and Reznik, arXiv:1503.02312v2, file `progrep.tex`, lines 746–758 (the Gauss
law of compact QED with static charges, `div_n L = Q_n`) and lines 871–884 (the `ℤ_N` Gauss law
with static charges modulo `N`). The comparison of the two Gauss laws is ours here; it is the
statement, in the case at hand, that the incidence matrix of a graph is totally unimodular.

This file mentions only graphs and abelian groups; it belongs in QICLean or Mathlib with
`LGT.Lattice` once the interface of lattices is settled there.

## Main results

* `LGT.Lattice.sum_divergence_reachable` — the divergences of a flux sum to zero over the vertices
  reachable from a vertex.
* `LGT.Lattice.exists_divergence_eq_of_sum_reachable` — **an integer charge distribution summing to
  zero over every component is the divergence of an integer flux**.
* `LGT.Lattice.exists_divergence_eq_of_zmod` — for `Σ_v |q_v| < N`, the `U(1)` Gauss law
  `div l = q` has a solution as soon as the `ℤ_N` Gauss law `div u ≡ q (mod N)` has one.
* `LGT.Lattice.IsDivergenceFree.eq_zero_of_flow_eq_zero` — on a lattice whose closed paths all
  have zero flow, a divergence-free flux with values in any abelian group is zero.
-/

namespace LGT

namespace Lattice

variable {V E : Type*} [DecidableEq V] [Fintype E] (Λ : Lattice V E)

open scoped Classical in
/-- **The divergences of a flux sum to zero over the vertices reachable from a vertex**: links
leaving that set would have to end outside it. -/
theorem sum_divergence_reachable [Fintype V] {X : Type*} [AddCommGroup X] (l : E → X) (v : V) :
    ∑ w ∈ Finset.univ.filter (fun w ↦ Nonempty (Λ.Path v w)), Λ.divergence l w = 0 := by
  have hlink : ∀ e, Nonempty (Λ.Path v (Λ.src e)) ↔ Nonempty (Λ.Path v (Λ.dst e)) := fun e ↦
    ⟨fun ⟨p⟩ ↦ ⟨p.append (.forward e (.nil _))⟩, fun ⟨p⟩ ↦ ⟨p.append (.backward e (.nil _))⟩⟩
  have h := Lattice.sum_zsmul_divergence (Λ := Λ) l
    (fun w ↦ if Nonempty (Λ.Path v w) then 1 else 0)
  simp only [hlink, sub_self, zero_smul, Finset.sum_const_zero, ite_smul, one_smul] at h
  rw [Finset.sum_filter]
  exact h

open scoped Classical in
/-- **An integer charge distribution summing to zero over every component is the divergence of
an integer flux**: if `Σ_{w reachable from v} q_w = 0` for every vertex `v`, then `div l = q` for
some `l : E → ℤ`. A string from a vertex of nonzero charge to one of opposite charge in its
component lowers `Σ_v |q_v|` by two. -/
theorem exists_divergence_eq_of_sum_reachable [Fintype V] {q : V → ℤ}
    (hq : ∀ v, ∑ w ∈ Finset.univ.filter (fun w ↦ Nonempty (Λ.Path v w)), q w = 0) :
    ∃ l : E → ℤ, ∀ v, Λ.divergence l v = q v := by
  suffices h : ∀ n (q : V → ℤ), ∑ v, (q v).natAbs = n →
      (∀ v, ∑ w ∈ Finset.univ.filter (fun w ↦ Nonempty (Λ.Path v w)), q w = 0) →
      ∃ l : E → ℤ, ∀ v, Λ.divergence l v = q v from h _ q rfl hq
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro q hn hq
    by_cases h0 : q = 0
    · exact ⟨0, fun v ↦ by simp [h0]⟩
    obtain ⟨v, hv⟩ := Function.ne_iff.mp h0
    obtain ⟨w, hwC, hvw⟩ : ∃ w ∈ Finset.univ.filter (fun w ↦ Nonempty (Λ.Path v w)),
        q v * q w < 0 := by
      by_contra! hneg
      have hvC : v ∈ Finset.univ.filter (fun w ↦ Nonempty (Λ.Path v w)) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨.nil v⟩⟩
      have hle := Finset.single_le_sum hneg hvC
      rw [← Finset.mul_sum, hq v, mul_zero] at hle
      exact hv (mul_self_eq_zero.mp (le_antisymm hle (mul_self_nonneg _)))
    obtain ⟨p⟩ := (Finset.mem_filter.mp hwC).2
    have hwv : w ≠ v := by
      rintro rfl
      exact absurd hvw (not_lt.mpr (mul_self_nonneg _))
    set s := Int.sign (q v)
    set f : E → ℤ := fun e ↦ p.flow e • s
    have hf : ∀ u, Λ.divergence f u = ((if v = u then 1 else 0) - if w = u then 1 else 0) * s :=
      fun u ↦ by rw [divergence_zsmul_right, p.divergence_flow, smul_eq_mul]
    set q' : V → ℤ := fun u ↦ q u - Λ.divergence f u
    have habs : ∀ u, (q' u).natAbs + (if u = v then 1 else 0) + (if u = w then 1 else 0) =
        (q u).natAbs := fun u ↦ by
      have hq' : q' u = q u - ((if v = u then 1 else 0) - if w = u then 1 else 0) * s := by
        simp only [q', hf]
      have hsv : (s = -1 ∧ 0 < q w) ∨ (s = 1 ∧ q w < 0) := by
        rcases lt_or_gt_of_ne hv with hneg | hpos
        · exact .inl ⟨Int.sign_eq_neg_one_of_neg hneg, pos_of_mul_neg_right hvw hneg.le⟩
        · exact .inr ⟨Int.sign_eq_one_of_pos hpos, neg_of_mul_neg_right hvw hpos.le⟩
      have hsv' : (s = -1 ∧ q v < 0) ∨ (s = 1 ∧ 0 < q v) := by
        rcases lt_or_gt_of_ne hv with hneg | hpos
        · exact .inl ⟨Int.sign_eq_neg_one_of_neg hneg, hneg⟩
        · exact .inr ⟨Int.sign_eq_one_of_pos hpos, hpos⟩
      rw [hq']
      by_cases huv : u = v
      · simp only [huv, hwv, Ne.symm hwv, ↓reduceIte]
        omega
      · by_cases huw : u = w
        · simp only [huw, hwv, Ne.symm hwv, ↓reduceIte]
          omega
        · simp [huv, huw, Ne.symm huv, Ne.symm huw]
    have hlt : ∑ u, (q' u).natAbs < n := by
      have hsum := Finset.sum_congr rfl fun u (_ : u ∈ Finset.univ) ↦ habs u
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
        Finset.sum_ite_eq', hn] at hsum
      simp only [Finset.mem_univ, ↓reduceIte] at hsum
      omega
    obtain ⟨l, hl⟩ := ih _ hlt q' rfl fun u ↦ by
      simp only [q', Finset.sum_sub_distrib, hq u, Λ.sum_divergence_reachable f u, sub_zero]
    refine ⟨l + f, fun u ↦ ?_⟩
    rw [divergence_add, hl u]
    simp [q']

open scoped Classical in
/-- **For `Σ_v |q_v| < N`, the `U(1)` Gauss law is solvable when the `ℤ_N` one is**: if a flux
`u : E → ZMod N` has `div u ≡ q (mod N)`, the charge of every component vanishes modulo `N`, and
it is at most `Σ_v |q_v| < N` in absolute value, hence zero; so `div l = q` for some
`l : E → ℤ`. -/
theorem exists_divergence_eq_of_zmod [Fintype V] {q : V → ℤ} {N : ℕ} (hN : ∑ v, |q v| < N)
    {u : E → ZMod N} (hu : ∀ v, Λ.divergence u v = (q v : ZMod N)) :
    ∃ l : E → ℤ, ∀ v, Λ.divergence l v = q v := by
  refine Λ.exists_divergence_eq_of_sum_reachable fun v ↦ ?_
  set C := Finset.univ.filter fun w ↦ Nonempty (Λ.Path v w)
  have hdvd : ((N : ℤ)) ∣ ∑ w ∈ C, q w := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sum, ← Λ.sum_divergence_reachable u v]
    exact Finset.sum_congr rfl fun w _ ↦ (hu w).symm
  refine Int.eq_zero_of_abs_lt_dvd hdvd ((Finset.abs_sum_le_sum_abs _ _).trans_lt ?_)
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ C)
    fun _ _ _ ↦ abs_nonneg _).trans_lt hN

variable [DecidableEq E] {Λ}

/-- **On a lattice whose closed paths all have zero flow, a divergence-free flux is zero**, with
values in any abelian group: it is a sum of flows of closed paths weighted by group elements
(`LGT.Lattice.IsDivergenceFree.exists_eq_sum_zsmul_flow`). -/
theorem IsDivergenceFree.eq_zero_of_flow_eq_zero [Finite V] {X : Type*} [AddCommGroup X]
    {u : E → X} (hu : Λ.IsDivergenceFree u) (h : ∀ (x : V) (c : Λ.Path x x), c.flow = 0) :
    u = 0 := by
  obtain ⟨cs, rfl, -⟩ := hu.exists_eq_sum_zsmul_flow
  refine List.sum_eq_zero fun f hf ↦ ?_
  obtain ⟨c, -, rfl⟩ := List.mem_map.mp hf
  funext e
  simp [h c.1.1 c.1.2]

end Lattice

end LGT
