/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.DivergenceFree

/-!
# Fluxes with prescribed divergence, and forests

On a lattice in which every vertex is joined to a root by a path, every integer charge
distribution `q : V → ℤ` of total charge zero is the divergence of an integer flux, the sum
`Σ_v q_v • flow(path v → root)` of the flows of the paths to the root weighted by the charges.
Two fluxes with the same divergence differ by a divergence-free flux, so the flux of a given
divergence is unique exactly when the lattice has no cycle: a nonzero divergence-free flux
contains a closed path that follows no link twice
(`LGT.Lattice.IsDivergenceFree.exists_closed_path`), and conversely the flow of such a closed
path is a nonzero divergence-free flux.

In the flux basis of a `U(1)` gauge theory the divergence is the electric part of the Gauss
law; these facts describe the solutions of the Gauss law for given charges. They are used for
the auxiliary `U(1)` field of arXiv:1905.00652, lines 782–833, where the physical states of the
enlarged theory carry, for each charge distribution of the matter, the fluxes of that
divergence.

This file mentions only graphs; it belongs in QICLean or Mathlib with `LGT.Lattice` once the
interface of lattices is settled there.

## Main definitions

* `LGT.Lattice.IsForest` — the lattice has no cycle: every closed path that follows no link twice
  has length zero.

## Main results

* `LGT.Lattice.divergence_sum`, `LGT.Lattice.divergence_zsmul` — the divergence is linear.
* `LGT.Lattice.sum_divergence_zsmul` — `Σ_v div_v k • a_v = Σ_e k_e • (a_{src e} - a_{dst e})`.
* `LGT.Lattice.divergence_sum_zsmul_flow` — **a charge distribution of total charge zero is the
  divergence of `Σ_v q_v • flow(path v → root)`**.
* `LGT.Lattice.IsForest.eq_zero_of_isDivergenceFree`, `LGT.Lattice.IsForest.divergence_injective`
  — on a forest, a divergence-free integer flux vanishes, and a flux is determined by its
  divergence.
* `LGT.Lattice.Path.flow_ne_zero` — a closed path of positive length that follows no link twice
  has a nonzero flow.
-/

namespace LGT

namespace Lattice

variable {V E : Type*} {Λ : Lattice V E} [DecidableEq V] [Fintype E] {X : Type*}
  [AddCommGroup X]

/-- The divergence of a finite sum of fluxes is the sum of the divergences. -/
theorem divergence_sum {ι : Type*} (s : Finset ι) (l : ι → E → X) (v : V) :
    Λ.divergence (∑ i ∈ s, l i) v = ∑ i ∈ s, Λ.divergence (l i) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, divergence_add, ih, Finset.sum_insert hi]

/-- The divergence commutes with integer multiples. -/
theorem divergence_zsmul (n : ℤ) (l : E → X) (v : V) :
    Λ.divergence (n • l) v = n • Λ.divergence l v := by
  simp only [divergence, smul_sub, Finset.smul_sum, smul_ite, smul_zero, Pi.smul_apply]

/-- **Summation by parts against a function of the vertices**:
`Σ_v div_v k • a_v = Σ_e k_e • (a_{src e} - a_{dst e})` for an integer flux `k`. -/
theorem sum_divergence_zsmul [Fintype V] (k : E → ℤ) (a : V → X) :
    ∑ v, Λ.divergence k v • a v = ∑ e, k e • (a (Λ.src e) - a (Λ.dst e)) := by
  simp only [divergence, sub_smul, Finset.sum_smul, ite_smul, zero_smul, Finset.sum_sub_distrib,
    smul_sub]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun v e ↦ if Λ.dst e = v then k e • a v else 0)]
  simp [Finset.sum_ite_eq]

/-- **A charge distribution of total charge zero is a divergence.** For paths `p v` from every
vertex to a root `r` and charges `q` with `Σ_v q_v = 0`, the flux `Σ_v q_v • flow(p v)` has
divergence `q`. -/
theorem divergence_sum_zsmul_flow [Fintype V] [DecidableEq E] {r : V} (p : ∀ v, Λ.Path v r)
    {q : V → ℤ} (hq : ∑ v, q v = 0) (u : V) :
    Λ.divergence (∑ v, q v • (p v).flow) u = q u := by
  simp only [divergence_sum, divergence_zsmul, Path.divergence_flow, smul_eq_mul, mul_sub,
    Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]
  by_cases h : r = u
  · simp [h, hq]
  · simp [h]

variable (Λ) in
/-- **A forest**: a lattice without cycles, in which every closed path that follows no link twice
has length zero. -/
def IsForest [DecidableEq E] : Prop :=
  ∀ (x : V) (p : Λ.Path x x), p.links.card = p.length → p.length = 0

/-- **On a forest a divergence-free integer flux vanishes**: a nonzero one would contain a
cycle. -/
theorem IsForest.eq_zero_of_isDivergenceFree [DecidableEq E] [Finite V] (hΛ : Λ.IsForest)
    {l : E → ℤ} (hl : Λ.IsDivergenceFree l) : l = 0 := by
  by_contra h
  obtain ⟨x, p, hpos, hcard, -⟩ :=
    hl.exists_closed_path (Function.ne_iff.1 h)
  exact hpos.ne' (hΛ x p hcard)

/-- **On a forest an integer flux is determined by its divergence.** -/
theorem IsForest.divergence_injective [DecidableEq E] [Finite V] (hΛ : Λ.IsForest) :
    Function.Injective fun (k : E → ℤ) ↦ Λ.divergence k := by
  intro k k' h
  have h' : Λ.IsDivergenceFree (k - k') := fun v ↦ by
    rw [divergence_sub, sub_eq_zero]
    exact congrFun h v
  exact sub_eq_zero.1 (hΛ.eq_zero_of_isDivergenceFree h')

omit [DecidableEq V] [Fintype E] in
/-- **A cycle has a nonzero flow**: a closed path of positive length that follows no link twice
has `Σ_e flow_e² = length > 0`. -/
theorem Path.flow_ne_zero [DecidableEq E] [Finite E] {x : V} {p : Λ.Path x x}
    (hpos : 0 < p.length) (hcard : p.links.card = p.length) : p.flow ≠ 0 := by
  intro h
  have := Fintype.ofFinite E
  have := Path.sum_flow_sq_eq_length p hcard
  simp [h] at this
  omega

omit [DecidableEq V] [Fintype E] in
/-- A lattice with a cycle is not a forest. -/
theorem not_isForest_of_cycle [DecidableEq E] {x : V} {p : Λ.Path x x} (hpos : 0 < p.length)
    (hcard : p.links.card = p.length) : ¬ Λ.IsForest :=
  fun hΛ ↦ hpos.ne' (hΛ x p hcard)

end Lattice

end LGT
