/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.DivergenceFree

/-!
# Divergence-free fluxes in an abelian group are sums of cycles

A flux `u : E → X` with values in an additive commutative group `X` that is divergence free on a
finite lattice is a sum `Σ_c (e ↦ flow_c(e) • x_c)` of the flows of closed paths `c`, each
weighted by an element `x_c` of `X`, and every closed path uses only links carrying flux. For
`X = ℤ` the conformal decomposition of `LGT.Lattice.IsDivergenceFree.exists_eq_sum_flow` is
sharper; for `X = ZMod N`, the flux group of a `ℤ_N` gauge theory, the flux has no sign to follow
and this statement replaces it. In homological terms: the cycle space with coefficients in `X`
is spanned by the integral cycles of closed paths.

The proof removes one link at a time. The links carrying a divergence-free flux form a bridgeless
set (`LGT.Lattice.IsDivergenceFree.isBridgeless`, a cut argument valid in every abelian group), so
a link `e` carrying flux closes, with a path back from its target to its source through the other
links carrying flux, a closed path `c` whose flow is one on `e`. Subtracting `u_e` times the flow
of `c` leaves a divergence-free flux carried by fewer links. No spanning tree is chosen, so the
lattice need not be connected.

Source: Zohar, Cirac and Reznik, arXiv:1503.02312v2, file `progrep.tex`, lines 807–812 (gauge
invariant operators are closed and open loops) and lines 815–887 (the `ℤ_N` theory, its Gauss
law `G_n = Π P†_{l+} Π P_{l-}` at lines 871–884). The decomposition proving the statement for
`ℤ_N` is ours here.

This file mentions only graphs and abelian groups; it belongs in QICLean or Mathlib with
`LGT.Lattice` once the interface of lattices is settled there.

## Main results

* `LGT.Lattice.IsBridgeless.exists_path` — a link of a bridgeless set is closed by a path through
  the other links of the set.
* `LGT.Lattice.IsDivergenceFree.exists_eq_sum_zsmul_flow` — **a divergence-free flux with values
  in an abelian group is a sum of flows of closed paths weighted by elements of the group**.
-/

namespace LGT

namespace Lattice

variable {V E : Type*} {Λ : Lattice V E} [DecidableEq E]

/-- **A link of a bridgeless set is closed by a path through the other links of the set**: a
path from its target back to its source using only links of the set other than itself. -/
theorem IsBridgeless.exists_path {c : E → Prop} (hc : Λ.IsBridgeless c) {e : E} (he : c e) :
    ∃ p : Λ.Path (Λ.dst e) (Λ.src e), ∀ e' ∈ p.links, e' ≠ e ∧ c e' := by
  let A : V → Prop := fun v ↦ ∃ p : Λ.Path v (Λ.src e), ∀ e' ∈ p.links, e' ≠ e ∧ c e'
  have hsrc : A (Λ.src e) := ⟨.nil _, by simp [Path.links]⟩
  by_contra hdst
  obtain ⟨e', hne, hce', hcut⟩ := hc A e he fun h ↦ hdst (h.mp hsrc)
  refine hcut ⟨fun ⟨p, hp⟩ ↦ ⟨.backward e' p, fun e'' h ↦ ?_⟩,
    fun ⟨p, hp⟩ ↦ ⟨.forward e' p, fun e'' h ↦ ?_⟩⟩ <;>
  · rcases Finset.mem_insert.mp h with rfl | h
    · exact ⟨hne, hce'⟩
    · exact hp e'' h

variable [DecidableEq V] [Fintype E] {X : Type*} [AddCommGroup X]

/-- The flux `e ↦ flow_c(e) • x` of a closed path `c` weighted by `x` is divergence free. -/
theorem Path.isDivergenceFree_zsmul_flow {x : V} (c : Λ.Path x x) (a : X) :
    Λ.IsDivergenceFree fun e ↦ c.flow e • a := fun v ↦ by
  rw [divergence_zsmul_right, c.divergence_flow_loop, zero_smul]

/-- One step of the decomposition: a link `e` carrying a divergence-free flux `u` lies on a
closed path through links carrying flux, whose flow is one on `e`. -/
theorem IsDivergenceFree.exists_closed_path_flow_eq_one [Finite V] {u : E → X}
    (hu : Λ.IsDivergenceFree u) {e : E} (he : u e ≠ 0) :
    ∃ c : Λ.Path (Λ.src e) (Λ.src e), c.flow e = 1 ∧ ∀ e' ∈ c.links, u e' ≠ 0 := by
  obtain ⟨p, hp⟩ := hu.isBridgeless.exists_path he
  refine ⟨.forward e p, ?_, fun e' h ↦ ?_⟩
  · have h0 : p.flow e = 0 := Path.flow_eq_zero_of_notMem_links p fun h ↦ (hp e h).1 rfl
    simp [Path.flow, h0]
  · rcases Finset.mem_insert.mp h with rfl | h
    · exact he
    · exact (hp e' h).2

/-- **A divergence-free flux with values in an abelian group is a sum of flows of closed paths**,
each weighted by an element of the group: `u = Σ_c (e ↦ flow_c(e) • x_c)`, on a finite lattice,
with every closed path using only links carrying `u`. For `ℤ_N` fluxes this is the statement that
gauge-invariant link configurations are made of closed loops. -/
theorem IsDivergenceFree.exists_eq_sum_zsmul_flow [Finite V] {u : E → X}
    (hu : Λ.IsDivergenceFree u) :
    ∃ cs : List ((Σ x : V, Λ.Path x x) × X),
      u = (cs.map fun c ↦ fun e ↦ c.1.2.flow e • c.2).sum ∧
      ∀ c ∈ cs, ∀ e ∈ c.1.2.links, u e ≠ 0 := by
  classical
  suffices h : ∀ n (u : E → X), Λ.IsDivergenceFree u → (Finset.univ.filter (u · ≠ 0)).card = n →
      ∃ cs : List ((Σ x : V, Λ.Path x x) × X),
        u = (cs.map fun c ↦ fun e ↦ c.1.2.flow e • c.2).sum ∧
        ∀ c ∈ cs, ∀ e ∈ c.1.2.links, u e ≠ 0 from h _ u hu rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro u hu hn
    by_cases h0 : u = 0
    · exact ⟨[], by simp [h0], by simp⟩
    obtain ⟨e, he⟩ := Function.ne_iff.mp h0
    obtain ⟨c, hc1, hc⟩ := hu.exists_closed_path_flow_eq_one he
    set u' : E → X := u - fun e' ↦ c.flow e' • u e
    have hu' : Λ.IsDivergenceFree u' := fun v ↦ by
      rw [divergence_sub, hu v, c.isDivergenceFree_zsmul_flow (u e) v, sub_zero]
    have hsupp : ∀ e', u' e' ≠ 0 → u e' ≠ 0 ∧ e' ≠ e := fun e' h ↦ by
      refine ⟨fun h' ↦ h ?_, fun h' ↦ h ?_⟩
      · have hl : e' ∉ c.links := fun hm ↦ hc e' hm h'
        simp [u', h', Path.flow_eq_zero_of_notMem_links c hl]
      · subst h'
        simp [u', hc1]
    have hlt : (Finset.univ.filter (u' · ≠ 0)).card < n := by
      rw [← hn]
      refine Finset.card_lt_card ⟨fun e' h ↦ ?_, fun hsub ↦ ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
        exact (hsupp e' h).1
      · have := hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ e, he⟩)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
        exact (hsupp e this).2 rfl
    obtain ⟨cs, hcs, hcs'⟩ := ih _ hlt u' hu' rfl
    refine ⟨(⟨Λ.src e, c⟩, u e) :: cs, ?_, fun d hd e' he' ↦ ?_⟩
    · rw [List.map_cons, List.sum_cons, ← hcs]
      simp [u']
    · rcases List.mem_cons.mp hd with rfl | hd
      · exact hc e' he'
      · exact (hsupp e' (hcs' d hd e' he')).1

end Lattice

end LGT
