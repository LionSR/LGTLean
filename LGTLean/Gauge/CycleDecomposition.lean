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
* `LGT.Lattice.mem_closure_flowFinsupp_iff` — the same for a flux on finitely many links of a
  lattice that may be infinite, by restriction to the lattice of these links.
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
theorem IsDivergenceFree.exists_closed_path_flow_eq_one {u : E → X}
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
theorem IsDivergenceFree.exists_eq_sum_zsmul_flow {u : E → X}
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

/-! ### Fluxes on finitely many links of an infinite lattice -/

section Finsupp

omit [Fintype E]

/-- The flux `e ↦ flow_p(e) • a` of a path `p` weighted by `a`, on the finitely many links
of `p`. -/
noncomputable def Path.flowFinsupp {x y : V} (p : Λ.Path x y) (a : X) : E →₀ X :=
  Finsupp.onFinset p.links (fun e ↦ p.flow e • a) fun e h ↦ by
    by_contra h'
    exact h (by rw [p.flow_eq_zero_of_notMem_links h', zero_smul])

omit [DecidableEq V] in
@[simp]
theorem Path.flowFinsupp_apply {x y : V} (p : Λ.Path x y) (a : X) (e : E) :
    p.flowFinsupp a e = p.flow e • a :=
  rfl

/-- The divergence of the flow of a path: `a` at its start, `-a` at its end. -/
theorem Path.divergenceFinsupp_flowFinsupp (a : X) (v : V) :
    ∀ {x y : V} (p : Λ.Path x y), Λ.divergenceFinsupp v (p.flowFinsupp a) =
      (if x = v then a else 0) - if y = v then a else 0
  | _, _, .nil x => by
    rw [show (Path.nil x : Λ.Path x x).flowFinsupp a = 0 from
      Finsupp.ext fun e ↦ by simp [Path.flow], map_zero, sub_self]
  | _, _, .forward e p => by
    rw [show (Path.forward e p).flowFinsupp a = Finsupp.single e a + p.flowFinsupp a from
      Finsupp.ext fun e' ↦ by
        rcases eq_or_ne e' e with rfl | h
        · simp [Path.flow, add_smul]
        · simp [Path.flow, h, Finsupp.single_eq_of_ne h],
      map_add, divergenceFinsupp_single, p.divergenceFinsupp_flowFinsupp a v]
    abel
  | _, _, .backward e p => by
    rw [show (Path.backward e p).flowFinsupp a = -Finsupp.single e a + p.flowFinsupp a from
      Finsupp.ext fun e' ↦ by
        rcases eq_or_ne e' e with rfl | h
        · simp [Path.flow, add_smul]
        · simp [Path.flow, h, Finsupp.single_eq_of_ne h],
      map_add, map_neg, divergenceFinsupp_single, p.divergenceFinsupp_flowFinsupp a v]
    abel

omit [DecidableEq V] in
/-- A path in the lattice of the links in `F`, as a path in the whole lattice. -/
theorem Path.exists_flow_eq (F : Finset E) :
    ∀ {x y : V} (p : (⟨fun e : F ↦ Λ.src e, fun e ↦ Λ.dst e⟩ : Lattice V F).Path x y),
      ∃ q : Λ.Path x y, (∀ e : F, q.flow e = p.flow e) ∧ ∀ e ∉ F, q.flow e = 0
  | _, _, .nil x => ⟨.nil x, fun _ ↦ rfl, fun _ _ ↦ rfl⟩
  | _, _, .forward e p => by
    obtain ⟨q, hq, hq'⟩ := Path.exists_flow_eq F p
    refine ⟨.forward (Λ := Λ) e q, fun e' ↦ ?_, fun e' h ↦ ?_⟩
    · simp only [Path.flow, Pi.add_apply, hq, Pi.single_apply, Subtype.ext_iff]
    · simp [Path.flow, hq' e' h, show e' ≠ e from fun h' ↦ h (h' ▸ e.property)]
  | _, _, .backward e p => by
    obtain ⟨q, hq, hq'⟩ := Path.exists_flow_eq F p
    refine ⟨.backward (Λ := Λ) e q, fun e' ↦ ?_, fun e' h ↦ ?_⟩
    · simp only [Path.flow, Pi.add_apply, Pi.neg_apply, hq, Pi.single_apply, Subtype.ext_iff]
    · simp [Path.flow, hq' e' h, show e' ≠ e from fun h' ↦ h (h' ▸ e.property)]

/-- **A flux on finitely many links of a lattice, finite or not, is divergence free if and only if
it is a sum of flows of closed paths** weighted by elements of the group. -/
theorem mem_closure_flowFinsupp_iff {u : E →₀ X} :
    u ∈ AddSubmonoid.closure {u | ∃ (x : V) (p : Λ.Path x x) (a : X), u = p.flowFinsupp a} ↔
      ∀ v, Λ.divergenceFinsupp v u = 0 := by
  refine ⟨fun hu v ↦ ?_, fun hu ↦ ?_⟩
  · induction hu using AddSubmonoid.closure_induction with
    | mem u hu =>
      obtain ⟨x, p, a, rfl⟩ := hu
      rw [p.divergenceFinsupp_flowFinsupp, sub_self]
    | zero => exact map_zero _
    | add u w _ _ h h' => rw [map_add, h, h', add_zero]
  · obtain ⟨cs, hcs, -⟩ := IsDivergenceFree.exists_eq_sum_zsmul_flow
      (Λ := ⟨fun e : u.support ↦ Λ.src e, fun e ↦ Λ.dst e⟩) (u := fun e ↦ u e) fun v ↦ by
        rw [← hu v, divergenceFinsupp_apply, Finsupp.sum, divergence, ← Finset.sum_sub_distrib]
        exact Finset.sum_coe_sort u.support
          fun e ↦ (if Λ.src e = v then u e else 0) - if Λ.dst e = v then u e else 0
    choose q hq hq' using fun c : Σ x : V,
      (⟨fun e : u.support ↦ Λ.src e, fun e ↦ Λ.dst e⟩ : Lattice V u.support).Path x x ↦
        Path.exists_flow_eq u.support c.2
    have h : u = (cs.map fun c ↦ (q c.1).flowFinsupp c.2).sum := by
      ext e
      have hs : ∀ cs : List ((Σ x : V, (⟨fun e : u.support ↦ Λ.src e, fun e ↦ Λ.dst e⟩ :
          Lattice V u.support).Path x x) × X), (cs.map fun c ↦ (q c.1).flowFinsupp c.2).sum e =
            (cs.map fun c ↦ (q c.1).flow e • c.2).sum := fun cs ↦ by
        induction cs with
        | nil => rfl
        | cons c cs ih => simp [ih]
      rw [hs]
      by_cases he : e ∈ u.support
      · have := congrArg (Pi.evalAddMonoidHom (fun _ ↦ X) (⟨e, he⟩ : u.support)) hcs
        rw [map_list_sum, List.map_map] at this
        exact this.trans (congrArg List.sum (List.map_congr_left fun c _ ↦ by
          rw [hq c.1 ⟨e, he⟩]; rfl))
      · rw [Finsupp.notMem_support_iff.mp he]
        refine (List.sum_eq_zero fun x hx ↦ ?_).symm
        obtain ⟨c, -, rfl⟩ := List.mem_map.mp hx
        rw [hq' c.1 e he, zero_smul]
    rw [h]
    exact AddSubmonoid.list_sum_mem _ fun w hw ↦ by
      obtain ⟨c, -, rfl⟩ := List.mem_map.mp hw
      exact AddSubmonoid.subset_closure ⟨_, _, _, rfl⟩

omit [DecidableEq V] in
/-- When every element of the flux group is a multiple of one, as in `ℤ` and `ZMod N`, the flows
of closed paths need no weights. -/
theorem closure_flowFinsupp_one {R : Type*} [Ring R]
    (hR : Function.Surjective (Int.cast : ℤ → R)) :
    AddSubmonoid.closure {u | ∃ (x : V) (p : Λ.Path x x), u = p.flowFinsupp (1 : R)} =
      AddSubmonoid.closure {u | ∃ (x : V) (p : Λ.Path x x) (a : R), u = p.flowFinsupp a} := by
  refine le_antisymm (AddSubmonoid.closure_mono fun u ⟨x, p, h⟩ ↦ ⟨x, p, 1, h⟩)
    (AddSubmonoid.closure_le.mpr ?_)
  rintro _ ⟨x, p, a, rfl⟩
  obtain ⟨n, rfl⟩ := hR a
  obtain ⟨k, rfl | rfl⟩ := n.eq_nat_or_neg
  · rw [show p.flowFinsupp (((k : ℤ) : ℤ) : R) = k • p.flowFinsupp (1 : R) from
      Finsupp.ext fun e ↦ by simp [(Int.cast_commute _ _).eq]]
    refine AddSubmonoid.nsmul_mem _ ?_ k
    exact AddSubmonoid.subset_closure ⟨x, p, rfl⟩
  · rw [show p.flowFinsupp ((-(k : ℤ) : ℤ) : R) = k • p.reverse.flowFinsupp (1 : R) from
      Finsupp.ext fun e ↦ by simp [Path.flow_reverse, (Int.cast_commute _ _).eq]]
    refine AddSubmonoid.nsmul_mem _ ?_ k
    exact AddSubmonoid.subset_closure ⟨x, p.reverse, rfl⟩

end Finsupp

end Lattice

end LGT
