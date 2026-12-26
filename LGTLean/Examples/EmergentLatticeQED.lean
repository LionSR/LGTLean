/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.EmergentGaugeInvariance
import LGTLean.Gauge.Lattices.HypercubicOpenSquareCount
import LGTLean.Reduction.LocalCircuit

/-!
# Lattice QED with charged matter on an imperfect simulator

An example of `LGTLean/Examples/EmergentGaugeInvariance.lean`: on the open hypercubic lattice in `d`
dimensions, with an integer charge `n_x` at every vertex and an integer flux `l_e` on every link,

`H = Σ_x D_x(n_x) + Σ_e D_e(l_e) + Σ_e κ_e (φ†_x U_e φ_y + h.c.) + Σ_p λ_p (U_p + h.c.)`

with the errors `η₁_e (φ†_x φ_y + h.c.) + η₂_e (U_e + h.c.)`: particles that hop without changing
the flux of the link, and fluxes that change without a particle. Here `φ†_x` and `U_e` raise the
charge and the flux by one, and `D_x`, `D_e` are bounded functions, for example
`(g²/2) min(l², Λ²)`. Both errors violate Gauss' law. With the penalty `Γ Σ_x w(G_x)` the local
observables in a state that obeys Gauss' law at the time zero are those of `H`, without errors, up
to `C ‖B‖ (1 + t)^{2d+1}/Γ`, with a constant that does not depend on the size of the lattice
(`LGT.EmergentGauge.norm_inner_qedSimulator_sub_le`). The coefficients may vary from link to link.

The on-site energies enter only through a bound `τ` of their increments `|D(n + 1) - D(n)|`. For the
electric energy `(g²/2) min(l², Λ²)` it is of the order `g² Λ`: the constant grows with the
truncation `Λ`, and the untruncated theory is not covered.

This matter is that of the Abelian Higgs model with a fixed modulus of the Higgs field.

## Main definitions

* `LGT.FluxTail.shiftTerm` — the operator `a (T_w + T_w†)` with a translation `T_w` of the fluxes.
* `LGT.EmergentGauge.qedSimulator` — **the model**.

## Main results

* `LGT.EmergentGauge.norm_inner_qedSimulator_sub_le` — **lattice QED from a local penalty**.
* `LGT.EmergentGauge.norm_inner_violation_qedSimulator_le` — Gauss' law.
-/

open Finset ManyBody
open scoped lp Real InnerProductSpace

noncomputable section

namespace LGT

/-! ### Translations of the fluxes -/

namespace FluxTail

variable {X E F : Type*} [AddCommGroup X] [AddCommGroup F] {c : FluxConfig X E F}

/-- The operator `a (T_w + T_w†)` with the translation `(T_w ψ)(l) = ψ(l + w)`: a plaquette or a hop
of a charged particle with its link. -/
def shiftTerm (a : ℝ) (w : X) : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ) :=
  hopOp (fun _ ↦ (a : ℂ)) (C := |a|) (fun _ ↦ (Complex.norm_real a).le) (Equiv.addRight w) +
    ContinuousLinearMap.adjoint
      (hopOp (fun _ ↦ (a : ℂ)) (C := |a|) (fun _ ↦ (Complex.norm_real a).le) (Equiv.addRight w))

theorem isSelfAdjoint_shiftTerm (a : ℝ) (w : X) : IsSelfAdjoint (shiftTerm a w) :=
  IsSelfAdjoint.add_star_self _

theorem shiftTerm_mem {Y : Finset E} (a : ℝ) {w : X} (hw : ∀ e ∉ Y, c.flux w e = 0) :
    shiftTerm a w ∈ (fluxNet c).region Y :=
  hopOp_addRight_add_adjoint_mem_linkRegion _ (Complex.norm_real a).le hw

theorem norm_shiftTerm_le (a : ℝ) (w : X) : ‖shiftTerm a w‖ ≤ 2 * |a| := by
  have h1 := norm_hopOp_le (fun _ : X ↦ (a : ℂ)) (C := |a|) (fun _ ↦ (Complex.norm_real a).le)
    (Equiv.addRight w)
  rw [abs_abs] at h1
  refine (norm_add_le _ _).trans ?_
  rw [LinearIsometryEquiv.norm_map]
  linarith

/-- The matrix elements of a translation and its adjoint. -/
theorem eq_of_kernel_shiftTerm_ne_zero [DecidableEq X] {a : ℝ} {w l l' : X}
    (h : kernel (shiftTerm a w) l l' ≠ 0) : l' = l + w ∨ l = l' + w := by
  by_contra h1
  rw [not_or] at h1
  refine h ?_
  rw [kernel, shiftTerm, add_apply, adjoint_hopOp, lp.coeFn_add, Pi.add_apply, hopOp_apply,
    hopOp_apply, lp.single_apply_ne, lp.single_apply_ne, mul_zero, mul_zero, add_zero]
  · rw [Equiv.addRight_symm]
    intro h2
    refine h1.2 ?_
    rw [← h2, Equiv.coe_addRight, neg_add_cancel_right]
  · exact fun h2 ↦ h1.1 h2.symm

/-- The commutator with a diagonal operator sees only its change under the translation. -/
theorem norm_lie_shiftTerm_le {G : X → ℝ} {C : ℝ} (hG : ∀ x, |G x| ≤ C) (a : ℝ) {w : X} {τ : ℝ}
    (hτ : 0 ≤ τ) (hw : ∀ l, |G l - G (l + w)| ≤ τ) :
    ‖⁅mulOp G C hG, shiftTerm a w⁆‖ ≤ 2 * |a| * τ := by
  have h1 := norm_lie_mulOp_cut_hop_le hG (B := Set.univ) (c := fun _ ↦ (a : ℂ)) (β := |a|)
    (fun _ ↦ (Complex.norm_real a).le) (Equiv.addRight w) hτ fun l _ _ ↦ hw l
  have h2 : (cut Set.univ : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) = 1 :=
    ContinuousLinearMap.ext fun ψ ↦ lp.ext <| funext fun l ↦ cut_apply_of_mem (Set.mem_univ l) ψ
  rwa [h2, one_mul, mul_one, abs_abs] at h1

end FluxTail

namespace EmergentGauge

open FluxTail

variable {L d : ℕ}

/-! ### The violation of Gauss' law under a translation -/

theorem gaussDefect_add (s : (Fin d → Fin L) → ℤ) (l w : Site L d → ℤ) (x : Fin d → Fin L) :
    gaussDefect s (l + w) x = gaussDefect s l x +
      ((hypercubicOpen L d).divergence (fun e ↦ w (.inr e)) x - w (.inl x)) := by
  have h1 := Lattice.divergence_add (Λ := hypercubicOpen L d) (fun e ↦ l (.inr e))
    (fun e ↦ w (.inr e)) x
  have h2 : (fun e ↦ (l + w) (.inr e) : HypercubicOpenLink L d → ℤ) =
      (fun e ↦ l (.inr e)) + fun e ↦ w (.inr e) := rfl
  rw [gaussDefect, gaussDefect, h2, h1, Pi.add_apply]
  ring

/-- A charge that hops along the link `e`, from its end to its start, without a change of the
flux. -/
def matterShift (e : HypercubicOpenLink L d) : Site L d → ℤ :=
  Pi.single (.inl ((hypercubicOpen L d).src e)) 1 - Pi.single (.inl ((hypercubicOpen L d).dst e)) 1

/-- A flux on the link `e`, without a change of the charges. -/
def fluxShift (e : HypercubicOpenLink L d) : Site L d → ℤ := Pi.single (.inr e) 1

/-- The flux of a plaquette. -/
def squareShift (p : HypercubicOpenSquare L d) : Site L d → ℤ :=
  Sum.elim 0 (hypercubicOpenSquare p).2.flow

theorem divergence_matterShift (e : HypercubicOpenLink L d) (x : Fin d → Fin L) :
    (hypercubicOpen L d).divergence (fun e' ↦ matterShift e (.inr e')) x = 0 := by
  have h1 : (fun e' ↦ matterShift e (.inr e') : HypercubicOpenLink L d → ℤ) = 0 :=
    funext fun e' ↦ by simp [matterShift]
  rw [h1, Lattice.divergence_zero]

theorem divergence_fluxShift (e : HypercubicOpenLink L d) (x : Fin d → Fin L) :
    (hypercubicOpen L d).divergence (fun e' ↦ fluxShift e (.inr e')) x =
      (if (hypercubicOpen L d).src e = x then 1 else 0) -
        if (hypercubicOpen L d).dst e = x then 1 else 0 := by
  have h1 : (fun e' ↦ fluxShift e (.inr e') : HypercubicOpenLink L d → ℤ) = Pi.single e 1 :=
    funext fun e' ↦ by
      by_cases h : e' = e
      · rw [h, fluxShift, Pi.single_eq_same, Pi.single_eq_same]
      · rw [fluxShift, Pi.single_eq_of_ne h, Pi.single_eq_of_ne (by simpa using h)]
  rw [h1, Lattice.divergence_single]

theorem matterShift_inl (e : HypercubicOpenLink L d) (x : Fin d → Fin L) :
    matterShift e (.inl x) = (if (hypercubicOpen L d).src e = x then 1 else 0) -
      if (hypercubicOpen L d).dst e = x then 1 else 0 := by
  simp [matterShift, Pi.single_apply, eq_comm]

/-- A hop with the change of the flux on its link preserves Gauss' law. -/
theorem gaussDefect_add_hop (s : (Fin d → Fin L) → ℤ) (l : Site L d → ℤ)
    (e : HypercubicOpenLink L d) (x : Fin d → Fin L) :
    gaussDefect s (l + (matterShift e + fluxShift e)) x = gaussDefect s l x := by
  rw [← add_assoc, gaussDefect_add, gaussDefect_add, divergence_matterShift, divergence_fluxShift,
    matterShift_inl, show fluxShift e (.inl x) = 0 by simp [fluxShift]]
  ring

/-- A plaquette preserves Gauss' law. -/
theorem gaussDefect_add_square (s : (Fin d → Fin L) → ℤ) (l : Site L d → ℤ)
    (p : HypercubicOpenSquare L d) (x : Fin d → Fin L) :
    gaussDefect s (l + squareShift p) x = gaussDefect s l x := by
  rw [gaussDefect_add]
  change _ + ((hypercubicOpen L d).divergence (hypercubicOpenSquare p).2.flow x - 0) = _
  rw [Lattice.Path.divergence_flow_loop, sub_zero, add_zero]

/-- A hop without its link violates Gauss' law. -/
theorem gaussDefect_add_matterShift_ne (s : (Fin d → Fin L) → ℤ) (l : Site L d → ℤ)
    (e : HypercubicOpenLink L d) : gaussDefect s (l + matterShift e) ≠ gaussDefect s l := fun h ↦ by
  have h1 := congrFun h ((hypercubicOpen L d).src e)
  rw [gaussDefect_add, divergence_matterShift, matterShift_inl, ite_eq_left rfl,
    ite_eq_right (hypercubicOpen_src_ne_dst e).symm] at h1
  omega

/-- A flux on one link without a charge violates Gauss' law. -/
theorem gaussDefect_add_fluxShift_ne (s : (Fin d → Fin L) → ℤ) (l : Site L d → ℤ)
    (e : HypercubicOpenLink L d) : gaussDefect s (l + fluxShift e) ≠ gaussDefect s l := fun h ↦ by
  have h1 := congrFun h ((hypercubicOpen L d).src e)
  rw [gaussDefect_add, divergence_fluxShift, ite_eq_left rfl,
    ite_eq_right (hypercubicOpen_src_ne_dst e).symm,
    show fluxShift e (.inl ((hypercubicOpen L d).src e)) = 0 by simp [fluxShift]] at h1
  omega

/-! ### The supports -/

/-- The two vertices and the link of a hop. -/
def hopSupport (e : HypercubicOpenLink L d) : Finset (Site L d) :=
  {.inl ((hypercubicOpen L d).src e), .inl ((hypercubicOpen L d).dst e), .inr e}

/-- The links of a plaquette. -/
def squareSupport (p : HypercubicOpenSquare L d) : Finset (Site L d) :=
  (univ.filter fun e ↦ (hypercubicOpenSquare p).2.flow e ≠ 0).map .inr

/-- The supports of the terms: the hops and the plaquettes. -/
def qedSupport : HypercubicOpenLink L d ⊕ HypercubicOpenSquare L d → Finset (Site L d) :=
  Sum.elim hopSupport squareSupport

theorem matterShift_eq_zero {e : HypercubicOpenLink L d} {v : Site L d} (hv : v ∉ hopSupport e) :
    matterShift e v = 0 := by
  simp only [hopSupport, mem_insert, mem_singleton, not_or] at hv
  rw [matterShift, Pi.sub_apply, Pi.single_eq_of_ne hv.1, Pi.single_eq_of_ne hv.2.1, sub_zero]

theorem fluxShift_eq_zero {e : HypercubicOpenLink L d} {v : Site L d} (hv : v ∉ hopSupport e) :
    fluxShift e v = 0 := by
  simp only [hopSupport, mem_insert, mem_singleton, not_or] at hv
  rw [fluxShift, Pi.single_eq_of_ne hv.2.2]

theorem squareShift_eq_zero {p : HypercubicOpenSquare L d} {v : Site L d}
    (hv : v ∉ squareSupport p) : squareShift p v = 0 := by
  rcases v with x | e
  · rfl
  · refine by_contra fun h ↦ hv ?_
    exact mem_map_of_mem _ (mem_filter.2 ⟨mem_univ _, h⟩)

theorem siteDist_le_of_mem_hopSupport {e : HypercubicOpenLink L d} {v : Site L d}
    (hv : v ∈ hopSupport e) : siteDist v (.inr e) ≤ 1 := by
  simp only [hopSupport, mem_insert, mem_singleton] at hv
  rcases hv with rfl | rfl | rfl
  · change sumDist ((hypercubicOpen L d).src e) ((hypercubicOpen L d).src e) ≤ 1
    rw [sumDist_self]
    exact Nat.zero_le _
  · have h1 := (sumDist_step ((hypercubicOpen L d).src e) e).2
    rw [sumDist_self] at h1
    exact h1
  · rw [siteDist_self]
    exact Nat.zero_le _

theorem siteDist_le_of_mem_squareSupport {p : HypercubicOpenSquare L d} {v : Site L d}
    (hv : v ∈ squareSupport p) : siteDist v (.inl p.1.1.1) ≤ 1 := by
  obtain ⟨e, he, rfl⟩ := mem_map.1 hv
  have h1 := (mem_filter.1 he).2
  have h2 : e = p.1.link₁ ∨ e = p.1.link₂ ∨ e = p.1.link₃ ∨ e = p.1.link₄ := by
    refine by_contra fun h2 ↦ h1 ?_
    simp only [not_or] at h2
    change (hypercubicOpenPlaquette p.1).flow e = 0
    rw [flow_hypercubicOpenPlaquette]
    simp [h2.1, h2.2.1, h2.2.2.1, h2.2.2.2]
  change sumDist ((hypercubicOpen L d).src e) p.1.1.1 ≤ 1
  rcases h2 with rfl | rfl | rfl | rfl
  · exact (sumDist_self _).trans_le (Nat.zero_le _)
  · have h3 := (sumDist_step p.1.1.1 p.1.link₁).2
    rw [show (hypercubicOpen L d).src p.1.link₁ = p.1.1.1 from rfl, sumDist_self] at h3
    exact h3
  · have h3 := (sumDist_step p.1.1.1 p.1.link₄).2
    rw [show (hypercubicOpen L d).src p.1.link₄ = p.1.1.1 from rfl, sumDist_self] at h3
    exact h3
  · exact (sumDist_self _).trans_le (Nat.zero_le _)

theorem siteDist_le_of_mem_qedSupport (k : HypercubicOpenLink L d ⊕ HypercubicOpenSquare L d)
    (u : Site L d) (hu : u ∈ qedSupport k) (v : Site L d) (hv : v ∈ qedSupport k) :
    siteDist u v ≤ 2 := by
  rcases k with e | p
  · have h1 := siteDist_le_of_mem_hopSupport hu
    have h2 := siteDist_le_of_mem_hopSupport hv
    have h3 := siteDist_triangle u (.inr e) v
    rw [siteDist_comm] at h2
    omega
  · have h1 := siteDist_le_of_mem_squareSupport hu
    have h2 := siteDist_le_of_mem_squareSupport hv
    have h3 := siteDist_triangle u (.inl p.1.1.1) v
    rw [siteDist_comm] at h2
    omega

private theorem card_filter_sum {α β : Type*} [Fintype α] [Fintype β] (P : α ⊕ β → Prop)
    [DecidablePred P] : (univ.filter P).card =
      (univ.filter fun a ↦ P (.inl a)).card + (univ.filter fun b ↦ P (.inr b)).card := by
  simp only [card_filter, Fintype.sum_sum_type]

/-- A vertex or link lies in at most `2 d` hops and plaquettes. -/
theorem card_filter_mem_qedSupport_le (v : Site L d) :
    (univ.filter fun k ↦ v ∈ qedSupport k).card ≤ 2 * d := by
  classical
  have h1 : (univ.filter fun k ↦ v ∈ qedSupport k).card =
      (univ.filter fun e : HypercubicOpenLink L d ↦ v ∈ hopSupport e).card +
        (univ.filter fun p : HypercubicOpenSquare L d ↦ v ∈ squareSupport p).card := by
    rw [card_filter_sum]
    rfl
  rw [h1]
  rcases v with x | e
  · have h2 : (univ.filter fun p : HypercubicOpenSquare L d ↦ Sum.inl x ∈ squareSupport p) = ∅ :=
      filter_eq_empty_iff.2 fun p _ h ↦ by simp [squareSupport] at h
    have h3 : (univ.filter fun e : HypercubicOpenLink L d ↦ Sum.inl x ∈ hopSupport e) ⊆
        FluxMatter.star (hypercubicOpen L d) x := fun e he ↦ by
      have h4 := (mem_filter.1 he).2
      simp only [hopSupport, mem_insert, mem_singleton, Sum.inl.injEq, reduceCtorEq, or_false] at h4
      exact mem_filter.2 ⟨mem_univ _, h4.imp Eq.symm Eq.symm⟩
    rw [h2, card_empty, add_zero]
    exact (card_le_card h3).trans (card_star_hypercubicOpen_le x)
  · have h2 : (univ.filter fun e' : HypercubicOpenLink L d ↦ Sum.inr e ∈ hopSupport e') ⊆ {e} :=
      fun e' he' ↦ by
        have h4 := (mem_filter.1 he').2
        simp only [hopSupport, mem_insert, mem_singleton, Sum.inr.injEq, reduceCtorEq,
          false_or] at h4
        exact mem_singleton.2 h4.symm
    have h3 : (univ.filter fun p : HypercubicOpenSquare L d ↦ Sum.inr e ∈ squareSupport p) ⊆
        univ.filter fun p ↦ e ∈ (hypercubicOpenSquare p).2.links := fun p hp ↦ by
      obtain ⟨e', he', h⟩ := mem_map.1 (mem_filter.1 hp).2
      obtain rfl : e' = e := Sum.inr_injective h
      refine mem_filter.2 ⟨mem_univ _, by_contra fun h5 ↦ (mem_filter.1 he').2 ?_⟩
      exact Lattice.Path.flow_eq_zero_of_notMem_links _ h5
    have h4 := (card_le_card h3).trans (card_filter_mem_links_hypercubicOpenSquare_le e)
    have h5 := (card_le_card h2).trans_eq (card_singleton e)
    have h6 : 0 < d := e.1.2.pos
    omega

/-! ### The model -/

section Model

variable {s : (Fin d → Fin L) → ℤ} {D : Site L d → ℤ → ℝ} {CD : Site L d → ℝ}
  (hD : ∀ v n, |D v n| ≤ CD v) (κ η₁ η₂ : HypercubicOpenLink L d → ℝ)
  (lam : HypercubicOpenSquare L d → ℝ)

variable (s) in
/-- **Lattice QED with charged matter on an imperfect simulator**: the on-site energies `D_v` of the
charges and of the fluxes, the hops `κ_e (φ†_x U_e φ_y + h.c.)` and the plaquettes
`λ_p (U_p + h.c.)`; and the errors `η₁_e (φ†_x φ_y + h.c.)`, hops without the link, and
`η₂_e (U_e + h.c.)`, fluxes without a charge. Here `U_e` changes the flux of the link and `φ†_x` the
charge of the vertex by one. -/
def qedSimulator : Simulator L d (HypercubicOpenLink L d ⊕ HypercubicOpenSquare L d) where
  charge := s
  onSite := D
  onSiteBound := CD
  abs_onSite_le := hD
  support := qedSupport
  term :=
    { term := Sum.elim (fun e ↦ shiftTerm (κ e) (matterShift e + fluxShift e))
        fun p ↦ shiftTerm (lam p) (squareShift p)
      mem := by
        rintro (e | p)
        · exact shiftTerm_mem (c := FluxConfig.pi (Site L d) ℤ) _ fun v hv ↦ by
            change matterShift e v + fluxShift e v = 0
            rw [matterShift_eq_zero hv, fluxShift_eq_zero hv, add_zero]
        · exact shiftTerm_mem (c := FluxConfig.pi (Site L d) ℤ) _ fun v hv ↦
            squareShift_eq_zero hv }
  error :=
    { term := Sum.elim (fun e ↦ shiftTerm (η₁ e) (matterShift e) + shiftTerm (η₂ e) (fluxShift e))
        fun _ ↦ 0
      mem := by
        rintro (e | p)
        · exact add_mem
            (shiftTerm_mem (c := FluxConfig.pi (Site L d) ℤ) _ fun v hv ↦ matterShift_eq_zero hv)
            (shiftTerm_mem (c := FluxConfig.pi (Site L d) ℤ) _ fun v hv ↦ fluxShift_eq_zero hv)
        · exact zero_mem _ }
  isSelfAdjoint_term := by
    rintro (e | p)
    exacts [isSelfAdjoint_shiftTerm _ _, isSelfAdjoint_shiftTerm _ _]
  isSelfAdjoint_error := by
    rintro (e | p)
    exacts [(isSelfAdjoint_shiftTerm _ _).add (isSelfAdjoint_shiftTerm _ _), .zero _]
  gaugeInvariant := by
    rintro (e | p) l l' h
    · rcases eq_of_kernel_shiftTerm_ne_zero h with rfl | rfl
      exacts [funext fun x ↦ (gaussDefect_add_hop s l e x).symm,
        funext fun x ↦ gaussDefect_add_hop s l' e x]
    · rcases eq_of_kernel_shiftTerm_ne_zero h with rfl | rfl
      exacts [funext fun x ↦ (gaussDefect_add_square s l p x).symm,
        funext fun x ↦ gaussDefect_add_square s l' p x]

/-- The errors of the simulator have no matrix elements between configurations that obey Gauss'
law. -/
theorem kernel_error_qedSimulator (k : HypercubicOpenLink L d ⊕ HypercubicOpenSquare L d)
    (l l' : Site L d → ℤ) (hl : gaussDefect s l = 0) (hl' : gaussDefect s l' = 0) :
    kernel ((qedSimulator s hD κ η₁ η₂ lam).error.term k) l l' = 0 := by
  rcases k with e | p
  · have h1 : kernel (shiftTerm (η₁ e) (matterShift e)) l l' = 0 := by
      refine by_contra fun h ↦ ?_
      rcases eq_of_kernel_shiftTerm_ne_zero h with rfl | rfl
      exacts [gaussDefect_add_matterShift_ne s l e (hl'.trans hl.symm),
        gaussDefect_add_matterShift_ne s l' e (hl.trans hl'.symm)]
    have h2 : kernel (shiftTerm (η₂ e) (fluxShift e)) l l' = 0 := by
      refine by_contra fun h ↦ ?_
      rcases eq_of_kernel_shiftTerm_ne_zero h with rfl | rfl
      exacts [gaussDefect_add_fluxShift_ne s l e (hl'.trans hl.symm),
        gaussDefect_add_fluxShift_ne s l' e (hl.trans hl'.symm)]
    change kernel (shiftTerm (η₁ e) (matterShift e)) l l' +
      kernel (shiftTerm (η₂ e) (fluxShift e)) l l' = 0
    rw [h1, h2, add_zero]
  · rfl

/-- The change of the on-site energy under a translation that changes at most `q` charges or fluxes
by one. -/
theorem abs_sum_onSite_sub_le {τ : ℝ} (hτ : ∀ v n, |D v (n + 1) - D v n| ≤ τ) {w : Site L d → ℤ}
    {T : Finset (Site L d)} (hw : ∀ v ∉ T, w v = 0) (hw1 : ∀ v, w v = 1 ∨ w v = -1 ∨ w v = 0)
    (l : Site L d → ℤ) :
    |∑ v, D v (l v) - ∑ v, D v ((l + w) v)| ≤ T.card * τ := by
  have hτ0 : ∀ v : Site L d, 0 ≤ τ := fun v ↦ (abs_nonneg _).trans (hτ v 0)
  rw [← sum_sub_distrib, ← sum_subset (subset_univ T) fun v _ hv ↦ by
    rw [Pi.add_apply, hw v hv, add_zero, sub_self]]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ τ fun v _ ↦ ?_).trans_eq
    (nsmul_eq_mul _ _))
  rw [Pi.add_apply]
  rcases hw1 v with h | h | h
  · rw [h, abs_sub_comm]
    exact hτ v _
  · have h1 := hτ v (l v + -1)
    rw [h]
    rwa [neg_add_cancel_right] at h1
  · rw [h, add_zero, sub_self, abs_zero]
    exact hτ0 v

/-- **The bounds of the simulator.** The on-site energies enter only through their increments
`τ ≥ |D_v(n + 1) - D_v(n)|`. -/
theorem isBounded_qedSimulator {J ε τ : ℝ} (hJ : 0 ≤ J) (hε : 0 ≤ ε) (hτ0 : 0 ≤ τ)
    (hκ : ∀ e, 2 * |κ e| ≤ J) (hlam : ∀ p, 2 * |lam p| ≤ J)
    (hη : ∀ e, 2 * (|η₁ e| + |η₂ e|) ≤ ε) (hτ : ∀ v n, |D v (n + 1) - D v n| ≤ τ) :
    (qedSimulator s hD κ η₁ η₂ lam).IsBounded 2 (2 * d) J ε (2 * ε * τ) where
  siteDist_le := siteDist_le_of_mem_qedSupport
  card_le := card_filter_mem_qedSupport_le
  nonneg_term := hJ
  nonneg_error := hε
  nonneg_transfer := by positivity
  norm_term_le := by
    rintro (e | p)
    exacts [(norm_shiftTerm_le _ _).trans (hκ e), (norm_shiftTerm_le _ _).trans (hlam p)]
  norm_error_le := by
    rintro (e | p)
    · refine (norm_add_le _ _).trans ((add_le_add (norm_shiftTerm_le _ _)
        (norm_shiftTerm_le _ _)).trans ?_)
      linarith [hη e]
    · exact norm_zero.trans_le hε
  norm_lie_onSite_le := by
    have hE : (qedSimulator s hD κ η₁ η₂ lam).onSiteEnergy =
        mulOp (fun l ↦ ∑ v, D v (l v)) (∑ v, CD v) fun l ↦
          (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun v _ ↦ hD v _) :=
      ContinuousLinearMap.ext fun ψ ↦ lp.ext <| funext fun l ↦
        sum_mulOp_apply univ (fun v (l : Site L d → ℤ) ↦ D v (l v)) (fun v l ↦ hD v _) ψ l
    rintro (e | p)
    · have hne : (Sum.inl ((hypercubicOpen L d).src e) : Site L d) ≠
          .inl ((hypercubicOpen L d).dst e) := fun h ↦
        hypercubicOpen_src_ne_dst e (Sum.inl_injective h)
      have h1 : ‖⁅(qedSimulator s hD κ η₁ η₂ lam).onSiteEnergy,
          shiftTerm (η₁ e) (matterShift e)⁆‖ ≤ 2 * |η₁ e| * (2 * τ) := by
        rw [hE]
        refine norm_lie_shiftTerm_le _ _ (by positivity) fun l ↦
          (abs_sum_onSite_sub_le hτ (T := {.inl ((hypercubicOpen L d).src e),
            .inl ((hypercubicOpen L d).dst e)}) (fun v hv ↦ ?_) (fun v ↦ ?_) l).trans_eq ?_
        · simp only [mem_insert, mem_singleton, not_or] at hv
          rw [matterShift, Pi.sub_apply, Pi.single_eq_of_ne hv.1, Pi.single_eq_of_ne hv.2,
            sub_zero]
        · by_cases h2 : v = .inl ((hypercubicOpen L d).src e)
          · rw [h2, matterShift, Pi.sub_apply, Pi.single_eq_same, Pi.single_eq_of_ne hne]
            exact Or.inl rfl
          · by_cases h3 : v = .inl ((hypercubicOpen L d).dst e)
            · rw [h3, matterShift, Pi.sub_apply, Pi.single_eq_same, Pi.single_eq_of_ne hne.symm]
              exact Or.inr (Or.inl rfl)
            · rw [matterShift, Pi.sub_apply, Pi.single_eq_of_ne h2, Pi.single_eq_of_ne h3]
              exact Or.inr (Or.inr rfl)
        · rw [card_pair hne]
          norm_num
      have h2 : ‖⁅(qedSimulator s hD κ η₁ η₂ lam).onSiteEnergy,
          shiftTerm (η₂ e) (fluxShift e)⁆‖ ≤ 2 * |η₂ e| * (1 * τ) := by
        rw [hE]
        refine norm_lie_shiftTerm_le _ _ (by positivity) fun l ↦
          (abs_sum_onSite_sub_le hτ (T := {.inr e}) (fun v hv ↦ ?_) (fun v ↦ ?_) l).trans_eq ?_
        · rw [fluxShift, Pi.single_eq_of_ne (by simpa using hv)]
        · by_cases h3 : v = .inr e
          · rw [h3, fluxShift, Pi.single_eq_same]
            exact Or.inl rfl
          · rw [fluxShift, Pi.single_eq_of_ne h3]
            exact Or.inr (Or.inr rfl)
        · rw [card_singleton]
          norm_num
      change ‖⁅(qedSimulator s hD κ η₁ η₂ lam).onSiteEnergy,
        shiftTerm (η₁ e) (matterShift e) + shiftTerm (η₂ e) (fluxShift e)⁆‖ ≤ _
      rw [Ring.lie_def, mul_add, add_mul, add_sub_add_comm, ← Ring.lie_def, ← Ring.lie_def]
      refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans ?_)
      have h3 := mul_le_mul_of_nonneg_right (hη e) hτ0
      have h4 := mul_nonneg (abs_nonneg (η₂ e)) hτ0
      linarith
    · change ‖⁅(qedSimulator s hD κ η₁ η₂ lam).onSiteEnergy,
        (0 : ℓ²(Site L d → ℤ, ℂ) →L[ℂ] ℓ²(Site L d → ℤ, ℂ))⁆‖ ≤ _
      rw [Ring.lie_def, mul_zero, zero_mul, sub_zero, norm_zero]
      positivity

/-- **Lattice QED from a local penalty, uniformly in the volume.** Let the state `ψ` be normalized
and obey Gauss' law with the static charges `s`. For every bounded operator `B` on at most `n`
vertices and links and every time `t ≥ 0`, the mean value for the simulator with the errors
`η₁_e (φ†_x φ_y + h.c.) + η₂_e (U_e + h.c.)` and the penalty `Γ Σ_x w(G_x)` differs from that for
lattice QED without errors by at most `errorConst ‖B‖ (1 + t)^{2 d + 1}/Γ`. The constant contains
the dimension, `n`, the size `J` of the hops and plaquettes, the size `ε` of the errors and the
increments `τ` of the on-site energies, but not the size of the lattice. -/
theorem norm_inner_qedSimulator_sub_le {J ε τ : ℝ} (hJ : 0 ≤ J) (hε : 0 ≤ ε) (hτ0 : 0 ≤ τ)
    (hκ : ∀ e, 2 * |κ e| ≤ J) (hlam : ∀ p, 2 * |lam p| ≤ J)
    (hη : ∀ e, 2 * (|η₁ e| + |η₂ e|) ≤ ε) (hτ : ∀ v n, |D v (n + 1) - D v n| ≤ τ) (w : Penalty)
    {Γ t : ℝ} (hΓ : 0 < Γ) (ht : 0 ≤ t) {Y : Finset (Site L d)} {n : ℕ} (hY : Y.card ≤ n)
    {B : ℓ²(Site L d → ℤ, ℂ) →L[ℂ] ℓ²(Site L d → ℤ, ℂ)} (hB : B ∈ (net L d).region Y)
    {ψ : ℓ²(Site L d → ℤ, ℂ)} (hψ : (qedSimulator s hD κ η₁ η₂ lam).IsPhysical ψ) (hψ1 : ‖ψ‖ = 1) :
    ‖⟪stateEvolution ((qedSimulator s hD κ η₁ η₂ lam).noisy w Γ) t ψ,
          B (stateEvolution ((qedSimulator s hD κ η₁ η₂ lam).noisy w Γ) t ψ)⟫_ℂ -
        ⟪stateEvolution (qedSimulator s hD κ η₁ η₂ lam).ideal t ψ,
          B (stateEvolution (qedSimulator s hD κ η₁ η₂ lam).ideal t ψ)⟫_ℂ‖ ≤
      Simulator.errorConst d 2 (2 * d) n J ε (2 * ε * τ) * ‖B‖ * (1 + t) ^ (2 * d + 1) / Γ :=
  (isBounded_qedSimulator hD κ η₁ η₂ lam hJ hε hτ0 hκ hlam hη hτ).norm_inner_sub_ideal_le
    (kernel_error_qedSimulator hD κ η₁ η₂ lam) w hΓ ht hY hB hψ hψ1

/-- **Gauss' law in the simulator of lattice QED**: at the time `t` the probability of a violation
at a given vertex is at most `errorConst (1 + t)^{2 d + 1}/Γ`, uniformly in the size of the
lattice. -/
theorem norm_inner_violation_qedSimulator_le {J ε τ : ℝ} (hJ : 0 ≤ J) (hε : 0 ≤ ε) (hτ0 : 0 ≤ τ)
    (hκ : ∀ e, 2 * |κ e| ≤ J) (hlam : ∀ p, 2 * |lam p| ≤ J)
    (hη : ∀ e, 2 * (|η₁ e| + |η₂ e|) ≤ ε) (hτ : ∀ v n, |D v (n + 1) - D v n| ≤ τ) (w : Penalty)
    {Γ t : ℝ} (hΓ : 0 < Γ) (ht : 0 ≤ t) {ψ : ℓ²(Site L d → ℤ, ℂ)}
    (hψ : (qedSimulator s hD κ η₁ η₂ lam).IsPhysical ψ) (hψ1 : ‖ψ‖ = 1) (x : Fin d → Fin L) :
    ‖⟪stateEvolution ((qedSimulator s hD κ η₁ η₂ lam).noisy w Γ) t ψ,
        violation s x (stateEvolution ((qedSimulator s hD κ η₁ η₂ lam).noisy w Γ) t ψ)⟫_ℂ‖ ≤
      Simulator.errorConst d 2 (2 * d) ((d + 1) * 3 ^ d) J ε (2 * ε * τ) *
        (1 + t) ^ (2 * d + 1) / Γ :=
  (isBounded_qedSimulator hD κ η₁ η₂ lam hJ hε hτ0 hκ hlam hη hτ).norm_inner_violation_le
    w hΓ ht hψ hψ1 x

end Model

end EmergentGauge

end LGT
