/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.GlueballParticle
import LGTLean.Models.YangMills.LoopStates
import LGTLean.Models.YangMills.OrientedGeometry

/-!
# The states of one plaquette on the torus

At strong coupling the lowest excited states of a lattice gauge theory on the torus `(ℤ/L)^D` are
the states `tr U_p 1`, where `1` is the state without flux. Let `E²` have the value `c` on the
defining representation `A` and its conjugate `A'`, and at least `c + g` on all other nontrivial
representations. By `LGT.YangMills.electric_levels_torus` (`GlueballLevels.lean`) the electric
energy `a ∑_e E_e²` has on the gauge-invariant states the levels `0`, then `4 a c`, with the
multiplicity `|{plaquettes}| · |{A, A'}|`, and then at least `a (4 c + g)`.

Here it is shown, for `L ≥ 5`, `a > 0` and `0 < g ≤ c`, that the states `tr U_p 1`, for one or both
orientations, are an orthonormal basis of the level `4 a c`, if their number is this multiplicity,
they have norm one, and the two orientations of one plaquette give orthogonal states.

*Proof.* On the support of `tr U_p 1` exactly the links of `p` are excited, so that different
plaquettes give orthogonal states. They span the level because their number is its dimension.

## Main results

* `LGT.YangMills.IsLinkBasis.loopOperator_orientedSteps`: a plaquette operator as a combination of
  two self-adjoint magnetic operators.
* `LGT.YangMills.plaquetteState_basis`: the basis of the level `4 a c`.
-/

open Finset Matrix ManyBody MeasureTheory LGT.CompactGroup LGT.FluxTail LGT.PatternGap
  LGT.RepFunctions
open scoped InnerProductSpace lp

noncomputable section

namespace LGT

namespace YangMills

open MatterSites

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D₀ : G →* Matrix n n ℂ}
  [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] {μ : Measure G} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
  {hD : Continuous D₀} {hU : ∀ g, D₀ g ∈ Matrix.unitaryGroup n ℂ}
  {ι' : Type*} [Fintype ι'] {T : ι' → lieAlgebra D₀}

omit [μ.IsMulLeftInvariant] in
/-- **A Wilson loop as a combination of two self-adjoint operators**:
`W = (B_1 - i B_i) / 2` and `W† = (B_1 + i B_i) / 2` for `B_z = z W + z̄ W†`. -/
theorem IsLinkBasis.loopOperator_orientedSteps {κ : Type*} {b : Module.Basis κ ℂ (Space D₀)}
    {ev : κ → ℝ} {o : κ} {c : ℝ} (hb : IsLinkBasis μ hD hU T b ev o c) {L D : ℕ}
    (p : PlaquetteIndex L D) (r : Bool) :
    hb.loopOperator (orientedSteps p r) =
      (1 / 2 : ℂ) • (hb.magneticOperator 1 (hypercubicSquares L D p).2.steps +
        (if r then Complex.I else -Complex.I) •
          hb.magneticOperator Complex.I (hypercubicSquares L D p).2.steps) := by
  have hI : star Complex.I = -Complex.I := Complex.conj_I
  rw [orientedSteps, IsLinkBasis.magneticOperator, IsLinkBasis.magneticOperator, star_one, hI]
  cases r
  · simp only [Bool.false_eq_true, ite_false, smul_add, smul_smul]
    have h1 : (1 / 2 : ℂ) * (-Complex.I * Complex.I) = 1 / 2 := by
      rw [neg_mul, Complex.I_mul_I, neg_neg, mul_one]
    have h2 : (1 / 2 : ℂ) * (-Complex.I * -Complex.I) = -(1 / 2) := by
      rw [neg_mul_neg, Complex.I_mul_I]; ring
    rw [h1, h2, mul_one, neg_smul]
    have h3 : ∀ x : ConfigL2 ((Fin D → ZMod L) × Fin D) κ →L[ℂ]
        ConfigL2 ((Fin D → ZMod L) × Fin D) κ, (1 / 2 : ℂ) • x + (1 / 2 : ℂ) • x = x := fun x ↦ by
      rw [← add_smul]; norm_num
    rw [add_add_add_comm, h3, add_neg_cancel, add_zero]
  · simp only [ite_true, smul_add, smul_smul]
    have h1 : (1 / 2 : ℂ) * (Complex.I * Complex.I) = -(1 / 2) := by
      rw [Complex.I_mul_I]; ring
    have h2 : (1 / 2 : ℂ) * (Complex.I * -Complex.I) = 1 / 2 := by
      rw [mul_neg, Complex.I_mul_I, neg_neg, mul_one]
    rw [h1, h2, mul_one, neg_smul]
    have h3 : ∀ x : ConfigL2 ((Fin D → ZMod L) × Fin D) κ →L[ℂ]
        ConfigL2 ((Fin D → ZMod L) × Fin D) κ, (1 / 2 : ℂ) • x + (1 / 2 : ℂ) • x = x := fun x ↦ by
      rw [← add_smul]; norm_num
    rw [add_add_add_comm, h3, add_neg_cancel, zero_add]

variable {ι : Type*} {d : ι → Type*} [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)]
  {R : IrrepFamily G d}
  {b : Module.Basis (Σ J, d J × d J) ℂ (Space D₀)} {C : ι → ℝ} {o : Σ J, d J × d J} {c : ℝ}

open Classical in
/-- **The states `tr U_p 1` are an orthonormal basis of the lowest excited electric level.** On a
torus of period `L ≥ 5` let the defining representation have the least nonzero energy `c`, let only
the trivial representation, `A` and its conjugate `A'` have an energy below `c + g`, where
`0 < g ≤ c`. Let `q ∈ Q` label plaquettes at a point with an orientation, as many as there are pairs
of a plane and a member of `{A, A'}`, let the states `tr U_p 1` have norm one, and let those of
different labels with the same plaquette be orthogonal. Then these states are gauge invariant,
orthonormal, have the electric energy `4 a c`, are excited exactly on the links of the plaquette,
and a gauge-invariant state of energy `4 a c` orthogonal to all of them is zero. -/
theorem plaquetteState_basis {L D : ℕ} [NeZero L] (hL : 5 ≤ L) (hc : 0 < c) (hR : IsIrrepBasis R b)
    (hb : IsLinkBasis μ hD hU T b (fun x ↦ C x.1) o c) (hO : IsTrivialIrrep R o.1) {A A' : ι}
    (hA : IsConjugate R A A') {g : ℝ} (hg0 : 0 < g) (hg : g ≤ c)
    (hgap : ∀ J, C J < c + g → J = o.1 ∨ J = A ∨ J = A') (hCA : C A = c) (hCA' : C A' = c)
    (hCT : ∑ e, (T e).val * (T e).val = (c : ℂ) • 1) {a : ℝ} (ha : 0 < a)
    {Q : Type*} [Fintype Q] {dir : Q → Plane D} {ori : Q → Bool}
    (hQ : Fintype.card Q = Fintype.card (Plane D) * ({A, A'} : Finset ι).card)
    (hn : ∀ (x : Fin D → ZMod L) q,
      ‖hb.loopOperator (orientedSteps (x, dir q) (ori q)) (ketL2 fun _ ↦ o)‖ = 1)
    (horth : ∀ (x : Fin D → ZMod L) q q', q ≠ q' → dir q = dir q' →
      ⟪hb.loopOperator (orientedSteps (x, dir q) (ori q)) (ketL2 fun _ ↦ o),
        hb.loopOperator (orientedSteps (x, dir q') (ori q')) (ketL2 fun _ ↦ o)⟫_ℂ = 0) :
    let w : (Fin D → ZMod L) × Q → ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J) :=
      fun i ↦ hb.loopOperator (orientedSteps (i.1, dir i.2) (ori i.2)) (ketL2 fun _ ↦ o)
    (∀ i, w i ∈ invariantLinks b (hypercubicTorus L D)) ∧ Orthonormal ℂ w ∧
      (∀ i, bandCut (fun x ↦ ∑ e, a * C (x e).1) (a * (4 * c)) (w i) = w i) ∧
      (∀ i x, w i x ≠ 0 →
        excitedSites (fun _ ↦ o) x = (hypercubicSquares L D (i.1, dir i.2)).2.links) ∧
      ∀ v ∈ invariantLinks b (hypercubicTorus L D),
        bandCut (fun x ↦ ∑ e, a * C (x e).1) (a * (4 * c)) v = v →
          (∀ i, ⟪w i, v⟫_ℂ = 0) → v = 0 := by
  intro w
  have : Fact (1 < L) := ⟨by omega⟩
  have hCo : C o.1 = 0 := hb.ev_vacuum
  have hw : ∀ i x, w i x ≠ 0 →
      (∀ e ∈ (hypercubicSquares L D (i.1, dir i.2)).2.links, C (x e).1 = c) ∧
        ∀ e ∉ (hypercubicSquares L D (i.1, dir i.2)).2.links, x e = o := fun i x hx ↦ by
    obtain ⟨h1, h2⟩ := hb.loopOperator_vacuum_apply_ne_zero hCT
      (nodup_orientedSteps (i.1, dir i.2) (ori i.2)) hx
    exact ⟨fun e he ↦ h1 e ((mem_map_fst_orientedSteps _ _ _).2 he),
      fun e he ↦ h2 e fun h ↦ he ((mem_map_fst_orientedSteps _ _ _).1 h)⟩
  have hexc : ∀ i x, w i x ≠ 0 →
      excitedSites (fun _ ↦ o) x = (hypercubicSquares L D (i.1, dir i.2)).2.links := fun i x hx ↦ by
    obtain ⟨h1, h2⟩ := hw i x hx
    refine Finset.ext fun e ↦ ?_
    rw [mem_excitedSites]
    refine ⟨fun h ↦ by_contra fun h3 ↦ h (h2 e h3), fun h h3 ↦ ?_⟩
    have h4 := h1 e h
    rw [h3, hCo] at h4
    exact hc.ne h4
  have hinv : ∀ i, w i ∈ invariantLinks b (hypercubicTorus L D) := fun i ↦ by
    refine mem_invariantLinks.2 fun u ↦ ?_
    have h1 := ketL2_vacuum_mem_invariantLinks hb (Λ := hypercubicTorus L D)
    have h2 : ∀ z, linksGaugeL2 b (hypercubicTorus L D) u
        (hb.magneticOperator z (hypercubicSquares L D (i.1, dir i.2)).2.steps (ketL2 fun _ ↦ o)) =
          hb.magneticOperator z (hypercubicSquares L D (i.1, dir i.2)).2.steps
            (ketL2 fun _ ↦ o) := fun z ↦ by
      have h3 := DFunLike.congr_fun (commute_linksGaugeL2_magneticOperator hb u z
        (hypercubicSquares L D (i.1, dir i.2))).eq (ketL2 fun _ ↦ o)
      refine h3.trans ?_
      change hb.magneticOperator z (hypercubicSquares L D (i.1, dir i.2)).2.steps
        (linksGaugeL2 b (hypercubicTorus L D) u (ketL2 fun _ ↦ o)) = _
      rw [mem_invariantLinks.1 h1 u]
    change linksGaugeL2 b _ u (hb.loopOperator _ _) = hb.loopOperator _ _
    rw [hb.loopOperator_orientedSteps, _root_.smul_apply, _root_.add_apply, _root_.smul_apply,
      map_smul, map_add, map_smul, h2, h2]
  have hband : ∀ i, bandCut (fun x ↦ ∑ e, a * C (x e).1) (a * (4 * c)) (w i) = w i := fun i ↦
    lp.ext (funext fun x ↦ by
      rw [bandCut_apply]
      split_ifs with h
      · rfl
      · by_contra h0
        obtain ⟨h1, h2⟩ := hw i x (Ne.symm h0)
        refine h ?_
        rw [← Finset.sum_subset (Finset.subset_univ (hypercubicSquares L D (i.1, dir i.2)).2.links)
          fun e _ he ↦ by rw [h2 e he, hCo, mul_zero],
          Finset.sum_congr rfl fun e he ↦ by rw [h1 e he], Finset.sum_const,
          card_links_hypercubicSquares, nsmul_eq_mul]
        push_cast
        ring)
  have hwo : Orthonormal ℂ w := by
    refine ⟨fun i ↦ hn i.1 i.2, fun i i' hii ↦ ?_⟩
    by_cases hp : ((i.1, dir i.2) : PlaquetteIndex L D) = (i'.1, dir i'.2)
    · have hx : i.1 = i'.1 := (Prod.ext_iff.1 hp).1
      have hs : i.2 ≠ i'.2 := fun h ↦ hii (Prod.ext hx h)
      change ⟪w i, hb.loopOperator (orientedSteps (i'.1, dir i'.2) (ori i'.2)) _⟫_ℂ = 0
      rw [← hx]
      exact horth i.1 _ _ hs (Prod.ext_iff.1 hp).2
    · change ⟪w i, w i'⟫_ℂ = 0
      rw [lp.inner_eq_tsum]
      refine (tsum_congr fun x ↦ ?_).trans tsum_zero
      rw [RCLike.inner_apply]
      by_cases h1 : w i x = 0
      · rw [h1, map_zero, mul_zero]
      by_cases h2 : w i' x = 0
      · rw [h2, zero_mul]
      exact absurd (links_hypercubicSquares_injective hL
        ((hexc i x h1).symm.trans (hexc i' x h2))) hp
  refine ⟨hinv, hwo, hband, hexc, fun v hv hQv hwv ↦ ?_⟩
  -- the number of the states
  obtain ⟨u, huF, hu, hux, huw⟩ :=
    exists_plaquette_states (L := L) (D := D) hL hb hR hO hA hc hg hgap hCA hCA' ha
  have huc : ∀ v ∈ invariantLinks b (hypercubicTorus L D),
      bandCut (fun x ↦ ∑ e, a * C (x e).1) (a * (4 * c)) v = v →
        v ∈ Submodule.span ℂ (Set.range u) := fun v hv hQv ↦ by
    set v' := v - ∑ i, ⟪u i, v⟫_ℂ • u i with hv'
    have hQu : ∀ i, bandCut (fun x ↦ ∑ e, a * C (x e).1) (a * (4 * c)) (u i) = u i := fun i ↦
      lp.ext (funext fun x ↦ by
        rw [bandCut_apply]
        split_ifs with h
        · rfl
        · by_contra h0
          exact h ((hux i x (Ne.symm h0)).1.trans (by ring)))
    have h1 : v' = 0 := by
      refine eq_zero_of_bandCut_eq hCo hc hg0 ha ?_ (huw v' (Submodule.sub_mem _ hv
        (Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (huF i))) fun i ↦ ?_)
      · rw [hv', map_sub, hQv, map_sum]
        simp only [map_smul, hQu]
      · rw [hv', inner_sub_right, hu.inner_right_fintype, sub_self]
    rw [sub_eq_zero.1 h1]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have : FiniteDimensional ℂ (Submodule.span ℂ (Set.range u)) :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  have hspan : Submodule.span ℂ (Set.range w) = Submodule.span ℂ (Set.range u) := by
    refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 ?_) ?_
    · rintro _ ⟨i, rfl⟩
      exact huc _ (hinv i) (hband i)
    · rw [finrank_span_eq_card hwo.linearIndependent, finrank_span_eq_card hu.linearIndependent,
        Fintype.card_prod, hQ, Fintype.card_prod (PlaquetteIndex L D), Fintype.card_coe,
        Fintype.card_prod, mul_assoc]
  have h1 : v ∈ Submodule.span ℂ (Set.range w) := hspan ▸ huc v hv hQv
  have h2 : ∀ y ∈ Submodule.span ℂ (Set.range w), ⟪y, v⟫_ℂ = 0 := fun y hy ↦ by
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      exact hwv i
    | zero => exact inner_zero_left _
    | add y y' _ _ h h' => rw [inner_add_left, h, h', add_zero]
    | smul z y _ h => rw [inner_smul_left, h, mul_zero]
  exact inner_self_eq_zero.1 (h2 v h1)

end YangMills

end LGT

end
