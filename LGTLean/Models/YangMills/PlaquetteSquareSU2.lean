/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.LoopCharacters
import LGTLean.Models.YangMills.PlaquettePairsSU2
import LGTLean.Models.YangMills.PureGenerator

/-!
# One plaquette of `SU(2)` twice, and the second order of its energy

As in `LGTLean/Models/YangMills/PlaquettePairsSU2.lean` let `W_p = tr U_p` be the plaquettes of the
hypercubic torus of period `L ≥ 3` for `SU(2)`, `1` the state without flux and `d = a Σ_e E_e²`.
The state `W_p² 1` is the sum of `1` and of the state with spin `1` on the four links of `p`, which
has the energy `8 a`. Both have the norm one
(`LGT.YangMills.IsLinkBasis.norm_pairState_self`), so
`⟨W_p² 1, (d - 3 a)⁻¹ W_p² 1⟩ = - 1 / (3 a) + 1 / (5 a)`
(`LGT.YangMills.IsLinkBasis.resolventForm_self_two`).

With the exchanges by way of two different plaquettes this gives the second order of the energy of
one plaquette above the ground state (`LGT.YangMills.IsLinkBasis.secondForm_self_two`),

`7 b_p² / (15 a) - Σ_r b_r² / (21 a)`, `b_r = 2 Re β_r`,

where `r` ranges over the plaquettes that have exactly one link in common with `p`. The other
plaquettes contribute the same as in the ground state.
-/

open Finset Matrix ManyBody MeasureTheory LGT.CompactGroup LGT.FluxTail LGT.PatternGap
  LGT.ProductVacuum LGT.RepFunctions
open scoped InnerProductSpace lp symmDiff TensorProduct

noncomputable section

namespace LGT

namespace YangMills

open MatterSites

/-- The states of a closed path with definite spin, for an arbitrary name of the Borel sets. -/
private theorem latticeInner_loopState_borel [m : MeasurableSpace (specialUnitaryGroup (Fin 2) ℂ)]
    [hm : BorelSpace (specialUnitaryGroup (Fin 2) ℂ)]
    {μ : Measure (specialUnitaryGroup (Fin 2) ℂ)} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq E] {Λ : Lattice V E} {x : V} (p : Λ.Path x x) (hp : p.links.card = p.length)
    (hne : p.links.Nonempty) (J K : ℕ) :
    latticeInner (noMatterBasis V) μ
      (loopState (noMatter V (specialUnitaryHom (Fin 2))) p (fun _ ↦ 1) J)
      (loopState (noMatter V (specialUnitaryHom (Fin 2))) p (fun _ ↦ 1) K) =
        if J = K then 1 else 0 := by
  have := isOpenPosMeasure_of_mulLeftInvariant_of_compact (μ := μ) Set.univ isCompact_univ
    (by simp)
  obtain rfl : m = Subtype.instMeasurableSpace :=
    hm.measurable_eq.trans (@BorelSpace.measurable_eq _ _ _ (Subtype.borelSpace _)).symm
  exact latticeInner_loopState p μ hp hne J K

/-- The inner product of a multiple of a vector with itself. -/
private theorem basisInner_smul_self {K M : Type*} [AddCommGroup M] [Module ℂ M]
    (B : Module.Basis K ℂ M) (w : ℂ) (u : M) :
    basisInner B (w • u) (w • u) = starRingEnd ℂ w * w * basisInner B u u := by
  simp only [map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply]
  ring

variable [MeasurableSpace (specialUnitaryGroup (Fin 2) ℂ)]
  [BorelSpace (specialUnitaryGroup (Fin 2) ℂ)] {μ : Measure (specialUnitaryGroup (Fin 2) ℂ)}
  [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] {ι' : Type*} [Fintype ι'] [DecidableEq ι']
  {T : ι' → lieAlgebra (specialUnitaryHom (Fin 2))} {κ : Type*}
  {b : Module.Basis κ ℂ (Space (specialUnitaryHom (Fin 2)))} {ev : κ → ℝ} {o : κ} {c : ℝ}
  (hb : IsLinkBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup T b ev o c)
  (hT : IsColourBasis T) {L D : ℕ} [NeZero L]

include hb

omit [DecidableEq ι'] in
/-- **The square of a plaquette on the state without flux** has the square norm two: it is the sum
of the orthonormal states with spin `0` and with spin `1` along the plaquette. -/
theorem IsLinkBasis.norm_pairState_self [Fact (1 < L)] (p : PlaquetteIndex L D) :
    ‖hb.pairState p p‖ ^ 2 = 2 := by
  classical
  set q := (hypercubicSquares L D p).2 with hq
  set W := (system (hypercubicTorus L D)
    (noMatter (Fin D → ZMod L) (specialUnitaryHom (Fin 2)))).wilsonLoop q with hW
  set B := pureBasis b (Fin D → ZMod L) ((Fin D → ZMod L) × Fin D) with hB
  set ψ := loopState (noMatter (Fin D → ZMod L) (specialUnitaryHom (Fin 2))) q
    (fun _ ↦ (1 : ℂ)) with hψ
  have hcard : q.links.card = q.length := by
    have h1 : q.links.card = 4 := card_links_hypercubicSquares p
    have h2 : q.length ≤ 4 := length_hypercubicSquares_le p
    exact le_antisymm q.card_links_le_length (by omega)
  have hne : q.links.Nonempty := by
    rw [← Finset.card_pos, card_links_hypercubicSquares p]; norm_num
  have hI : ∀ y z, latticeInner (noMatterBasis (Fin D → ZMod L)) μ y z = basisInner B y z :=
    latticeInner_eq_basisInner _ μ continuous_specialUnitaryHom _ hb.haarInner_eq
  have ho : ∀ J K, basisInner B (ψ J) (ψ K) = if J = K then 1 else 0 := fun J K ↦ by
    rw [← hI]
    exact latticeInner_loopState_borel q hcard hne J K
  -- the state without flux is a multiple of the constant function
  obtain ⟨z, hz⟩ := hb.vacuum
  set x₀ := B (fun _ ↦ (), fun _ ↦ o) with hx₀
  obtain ⟨w, hw⟩ : ∃ w : ℂ, x₀ = w • ψ 0 := by
    refine ⟨z ^ Fintype.card ((Fin D → ZMod L) × Fin D), ?_⟩
    have h1 : x₀ = (PiTensorProduct.tprod ℂ fun v ↦
        noMatterBasis (Fin D → ZMod L) v ()) ⊗ₜ[ℂ]
          PiTensorProduct.tprod ℂ fun _ : (Fin D → ZMod L) × Fin D ↦ b o :=
      productBasis_apply _ _ _
    have h2 : (fun _ : (Fin D → ZMod L) × Fin D ↦ b o) =
        fun e ↦ (fun _ : (Fin D → ZMod L) × Fin D ↦ z) e •
          (1 : Space (specialUnitaryHom (Fin 2))) := funext fun _ ↦ by
      rw [hz, Algebra.algebraMap_eq_smul_one]
    rw [h1, h2, MultilinearMap.map_smul_univ, Finset.prod_const, Finset.card_univ,
      TensorProduct.tmul_smul, hψ, loopState_zero, YangMills.vacuum]
    congr 3
    funext v
    simp [noMatterBasis]
  have hw1 : starRingEnd ℂ w * w = 1 := by
    have h1 : basisInner B x₀ x₀ = 1 := by rw [hx₀, basisInner_basis, ite_eq_left rfl]
    rwa [hw, basisInner_smul_self, ho, ite_eq_left rfl, mul_one] at h1
  have hWW : W (W x₀) = w • (ψ 2 + ψ 0) := by
    have h1 : W (ψ 0) = ψ 1 := wilsonLoop_loopState_zero _ q _
    have h2 : W (ψ 1) = ψ 2 + ψ 0 := wilsonLoop_loopState_succ _ q _ 0
    rw [hw, map_smul, map_smul, h1, h2]
  -- the plaquette on the functions of the links
  have hs : ∀ f, hb.loopOperator (orientedSteps p false)
      (stateEmb b o (Fin D → ZMod L) (Function.Embedding.refl _) f) =
        stateEmb b o (Fin D → ZMod L) (Function.Embedding.refl _) (W f) := fun f ↦ by
    have h1 := hb.loopOperator_stateEmb (η := Function.Embedding.refl _) q f
    have h2 : q.steps.map (Prod.map (Function.Embedding.refl ((Fin D → ZMod L) × Fin D)) id) =
        orientedSteps p false := List.map_id _
    rwa [h2] at h1
  have h0 : stateEmb b o (Fin D → ZMod L) (Function.Embedding.refl _) x₀ =
      (ketL2 fun _ ↦ o : ConfigL2 ((Fin D → ZMod L) × Fin D) κ) := by
    rw [hx₀, stateEmb_pureBasis, placeLinks_refl]
  have h1 : hb.pairState p p =
      stateEmb b o (Fin D → ZMod L) (Function.Embedding.refl _) (W (W x₀)) := by
    rw [IsLinkBasis.pairState, IsLinkBasis.squareState, ← h0, hs, hs]
  have h2 : ∀ f, ‖stateEmb b o (Fin D → ZMod L)
      (Function.Embedding.refl ((Fin D → ZMod L) × Fin D)) f‖ = ‖toL2 B f‖ := fun f ↦
    (embedL2 _).norm_map _
  have h3 : ((‖hb.pairState p p‖ ^ 2 : ℝ) : ℂ) = 2 := by
    have h4 : ((‖toL2 B (W (W x₀))‖ ^ 2 : ℝ) : ℂ) = basisInner B (W (W x₀)) (W (W x₀)) := by
      rw [← inner_toL2, inner_self_eq_norm_sq_to_K]
      push_cast
      rfl
    rw [h1, h2, h4, hWW, basisInner_smul_self, hw1, one_mul]
    simp only [map_add, LinearMap.add_apply, ho]
    norm_num
  exact_mod_cast h3

omit [DecidableEq ι'] in
/-- The state of one plaquette is normalized. -/
theorem IsLinkBasis.norm_squareState [Fact (1 < L)] (p : PlaquetteIndex L D) :
    ‖hb.squareState p‖ = 1 := by
  classical
  obtain ⟨e, he⟩ : (hypercubicSquares L D p).2.links.Nonempty := by
    rw [← Finset.card_pos, card_links_hypercubicSquares]; norm_num
  rw [IsLinkBasis.squareState, hb.norm_loopOperator_of_vacuum
    (fun _ ↦ mem_range_scalar_of_commute_specialUnitary) (nodup_orientedSteps p false)
    ((mem_map_fst_orientedSteps p false e).2 he) fun y hy ↦ ?_, LocalCutoff.norm_ketL2_eq_one]
  rw [ketL2_apply] at hy
  split_ifs at hy with h
  · rw [h]
  · exact absurd rfl hy

include hT

/-- **The resolvent on the square of a plaquette**: `-1 / (3 a)` by way of the state without flux
and `1 / (5 a)` by way of the state with spin `1`. -/
theorem IsLinkBasis.resolventForm_self_two [Fact (1 < L)] (p : PlaquetteIndex L D) {a : ℝ}
    (ha : 0 < a) : resolventForm (fun x ↦ ∑ e, a * ev (x e)) (3 * a) (hb.pairState p p)
      (hb.pairState p p) = ((-(2 / 15) * a⁻¹ : ℝ) : ℂ) := by
  classical
  obtain ⟨e₀, he₀⟩ : (hypercubicSquares L D p).2.links.Nonempty := by
    rw [← Finset.card_pos, card_links_hypercubicSquares]; norm_num
  have hcut : cut {fun _ ↦ o} (hb.pairState p p) =
      (ketL2 fun _ ↦ o : ConfigL2 ((Fin D → ZMod L) × Fin D) κ) := by
    refine lp.ext (funext fun x ↦ ?_)
    by_cases hx : x = fun _ ↦ o
    · rw [cut_apply_of_mem (by exact hx)]
      exact hb.pairState_self_apply hT he₀ (by rw [hx])
    · rw [cut_apply_of_notMem (by exact hx), ketL2_apply, ite_eq_right hx]
  rw [resolventForm_two (r₁ := -3 * a) (r₂ := 5 * a) {fun _ ↦ o} (fun x hx _ ↦ ?_)
    (fun x hx h0 ↦ ?_) (by nlinarith) (by positivity), hcut, LocalCutoff.norm_ketL2_eq_one,
    hb.norm_pairState_self]
  · congr 1
    field_simp
    norm_num
  · rw [Set.mem_singleton_iff.1 hx, Finset.sum_eq_zero fun e _ ↦ by rw [hb.ev_vacuum, mul_zero]]
    ring
  · obtain ⟨-, h2, h3⟩ := hb.pairState_support hT h0
    have h4 : ∀ e ∈ (hypercubicSquares L D p).2.links, ev (x e) = 2 := fun e he ↦ by
      refine (h2 e (by rwa [Finset.inter_self])).resolve_left fun h ↦ h0 ?_
      rw [hb.pairState_self_apply hT he h, ketL2_apply, ite_eq_right (by exact hx)]
    rw [← Finset.sum_subset (Finset.subset_univ (hypercubicSquares L D p).2.links) fun e _ he ↦ by
      rw [h3 e (by rwa [Finset.union_self]), hb.ev_vacuum, mul_zero],
      Finset.sum_congr rfl fun e he ↦ by rw [h4 e he], Finset.sum_const,
      card_links_hypercubicSquares, nsmul_eq_mul]
    push_cast
    ring

omit [μ.IsMulLeftInvariant] in
/-- The states `W_r W_p 1` and `W_s W_p 1` have no common configuration for `r ≠ s`. -/
theorem IsLinkBasis.resolventForm_eq_zero_of_ne [Fact (1 < L)] {p r s : PlaquetteIndex L D}
    (hL : 3 ≤ L) (hrs : r ≠ s) (d : ((Fin D → ZMod L) × Fin D → κ) → ℝ) (ε : ℝ) :
    resolventForm d ε (hb.pairState r p) (hb.pairState s p) = 0 := by
  rw [resolventForm]
  refine (tsum_congr fun x ↦ ?_).trans tsum_zero
  by_cases hx : hb.pairState r p x = 0
  · rw [hx, map_zero, zero_mul, mul_zero]
  by_cases hy : hb.pairState s p x = 0
  · rw [hy, mul_zero, mul_zero]
  exfalso
  have h := Finset.ext fun e ↦ (hb.pairState_half hT hx e).symm.trans (hb.pairState_half hT hy e)
  have h1 := symmDiff_left_injective _ h
  have h2 := card_inter_links_hypercubicSquares_le hL hrs
  rw [h1, Finset.inter_self, card_links_hypercubicSquares] at h2
  omega

/-- The resolvent of the state of one plaquette, which has the energy `3 a`. -/
private theorem IsLinkBasis.resolventForm_vacuum_two [Fact (1 < L)] (hL : 3 ≤ L)
    (r s : PlaquetteIndex L D) {a : ℝ} (ha : 0 < a) :
    resolventForm (fun x ↦ ∑ e, a * ev (x e)) 0 (hb.squareState r) (hb.squareState s) =
      if r = s then (((3 * a)⁻¹ : ℝ) : ℂ) else 0 := by
  have hE : ∀ x, hb.squareState r x ≠ 0 → ∑ e, a * ev (x e) = 0 + 3 * a := fun x hx ↦ by
    obtain ⟨h1, h2⟩ := hb.squareState_half hT hx
    rw [← Finset.sum_subset (Finset.subset_univ (hypercubicSquares L D r).2.links) fun e _ he ↦ by
      rw [h2 e he, hb.ev_vacuum, mul_zero],
      Finset.sum_congr rfl fun e he ↦ by rw [h1 e he], Finset.sum_const,
      card_links_hypercubicSquares, nsmul_eq_mul]
    push_cast
    ring
  split_ifs with h
  · subst h
    have hn : ‖hb.squareState r‖ = 1 := hb.norm_squareState r
    rw [resolventForm_two (r₁ := 3 * a) (r₂ := 3 * a) Set.univ (fun x _ hx ↦ hE x hx)
      (fun x hx _ ↦ absurd (Set.mem_univ x) hx) (by positivity) (by positivity), hn]
    congr 1
    ring
  · rw [resolventForm]
    refine (tsum_congr fun x ↦ ?_).trans tsum_zero
    by_cases hx : hb.squareState r x = 0
    · rw [hx, map_zero, zero_mul, mul_zero]
    by_cases hy : hb.squareState s x = 0
    · rw [hy, mul_zero, mul_zero]
    exfalso
    have h1 := Finset.ext fun e ↦ (hb.squareState_half_iff hT hx e).symm.trans
      (hb.squareState_half_iff hT hy e)
    have h2 := card_inter_links_hypercubicSquares_le hL h
    rw [h1, Finset.inter_self, card_links_hypercubicSquares] at h2
    omega

open Classical in
/-- **The second order of the energy of one plaquette of `SU(2)`** above the ground state:
`7 b_p² / (15 a) - Σ_r b_r² / (21 a)`, `b_r = 2 Re β_r`, where `r` ranges over the plaquettes
`r ≠ p` that have a link in common with `p`. -/
theorem IsLinkBasis.secondForm_self_two (hc : 0 < c) (hL : 3 ≤ L) (β : PlaquetteIndex L D → ℂ)
    (p : PlaquetteIndex L D) {a : ℝ} (ha : 0 < a) :
    secondForm (fun x ↦ ∑ e, a * ev (x e)) (3 * a) (∑ p : PlaquetteIndex L D,
      hb.magneticOperator (β p) (hypercubicSquares L D p).2.steps) (fun _ ↦ o)
        (hb.squareState p) (hb.squareState p) =
      ((7 / (15 * a) * (2 * (β p).re) ^ 2 - ∑ r, if r ≠ p ∧
        ¬Disjoint (hypercubicSquares L D p).2.links (hypercubicSquares L D r).2.links
          then (2 * (β r).re) ^ 2 / (21 * a) else 0 : ℝ) : ℂ) := by
  have : Fact (1 < L) := ⟨by omega⟩
  obtain ⟨δ, hδ, hd⟩ := hb.exists_gap_electric (D := D) (L := L) hc ha 3
  obtain ⟨δ', hδ', hd'⟩ := hb.exists_gap_electric (D := D) (L := L) hc ha 0
  rw [mul_comm a 3] at hd
  rw [mul_zero] at hd'
  have hn : ⟪hb.squareState p, hb.squareState p⟫_ℂ = 1 := by
    have h1 : ‖hb.squareState p‖ = 1 := hb.norm_squareState p
    rw [inner_self_eq_norm_sq_to_K, h1]
    simp
  rw [secondForm, hb.inner_magnetic_squareState hT hL, hn, hb.inner_magnetic_vacuum hT, zero_mul,
    sub_zero, zero_add, mul_one, hb.sum_magneticOperator_two, hb.sum_magneticOperator_two]
  have h1 := resolventForm_sum hδ hd (fun r ↦ 2 * (β r).re) (fun r ↦ hb.pairState r p)
    (fun r ↦ hb.pairState r p)
  have h2 := resolventForm_sum hδ' hd' (fun r ↦ 2 * (β r).re) (fun r ↦ hb.squareState r)
    (fun r ↦ hb.squareState r)
  have h3 : ∀ r, ∑ s, ((2 * (β r).re * (2 * (β s).re) : ℝ) : ℂ) *
      resolventForm (fun x ↦ ∑ e, a * ev (x e)) (3 * a) (hb.pairState r p) (hb.pairState s p) =
        ((2 * (β r).re * (2 * (β r).re) : ℝ) : ℂ) * resolventForm (fun x ↦ ∑ e, a * ev (x e))
          (3 * a) (hb.pairState r p) (hb.pairState r p) := fun r ↦ by
    refine Finset.sum_eq_single r (fun s _ hs ↦ ?_) (fun h ↦ absurd (Finset.mem_univ r) h)
    rw [hb.resolventForm_eq_zero_of_ne hT hL hs.symm, mul_zero]
  have h4 : ∀ r, ∑ s, ((2 * (β r).re * (2 * (β s).re) : ℝ) : ℂ) *
      resolventForm (fun x ↦ ∑ e, a * ev (x e)) 0 (hb.squareState r) (hb.squareState s) =
        ((2 * (β r).re * (2 * (β r).re) * (3 * a)⁻¹ : ℝ) : ℂ) := fun r ↦ by
    rw [Finset.sum_eq_single r (fun s _ hs ↦ by
      rw [hb.resolventForm_vacuum_two hT hL r s ha, ite_eq_right hs.symm, mul_zero])
      (fun h ↦ absurd (Finset.mem_univ r) h), hb.resolventForm_vacuum_two hT hL r r ha,
      ite_eq_left rfl]
    push_cast
    ring
  simp_rw [h3] at h1
  simp_rw [h4] at h2
  refine (congrArg₂ (fun u w : ℂ ↦ -u + w) h1 h2).trans ?_
  rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  have h5 : ∀ r, -(((2 * (β r).re * (2 * (β r).re) : ℝ) : ℂ) *
      resolventForm (fun x ↦ ∑ e, a * ev (x e)) (3 * a) (hb.pairState r p) (hb.pairState r p)) +
        ((2 * (β r).re * (2 * (β r).re) * (3 * a)⁻¹ : ℝ) : ℂ) =
      (((if r = p then 7 / (15 * a) * (2 * (β p).re) ^ 2 else 0) -
        (if r ≠ p ∧ ¬Disjoint (hypercubicSquares L D p).2.links (hypercubicSquares L D r).2.links
          then (2 * (β r).re) ^ 2 / (21 * a) else 0) : ℝ) : ℂ) := fun r ↦ by
    by_cases hr : r = p
    · subst hr
      rw [hb.resolventForm_self_two hT r ha, ite_eq_left rfl, ite_eq_right fun h ↦ h.1 rfl,
        ← Complex.ofReal_mul, ← Complex.ofReal_neg, ← Complex.ofReal_add]
      congr 1
      field_simp
      ring
    · rw [ite_eq_right hr]
      by_cases hD : Disjoint (hypercubicSquares L D p).2.links (hypercubicSquares L D r).2.links
      · have h6 := hb.resolventForm_disjoint_two hT hL (Ne.symm hr) hD ha
        rw [hb.pairState_comm hT p r] at h6
        rw [h6, ite_eq_right fun h ↦ h.2 hD, ← Complex.ofReal_mul, ← Complex.ofReal_neg,
          ← Complex.ofReal_add]
        congr 1
        ring
      · have h6 := hb.resolventForm_shared_two hT hL (Ne.symm hr) hD ha
        rw [hb.pairState_comm hT p r] at h6
        rw [h6, ite_eq_left ⟨hr, hD⟩, ← Complex.ofReal_mul, ← Complex.ofReal_neg,
          ← Complex.ofReal_add]
        congr 1
        field_simp
        ring
  rw [Finset.sum_congr rfl fun r _ ↦ h5 r, ← Complex.ofReal_sum, Finset.sum_sub_distrib,
    Finset.sum_ite_eq' Finset.univ p, ite_eq_left (Finset.mem_univ p)]

end YangMills

end LGT

end
