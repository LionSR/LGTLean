/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.GlueballStates
import LGTLean.Models.YangMills.LoopPairsSU2
import LGTLean.Reduction.SecondOrderBand

/-!
# Two plaquettes of `SU(2)`, and the second order between them

Let `W_p = tr U_p` be the plaquettes of the hypercubic torus of period `L ≥ 3`, for `SU(2)`, let `1`
be the state without flux, and `d = a Σ_e E_e²`. The state `W_p 1` has the energy `3 a`. For
`p ≠ q` the matrix elements of `(d - 3 a)⁻¹` between the states with two plaquettes are

* `⟨W_r W_p 1, (d - 3 a)⁻¹ W_s W_q 1⟩ = 0`, except for `r = p`, `s = q` and `r = q`, `s = p`
  (`LGT.YangMills.IsLinkBasis.resolventForm_eq_zero_two`);
* `⟨W_p W_p 1, (d - 3 a)⁻¹ W_q W_q 1⟩ = - 1 / (3 a)`, by way of the state without flux
  (`LGT.YangMills.IsLinkBasis.resolventForm_sq_two`);
* `⟨W_q W_p 1, (d - 3 a)⁻¹ W_p W_q 1⟩ = 1 / (3 a)` if `p` and `q` have no common link
  (`LGT.YangMills.IsLinkBasis.resolventForm_disjoint_two`), and
  `(1 / 4) / (3 a / 2) + (3 / 4) / (7 a / 2) = 8 / (21 a)` if they have one
  (`LGT.YangMills.IsLinkBasis.resolventForm_shared_two`): on the common link the two fluxes combine
  to spin `0` with the weight `1 / 4`, and to spin `1` with the weight `3 / 4`.
-/

open Finset Matrix ManyBody MeasureTheory LGT.CompactGroup LGT.FluxTail LGT.PatternGap
  LGT.ProductVacuum LGT.RepFunctions
open scoped InnerProductSpace lp symmDiff

noncomputable section

namespace LGT

namespace YangMills

open MatterSites

/-! ### The resolvent -/

/-- **The resolvent on two energies**: if the state `φ` has the energy `ε + r₁` on a set and
`ε + r₂` off it, then its resolvent is the sum of the weights divided by `r₁` and by `r₂`. -/
theorem _root_.LGT.PatternGap.resolventForm_two {X : Type*} {d : X → ℝ} {ε r₁ r₂ : ℝ}
    {φ : ℓ²(X, ℂ)} (S : Set X) (h₁ : ∀ x ∈ S, φ x ≠ 0 → d x = ε + r₁)
    (h₂ : ∀ x ∉ S, φ x ≠ 0 → d x = ε + r₂) (hr₁ : r₁ ≠ 0) (hr₂ : r₂ ≠ 0) :
    resolventForm d ε φ φ =
      ((r₁⁻¹ * ‖cut S φ‖ ^ 2 + r₂⁻¹ * (‖φ‖ ^ 2 - ‖cut S φ‖ ^ 2) : ℝ) : ℂ) := by
  have h3 : ∀ x, (((r₁⁻¹ : ℝ) : ℂ) • cut S φ + ((r₂⁻¹ : ℝ) : ℂ) • (φ - cut S φ)) x =
      ((r₁⁻¹ : ℝ) : ℂ) * cut S φ x + ((r₂⁻¹ : ℝ) : ℂ) * (φ x - cut S φ x) := fun x ↦ rfl
  rw [resolventForm_eq_inner (χ := ((r₁⁻¹ : ℝ) : ℂ) • cut S φ + ((r₂⁻¹ : ℝ) : ℂ) • (φ - cut S φ))
    (fun x ↦ ?_) (fun x hx ↦ ?_) φ]
  · have h4 : ⟪φ, cut S φ⟫_ℂ = ((‖cut S φ‖ ^ 2 : ℝ) : ℂ) := by
      have h5 : cut S (cut S φ) = cut S φ := lp.ext (funext fun x ↦ by
        by_cases hx : x ∈ S
        · rw [cut_apply_of_mem hx]
        · rw [cut_apply_of_notMem hx, cut_apply_of_notMem hx])
      rw [← h5, ← (isSelfAdjoint_cut S).star_eq, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
        (isSelfAdjoint_cut S).star_eq, h5, inner_self_eq_norm_sq_to_K]
      norm_cast
    rw [inner_add_right, inner_smul_right, inner_smul_right, inner_sub_right, h4,
      inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  · rw [h3]
    by_cases h0 : φ x = 0
    · by_cases hx : x ∈ S
      · simp [cut_apply_of_mem hx, h0]
      · simp [cut_apply_of_notMem hx, h0]
    by_cases hx : x ∈ S
    · rw [cut_apply_of_mem hx, h₁ x hx h0, add_sub_cancel_left, sub_self, mul_zero, add_zero,
        ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hr₁, Complex.ofReal_one, one_mul]
    · rw [cut_apply_of_notMem hx, h₂ x hx h0, add_sub_cancel_left, sub_zero, mul_zero, zero_add,
        ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hr₂, Complex.ofReal_one, one_mul]
  · rw [h3]
    by_cases h0 : φ x = 0
    · by_cases hx : x ∈ S
      · simp [cut_apply_of_mem hx, h0]
      · simp [cut_apply_of_notMem hx, h0]
    by_cases hx' : x ∈ S
    · exact absurd (by linarith [h₁ x hx' h0]) hr₁
    · exact absurd (by linarith [h₂ x hx' h0]) hr₂

/-- **The resolvent of two states with one configuration in common**, which has no energy. -/
theorem _root_.LGT.PatternGap.resolventForm_of_single {X : Type*} {d : X → ℝ} {ε : ℝ}
    {φ ψ : ℓ²(X, ℂ)} {p : X} (hd : d p = 0) (hφ : φ p = 1) (hψ : ψ p = 1)
    (h : ∀ x ≠ p, φ x = 0 ∨ ψ x = 0) : resolventForm d ε φ ψ = ((-ε⁻¹ : ℝ) : ℂ) := by
  rw [resolventForm, tsum_eq_single p fun x hx ↦ ?_]
  · rw [hφ, hψ, hd, map_one, mul_one, mul_one, zero_sub, inv_neg]
  · rcases h x hx with h | h <;> simp [h]

/-- **The resolvent of two linear combinations** with real coefficients. -/
theorem _root_.LGT.PatternGap.resolventForm_sum {X I : Type*} [Fintype I] {d : X → ℝ} {ε δ : ℝ}
    (hδ : 0 < δ) (hd : ∀ x, d x = ε ∨ δ ≤ |d x - ε|) (w : I → ℝ) (φ ψ : I → ℓ²(X, ℂ)) :
    resolventForm d ε (∑ i, (w i : ℂ) • φ i) (∑ i, (w i : ℂ) • ψ i) =
      ∑ i, ∑ j, ((w i * w j : ℝ) : ℂ) * resolventForm d ε (φ i) (ψ j) := by
  rw [← inner_bandInverse hδ hd, map_sum, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, inner_smul_left, inner_smul_right, inner_bandInverse, Complex.conj_ofReal]
  push_cast
  ring

/-- States without a common configuration are orthogonal. -/
theorem _root_.LGT.PatternGap.inner_eq_zero_of_support {X : Type*} {φ ψ : ℓ²(X, ℂ)}
    (h : ∀ x, φ x ≠ 0 → ψ x ≠ 0 → False) : ⟪φ, ψ⟫_ℂ = 0 := by
  rw [lp.inner_eq_tsum]
  refine (tsum_congr fun x ↦ ?_).trans tsum_zero
  by_cases hx : φ x = 0
  · rw [hx, inner_zero_left]
  · rw [not_not.1 fun hy ↦ h x hx hy, inner_zero_right]

/-- A double sum with two terms. -/
theorem sum_sum_eq_two {I : Type*} [Fintype I] {f : I → I → ℂ} {p q : I} (hpq : p ≠ q)
    (h : ∀ r s, ¬(r = p ∧ s = q) → ¬(r = q ∧ s = p) → f r s = 0) :
    ∑ r, ∑ s, f r s = f p q + f q p := by
  classical
  rw [← Fintype.sum_prod_type' (f := f), ← Finset.sum_subset (Finset.subset_univ
    ({(p, q), (q, p)} : Finset (I × I))) fun x _ hx ↦ ?_, Finset.sum_pair fun h ↦
      hpq (congrArg Prod.fst h)]
  rw [Finset.mem_insert, Finset.mem_singleton, not_or, Prod.ext_iff, Prod.ext_iff] at hx
  exact h x.1 x.2 hx.1 hx.2

variable [MeasurableSpace (specialUnitaryGroup (Fin 2) ℂ)]
  [BorelSpace (specialUnitaryGroup (Fin 2) ℂ)] {μ : Measure (specialUnitaryGroup (Fin 2) ℂ)}
  [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] {ι' : Type*} [Fintype ι'] [DecidableEq ι']
  {T : ι' → lieAlgebra (specialUnitaryHom (Fin 2))} {κ : Type*}
  {b : Module.Basis κ ℂ (Space (specialUnitaryHom (Fin 2)))} {ev : κ → ℝ} {o : κ} {c : ℝ}
  (hb : IsLinkBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup T b ev o c)
  (hT : IsColourBasis T) {L D : ℕ} [NeZero L]

/-- The state of the plaquette `p`: `tr U_p` on the state without flux. -/
def IsLinkBasis.squareState (p : PlaquetteIndex L D) : ConfigL2 ((Fin D → ZMod L) × Fin D) κ :=
  hb.loopOperator (orientedSteps p false) (ketL2 fun _ ↦ o)

/-- The state of two plaquettes. -/
def IsLinkBasis.pairState (r p : PlaquetteIndex L D) : ConfigL2 ((Fin D → ZMod L) × Fin D) κ :=
  hb.loopOperator (orientedSteps r false) (hb.squareState p)

include hb hT

omit [μ.IsMulLeftInvariant] in
/-- The links with flux of one plaquette. -/
theorem IsLinkBasis.squareState_half [Fact (1 < L)] {p : PlaquetteIndex L D}
    {x : (Fin D → ZMod L) × Fin D → κ} (hx : hb.squareState p x ≠ 0) :
    (∀ e ∈ (hypercubicSquares L D p).2.links, ev (x e) = 3 / 4) ∧
      ∀ e ∉ (hypercubicSquares L D p).2.links, x e = o := by
  have hC : ∑ e, (T e).val * (T e).val = ((3 / 4 : ℝ) : ℂ) • 1 := by
    rw [hT.sum_mul_self_specialUnitary]
    norm_num
  obtain ⟨h1, h2⟩ := hb.loopOperator_vacuum_apply_ne_zero hC (nodup_orientedSteps p false) hx
  exact ⟨fun e he ↦ h1 e ((mem_map_fst_orientedSteps p false e).2 he),
    fun e he ↦ h2 e fun h ↦ he ((mem_map_fst_orientedSteps p false e).1 h)⟩

omit [μ.IsMulLeftInvariant] in
/-- The flux of `W_r W_p 1` on a link of `r` which is not in `p`. -/
theorem IsLinkBasis.pairState_left [Fact (1 < L)] {r p : PlaquetteIndex L D}
    {x : (Fin D → ZMod L) × Fin D → κ} (hx : hb.pairState r p x ≠ 0)
    {e : (Fin D → ZMod L) × Fin D} (h1 : e ∈ (hypercubicSquares L D r).2.links)
    (h2 : e ∉ (hypercubicSquares L D p).2.links) : ev (x e) = 3 / 4 := by
  have hC : ∑ e, (T e).val * (T e).val = ((3 / 4 : ℝ) : ℂ) • 1 := by
    rw [hT.sum_mul_self_specialUnitary]
    norm_num
  exact hb.loopOperator_support_mem hC (nodup_orientedSteps r false)
    ((mem_map_fst_orientedSteps r false e).2 h1)
    (fun y hy ↦ (hb.squareState_half hT hy).2 e h2) hx

omit [μ.IsMulLeftInvariant] in
/-- The flux of `W_r W_p 1` on a link which is not in `r` is that of `W_p 1`. -/
theorem IsLinkBasis.pairState_right [Fact (1 < L)] {r p : PlaquetteIndex L D} {P : κ → Prop}
    {x : (Fin D → ZMod L) × Fin D → κ} (hx : hb.pairState r p x ≠ 0)
    {e : (Fin D → ZMod L) × Fin D} (h1 : e ∉ (hypercubicSquares L D r).2.links)
    (h2 : ∀ y, hb.squareState p y ≠ 0 → P (y e)) : P (x e) :=
  hb.loopOperator_support_notMem (P := P)
    (fun h ↦ h1 ((mem_map_fst_orientedSteps r false e).1 h)) h2 hx

omit [μ.IsMulLeftInvariant] in
/-- The flux of `W_r W_p 1` on a common link of `r` and `p`. -/
theorem IsLinkBasis.pairState_common [Fact (1 < L)] {r p : PlaquetteIndex L D}
    {x : (Fin D → ZMod L) × Fin D → κ} (hx : hb.pairState r p x ≠ 0)
    {e : (Fin D → ZMod L) × Fin D} (h1 : e ∈ (hypercubicSquares L D r).2.links)
    (h2 : e ∈ (hypercubicSquares L D p).2.links) : x e = o ∨ ev (x e) = 2 := by
  have h3 := (mem_map_fst_orientedSteps r false e).2 h1
  have h4 := (mem_map_fst_orientedSteps p false e).2 h2
  have h5 := nodup_orientedSteps r false
  have h6 := nodup_orientedSteps p false
  rw [IsLinkBasis.pairState, IsLinkBasis.squareState] at hx
  generalize orientedSteps r false = l at hx h3 h5
  generalize orientedSteps p false = l' at hx h4 h6
  exact hb.support_both_two hT h5 h6 h3 h4 hx

omit [μ.IsMulLeftInvariant] in
/-- **The flux of two plaquettes**: spin `1/2` on the links in exactly one of them, spin `0` or `1`
on the common links, and none on the others. -/
theorem IsLinkBasis.pairState_support [Fact (1 < L)] {r p : PlaquetteIndex L D}
    {x : (Fin D → ZMod L) × Fin D → κ} (hx : hb.pairState r p x ≠ 0) :
    (∀ e ∈ (hypercubicSquares L D r).2.links ∆ (hypercubicSquares L D p).2.links,
        ev (x e) = 3 / 4) ∧
      (∀ e ∈ (hypercubicSquares L D r).2.links ∩ (hypercubicSquares L D p).2.links,
        x e = o ∨ ev (x e) = 2) ∧
      ∀ e ∉ (hypercubicSquares L D r).2.links ∪ (hypercubicSquares L D p).2.links, x e = o := by
  refine ⟨fun e he ↦ ?_, fun e he ↦ ?_, fun e he ↦ ?_⟩
  · rcases mem_symmDiff.1 he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hb.pairState_left hT hx h1 h2
    · exact hb.pairState_right hT (P := fun k ↦ ev k = 3 / 4) hx h2
        fun y hy ↦ (hb.squareState_half hT hy).1 e h1
  · exact hb.pairState_common hT hx (mem_inter.1 he).1 (mem_inter.1 he).2
  · rw [mem_union, not_or] at he
    exact hb.pairState_right hT (P := fun k ↦ k = o) hx he.1
      fun y hy ↦ (hb.squareState_half hT hy).2 e he.2

omit [μ.IsMulLeftInvariant] in
/-- The links of spin `1/2` of two plaquettes. -/
theorem IsLinkBasis.pairState_half [Fact (1 < L)] {r p : PlaquetteIndex L D}
    {x : (Fin D → ZMod L) × Fin D → κ} (hx : hb.pairState r p x ≠ 0)
    (e : (Fin D → ZMod L) × Fin D) : ev (x e) = 3 / 4 ↔
      e ∈ (hypercubicSquares L D r).2.links ∆ (hypercubicSquares L D p).2.links := by
  obtain ⟨h1, h2, h3⟩ := hb.pairState_support hT hx
  refine ⟨fun h ↦ ?_, h1 e⟩
  by_contra h4
  by_cases h5 : e ∈ (hypercubicSquares L D r).2.links ∪ (hypercubicSquares L D p).2.links
  · have h6 : e ∈ (hypercubicSquares L D r).2.links ∩ (hypercubicSquares L D p).2.links := by
      rw [mem_symmDiff] at h4
      rw [mem_union] at h5
      rw [mem_inter]
      tauto
    rcases h2 e h6 with h7 | h7
    · rw [h7, hb.ev_vacuum] at h; norm_num at h
    · rw [h7] at h; norm_num at h
  · rw [h3 e h5, hb.ev_vacuum] at h; norm_num at h

omit [μ.IsMulLeftInvariant] in
/-- **The other matrix elements vanish**: for `p ≠ q` the states `W_r W_p 1` and `W_s W_q 1` have
no common configuration, except for `r = p`, `s = q` and `r = q`, `s = p`. -/
theorem IsLinkBasis.resolventForm_eq_zero_two (hL : 3 ≤ L) {p q r s : PlaquetteIndex L D}
    (hpq : p ≠ q) (h₁ : ¬(r = p ∧ s = q)) (h₂ : ¬(r = q ∧ s = p))
    (d : ((Fin D → ZMod L) × Fin D → κ) → ℝ) (ε : ℝ) :
    resolventForm d ε (hb.pairState r p) (hb.pairState s q) = 0 := by
  have : Fact (1 < L) := ⟨by omega⟩
  rw [resolventForm]
  refine (tsum_congr fun x ↦ ?_).trans tsum_zero
  by_cases hx : hb.pairState r p x = 0
  · rw [hx, map_zero, zero_mul, mul_zero]
  by_cases hy : hb.pairState s q x = 0
  · rw [hy, mul_zero, mul_zero]
  exfalso
  have h := Finset.ext fun e ↦ (hb.pairState_half hT hx e).symm.trans (hb.pairState_half hT hy e)
  rw [symmDiff_comm, symmDiff_comm (hypercubicSquares L D s).2.links] at h
  rcases eq_or_eq_of_symmDiff_links_eq hL hpq h with h' | h'
  exacts [h₁ h', h₂ h']

/-- The value of `W_p² 1` in the configuration without flux is one, and it has no other
configuration without flux on a link of `p`. -/
theorem IsLinkBasis.pairState_self_apply [Fact (1 < L)] {p : PlaquetteIndex L D}
    {x : (Fin D → ZMod L) × Fin D → κ} {e : (Fin D → ZMod L) × Fin D}
    (he : e ∈ (hypercubicSquares L D p).2.links) (hx : x e = o) :
    hb.pairState p p x = (ketL2 fun _ ↦ o : ConfigL2 ((Fin D → ZMod L) × Fin D) κ) x := by
  have h1 := hb.cut_loopOperator_sq_two hT (nodup_orientedSteps p false)
    ((mem_map_fst_orientedSteps p false e).2 he)
  rw [IsLinkBasis.pairState, IsLinkBasis.squareState]
  generalize hb.loopOperator (orientedSteps p false) (hb.loopOperator (orientedSteps p false)
    (ketL2 fun _ ↦ o)) = φ at h1 ⊢
  rw [← h1]
  exact (cut_apply_of_mem (B := {x | x e = o}) hx φ).symm

/-- **The exchange by way of the vacuum**: for `p ≠ q` the states `W_p² 1` and `W_q² 1` have only
the configuration without flux in common. -/
theorem IsLinkBasis.resolventForm_sq_two (hL : 3 ≤ L) {p q : PlaquetteIndex L D} (hpq : p ≠ q)
    (a ε : ℝ) : resolventForm (fun x ↦ ∑ e, a * ev (x e)) ε (hb.pairState p p)
      (hb.pairState q q) = ((-ε⁻¹ : ℝ) : ℂ) := by
  have : Fact (1 < L) := ⟨by omega⟩
  have hc := card_inter_links_hypercubicSquares_le hL hpq
  have h4 := card_links_hypercubicSquares p
  obtain ⟨e, he, heq⟩ : ∃ e ∈ (hypercubicSquares L D p).2.links,
      e ∉ (hypercubicSquares L D q).2.links := by
    by_contra! h
    rw [Finset.inter_eq_left.2 h, h4] at hc
    omega
  obtain ⟨e', he'⟩ : (hypercubicSquares L D q).2.links.Nonempty := by
    rw [← Finset.card_pos, card_links_hypercubicSquares]; norm_num
  have hv : (ketL2 fun _ ↦ o : ConfigL2 ((Fin D → ZMod L) × Fin D) κ) (fun _ ↦ o) = 1 := by
    rw [ketL2_apply, ite_eq_left rfl]
  have h1 : hb.pairState p p (fun _ ↦ o) = 1 :=
    (hb.pairState_self_apply hT (x := fun _ ↦ o) he rfl).trans hv
  have h2 : hb.pairState q q (fun _ ↦ o) = 1 :=
    (hb.pairState_self_apply hT (x := fun _ ↦ o) he' rfl).trans hv
  have h3 : ∀ x ≠ (fun _ ↦ o), hb.pairState p p x = 0 ∨ hb.pairState q q x = 0 := fun x h0 ↦ by
    by_cases hx : hb.pairState q q x = 0
    · exact .inr hx
    · have h5 : x e = o := (hb.pairState_support hT hx).2.2 e (by rwa [Finset.union_self])
      refine .inl ((hb.pairState_self_apply hT he h5).trans ?_)
      rw [ketL2_apply, ite_eq_right h0]
  have h6 : ∑ e : (Fin D → ZMod L) × Fin D, a * ev ((fun _ ↦ o : _ → κ) e) = 0 :=
    Finset.sum_eq_zero fun e _ ↦ by rw [hb.ev_vacuum, mul_zero]
  generalize hb.pairState p p = φ at h1 h3 ⊢
  generalize hb.pairState q q = ψ at h2 h3 ⊢
  exact resolventForm_of_single h6 h1 h2 h3

omit [μ.IsMulLeftInvariant] in
/-- The state of two plaquettes does not depend on their order. -/
theorem IsLinkBasis.pairState_comm (r p : PlaquetteIndex L D) :
    hb.pairState r p = hb.pairState p r := by
  rw [IsLinkBasis.pairState, IsLinkBasis.pairState, IsLinkBasis.squareState,
    IsLinkBasis.squareState]
  generalize orientedSteps r false = l
  generalize orientedSteps p false = l'
  generalize (ketL2 fun _ ↦ o : ConfigL2 ((Fin D → ZMod L) × Fin D) κ) = ψ
  have h := hb.commute_loopOperator l l'
  generalize hb.loopOperator l = A at h ⊢
  generalize hb.loopOperator l' = A' at h ⊢
  exact DFunLike.congr_fun h ψ

/-- The state of two different plaquettes is normalized. -/
theorem IsLinkBasis.norm_pairState (hL : 3 ≤ L) {p q : PlaquetteIndex L D} (hpq : p ≠ q) :
    ‖hb.pairState p q‖ = 1 := by
  have : Fact (1 < L) := ⟨by omega⟩
  have hc := card_inter_links_hypercubicSquares_le hL hpq
  have h4 := card_links_hypercubicSquares p
  obtain ⟨e, he, heq⟩ : ∃ e ∈ (hypercubicSquares L D p).2.links,
      e ∉ (hypercubicSquares L D q).2.links := by
    by_contra! h
    rw [Finset.inter_eq_left.2 h, h4] at hc
    omega
  obtain ⟨e', he'⟩ : (hypercubicSquares L D q).2.links.Nonempty := by
    rw [← Finset.card_pos, card_links_hypercubicSquares]; norm_num
  rw [IsLinkBasis.pairState, hb.norm_loopOperator_of_vacuum
    (fun _ ↦ mem_range_scalar_of_commute_specialUnitary) (nodup_orientedSteps p false)
    ((mem_map_fst_orientedSteps p false e).2 he) fun y hy ↦ (hb.squareState_half hT hy).2 e heq,
    IsLinkBasis.squareState, hb.norm_loopOperator_of_vacuum
    (fun _ ↦ mem_range_scalar_of_commute_specialUnitary) (nodup_orientedSteps q false)
    ((mem_map_fst_orientedSteps q false e').2 he') fun y hy ↦ ?_, LocalCutoff.norm_ketL2_eq_one]
  rw [ketL2_apply] at hy
  split_ifs at hy with h
  · rw [h]
  · exact absurd rfl hy

omit [μ.IsMulLeftInvariant] in
/-- The electric energy of two plaquettes without a common link. -/
theorem IsLinkBasis.energy_pairState_disjoint [Fact (1 < L)] {p q : PlaquetteIndex L D}
    (h : Disjoint (hypercubicSquares L D p).2.links (hypercubicSquares L D q).2.links) (a : ℝ)
    {x : (Fin D → ZMod L) × Fin D → κ} (hx : hb.pairState q p x ≠ 0) :
    ∑ e, a * ev (x e) = 6 * a := by
  obtain ⟨h1, -, h3⟩ := hb.pairState_support hT hx
  rw [← Finset.sum_subset (Finset.subset_univ ((hypercubicSquares L D q).2.links ∪
    (hypercubicSquares L D p).2.links)) fun e _ he ↦ by rw [h3 e he, hb.ev_vacuum, mul_zero],
    Finset.sum_congr rfl fun e he ↦ by
      rw [h1 e (by rwa [h.symm.symmDiff_eq_sup])], Finset.sum_const,
    Finset.card_union_of_disjoint h.symm, card_links_hypercubicSquares,
    card_links_hypercubicSquares, nsmul_eq_mul]
  push_cast
  ring

omit [μ.IsMulLeftInvariant] in
/-- The electric energy of two plaquettes with one common link. -/
theorem IsLinkBasis.energy_pairState_shared [Fact (1 < L)] {p q : PlaquetteIndex L D}
    {e₀ : (Fin D → ZMod L) × Fin D}
    (h : (hypercubicSquares L D q).2.links ∩ (hypercubicSquares L D p).2.links = {e₀}) (a : ℝ)
    {x : (Fin D → ZMod L) × Fin D → κ} (hx : hb.pairState q p x ≠ 0) :
    ∑ e, a * ev (x e) = 9 / 2 * a + a * ev (x e₀) := by
  obtain ⟨h1, -, h3⟩ := hb.pairState_support hT hx
  have h4 : (hypercubicSquares L D q).2.links ∪ (hypercubicSquares L D p).2.links =
      (hypercubicSquares L D q).2.links ∆ (hypercubicSquares L D p).2.links ∪ {e₀} := by
    rw [← h]
    exact (symmDiff_sup_inf _ _).symm
  have h5 : Disjoint ((hypercubicSquares L D q).2.links ∆ (hypercubicSquares L D p).2.links)
      {e₀} := by
    rw [← h]
    exact disjoint_symmDiff_inf _ _
  have h6 : ((hypercubicSquares L D q).2.links ∆ (hypercubicSquares L D p).2.links).card = 6 := by
    have h7 := Finset.card_union_add_card_inter (hypercubicSquares L D q).2.links
      (hypercubicSquares L D p).2.links
    rw [h4, Finset.card_union_of_disjoint h5, h, card_links_hypercubicSquares,
      card_links_hypercubicSquares, Finset.card_singleton] at h7
    omega
  rw [← Finset.sum_subset (Finset.subset_univ ((hypercubicSquares L D q).2.links ∪
    (hypercubicSquares L D p).2.links)) fun e _ he ↦ by rw [h3 e he, hb.ev_vacuum, mul_zero],
    h4, Finset.sum_union h5, Finset.sum_singleton,
    Finset.sum_congr rfl fun e he ↦ by rw [h1 e he], Finset.sum_const, h6, nsmul_eq_mul]
  push_cast
  ring

/-- **The exchange by way of two plaquettes without a common link.** -/
theorem IsLinkBasis.resolventForm_disjoint_two (hL : 3 ≤ L) {p q : PlaquetteIndex L D}
    (hpq : p ≠ q)
    (h : Disjoint (hypercubicSquares L D p).2.links (hypercubicSquares L D q).2.links) {a : ℝ}
    (ha : 0 < a) : resolventForm (fun x ↦ ∑ e, a * ev (x e)) (3 * a) (hb.pairState q p)
      (hb.pairState p q) = (((3 * a)⁻¹ : ℝ) : ℂ) := by
  have : Fact (1 < L) := ⟨by omega⟩
  rw [hb.pairState_comm hT p q, resolventForm_two (r₁ := 3 * a) (r₂ := 3 * a) Set.univ
    (fun x _ hx ↦ (hb.energy_pairState_disjoint hT h a hx).trans (by ring))
    (fun x hx _ ↦ absurd (Set.mem_univ x) hx) (by positivity) (by positivity),
    hb.norm_pairState hT hL hpq.symm]
  congr 1
  ring

/-- The part of two plaquettes without flux on their common link has the weight `1/4`. -/
theorem IsLinkBasis.norm_cut_pairState [Fact (1 < L)] {p q : PlaquetteIndex L D}
    {e₀ e₁ : (Fin D → ZMod L) × Fin D}
    (h : ∀ e, e ∈ (hypercubicSquares L D q).2.links ∧ e ∈ (hypercubicSquares L D p).2.links ↔
      e = e₀) (he₁ : e₁ ∈ (hypercubicSquares L D q).2.links) (hne : e₁ ≠ e₀) :
    ‖cut {x | x e₀ = o} (hb.pairState q p)‖ = 1 / 2 := by
  have h1 := nodup_orientedSteps q false
  have h2 := nodup_orientedSteps p false
  have h3 : ∀ e, e ∈ (orientedSteps q false).map Prod.fst ∧
      e ∈ (orientedSteps p false).map Prod.fst ↔ e = e₀ := fun e ↦ by
    rw [mem_map_fst_orientedSteps, mem_map_fst_orientedSteps, h]
  have h4 := (mem_map_fst_orientedSteps q false e₁).2 he₁
  rw [IsLinkBasis.pairState, IsLinkBasis.squareState]
  generalize orientedSteps q false = l at h1 h3 h4 ⊢
  generalize orientedSteps p false = l' at h2 h3 ⊢
  exact hb.norm_cut_loopOperator_mul_two hT h1 h2 h3 h4 hne

/-- **The exchange by way of two plaquettes with a common link**: `(1/4) / (3a/2) + (3/4) / (7a/2) =
8 / (21 a)`. -/
theorem IsLinkBasis.resolventForm_shared_two (hL : 3 ≤ L) {p q : PlaquetteIndex L D}
    (hpq : p ≠ q)
    (h : ¬Disjoint (hypercubicSquares L D p).2.links (hypercubicSquares L D q).2.links) {a : ℝ}
    (ha : 0 < a) : resolventForm (fun x ↦ ∑ e, a * ev (x e)) (3 * a) (hb.pairState q p)
      (hb.pairState p q) = ((8 / 21 * a⁻¹ : ℝ) : ℂ) := by
  have : Fact (1 < L) := ⟨by omega⟩
  have hc := card_inter_links_hypercubicSquares_le hL hpq.symm
  obtain ⟨e₀, he₀⟩ : ∃ e₀, (hypercubicSquares L D q).2.links ∩
      (hypercubicSquares L D p).2.links = {e₀} := by
    rw [← Finset.card_eq_one]
    refine le_antisymm hc (Finset.card_pos.2 ?_)
    rw [Finset.inter_comm]
    exact Finset.not_disjoint_iff_nonempty_inter.1 h
  have h1 : ∀ e, e ∈ (hypercubicSquares L D q).2.links ∧ e ∈ (hypercubicSquares L D p).2.links ↔
      e = e₀ := fun e ↦ by rw [← Finset.mem_inter, he₀, Finset.mem_singleton]
  obtain ⟨e₁, he₁, hne⟩ : ∃ e₁ ∈ (hypercubicSquares L D q).2.links, e₁ ≠ e₀ :=
    Finset.exists_mem_ne (by rw [card_links_hypercubicSquares]; norm_num) e₀
  have hw := hb.norm_cut_pairState hT h1 he₁ hne
  rw [hb.pairState_comm hT p q, resolventForm_two (r₁ := 3 / 2 * a) (r₂ := 7 / 2 * a)
    {x | x e₀ = o} (fun x hx h0 ↦ ?_) (fun x hx h0 ↦ ?_) (by positivity) (by positivity),
    hb.norm_pairState hT hL hpq.symm, hw]
  · congr 1
    field_simp
    norm_num
  · rw [hb.energy_pairState_shared hT he₀ a h0, show x e₀ = o from hx, hb.ev_vacuum]
    ring
  · rw [hb.energy_pairState_shared hT he₀ a h0,
      ((hb.pairState_support hT h0).2.1 e₀ (by rw [he₀]; exact Finset.mem_singleton_self _)
        ).resolve_left hx]
    ring

omit [μ.IsMulLeftInvariant] in
/-- The links with spin `1/2` of one plaquette. -/
theorem IsLinkBasis.squareState_half_iff [Fact (1 < L)] {p : PlaquetteIndex L D}
    {x : (Fin D → ZMod L) × Fin D → κ} (hx : hb.squareState p x ≠ 0)
    (e : (Fin D → ZMod L) × Fin D) :
    ev (x e) = 3 / 4 ↔ e ∈ (hypercubicSquares L D p).2.links := by
  obtain ⟨h1, h2⟩ := hb.squareState_half hT hx
  refine ⟨fun h ↦ ?_, h1 e⟩
  by_contra h3
  rw [h2 e h3, hb.ev_vacuum] at h
  norm_num at h

omit [μ.IsMulLeftInvariant] in
/-- **The first order vanishes**: `⟨W_p 1, W_r W_q 1⟩ = 0`, since the number of the links of spin
`1/2` is four on the one side, and zero or at least six on the other. -/
theorem IsLinkBasis.inner_squareState_pairState (hL : 3 ≤ L) (p q r : PlaquetteIndex L D) :
    ⟪hb.squareState p, hb.pairState r q⟫_ℂ = 0 := by
  have : Fact (1 < L) := ⟨by omega⟩
  refine inner_eq_zero_of_support fun x hx hy ↦ ?_
  have h := Finset.ext fun e ↦ (hb.squareState_half_iff hT hx e).symm.trans
    (hb.pairState_half hT hy e)
  have h1 := congrArg Finset.card h
  rw [card_links_hypercubicSquares] at h1
  by_cases hrq : r = q
  · rw [hrq, symmDiff_self, Finset.bot_eq_empty, Finset.card_empty] at h1
    omega
  · have h2 := card_inter_links_hypercubicSquares_le hL hrq
    have h3 := Finset.card_union_add_card_inter (hypercubicSquares L D r).2.links
      (hypercubicSquares L D q).2.links
    have h4 := Finset.card_union_of_disjoint (disjoint_symmDiff_inf
      (hypercubicSquares L D r).2.links (hypercubicSquares L D q).2.links)
    rw [← Finset.sup_eq_union, symmDiff_sup_inf, Finset.sup_eq_union, Finset.inf_eq_inter] at h4
    rw [card_links_hypercubicSquares, card_links_hypercubicSquares] at h3
    omega

omit [μ.IsMulLeftInvariant] in
/-- The states of two different plaquettes are orthogonal. -/
theorem IsLinkBasis.inner_squareState (hL : 3 ≤ L) {p q : PlaquetteIndex L D} (hpq : p ≠ q) :
    ⟪hb.squareState p, hb.squareState q⟫_ℂ = 0 := by
  have : Fact (1 < L) := ⟨by omega⟩
  refine inner_eq_zero_of_support fun x hx hy ↦ ?_
  have h := Finset.ext fun e ↦ (hb.squareState_half_iff hT hx e).symm.trans
    (hb.squareState_half_iff hT hy e)
  have h1 := card_inter_links_hypercubicSquares_le hL hpq
  rw [h, Finset.inter_self, card_links_hypercubicSquares] at h1
  omega

omit [μ.IsMulLeftInvariant] in
/-- The state of a plaquette is orthogonal to the state without flux. -/
theorem IsLinkBasis.inner_vacuum_squareState [Fact (1 < L)] (p : PlaquetteIndex L D) :
    ⟪(ketL2 fun _ ↦ o : ConfigL2 ((Fin D → ZMod L) × Fin D) κ), hb.squareState p⟫_ℂ = 0 := by
  obtain ⟨e, he⟩ : (hypercubicSquares L D p).2.links.Nonempty := by
    rw [← Finset.card_pos, card_links_hypercubicSquares]; norm_num
  refine inner_eq_zero_of_support fun x hx hy ↦ ?_
  have h1 := (hb.squareState_half hT hy).1 e he
  rw [ketL2_apply] at hx
  split_ifs at hx with h
  · rw [h, hb.ev_vacuum] at h1
    norm_num at h1
  · exact hx rfl

omit [μ.IsMulLeftInvariant] hT [NeZero L] in
/-- The magnetic energy of `SU(2)` is a real combination of the plaquettes. -/
theorem IsLinkBasis.magneticOperator_two (β : ℂ) (p : PlaquetteIndex L D) :
    hb.magneticOperator β (hypercubicSquares L D p).2.steps =
      ((2 * β.re : ℝ) : ℂ) • hb.loopOperator (orientedSteps p false) := by
  have h1 : (hypercubicSquares L D p).2.steps = orientedSteps p false := rfl
  rw [IsLinkBasis.magneticOperator, hb.loopOperator_reverse_two, ← add_smul, h1]
  congr 1
  rw [Complex.star_def, Complex.add_conj]

omit [μ.IsMulLeftInvariant] hT in
/-- The magnetic energy on a state. -/
theorem IsLinkBasis.sum_magneticOperator_two (β : PlaquetteIndex L D → ℂ)
    (ψ : ConfigL2 ((Fin D → ZMod L) × Fin D) κ) :
    (∑ p : PlaquetteIndex L D, hb.magneticOperator (β p) (hypercubicSquares L D p).2.steps) ψ =
      ∑ p, ((2 * (β p).re : ℝ) : ℂ) • hb.loopOperator (orientedSteps p false) ψ := by
  rw [_root_.sum_apply]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [hb.magneticOperator_two]
  rfl

omit [μ.IsMulLeftInvariant] in
/-- The first order of the magnetic energy vanishes between the states of plaquettes. -/
theorem IsLinkBasis.inner_magnetic_squareState (hL : 3 ≤ L) (β : PlaquetteIndex L D → ℂ)
    (p q : PlaquetteIndex L D) :
    ⟪hb.squareState p, (∑ p : PlaquetteIndex L D,
      hb.magneticOperator (β p) (hypercubicSquares L D p).2.steps) (hb.squareState q)⟫_ℂ = 0 := by
  rw [hb.sum_magneticOperator_two, inner_sum]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  have h1 := hb.inner_squareState_pairState hT hL p q r
  rw [IsLinkBasis.pairState] at h1
  rw [inner_smul_right, h1, mul_zero]

omit [μ.IsMulLeftInvariant] in
/-- The first order of the magnetic energy vanishes in the state without flux. -/
theorem IsLinkBasis.inner_magnetic_vacuum [Fact (1 < L)] (β : PlaquetteIndex L D → ℂ) :
    ⟪(ketL2 fun _ ↦ o : ConfigL2 ((Fin D → ZMod L) × Fin D) κ), (∑ p : PlaquetteIndex L D,
      hb.magneticOperator (β p) (hypercubicSquares L D p).2.steps) (ketL2 fun _ ↦ o)⟫_ℂ = 0 := by
  rw [hb.sum_magneticOperator_two, inner_sum]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  have h1 := hb.inner_vacuum_squareState hT r
  rw [IsLinkBasis.squareState] at h1
  rw [inner_smul_right, h1, mul_zero]

omit [μ.IsMulLeftInvariant] hT in
/-- The electric energies near a value are discrete. -/
theorem IsLinkBasis.exists_gap_electric (hc : 0 < c) {a : ℝ} (ha : 0 < a) (y : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : (Fin D → ZMod L) × Fin D → κ,
      ∑ e, a * ev (x e) = a * y ∨ δ ≤ |∑ e, a * ev (x e) - a * y| := by
  obtain ⟨δ, hδ, h⟩ := exists_gap_sum (C := ev) hc (fun k ↦ by
    by_cases hk : k = o
    · exact .inl (hk ▸ hb.ev_vacuum)
    · exact .inr (hb.le_ev k hk)) hb.finite y
  refine ⟨a * δ, by positivity, fun x ↦ ?_⟩
  rw [← Finset.mul_sum, ← mul_sub, abs_mul, abs_of_pos ha]
  rcases h x with h | h
  · exact .inl (by rw [h])
  · exact .inr (mul_le_mul_of_nonneg_left h ha.le)

open Classical in
/-- **The second order between two plaquettes of `SU(2)`** is `-(2 Re β_p) (2 Re β_q) / (21 a)` if
they have a common link, and zero otherwise. -/
theorem IsLinkBasis.secondForm_two (hc : 0 < c) (hL : 3 ≤ L) (β : PlaquetteIndex L D → ℂ)
    {p q : PlaquetteIndex L D} (hpq : p ≠ q) {a : ℝ} (ha : 0 < a) :
    secondForm (fun x ↦ ∑ e, a * ev (x e)) (3 * a) (∑ p : PlaquetteIndex L D,
      hb.magneticOperator (β p) (hypercubicSquares L D p).2.steps) (fun _ ↦ o)
        (hb.squareState p) (hb.squareState q) =
      if Disjoint (hypercubicSquares L D p).2.links (hypercubicSquares L D q).2.links then 0
      else ((-(2 * (β p).re * (2 * (β q).re) / (21 * a)) : ℝ) : ℂ) := by
  have : Fact (1 < L) := ⟨by omega⟩
  obtain ⟨δ, hδ, hd⟩ := hb.exists_gap_electric (D := D) (L := L) hc ha 3
  rw [mul_comm a 3] at hd
  rw [secondForm, hb.inner_magnetic_squareState hT hL, hb.inner_squareState hT hL hpq, mul_zero,
    mul_zero, add_zero, sub_zero, zero_add, hb.sum_magneticOperator_two,
    hb.sum_magneticOperator_two]
  have h1 := resolventForm_sum hδ hd (fun r ↦ 2 * (β r).re) (fun r ↦ hb.pairState r p)
    (fun r ↦ hb.pairState r q)
  rw [sum_sum_eq_two hpq fun r s h h' ↦ by
    rw [hb.resolventForm_eq_zero_two hT hL hpq h h', mul_zero],
    hb.resolventForm_sq_two hT hL hpq] at h1
  refine (congrArg Neg.neg h1).trans ?_
  split_ifs with h
  · rw [hb.resolventForm_disjoint_two hT hL hpq h ha]
    push_cast
    ring
  · rw [hb.resolventForm_shared_two hT hL hpq h ha, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      ← Complex.ofReal_add, ← Complex.ofReal_neg]
    congr 1
    field_simp
    ring

end YangMills

end LGT

end
