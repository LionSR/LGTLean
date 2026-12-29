/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.ParallelLoops

/-!
# Contracting Wilson loops at a private link

Suppose that an edge of a simple loop `l` is absent from a second loop `q`.
In the scalar product of the state with two traces against the joined trace,
integration over this edge removes `l` and costs a factor `1/N`. We work
in the electric basis, where this integration is a projection. The calculation
gives the weights of the two channels in the glueball problem in `mission.yaml`.
-/

open Matrix ManyBody MeasureTheory LGT.CompactGroup LGT.FluxTail LGT.PatternGap
  LGT.ProductVacuum LGT.RepFunctions
open scoped InnerProductSpace lp

noncomputable section

namespace LGT.YangMills

open MatterSites

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] {μ : Measure G} [IsProbabilityMeasure μ]
  {hD : Continuous D} {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ}
  {ι' : Type*} [Fintype ι'] {T : ι' → lieAlgebra D} {κ 𝔼 : Type*}
  {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {c : ℝ}
  (hb : IsLinkBasis μ hD hU T b ev o c)

include hb


theorem IsLinkBasis.lineOperator_append (l q : List (𝔼 × Bool)) :
    hb.lineOperator (l ++ q) = hb.lineOperator l * hb.lineOperator q := by
  rw [lineOperator, List.map_append, List.prod_append, lineOperator, lineOperator]

/-- Cyclicity of a Wilson loop, allowing repeated links. -/
theorem IsLinkBasis.loopOperator_cycle (l q : List (𝔼 × Bool)) :
    hb.loopOperator (l ++ q) = hb.loopOperator (q ++ l) := by
  rw [loopOperator, loopOperator, hb.lineOperator_append, hb.lineOperator_append,
    Matrix.trace, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    (hb.commute_lineOperator l q _ _ _ _).eq

/-- Starting the reversed trace with the same link, traversed backwards. -/
theorem IsLinkBasis.star_loopOperator_cons (e : 𝔼) (s : Bool) (l : List (𝔼 × Bool)) :
    star (hb.loopOperator ((e, s) :: l)) = hb.loopOperator ((e, !s) :: reverseSteps l) := by
  rw [hb.star_loopOperator]
  have h : reverseSteps ((e, s) :: l) = reverseSteps l ++ [(e, !s)] := by
    simp [reverseSteps]
  rw [h, hb.loopOperator_cycle]
  rfl

/-- A trace with a return along `b` and the conjugation by `a` erased. -/
theorem IsLinkBasis.loopOperator_retrace (a b' q : List (𝔼 × Bool)) :
    hb.loopOperator (reverseSteps (b' ++ a) ++ (b' ++ q ++ a)) = hb.loopOperator q := by
  have h1 : reverseSteps (b' ++ a) = reverseSteps a ++ reverseSteps b' := by
    simp [reverseSteps]
  have h2 : ∀ l : List (𝔼 × Bool),
      hb.lineOperator (reverseSteps l) * hb.lineOperator l = 1 := fun l ↦ by
    rw [← hb.conjTranspose_lineOperator, hb.conjTranspose_lineOperator_mul]
  have h3 := h2 (reverseSteps a)
  rw [reverseSteps_reverseSteps] at h3
  rw [h1, List.append_assoc, hb.loopOperator_cycle, loopOperator, loopOperator]
  simp only [hb.lineOperator_append, mul_assoc]
  rw [← mul_assoc (hb.lineOperator (reverseSteps b')), h2, one_mul, h3, mul_one]

variable [Nonempty n] [DecidableEq ι'] (hT : IsColourBasis T)
    (hD0 : ∀ X, X ∈ lieAlgebra D ↔ X.trace = 0)

include hT hD0

/-- The projection on the vacuum at a private link of the first loop. -/
theorem IsLinkBasis.cut_star_loopOperator_join {l q : List (𝔼 × Bool)}
    (hl : (l.map Prod.fst).Nodup) {e : 𝔼} (he : e ∈ l.map Prod.fst)
    (hq : e ∉ q.map Prod.fst) :
    cut {x : 𝔼 → κ | x e = o}
        (star (hb.loopOperator l) (hb.loopOperator (l ++ q) (ketL2 fun _ ↦ o))) =
      (Fintype.card n : ℂ)⁻¹ • hb.loopOperator q (ketL2 fun _ ↦ o) := by
  obtain ⟨⟨d, s⟩, ht, rfl⟩ := List.mem_map.1 he
  obtain ⟨a, m, rfl⟩ := List.append_of_mem ht
  rw [List.map_append, List.map_cons, List.nodup_append, List.nodup_cons] at hl
  have h1 : d ∉ a.map Prod.fst := fun h ↦ hl.2.2 _ h _ List.mem_cons_self rfl
  have h2 : d ∉ m.map Prod.fst := hl.2.1.1
  have h3 : d ∉ (reverseSteps (m ++ a)).map Prod.fst := by
    simpa [reverseSteps, List.map_map, Function.comp_def] using And.intro h1 h2
  have h4 : d ∉ (m ++ q ++ a).map Prod.fst := by
    simp [h1, h2, show d ∉ q.map Prod.fst from hq]
  have h5 : hb.loopOperator ((a ++ (d, s) :: m) ++ q) =
      hb.loopOperator ((d, s) :: (m ++ q ++ a)) := by
    rw [List.append_assoc, hb.loopOperator_cycle]
    rfl
  rw [h5, hb.loopOperator_cycle a, List.cons_append, hb.star_loopOperator_cons]
  have h6 := hb.cut_loopOperator_mul hT hD0 (s := !s) h3 h4
  rw [Bool.not_not, hb.loopOperator_retrace] at h6
  exact h6

/-- The scalar product of the two contractions of a pair of loops.
The second loop may intersect the first in several links. -/
theorem IsLinkBasis.inner_loopOperator_join {l q : List (𝔼 × Bool)}
    (hl : (l.map Prod.fst).Nodup) {e : 𝔼} (he : e ∈ l.map Prod.fst)
    (hq : e ∉ q.map Prod.fst) :
    let ψ := hb.loopOperator q (ketL2 fun _ ↦ o)
    ⟪hb.loopOperator l ψ, hb.loopOperator (l ++ q) (ketL2 fun _ ↦ o)⟫_ℂ =
      (Fintype.card n : ℂ)⁻¹ * ⟪ψ, ψ⟫_ℂ := by
  classical
  intro ψ
  let S := {x : 𝔼 → κ | x e = o}
  have hψ : cut S ψ = ψ := by
    refine lp.ext (funext fun x ↦ ?_)
    by_cases hx : x ∈ S
    · exact cut_apply_of_mem hx ψ
    rw [cut_apply_of_notMem hx]
    symm
    by_contra hn
    refine hx (hb.loopOperator_support_notMem hq (P := fun k ↦ k = o) (fun y hy ↦ ?_) hn)
    rw [ketL2_apply] at hy
    split_ifs at hy with h
    · rw [h]
    · exact absurd rfl hy
  have hS : ∀ v, ⟪ψ, v⟫_ℂ = ⟪ψ, cut S v⟫_ℂ := fun v ↦ by
    rw [← (isSelfAdjoint_cut S).star_eq, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right, hψ]
  rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
    hS, hb.cut_star_loopOperator_join hT hD0 hl he hq, inner_smul_right]

omit hT hD0 [Nonempty n] [DecidableEq ι'] in
/-- Start a simple loop at a prescribed directed step. The two traces, once
and twice around the loop, are unchanged. -/
theorem IsLinkBasis.exists_cons_at_step {l : List (𝔼 × Bool)} (hl : (l.map Prod.fst).Nodup)
    {e : 𝔼} {s : Bool} (he : (e, s) ∈ l) :
    ∃ m : List (𝔼 × Bool), hb.loopOperator l = hb.loopOperator ((e, s) :: m) ∧
      hb.loopOperator (l ++ l) = hb.loopOperator (((e, s) :: m) ++ ((e, s) :: m)) ∧
      (m.map Prod.fst).Nodup ∧ (∀ f, f ∈ m.map Prod.fst ↔ f ∈ l.map Prod.fst ∧ f ≠ e) := by
  obtain ⟨a, z, rfl⟩ := List.append_of_mem he
  have hp : ((a ++ (e, s) :: z).map Prod.fst).Perm (((e, s) :: (z ++ a)).map Prod.fst) :=
    List.Perm.map _ (List.perm_append_comm.trans (by simp))
  have h1 := hp.nodup_iff.1 hl
  rw [List.map_cons, List.nodup_cons] at h1
  refine ⟨z ++ a, hb.loopOperator_cycle a ((e, s) :: z), ?_, h1.2, fun f ↦ ?_⟩
  · rw [List.append_assoc, hb.loopOperator_cycle a]
    simp only [List.append_assoc, List.cons_append]
  · rw [hp.mem_iff, List.map_cons, List.mem_cons]
    constructor
    · exact fun h ↦ ⟨.inr h, fun h2 ↦ h1.1 (h2 ▸ h)⟩
    · exact fun h ↦ h.1.resolve_left h.2

/-- Two opposite circuits around one simple loop give the vacuum upon projection
to zero flux on any one of its links. -/
theorem IsLinkBasis.cut_loopOperator_star {l : List (𝔼 × Bool)}
    (hl : (l.map Prod.fst).Nodup) {e : 𝔼} (he : e ∈ l.map Prod.fst) :
    cut {x : 𝔼 → κ | x e = o}
        (hb.loopOperator l (star (hb.loopOperator l) (ketL2 fun _ ↦ o))) =
      ketL2 fun _ ↦ o := by
  have h := hb.cut_star_loopOperator_join hT hD0 hl he (q := []) (by simp)
  have hq : hb.loopOperator ([] : List (𝔼 × Bool)) =
      (Fintype.card n : ℂ) • (1 : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) := by
    rw [loopOperator, lineOperator, List.map_nil, List.prod_nil, Matrix.trace_one,
      Nat.cast_smul_eq_nsmul, nsmul_one]
  rw [List.append_nil, hq, _root_.smul_apply, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero), one_smul,
    hb.star_loopOperator] at h
  rw [hb.star_loopOperator]
  have hc := DFunLike.congr_fun (hb.commute_loopOperator l (reverseSteps l)).eq
    (ketL2 fun _ ↦ o)
  exact (congrArg (cut {x : 𝔼 → κ | x e = o}) hc).trans h

/-- Projection of the square of a Wilson loop to the antisymmetric flux at
one edge gives the same state at every edge. -/
theorem IsLinkBasis.cut_loopOperator_twice {l : List (𝔼 × Bool)} (hl : (l.map Prod.fst).Nodup)
    {e : 𝔼} (he : e ∈ l.map Prod.fst) :
    cut {x : 𝔼 → κ | ev (x e) = antisymmetricCasimir (Fintype.card n)}
        (hb.loopOperator l (hb.loopOperator l (ketL2 fun _ ↦ o))) =
      (2 : ℂ)⁻¹ • (hb.loopOperator l (hb.loopOperator l (ketL2 fun _ ↦ o)) -
        hb.loopOperator (l ++ l) (ketL2 fun _ ↦ o)) := by
  obtain ⟨⟨d, s⟩, ht, rfl⟩ := List.mem_map.1 he
  obtain ⟨m, h1, h2, -, h3⟩ := hb.exists_cons_at_step hl ht
  have hm : d ∉ m.map Prod.fst := fun h ↦ ((h3 d).1 h).2 rfl
  rw [h1, h2]
  exact hb.cut_parallel_loops hT hD0 hm hm

/-- For two normalized simple loops with a private link on the first, the
squared weight of the antisymmetric part is `(N - 1) / (2 N)`. -/
theorem IsLinkBasis.inner_cut_parallel_loops {e : 𝔼} {s : Bool} {l q : List (𝔼 × Bool)}
    (hl : e ∉ l.map Prod.fst) (hq : e ∉ q.map Prod.fst)
    (hn : (l.map Prod.fst).Nodup) {f : 𝔼} (hf : f ∈ l.map Prod.fst) (hfq : f ∉ q.map Prod.fst)
    (h1 : ‖hb.loopOperator ((e, s) :: q) (ketL2 fun _ ↦ o)‖ = 1)
    (h2 : ‖hb.loopOperator ((e, s) :: l)
      (hb.loopOperator ((e, s) :: q) (ketL2 fun _ ↦ o))‖ = 1) :
    let ψ := hb.loopOperator ((e, s) :: l)
      (hb.loopOperator ((e, s) :: q) (ketL2 fun _ ↦ o))
    ⟪ψ, cut {x : 𝔼 → κ | ev (x e) = antisymmetricCasimir (Fintype.card n)} ψ⟫_ℂ =
      (2 : ℂ)⁻¹ * (1 - (Fintype.card n : ℂ)⁻¹) := by
  have h3 := hb.inner_loopOperator_join hT hD0 (l := (e, s) :: l) (q := (e, s) :: q)
    (by rw [List.map_cons, List.nodup_cons]; exact ⟨hl, hn⟩) (e := f)
    (by rw [List.map_cons, List.mem_cons]; exact .inr hf) (by
      rw [List.map_cons, List.mem_cons]
      exact fun h ↦ h.elim (fun h' ↦ hl ((show f = e from h') ▸ hf)) hfq)
  dsimp only at h3 ⊢
  rw [hb.cut_parallel_loops hT hD0 hl hq, inner_smul_right, inner_sub_right, h3,
    inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, h1, h2]
  simp

/-- Two parallel traversals support only the symmetric and antisymmetric fluxes. -/
theorem IsLinkBasis.support_parallel_loops {e : 𝔼} {s : Bool} {l q : List (𝔼 × Bool)}
    (hl : e ∉ l.map Prod.fst) (hq : e ∉ q.map Prod.fst) {x : 𝔼 → κ}
    (hx : hb.loopOperator ((e, s) :: l) (hb.loopOperator ((e, s) :: q) (ketL2 fun _ ↦ o)) x ≠
      0) : ev (x e) = antisymmetricCasimir (Fintype.card n) ∨
        ev (x e) = antisymmetricCasimir (Fintype.card n) + 2 := by
  obtain ⟨h1, h2⟩ := hb.energy_parallel_loops hT hD0 (s := s) hl hq x
  by_contra! h
  have hm := not_ne_iff.mp (mt h1 h.1)
  have hp := not_ne_iff.mp (mt h2 h.2)
  apply hx
  linear_combination hm / 2 + hp / 2

/-- The norm of the vacuum component on the unique common link, for two loops
that follow that link in opposite directions. -/
theorem IsLinkBasis.norm_cut_opposite_loops [μ.IsMulLeftInvariant]
    (hcomm : ∀ X : Matrix n n ℂ, (∀ g, D g * X = X * D g) → X ∈ Set.range (Matrix.scalar n))
    {e : 𝔼} {s : Bool} {l q : List (𝔼 × Bool)}
    (hl : e ∉ l.map Prod.fst) (hq : e ∉ q.map Prod.fst)
    (hn : ((l ++ q).map Prod.fst).Nodup) {f : 𝔼} (hf : f ∈ l.map Prod.fst) :
    ‖cut {x : 𝔼 → κ | x e = o}
        (hb.loopOperator ((e, s) :: l) (hb.loopOperator ((e, !s) :: q) (ketL2 fun _ ↦ o)))‖ =
      (Fintype.card n : ℝ)⁻¹ := by
  classical
  rw [hb.cut_loopOperator_mul hT hD0 hl hq, norm_smul,
    hb.norm_loopOperator_of_vacuum hcomm hn (e := f)
      (by rw [List.map_append, List.mem_append]; exact .inl hf) fun y hy ↦ ?_,
    LocalCutoff.norm_ketL2_eq_one]
  · simp
  · rw [ketL2_apply] at hy
    split_ifs at hy with h
    · rw [h]
    · exact absurd rfl hy

end LGT.YangMills
