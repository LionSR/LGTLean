/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.PathNodup
import LGTLean.Models.YangMills.FermionEntropy
import LGTLean.Models.YangMills.GaugeAlgebraEntropy
import LGTLean.Reduction.CutProducts

/-!
# Plaquettes and hopping terms of fermions in the trace norm across a cut

Consider a lattice gauge theory with fermions on the sites `E ⊕ V`, the links and the vertices
(`LGT.YangMills.MatterSites.siteSystem`), for a representation by `N × N` unitary matrices, and a
set `A` of sites. In the trace norm of the blocks for the cut along `A`
(`LGT.ProductVacuum.IsCutBounded`), whatever the numbers of the states of the links and vertices:

* a Wilson loop of four different links has norm at most `4 N²`
  (`LGT.YangMills.MatterSites.isCutBounded_wilsonLoop`);
* the hopping term `ψ†_x U_e ψ_y`, **with its Jordan–Wigner strings**, has norm at most `4 N²`
  (`LGT.YangMills.MatterSites.isCutBounded_fermionHopping`). It is a sum of `N²` products of
  contractions, and a string is a product of signs of single vertices, so that every product
  factorizes along the cut.

The factor `4 = 2^{4/2}` is that of the blocks.
-/

open ManyBody Matrix LGT.ProductVacuum LGT.LocalCutoff
open scoped InnerProductSpace TensorProduct lp

noncomputable section

namespace LGT

namespace YangMills

namespace MatterSites

open RepFunctions GaugeSystem

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {κ m : Type*} [DecidableEq κ] [DecidableEq m] {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm]
  {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
  {b : Module.Basis κ ℂ (Space D)} {bm : Module.Basis m ℂ Mm} {Λ : Lattice V E}
  {matter : V → Matter D (Module.End ℂ Mm)} {f : κ → ℕ} {A S : Finset (E ⊕ V)} {o : κ × m}

local notation "𝐁" => configBasisL2 (E ⊕ V) (κ × m)

/-! ### Operators of the sites -/

section Sites

omit [DecidableEq κ] [DecidableEq m] [Fintype V] [Fintype E] in
theorem _root_.ManyBody.HasDefect.isL2Bounded_linkAlg {X X' : Module.End ℂ (Space D)}
    (h : HasDefect b X X') (e : E) : IsL2Bounded 𝐁 (linkAlg V b bm e X) 1 :=
  (h.map (b' := 𝐁) (linkAlg V b bm e) (isAdjoint_linkAlg e)).isL2Bounded

omit [DecidableEq κ] [DecidableEq m] [Fintype V] [Fintype E] in
theorem _root_.ManyBody.HasDefect.isL2Bounded_matterAlg {X X' : Module.End ℂ Mm}
    (h : HasDefect bm X X') (v : V) : IsL2Bounded 𝐁 (matterAlg E b bm v X) 1 :=
  (h.map (b' := 𝐁) (matterAlg E b bm v) (isAdjoint_matterAlg v)).isL2Bounded

omit [DecidableEq κ] [DecidableEq m] in
theorem isCutContraction_linkAlg {X X' : Module.End ℂ (Space D)} (h : HasDefect b X X') {e : E}
    (he : .inl e ∈ S) : IsCutContraction A S (linkAlg V b bm e X) :=
  isCutContraction_of_mem (h.isL2Bounded_linkAlg e)
    (extendL2_linkAlg_mem e (h.isL2Bounded_linkAlg e)) fun h ↦ absurd he h

omit [DecidableEq κ] [DecidableEq m] in
theorem isCutContraction_matterAlg {X X' : Module.End ℂ Mm} (h : HasDefect bm X X') {v : V}
    (hv : .inr v ∈ S) : IsCutContraction A S (matterAlg E b bm v X) :=
  isCutContraction_of_mem (h.isL2Bounded_matterAlg v)
    (extendL2_matterAlg_mem v (h.isL2Bounded_matterAlg v)) fun h ↦ absurd hv h

variable {τ : V → Module.End ℂ Mm} {t : V → m → ℂ} (ht : ∀ v μ, τ v (bm μ) = t v μ • bm μ)
  (hτ : ∀ v, τ v * τ v = 1) (hτa : ∀ v, IsAdjoint bm (τ v) (τ v))

include ht hτ hτa

omit [DecidableEq κ] [DecidableEq m] in
/-- **A string is a product of contractions on the two sides of every cut**, and changes no
site. -/
theorem isCutContraction_jwStringOn (s : Finset V) :
    IsCutContraction A S ((siteSystem b bm Λ matter).jwStringOn τ s) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [jwStringOn_empty]
    exact isCutContraction_one
  | insert v s hv ih =>
    rw [Finset.insert_eq, (siteSystem b bm Λ matter).jwStringOn_union _
      (Finset.disjoint_singleton_left.2 hv), jwStringOn_singleton]
    refine IsCutContraction.mul ?_ ih
    have h1 := (HasDefect.of_involution (hτa v) (hτ v)).isL2Bounded_matterAlg (E := E) (b := b) v
    refine isCutContraction_of_mem (x := .inr v) h1 (extendL2_matterAlg_mem v h1)
      fun _ k ↦ ?_
    have h2 : ∀ x : E ⊕ V → κ × m, matterAlg E b bm v (τ v) (𝐁 x) =
        t v (x (.inr v)).2 • 𝐁 x := fun x ↦ by
      have h3 : ∀ a : κ × m, (τ v).lTensor (Space D) (b.tensorProduct bm a) =
          t v a.2 • b.tensorProduct bm a := fun a ↦ by
        rw [Module.Basis.tensorProduct_apply, LinearMap.lTensor_tmul, ht, TensorProduct.tmul_smul]
      have h4 : matterAlg E b bm v (τ v) =
          siteAction (b.tensorProduct bm) (.inr v) ((τ v).lTensor (Space D)) := rfl
      rw [h4, siteAction_basis, h3, map_smul, placeSite_basis, Function.update_eq_self]
    refine ContinuousLinearMap.ext fun ψ ↦ lp.ext (funext fun x ↦ ?_)
    rw [mul_apply_eq_comp, mul_apply_eq_comp]
    refine (extendL2_apply_of_eigen h1 h2 _ x).trans ?_
    rw [siteProjection_apply, siteProjection_apply]
    split_ifs
    · exact (extendL2_apply_of_eigen h1 h2 ψ x).symm
    · exact mul_zero _

end Sites

/-! ### The hopping terms -/

section Hopping

variable {τ : V → Module.End ℂ Mm} {t : V → m → ℂ} (ht : ∀ v μ, τ v (bm μ) = t v μ • bm μ)
  (hτ : ∀ v, τ v * τ v = 1) (hτa : ∀ v, IsAdjoint bm (τ v) (τ v))
  (hU : IsUnitaryLink b f (linkU D) (linkUrev D)) (hM : ∀ v, IsUnitaryMatter bm (matter v))

include ht hτ hτa hU hM

/-- **The hopping term of a link with its strings**, in the order `r` of the vertices, and the one
in the opposite direction. -/
theorem isCutBounded_fermionHopping (r : V ↪ ℕ) (e : E) :
    letI := rankOrder r
    IsCutBounded A o (extendL2 𝐁 ((siteSystem b bm Λ matter).fermionHopping τ
        (.forward e (.nil _)))) (√2 ^ 4 * (Fintype.card n : ℝ) ^ 2) ∧
      IsCutBounded A o (extendL2 𝐁 ((siteSystem b bm Λ matter).fermionHopping τ
        (.backward e (.nil _)))) (√2 ^ 4 * (Fintype.card n : ℝ) ^ 2) := by
  let _ := rankOrder r
  have hcard : (Fintype.card (n × n) : ℝ) = (Fintype.card n : ℝ) ^ 2 := by
    rw [Fintype.card_prod]
    push_cast
    ring
  have key : ∀ {x y : V} (p : Λ.Path x y) {W W' : Matrix n n (Module.End ℂ (Space D))},
      (∀ i j, HasDefect b (W i j) (W' j i)) → .inr x ∈ hopSites Λ e → .inr y ∈ hopSites Λ e →
      ((siteSystem b bm Λ matter).wilsonLine p = fun i j ↦ linkAlg V b bm e (W i j)) →
      IsCutBounded A o (extendL2 𝐁 ((siteSystem b bm Λ matter).fermionHopping τ p))
        (√2 ^ 4 * (Fintype.card n : ℝ) ^ 2) := by
    intro x y p W W' hW hx hy hp
    have h1 : (siteSystem b bm Λ matter).fermionHopping τ p = ∑ q : n × n,
        ((siteSystem b bm Λ matter).jwCreation τ x q.1 * (linkAlg V b bm e (W q.1 q.2) *
          (siteSystem b bm Λ matter).jwAnnihilation τ y q.2)) := by
      rw [Fintype.sum_prod_type]
      simp only [fermionHopping, dotProduct, Matrix.mulVec, Finset.mul_sum, hp]
    rw [h1, ← hcard]
    refine isCutBounded_sum (S := hopSites Λ e) (fun q ↦ ?_) ?_
    · refine IsCutContraction.mul (.mul (isCutContraction_jwStringOn ht hτ hτa _)
        (isCutContraction_matterAlg ((hM x).creation q.1) hx)) (.mul
          (isCutContraction_linkAlg (hW q.1 q.2) ?_)
          (.mul (isCutContraction_jwStringOn ht hτ hτa _)
            (isCutContraction_matterAlg ((hM y).annihilation q.2) hy)))
      simp [hopSites]
    · exact (Finset.card_le_three).trans (by norm_num)
  constructor
  · refine key _ (W := linkU D) (W' := linkUrev D) (.of_unitary hU.isAdjoint hU.inv_mul)
      (by simp [hopSites]) (by simp [hopSites]) ?_
    rw [wilsonLine_forward, wilsonLine_nil, mul_one]
    rfl
  · refine key _ (W := linkUrev D) (W' := linkU D) (.of_unitary hU.symm.isAdjoint hU.symm.inv_mul)
      (by simp [hopSites]) (by simp [hopSites]) ?_
    rw [wilsonLine_backward, wilsonLine_nil, mul_one]
    rfl

end Hopping

/-! ### The Wilson loops -/

section Loop

variable (V b bm) in
/-- The link variable of a step, the inverse one for a step against the direction of the link. -/
def stepAlg (s : E × Bool) (i j : n) : Module.End ℂ ((E ⊕ V → κ × m) →₀ ℂ) :=
  linkAlg V b bm s.1 (if s.2 then linkUrev D i j else linkU D i j)

omit [DecidableEq κ] [DecidableEq m] [Fintype V] [Fintype E] in
/-- A Wilson line is the product of the link variables of its steps. -/
theorem wilsonLine_eq_prod {x y : V} (p : Λ.Path x y) :
    (siteSystem b bm Λ matter).wilsonLine p =
      (p.steps.map fun s ↦ (Matrix.of (stepAlg V b bm s) : Matrix n n _)).prod := by
  induction p with
  | nil v => rfl
  | forward e p ih =>
    rw [wilsonLine_forward, ih, Lattice.Path.steps, List.map_cons, List.prod_cons]
    rfl
  | backward e p ih =>
    rw [wilsonLine_backward, ih, Lattice.Path.steps, List.map_cons, List.prod_cons]
    rfl

variable (hU : IsUnitaryLink b f (linkU D) (linkUrev D))

include hU

omit [DecidableEq κ] [DecidableEq m] [Fintype V] [Fintype E] in
theorem isL2Bounded_stepAlg (s : E × Bool) (i j : n) :
    IsL2Bounded 𝐁 (stepAlg V b bm s i j) 1 := by
  unfold stepAlg
  split_ifs
  · exact (HasDefect.of_unitary hU.symm.isAdjoint hU.symm.inv_mul i j).isL2Bounded_linkAlg s.1
  · exact (HasDefect.of_unitary hU.isAdjoint hU.inv_mul i j).isL2Bounded_linkAlg s.1

omit [DecidableEq κ] [DecidableEq m] [Fintype V] [Fintype E] in
/-- The columns of a link variable are isometries. -/
theorem hasColumnBound_stepAlg (s : E × Bool) :
    HasColumnBound (fun i j ↦ extendL2 𝐁 (stepAlg V b bm s i j)) 1 := by
  refine ⟨zero_le_one, fun j ψ ↦ ?_⟩
  obtain ⟨W, W', hW, hW1, hWs⟩ : ∃ W W' : Matrix n n (Module.End ℂ (Space D)),
      (∀ i j, IsAdjoint b (W i j) (W' j i)) ∧ W' * W = 1 ∧
        ∀ i j, stepAlg V b bm s i j = linkAlg V b bm s.1 (W i j) := by
    by_cases h : s.2
    · exact ⟨_, _, hU.symm.isAdjoint, hU.symm.inv_mul, fun i j ↦ by rw [stepAlg, ite_eq_left h]⟩
    · exact ⟨_, _, hU.isAdjoint, hU.inv_mul, fun i j ↦ by rw [stepAlg, ite_eq_right h]⟩
  simp only [hWs]
  have hb : ∀ i, IsL2Bounded 𝐁 (linkAlg V b bm s.1 (W i j)) 1 := fun i ↦
    (HasDefect.of_unitary hW hW1 i j).isL2Bounded_linkAlg s.1
  have hadj : ∀ i, IsAdjoint 𝐁 (linkAlg V b bm s.1 (W i j)) (linkAlg V b bm s.1 (W' j i)) :=
    fun i ↦ isAdjoint_linkAlg s.1 (hW i j)
  have hb' : ∀ i, IsL2Bounded 𝐁 (linkAlg V b bm s.1 (W' j i)) 1 := fun i ↦
    (hb i).adjoint zero_le_one (hadj i)
  have h1 : ∑ i, extendL2 𝐁 (linkAlg V b bm s.1 (W' j i)) *
      extendL2 𝐁 (linkAlg V b bm s.1 (W i j)) = 1 := by
    have h2 : ∑ i, linkAlg V b bm s.1 (W' j i) * linkAlg V b bm s.1 (W i j) = 1 := by
      simp only [← map_mul]
      rw [← map_sum, ← Matrix.mul_apply, hW1, Matrix.one_apply_eq, map_one]
    simp only [← extendL2_mul zero_le_one (hb' _) (hb _)]
    rw [← extendL2_sum _ fun i _ ↦ (hb' i).mul zero_le_one (hb i), h2]
    exact extendL2_eq_of_toL2 (T := 1) .one fun _ ↦ rfl
  have h3 := congrArg (fun X : ConfigL2 (E ⊕ V) (κ × m) →L[ℂ] _ ↦ (⟪ψ, X ψ⟫_ℂ).re) h1
  simp only [_root_.sum_apply, inner_sum, Complex.re_sum] at h3
  rw [one_mul, ← inner_self_eq_norm_sq (𝕜 := ℂ)]
  refine le_of_eq (Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_) h3)
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← adjoint_extendL2 zero_le_one (hb i) (hadj i)]
  exact congrArg Complex.re (ContinuousLinearMap.adjoint_inner_right _ _ _).symm

/-- **A Wilson loop of four different links in the trace norm across a cut.** -/
theorem isCutBounded_wilsonLoop [Nonempty n] {x : V} (p : Λ.Path x x) (hp : p.linkList.Nodup)
    (h4 : p.links.card = 4) :
    IsCutBounded A o (extendL2 𝐁 ((siteSystem b bm Λ matter).wilsonLoop p))
      (√2 ^ 4 * (Fintype.card n : ℝ) ^ 2) := by
  have hN1 : (1 : ℝ) ≤ Fintype.card n := by exact_mod_cast Fintype.card_pos (α := n)
  set L := p.links.map (Function.Embedding.inl (β := V)) with hL
  have hcard : L.card ≤ 4 := (Finset.card_map _).trans_le h4.le
  by_cases hs : L ⊆ A ∨ L ⊆ Aᶜ
  · have h1 := isSiteTerm_wilsonLoop (bm := bm) (matter := matter) hU p hp
    refine (isCutBounded_of_mem h1.products.2.mem_region hs hcard
      ((norm_extendL2_le h1.nonneg h1.isL2Bounded).trans
        (le_self_pow₀ hN1 two_ne_zero)))
  push Not at hs
  obtain ⟨e₁, he₁, he₁A⟩ := Finset.not_subset.1 hs.2
  obtain ⟨e₂, he₂, he₂A⟩ := Finset.not_subset.1 hs.1
  have h5 : p.steps.length = 4 := by
    rw [← h4, Lattice.Path.links_eq_toFinset_linkList, List.toFinset_card_of_nodup hp,
      Lattice.Path.linkList, List.length_map]
  obtain ⟨s₀, s₁, s₂, s₃, hst⟩ := List.length_eq_four.1 h5
  let st : Fin 4 → E × Bool := ![s₀, s₁, s₂, s₃]
  have hinj : Function.Injective fun a ↦ (.inl (st a).1 : E ⊕ V) := by
    have h6 := hp
    rw [Lattice.Path.linkList, hst] at h6
    simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil,
      or_false, not_or] at h6
    intro i j hij
    have hij' : (st i).1 = (st j).1 := Sum.inl_injective hij
    fin_cases i <;> fin_cases j <;> simp_all [st]
  have hmem : ∀ e, .inl e ∈ L → ∃ a, (st a).1 = e := fun e he ↦ by
    obtain ⟨e', he', heq⟩ := Finset.mem_map.1 he
    obtain rfl : e' = e := Sum.inl_injective heq
    rw [Lattice.Path.links_eq_toFinset_linkList, List.mem_toFinset, Lattice.Path.linkList,
      hst] at he'
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at he'
    rcases he' with h | h | h | h
    exacts [⟨0, h.symm⟩, ⟨1, h.symm⟩, ⟨2, h.symm⟩, ⟨3, h.symm⟩]
  have hsite : ∀ s ∈ L, ∃ a, (.inl (st a).1 : E ⊕ V) = s := fun s hs ↦ by
    obtain ⟨e, -, rfl⟩ := Finset.mem_map.1 hs
    obtain ⟨a, ha⟩ := hmem e hs
    exact ⟨a, congrArg _ ha⟩
  have hfam : IsCycleFamily (fun a ↦ (.inl (st a).1 : E ⊕ V))
      fun a i j ↦ extendL2 𝐁 (stepAlg V b bm (st a) i j) :=
    ⟨hinj, fun a i j ↦ extendL2_linkAlg_mem (st a).1 (isL2Bounded_stepAlg hU (st a) i j),
      fun a ↦ hasColumnBound_stepAlg hU (st a)⟩
  have hsum : extendL2 𝐁 ((siteSystem b bm Λ matter).wilsonLoop p) =
      ∑ i, ∑ j, ∑ k, ∑ l, extendL2 𝐁 (stepAlg V b bm (st 0) i j) *
        extendL2 𝐁 (stepAlg V b bm (st 1) j k) * extendL2 𝐁 (stepAlg V b bm (st 2) k l) *
          extendL2 𝐁 (stepAlg V b bm (st 3) l i) := by
    have h6 : (siteSystem b bm Λ matter).wilsonLoop p = ∑ i, ∑ j, ∑ k, ∑ l,
        stepAlg V b bm (st 0) i j * stepAlg V b bm (st 1) j k * stepAlg V b bm (st 2) k l *
          stepAlg V b bm (st 3) l i := by
      rw [GaugeSystem.wilsonLoop, wilsonLine_eq_prod, hst]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, Matrix.trace,
        Matrix.diag, Matrix.mul_apply, Finset.mul_sum, mul_assoc, Matrix.of_apply]
      rfl
    have hb := fun a i j ↦ isL2Bounded_stepAlg (V := V) (bm := bm) hU (st a) i j
    have hb2 := fun i j k ↦ (hb 0 i j).mul zero_le_one (hb 1 j k)
    have hb3 := fun i j k l ↦ (hb2 i j k).mul (by norm_num) (hb 2 k l)
    have hb4 := fun i j k l ↦ (hb3 i j k l).mul (by norm_num) (hb 3 l i)
    rw [h6, extendL2_sum _ fun i _ ↦ .sum _ fun j _ ↦ .sum _ fun k _ ↦ .sum _ fun l _ ↦
      hb4 i j k l]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [extendL2_sum _ fun j _ ↦ .sum _ fun k _ ↦ .sum _ fun l _ ↦ hb4 i j k l]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [extendL2_sum _ fun k _ ↦ .sum _ fun l _ ↦ hb4 i j k l]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [extendL2_sum _ fun l _ ↦ hb4 i j k l]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [extendL2_mul (by norm_num) (hb3 i j k l) (hb 3 l i),
      extendL2_mul (by norm_num) (hb2 i j k) (hb 2 k l),
      extendL2_mul zero_le_one (hb 0 i j) (hb 1 j k)]
  rw [hsum]
  refine hfam.isCutBounded ?_ ?_
  · obtain ⟨a, ha⟩ := hsite e₁ he₁
    exact ⟨a, by rw [ha]; simpa using he₁A⟩
  · obtain ⟨a, ha⟩ := hsite e₂ he₂
    exact ⟨a, by rw [ha]; exact he₂A⟩

end Loop

end MatterSites

end YangMills

end LGT

end
