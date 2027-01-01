/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.FermionLatticePlanar
import LGTLean.Examples.MatterClustering

/-!
# Exponential clustering with dynamical fermions, without a cutoff

Let `H = ∑_e a_e E_e² + ∑_x M_x + ∑_p (β_p tr W_p + h.c.) + ∑_e (t_e ψ†_x U_e ψ_y + h.c.)` be the
Hamiltonian of a compact matrix group with **canonical fermions** on a finite lattice of any shape
and dimension, written with the Jordan–Wigner strings of an order of the vertices. Let a central
element of the group act on the fermions as their parity
(`LGT.YangMills.MatterSites.IsFermionic`). Let `Ω` be a ground state with a gap `Δ` **on the
gauge-invariant states**. The meson operators of two paths `p`, `p'` between different vertices
satisfy

`|⟨M(p)† M(p')⟩ - ⟨M(p)†⟩ ⟨M(p')⟩| ≤ C (|S(p')| + 1) e^{-κ₀ r}`, `M(p) = ψ†_x U(p) ψ_y`,

if `d = 0` at the links that touch `p` and at its ends, and `d ≥ r` at the sites `S(p')`, the ends
of `p'` and the links that touch it
(`LGT.YangMills.IsLinkBasis.exists_fermionMeson_correlation_le`). `C` and `κ₀ > 0` do not depend on
the order, the size and the shape of the lattice, the masses and the electric couplings.

The strings are not local, and the operators `ψ†_x U(p) ψ_y` do not act on the sites near `p`. On
the gauge-invariant states there is a sign `W`, a function of the gauge field, with
`B = W B' W` for an operator `B'` on the sites near `p`
(`LGT.GaugeSystem.IsParityElement.exists_interlacingSign_mul_fermionHopping_path`). The operators
with this property are `LGT.YangMills.MatterSites.IsDressedLocal`. They contain

* the mesons of open paths (`LGT.YangMills.MatterSites.isDressedLocal_fermionMeson`);
* the Wilson loops (`LGT.YangMills.MatterSites.isDressedLocal_wilsonLoop`);
* the gauge-invariant operators on a set of sites that commute with `W`, such as functions of the
  electric fields and of the matter at a vertex
  (`LGT.YangMills.MatterSites.IsPhysicalOperator.isDressedLocal`),

and sums, products and adjoints of these. The theorem for them is
`LGT.YangMills.IsLinkBasis.exists_clustering_fermions`. It is **not** shown here that every
gauge-invariant operator that is even in the fermions of a region is of this kind.

**The gap is a hypothesis.** It may fail, for example for light fermions. A group without a parity
element, such as `SU(3)`, is not covered.
-/

open ManyBody MeasureTheory LGT.FluxTail LGT.LocalCutoff
open scoped TensorProduct Matrix lp InnerProductSpace

noncomputable section

namespace LGT

namespace YangMills

namespace MatterSites

open RepFunctions GaugeSystem

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {κ m : Type*} {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm] {V E : Type*} [Fintype V]
  [DecidableEq V] [Fintype E] [DecidableEq E]

/-- **A gauge-invariant operator that is local up to the sign of the fermions**: on the physical
states `B = W B' W`, with a gauge-invariant operator `B'` on the sites in `S` of norm at most `N`,
and the sign `W` of the links that absorbs the Jordan–Wigner strings of the order `r`. -/
structure IsDressedLocal (b : Module.Basis κ ℂ (Space D)) (bm : Module.Basis m ℂ Mm)
    (Λ : Lattice V E) (matter : V → Matter D (Module.End ℂ Mm)) (o : κ) (μ₀ : m) (z : G)
    (r : V ↪ ℕ) (S : Finset (E ⊕ V)) (N : ℝ)
    (B : ConfigL2 (E ⊕ V) (κ × m) →L[ℂ] ConfigL2 (E ⊕ V) (κ × m)) : Prop where
  /-- It is gauge invariant. -/
  physical : IsPhysicalOperator b bm Λ matter o μ₀ B
  /-- The local operator. -/
  exists_local : ∃ B' ∈ (configNet (E ⊕ V) (κ × m)).region S,
    IsPhysicalOperator b bm Λ matter o μ₀ B' ∧ ‖B'‖ ≤ N ∧
      ∀ ψ ∈ physicalSubspace b bm Λ matter o μ₀,
        B ψ = orderSignL2 b bm Λ matter z r (B' (orderSignL2 b bm Λ matter z r ψ))

variable {b : Module.Basis κ ℂ (Space D)} {bm : Module.Basis m ℂ Mm} {Λ : Lattice V E}
  {matter : V → Matter D (Module.End ℂ Mm)} {o : κ} {μ₀ : m} {τ : V → Module.End ℂ Mm}
  {z : G} {c : V → ℂ} {s : κ → ℂ} {r : V ↪ ℕ}

/-! ### Sums and products -/

namespace IsPhysicalOperator

variable {B B' : ConfigL2 (E ⊕ V) (κ × m) →L[ℂ] ConfigL2 (E ⊕ V) (κ × m)}

theorem add (h : IsPhysicalOperator b bm Λ matter o μ₀ B)
    (h' : IsPhysicalOperator b bm Λ matter o μ₀ B') :
    IsPhysicalOperator b bm Λ matter o μ₀ (B + B') :=
  ⟨fun g ↦ (h.gauge g).add_right (h'.gauge g), fun s ↦ (h.idle s).add_right (h'.idle s)⟩

theorem mul (h : IsPhysicalOperator b bm Λ matter o μ₀ B)
    (h' : IsPhysicalOperator b bm Λ matter o μ₀ B') :
    IsPhysicalOperator b bm Λ matter o μ₀ (B * B') :=
  ⟨fun g ↦ (h.gauge g).mul_right (h'.gauge g), fun s ↦ (h.idle s).mul_right (h'.idle s)⟩

end IsPhysicalOperator

section Closure

variable (h : IsFermionic bm matter τ z c) (hs : ∀ k, leftHom D z (b k) = s k • b k)
  (hl : ∀ g, IsAdjoint b (leftHom D g) (leftHom D g⁻¹))
  (hr : ∀ g, IsAdjoint b (rightHom D g) (rightHom D g⁻¹)) (hM : ∀ v, IsUnitaryMatter bm (matter v))

include h hs hl

theorem orderSignL2_orderSignL2 (ψ : ConfigL2 (E ⊕ V) (κ × m)) :
    orderSignL2 b bm Λ matter z r (orderSignL2 b bm Λ matter z r ψ) = ψ := by
  let _ := rankOrder r
  exact signL2_signL2 h.mul_self hs hl ψ

theorem inner_orderSignL2 (ψ φ : ConfigL2 (E ⊕ V) (κ × m)) :
    ⟪ψ, orderSignL2 b bm Λ matter z r φ⟫_ℂ = ⟪orderSignL2 b bm Λ matter z r ψ, φ⟫_ℂ := by
  have h1 : ⟪orderSignL2 b bm Λ matter z r (orderSignL2 b bm Λ matter z r ψ),
      orderSignL2 b bm Λ matter z r φ⟫_ℂ = ⟪orderSignL2 b bm Λ matter z r ψ, φ⟫_ℂ := by
    let _ := rankOrder r
    exact signL2_isometry h.mul_self hs hl _ φ
  rwa [orderSignL2_orderSignL2 h hs hl] at h1

/-- **A gauge-invariant operator on the sites in `S` that commutes with the sign**. -/
theorem IsPhysicalOperator.isDressedLocal {S : Finset (E ⊕ V)}
    {B : ConfigL2 (E ⊕ V) (κ × m) →L[ℂ] ConfigL2 (E ⊕ V) (κ × m)}
    (hB : IsPhysicalOperator b bm Λ matter o μ₀ B)
    (hS : B ∈ (configNet (E ⊕ V) (κ × m)).region S)
    (hW : Commute (orderSignL2 b bm Λ matter z r) B) :
    IsDressedLocal b bm Λ matter o μ₀ z r S ‖B‖ B := by
  refine ⟨hB, B, hS, hB, le_rfl, fun ψ _ ↦ ?_⟩
  have h1 := congrArg (fun A : ConfigL2 (E ⊕ V) (κ × m) →L[ℂ] _ ↦
    A (orderSignL2 b bm Λ matter z r ψ)) hW.eq
  simp only [mul_apply_eq_comp] at h1
  rw [h1, orderSignL2_orderSignL2 h hs hl]

variable {S S' : Finset (E ⊕ V)} {N N' : ℝ}
  {B B' : ConfigL2 (E ⊕ V) (κ × m) →L[ℂ] ConfigL2 (E ⊕ V) (κ × m)}

omit h hs hl in
theorem IsDressedLocal.mono (hB : IsDressedLocal b bm Λ matter o μ₀ z r S N B) (hS : S ⊆ S')
    (hN : N ≤ N') : IsDressedLocal b bm Λ matter o μ₀ z r S' N' B := by
  obtain ⟨B₁, h1, h2, h3, h4⟩ := hB.exists_local
  exact ⟨hB.physical, B₁, (configNet _ _).mono hS h1, h2, h3.trans hN, h4⟩

omit h hs hl in
theorem IsDressedLocal.add (hB : IsDressedLocal b bm Λ matter o μ₀ z r S N B)
    (hB' : IsDressedLocal b bm Λ matter o μ₀ z r S N' B') :
    IsDressedLocal b bm Λ matter o μ₀ z r S (N + N') (B + B') := by
  obtain ⟨B₁, h1, h2, h3, h4⟩ := hB.exists_local
  obtain ⟨B₁', h1', h2', h3', h4'⟩ := hB'.exists_local
  refine ⟨hB.physical.add hB'.physical, B₁ + B₁', add_mem h1 h1', h2.add h2',
    (norm_add_le _ _).trans (add_le_add h3 h3'), fun ψ hψ ↦ ?_⟩
  rw [_root_.add_apply, _root_.add_apply, map_add, h4 ψ hψ, h4' ψ hψ]

theorem IsDressedLocal.mul (hB : IsDressedLocal b bm Λ matter o μ₀ z r S N B)
    (hB' : IsDressedLocal b bm Λ matter o μ₀ z r S N' B') :
    IsDressedLocal b bm Λ matter o μ₀ z r S (N * N') (B * B') := by
  obtain ⟨B₁, h1, h2, h3, h4⟩ := hB.exists_local
  obtain ⟨B₁', h1', h2', h3', h4'⟩ := hB'.exists_local
  refine ⟨hB.physical.mul hB'.physical, B₁ * B₁', mul_mem h1 h1', h2.mul h2',
    (norm_mul_le _ _).trans (mul_le_mul h3 h3' (norm_nonneg _) ((norm_nonneg _).trans h3)),
    fun ψ hψ ↦ ?_⟩
  rw [mul_apply_eq_comp, mul_apply_eq_comp, h4 _ (hB'.physical.apply_mem hψ), h4' ψ hψ,
    orderSignL2_orderSignL2 h hs hl]

include hr hM

theorem IsDressedLocal.star (hB : IsDressedLocal b bm Λ matter o μ₀ z r S N B) :
    IsDressedLocal b bm Λ matter o μ₀ z r S N (star B) := by
  obtain ⟨B₁, h1, h2, h3, h4⟩ := hB.exists_local
  refine ⟨hB.physical.star hl hr hM, Star.star B₁, star_mem_configNet_region h1, h2.star hl hr hM,
    by rwa [norm_star], fun ψ hψ ↦ ?_⟩
  have hW {φ} (hφ : φ ∈ physicalSubspace b bm Λ matter o μ₀) :=
    orderSignL2_mem_physicalSubspace h hs hl hr hM r hφ
  -- both sides are physical, and have the same inner products with the physical states
  have h5 := (hB.physical.star hl hr hM).apply_mem hψ
  have h6 := hW ((h2.star hl hr hM).apply_mem (hW hψ))
  refine sub_eq_zero.1 ((inner_self_eq_zero (𝕜 := ℂ)).1 ?_)
  set φ := Star.star B ψ - orderSignL2 b bm Λ matter z r
    (Star.star B₁ (orderSignL2 b bm Λ matter z r ψ)) with hφ
  have h7 : φ ∈ physicalSubspace b bm Λ matter o μ₀ := sub_mem h5 h6
  nth_rw 2 [hφ]
  rw [inner_sub_right, inner_orderSignL2 h hs hl, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
    ContinuousLinearMap.adjoint_inner_right, h4 φ h7, ← inner_orderSignL2 h hs hl, sub_self]

end Closure

/-! ### Mesons and loops -/

variable (b bm Λ matter τ r) in
/-- **The meson operator of fermions** `ψ†_x U(p) ψ_y` of a path `p` from `x` to `y`, with the
Jordan–Wigner strings of the order `r`, as a bounded operator. -/
def fermionMeson {x y : V} (p : Λ.Path x y) :
    ConfigL2 (E ⊕ V) (κ × m) →L[ℂ] ConfigL2 (E ⊕ V) (κ × m) :=
  letI := rankOrder r
  extendL2 (configBasisL2 (E ⊕ V) (κ × m)) ((siteSystem b bm Λ matter).fermionHopping τ p)

/-- The sites of a dressed meson: its ends and the links that touch the path. -/
def dressedMesonSites {x y : V} (p : Λ.Path x y) : Finset (E ⊕ V) :=
  (Λ.touching p.links).disjSum {x, y}

section Local

variable {f : κ → ℕ} (h : IsFermionic bm matter τ z c)
  (hs : ∀ k, leftHom D z (b k) = s k • b k) (hU : IsUnitaryLink b f (linkU D) (linkUrev D))
  (hl : ∀ g, IsAdjoint b (leftHom D g) (leftHom D g⁻¹))
  (hr : ∀ g, IsAdjoint b (rightHom D g) (rightHom D g⁻¹)) (hM : ∀ v, IsUnitaryMatter bm (matter v))

include h hl

omit [Fintype V] [Fintype E] in
private theorem isBoundedLocal_centralParityOn [Finite V] [Finite E] (t : Finset E)
    {S : Finset (E ⊕ V)}
    (ht : ∀ e ∈ t, .inl e ∈ S) :
    IsBoundedLocal S ((siteSystem b bm Λ matter).centralParityOn z t) := by
  have _ := Fintype.ofFinite V
  have _ := Fintype.ofFinite E
  induction t using Finset.induction_on with
  | empty => rw [centralParityOn, involutionProd_empty]; exact .one
  | insert e t he ih =>
    rw [centralParityOn, involutionProd_insert _ he]
    have h1 := hasDefect_parity (b := b) h.mul_self hl
    exact .mul ⟨1, zero_le_one, (h1.map (b' := configBasisL2 (E ⊕ V) (κ × m)) (linkAlg V b bm e)
      fun h ↦ isAdjoint_linkAlg e h).isL2Bounded, (configNet _ _).mem_region_of_subset
        (Finset.singleton_subset_iff.2 (ht e (Finset.mem_insert_self _ _)))
        (isProductSum_linkAlg (V := V) (bm := bm) e h1).2.mem_region⟩
      (ih fun e' he' ↦ ht e' (Finset.mem_insert_of_mem he'))

include hs hU hr hM

/-- **The mesons of fermions are local up to the sign**: on the physical states the operator
`ψ†_x U(p) ψ_y` with its strings is `W B' W`, for an operator `B'` on the ends of the path and the
links that touch it, for every order of the vertices. -/
theorem isDressedLocal_fermionMeson {x y : V} (hxy : x ≠ y) (p : Λ.Path x y) :
    IsDressedLocal b bm Λ matter o μ₀ z r (dressedMesonSites p) (Fintype.card n)
      (fermionMeson b bm Λ matter τ r p) := by
  let _ := rankOrder r
  have h0 : (siteSystem b bm Λ matter).IsParityElement τ z c := h.isParityElement
  obtain ⟨ε, hε, h1⟩ := h0.exists_interlacingSign_mul_fermionHopping_path hxy p
  set Sy := siteSystem b bm Λ matter with hSy
  set W := Sy.interlacingSign z with hWdef
  set P := Sy.centralParityOn z p.dressing with hPdef
  set g₀ : V → G := fun v ↦ if v ∈ p.interval then z else 1 with hg₀
  have hWW : W * W = 1 := h0.interlacingSign_mul_self
  have hεn : ‖ε‖ = 1 := by
    have h3 := congrArg norm hε
    rw [norm_mul, norm_one] at h3
    nlinarith [norm_nonneg ε]
  -- the bounds
  have hWb : IsL2Bounded (configBasisL2 (E ⊕ V) (κ × m)) W 1 :=
    isL2Bounded_interlacingSign h.mul_self hl
  have hPb : IsL2Bounded (configBasisL2 (E ⊕ V) (κ × m)) P 1 :=
    (HasDefect.of_involution (isAdjoint_centralParityOn h.mul_self hl _)
      (centralParityOn_mul_self h.mul_self _)).isL2Bounded
  have hhop := isL2Bounded_hopping (Λ := Λ) hU hM p
  have hn : (0 : ℝ) ≤ Fintype.card n := Nat.cast_nonneg _
  have hXb : IsL2Bounded (configBasisL2 (E ⊕ V) (κ × m)) (ε • (Sy.hopping p * P))
      (Fintype.card n) := by
    have h2 := (hhop.mul hn hPb).smul ε
    rwa [hεn, one_mul, mul_one] at h2
  have hGb := isL2Bounded_gauge (Λ := Λ) (matter := matter) hl hr hM g₀
  have hF : Sy.fermionHopping τ p = W * ((ε • (Sy.hopping p * P)) * ((Sy.gauge g₀).val * W)) := by
    have h2 : W * Sy.fermionHopping τ p * W = (ε • (Sy.hopping p * P)) * (Sy.gauge g₀).val := by
      rw [h1, smul_mul_assoc]
    calc Sy.fermionHopping τ p = (W * W) * Sy.fermionHopping τ p * (W * W) := by
          rw [hWW, one_mul, mul_one]
      _ = W * (W * Sy.fermionHopping τ p * W) * W := by simp only [mul_assoc]
      _ = _ := by rw [h2]; simp only [mul_assoc]
  have hFb := hWb.mul zero_le_one (hXb.mul hn (hGb.mul zero_le_one hWb))
  rw [← hF] at hFb
  -- the signs of the idle factors
  have hidle (t : E ⊕ V) := commute_idleSign (V := V) (E := E) (b := b) (bm := bm) o μ₀ t
  have hihop (t : E ⊕ V) : Commute (idleSign b bm o μ₀ t) (Sy.hopping p) :=
    (Subalgebra.mem_centralizer_iff ℂ).1 (hopping_mem
      (𝔖 := Subalgebra.centralizer ℂ {idleSign b bm o μ₀ t})
      (fun e A ↦ (Subalgebra.mem_centralizer_iff ℂ).2 (by rintro _ rfl; exact ((hidle t).1 e A).eq))
      (fun v A ↦ (Subalgebra.mem_centralizer_iff ℂ).2 (by rintro _ rfl; exact ((hidle t).2 v A).eq))
      p) _ rfl
  have hFphys : IsPhysicalOperator b bm Λ matter o μ₀ (fermionMeson b bm Λ matter τ r p) := by
    refine isPhysicalOperator_extendL2 hl hr hM hFb
      (fun g ↦ Sy.conj_gauge_fermionHopping (fun v ↦ (h.string v).mem_invariants) g p) fun t ↦ ?_
    obtain ⟨ε', -, h8⟩ := Sy.exists_fermionHopping_eq τ h.string hxy p
    rw [h8]
    exact ((hihop t).mul_right (Finset.noncommProd_commute _ _ _ _ fun v _ ↦
      (hidle t).2 v _)).smul_right ε'
  refine ⟨hFphys, extendL2 (configBasisL2 (E ⊕ V) (κ × m)) (ε • (Sy.hopping p * P)), ?_, ?_,
    norm_extendL2_le hn hXb, fun ψ hψ ↦ ?_⟩
  · have h2 : mesonSites p ⊆ dressedMesonSites p := by
      intro t ht
      simp only [mesonSites, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_map, Function.Embedding.inl_apply] at ht
      rcases ht with (rfl | rfl) | ⟨e, he, rfl⟩
      · exact Finset.inr_mem_disjSum.2 (Finset.mem_insert_self _ _)
      · exact Finset.inr_mem_disjSum.2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      · exact Finset.inl_mem_disjSum.2 (Lattice.subset_touching _ he)
    have h3 : IsBoundedLocal (dressedMesonSites p) (Sy.hopping p) :=
      ⟨_, hn, hhop, (configNet _ _).mono h2 (meson_mem hU hM p)⟩
    have h4 : IsBoundedLocal (dressedMesonSites p) P :=
      isBoundedLocal_centralParityOn h hl _ fun e he ↦ Finset.inl_mem_disjSum.2
        (Lattice.mem_touching.2 (p.exists_touches_of_mem_dressing hxy he))
    obtain ⟨-, -, -, h5⟩ := (h3.mul h4).smul ε
    exact h5
  · refine isPhysicalOperator_extendL2 hl hr hM hXb (fun g ↦ ?_) fun t ↦ ?_
    · rw [map_smul, map_mul, conj_gauge_hopping,
        conjAlgEquiv_apply_of_commute (h0.commute_centralParityOn_gauge _ g).symm]
    · exact ((hihop t).mul_right (commute_involutionProd _ fun e _ ↦
        (hidle t).1 e _)).smul_right ε
  · have h2 : fermionMeson b bm Λ matter τ r p = orderSignL2 b bm Λ matter z r *
        (extendL2 (configBasisL2 (E ⊕ V) (κ × m)) (ε • (Sy.hopping p * P)) *
          (gaugeL2 b bm Λ matter g₀ * orderSignL2 b bm Λ matter z r)) := by
      change extendL2 _ (Sy.fermionHopping τ p) = _
      rw [hF, extendL2_mul zero_le_one hWb (hXb.mul hn (hGb.mul zero_le_one hWb)),
        extendL2_mul hn hXb (hGb.mul zero_le_one hWb), extendL2_mul zero_le_one hGb hWb]
      rfl
    rw [h2, mul_apply_eq_comp, mul_apply_eq_comp, mul_apply_eq_comp,
      (orderSignL2_mem_physicalSubspace h hs hl hr hM r hψ).1 g₀]

omit hs in
/-- **The Wilson loops are local up to the sign**: `W tr U(p) W` acts on the links that touch the
loop. -/
theorem isDressedLocal_wilsonLoop (hP : RaisesBy b f 0 (leftHom D z)) {x : V} (p : Λ.Path x x)
    (hp : (p.steps.map Prod.fst).Nodup) :
    IsDressedLocal b bm Λ matter o μ₀ z r ((Λ.touching p.links).map Function.Embedding.inl)
      (Fintype.card n)
      (extendL2 (configBasisL2 (E ⊕ V) (κ × m)) ((siteSystem b bm Λ matter).wilsonLoop p)) := by
  let _ := rankOrder r
  have h0 : (siteSystem b bm Λ matter).IsParityElement τ z c := h.isParityElement
  have h1 := isSiteTerm_dressedLoop (bm := bm) (Λ := Λ) (matter := matter) h hU hl hP p hp
  have h2 := isSiteTerm_wilsonLoop (bm := bm) (Λ := Λ) (matter := matter) hU p hp
  set Sy := siteSystem b bm Λ matter with hSy
  set W := Sy.interlacingSign z with hWdef
  have hWW : W * W = 1 := h0.interlacingSign_mul_self
  have hWb : IsL2Bounded (configBasisL2 (E ⊕ V) (κ × m)) W 1 :=
    isL2Bounded_interlacingSign h.mul_self hl
  have hidle (t : E ⊕ V) := commute_idleSign (V := V) (E := E) (b := b) (bm := bm) o μ₀ t
  have hiloop (t : E ⊕ V) : Commute (idleSign b bm o μ₀ t) (Sy.wilsonLoop p) :=
    (Subalgebra.mem_centralizer_iff ℂ).1 (sum_mem fun i _ ↦ wilsonLine_mem
      (𝔖 := Subalgebra.centralizer ℂ {idleSign b bm o μ₀ t}) (fun e A ↦
        (Subalgebra.mem_centralizer_iff ℂ).2 (by rintro _ rfl; exact ((hidle t).1 e A).eq)) p i i)
      _ rfl
  have hiW (t : E ⊕ V) : Commute (idleSign b bm o μ₀ t) W :=
    commute_pairSign ℂ _ fun _ _ e _ ↦ (hidle t).1 e _
  refine ⟨isPhysicalOperator_extendL2 hl hr hM h2.isL2Bounded
    (fun g ↦ Sy.conj_gauge_wilsonLoop g p) hiloop,
    extendL2 (configBasisL2 (E ⊕ V) (κ × m)) (W * Sy.wilsonLoop p * W),
    h1.products.2.mem_region, ?_, norm_extendL2_le h1.nonneg h1.isL2Bounded, fun ψ _ ↦ ?_⟩
  · refine isPhysicalOperator_extendL2 hl hr hM h1.isL2Bounded (fun g ↦ ?_) fun t ↦
      ((hiW t).mul_right (hiloop t)).mul_right (hiW t)
    rw [map_mul, map_mul, conj_gauge_wilsonLoop,
      conjAlgEquiv_apply_of_commute (h0.commute_interlacingSign_gauge g).symm]
  · have h3 : Sy.wilsonLoop p = W * ((W * Sy.wilsonLoop p * W) * W) := by
      calc _ = (W * W) * Sy.wilsonLoop p * (W * W) := by rw [hWW, one_mul, mul_one]
        _ = _ := by simp only [mul_assoc]
    have h4 := extendL2_mul zero_le_one hWb (h1.isL2Bounded.mul h1.nonneg hWb)
    rw [← h3, extendL2_mul h1.nonneg h1.isL2Bounded hWb] at h4
    rw [h4]
    rfl

end Local

end MatterSites

open RepFunctions MatterSites MatterLattice

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {κ m : Type*} [Finite m] {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm]
  [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] {ι : Type*} [Fintype ι] [DecidableEq ι] {μ : Measure G}
  [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] {hD : Continuous D}
  {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {T : ι → lieAlgebra D} {b : Module.Basis κ ℂ (Space D)}
  {ev : κ → ℝ} {o : κ} {c : ℝ}

/-- **Exponential clustering with canonical fermions, without a cutoff.** Let `b` be an orthonormal
basis of eigenvectors of the electric energy of a link and of the translation by `z`. For all
`Δ > 0`, `β₀` and `q` there are `C` and `κ₀ > 0` such that: on a finite lattice with plaquettes of
four different links, let `|β_p|, |t_e| ≤ β₀`, let the matter be canonical fermions with the parity
element `z`, and let `Ω` be a normalized gauge-invariant ground state of
`H = ∑_e a_e E_e² + ∑_x M_x + ∑_p (β_p tr W_p + h.c.) + ∑_e (t_e ψ†_x U_e ψ_y + h.c.)`, with the
strings of any order `r` of the vertices, with **(hypothesis)** the gap `Δ` on the gauge-invariant
states. Let every term, with the links that touch it, have at most `q` sites, let at most `q` of
these sets contain a given site, and let `d` change by at most one within such a set. For two
gauge-invariant operators `B` and `X` that are local up to the sign, on sites with `d = 0` and on
sites `Z` with `d ≥ ℓ ≥ 1`, of norms `N` and `N'`,
`|⟨Ω, B X Ω⟩ - ⟨Ω, B Ω⟩ ⟨Ω, X Ω⟩| ≤ C (|Z| + 1) N N' e^{-κ₀ ℓ}`. -/
theorem IsLinkBasis.exists_clustering_fermions (hb : IsLinkBasis μ hD hU T b ev o c)
    (hT : IsColourBasis T) (hTh : ∀ c, (T c).val.IsHermitian) (bm : Module.Basis m ℂ Mm) (μ₀ : m)
    {z : G} {s : κ → ℂ} (hs : ∀ k, leftHom D z (b k) = s k • b k) (q : ℕ) {β₀ Δ : ℝ}
    (hβ₀ : 0 ≤ β₀) (hΔ : 0 < Δ) :
    ∃ C κ₀ : ℝ, 0 < C ∧ 0 < κ₀ ∧ ∀ {V E Pq : Type*} [Fintype V] [DecidableEq V] [Fintype E]
      [DecidableEq E] [Fintype Pq] {Λ : Lattice V E} {pl : Pq → Σ x : V, Λ.Path x x}
      {matter : V → Matter D (Module.End ℂ Mm)} {a : E → ℝ} {β : Pq → ℂ} {t : E → ℂ}
      {M : V → m → ℝ} {a₀ a₁ M₁ : ℝ} {τ : V → Module.End ℂ Mm} {cτ : V → ℂ}
      {Ω : ConfigL2 (E ⊕ V) (κ × m)} {E₀ : ℝ},
      MatterLattice.IsSquareLattice Λ pl → IsBoundedLatticeMatter bm matter a β t M a₀ a₁ β₀ M₁ →
      IsFermionic bm matter τ z cτ → (∀ p, (dressedTermSites Λ pl p).card ≤ q) →
      (∀ s, (Finset.univ.filter fun p ↦ s ∈ dressedTermSites Λ pl p).card ≤ q) → ∀ r : V ↪ ℕ,
      IsGappedGroundStateOn (physicalSubspace b bm Λ matter o μ₀) (latticeEnergy ev a M)
        (∑ p, couplingTerm (fermionTerm b bm Λ matter τ r pl)
          (fermionTermAdjoint b bm Λ matter τ r pl) β t p) Ω E₀ Δ →
      ∀ {d : E ⊕ V → ℕ},
      (∀ p, ∀ x ∈ dressedTermSites Λ pl p, ∀ y ∈ dressedTermSites Λ pl p, d x ≤ d y + 1) →
      ∀ {Y Z : Finset (E ⊕ V)}, (∀ y ∈ Y, d y = 0) → ∀ {ℓ : ℕ}, 1 ≤ ℓ → (∀ z ∈ Z, ℓ ≤ d z) →
      ∀ {B X : ConfigL2 (E ⊕ V) (κ × m) →L[ℂ] ConfigL2 (E ⊕ V) (κ × m)} {N N' : ℝ},
        IsDressedLocal b bm Λ matter o μ₀ z r Y N B →
        IsDressedLocal b bm Λ matter o μ₀ z r Z N' X →
        ‖⟪Ω, (B * X) Ω⟫_ℂ - ⟪Ω, B Ω⟫_ℂ * ⟪Ω, X Ω⟫_ℂ‖ ≤
          C * (Z.card + 1) * N * N' * Real.exp (-κ₀ * ℓ) := by
  classical
  have hl (g) := (hb.isAdjoint_translations g).1
  have hr (g) := (hb.isAdjoint_translations g).2
  obtain ⟨C₀, hC₀, hCD⟩ := exists_coeff_mem_casimirCutoff hb.casimir_eq
  have hf := isUnitaryLink_linkU hD hU μ hT hb.haarInner_eq hC₀ hb.casimir_eq hCD
  have hP : RaisesBy b (fun k ↦ casimirHeight C₀ (ev k)) 0 (leftHom D z) :=
    raisesBy_zero_of_eigen hs
  set v : ℝ := 2 * Fintype.card n * β₀ with hv
  have hv0 : 0 ≤ v := by positivity
  obtain ⟨C, κ₀, hC, hκ₀, H⟩ := hb.exists_clustering_of_terms hT hTh bm μ₀ hΔ
    (v := q * (q * v) + 1) (by positivity)
  refine ⟨C, κ₀, hC, hκ₀, ?_⟩
  intro V E Pq _ _ _ _ _ Λ pl matter a β t M a₀ a₁ M₁ τ cτ Ω E₀ hΛ h hF hq hq' r hΩ d hd Y Z hY ℓ
    hℓ hZ B X N N' hB hX
  have hterm := isSiteTerm_dress hF hf hP hl hr h.unitary r hΛ
  set F := couplingTerm (dress b bm Λ matter r z (fermionTerm b bm Λ matter τ r pl))
    (dress b bm Λ matter r z (fermionTermAdjoint b bm Λ matter τ r pl)) β t with hFdef
  have hnorm (p) : ‖F p‖ ≤ v := by
    refine ((hterm p).norm_le _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rcases p with p | e
    exacts [h.plaquette_le p, h.hopping_le e]
  have hΩ' := isGappedGroundStateOn_dress hF hf hP hs hl hr h.unitary r hΛ hΩ
  obtain ⟨B₁, hB₁, hB₂, hB₃, hB₄⟩ := hB.exists_local
  obtain ⟨X₁, hX₁, hX₂, hX₃, hX₄⟩ := hX.exists_local
  have h1 := H (S := dressedTermSites Λ pl) (F := F) h.unitary h.mass_invariant
    (fun p ↦ ((hterm p).hasSiteProducts _).mem_region) (fun p ↦ (hterm p).isSelfAdjoint _)
    (fun p ↦ ⟨fun g ↦ commute_gaugeL2_hermitianTerm hl hr h.unitary (hterm p) _ g
      (conj_gauge_dress hF r g (fun p ↦ (conj_gauge_fermionTerm hF r g p).1) p)
      (conj_gauge_dress hF r g (fun p ↦ (conj_gauge_fermionTerm hF r g p).2) p), fun s ↦
      commute_extendL2_hermitianTerm (hterm p) (isL2Bounded_idleSign o μ₀ s)
        (commute_idleSign_dress hF r hΛ o μ₀ s p).1 (commute_idleSign_dress hF r hΛ o μ₀ s p).2 _⟩)
    (fun p ↦ ?_) hΩ' hd hY hℓ hZ hB₁ hB₂ hX₁
  · have h2 {A A₁ : ConfigL2 (E ⊕ V) (κ × m) →L[ℂ] ConfigL2 (E ⊕ V) (κ × m)}
        (hA : ∀ ψ ∈ physicalSubspace b bm Λ matter o μ₀, A ψ =
          orderSignL2 b bm Λ matter z r (A₁ (orderSignL2 b bm Λ matter z r ψ))) :
        ⟪Ω, A Ω⟫_ℂ = ⟪orderSignL2 b bm Λ matter z r Ω,
          A₁ (orderSignL2 b bm Λ matter z r Ω)⟫_ℂ := by
      rw [hA Ω hΩ.mem, inner_orderSignL2 hF hs hl]
    have h3 : ⟪Ω, (B * X) Ω⟫_ℂ = ⟪orderSignL2 b bm Λ matter z r Ω,
        (B₁ * X₁) (orderSignL2 b bm Λ matter z r Ω)⟫_ℂ := by
      rw [mul_apply_eq_comp, mul_apply_eq_comp, hB₄ _ (hX.physical.apply_mem hΩ.mem),
        hX₄ Ω hΩ.mem, orderSignL2_orderSignL2 hF hs hl, inner_orderSignL2 hF hs hl]
    rw [h3, h2 hB₄, h2 hX₄]
    refine h1.trans ?_
    have hN : 0 ≤ N := (norm_nonneg _).trans hB₃
    gcongr
  · refine (sum_near_le_sum_sites (fun p ↦ norm_nonneg _) p).trans ?_
    have h1 (s : E ⊕ V) : ∑ k with s ∈ dressedTermSites Λ pl k, ‖F k‖ ≤ q * v := by
      refine (Finset.sum_le_card_nsmul _ _ v fun k _ ↦ hnorm k).trans ?_
      rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hq' s) hv0
    refine (Finset.sum_le_card_nsmul _ _ _ fun s _ ↦ h1 s).trans ?_
    rw [nsmul_eq_mul]
    have h2 : ((dressedTermSites Λ pl p).card : ℝ) ≤ q := by exact_mod_cast hq p
    have h3 := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ q * v)
    linarith

/-- **Exponential decay of the meson correlations of fermions** from a gap on the gauge-invariant
states, for every mass and every electric coupling and without a cutoff. In the setting of
`LGT.YangMills.IsLinkBasis.exists_clustering_fermions`, let `p` and `p'` be two paths, each between
two different vertices, with `d = 0` at the ends of `p` and the links that touch `p`, and
`d ≥ ℓ ≥ 1` at the sites `S(p')`, the ends of `p'` and the links that touch `p'`. The mesons
`M(p) = ψ†_x U(p) ψ_y` satisfy
`|⟨M(p)† M(p')⟩ - ⟨M(p)†⟩ ⟨M(p')⟩| ≤ C (|S(p')| + 1) e^{-κ₀ ℓ}`. -/
theorem IsLinkBasis.exists_fermionMeson_correlation_le (hb : IsLinkBasis μ hD hU T b ev o c)
    (hT : IsColourBasis T) (hTh : ∀ c, (T c).val.IsHermitian) (bm : Module.Basis m ℂ Mm) (μ₀ : m)
    {z : G} {s : κ → ℂ} (hs : ∀ k, leftHom D z (b k) = s k • b k) (q : ℕ) {β₀ Δ : ℝ}
    (hβ₀ : 0 ≤ β₀) (hΔ : 0 < Δ) :
    ∃ C κ₀ : ℝ, 0 < C ∧ 0 < κ₀ ∧ ∀ {V E Pq : Type*} [Fintype V] [DecidableEq V] [Fintype E]
      [DecidableEq E] [Fintype Pq] {Λ : Lattice V E} {pl : Pq → Σ x : V, Λ.Path x x}
      {matter : V → Matter D (Module.End ℂ Mm)} {a : E → ℝ} {β : Pq → ℂ} {t : E → ℂ}
      {M : V → m → ℝ} {a₀ a₁ M₁ : ℝ} {τ : V → Module.End ℂ Mm} {cτ : V → ℂ}
      {Ω : ConfigL2 (E ⊕ V) (κ × m)} {E₀ : ℝ},
      MatterLattice.IsSquareLattice Λ pl → IsBoundedLatticeMatter bm matter a β t M a₀ a₁ β₀ M₁ →
      IsFermionic bm matter τ z cτ → (∀ p, (dressedTermSites Λ pl p).card ≤ q) →
      (∀ s, (Finset.univ.filter fun p ↦ s ∈ dressedTermSites Λ pl p).card ≤ q) → ∀ r : V ↪ ℕ,
      IsGappedGroundStateOn (physicalSubspace b bm Λ matter o μ₀) (latticeEnergy ev a M)
        (∑ p, couplingTerm (fermionTerm b bm Λ matter τ r pl)
          (fermionTermAdjoint b bm Λ matter τ r pl) β t p) Ω E₀ Δ →
      ∀ {d : E ⊕ V → ℕ},
      (∀ p, ∀ x ∈ dressedTermSites Λ pl p, ∀ y ∈ dressedTermSites Λ pl p, d x ≤ d y + 1) →
      ∀ {x y x' y' : V}, x ≠ y → x' ≠ y' → ∀ (p : Λ.Path x y) (p' : Λ.Path x' y'),
      (∀ s ∈ dressedMesonSites p, d s = 0) → ∀ {ℓ : ℕ}, 1 ≤ ℓ →
      (∀ s ∈ dressedMesonSites p', ℓ ≤ d s) →
        ‖⟪fermionMeson b bm Λ matter τ r p Ω, fermionMeson b bm Λ matter τ r p' Ω⟫_ℂ -
          ⟪fermionMeson b bm Λ matter τ r p Ω, Ω⟫_ℂ *
            ⟪Ω, fermionMeson b bm Λ matter τ r p' Ω⟫_ℂ‖ ≤
          C * ((dressedMesonSites p').card + 1) * Real.exp (-κ₀ * ℓ) := by
  have hl (g) := (hb.isAdjoint_translations g).1
  have hr (g) := (hb.isAdjoint_translations g).2
  obtain ⟨C₀, hC₀, hCD⟩ := exists_coeff_mem_casimirCutoff hb.casimir_eq
  have hf := isUnitaryLink_linkU hD hU μ hT hb.haarInner_eq hC₀ hb.casimir_eq hCD
  obtain ⟨C, κ₀, hC, hκ₀, H⟩ := hb.exists_clustering_fermions hT hTh bm μ₀ hs q hβ₀ hΔ
  refine ⟨C * (Fintype.card n + 1) ^ 2, κ₀, by positivity, hκ₀, ?_⟩
  intro V E Pq _ _ _ _ _ Λ pl matter a β t M a₀ a₁ M₁ τ cτ Ω E₀ hΛ h hF hq hq' r hΩ d hd x y x' y'
    hxy hxy' p p' hp ℓ hℓ hp'
  have hloc {x y : V} (hxy : x ≠ y) (p : Λ.Path x y) :=
    (isDressedLocal_fermionMeson (o := o) (μ₀ := μ₀) (r := r) hF hs hf hl hr h.unitary hxy p).mono
      subset_rfl (le_add_of_nonneg_right zero_le_one)
  have h1 := H hΛ h hF hq hq' r hΩ hd hp hℓ hp' ((hloc hxy p).star hF hs hl hr h.unitary)
    (hloc hxy' p')
  rw [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right] at h1
  exact h1.trans_eq (by ring)

end YangMills

end LGT

end
