/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.ProductVacuum.ConfigAlgebra
import LGTLean.Reduction.ProductVacuum.ExcitationNorm
import LGTLean.Reduction.ProductVacuum.PolymerGas
import LGTLean.Reduction.ProductVacuum.ShiftBound

/-!
# The overlap of two dressed vacua

Let `ψ_T = e^{a†(T)} |o⟩` be the vacuum of a product system dressed by a function `T` of the
configuration, `T o = 0`. Expanding the exponential,

`ψ_T(z) = Σ_F ∏_{x ∈ F} T x`,

the sum over the sets `F` of configurations whose excitations are disjoint and make up `z`
(`LGT.ProductVacuum.dressed_apply`). So the overlap `Σ_z ψ_{T'}(z) ψ_T(z)` is a sum over pairs of
such sets, a gas of polymers: the polymers are the configurations in two copies, and the sites of a
polymer are its excited sites. If `|T' x| ≤ |T x|` and

`Σ_{x excited at e} 2 |T x| e^{2 a |x|} ≤ a` for every site `e`, `|x|` the number of excited sites,

then

`|⟨ψ_T, ψ_{T'}⟩| ≥ exp(-2 Σ_{x : T' x ≠ T x} |T x| e^{2 a |x|}) ‖ψ_T‖²`

(`LGT.ProductVacuum.exp_neg_mul_le_norm_overlap`): the overlap is small only through the
configurations in which `T` and `T'` differ, and the number of sites does not enter.

This file mentions no gauge theory; it belongs in QICLean.
-/

open ManyBody

noncomputable section

namespace LGT

namespace ProductVacuum

variable {E : Type*} [Fintype E] [DecidableEq E] {X : E → Type*} [∀ e, Fintype (X e)]
  [∀ e, DecidableEq (X e)] {o : Config X}

/-! ### Sets of configurations that make up a configuration -/

variable (o) in
/-- The configurations in `F` have disjoint excitations, and together they make up `z`. -/
def Tiles (F : Finset (Config X)) (z : Config X) : Prop :=
  (∀ x ∈ F, ∀ e, x e = o e ∨ z e = x e) ∧ (∀ x ∈ F, ∀ x' ∈ F, x ≠ x' → Apart o x x') ∧
    ∀ e, z e ≠ o e → ∃ x ∈ F, x e ≠ o e

variable (o) in
/-- The configuration `z` with the sites that are excited in `x` put into the vacuum. -/
def strip (x z : Config X) : Config X := fun e ↦ if x e = o e then z e else o e

omit [Fintype E] [DecidableEq E] [∀ e, Fintype (X e)] [∀ e, DecidableEq (X e)] in
theorem tiles_empty {z : Config X} : Tiles o ∅ z ↔ z = o := by
  refine ⟨fun h ↦ funext fun e ↦ ?_, ?_⟩
  · by_contra h1
    obtain ⟨x, hx, -⟩ := h.2.2 e h1
    exact Finset.notMem_empty x hx
  · rintro rfl
    exact ⟨by simp, by simp, fun e he ↦ (he rfl).elim⟩

omit [DecidableEq E] [∀ e, Fintype (X e)] in
theorem tiles_insert {F : Finset (Config X)} {x : Config X} (hx : x ∉ F) {z : Config X} :
    Tiles o (insert x F) z ↔ (∀ e, x e = o e ∨ z e = x e) ∧ Tiles o F (strip o x z) := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1 x (Finset.mem_insert_self _ _), fun x' hx' e ↦ ?_, fun x' hx' x'' hx'' ↦
      h2 x' (Finset.mem_insert_of_mem hx') x'' (Finset.mem_insert_of_mem hx''), fun e he ↦ ?_⟩
    · have h4 := h1 x' (Finset.mem_insert_of_mem hx') e
      have h5 := h2 x (Finset.mem_insert_self _ _) x' (Finset.mem_insert_of_mem hx')
        (fun h ↦ hx (h ▸ hx')) e
      grind [strip]
    · have h4 : x e = o e := by grind [strip]
      obtain ⟨x', hx', h5⟩ := h3 e (by grind [strip])
      rcases Finset.mem_insert.1 hx' with rfl | h6
      · exact (h5 h4).elim
      · exact ⟨x', h6, h5⟩
  · rintro ⟨h0, h1, h2, h3⟩
    have h4 : ∀ x' ∈ F, Apart o x x' := fun x' hx' e ↦ by
      have := h1 x' hx' e
      grind [strip]
    refine ⟨fun x' hx' e ↦ ?_, fun x' hx' x'' hx'' hne ↦ ?_, fun e he ↦ ?_⟩
    · rcases Finset.mem_insert.1 hx' with rfl | h6
      · exact h0 e
      · have := h1 x' h6 e
        grind [strip]
    · rcases Finset.mem_insert.1 hx' with h5 | h5 <;> rcases Finset.mem_insert.1 hx'' with h6 | h6
      · exact (hne (h5.trans h6.symm)).elim
      · exact h5 ▸ h4 x'' h6
      · exact fun e ↦ h6 ▸ (h4 x' h5 e).symm
      · exact h2 x' h5 x'' h6 hne
    · by_cases h5 : x e = o e
      · obtain ⟨x', hx', h6⟩ := h3 e (by simpa [strip, h5] using he)
        exact ⟨x', Finset.mem_insert_of_mem hx', h6⟩
      · exact ⟨x, Finset.mem_insert_self _ _, h5⟩

omit [Fintype E] [DecidableEq E] [∀ e, Fintype (X e)] [∀ e, DecidableEq (X e)] in
/-- The configuration made up by `F` is unique. -/
theorem Tiles.eq {F : Finset (Config X)} {z z' : Config X} (h : Tiles o F z)
    (h' : Tiles o F z') : z = z' := by
  funext e
  by_cases h1 : z e = o e
  · by_contra h2
    obtain ⟨x, hx, h3⟩ := h'.2.2 e fun h4 ↦ h2 (h1.trans h4.symm)
    have := h.1 x hx e
    grind
  · obtain ⟨x, hx, h3⟩ := h.2.2 e h1
    have := h.1 x hx e
    have := h'.1 x hx e
    grind

/-! ### The expansion of the dressed vacuum -/

theorem create_trivial_apply (x z : Config X) (f : L1 (Config X)) : create (.trivial o) x f z =
    if ∀ e, x e = o e ∨ z e = x e then f (strip o x z) else 0 := by
  rw [apply_eq_sum]
  simp only [create_trivial_ket, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]
  have h1 : ∀ y, (Apart o x y ∧ z = join o x y) ↔
      (∀ e, x e = o e ∨ z e = x e) ∧ y = strip o x z := fun y ↦ by
    constructor
    · rintro ⟨h2, rfl⟩
      refine ⟨fun e ↦ ?_, funext fun e ↦ ?_⟩ <;>
      · have := h2 e
        grind [join, strip]
    · rintro ⟨h2, rfl⟩
      refine ⟨fun e ↦ ?_, funext fun e ↦ ?_⟩ <;>
      · have := h2 e
        grind [join, strip]
  have h2 : ∀ y, f y * (if Apart o x y then ket (join o x y) else (0 : L1 (Config X))) z =
      if (∀ e, x e = o e ∨ z e = x e) ∧ y = strip o x z then f y else 0 := fun y ↦ by
    rw [← if_congr (h1 y) rfl rfl]
    by_cases h3 : Apart o x y
    · rw [ite_eq_left h3, ket_apply, mul_ite, mul_one, mul_zero]
      exact if_congr ⟨fun h ↦ ⟨h3, h⟩, fun h ↦ h.2⟩ rfl rfl
    · rw [ite_eq_right h3, ite_eq_right fun h ↦ h3 h.1, PiLp.zero_apply, mul_zero]
  rw [Finset.sum_congr rfl fun y _ ↦ h2 y]
  by_cases h3 : ∀ e, x e = o e ∨ z e = x e
  · simp [h3]
  · simp [h3]

/-- The creation of the same excitations twice is zero. -/
theorem create_mul_self {x : Config X} (hx : x ≠ o) :
    create (.trivial o) x * create (.trivial o) x = 0 := by
  obtain ⟨e, he⟩ := Function.ne_iff.1 hx
  ext f z
  rw [mul_apply_eq_comp, create_trivial_apply, create_trivial_apply]
  split_ifs with h1 h2
  · have := h2 e
    grind [strip]
  · rfl
  · rfl

open Classical in
private theorem exp_sum_create_apply (T : Config X → ℂ) (s : Finset (Config X)) (hs : o ∉ s)
    (z : Config X) : NormedSpace.exp (∑ x ∈ s, T x • create (.trivial o) x) (ket o) z =
      ∑ F ∈ s.powerset, if Tiles o F z then ∏ x ∈ F, T x else 0 := by
  induction s using Finset.induction_on generalizing z with
  | empty =>
    simp only [Finset.sum_empty, NormedSpace.exp_zero, one_apply_eq_self, Finset.powerset_empty,
      Finset.sum_singleton, tiles_empty, Finset.prod_empty, ket_apply]
  | insert x s hx ih =>
    have hxo : x ≠ o := fun h ↦ hs (h ▸ Finset.mem_insert_self _ _)
    have hso : o ∉ s := fun h ↦ hs (Finset.mem_insert_of_mem h)
    have h1 : Commute (T x • create (.trivial o) x) (∑ y ∈ s, T y • create (.trivial o) y) :=
      Commute.sum_right _ _ _ fun y _ ↦
        ((commute_create (ExchangeFactor.isCentral_trivial x) y).smul_left _).smul_right _
    have h2 : NormedSpace.exp (T x • create (.trivial o) x) = 1 + T x • create (.trivial o) x :=
      exp_eq_one_add_of_mul_self (by rw [smul_mul_smul_comm, create_mul_self hxo, smul_zero])
    rw [Finset.sum_insert hx, exp_add_of_commute h1, h2, add_mul, one_mul, add_apply,
      PiLp.add_apply, ih hso, Finset.sum_powerset_insert hx, mul_apply_eq_comp, smul_apply,
      PiLp.smul_apply, create_trivial_apply, smul_eq_mul]
    congr 1
    split_ifs with h3
    · rw [ih hso, Finset.mul_sum]
      refine Finset.sum_congr rfl fun F hF ↦ ?_
      have h4 : x ∉ F := fun h ↦ hx (Finset.mem_powerset.1 hF h)
      rw [tiles_insert h4, Finset.prod_insert h4, mul_ite, mul_zero]
      simp [h3]
    · rw [mul_zero]
      refine (Finset.sum_eq_zero fun F hF ↦ ite_eq_right fun h ↦ h3 ?_).symm
      exact ((tiles_insert fun h ↦ hx (Finset.mem_powerset.1 hF h)).1 h).1

open Classical in
/-- **The components of the dressed vacuum**: `ψ_T(z)` is the sum of `∏_{x ∈ F} T x` over the sets
`F` of configurations with disjoint excitations that make up `z`. -/
theorem dressed_apply {T : Config X → ℂ} (hT : T o = 0) (z : Config X) :
    NormedSpace.exp (creation (.trivial o) T) (ket o) z =
      ∑ F ∈ (Finset.univ.erase o).powerset, if Tiles o F z then ∏ x ∈ F, T x else 0 := by
  rw [← exp_sum_create_apply T _ (Finset.notMem_erase o _) z, creation,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ o), hT, zero_smul, zero_add]

/-! ### The overlap as a gas of polymers -/

variable (o) in
/-- The polymers of an overlap: the configurations other than the vacuum, in two copies. -/
def overlapPolymers : Finset (Config X ⊕ Config X) :=
  (Finset.univ.erase o).disjSum (Finset.univ.erase o)

variable (o) in
/-- The sites of a polymer: its excited sites. -/
def overlapSites : Config X ⊕ Config X → Finset E := Sum.elim (excited o) (excited o)

variable (o) in
/-- The two parts of `C` make up the same configuration. -/
def IsMatched (C : Finset (Config X ⊕ Config X)) : Prop :=
  ∃ z, Tiles o C.toLeft z ∧ Tiles o C.toRight z

open Classical in
variable (o) in
/-- The contribution of the set `C` of polymers to the overlap. -/
def overlapWeight (T' T : Config X → ℂ) (C : Finset (Config X ⊕ Config X)) : ℂ :=
  if IsMatched o C then ∏ γ ∈ C, Sum.elim T' T γ else 0

/-- **The overlap of two dressed vacua is a sum over sets of polymers.** -/
theorem sum_dressed_mul_dressed {T T' : Config X → ℂ} (hT : T o = 0) (hT' : T' o = 0) :
    ∑ z, NormedSpace.exp (creation (.trivial o) T') (ket o) z *
        NormedSpace.exp (creation (.trivial o) T) (ket o) z =
      polymerSum (overlapSites o) (overlapPolymers o) (overlapWeight o T' T) Finset.univ := by
  classical
  simp only [dressed_apply hT, dressed_apply hT', Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := Finset.univ)]
  rw [← Finset.sum_product', polymerSum]
  refine Finset.sum_nbij' (fun p ↦ p.1.disjSum p.2) (fun C ↦ (C.toLeft, C.toRight))
    (fun p hp ↦ ?_) (fun C hC ↦ ?_) (fun p _ ↦ by simp)
    (fun C _ ↦ Finset.toLeft_disjSum_toRight) fun p _ ↦ ?_
  · obtain ⟨h1, h2⟩ := Finset.mem_product.1 hp
    exact Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.disjSum_mono
      (Finset.mem_powerset.1 h1) (Finset.mem_powerset.1 h2)), Finset.subset_univ _⟩
  · have h1 := Finset.mem_powerset.1 (Finset.mem_filter.1 hC).1
    refine Finset.mem_product.2 ⟨Finset.mem_powerset.2 fun x hx ↦ ?_,
      Finset.mem_powerset.2 fun x hx ↦ ?_⟩
    · exact Finset.inl_mem_disjSum.1 (h1 (Finset.mem_toLeft.1 hx))
    · exact Finset.inr_mem_disjSum.1 (h1 (Finset.mem_toRight.1 hx))
  · have h1 : ∀ z, ((if Tiles o p.1 z then ∏ x ∈ p.1, T' x else 0) *
        if Tiles o p.2 z then ∏ x ∈ p.2, T x else 0) =
        if Tiles o p.1 z ∧ Tiles o p.2 z then (∏ x ∈ p.1, T' x) * ∏ x ∈ p.2, T x else 0 := by
      intro z
      split_ifs <;> simp_all
    rw [overlapWeight, Finset.prod_disjSum, IsMatched, Finset.toLeft_disjSum,
      Finset.toRight_disjSum, Finset.sum_congr rfl fun z _ ↦ h1 z]
    split_ifs with h2
    · obtain ⟨z, hz⟩ := h2
      rw [Finset.sum_eq_single z (fun z' _ hne ↦ ite_eq_right fun h ↦ hne (h.1.eq hz.1))
        fun h ↦ (h (Finset.mem_univ z)).elim, ite_eq_left hz]
      rfl
    · exact Finset.sum_eq_zero fun z _ ↦ ite_eq_right fun h ↦ h2 ⟨z, h⟩

omit [∀ e, Fintype (X e)] in
private theorem Tiles.split {F G : Finset (Config X)} {U : Finset E} {z : Config X}
    (h : Tiles o (F ∪ G) z) (hF : ∀ x ∈ F, ∀ e, x e ≠ o e → e ∈ U)
    (hG : ∀ x ∈ G, ∀ e, x e ≠ o e → e ∉ U) :
    Tiles o F (fun e ↦ if e ∈ U then z e else o e) ∧
      Tiles o G (fun e ↦ if e ∈ U then o e else z e) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨⟨fun x hx e ↦ ?_, fun x hx x' hx' ↦ h2 x (Finset.mem_union_left _ hx) x'
    (Finset.mem_union_left _ hx'), fun e he ↦ ?_⟩, fun x hx e ↦ ?_, fun x hx x' hx' ↦
      h2 x (Finset.mem_union_right _ hx) x' (Finset.mem_union_right _ hx'), fun e he ↦ ?_⟩
  · have := h1 x (Finset.mem_union_left _ hx) e
    have := hF x hx e
    grind
  · by_cases hU : e ∈ U
    · obtain ⟨x, hx, h4⟩ := h3 e (by simpa [hU] using he)
      exact ⟨x, (Finset.mem_union.1 hx).resolve_right fun h5 ↦ hG x h5 e h4 hU, h4⟩
    · simp [hU] at he
  · have := h1 x (Finset.mem_union_right _ hx) e
    have := hG x hx e
    grind
  · by_cases hU : e ∈ U
    · simp [hU] at he
    · obtain ⟨x, hx, h4⟩ := h3 e (by simpa [hU] using he)
      exact ⟨x, (Finset.mem_union.1 hx).resolve_left fun h5 ↦ hU (hF x h5 e h4), h4⟩

omit [∀ e, Fintype (X e)] in
private theorem Tiles.glue {F G : Finset (Config X)} {U : Finset E} {z z' : Config X}
    (h : Tiles o F z) (h' : Tiles o G z') (hF : ∀ x ∈ F, ∀ e, x e ≠ o e → e ∈ U)
    (hG : ∀ x ∈ G, ∀ e, x e ≠ o e → e ∉ U) :
    Tiles o (F ∪ G) (fun e ↦ if e ∈ U then z e else z' e) := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨h1', h2', h3'⟩ := h'
  refine ⟨fun x hx e ↦ ?_, fun x hx x' hx' hne ↦ ?_, fun e he ↦ ?_⟩
  · rcases Finset.mem_union.1 hx with h4 | h4
    · have := h1 x h4 e
      have := hF x h4 e
      grind
    · have := h1' x h4 e
      have := hG x h4 e
      grind
  · rcases Finset.mem_union.1 hx with h4 | h4 <;> rcases Finset.mem_union.1 hx' with h5 | h5
    · exact h2 x h4 x' h5 hne
    · intro e
      have := hF x h4 e
      have := hG x' h5 e
      grind
    · intro e
      have := hF x' h5 e
      have := hG x h4 e
      grind
    · exact h2' x h4 x' h5 hne
  · by_cases hU : e ∈ U
    · obtain ⟨x, hx, h4⟩ := h3 e (by simpa [hU] using he)
      exact ⟨x, Finset.mem_union_left _ hx, h4⟩
    · obtain ⟨x, hx, h4⟩ := h3' e (by simpa [hU] using he)
      exact ⟨x, Finset.mem_union_right _ hx, h4⟩

theorem overlapSites_nonempty {γ : Config X ⊕ Config X} (hγ : γ ∈ overlapPolymers o) :
    (overlapSites o γ).Nonempty := by
  have key : ∀ x ∈ (Finset.univ.erase o : Finset (Config X)), (excited o x).Nonempty :=
    fun x hx ↦ Finset.card_pos.1 (one_le_card_excited o (Finset.ne_of_mem_erase hx))
  rcases γ with x | x
  · exact key x (Finset.inl_mem_disjSum.1 hγ)
  · exact key x (Finset.inr_mem_disjSum.1 hγ)

/-- The contributions are multiplicative for sets of polymers without a common site. -/
theorem overlapWeight_union (T' T : Config X → ℂ) {K C : Finset (Config X ⊕ Config X)}
    (hK : K ⊆ overlapPolymers o)
    (h : Disjoint (K.biUnion (overlapSites o)) (C.biUnion (overlapSites o))) :
    overlapWeight o T' T (K ∪ C) = overlapWeight o T' T K * overlapWeight o T' T C := by
  classical
  set U := K.biUnion (overlapSites o)
  have hdis : Disjoint K C := Finset.disjoint_left.2 fun γ h1 h2 ↦ by
    obtain ⟨e, he⟩ := overlapSites_nonempty (hK h1)
    exact Finset.disjoint_left.1 h (Finset.mem_biUnion.2 ⟨γ, h1, he⟩)
      (Finset.mem_biUnion.2 ⟨γ, h2, he⟩)
  have h1 : ∀ x ∈ K.toLeft, ∀ e, x e ≠ o e → e ∈ U := fun x hx e he ↦
    Finset.mem_biUnion.2 ⟨_, Finset.mem_toLeft.1 hx, (mem_excited o).2 he⟩
  have h2 : ∀ x ∈ K.toRight, ∀ e, x e ≠ o e → e ∈ U := fun x hx e he ↦
    Finset.mem_biUnion.2 ⟨_, Finset.mem_toRight.1 hx, (mem_excited o).2 he⟩
  have h3 : ∀ x ∈ C.toLeft, ∀ e, x e ≠ o e → e ∉ U := fun x hx e he h4 ↦
    Finset.disjoint_left.1 h h4
      (Finset.mem_biUnion.2 ⟨_, Finset.mem_toLeft.1 hx, (mem_excited o).2 he⟩)
  have h4 : ∀ x ∈ C.toRight, ∀ e, x e ≠ o e → e ∉ U := fun x hx e he h4 ↦
    Finset.disjoint_left.1 h h4
      (Finset.mem_biUnion.2 ⟨_, Finset.mem_toRight.1 hx, (mem_excited o).2 he⟩)
  have h5 : IsMatched o (K ∪ C) ↔ IsMatched o K ∧ IsMatched o C := by
    rw [IsMatched, Finset.toLeft_union, Finset.toRight_union]
    constructor
    · rintro ⟨z, h6, h7⟩
      exact ⟨⟨_, (h6.split h1 h3).1, (h7.split h2 h4).1⟩, _, (h6.split h1 h3).2,
        (h7.split h2 h4).2⟩
    · rintro ⟨⟨z, h6, h7⟩, z', h8, h9⟩
      exact ⟨_, h6.glue h8 h1 h3, h7.glue h9 h2 h4⟩
  simp only [overlapWeight, h5, Finset.prod_union hdis]
  split_ifs <;> simp_all

/-- **A lower bound of the overlap of two dressed vacua.** Let `T o = 0`, `|T' x| ≤ |T x|`, and
`Σ_{x excited at e} 2 |T x| e^{2 a |x|} ≤ a` for every site `e`. Then

`exp(-2 Σ_{x : T' x ≠ T x} |T x| e^{2 a |x|}) ‖ψ_T‖² ≤ |⟨ψ_T, ψ_{T'}⟩|`. -/
theorem exp_neg_mul_le_norm_overlap {T T' : Config X → ℂ} (hT : T o = 0)
    (hTT' : ∀ x, ‖T' x‖ ≤ ‖T x‖) {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ e, ∑ x with x e ≠ o e, 2 * (‖T x‖ * Real.exp (2 * a * (excited o x).card)) ≤ a) :
    Real.exp (-(2 * ∑ x with T' x ≠ T x, ‖T x‖ * Real.exp (2 * a * (excited o x).card))) *
        ∑ z, ‖NormedSpace.exp (creation (.trivial o) T) (ket o) z‖ ^ 2 ≤
      ‖∑ z, star (NormedSpace.exp (creation (.trivial o) T) (ket o) z) *
        NormedSpace.exp (creation (.trivial o) T') (ket o) z‖ := by
  classical
  have hT' : T' o = 0 := norm_le_zero_iff.1 ((hTT' o).trans_eq (by rw [hT, norm_zero]))
  have hstar0 : (star T) o = 0 := by rw [Pi.star_apply, hT, star_zero]
  -- the complex conjugate of a dressed vacuum
  have hstar : ∀ z, star (NormedSpace.exp (creation (.trivial o) T) (ket o) z) =
      NormedSpace.exp (creation (.trivial o) (star T)) (ket o) z := fun z ↦ by
    rw [dressed_apply hT, dressed_apply hstar0, star_sum]
    exact Finset.sum_congr rfl fun F _ ↦ by split_ifs <;> simp
  have h0 : ∑ z, ‖NormedSpace.exp (creation (.trivial o) T) (ket o) z‖ ^ 2 =
      ‖∑ z, star (NormedSpace.exp (creation (.trivial o) T) (ket o) z) *
        NormedSpace.exp (creation (.trivial o) T) (ket o) z‖ := by
    have h1 : ∀ w : ℂ, star w * w = ((‖w‖ ^ 2 : ℝ) : ℂ) := fun w ↦ by
      rw [Complex.star_def, Complex.conj_mul']
      push_cast
      rfl
    simp only [h1, ← Complex.ofReal_sum]
    rw [Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  rw [h0]
  simp only [hstar]
  rw [sum_dressed_mul_dressed hT hstar0, sum_dressed_mul_dressed hT' hstar0]
  set v : Config X ⊕ Config X → ℝ := Sum.elim (fun x ↦ ‖T x‖) fun x ↦ ‖T x‖
  have hv : ∀ γ, 0 ≤ v γ := by rintro (x | x) <;> exact norm_nonneg _
  have hbound : ∀ T₁ : Config X → ℂ, (∀ x, ‖T₁ x‖ ≤ ‖T x‖) → ∀ C ⊆ overlapPolymers o,
      ‖overlapWeight o (star T) T₁ C‖ ≤ ∏ γ ∈ C, v γ := fun T₁ hT₁ C _ ↦ by
    rw [overlapWeight]
    split_ifs
    · rw [norm_prod]
      refine Finset.prod_le_prod₀ (fun γ _ ↦ norm_nonneg _) fun γ _ ↦ ?_
      rcases γ with x | x
      · exact (norm_star (T x)).le
      · exact hT₁ x
    · rw [norm_zero]
      exact Finset.prod_nonneg fun γ _ ↦ hv γ
  have hempty : ∀ T₁ : Config X → ℂ, overlapWeight o (star T) T₁ ∅ = 1 := fun T₁ ↦ by
    have h1 : IsMatched o ∅ := ⟨o, tiles_empty.2 rfl, tiles_empty.2 rfl⟩
    rw [overlapWeight, ite_eq_left h1, Finset.prod_empty]
  have key := exp_neg_mul_norm_polymerSum_le (J := overlapSites o) (s := overlapPolymers o)
    (v := v) (a := a) (A := overlapWeight o (star T) T') (A' := overlapWeight o (star T) T)
    (B := (Finset.univ.filter fun x ↦ T' x ≠ T x).map ⟨Sum.inr, Sum.inr_injective⟩)
    (fun γ hγ ↦ overlapSites_nonempty hγ) (fun γ _ ↦ hv γ) ha (fun e ↦ ?_) (hempty T') (hempty T)
    (fun K hK C _ h1 ↦ overlapWeight_union _ _ hK h1) (fun K hK C _ h1 ↦
      overlapWeight_union _ _ hK h1) (hbound T' hTT') (hbound T fun _ ↦ le_rfl)
    (fun γ hγ ↦ ?_) (fun C _ hC ↦ ?_) Finset.univ
  · rw [Finset.sum_map] at key
    exact key
  · refine le_trans ?_ (h e)
    rw [Finset.sum_filter, overlapPolymers, Finset.sum_disjSum, ← Finset.sum_add_distrib,
      Finset.sum_filter]
    refine (Finset.sum_le_sum fun x _ ↦ ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.erase_subset _ _) fun x _ _ ↦ ?_)
    · change ((if e ∈ excited o x then _ else _) + if e ∈ excited o x then _ else _) ≤ _
      simp only [mem_excited]
      split_ifs
      · exact (two_mul _).ge
      · simp
    · split_ifs <;> positivity
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 hγ
    refine Finset.inr_mem_disjSum.2 (Finset.mem_erase.2 ⟨?_, Finset.mem_univ x⟩)
    rintro rfl
    exact (Finset.mem_filter.1 hx).2 (hT'.trans hT.symm)
  · rw [overlapWeight, overlapWeight]
    congr 1
    refine Finset.prod_congr rfl fun γ hγ ↦ ?_
    rcases γ with x | x
    · rfl
    · by_contra h1
      exact Finset.disjoint_left.1 hC hγ (Finset.mem_map.2
        ⟨x, Finset.mem_filter.2 ⟨Finset.mem_univ x, h1⟩, rfl⟩)

end ProductVacuum

end LGT

end
