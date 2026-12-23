/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.AdjointPair
import LGTLean.Realization.SpecialUnitaryGap
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Gauge-invariant cutoffs of the link space of a compact group

The link space of a matrix group `D : G → GL_n` is the infinite-dimensional algebra of its
representative functions. A cutoff that respects the gauge symmetry is a finite-dimensional subspace
that is stable under the left and the right translations and under the electric fields
(`LGT.RepFunctions.IsCutoff`), such as the span of the products of at most `m` matrix entries. Every
finite set of representative functions lies in a cutoff
(`LGT.RepFunctions.exists_isCutoff`), so that a state of finitely many links, being a finite
combination of products, is not affected by a sufficiently large one.

For a compact group with a unitary representation the electric energy `E²` is diagonal in an
orthonormal basis of `L²(G)` that is adapted to a given cutoff: finitely many of its vectors span
the cutoff (`LGT.RepFunctions.exists_isAdaptedBasis`). The translations are unitary, so
that they have no matrix elements between the cutoff and the other basis vectors
(`LGT.RepFunctions.IsAdaptedBasis.repr_leftRight_eq_zero`).

Source of the link space and of the translations: arXiv:1409.3085v2, lines 92–110. The cutoffs are
a tool for the removal of the cutoff in `LGTLean/Models/YangMills/MassGap.lean`.

## Main definitions

* `LGT.RepFunctions.IsCutoff` — finite-dimensional invariant subspaces.
* `LGT.RepFunctions.IsAdaptedBasis` — an orthonormal eigenbasis of `E²` adapted to a cutoff.
-/

open Matrix ManyBody MeasureTheory

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LGT

namespace RepFunctions

/-! ### Finite-dimensional invariant subspaces -/

section Cutoff

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}

/-- **A gauge-invariant cutoff of the link space**: a finite-dimensional space of representative
functions that is stable under the translations and under the electric fields. -/
structure IsCutoff (F : Submodule ℂ (Space D)) : Prop where
  finite : FiniteDimensional ℂ F
  leftHom_mem : ∀ g, ∀ f ∈ F, leftHom D g f ∈ F
  rightHom_mem : ∀ g, ∀ f ∈ F, rightHom D g f ∈ F
  leftGen_mem : ∀ X, ∀ f ∈ F, leftGen D X f ∈ F

/-- An operator that maps a spanning set into the span preserves the span. -/
private theorem span_le_comap {s : Set (Space D)} {A : Module.End ℂ (Space D)}
    (h : ∀ f ∈ s, A f ∈ Submodule.span ℂ s) : ∀ f ∈ Submodule.span ℂ s, A f ∈ Submodule.span ℂ s :=
  fun _ hf ↦ (Submodule.span_le.2 h : _ ≤ (Submodule.span ℂ s).comap A) hf

variable (D) in
/-- The matrix entries of `D(g)` span a cutoff. -/
theorem isCutoff_span_coeff :
    IsCutoff (Submodule.span ℂ (Set.range fun p : n × n ↦ coeff D p.1 p.2)) where
  finite := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  leftHom_mem g := span_le_comap <| by
    rintro _ ⟨p, rfl⟩
    rw [leftHom_apply, leftTranslate_coeff]
    exact Submodule.sum_mem _ fun c _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨(c, _), rfl⟩)
  rightHom_mem g := span_le_comap <| by
    rintro _ ⟨p, rfl⟩
    rw [rightHom_apply, rightTranslate_coeff]
    exact Submodule.sum_mem _ fun c _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨(_, c), rfl⟩)
  leftGen_mem X := span_le_comap <| by
    rintro _ ⟨p, rfl⟩
    rw [leftGen_coeff]
    exact Submodule.neg_mem _ (Submodule.sum_mem _ fun c _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨(c, _), rfl⟩))

variable (D) in
/-- The matrix entries of `D(g⁻¹)` span a cutoff. -/
theorem isCutoff_span_coeffInv :
    IsCutoff (Submodule.span ℂ (Set.range fun p : n × n ↦ coeffInv D p.1 p.2)) where
  finite := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  leftHom_mem g := span_le_comap <| by
    rintro _ ⟨p, rfl⟩
    rw [leftHom_apply, leftTranslate_coeffInv]
    exact Submodule.sum_mem _ fun c _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨(_, c), rfl⟩)
  rightHom_mem g := span_le_comap <| by
    rintro _ ⟨p, rfl⟩
    rw [rightHom_apply, rightTranslate_coeffInv]
    exact Submodule.sum_mem _ fun c _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨(c, _), rfl⟩)
  leftGen_mem X := span_le_comap <| by
    rintro _ ⟨p, rfl⟩
    rw [leftGen_coeffInv]
    exact Submodule.sum_mem _ fun c _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨(_, c), rfl⟩)

variable (D) in
/-- The constant functions are a cutoff. -/
theorem isCutoff_span_one : IsCutoff (Submodule.span ℂ {(1 : Space D)}) where
  finite := FiniteDimensional.span_of_finite ℂ (Set.finite_singleton _)
  leftHom_mem g := span_le_comap <| by
    rintro _ rfl
    rw [leftHom_apply, map_one]
    exact Submodule.mem_span_singleton_self _
  rightHom_mem g := span_le_comap <| by
    rintro _ rfl
    rw [rightHom_apply, map_one]
    exact Submodule.mem_span_singleton_self _
  leftGen_mem X := span_le_comap <| by
    rintro _ rfl
    rw [leftGen_one]
    exact Submodule.zero_mem _

namespace IsCutoff

variable {F F' : Submodule ℂ (Space D)}

/-- The sum of two cutoffs is a cutoff. -/
theorem sup (h : IsCutoff F) (h' : IsCutoff F') : IsCutoff (F ⊔ F') := by
  have key : ∀ A : Module.End ℂ (Space D), (∀ f ∈ F, A f ∈ F) → (∀ f ∈ F', A f ∈ F') →
      ∀ f ∈ F ⊔ F', A f ∈ F ⊔ F' := fun A hA hA' f hf ↦ by
    obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.1 hf
    rw [map_add]
    exact Submodule.add_mem_sup (hA x hx) (hA' y hy)
  have := h.finite
  have := h'.finite
  exact ⟨inferInstance, fun g ↦ key _ (h.leftHom_mem g) (h'.leftHom_mem g),
    fun g ↦ key _ (h.rightHom_mem g) (h'.rightHom_mem g),
    fun X ↦ key _ (h.leftGen_mem X) (h'.leftGen_mem X)⟩

/-- The products of the functions of two cutoffs span a cutoff. -/
theorem mul (h : IsCutoff F) (h' : IsCutoff F') : IsCutoff (F * F') := by
  have key : ∀ A : Module.End ℂ (Space D), (∀ x ∈ F, ∀ y ∈ F', A (x * y) ∈ F * F') →
      ∀ f ∈ F * F', A f ∈ F * F' := fun A hA f hf ↦
    Submodule.mul_induction_on hf hA fun x y hx hy ↦ by
      rw [map_add]
      exact add_mem hx hy
  refine ⟨Module.Finite.iff_fg.2 ((Module.Finite.iff_fg.1 h.finite).mul
    (Module.Finite.iff_fg.1 h'.finite)), fun g ↦ key _ fun x hx y hy ↦ ?_,
    fun g ↦ key _ fun x hx y hy ↦ ?_, fun X ↦ key _ fun x hx y hy ↦ ?_⟩
  · rw [leftHom_apply, map_mul]
    exact Submodule.mul_mem_mul (h.leftHom_mem g x hx) (h'.leftHom_mem g y hy)
  · rw [rightHom_apply, map_mul]
    exact Submodule.mul_mem_mul (h.rightHom_mem g x hx) (h'.rightHom_mem g y hy)
  · rw [leftGen_mul, mul_comm y]
    exact add_mem (Submodule.mul_mem_mul hx (h'.leftGen_mem X y hy))
      (Submodule.mul_mem_mul (h.leftGen_mem X x hx) hy)

/-- The electric energy preserves a cutoff. -/
theorem casimir_mem (h : IsCutoff F) {ι : Type*} [Fintype ι] (T : ι → lieAlgebra D) {f : Space D}
    (hf : f ∈ F) : casimir T f ∈ F := by
  rw [casimir_apply]
  exact F.sum_mem fun a _ ↦ h.leftGen_mem _ _ (h.leftGen_mem _ _ hf)

/-- The translations of a link by a gauge transformation preserve a cutoff. -/
theorem leftRight_mem (h : IsCutoff F) (x : G × G) {f : Space D} (hf : f ∈ F) :
    ((gaugeLink D).leftRight x : Module.End ℂ (Space D)) f ∈ F :=
  h.leftHom_mem x.1 _ (h.rightHom_mem x.2 _ hf)

end IsCutoff

/-- Every representative function lies in a cutoff. -/
theorem exists_isCutoff_mem (f : Space D) : ∃ F, IsCutoff F ∧ f ∈ F := by
  induction f using induction with
  | coeff a b => exact ⟨_, isCutoff_span_coeff D, Submodule.subset_span ⟨(a, b), rfl⟩⟩
  | coeffInv a b => exact ⟨_, isCutoff_span_coeffInv D, Submodule.subset_span ⟨(a, b), rfl⟩⟩
  | algebraMap r =>
    refine ⟨_, isCutoff_span_one D, ?_⟩
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  | add f f' hf hf' =>
    obtain ⟨F, hF, hfF⟩ := hf
    obtain ⟨F', hF', hfF'⟩ := hf'
    exact ⟨_, hF.sup hF', Submodule.add_mem_sup hfF hfF'⟩
  | mul f f' hf hf' =>
    obtain ⟨F, hF, hfF⟩ := hf
    obtain ⟨F', hF', hfF'⟩ := hf'
    exact ⟨_, hF.mul hF', Submodule.mul_mem_mul hfF hfF'⟩

/-- **The cutoffs exhaust the link space**: finitely many representative functions lie in a
cutoff that contains the constants. -/
theorem exists_isCutoff {ι : Type*} (s : Finset ι) (f : ι → Space D) :
    ∃ F, IsCutoff F ∧ 1 ∈ F ∧ ∀ i ∈ s, f i ∈ F := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨_, isCutoff_span_one D, Submodule.mem_span_singleton_self _, by simp⟩
  | insert i s _ ih =>
    obtain ⟨F, hF, h1, hs⟩ := ih
    obtain ⟨F', hF', hi⟩ := exists_isCutoff_mem (f i)
    refine ⟨_, hF.sup hF', Submodule.mem_sup_left h1, fun j hj ↦ ?_⟩
    rcases Finset.mem_insert.1 hj with rfl | hj
    · exact Submodule.mem_sup_right hi
    · exact Submodule.mem_sup_left (hs j hj)

end Cutoff

/-! ### Adapted eigenbases -/

section Basis

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] (μ : Measure G) [IsFiniteMeasure μ]

omit [IsFiniteMeasure μ] in
/-- **A left-invariant probability measure on a compact group is right invariant.** -/
theorem isMulRightInvariant_of_compactSpace [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    [μ.IsOpenPosMeasure] : μ.IsMulRightInvariant where
  map_mul_right_eq_self g := by
    have : IsProbabilityMeasure (μ.map (· * g)) :=
      (Measure.isProbabilityMeasure_map_iff (measurable_mul_const g).aemeasurable).2 inferInstance
    have : μ.IsHaarMeasure := {}
    have h := Measure.isMulInvariant_eq_smul_of_compactSpace (μ.map (· * g)) μ
    have hu := congrArg (fun m : Measure G ↦ m Set.univ) h
    simp only [measure_univ, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul, mul_one] at hu
    rw [h, ENNReal.coe_eq_one.1 hu.symm, one_smul]

variable (hD : Continuous D) (hU : ∀ g, D g ∈ unitaryGroup n ℂ)

/-- **The translations of a link are unitary**: `⟨Θ_x f, f'⟩ = ⟨f, Θ_{x⁻¹} f'⟩`. -/
theorem haarInner_leftRight [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] (x : G × G)
    (f f' : Space D) :
    haarInner μ hD hU (((gaugeLink D).leftRight x : Module.End ℂ (Space D)) f) f' =
      haarInner μ hD hU f (((gaugeLink D).leftRight x⁻¹ : Module.End ℂ (Space D)) f') := by
  have h : ∀ f f', haarInner μ hD hU (((gaugeLink D).leftRight x : Module.End ℂ (Space D)) f)
      (((gaugeLink D).leftRight x : Module.End ℂ (Space D)) f') = haarInner μ hD hU f f' :=
    fun f f' ↦ (haarInner_leftHom μ hD hU x.1 (rightHom D x.2 f) (rightHom D x.2 f')).trans
      (haarInner_rightHom μ hD hU x.2 f f')
  rw [← h f, ← Module.End.mul_apply, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one,
    Units.val_one, Module.End.one_apply]

variable {ι : Type*} [Fintype ι] {κ : Type*}

/-- **An orthonormal eigenbasis adapted to a cutoff**: a basis of the representative functions,
orthonormal in `L²(G)`, of eigenfunctions of the electric energy `E²`, of which the finitely many
vectors `b k`, `k ∈ s`, span the subspace `F`. -/
structure IsAdaptedBasis (T : ι → lieAlgebra D) (F : Submodule ℂ (Space D))
    (b : Module.Basis κ ℂ (Space D)) (ev : κ → ℝ) (s : Finset κ) : Prop where
  haarInner_eq : ∀ f f', haarInner μ hD hU f f' = basisInner b f f'
  casimir_eq : ∀ k, casimir T (b k) = (ev k : ℂ) • b k
  span_eq : Submodule.span ℂ (b '' s) = F

/-- **Every cutoff has an adapted eigenbasis of the electric energy.** -/
theorem exists_isAdaptedBasis [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure]
    {T : ι → lieAlgebra D} (hT : ∀ a, (T a).1.IsHermitian)
    (h : ∀ a, ∃ γ, IsOneParameter D (T a).1 γ) {F : Submodule ℂ (Space D)} (hF : IsCutoff F) :
    ∃ (κ : Type) (b : Module.Basis κ ℂ (Space D)) (ev : κ → ℝ) (s : Finset κ),
      IsAdaptedBasis μ hD hU T F b ev s := by
  classical
  let core := haarCore μ hD hU
  let _ : NormedAddCommGroup (Space D) := core.toNormedAddCommGroup
  let _ : InnerProductSpace ℂ (Space D) := InnerProductSpace.ofCore core.toCore
  have := hF.finite
  obtain ⟨κ, b, ev, s, hb, hev, hs⟩ := exists_orthonormal_eigenbasis_adapted (T := casimir T)
    (rank_space_le D) (fun f f' ↦ haarInner_casimir_comm μ hD hU hT h f f') (fun f ↦ by
      obtain ⟨W, hW, hf⟩ := exists_isCutoff_mem f
      exact ⟨W, hW.finite, hf, fun g hg ↦ hW.casimir_mem T hg⟩) F fun g hg ↦ hF.casimir_mem T hg
  refine ⟨κ, b, ev, s, fun f f' ↦ ?_, hev, hs⟩
  have := eq_basisInner b (B := innerₛₗ ℂ) fun i j ↦ by
    simpa using orthonormal_iff_ite.1 hb i j
  exact LinearMap.congr_fun (LinearMap.congr_fun this f) f'

namespace IsAdaptedBasis

variable {μ hD hU} {T : ι → lieAlgebra D} {F : Submodule ℂ (Space D)}
  {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {s : Finset κ}

/-- The functions of the cutoff are the combinations of the vectors `b k`, `k ∈ s`. -/
theorem mem_iff (h : IsAdaptedBasis μ hD hU T F b ev s) {f : Space D} :
    f ∈ F ↔ ∀ k ∉ s, b.repr f k = 0 := by
  rw [← h.span_eq, b.mem_span_image]
  exact ⟨fun h k hk ↦ by_contra fun h0 ↦ hk (h (Finsupp.mem_support_iff.2 h0)),
    fun h k hk ↦ by_contra fun h0 ↦ Finsupp.mem_support_iff.1 hk (h k h0)⟩

theorem basis_mem (h : IsAdaptedBasis μ hD hU T F b ev s) (k : s) : b k ∈ F :=
  h.span_eq ▸ Submodule.subset_span ⟨k, k.2, rfl⟩

/-- A function of the cutoff in the adapted basis. -/
theorem eq_sum (h : IsAdaptedBasis μ hD hU T F b ev s) {f : Space D} (hf : f ∈ F) :
    f = ∑ k : s, b.repr f k • b k := by
  conv_lhs => rw [← b.linearCombination_repr f, Finsupp.linearCombination_apply]
  refine (Finsupp.sum_of_support_subset _ (s := s) (fun k hk ↦ ?_) (fun k a ↦ a • b k)
    fun _ _ ↦ zero_smul ℂ _).trans ?_
  · exact by_contra fun h0 ↦ Finsupp.mem_support_iff.1 hk (h.mem_iff.1 hf k h0)
  · exact (Finset.sum_coe_sort s fun k ↦ b.repr f k • b k).symm

/-- **The translations have no matrix elements from the outside to the inside of a cutoff**,
because they are unitary and preserve the cutoff. -/
theorem repr_leftRight_eq_zero [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant]
    (h : IsAdaptedBasis μ hD hU T F b ev s) (hF : IsCutoff F) (x : G × G) {k : κ} (hk : k ∉ s)
    (j : s) : b.repr (((gaugeLink D).leftRight x : Module.End ℂ (Space D)) (b k)) j = 0 := by
  rw [← basisInner_basis_left, ← h.haarInner_eq, ← star_haarInner, haarInner_leftRight,
    h.haarInner_eq, basisInner_basis_left, h.mem_iff.1 (hF.leftRight_mem _ (h.basis_mem j)) k hk,
    star_zero]

/-- **The vacuum of a link in an adapted basis**: if the constants are the only functions without
electric energy, exactly one vector of the basis, one of the cutoff, has no electric energy. -/
theorem exists_vacuum (h : IsAdaptedBasis μ hD hU T F b ev s) (h1 : (1 : Space D) ∈ F)
    (hev0 : ∀ k, ev k = 0 ↔ ∃ c, b k = algebraMap ℂ (Space D) c) :
    ∃ o : s, ∀ k, ev k = 0 ↔ k = o := by
  obtain ⟨k, hk⟩ : ∃ k, b.repr 1 k ≠ 0 := by
    by_contra! h0
    have h2 : (1 : Space D) = 0 := b.ext_elem fun k ↦ by
      rw [h0, LinearEquiv.map_zero, Finsupp.zero_apply]
    simpa using congrArg (fun f : Space D ↦ f.1 1) h2
  have hks : k ∈ s := by_contra fun h0 ↦ hk (h.mem_iff.1 h1 k h0)
  have hk0 : ev k = 0 := by
    have h2 := repr_apply_of_eigenbasis b h.casimir_eq 1 k
    have h3 : casimir T (1 : Space D) = 0 := by simpa using casimir_algebraMap T (1 : ℂ)
    rw [h3, LinearEquiv.map_zero, Finsupp.zero_apply, eq_comm, mul_eq_zero] at h2
    exact_mod_cast h2.resolve_right hk
  refine ⟨⟨k, hks⟩, fun l ↦ ⟨fun hl ↦ ?_, fun hl ↦ hl ▸ hk0⟩⟩
  obtain ⟨c, hc⟩ := (hev0 k).1 hk0
  obtain ⟨c', hc'⟩ := (hev0 l).1 hl
  have hc0 : c ≠ 0 := fun h0 ↦ b.ne_zero k (by rw [hc, h0, map_zero])
  have h2 : b l = (c' * c⁻¹) • b k := by
    rw [hc, hc', Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_smul,
      inv_mul_cancel_right₀ hc0]
  by_contra hne
  have h3 := congrArg (fun f ↦ b.repr f l) h2
  simp only [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne hne, smul_zero] at h3
  exact one_ne_zero h3

end IsAdaptedBasis

end Basis

/-- **Every cutoff of the link space of `SU(N)` has an adapted eigenbasis of the electric energy**,
with one vector without electric energy, the constant function, and the energies at least
`C_F = (N² - 1)/(2N)` for the others. -/
theorem exists_isAdaptedBasis_specialUnitary {n : Type*} [Fintype n] [DecidableEq n]
    [MeasurableSpace (specialUnitaryGroup n ℂ)] [BorelSpace (specialUnitaryGroup n ℂ)]
    (μ : Measure (specialUnitaryGroup n ℂ)) [IsFiniteMeasure μ] [μ.IsMulLeftInvariant]
    [μ.IsOpenPosMeasure] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : ι → lieAlgebra (specialUnitaryHom n)} (hT : IsColourBasis T)
    {F : Submodule ℂ (Space (specialUnitaryHom n))} (hF : IsCutoff F) :
    ∃ (κ : Type) (b : Module.Basis κ ℂ (Space (specialUnitaryHom n))) (ev : κ → ℝ) (s : Finset κ),
      IsAdaptedBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup T F b ev s ∧
      (∀ k, ev k = 0 ↔ ∃ c, b k = algebraMap ℂ _ c) ∧
      ∀ k, ev k = 0 ∨ fundamentalCasimir n ≤ ev k := by
  obtain ⟨m, T', hTh, hT'⟩ := exists_isColourBasis_specialUnitary (n := n)
  obtain ⟨κ, b, ev, s, h⟩ := exists_isAdaptedBasis μ continuous_specialUnitaryHom
    specialUnitaryHom_mem_unitaryGroup hTh (fun a ↦ exists_isOneParameter_specialUnitary (hTh a)
      ((mem_lieAlgebra_specialUnitary _).1 (T' a).2)) hF
  have hev : ∀ k, casimir T (b k) = (ev k : ℂ) • b k := fun k ↦ by
    rw [← casimir_eq_casimir hT hT', h.casimir_eq]
  exact ⟨κ, b, ev, s, ⟨h.haarInner_eq, hev, h.span_eq⟩, eigenvalue_eigenbasis_specialUnitary hT hev⟩

end RepFunctions

end LGT

end
