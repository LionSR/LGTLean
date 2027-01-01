/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.VacuumState
import LGTLean.Realization.ConjugateLink
import LGTLean.Realization.RepresentationCount
import LGTLean.Realization.RepresentationLinkBasis

/-!
# Labels of the electric flux that separate the irreducible representations

The estimates of a sequence of local unitary transformations sum the norms of the blocks of an
operator over the labels of the states after its action. The electric energy of a link is not a
sufficient label: one value can belong to arbitrarily many irreducible representations of the gauge
group, and a link variable changes each of them in its own way. Here the vectors of the link are
labelled by the irreducible representations, up to the exchange of a representation and its dual.

* `LGT.YangMills.exists_finset_reach` — a link variable or its inverse reaches at most `2 N²`
  irreducible representations from a given one, whatever its dimension.
* `LGT.YangMills.exists_conjugate_class` — the exchange of the representation and its dual
  permutes the irreducible representations.
* `LGT.YangMills.exists_isLinkBasis_isFluxLabel` — a link basis with numerical labels
  (`LGT.YangMills.IsFluxLabel`), smaller than the electric energy, that the exchange preserves.

The electric energy `E²` of a link is the sum of the label `u` and of `E² - u`, both zero for the
state without flux and at least `c/4` for the others; the pair of these numbers determines the
label.
-/

open Matrix ManyBody MeasureTheory LGT.CompactGroup

noncomputable section

namespace LGT

namespace YangMills

open RepFunctions

universe w

variable {G : Type w} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : Type*}

/-- **Every orthonormal eigenbasis of the electric energy is a link basis**, for the index of the
constant functions in it. -/
theorem exists_isLinkBasis_of_eigen (μ : Measure G) [IsProbabilityMeasure μ]
    [μ.IsMulLeftInvariant] (hD : Continuous D) (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ)
    {T : ι → lieAlgebra D} (hT : IsColourBasis T) {c : ℝ} (hc : HasLinkGap T c)
    {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ}
    (hin : ∀ f f', haarInner μ hD hU f f' = basisInner b f f')
    (hcas : ∀ k, casimir T (b k) = (ev k : ℂ) • b k) :
    ∃ o, IsLinkBasis μ hD hU T b ev o c := by
  have hev : ∀ f k, b.repr (casimir T f) k = (ev k : ℂ) * b.repr f k := fun f k ↦ by
    have h : (Finsupp.lapply k ∘ₗ b.repr.toLinearMap) ∘ₗ casimir T =
        (ev k : ℂ) • (Finsupp.lapply k ∘ₗ b.repr.toLinearMap) := b.ext fun l ↦ by
      classical
      simp only [LinearMap.comp_apply, hcas, LinearMap.smul_apply, map_smul]
      simp only [LinearEquiv.coe_toLinearMap, b.repr_self, Finsupp.lapply_apply,
        Finsupp.single_apply, smul_eq_mul]
      by_cases hl : l = k
      · rw [hl]
      · simp [Ne.symm hl]
    exact LinearMap.congr_fun h f
  have h1 : (1 : Space D) ≠ 0 := fun h ↦ one_ne_zero (α := ℂ) (congrArg (fun f ↦ f.val 1) h)
  obtain ⟨o, ho⟩ : ∃ o, b.repr 1 o ≠ 0 := by
    by_contra! h
    exact h1 (b.repr.map_eq_zero_iff.1 (Finsupp.ext h))
  have h2 : ∀ k, b.repr 1 k ≠ 0 → ev k = 0 := fun k hk ↦ by
    have h3 := hev 1 k
    have h4 : casimir T (1 : Space D) = 0 := by simpa using casimir_algebraMap T (1 : ℂ)
    have h5 : b.repr (casimir T 1) k = 0 := (congrArg (b.coord k) h4).trans (map_zero (b.coord k))
    rw [h5, eq_comm, mul_eq_zero] at h3
    exact_mod_cast h3.resolve_right hk
  have h3 : ∀ k, ev k < c → ∃ r, b k = algebraMap ℂ (Space D) r := fun k hk ↦
    (hc.le_of_apply_eq _ _ (hcas k)).resolve_right hk.not_ge
  have h4 := h3 o (by rw [h2 o ho]; exact hc.pos)
  refine ⟨o, hin, hcas, h4, h2 o ho, fun k hk ↦ ?_, finite_setOf_casimir_le hD hU hT hcas⟩
  by_contra! h
  obtain ⟨r, hr⟩ := h3 k h
  obtain ⟨s, hs⟩ := h4
  have hs0 : s ≠ 0 := fun h ↦ b.ne_zero o (by rw [hs, h, map_zero])
  have h5 : b k = (r * s⁻¹) • b o := by
    rw [hr, hs, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_smul,
      inv_mul_cancel_right₀ hs0]
  have h6 := congrArg (fun f ↦ b.repr f k) h5
  simp only [map_smul, b.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne hk, smul_zero] at h6
  exact one_ne_zero h6

section Classes

variable (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] (hD : Continuous D)
  (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ) (hinj : Function.Injective D)
  {ιR : Type*} {d : ιR → Type*} [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)]
  (R : IrrepFamily G d)

/-- The electric energy is a number on every irreducible representation. -/
theorem exists_casimir_repBasis {T : ι → lieAlgebra D} (hT : IsColourBasis T) :
    ∃ c : ιR → ℝ, ∀ k, casimir T (repBasis μ hD R hU hinj k) =
      (c k.1 : ℂ) • repBasis μ hD R hU hinj k := by
  choose c hc _ using fun J ↦ existsUnique_casimir_mul_leftAverage μ hD R hU hinj hT J
  refine ⟨c, fun k ↦ ?_⟩
  have h := (exists_val_eq_star_rep μ hD R hU hinj k.1 k.2.1 k.2.2).choose_spec
  have h1 := leftAverage_isotypicCoeff_of_val_eq μ hD R h
  have h2 := LinearMap.congr_fun (hc k.1)
    (exists_val_eq_star_rep μ hD R hU hinj k.1 k.2.1 k.2.2).choose
  rw [mul_apply_eq_comp, h1, LinearMap.smul_apply, h1] at h2
  rw [repBasis_apply, repFun, map_smul, h2, smul_comm]

/-- The matrix elements of a map on the link space between the functions of two irreducible
representations. -/
private theorem repr_repBasis (f : Space D) (k : Σ J, d J × d J) :
    (repBasis μ hD R hU hinj).repr f k =
      (Real.sqrt (Fintype.card (d k.1)) : ℂ) * ∫ g, R.rep k.1 g k.2.1 k.2.2 * f.val g ∂μ := by
  rw [← basisInner_basis_left, ← haarInner_eq_repBasis, haarInner_eq, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun g ↦ ?_)
  simp only [repBasis_apply, repFun_apply, star_mul', RCLike.star_def, Complex.conj_ofReal,
    Complex.conj_conj]
  ring

/-- **A link variable reaches at most `N²` irreducible representations from a given one**, and so
does its inverse. -/
theorem exists_finset_reach (J : ιR) : ∃ S : Finset ιR, S.card ≤ 2 * Fintype.card n ^ 2 ∧
    ∀ (a b : n) (k l : Σ J, d J × d J), l.1 = J →
      ((repBasis μ hD R hU hinj).repr (linkU D a b (repBasis μ hD R hU hinj l)) k ≠ 0 ∨
        (repBasis μ hD R hU hinj).repr (linkUrev D a b (repBasis μ hD R hU hinj l)) k ≠ 0) →
        k.1 ∈ S := by
  classical
  -- the representations reached with a unitary representation `A`
  have key : ∀ A : G →* Matrix n n ℂ, Continuous A → (∀ g, A g ∈ unitaryGroup n ℂ) →
      ∃ S : Finset ιR, S.card ≤ Fintype.card n ^ 2 ∧ ∀ K, (∃ x y a b c e,
        ∫ g, R.rep K g x y * A g a b * star (R.rep J g c e) ∂μ ≠ 0) → K ∈ S := by
    intro A hA hAU
    let P : Set ιR := {K | ∃ x y a b c e,
      ∫ g, R.rep K g x y * A g a b * star (R.rep J g c e) ∂μ ≠ 0}
    have hP : ∀ S : Finset ιR, (S : Set ιR) ⊆ P → S.card ≤ Fintype.card n ^ 2 := fun S hS ↦
      R.card_le_sq μ A hA hAU J S fun K hK ↦ hS hK
    have hfin : P.Finite := by
      by_contra h
      obtain ⟨S, hS, hcard⟩ := Set.Infinite.exists_subset_card_eq h (Fintype.card n ^ 2 + 1)
      have := hP S hS
      omega
    exact ⟨hfin.toFinset, hP _ (by simp), fun K hK ↦ hfin.mem_toFinset.2 hK⟩
  have hdual : ∀ g i j, dualHom D g i j = star (D g i j) := fun g i j ↦
    map_inv_apply_eq_star _ (hU g) i j
  have hdc : Continuous (dualHom D) := continuous_matrix fun i j ↦ by
    simp only [hdual]
    exact (hD.matrix_elem i j).star
  have hdu : ∀ g, dualHom D g ∈ unitaryGroup n ℂ := fun g ↦ by
    rw [dualHom_apply]
    exact transpose_mem_unitaryGroup_iff.2 (hU _)
  obtain ⟨S₁, hS₁, h1⟩ := key D hD hU
  obtain ⟨S₂, hS₂, h2⟩ := key (dualHom D) hdc hdu
  refine ⟨S₁ ∪ S₂, (Finset.card_union_le _ _).trans (by omega), ?_⟩
  rintro a b k ⟨J', c, e⟩ hJ h
  obtain rfl : J' = J := hJ
  rw [Finset.mem_union]
  have h3 : ∀ (A : G → ℂ) (f : Space D), (∀ g, f.val g = A g *
      (repBasis μ hD R hU hinj ⟨J', c, e⟩).val g) → (repBasis μ hD R hU hinj).repr f k ≠ 0 →
      ∫ g, R.rep k.1 g k.2.1 k.2.2 * A g * star (R.rep J' g c e) ∂μ ≠ 0 := by
    intro A f hf h0 h4
    refine h0 ?_
    rw [repr_repBasis]
    have h5 : ∀ g, R.rep k.1 g k.2.1 k.2.2 * f.val g = (Real.sqrt (Fintype.card (d J')) : ℂ) *
        (R.rep k.1 g k.2.1 k.2.2 * A g * star (R.rep J' g c e)) := fun g ↦ by
      rw [hf, repBasis_apply, repFun_apply]
      ring
    simp_rw [h5]
    rw [integral_const_mul, h4, mul_zero, mul_zero]
  rcases h with h | h
  · exact Or.inl (h1 _ ⟨_, _, a, b, _, _, h3 (fun g ↦ D g a b) _ (fun g ↦ rfl) h⟩)
  · exact Or.inr (h2 _ ⟨_, _, b, a, _, _, h3 (fun g ↦ dualHom D g b a) _ (fun g ↦ rfl) h⟩)

/-- **The exchange of the representation and its dual permutes the irreducible representations.** -/
theorem exists_conjugate_class {θ : G →* G} (h : IsDualHom D θ) (hθ : Continuous θ)
    (hs : Function.Surjective θ) : ∃ σ : ιR → ιR, (∀ J, σ (σ J) = J) ∧
      ∀ k l, (repBasis μ hD R hU hinj).repr (dualLink h (repBasis μ hD R hU hinj l)) k ≠ 0 →
        k.1 = σ l.1 := by
  classical
  have hirr : ∀ J, (mulVecRepresentation ((R.rep J).comp θ)).IsIrreducible := fun J ↦ by
    have := R.irreducible J
    have := nonempty_of_isIrreducible _ (R.irreducible J)
    refine isIrreducible_of_forall_commute _ (fun g ↦ R.unitary J _) fun X hX ↦
      FiniteFourier.mem_range_scalar_of_isIrreducible (R.rep J) fun g ↦ ?_
    obtain ⟨g, rfl⟩ := hs g
    exact hX g
  have hcont : ∀ J, Continuous ((R.rep J).comp θ) := fun J ↦ (R.continuous_rep J).comp hθ
  choose σ hσ using fun J ↦ R.exists_equiv _ (hcont J) (hirr J)
  have h1 : ∀ k l, (repBasis μ hD R hU hinj).repr (dualLink h (repBasis μ hD R hU hinj l)) k ≠ 0 →
      k.1 = σ l.1 := by
    rintro k ⟨J, c, e⟩ h0
    by_contra hne
    refine h0 ?_
    have := hirr J
    have := R.irreducible k.1
    have : IsEmpty ((mulVecRepresentation ((R.rep J).comp θ)).Equiv
        (mulVecRepresentation (R.rep k.1))) := ⟨fun φ ↦ by
      obtain ⟨ψ⟩ := hσ J
      exact (R.inequivalent (Ne.symm hne)).false (ψ.symm.trans φ)⟩
    have h2 := integral_mul_star_of_isEmpty_equiv (μ := μ) (hcont J) (R.continuous_rep k.1)
      (fun g ↦ R.unitary J _) k.2.1 k.2.2 c e
    rw [repr_repBasis]
    have h5 : ∀ g, R.rep k.1 g k.2.1 k.2.2 *
        (dualLink h (repBasis μ hD R hU hinj ⟨J, c, e⟩)).val g =
        (Real.sqrt (Fintype.card (d J)) : ℂ) *
        (R.rep k.1 g k.2.1 k.2.2 * star ((R.rep J).comp θ g c e)) := fun g ↦ by
      rw [dualLink_apply, dualLinkHom_apply, repBasis_apply, repFun_apply]
      change _ = _ * (_ * star (R.rep J (θ g) c e))
      ring
    simp_rw [h5]
    rw [integral_const_mul, h2, mul_zero, mul_zero]
  refine ⟨σ, fun J ↦ ?_, h1⟩
  -- the square of the exchange is one
  obtain ⟨a⟩ := nonempty_of_isIrreducible _ (R.irreducible J)
  set b := repBasis μ hD R hU hinj
  let l : Σ J, d J × d J := ⟨J, a, a⟩
  by_contra hne
  have h2 : b.repr (dualLink h (dualLink h (b l))) l = 0 := by
    have h4 : (b.coord l ∘ₗ dualLink h) (dualLink h (b l)) = 0 := by
      rw [← b.linearCombination_repr (dualLink h (b l)), Finsupp.linearCombination_apply,
        Finsupp.sum, map_sum]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [map_smul, smul_eq_mul]
      by_contra h0
      have h3 := h1 l k (right_ne_zero_of_mul h0)
      rw [h1 k l (Finsupp.mem_support_iff.1 hk)] at h3
      exact hne h3.symm
    exact h4
  rw [dualLink_apply, dualLink_apply, dualLinkHom_dualLinkHom, b.repr_self,
    Finsupp.single_eq_same] at h2
  exact one_ne_zero h2

/-- **The translations preserve every irreducible representation.** -/
theorem repr_translate_ne_zero (g : G) (k l : Σ J, d J × d J)
    (hkl : (repBasis μ hD R hU hinj).repr (leftHom D g (repBasis μ hD R hU hinj l)) k ≠ 0 ∨
      (repBasis μ hD R hU hinj).repr (rightHom D g (repBasis μ hD R hU hinj l)) k ≠ 0) :
    k.1 = l.1 := by
  classical
  obtain ⟨J, a, c⟩ := l
  by_contra hne
  have key : ∀ (f : Space D) (z : d J → ℂ) (p : d J → d J × d J),
      f = ∑ e, z e • repBasis μ hD R hU hinj ⟨J, p e⟩ →
        (repBasis μ hD R hU hinj).repr f k = 0 := fun f z p hf ↦ by
    change (repBasis μ hD R hU hinj).coord k f = 0
    rw [hf, map_sum]
    refine Finset.sum_eq_zero fun e _ ↦ ?_
    rw [map_smul, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_of_ne,
      smul_zero]
    exact fun h ↦ hne (by rw [h])
  rcases hkl with h | h
  · refine h (key _ (fun e ↦ star (R.rep J g⁻¹ a e)) (fun e ↦ (e, c)) (ext fun x ↦ ?_))
    rw [sum_smul_apply]
    change (repBasis μ hD R hU hinj ⟨J, a, c⟩).val (g⁻¹ * x) = _
    simp only [repBasis_apply, repFun_apply, map_mul, Matrix.mul_apply, star_sum, star_mul',
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ ↦ by ring
  · refine h (key _ (fun e ↦ star (R.rep J g e c)) (fun e ↦ (a, e)) (ext fun x ↦ ?_))
    rw [sum_smul_apply]
    change (repBasis μ hD R hU hinj ⟨J, a, c⟩).val (x * g) = _
    simp only [repBasis_apply, repFun_apply, map_mul, Matrix.mul_apply, star_sum, star_mul',
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ ↦ by ring

end Classes

/-- A map whose matrix elements connect only states of the same label commutes with the label. -/
theorem commute_constr_of_repr {M κ : Type*} [AddCommGroup M] [Module ℂ M]
    (b : Module.Basis κ ℂ M) {A : Module.End ℂ M} {u : κ → ℝ}
    (hA : ∀ k l, b.repr (A (b l)) k ≠ 0 → u k = u l) :
    Commute A (b.constr ℂ fun k ↦ (u k : ℂ) • b k) := by
  refine b.ext fun l ↦ ?_
  rw [mul_apply_eq_comp, mul_apply_eq_comp, b.constr_basis, map_smul]
  conv_rhs => rw [← b.linearCombination_repr (A (b l)), Finsupp.linearCombination_apply,
    Finsupp.sum, map_sum]
  conv_lhs => rw [← b.linearCombination_repr (A (b l)), Finsupp.linearCombination_apply,
    Finsupp.sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [map_smul, b.constr_basis, smul_comm, hA k l (Finsupp.mem_support_iff.1 hk)]

/-! ### The labels -/

/-- **Labels of the electric flux of a link**: numbers `u k` for the vectors of a link basis, `0`
for the state without flux and between `c/4` and `c/2` for the others, that determine the electric
energy, such that a link variable or its inverse reaches at most `M` labels from a given one. -/
structure IsFluxLabel (b : Module.Basis κ ℂ (Space D)) (ev : κ → ℝ) (o : κ) (c : ℝ) (M : ℕ)
    (u : κ → ℝ) : Prop where
  vacuum : u o = 0
  le : ∀ k ≠ o, c / 4 ≤ u k
  le_half : ∀ k, u k ≤ c / 2
  energy_eq : ∀ k l, u k = u l → ev k = ev l
  reach : ∀ r : ℝ, ∃ S : Finset ℝ, S.card ≤ M ∧ ∀ (a a' : n) (k l : κ), u l = r →
    (b.repr (linkU D a a' (b l)) k ≠ 0 ∨ b.repr (linkUrev D a a' (b l)) k ≠ 0) → u k ∈ S

/-- Numbers that separate the orbits of an involution `σ` of a countable set, `0` at the fixed point
`o` and between `c/4` and `c/2` elsewhere. -/
private theorem exists_label {X : Type*} [Countable X] {c : ℝ} (hc : 0 < c) {σ : X → X}
    (hσσ : ∀ J, σ (σ J) = J) {o : X} (ho : σ o = o) :
    ∃ g : X → ℝ, g o = 0 ∧ (∀ J ≠ o, c / 4 ≤ g J) ∧ (∀ J, g J ≤ c / 2) ∧ (∀ J, g (σ J) = g J) ∧
      ∀ J K, g J = g K → J = K ∨ J = σ K := by
  classical
  obtain ⟨enc, henc⟩ := exists_injective_nat X
  let m : X → ℕ := fun J ↦ min (enc J) (enc (σ J))
  let g : X → ℝ := fun J ↦ if J = o then 0 else c / 4 * (1 + 1 / (1 + m J))
  have hc4 : 0 < c / 4 := by linarith
  have hm : ∀ J, 0 < 1 / (1 + (m J : ℝ)) ∧ 1 / (1 + (m J : ℝ)) ≤ 1 := fun J ↦
    ⟨by positivity, (div_le_one (by positivity)).2 (by linarith [Nat.cast_nonneg (α := ℝ) (m J)])⟩
  have hgpos : ∀ J ≠ o, c / 4 ≤ g J := fun J hJ ↦ by
    simp only [g, ite_eq_right hJ]
    nlinarith [hm J]
  refine ⟨g, by simp [g], hgpos, fun J ↦ ?_, fun J ↦ ?_, fun J K hJK ↦ ?_⟩
  · by_cases hJ : J = o
    · simp only [g, ite_eq_left hJ]
      linarith
    · simp only [g, ite_eq_right hJ]
      nlinarith [hm J]
  · have h1 : σ J = o ↔ J = o := ⟨fun h1 ↦ by rw [← hσσ J, h1, ho], fun h1 ↦ by rw [h1, ho]⟩
    simp only [g, h1, m, hσσ, min_comm]
  · by_cases hJ : J = o
    · by_cases hK : K = o
      · exact Or.inl (hJ.trans hK.symm)
      · have := hgpos K hK
        rw [← hJK] at this
        simp only [g, ite_eq_left hJ] at this
        linarith
    · by_cases hK : K = o
      · have := hgpos J hJ
        rw [hJK] at this
        simp only [g, ite_eq_left hK] at this
        linarith
      · simp only [g, ite_eq_right hJ, ite_eq_right hK] at hJK
        have h1 := add_left_cancel (mul_left_cancel₀ hc4.ne' hJK)
        rw [one_div, one_div, _root_.inv_inj] at h1
        have h2 : m J = m K := by exact_mod_cast add_left_cancel h1
        rcases min_choice (enc J) (enc (σ J)) with h3 | h3 <;>
          rcases min_choice (enc K) (enc (σ K)) with h4 | h4 <;>
          simp only [m, h3, h4] at h2 <;> have h5 := henc h2
        · exact Or.inl h5
        · exact Or.inr h5
        · exact Or.inr (by rw [← h5, hσσ])
        · exact Or.inl (by rw [← hσσ J, h5, hσσ])

/-- **A link basis with labels exists** for every compact matrix group with a faithful
representation, a gap of the electric energy of a link and an endomorphism `θ` that exchanges the
representation and its dual, such as `SU(N)`: a link variable reaches at most `4 N²` labels from a
given one, and the labels do not change under the exchange or the translations. The labels are the
equivalence classes of the irreducible representations modulo the exchange; the electric energy
alone is not enough, because one value can belong to many representations. -/
theorem exists_isLinkBasis_isFluxLabel (μ : Measure G) [IsProbabilityMeasure μ]
    [μ.IsMulLeftInvariant] (hD : Continuous D) (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ)
    (hinj : Function.Injective D) {T : ι → lieAlgebra D} (hT : IsColourBasis T) {c : ℝ}
    (hc : HasLinkGap T c) {θ : G →* G} (h : IsDualHom D θ) (hθ : Continuous θ)
    (hs : Function.Surjective θ) :
    ∃ (κ : Type w) (b : Module.Basis κ ℂ (Space D)) (ev : κ → ℝ) (o : κ) (u : κ → ℝ),
      IsLinkBasis μ hD hU T b ev o c ∧ IsFluxLabel b ev o c (4 * Fintype.card n ^ 2) u ∧
      Commute (dualLink h) (b.constr ℂ fun k ↦ (u k : ℂ) • b k) ∧
      ∀ g, Commute (leftHom D g) (b.constr ℂ fun k ↦ (u k : ℂ) • b k) ∧
        Commute (rightHom D g) (b.constr ℂ fun k ↦ (u k : ℂ) • b k) := by
  classical
  let R := dualFamily G
  let b := repBasis μ hD R hU hinj
  obtain ⟨C, hC⟩ := exists_casimir_repBasis μ hD hU hinj R hT
  obtain ⟨o, hb⟩ := exists_isLinkBasis_of_eigen μ hD hU hT hc (b := b) (ev := fun k ↦ C k.1)
    (haarInner_eq_repBasis μ hD R hU hinj) hC
  obtain ⟨σ, hσσ, hσ⟩ := exists_conjugate_class μ hD hU hinj R h hθ hs
  choose S hScard hS using exists_finset_reach μ hD hU hinj R
  have hne : ∀ J : Dual G, ∃ k : Σ J : Dual G, Fin (Quotient.out J).1 × Fin (Quotient.out J).1,
      k.1 = J := fun J ↦ by
    obtain ⟨a⟩ := nonempty_of_isIrreducible _ (R.irreducible J)
    exact ⟨⟨J, a, a⟩, rfl⟩
  -- a nonzero matrix element of the exchange
  have hex : ∀ l, ∃ k, b.repr (dualLink h (b l)) k ≠ 0 := fun l ↦ by
    by_contra! h0
    have h1 : dualLink h (b l) = 0 := b.repr.map_eq_zero_iff.1 (Finsupp.ext h0)
    have h2 := dualLinkHom_dualLinkHom h (b l)
    rw [← dualLink_apply, ← dualLink_apply, h1, map_zero] at h2
    exact b.ne_zero l h2.symm
  have hCσ : ∀ J, C (σ J) = C J := fun J ↦ by
    obtain ⟨l, rfl⟩ := hne J
    obtain ⟨k, hk⟩ := hex l
    have h1 := LinearMap.congr_fun (commute_dualLink_casimir h hT).eq (b l)
    rw [mul_apply_eq_comp, mul_apply_eq_comp, hC, map_smul] at h1
    have h2 : b.repr (casimir T (dualLink h (b l))) k =
        (C k.1 : ℂ) * b.repr (dualLink h (b l)) k := by
      have h3 : b.coord k ∘ₗ casimir T = (C k.1 : ℂ) • b.coord k := b.ext fun j ↦ by
        rw [LinearMap.comp_apply, hC, map_smul, LinearMap.smul_apply, b.coord_apply, b.repr_self]
        by_cases hj : j = k
        · rw [hj]
        · simp [hj]
      exact LinearMap.congr_fun h3 _
    have h4 := congrArg (fun f ↦ b.repr f k) h1
    simp only [h2, map_smul, Finsupp.smul_apply, smul_eq_mul] at h4
    have h5 := mul_right_cancel₀ hk h4
    rw [← hσ k l hk]
    exact_mod_cast h5.symm
  have ho : σ o.1 = o.1 := by
    obtain ⟨r, hr⟩ := hb.vacuum
    refine (hσ o o ?_).symm
    change b.repr (dualLink h (b o)) o ≠ 0
    have h1 : dualLink h (b o) = b o := by rw [hr, dualLink_apply, AlgHom.commutes]
    rw [h1, b.repr_self, Finsupp.single_eq_same]
    exact one_ne_zero
  -- the irreducible representations are countable
  have hcount : Countable (Dual G) := by
    have h1 : (Set.univ :
        Set (Σ J : Dual G, Fin (Quotient.out J).1 × Fin (Quotient.out J).1)).Countable := by
      refine (Set.countable_iUnion fun m : ℕ ↦ (hb.finite m).countable).mono fun k _ ↦ ?_
      obtain ⟨m, hm⟩ := exists_nat_ge (C k.1)
      exact Set.mem_iUnion.2 ⟨m, hm⟩
    have := Set.countable_univ_iff.1 h1
    exact Function.Surjective.countable (f := Sigma.fst) hne
  obtain ⟨g, hg0, hgpos, hgle, hgσ, hginj⟩ := exists_label hc.pos hσσ ho
  refine ⟨Σ J : Dual G, Fin (Quotient.out J).1 × Fin (Quotient.out J).1, b, fun k ↦ C k.1, o,
    fun k ↦ g k.1, hb, ⟨hg0, fun k hk ↦ hgpos _ fun h1 ↦ ?_, fun k ↦ hgle _,
    fun k l hkl ↦ ?_, fun r ↦ ?_⟩, ?_, fun x ↦ ⟨?_, ?_⟩⟩
  · have h2 := hb.le_ev k hk
    have h3 := hb.ev_vacuum
    simp only [h1] at h2 h3
    rw [h3] at h2
    exact h2.not_gt hc.pos
  · rcases hginj _ _ hkl with h1 | h1
    · simp only [h1]
    · simp only [h1, hCσ]
  · by_cases hr : ∃ J, g J = r
    · obtain ⟨J, rfl⟩ := hr
      refine ⟨(S J ∪ S (σ J)).image g, ?_, fun a a' k l hl hkl ↦ ?_⟩
      · refine Finset.card_image_le.trans ((Finset.card_union_le _ _).trans ?_)
        have := hScard J
        have := hScard (σ J)
        omega
      · refine Finset.mem_image_of_mem g (Finset.mem_union.2 ?_)
        rcases hginj _ _ hl with h1 | h1
        · exact Or.inl (hS J a a' k l h1 hkl)
        · exact Or.inr (hS _ a a' k l h1 hkl)
    · exact ⟨∅, by simp, fun a a' k l hl _ ↦ (hr ⟨_, hl⟩).elim⟩
  · exact commute_constr_of_repr b fun k l hkl ↦ by rw [hσ k l hkl, hgσ]
  · exact commute_constr_of_repr b fun k l hkl ↦ congrArg g
      (repr_translate_ne_zero μ hD hU hinj R x k l (Or.inl hkl))
  · exact commute_constr_of_repr b fun k l hkl ↦ congrArg g
      (repr_translate_ne_zero μ hD hU hinj R x k l (Or.inr hkl))

end YangMills

end LGT

end
