/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.LoopHeights
import LGTLean.Net.FilteredBasis

/-!
# A link basis adapted to the degree in the matrix elements

Let `W` be the span of the constants and of the matrix elements `D(g)_{ij}`, `D(g⁻¹)_{ij}` of a
compact group of `N × N` matrices. The powers `W ^ h` are the functions of degree at most `h` in the
matrix elements. They are invariant under the electric energy and exhaust the functions of a link,
so there is an orthonormal basis of eigenfunctions of `E²` with a *degree* `f k`
(`LGT.YangMills.exists_isLinkBasis_degree`):

* a link variable raises the degree by at most one, the translations do not raise it, and the
  constants have degree zero (`LGT.YangMills.IsLinkDegree`);
* at most `(h + 2 N²)! / (h! (2 N²)!)` functions of the basis have degree at most `h`, so that
  `Σ_k z^{f k} ≤ (1 - z)^{-(2 N² + 1)}`; for `z = 1/(2 N² + 2)` this is at most `e = exp 1`.

These numbers are explicit, unlike those for the height `⌈√(E²/C)⌉` of
`LGTLean/Realization/CasimirCutoff.lean`.
-/

open ManyBody Matrix MeasureTheory
open scoped InnerProductSpace

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

namespace LGT

namespace RepFunctions

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n]

variable (D : G →* Matrix n n ℂ) in
/-- The constant function and the matrix elements of `D(g)` and `D(g⁻¹)`. -/
def generatorFun : Option ((n × n) ⊕ (n × n)) → Space D
  | none => 1
  | some (.inl p) => coeff D p.1 p.2
  | some (.inr p) => coeffInv D p.1 p.2

variable (D : G →* Matrix n n ℂ) in
/-- **The functions of degree at most `h`** in the matrix elements. -/
def degreeFiltration (h : ℕ) : Submodule ℂ (Space D) :=
  Submodule.span ℂ (Set.range (generatorFun D)) ^ h

variable {D : G →* Matrix n n ℂ}

theorem generatorFun_mem (a : Option ((n × n) ⊕ (n × n))) :
    generatorFun D a ∈ Submodule.span ℂ (Set.range (generatorFun D)) :=
  Submodule.subset_span ⟨a, rfl⟩

theorem isCutoff_span_generatorFun :
    IsCutoff (Submodule.span ℂ (Set.range (generatorFun D))) := by
  have h1 : Submodule.span ℂ (Set.range (generatorFun D)) =
      Submodule.span ℂ {(1 : Space D)} ⊔
        (Submodule.span ℂ (Set.range fun p : n × n ↦ coeff D p.1 p.2) ⊔
          Submodule.span ℂ (Set.range fun p : n × n ↦ coeffInv D p.1 p.2)) := by
    rw [← Submodule.span_union, ← Submodule.span_union]
    congr 1
    ext x
    constructor
    · rintro ⟨_ | p | p, rfl⟩
      exacts [Or.inl rfl, Or.inr (Or.inl ⟨p, rfl⟩), Or.inr (Or.inr ⟨p, rfl⟩)]
    · rintro (h | ⟨p, rfl⟩ | ⟨p, rfl⟩)
      exacts [⟨none, h.symm⟩, ⟨some (.inl p), rfl⟩, ⟨some (.inr p), rfl⟩]
  rw [h1]
  exact (isCutoff_span_one D).sup ((isCutoff_span_coeff D).sup (isCutoff_span_coeffInv D))

theorem isCutoff_degreeFiltration (h : ℕ) : IsCutoff (degreeFiltration D h) := by
  induction h with
  | zero =>
    rw [degreeFiltration, pow_zero, Submodule.one_eq_span]
    exact isCutoff_span_one D
  | succ h ih =>
    rw [degreeFiltration, pow_succ]
    exact ih.mul isCutoff_span_generatorFun

/-- Multiplication by a generator raises the degree by at most one. -/
theorem generatorFun_mul_mem (a : Option ((n × n) ⊕ (n × n))) {h : ℕ} {x : Space D}
    (hx : x ∈ degreeFiltration D h) : generatorFun D a * x ∈ degreeFiltration D (h + 1) := by
  rw [degreeFiltration, pow_succ']
  exact Submodule.mul_mem_mul (generatorFun_mem a) hx

theorem monotone_degreeFiltration : Monotone (degreeFiltration D) :=
  monotone_nat_of_le_succ fun h x hx ↦ by
    have h1 := generatorFun_mul_mem none hx
    rwa [generatorFun, one_mul] at h1

theorem exists_mem_degreeFiltration (x : Space D) : ∃ h, x ∈ degreeFiltration D h := by
  have h1 : ∀ a, generatorFun D a ∈ degreeFiltration D 1 := fun a ↦ by
    rw [degreeFiltration, pow_one]
    exact generatorFun_mem a
  induction x using induction with
  | coeff a b => exact ⟨1, h1 (some (.inl (a, b)))⟩
  | coeffInv a b => exact ⟨1, h1 (some (.inr (a, b)))⟩
  | algebraMap r =>
    refine ⟨1, ?_⟩
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ _ (h1 none)
  | add f f' hf hf' =>
    obtain ⟨h, hf⟩ := hf
    obtain ⟨h', hf'⟩ := hf'
    exact ⟨max h h', add_mem (monotone_degreeFiltration (le_max_left _ _) hf)
      (monotone_degreeFiltration (le_max_right _ _) hf')⟩
  | mul f f' hf hf' =>
    obtain ⟨h, hf⟩ := hf
    obtain ⟨h', hf'⟩ := hf'
    refine ⟨h + h', ?_⟩
    rw [degreeFiltration, pow_add]
    exact Submodule.mul_mem_mul hf hf'

theorem finrank_degreeFiltration_le (h : ℕ) : Module.finrank ℂ ↥(degreeFiltration D h) ≤
    (h + 2 * Fintype.card n ^ 2).choose (2 * Fintype.card n ^ 2) := by
  refine finrank_pow_le ?_ _ h
  rw [Fintype.card_option, Fintype.card_sum, Fintype.card_prod]
  ring

end RepFunctions

namespace YangMills

open RepFunctions

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For `z = 1/(m + 2)` the generating series is at most `exp 1`. -/
theorem one_div_pow_le_exp (m : ℕ) :
    1 / (1 - 1 / ((m : ℝ) + 2)) ^ (m + 1) ≤ Real.exp 1 := by
  have h1 : 1 / (1 - 1 / ((m : ℝ) + 2)) = 1 / ((m : ℝ) + 1) + 1 := by
    have h2 : (m : ℝ) + 2 ≠ 0 := by positivity
    have h3 : (m : ℝ) + 1 ≠ 0 := by positivity
    have h4 : 1 - 1 / ((m : ℝ) + 2) = (m + 1) / (m + 2) := by field_simp; ring
    rw [h4]
    field_simp
    ring
  calc _ = (1 / ((m : ℝ) + 1) + 1) ^ (m + 1) := by rw [← h1, _root_.one_div_pow]
    _ ≤ Real.exp (1 / ((m : ℝ) + 1)) ^ (m + 1) := by
        gcongr
        exact Real.add_one_le_exp _
    _ = Real.exp 1 := by
        rw [← Real.exp_natCast_mul]
        congr 1
        push_cast
        field_simp

/-- **A degree of the states of a link**: a link variable raises it by at most one, it vanishes for
the constant function, at most `(h + 2 N²)! / (h! (2 N²)!)` states have degree at most `h`, and the
translations do not raise it. -/
structure IsLinkDegree {κ : Type*} (b : Module.Basis κ ℂ (Space D)) (o : κ) (f : κ → ℕ) :
    Prop where
  /-- A link variable raises the degree by at most one. -/
  unitary : IsUnitaryLink b f (linkU D) (linkUrev D)
  /-- The constant function has degree zero. -/
  vacuum : f o = 0
  /-- The number of the states of bounded degree. -/
  card_le : ∀ (h : ℕ) (t : Finset κ), (∀ k ∈ t, f k ≤ h) →
    t.card ≤ (h + 2 * Fintype.card n ^ 2).choose (2 * Fintype.card n ^ 2)
  /-- The left translations do not raise the degree. -/
  left : ∀ g k j, f k < f j → b.repr (leftHom D g (b k)) j = 0
  /-- The right translations do not raise the degree. -/
  right : ∀ g k j, f k < f j → b.repr (rightHom D g (b k)) j = 0

omit [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] in
/-- The generating series of the numbers of the states is at most `exp 1`. -/
theorem IsLinkDegree.sum_pow_le {κ : Type*} {b : Module.Basis κ ℂ (Space D)} {o : κ} {f : κ → ℕ}
    (h : IsLinkDegree b o f) (t : Finset κ) :
    ∑ k ∈ t, (1 / ((2 * Fintype.card n ^ 2 : ℕ) + 2 : ℝ)) ^ f k ≤ Real.exp 1 := by
  have h3 : (0 : ℝ) ≤ ((2 * Fintype.card n ^ 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  refine (sum_pow_degree_le h.card_le (by positivity) ?_ t).trans (one_div_pow_le_exp _)
  rw [div_lt_one (by positivity)]
  linarith

/-- **A link basis with a degree.** For every compact group of `N × N` matrices with a gap of the
electric energy of a link there is a link basis with a degree. -/
theorem exists_isLinkBasis_degree (μ : Measure G) [IsProbabilityMeasure μ]
    [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] (hD : Continuous D)
    (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ) {T : ι → lieAlgebra D} (hT : IsColourBasis T) {c : ℝ}
    (hc : HasLinkGap T c) :
    ∃ (κ : Type) (b : Module.Basis κ ℂ (Space D)) (ev : κ → ℝ) (o : κ) (f : κ → ℕ),
      IsLinkBasis μ hD hU T b ev o c ∧ IsLinkDegree b o f := by
  classical
  obtain ⟨m, T', hTh, hT'⟩ := exists_isColourBasis hU
  let core := haarCore μ hD hU
  let _ : NormedAddCommGroup (Space D) := core.toNormedAddCommGroup
  let _ : InnerProductSpace ℂ (Space D) := InnerProductSpace.ofCore core.toCore
  have hfin : ∀ h, FiniteDimensional ℂ (degreeFiltration D h) := fun h ↦
    (isCutoff_degreeFiltration h).finite
  obtain ⟨κ, b, ev, f, hbo, hcas, hmem, hrepr⟩ := exists_orthonormal_eigenbasis_filtered
    (T := casimir T') (haarInner_casimir_comm μ hD hU hTh) monotone_degreeFiltration
    (fun h x hx ↦ (isCutoff_degreeFiltration h).casimir_mem T' hx) exists_mem_degreeFiltration
  have hinner : ∀ x y, haarInner μ hD hU x y = basisInner b x y := fun x y ↦ by
    have := eq_basisInner b (B := innerₛₗ ℂ) fun i j ↦ by
      simpa using orthonormal_iff_ite.1 hbo i j
    exact LinearMap.congr_fun (LinearMap.congr_fun this x) y
  rw [casimir_eq_casimir hT hT'] at hcas
  have hev0 : ∀ k, ev k = 0 ↔ ∃ r, b k = algebraMap ℂ (Space D) r := fun k ↦ by
    constructor
    · intro h0
      refine (hc.le_of_apply_eq _ _ (hcas k)).resolve_right fun h2 ↦ ?_
      rw [h0] at h2
      exact h2.not_gt hc.pos
    · rintro ⟨r, hr⟩
      have h2 := hcas k
      rw [hr, casimir_algebraMap, ← hr, eq_comm, smul_eq_zero] at h2
      exact_mod_cast h2.resolve_right (b.ne_zero k)
  have hzero : degreeFiltration D 0 = Submodule.span ℂ {(1 : Space D)} := by
    rw [degreeFiltration, pow_zero, Submodule.one_eq_span]
  -- The constant function of the basis.
  obtain ⟨o, ho⟩ : ∃ o, b.repr 1 o ≠ 0 := by
    by_contra! h0
    have h2 : (1 : Space D) = 0 := b.ext_elem fun k ↦ by
      rw [h0, LinearEquiv.map_zero, Finsupp.zero_apply]
    simpa using congrArg (fun f : Space D ↦ f.val 1) h2
  have hfo : f o = 0 := by
    by_contra h0
    exact ho (hrepr 0 1 (hzero ▸ Submodule.mem_span_singleton_self _) o (Nat.pos_of_ne_zero h0))
  have hoc : ∃ r, b o = algebraMap ℂ (Space D) r := by
    have h1 := hmem o
    rw [hfo, hzero] at h1
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 h1
    exact ⟨r, by rw [Algebra.algebraMap_eq_smul_one, hr]⟩
  have huniq : ∀ k, ev k = 0 → k = o := fun k hk ↦ by
    by_contra hne
    obtain ⟨r, hr⟩ := (hev0 k).1 hk
    obtain ⟨r', hr'⟩ := hoc
    have hr0 : r' ≠ 0 := fun h0 ↦ b.ne_zero o (by rw [hr', h0, map_zero])
    have h1 : b k = (r / r') • b o := by
      rw [hr, hr', Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_smul,
        div_mul_cancel₀ _ hr0]
    have h2 := congrArg (fun x ↦ b.repr x k) h1
    simp [Ne.symm hne] at h2
  have hraise : ∀ a, RaisesBy b f 1 (Algebra.lmul ℂ (Space D) (generatorFun D a)) :=
    fun a k j hj ↦ by
      by_contra hlt
      exact hj (hrepr (f k + 1) _ (generatorFun_mul_mem a (hmem k)) j (not_le.1 hlt))
  refine ⟨κ, b, ev, o, f, ⟨hinner, hcas, hoc, (hev0 o).2 hoc, fun k hk ↦
    (hc.le_of_apply_eq _ _ (hcas k)).resolve_left fun h0 ↦ hk (huniq k ((hev0 k).2 h0)),
      finite_setOf_casimir_le hD hU hT hcas⟩, ?_, hfo, fun h t ht ↦ ?_, fun g k j hkj ↦ ?_,
        fun g k j hkj ↦ ?_⟩
  · exact
      { isAdjoint := fun i j x y ↦ by
          rw [← hinner, ← hinner]
          exact haarInner_linkU μ hD hU i j x y
        mul_inv := linkU_mul_linkUrev D
        inv_mul := linkUrev_mul_linkU D
        raisesBy := fun i j ↦ hraise (some (.inl (i, j)))
        raisesBy_inv := fun i j ↦ hraise (some (.inr (i, j))) }
  · refine le_trans ?_ (finrank_degreeFiltration_le (D := D) h)
    have h2 : LinearIndependent ℂ fun k : t ↦
        (⟨b k, monotone_degreeFiltration (ht k k.property) (hmem k)⟩ : degreeFiltration D h) :=
      LinearIndependent.of_comp (degreeFiltration D h).subtype
        (b.linearIndependent.comp _ Subtype.val_injective)
    simpa using h2.fintype_card_le_finrank
  · exact hrepr (f k) _ ((isCutoff_degreeFiltration _).leftHom_mem g _ (hmem k)) j hkj
  · exact hrepr (f k) _ ((isCutoff_degreeFiltration _).rightHom_mem g _ (hmem k)) j hkj

end YangMills

end LGT

end
