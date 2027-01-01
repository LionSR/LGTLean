/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.PEPS.RectangleMinor

/-!
# The lowest order of the strip in the expansion in minors

For a link `e` of a side of a strip, the change `𝒢(e) → -𝒢(e)` changes the sign of the trace
around the strip and of the steps along `e`. Hence the average of this trace times a principal
minor of the matrix `N` of the two steps vanishes unless the minor has an odd number of directed
links on every link of the two sides
(`LGT.RectangleExpansion.integral_boundary_mul_minor_eq_zero`). In
`a_𝒢(z)² = Σ_k (-z²)^k Σ_{|S| = k} det N_S` the orders below `z^{4l}` do not contribute, and at
the order `z^{4l}` the average is `(4/3)(3/8)^l`
(`LGT.RectangleExpansion.sum_integral_boundary_mul_minor`).

Source of the loop expansion: Zohar, Wahl, Burrello and Cirac, arXiv:1607.08115, lines 1584–1586.
-/

open Finset Matrix ManyBody MeasureTheory

noncomputable section

namespace LGT

namespace RectangleExpansion

open PlaquetteExpansion RectangleTransfer RectangleAverage RectangleMinor FermionicPEPS
  FermionicPEPS.GaugedSU2 SU2Half SU2Irreps SquareTorus

variable {L : ℕ}

/-! ### The trace around the strip -/

/-- The trace around the strip is that of the open boundary closed by the last rung. -/
theorem trace_rectanglePath (a : Bool) (x : ZMod L × ZMod L) (l : ℕ)
    (g : (ZMod L × ZMod L) × Bool → SU2) :
    (doublet ((rectanglePath a x l).holonomy g)).trace =
      (openBoundary (sideLink a x false) (sideLink a x true) (rungLink a x) g l *
        doubletAt (rungLink a x) g l).trace := by
  have h1 : ∀ n, openBoundary (sideLink a x false) (sideLink a x true) (rungLink a x) g n =
      doublet (((sidePath a x true n).holonomy g)⁻¹ * (g (rungLink a x 0))⁻¹ *
        (sidePath a x false n).holonomy g) := fun n ↦ by
    induction n with
    | zero => simp [openBoundary, doubletAt, adjugate_doublet]
    | succ n ih =>
      rw [openBoundary, ih, doubletAt, doubletAt, adjugate_doublet, ← map_mul, ← map_mul,
        holonomy_sidePath_succ, holonomy_sidePath_succ]
      refine congrArg doublet ?_
      group
  rw [h1, holonomy_rectanglePath, doubletAt, ← map_mul, ← mul_assoc, map_mul, trace_mul_comm,
    ← map_mul]
  refine congrArg (fun y ↦ (doublet y).trace) ?_
  group

/-! ### The change of the sign of a link -/

/-- The element `-1`. -/
def minusOne : SU2 :=
  ⟨-1, by
    rw [mem_specialUnitaryGroup_iff]
    exact ⟨by simp [mem_unitaryGroup_iff], by simp [det_fin_two]⟩⟩

theorem doublet_minusOne : doublet minusOne = -1 :=
  rfl

/-- The change of the sign of the group element of a link. -/
def flipLink (e : (ZMod L × ZMod L) × Bool) (g : (ZMod L × ZMod L) × Bool → SU2) :
    (ZMod L × ZMod L) × Bool → SU2 :=
  Pi.mulSingle e minusOne * g

theorem doublet_flip (e e' : (ZMod L × ZMod L) × Bool) (g : (ZMod L × ZMod L) × Bool → SU2) :
    doublet ((flipLink e g) e') =
      (if e' = e then (-1 : ℂ) else 1) • doublet (g e') := by
  rw [flipLink, Pi.mul_apply, map_mul]
  split_ifs with h
  · subst h
    rw [Pi.mulSingle_eq_same, doublet_minusOne, neg_one_smul, Matrix.neg_mul, Matrix.one_mul]
  · rw [Pi.mulSingle_eq_of_ne h, map_one, Matrix.one_mul, one_smul]

/-- The link of a directed link of the direction `a`. -/
def modeLink (a : Bool) (m : ((ZMod L × ZMod L) × Bool) × Fin 2) : (ZMod L × ZMod L) × Bool :=
  if m.1.2 then (m.1.1, a) else (m.1.1 - unitVec a, a)

theorem doublet_legElement_flip (e : (ZMod L × ZMod L) × Bool) (x : ZMod L × ZMod L)
    (P : TorusLeg) (g : (ZMod L × ZMod L) × Bool → SU2) :
    doublet (legElement (flipLink e g) x P) =
      (if (if P.2 then (x, P.1) else (x - unitVec P.1, P.1)) = e then (-1 : ℂ) else 1) •
        doublet (legElement g x P) := by
  rw [legElement, legElement]
  split_ifs with h1 h2 h2
  · rw [doublet_flip, ite_eq_left h2]
  · rw [doublet_flip, ite_eq_right h2]
  · rw [← adjugate_doublet, doublet_flip, ite_eq_left h2, adjugate_smul_two, adjugate_doublet]
  · rw [← adjugate_doublet, doublet_flip, ite_eq_right h2, adjugate_smul_two, adjugate_doublet]

variable [NeZero L]

theorem bridge_flip (a : Bool) (y : ZMod L × ZMod L) (g : (ZMod L × ZMod L) × Bool → SU2)
    (m m' : ((ZMod L × ZMod L) × Bool) × Fin 2) :
    bridge a (flipLink (y, a) g) m m' =
      (if modeLink a m = (y, a) then -1 else 1) * bridge a g m m' := by
  obtain ⟨⟨x, o⟩, s⟩ := m
  obtain ⟨⟨x', o'⟩, s'⟩ := m'
  rw [bridge_apply, bridge_apply, mul_sum]
  refine sum_congr rfl fun p _ ↦ ?_
  have h1 : ∀ z : ZMod L × ZMod L,
      (if p then (z, !a) else (z - unitVec (!a), !a)) ≠ (y, a) := fun z h ↦ by
    have := congrArg Prod.snd h
    cases p <;> cases a <;> simp at this
  rw [doublet_legElement_flip, doublet_legElement_flip, ite_eq_right (h1 _), one_smul,
    Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, modeLink]
  by_cases h : x' = nbr (nbr x (a, o)) (!a, p)
  · rw [ite_eq_left h, ite_eq_left h]
    ring
  · rw [ite_eq_right h, ite_eq_right h, mul_zero]

/-- **The minors under the change of the sign of a link.** -/
theorem minor_flip (a : Bool) (y : ZMod L × ZMod L) (g : (ZMod L × ZMod L) × Bool → SU2)
    (T : Finset (((ZMod L × ZMod L) × Bool) × Fin 2)) :
    ((bridge a (flipLink (y, a) g)).submatrix (Subtype.val : T → _)
        (Subtype.val : T → _)).det =
      (-1) ^ (T.filter fun m ↦ modeLink a m = (y, a)).card *
        ((bridge a g).submatrix (Subtype.val : T → _) (Subtype.val : T → _)).det := by
  have h1 : (bridge a (flipLink (y, a) g)).submatrix (Subtype.val : T → _)
      (Subtype.val : T → _) = of fun i j ↦ (if modeLink a i.val = (y, a) then (-1 : ℂ) else 1) *
        (bridge a g).submatrix (Subtype.val : T → _) (Subtype.val : T → _) i j := by
    ext i j
    simp [bridge_flip]
  rw [h1, det_mul_column]
  congr 1
  rw [prod_coe_sort T fun m ↦ if modeLink a m = (y, a) then (-1 : ℂ) else 1, prod_ite, prod_const,
    prod_const_one, mul_one]

omit [NeZero L] in
/-- The trace around the strip changes its sign with every link of the two sides. -/
theorem trace_rectanglePath_flip (hL : 3 ≤ L) (a : Bool) (x : ZMod L × ZMod L) {l : ℕ}
    (hl : l < L) (r : Bool) {i : ℕ} (hi : i < l) (g : (ZMod L × ZMod L) × Bool → SU2) :
    (doublet ((rectanglePath a x l).holonomy (flipLink (sideLink a x r i) g))).trace =
      -(doublet ((rectanglePath a x l).holonomy g)).trace := by
  have hv : ∀ n, rungLink a x n ≠ sideLink a x r i := fun n h ↦ by
    have := congrArg Prod.snd h
    cases a <;> simp [rungLink, sideLink] at this
  have h1 : ∀ r' n, n ≤ l →
      doublet ((sidePath a x r' n).holonomy (flipLink (sideLink a x r i) g)) =
        (if r' = r ∧ i < n then (-1 : ℂ) else 1) • doublet ((sidePath a x r' n).holonomy g) := by
    intro r' n hn
    induction n with
    | zero => simp
    | succ n ih =>
      rw [holonomy_sidePath_succ, holonomy_sidePath_succ, map_mul, map_mul, ih (by lia),
        doublet_flip, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      congr 1
      simp only [sideLink_inj (by lia : 2 ≤ L) a x (by lia : n < L) (by lia : i < L)]
      by_cases hr : r' = r
      · rcases lt_trichotomy i n with h | h | h
        · simp [hr, h, h.ne', Nat.lt_succ_of_lt h]
        · simp [hr, h]
        · simp [hr, h.not_gt, h.ne, show ¬i < n + 1 by lia]
      · simp [hr]
  have h2 : ∀ g : (ZMod L × ZMod L) × Bool → SU2,
      doublet ((rectanglePath a x l).holonomy g) = doublet ((sidePath a x false l).holonomy g) *
        (doublet (g (rungLink a x l)) * ((doublet ((sidePath a x true l).holonomy g)).adjugate *
          (doublet (g (rungLink a x 0))).adjugate)) := fun g ↦ by
    rw [holonomy_rectanglePath, map_mul, map_mul, map_mul, adjugate_doublet, adjugate_doublet]
  rw [h2, h2, h1 _ l le_rfl, h1 _ l le_rfl, doublet_flip, doublet_flip, ite_eq_right (hv l),
    ite_eq_right (hv 0), one_smul, one_smul]
  cases r <;> simp only [hi, and_true, ite_true, ite_false, reduceCtorEq, one_smul,
    adjugate_smul_two, Matrix.smul_mul, Matrix.mul_smul, trace_smul, smul_eq_mul, neg_one_mul]

theorem integral_flipLink (F : ((ZMod L × ZMod L) × Bool → SU2) → ℂ)
    (e : (ZMod L × ZMod L) × Bool) :
    ∫ g, F (flipLink e g) ∂Measure.pi (fun _ ↦ haarSU2) = ∫ g, F g ∂Measure.pi (fun _ ↦ haarSU2) :=
  integral_mul_left_eq_self F _

/-! ### The minors that contribute -/

/-- The principal minor of the directed links `T`. -/
def minor (a : Bool) (g : (ZMod L × ZMod L) × Bool → SU2)
    (T : Finset (((ZMod L × ZMod L) × Bool) × Fin 2)) : ℂ :=
  ((bridge a g).submatrix (Subtype.val : T → _) (Subtype.val : T → _)).det

/-- **The average vanishes** unless the minor has an odd number of directed links on every link of
the two sides. -/
theorem integral_boundary_mul_minor_eq_zero (hL : 3 ≤ L) (a : Bool) (x : ZMod L × ZMod L) {l : ℕ}
    (hl : l < L) (r : Bool) {i : ℕ} (hi : i < l)
    (T : Finset (((ZMod L × ZMod L) × Bool) × Fin 2))
    (hT : Even (T.filter fun m ↦ modeLink a m = sideLink a x r i).card) :
    ∫ g, (doublet ((rectanglePath a x l).holonomy g)).trace * minor a g T
      ∂Measure.pi (fun _ ↦ haarSU2) = 0 := by
  have h1 := integral_flipLink (fun g ↦ (doublet ((rectanglePath a x l).holonomy g)).trace *
    minor a g T) (sideLink a x r i)
  have h2 : ∀ g, minor a (flipLink (sideLink a x r i) g) T = minor a g T := fun g ↦ by
    refine (minor_flip a (side a x r i) g T).trans ?_
    rw [show (side a x r i, a) = sideLink a x r i from rfl, hT.neg_one_pow, one_mul]
    rfl
  simp only [h2, trace_rectanglePath_flip hL a x hl r hi, neg_mul, integral_neg] at h1
  exact self_eq_neg.mp h1.symm

omit [NeZero L] in
theorem modeLink_stripMode (a : Bool) (x : ZMod L × ZMod L) (r : Bool) (i : ℕ) (φ : LinkMode) :
    modeLink a (stripMode a x r i φ) = sideLink a x r i := by
  obtain ⟨_ | _, s⟩ := φ <;> simp [modeLink, stripMode, sideLink, side_succ]

omit [NeZero L] in
theorem exists_eq_stripMode {a : Bool} {x : ZMod L × ZMod L} {r : Bool} {i : ℕ}
    {m : ((ZMod L × ZMod L) × Bool) × Fin 2} (h : modeLink a m = sideLink a x r i) :
    ∃ φ, m = stripMode a x r i φ := by
  obtain ⟨⟨y, o⟩, s⟩ := m
  refine ⟨(o, s), ?_⟩
  cases o
  · have h1 : y - unitVec a = side a x r i := congrArg Prod.fst h
    simp [stripMode, side_succ, ← h1]
  · have h1 : y = side a x r i := congrArg Prod.fst h
    simp [stripMode, h1]

omit [NeZero L] in
theorem modeLink_stripModes (a : Bool) (x : ZMod L × ZMod L) {l : ℕ} (f : Fin l → CellMode)
    (j : Fin l ⊕ Fin l) : modeLink a (stripModes a x f j) =
      Sum.elim (fun i : Fin l ↦ sideLink a x false i) (fun i : Fin l ↦ sideLink a x true i) j := by
  cases j <;> exact modeLink_stripMode _ _ _ _ _

omit [NeZero L] in
theorem sideLinks_injective (hL : 3 ≤ L) (a : Bool) (x : ZMod L × ZMod L) {l : ℕ} (hl : l < L) :
    Function.Injective (Sum.elim (fun i : Fin l ↦ sideLink a x false i)
      fun i : Fin l ↦ sideLink a x true i) := by
  have h : ∀ (r r' : Bool) (i j : Fin l), sideLink a x r i = sideLink a x r' j → r = r' ∧ i = j :=
    fun r r' i j h ↦ by
      have := (sideLink_inj (by lia) a x (i.isLt.trans hl) (j.isLt.trans hl)).mp h
      exact ⟨this.1, Fin.ext this.2⟩
  rintro (i | i) (j | j) hij
  · exact congrArg _ (h _ _ _ _ hij).2
  · exact absurd (h _ _ _ _ hij).1 (by simp)
  · exact absurd (h _ _ _ _ hij).1 (by simp)
  · exact congrArg _ (h _ _ _ _ hij).2

omit [NeZero L] in
theorem stripModes_injective (hL : 3 ≤ L) (a : Bool) (x : ZMod L × ZMod L) {l : ℕ} (hl : l < L)
    (f : Fin l → CellMode) : Function.Injective (stripModes a x f) := fun j j' h ↦
  sideLinks_injective hL a x hl (by
    rw [← modeLink_stripModes a x f, ← modeLink_stripModes a x f, h])

omit [NeZero L] in
theorem stripMode_injective (a : Bool) (x : ZMod L × ZMod L) (r : Bool) (i : ℕ) :
    Function.Injective (stripMode a x r i) := by
  rintro ⟨o, s⟩ ⟨o', s'⟩ h
  have h1 := congrArg Prod.snd h
  have h2 := congrArg (fun m ↦ m.1.2) h
  exact Prod.ext h2 h1

/-- The set of the directed links of a sequence of labels. -/
def stripSet (a : Bool) (x : ZMod L × ZMod L) {l : ℕ} (f : Fin l → CellMode) :
    Finset (((ZMod L × ZMod L) × Bool) × Fin 2) :=
  univ.image (stripModes a x f)

omit [NeZero L] in
theorem card_stripSet (hL : 3 ≤ L) (a : Bool) (x : ZMod L × ZMod L) {l : ℕ} (hl : l < L)
    (f : Fin l → CellMode) : (stripSet a x f).card = 2 * l := by
  rw [stripSet, card_image_of_injective _ (stripModes_injective hL a x hl f), card_univ,
    Fintype.card_sum, Fintype.card_fin, two_mul]

omit [NeZero L] in
theorem stripSet_injective (hL : 3 ≤ L) (a : Bool) (x : ZMod L × ZMod L) {l : ℕ} (hl : l < L) :
    Function.Injective (stripSet a x : (Fin l → CellMode) → _) := by
  intro f f' h
  have h1 : ∀ j, stripModes a x f j = stripModes a x f' j := fun j ↦ by
    have h2 : stripModes a x f j ∈ stripSet a x f' := by
      rw [← h]
      exact mem_image_of_mem _ (mem_univ j)
    obtain ⟨j', -, hj'⟩ := mem_image.mp h2
    have h3 : j' = j := sideLinks_injective hL a x hl (by
      rw [← modeLink_stripModes a x f', ← modeLink_stripModes a x f, hj'])
    rw [← hj', h3]
  funext i
  exact Prod.ext (stripMode_injective a x _ _ (h1 (.inl i)))
    (stripMode_injective a x _ _ (h1 (.inr i)))

/-- A minor with a nonzero average has a directed link on every link of the two sides. -/
theorem exists_stripSet_subset (hL : 3 ≤ L) (a : Bool) (x : ZMod L × ZMod L) {l : ℕ} (hl : l < L)
    {T : Finset (((ZMod L × ZMod L) × Bool) × Fin 2)}
    (hT : ∫ g, (doublet ((rectanglePath a x l).holonomy g)).trace * minor a g T
      ∂Measure.pi (fun _ ↦ haarSU2) ≠ 0) : ∃ f : Fin l → CellMode, stripSet a x f ⊆ T := by
  have h1 : ∀ (r : Bool) (i : Fin l), ∃ φ, stripMode a x r i φ ∈ T := fun r i ↦ by
    by_contra! hc
    refine hT (integral_boundary_mul_minor_eq_zero hL a x hl r i.isLt T ?_)
    rw [filter_eq_empty_iff.mpr fun m hm h ↦ ?_, card_empty]
    · exact Even.zero
    · obtain ⟨φ, rfl⟩ := exists_eq_stripMode h
      exact hc φ hm
  choose φ hφ using h1
  refine ⟨fun i ↦ (φ false i, φ true i), image_subset_iff.mpr ?_⟩
  rintro (i | i) -
  · exact hφ false i
  · exact hφ true i

theorem minor_stripSet (hL : 3 ≤ L) (a : Bool) (x : ZMod L × ZMod L) {l : ℕ} (hl : l < L)
    (f : Fin l → CellMode) (g : (ZMod L × ZMod L) × Bool → SU2) :
    minor a g (stripSet a x f) =
      ((bridge a g).submatrix (stripModes a x f) (stripModes a x f)).det := by
  let e : Fin l ⊕ Fin l ≃ stripSet a x f :=
    (Equiv.ofInjective _ (stripModes_injective hL a x hl f)).trans
      (Equiv.subtypeEquivRight fun m ↦ by simp [stripSet])
  rw [minor, ← det_submatrix_equiv_self e, submatrix_submatrix]
  rfl

/-- **The orders below the lowest one do not contribute.** -/
theorem integral_boundary_mul_minor_of_card_lt (hL : 3 ≤ L) (a : Bool) (x : ZMod L × ZMod L)
    {l : ℕ} (hl : l < L) {T : Finset (((ZMod L × ZMod L) × Bool) × Fin 2)} (hT : T.card < 2 * l) :
    ∫ g, (doublet ((rectanglePath a x l).holonomy g)).trace * minor a g T
      ∂Measure.pi (fun _ ↦ haarSU2) = 0 := by
  by_contra h
  obtain ⟨f, hf⟩ := exists_stripSet_subset hL a x hl h
  exact absurd (card_le_card hf) (by rw [card_stripSet hL a x hl]; lia)

theorem continuous_bridge_apply (a : Bool) (i j : ((ZMod L × ZMod L) × Bool) × Fin 2) :
    Continuous fun g ↦ bridge a g i j := by
  have h1 : ∀ y P, Continuous fun g : (ZMod L × ZMod L) × Bool → SU2 ↦
      doublet (legElement g y P) := fun y P ↦ by
    refine continuous_doublet.comp ?_
    simp only [legElement]
    split_ifs
    · exact continuous_apply _
    · exact (continuous_apply _).inv
  obtain ⟨⟨y, o⟩, s⟩ := i
  obtain ⟨⟨y', q⟩, s'⟩ := j
  simp only [bridge_apply]
  refine continuous_finsetSum _ fun p _ ↦ ?_
  split_ifs
  all_goals first
    | exact continuous_const
    | exact (((h1 _ _).matrix_mul (h1 _ _)).matrix_elem _ _).const_mul _

theorem continuous_minor (a : Bool) (T : Finset (((ZMod L × ZMod L) × Bool) × Fin 2)) :
    Continuous fun g ↦ minor a g T :=
  Continuous.matrix_det (continuous_matrix fun i j ↦ continuous_bridge_apply a i.val j.val)

omit [NeZero L] in
theorem continuous_trace_rectanglePath (a : Bool) (x : ZMod L × ZMod L) (l : ℕ) :
    Continuous fun g : (ZMod L × ZMod L) × Bool → SU2 ↦
      (doublet ((rectanglePath a x l).holonomy g)).trace := by
  simp only [trace_rectanglePath]
  exact ((continuous_openBoundary _ _ _ l).matrix_mul
    (continuous_doubletAt _ l)).matrix_trace

theorem integrable_boundary_mul_minor (a : Bool) (x : ZMod L × ZMod L) (l : ℕ)
    (T : Finset (((ZMod L × ZMod L) × Bool) × Fin 2)) :
    Integrable (fun g ↦ (doublet ((rectanglePath a x l).holonomy g)).trace * minor a g T)
      (Measure.pi fun _ ↦ haarSU2) :=
  ((continuous_trace_rectanglePath a x l).mul
    (continuous_minor a _)).integrable_of_hasCompactSupport (.of_compactSpace _)

/-- **The lowest order**: the averages of the trace around a strip of `l` plaquettes times the
principal minors of size `2l` add up to `(4/3)(3/8)^l`. -/
theorem sum_integral_boundary_mul_minor (hL : 3 ≤ L) (a : Bool) (x : ZMod L × ZMod L) {l : ℕ}
    (hl : l < L) (h0 : 1 ≤ l) :
    ∑ T ∈ univ.powersetCard (2 * l), ∫ g, (doublet ((rectanglePath a x l).holonomy g)).trace *
      minor a g T ∂Measure.pi (fun _ ↦ haarSU2) = 4 / 3 * (3 / 8) ^ l := by
  have h1 : univ.image (stripSet a x : (Fin l → CellMode) → _) ⊆ univ.powersetCard (2 * l) :=
    image_subset_iff.mpr fun f _ ↦
      mem_powersetCard.mpr ⟨subset_univ _, card_stripSet hL a x hl f⟩
  rw [← sum_subset h1 fun T hT hT' ↦ ?_, sum_image fun f _ f' _ h ↦ stripSet_injective hL a x hl h,
    ← integral_finsetSum _ fun f _ ↦
      integrable_boundary_mul_minor a x l (stripSet a x f)]
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' h0
    simp only [← mul_sum, minor_stripSet hL a x hl, sum_det_bridge_stripModes hL a x _ hl,
      trace_rectanglePath]
    refine (integral_boundary_mul_transfer (l := n + 1) ?_ ?_ ?_ n rfl).trans ?_
    · intro i hi j hj hij h
      exact hij ((sideLink_inj (by lia) a x (by lia) (by lia)).mp h).2
    · intro i hi j hj h
      exact absurd ((sideLink_inj (by lia) a x (by lia) (by lia)).mp h).1 (by simp)
    · intro i hi j hj h
      have := congrArg Prod.snd h
      cases a <;> simp [rungLink, sideLink] at this
    · ring
  · by_contra h
    obtain ⟨f, hf⟩ := exists_stripSet_subset hL a x hl h
    refine hT' (mem_image.mpr ⟨f, mem_univ _, eq_of_subset_of_card_le hf ?_⟩)
    rw [card_stripSet hL a x hl, (mem_powersetCard.mp hT).2]

end RectangleExpansion

end LGT

end
