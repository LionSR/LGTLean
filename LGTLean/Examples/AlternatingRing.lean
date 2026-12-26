/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ConnectedColouring
import LGTLean.Net.SiteRelabelling
import LGTLean.Reduction.PatternBalance
import LGTLean.Reduction.TwoPatterns

/-!
# The two alternating states of a ring

Two-level systems on a ring of `2 M` sites, with the energy `J` for every pair of neighbours in
equal states, the antiferromagnetic Ising chain. It has two configurations without energy, the two
alternating ones, and the translation by one site exchanges them. They are different on every site,
so the operators on few sites do not have the same value in both.

`LGT.AlternatingRing.isBalancedPair`: the local operators on connected sets that do not change an
energy that is not inside the set satisfy the hypotheses of
`LGTLean/Reduction/PatternBalance.lean`. So a translation-invariant interaction of such operators
that is small enough, uniformly in the length of the ring, leaves two low states with a gap above
them (`LGT.AlternatingRing.exists_isGappedGroundSpaceOn`).

The example shows that the hypotheses of `LGT.PatternGap.IsBalancedPair` can be satisfied. The file
mentions no gauge theory and belongs in QICLean.
-/

open ManyBody LGT.FluxTail LGT.ProductVacuum LGT.PatternGap Filter
open scoped lp InnerProductSpace

noncomputable section

namespace LGT

namespace AlternatingRing

variable {M : ℕ} [NeZero M]

instance : NeZero (2 * M) := ⟨mul_ne_zero two_ne_zero (NeZero.ne M)⟩

/-- The sites. -/
abbrev Site (M : ℕ) : Type := ZMod (2 * M)

/-- The first alternating configuration. -/
def patternZero (i : Site M) : Bool := decide (ZMod.castHom (dvd_mul_right 2 M) (ZMod 2) i = 0)

/-- The second alternating configuration. -/
def patternOne (i : Site M) : Bool := !patternZero i

/-- The support of an energy: two neighbours. -/
def bond (i : Site M) : Finset (Site M) := {i, i + 1}

/-- The energies. -/
def bondEnergy (J : ℝ) (i : Site M) (x : Site M → Bool) : ℝ := if x i = x (i + 1) then J else 0

/-- The value `± 1`. -/
def spin (a : Bool) : ℝ := if a then 1 else -1

/-- The connected sets of the ring. -/
def connected (M : ℕ) : Set (Finset (Site M)) := {X | IsConnectedIn (supportGraph bond) X}

/-- The translation by one site. -/
abbrev shift (M : ℕ) : Equiv.Perm (Site M) := Equiv.addRight 1

/-- The functions that distinguish the patterns. -/
def data (M : ℕ) : BalanceData (Site M) Bool (Site M) (Site M) where
  cell i := {i}
  d i x := spin (x i)
  sign i := spin (patternZero i)
  star := bond
  g i x := (spin (x i) + spin (x (i + 1))) / 2

/-- The local operators on the connected sets. -/
def space (M : ℕ) [NeZero M] (J : ℝ) : Finset (Site M) →
    Submodule ℂ (ConfigL2 (Site M) Bool →L[ℂ] ConfigL2 (Site M) Bool) :=
  symmetricSpace (bondEnergy J) bond (fun _ _ ↦ 0) (fun _ _ ↦ False) (connected M) ∅

omit [NeZero M] in
theorem patternZero_add_one (i : Site M) : patternZero (i + 1) = !patternZero i := by
  rw [patternZero, patternZero, map_add, map_one]
  generalize ZMod.castHom (dvd_mul_right 2 M) (ZMod 2) i = a
  revert a
  decide

omit [NeZero M] in
theorem spin_not (a : Bool) : spin (!a) = -spin a := by cases a <;> simp [spin]

omit [NeZero M] in
theorem abs_spin (a : Bool) : |spin a| = 1 := by cases a <;> simp [spin]

omit [NeZero M] in
theorem bondEnergy_eq_zero {J : ℝ} (hJ : J ≠ 0) {i : Site M} {x : Site M → Bool} :
    bondEnergy J i x = 0 ↔ x i ≠ x (i + 1) := by
  rw [bondEnergy]; split_ifs with h <;> simp [h, hJ]

omit [NeZero M] in
theorem bondEnergy_congr (J : ℝ) (i : Site M) (x y : Site M → Bool) (h : ∀ e ∈ bond i, x e = y e) :
    bondEnergy J i x = bondEnergy J i y := by
  rw [bondEnergy, bondEnergy, h i (by simp [bond]), h (i + 1) (by simp [bond])]

/-- A set that contains the next site of each of its sites is empty or everything. -/
theorem eq_univ_of_forall {X : Finset (Site M)} (hX : ∀ e ∈ X, e + 1 ∈ X) {e : Site M}
    (he : e ∈ X) (e' : Site M) : e' ∈ X := by
  have h1 : ∀ n : ℕ, e + n ∈ X := fun n ↦ by
    induction n with
    | zero => simpa using he
    | succ n ih => rw [Nat.cast_succ, ← add_assoc]; exact hX _ ih
  have h2 := h1 (e' - e).val
  rwa [ZMod.natCast_zmod_val, add_sub_cancel] at h2

omit [NeZero M] in
/-- **An alternating configuration on a connected set is one of the patterns there.** -/
theorem eq_or_eq {X : Finset (Site M)} (hX : X ∈ connected M) {x : Site M → Bool}
    (hx : ∀ i, bond i ⊆ X → x i ≠ x (i + 1)) :
    (∀ e ∈ X, x e = patternZero e) ∨ ∀ e ∈ X, x e = patternOne e := by
  have hstep : ∀ i, bond i ⊆ X → (x i ^^ patternZero i) = (x (i + 1) ^^ patternZero (i + 1)) :=
    fun i hi ↦ by
      have h1 := hx i hi
      rw [patternZero_add_one]
      revert h1
      cases x i <;> cases x (i + 1) <;> cases patternZero i <;> simp
  have hconst : ∀ a b : (X : Set (Site M)),
      (x a.val ^^ patternZero a.val) = (x b.val ^^ patternZero b.val) := by
    intro a b
    obtain ⟨w⟩ := hX a b
    induction w with
    | nil => rfl
    | @cons a c b hac _ ih =>
      refine Eq.trans ?_ ih
      obtain ⟨-, i, h1, h2⟩ := hac
      have h1' : (a : Site M) = i ∨ (a : Site M) = i + 1 := by simpa [bond] using h1
      have h2' : (c : Site M) = i ∨ (c : Site M) = i + 1 := by simpa [bond] using h2
      have ha := a.property
      have hc := c.property
      rcases h1' with h1 | h1 <;> rcases h2' with h2 | h2
      · rw [h1, h2]
      · rw [h1, h2]
        exact hstep i fun e he ↦ by
          rcases (by simpa [bond] using he : e = i ∨ e = i + 1) with rfl | rfl
          exacts [h1 ▸ ha, h2 ▸ hc]
      · rw [h1, h2]
        exact (hstep i fun e he ↦ by
          rcases (by simpa [bond] using he : e = i ∨ e = i + 1) with rfl | rfl
          exacts [h2 ▸ hc, h1 ▸ ha]).symm
      · rw [h1, h2]
  rcases X.eq_empty_or_nonempty with rfl | ⟨e₀, he₀⟩
  · exact .inl fun e he ↦ absurd he (Finset.notMem_empty e)
  cases h0 : x e₀ ^^ patternZero e₀
  · refine .inl fun e he ↦ ?_
    have h1 := hconst ⟨e, he⟩ ⟨e₀, he₀⟩
    rw [h0] at h1
    simpa using h1
  · refine .inr fun e he ↦ ?_
    have h1 := hconst ⟨e, he⟩ ⟨e₀, he₀⟩
    rw [h0] at h1
    revert h1
    change (x e ^^ patternZero e) = true → x e = !patternZero e
    cases x e <;> cases patternZero e <;> simp

/-- **There is no matrix element between the patterns**: an operator on a connected set that is not
the whole ring is diagonal on the alternating configurations. `q` is one of the patterns. -/
theorem cut_apply {J : ℝ} (hJ : J ≠ 0) {X : Finset (Site M)} (hXc : X.card < 2 * M)
    {A : ConfigL2 (Site M) Bool →L[ℂ] ConfigL2 (Site M) Bool} (hA : A ∈ space M J X)
    {x q : Site M → Bool} (hx : ∀ i, bond i ⊆ X → bondEnergy J i x = 0)
    (hxq : ∀ e ∈ X, x e = q e) :
    patternCut (bondEnergy J) bond X (A (ketL2 x)) = A (ketL2 q) q • ketL2 x := by
  classical
  by_cases hX : X ∈ connected M
  swap
  · have h1 : A = 0 := eq_zero_of_mem_symmetricSpace hX hA
    subst h1
    refine Eq.trans (map_zero (patternCut (bondEnergy J) bond X)) ?_
    simp
  obtain ⟨hA1, hA2, -⟩ := (mem_symmetricSpace hX).1 hA
  refine lp.ext (funext fun y ↦ ?_)
  rw [patternCut, labelCut_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, ketL2_apply]
  by_cases hyx : y = x
  · subst hyx
    rw [ite_eq_left, ite_eq_left rfl, mul_one]
    · exact apply_self_congr hA1 hxq
    · funext i
      rw [energyLabel]
      split_ifs with hi
      exacts [hx i hi, rfl]
  rw [ite_eq_right hyx, mul_zero]
  split_ifs with hy
  swap
  · rfl
  by_contra hne
  have hout : ∀ e ∉ X, y e = x e := fun e he ↦ by
    by_contra h1
    exact hne (apply_eq_zero_of_mem_fermionRegion hA1 ⟨e, he, h1⟩)
  have hy' : ∀ i, bond i ⊆ X → y i ≠ y (i + 1) := fun i hi ↦ by
    have h1 := congrFun hy i
    rw [energyLabel, ite_eq_left hi] at h1
    exact (bondEnergy_eq_zero hJ).1 h1
  have hx' : ∀ i, bond i ⊆ X → x i ≠ x (i + 1) := fun i hi ↦ (bondEnergy_eq_zero hJ).1 (hx i hi)
  -- the two configurations are opposite on `X`
  have hopp : ∀ e ∈ X, y e = !x e := by
    have hsame : ∀ q' : Site M → Bool, (∀ e ∈ X, x e = q' e) → (∀ e ∈ X, y e = q' e) → False :=
      fun q' h1 h2 ↦ hyx (funext fun e ↦ by
        by_cases he : e ∈ X
        exacts [(h2 e he).trans (h1 e he).symm, hout e he])
    rcases eq_or_eq hX hx' with h1 | h1 <;> rcases eq_or_eq hX hy' with h2 | h2
    · exact (hsame _ h1 h2).elim
    · exact fun e he ↦ by rw [h1 e he, h2 e he]; rfl
    · exact fun e he ↦ by rw [h1 e he, h2 e he, patternOne, Bool.not_not]
    · exact (hsame _ h1 h2).elim
  obtain ⟨e₀, he₀⟩ : X.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    exact hyx (funext fun e ↦ hout e (Finset.notMem_empty e))
  -- the last site of `X`
  obtain ⟨e, he, he'⟩ : ∃ e ∈ X, e + 1 ∉ X := by
    by_contra h1
    push Not at h1
    have h2 : X = Finset.univ := Finset.eq_univ_iff_forall.2 (eq_univ_of_forall h1 he₀)
    rw [h2, Finset.card_univ, ZMod.card] at hXc
    exact lt_irrefl _ hXc
  have h1 := hA2 e (fun h2 ↦ he' (h2 (by simp [bond]))) y x hne
  rw [bondEnergy, bondEnergy, hopp e he, hout _ he'] at h1
  revert h1
  cases x e <;> cases x (e + 1) <;> simp [hJ, hJ.symm]

omit [NeZero M] in
theorem relabel_ne_zero {x y : Site M → Bool}
    (h : (relabelL2 (shift M) (ketL2 y) : ConfigL2 (Site M) Bool) x ≠ 0) (i : Site M) :
    x (i + 1) = y i := by
  classical
  rw [relabelL2_apply, ketL2_apply] at h
  by_contra h1
  exact h (ite_eq_right fun h2 ↦ h1 (congrFun h2 i))

omit [NeZero M] in
theorem relabel_ketL2 {p q : Site M → Bool} (h : ∀ i, q (i + 1) = p i) :
    (relabelL2 (shift M) (ketL2 p) : ConfigL2 (Site M) Bool) = ketL2 q := by
  classical
  refine lp.ext (funext fun x ↦ ?_)
  rw [relabelL2_apply, ketL2_apply, ketL2_apply]
  refine if_congr ⟨fun h1 ↦ funext fun i ↦ ?_, ?_⟩ rfl rfl
  · have h2 := congrFun h1 (i - 1)
    have h3 := h (i - 1)
    rw [sub_add_cancel] at h3
    rw [h3, ← h2]
    simp
  · rintro rfl
    exact funext h

omit [NeZero M] in
theorem relabel_mem_unitary : (relabelL2 (shift M) : ConfigL2 (Site M) Bool →L[ℂ] _) ∈
    unitary (ConfigL2 (Site M) Bool →L[ℂ] ConfigL2 (Site M) Bool) := by
  set W : ConfigL2 (Site M) Bool →L[ℂ] ConfigL2 (Site M) Bool := relabelL2 (shift M) with hW
  have h2 : star W * W = 1 := ContinuousLinearMap.ext fun φ ↦ ext_inner_left ℂ fun ψ ↦ by
    change ⟪ψ, ContinuousLinearMap.adjoint W (W φ)⟫_ℂ = ⟪ψ, φ⟫_ℂ
    rw [ContinuousLinearMap.adjoint_inner_right]
    exact inner_relabelL2 _ ψ φ
  refine Unitary.mem_iff.2 ⟨h2, ContinuousLinearMap.ext fun χ ↦ ?_⟩
  obtain ⟨φ, rfl⟩ : ∃ φ, W φ = χ := ⟨relabelL2 (shift M).symm χ, lp.ext (funext fun k ↦ by
    rw [hW, relabelL2_apply, relabelL2_apply]
    refine congrArg χ (funext fun c ↦ ?_)
    simp)⟩
  change W ((star W * W) φ) = W φ
  rw [h2]
  rfl

omit [NeZero M] in
theorem bond_map (i : Site M) : bond (i + 1) = (bond i).map (shift M).toEmbedding := by
  simp [bond, Finset.map_insert]

omit [NeZero M] in
/-- The translation is a symmetry of the energies. -/
theorem isEnergySymmetry (J : ℝ) :
    IsEnergySymmetry (bondEnergy J) bond (shift M) (shift M) (relabelL2 (shift M)) where
  mem_unitary := relabel_mem_unitary
  support i := bond_map i
  energy i x y h := by
    change bondEnergy J (i + 1) x = _
    rw [bondEnergy, bondEnergy, relabel_ne_zero h, relabel_ne_zero h]

/-- The local spaces. -/
theorem isPatternSpace (J : ℝ) : IsPatternSpace (bondEnergy J) bond (space M J) 0 := by
  have h1 : IsOddOrder (X := fun _ : Site M ↦ Bool) (fun _ _ ↦ 0) fun _ _ ↦ False :=
    fun _ _ _ _ _ h ↦ absurd h zero_ne_one
  have h2 : ∀ X ∈ connected M, ∀ Y ∈ connected M, (X ∩ Y).Nonempty → X ∪ Y ∈ connected M :=
    fun X hX Y hY hXY ↦ IsConnectedIn.union hX hY fun h ↦
      hXY.ne_empty (Finset.disjoint_iff_inter_eq_empty.1 h)
  exact isPatternSpace_symmetricSpace_zero h1 h2 (fun _ h ↦ absurd h (Set.notMem_empty _))
    (fun X hX A hA ↦ ((mem_symmetricSpace hX).1 hA).2.1) (bondEnergy_congr J)
    fun _ h ↦ absurd h (Set.notMem_empty _)

theorem mem_connected {J : ℝ} {X : Finset (Site M)} (hX : space M J X ≠ ⊥) :
    X ∈ connected M := by
  by_contra h
  exact hX ((Submodule.eq_bot_iff _).2 fun A hA ↦ eq_zero_of_mem_symmetricSpace h hA)

/-- A function of the sites in a connected set is a local operator. -/
theorem unitDiagonal_mem {J : ℝ} {X : Finset (Site M)} (hX : X ∈ connected M)
    {f : (Site M → Bool) → ℝ} (hf : ∀ x, |f x| ≤ 1)
    (hfX : ∀ x y, (∀ e ∈ X, x e = y e) → f x = f y) : unitDiagonal f ∈ space M J X :=
  diagonal_mem_symmetricSpace hX (g := fun x ↦ (f x : ℂ)) (unitDiagonal_apply hf)
    (fun x y h ↦ by rw [hfX x y h])
    fun _ h ↦ absurd h (Set.notMem_empty _)

omit [NeZero M] in
theorem bond_connected (i : Site M) : bond i ∈ connected M := by
  by_cases h : i = i + 1
  · have h1 : bond i = {i} := by rw [bond, ← h]; simp
    rw [h1]
    exact isConnectedIn_singleton _ i
  · exact isConnectedIn_pair ⟨h, i, by simp [bond], by simp [bond]⟩

/-- **The two alternating states satisfy the hypotheses on two patterns that are different
locally.** -/
theorem isBalancedPair {J : ℝ} (hJ : J ≠ 0) :
    IsBalancedPair (bondEnergy J) bond (space M J) (2 * M) (shift M) (relabelL2 (shift M))
      patternZero patternOne (data M) (shift M) (shift M) 2 2 where
  energy_zero i := (bondEnergy_eq_zero hJ).2 (by rw [patternZero_add_one]; simp)
  energy_one i := (bondEnergy_eq_zero hJ).2 (by simp [patternOne, patternZero_add_one])
  eq_or_eq X _ hX x hx := eq_or_eq (mem_connected hX) fun i hi ↦
    (bondEnergy_eq_zero hJ).1 (hx i hi)
  apply_zero X hX A hA x hx hxp := cut_apply hJ hX hA hx hxp
  apply_one X hX A hA x hx hxp := cut_apply hJ hX hA hx hxp
  eq_of_no_cell X _ h e he := absurd (Finset.singleton_subset_iff.2 he) (h e)
  map_zero := ⟨1, norm_one, by
    rw [one_smul]
    exact relabel_ketL2 fun i ↦ by
      change (!patternZero (i + 1)) = patternZero i
      rw [patternZero_add_one, Bool.not_not]⟩
  map_one := ⟨1, norm_one, by
    rw [one_smul]
    exact relabel_ketL2 (p := patternOne) patternZero_add_one⟩
  one_mem X hX := diagonal_mem_symmetricSpace (mem_connected hX) (g := fun _ ↦ 1)
    (fun ψ x ↦ (one_mul _).symm) (fun _ _ _ ↦ rfl)
    fun _ h ↦ absurd h (Set.notMem_empty _)
  cell_mem X hX i hi := unitDiagonal_mem (mem_connected hX) (fun x ↦ (abs_spin _).le)
    fun x y h ↦ congrArg spin (h i (Finset.singleton_subset_iff.1 hi))
  cell_nonempty i := Finset.singleton_nonempty i
  abs_d_le i x := (abs_spin _).le
  d_local i x y h := congrArg spin (h i (Finset.mem_singleton_self i))
  d_zero i := rfl
  d_one i := spin_not _
  sign_mul_self i := by
    change spin _ * spin _ = 1
    cases patternZero i <;> simp [spin]
  cell_map i := by simp [data]
  d_map i x y h := congrArg spin (relabel_ne_zero h i)
  sign_map i := by
    change spin (patternZero (i + 1)) = -spin (patternZero i)
    rw [patternZero_add_one, spin_not]
  transitive i j := ⟨(j - i).val, by
    have h1 : ∀ n : ℕ, (shift M)^[n] i = i + n := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih => rw [Function.iterate_succ_apply', ih]; simp [add_assoc]
    rw [h1, ZMod.natCast_zmod_val, add_sub_cancel]⟩
  sum_eq x := by
    change ∑ i, spin (x i) = ∑ i, (spin (x i) + spin (x (i + 1))) / 2
    have h1 : ∑ i, spin (x (i + 1)) = ∑ i, spin (x i) :=
      Equiv.sum_comp (shift M) fun i ↦ spin (x i)
    rw [← Finset.sum_div, Finset.sum_add_distrib, h1]
    ring
  abs_g_le i x := by
    change |(spin (x i) + spin (x (i + 1))) / 2| ≤ 1
    have h1 := abs_le.1 (abs_spin (x i)).le
    have h2 := abs_le.1 (abs_spin (x (i + 1))).le
    exact abs_le.2 ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩
  star_mem i := by
    refine unitDiagonal_mem (bond_connected i) (fun x ↦ ?_) fun x y h ↦ ?_
    · change |(spin (x i) + spin (x (i + 1))) / 2| ≤ 1
      have h1 := abs_le.1 (abs_spin (x i)).le
      have h2 := abs_le.1 (abs_spin (x (i + 1))).le
      exact abs_le.2 ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩
    · change (spin (x i) + spin (x (i + 1))) / 2 = (spin (y i) + spin (y (i + 1))) / 2
      rw [h i (by simp [bond]), h (i + 1) (by simp [bond])]
  g_eq_zero i x h := by
    have h1 := (bondEnergy_eq_zero hJ).1 (h i subset_rfl)
    change (spin (x i) + spin (x (i + 1))) / 2 = 0
    revert h1
    cases x i <;> cases x (i + 1) <;> simp [spin]
  star_map i := bond_map i
  g_map i x y h := by
    change (spin (x (i + 1)) + spin (x (i + 1 + 1))) / 2 = (spin (y i) + spin (y (i + 1))) / 2
    rw [relabel_ne_zero h, relabel_ne_zero h]
  star_card i := Finset.card_le_two
  star_count e := by
    refine (Finset.card_le_card (t := {e, e - 1}) fun i hi ↦ ?_).trans Finset.card_le_two
    have h1 : e = i ∨ e = i + 1 := by simpa [data, bond] using hi
    rcases h1 with h1 | h1 <;> simp [h1]

/-- **Two low states and a gap for the antiferromagnetic Ising chain with a small translation-
invariant interaction.** For every rate `κ₀ > 0` there are `a₀ > 0` and `C ≥ 0` such that for all
rings of `2 M` sites, all `J > 0` and all self-adjoint `V_X` in the local spaces with `S V_X S^* =
V_{X + 1}` and `∑_{X ∋ e} e^{κ₀ |X|} v_X ≤ a ≤ a₀`, the operator `∑_i h_i + ∑_X V_X` has two
orthonormal eigenvectors with energies in `[E₀, E₀ + 2 η]`, `η = 6 J M e^{-κ₀ M}`, and is at least
`E₀ + (1 - C a) J` on the vectors that are orthogonal to both, if `2 η < (1 - C a) J`. -/
theorem exists_isGappedGroundSpaceOn {κ₀ : ℝ} (hκ : 0 < κ₀) :
    ∃ a₀ C : ℝ, 0 < a₀ ∧ 0 ≤ C ∧ C * a₀ ≤ 1 / 4 ∧ ∀ (M : ℕ) [NeZero M] {J : ℝ}
      {V : OpFamily (Site M) Bool} {v : Finset (Site M) → ℝ} {a : ℝ}, 0 < J →
      IsBoundedFamily (bondEnergy J) bond J (space M J) V v → (∀ X, IsSelfAdjoint (V X)) →
      conjFamily (shift M) (relabelL2 (shift M)) V = V → HasWeight κ₀ v a → 0 ≤ a → a ≤ a₀ →
      2 * (6 * J * M * Real.exp (-(κ₀ * M))) < (1 - C * a) * J →
      ∃ (Ψ : Fin 2 → ConfigL2 (Site M) Bool) (E : Fin 2 → ℝ) (E₀ : ℝ),
        IsGappedGroundSpaceOn ⊤ (fun x ↦ ∑ i, bondEnergy J i x) (∑ X, V X) Ψ E E₀
          (2 * (6 * J * M * Real.exp (-(κ₀ * M)))) ((1 - C * a) * J) := by
  obtain ⟨a₀, C, ha₀, hC, hCa, H⟩ := exists_isGappedGroundSpaceOn_of_balancedPair hκ 2 2
  refine ⟨a₀, C, ha₀, hC, hCa, ?_⟩
  intro M _ J V v a hJ hV hVs hVi hw ha0 ha hη
  classical
  have h0 : ∀ i (x : Site M → Bool), 0 ≤ bondEnergy J i x := fun i x ↦ by
    rw [bondEnergy]; split_ifs; exacts [hJ.le, le_rfl]
  have hpat : ∀ x : Site M → Bool, (∀ i, bondEnergy J i x = 0) →
      x = patternZero ∨ x = patternOne := fun x hx ↦ by
    have hstep : ∀ i, (x (i + 1) ^^ patternZero (i + 1)) = (x i ^^ patternZero i) := fun i ↦ by
      have h1 := (bondEnergy_eq_zero hJ.ne').1 (hx i)
      rw [patternZero_add_one]
      revert h1
      cases x i <;> cases x (i + 1) <;> cases patternZero i <;> simp
    have hall : ∀ i, (x i ^^ patternZero i) = (x 0 ^^ patternZero 0) := fun i ↦ by
      have h1 : ∀ n : ℕ, (x n ^^ patternZero (n : Site M)) = (x 0 ^^ patternZero 0) := fun n ↦ by
        induction n with
        | zero => rw [Nat.cast_zero]
        | succ n ih => rw [Nat.cast_succ, hstep, ih]
      have h2 := h1 i.val
      rwa [ZMod.natCast_zmod_val] at h2
    cases h2 : x 0 ^^ patternZero (0 : Site M)
    · refine .inl (funext fun i ↦ ?_)
      have h3 := (hall i).trans h2
      simpa using h3
    · refine .inr (funext fun i ↦ ?_)
      have h3 := (hall i).trans h2
      revert h3
      rw [patternOne]
      cases x i <;> cases patternZero i <;> simp
  have hη' : 6 * J * M * Real.exp (-(κ₀ * M)) = 3 * J * Fintype.card (Site M) *
      Real.exp (-(κ₀ / 2 * (2 * M : ℕ))) := by
    rw [ZMod.card]; push_cast; ring_nf
  obtain ⟨Ψ, E, E₀, h1, -⟩ := H (n₀ := 2 * M) hJ (Nat.pos_of_ne_zero (NeZero.ne _))
    (fun i x ↦ by rw [bondEnergy]; split_ifs; exacts [.inr le_rfl, .inl rfl])
    (fun i ↦ ⟨i, by simp [bond]⟩) (isPatternSpace J) (isEnergySymmetry J) (isBalancedPair hJ.ne')
    hV hVs hVi hw ha0 ha (F := ⊤) (d' := fun x ↦ ∑ i, bondEnergy J i x) (S := Set.univ)
    (D := fun _ ↦ Set.univ) (Δ₀ := J)
    (fun h ↦ by
      have h1 := congrFun h 0
      rw [patternOne] at h1
      revert h1
      cases patternZero (0 : Site M) <;> simp)
    hpat isClosed_univ trivial trivial (fun _ _ _ _ _ ↦ trivial) (fun _ _ _ ↦ trivial)
    (by rw [Filter.cofinite_eq_bot]; exact tendsto_bot) (fun _ _ ↦ rfl)
    (fun _ _ _ h ↦ absurd (Set.mem_univ _) h) (fun _ ↦ Set.finite_univ) (fun _ _ _ ↦ le_rfl)
    (fun _ ↦ ⟨0, Set.mem_univ _⟩) hJ.le
    (fun χ _ hχ₀ hχ₁ hsum ↦ by
      rw [← tsum_norm_sq, ← tsum_mul_left]
      refine ((summable_norm_sq χ).mul_left J).tsum_le_tsum (fun x ↦ ?_) hsum
      by_cases hx : ∀ i, bondEnergy J i x = 0
      · have h2 : χ x = 0 := by
          rcases hpat x hx with rfl | rfl
          exacts [hχ₀, hχ₁]
        simp [h2]
      · push Not at hx
        obtain ⟨i, hi⟩ := hx
        refine mul_le_mul_of_nonneg_right (le_trans (le_of_eq ?_)
          (Finset.single_le_sum (fun i _ ↦ h0 i x) (Finset.mem_univ i))) (sq_nonneg _)
        rw [bondEnergy] at hi ⊢
        split_ifs at hi ⊢ with h3
        exacts [rfl, (hi rfl).elim])
    hη' hη
  exact ⟨Ψ, E, E₀, h1⟩

end AlternatingRing

end LGT

end
