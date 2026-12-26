/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.NormLocal
import LGTLean.Reduction.EnergyConjugationStep
import LGTLean.Reduction.VacuumGrading

/-!
# One step of the block-diagonalization above a vacuum and a false vacuum

A stage (`LGT.PatternGap.IsPairStage`) is a Hamiltonian

`H₀ + ∑_X (V_X + d_X P_X) + ∑_X (K_X + K_X^*)`

with local operators `V_X` that vanish on the low configurations, numbers `d_X`, `|d_X| ≤ μ r_X`,
for the difference of the energies of the vacuum and the false vacuum, and creators `K_X`. The
operators are invariant under the exchange of the two vacua up to terms with a factor `μ / J`.

`LGT.PatternGap.IsPairStage.exists_next`: **a unitary operator transforms a stage to a constant,
another stage, whose creators are of second order, and a remainder of operators on at least `n₀`
sites.** In particular the numbers `d_X` of the new stage are again bounded by `μ`: they are the
difference of the mean values of a local operator `T_X` in the two vacua, hence a mean value of
`T_X - C T_X C*`.

The file mentions no gauge theory and belongs in QICLean.
-/

open ManyBody LGT.FluxTail LGT.ProductVacuum Filter Topology NormedSpace
open scoped lp InnerProductSpace

noncomputable section

namespace LGT

namespace PatternGap

variable {𝔼 κ B : Type*} [Fintype 𝔼] [DecidableEq 𝔼] [Fintype B] {h : B → (𝔼 → κ) → ℝ}
  {I : B → Finset 𝔼} {a q : 𝔼 → κ} {J θ μ m : ℝ} {n₀ : ℕ} {𝒮 : Set (Finset 𝔼)}
  {Sm : Finset 𝔼 → Prop}
  {Λ : Finset 𝔼 → Set (B → ℝ)}
  {𝒞 : Finset 𝔼 → Submodule ℂ (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)}
  {C : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {f : Finset 𝔼 → (B → ℝ) → B → ℝ}

/-! ### Restriction to small sets -/

section Trunc

variable {S F T : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {o v g : Finset 𝔼 → ℝ}

open Classical in
/-- The operators of a family on small sets. -/
def trunc (Sm : Finset 𝔼 → Prop) (F : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)
    (X : Finset 𝔼) : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ :=
  if Sm X then F X else 0

omit [Fintype 𝔼] [DecidableEq 𝔼] in
theorem trunc_of_small {X : Finset 𝔼} (hX : Sm X) : trunc Sm F X = F X := ite_eq_left hX

omit [Fintype 𝔼] [DecidableEq 𝔼] in
theorem trunc_of_not {X : Finset 𝔼} (hX : ¬Sm X) : trunc Sm F X = 0 := ite_eq_right hX

/-- On small sets the commutators contain operators on small sets only. -/
theorem iterate_commFamily_trunc (hSm : ∀ X Z, X ⊆ Z → Sm Z → Sm X) (n : ℕ) :
    ∀ Z, Sm Z → (commFamily (trunc Sm S))^[n] (trunc Sm F) Z = (commFamily S)^[n] F Z := by
  induction n with
  | zero => exact fun Z hZ ↦ trunc_of_small hZ
  | succ n ih =>
    intro Z hZ
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', commFamily, commFamily]
    refine Finset.sum_congr rfl fun X _ ↦ Finset.sum_congr rfl fun Y _ ↦ ?_
    by_cases hXY : X ∪ Y = Z ∧ (X ∩ Y).Nonempty
    · rw [ite_eq_left hXY, ite_eq_left hXY,
        trunc_of_small (hSm X Z (hXY.1 ▸ Finset.subset_union_left) hZ),
        ih Y (hSm Y Z (hXY.1 ▸ Finset.subset_union_right) hZ)]
    · rw [ite_eq_right hXY, ite_eq_right hXY]

omit [Fintype 𝔼] [DecidableEq 𝔼] in
theorem conj_zero : conj C (0 : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) = 0 := by simp [conj]

/-- **A bounded family is graded on small sets.** -/
theorem IsExchange.isGradedFamily (hC : IsExchange h I μ a q Sm 𝒞 C f)
    (hp : IsVacuumPair h I J θ μ a q 𝒮 Sm Λ) (hJ : 0 < J) (hm : 0 ≤ m)
    (hF : IsBoundedFamily h I J 𝒞 F v) (hg : ∀ X, 0 ≤ g X)
    (hd : ∀ X, Sm X → HasEnergyColumn h I J X (F X - conj C (F X)) (m * g X)) :
    IsGradedFamily h I J m 𝒞 C (trunc Sm F) fun X ↦ 2 * v X + g X := by
  have hv := hF.nonneg
  have hsize : ∀ X, 0 ≤ 2 * v X + g X := fun X ↦
    add_nonneg (mul_nonneg zero_le_two (hv X)) (hg X)
  have hmax : ∀ l : B → ℝ, 0 ≤ max (labelEnergy l) J := fun l ↦ hJ.le.trans (le_max_right _ _)
  refine ⟨⟨fun X ↦ ?_, hsize, fun X ↦ ?_⟩, ⟨fun X ↦ ?_, hsize, fun X ↦ ?_⟩,
    ⟨fun X ↦ ?_, fun X ↦ mul_nonneg hm (hsize X), fun X ↦ ?_⟩⟩
  all_goals by_cases hX : Sm X
  · rw [trunc_of_small hX]; exact hF.mem X
  · rw [trunc_of_not hX]; exact Submodule.zero_mem _
  · rw [trunc_of_small hX]
    exact (hF.column X).mono fun l ↦
      mul_le_mul_of_nonneg_right (by linarith [hv X, hg X]) (hmax l)
  · rw [trunc_of_not hX]; exact HasColumn.zero fun l ↦ mul_nonneg (hsize X) (hmax l)
  · rw [trunc_of_small hX]; exact hC.mem X _ (hF.mem X)
  · rw [trunc_of_not hX, conj_zero]; exact Submodule.zero_mem _
  · rw [trunc_of_small hX]
    exact (hC.hasEnergyColumn hp hJ hX (hv X) (hF.column X)).mono fun l ↦
      mul_le_mul_of_nonneg_right (by linarith [hg X]) (hmax l)
  · rw [trunc_of_not hX, conj_zero]
    exact HasColumn.zero fun l ↦ mul_nonneg (hsize X) (hmax l)
  · rw [trunc_of_small hX]; exact Submodule.sub_mem _ (hF.mem X) (hC.mem X _ (hF.mem X))
  · rw [trunc_of_not hX, conj_zero, sub_zero]; exact Submodule.zero_mem _
  · rw [trunc_of_small hX]
    exact (hd X hX).mono fun l ↦ mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith [hv X]) hm) (hmax l)
  · rw [trunc_of_not hX, conj_zero, sub_zero]
    exact HasColumn.zero fun l ↦ mul_nonneg (mul_nonneg hm (hsize X)) (hmax l)

/-- The same for operators that raise the energy by a bounded amount. -/
theorem IsExchange.isGradedRaise (hC : IsExchange h I μ a q Sm 𝒞 C f)
    (hp : IsVacuumPair h I J θ μ a q 𝒮 Sm Λ) (hJ : 0 < J) (hm : 0 ≤ m)
    (hS : ∀ X, S X ∈ 𝒞 X) (ho : ∀ X, 0 ≤ o X) (hSo : ∀ X, HasRaise h I J X (S X) (o X))
    (hg : ∀ X, 0 ≤ g X)
    (hd : ∀ X, Sm X → HasRaise h I J X (S X - conj C (S X)) (m * g X)) :
    IsGradedRaise h I J m 𝒞 C (trunc Sm S) fun X ↦ 3 * o X + g X := by
  have hsize : ∀ X, 0 ≤ 3 * o X + g X := fun X ↦
    add_nonneg (mul_nonneg (by norm_num) (ho X)) (hg X)
  have hzero : ∀ X (s : ℝ), 0 ≤ s →
      HasRaise h I J X (0 : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) s := fun X s hs ↦
    ⟨HasColumn.zero fun _ ↦ hs, HasColumn.zero fun l ↦
      mul_nonneg hs (hJ.le.trans (le_max_right _ _))⟩
  refine ⟨fun X ↦ ?_, fun X ↦ ?_, hsize, fun X ↦ ?_, fun X ↦ ?_, fun X ↦ ?_⟩
  all_goals by_cases hX : Sm X
  · rw [trunc_of_small hX]; exact hS X
  · rw [trunc_of_not hX]; exact Submodule.zero_mem _
  · rw [trunc_of_small hX]; exact hC.mem X _ (hS X)
  · rw [trunc_of_not hX, conj_zero]; exact Submodule.zero_mem _
  · rw [trunc_of_small hX]; exact (hSo X).mono hJ (by linarith [ho X, hg X])
  · rw [trunc_of_not hX]; exact hzero X _ (hsize X)
  · rw [trunc_of_small hX]
    exact (hC.hasRaise hp hJ hX (ho X) (hSo X)).mono hJ (by linarith [hg X])
  · rw [trunc_of_not hX, conj_zero]; exact hzero X _ (hsize X)
  · rw [trunc_of_small hX]
    exact (hd X hX).mono hJ (mul_le_mul_of_nonneg_left (by linarith [ho X]) hm)
  · rw [trunc_of_not hX, conj_zero, sub_zero]; exact hzero X _ (mul_nonneg hm (hsize X))

/-- **The series of commutators on small sets keeps the factor `m`.** -/
theorem IsGradedFamily.exists_sub_of_hasSum (hF : IsGradedFamily h I J m 𝒞 C (trunc Sm F) v)
    (hS : IsGradedRaise h I J m 𝒞 C (trunc Sm S) o) (h𝒞 : IsLocalSpace h I 𝒞) (hJ : 0 < J)
    (hm : 0 ≤ m) (hC : star C * C = 1) (hSm : ∀ X Z, X ⊆ Z → Sm Z → Sm X) {c δ s α : ℝ}
    (hc : δ ≤ c) (hδ : 0 < δ) (hs : HasWeight c o s) (ha : HasWeight c v α) (hs0 : 0 ≤ s)
    (ha0 : 0 ≤ α) (hsδ : 24 * Real.exp 1 * s / δ ≤ 1 / 2) {z : ℕ → ℂ}
    (hz : ∀ n, ‖z n‖ ≤ (n.factorial : ℝ)⁻¹)
    (hT : ∀ X, HasSum (fun n ↦ z (n + 1) • (commFamily S)^[n + 1] F X) (T X)) :
    ∃ w : Finset 𝔼 → ℝ, (∀ X, 0 ≤ w X) ∧ HasWeight (c - δ) w (48 * Real.exp 1 * s / δ * α) ∧
      ∀ X, Sm X → HasEnergyColumn h I J X (T X - conj C (T X)) (m * w X) := by
  have h0 : 0 ≤ Real.exp 1 * s / δ := by positivity
  obtain ⟨W, -, -, hW, -, -⟩ := hF.bounded.exists_adjoint_series h𝒞 hJ hS.mem hS.nonneg hS.raise hc
    hδ hs ha hs0 ha0 (by
      have h1 : 24 * Real.exp 1 * s / δ = 24 * (Real.exp 1 * s / δ) := by ring
      have h2 : 12 * Real.exp 1 * s / δ = 12 * (Real.exp 1 * s / δ) := by ring
      rw [h1] at hsδ
      rw [h2]; linarith) hz
  obtain ⟨w, hw, hww⟩ := hF.of_hasSum hS h𝒞 hJ hm hC hc hδ hs ha hs0 ha0 hsδ hz hW
  refine ⟨w, hw.bounded.nonneg, hww, fun X hX ↦ ?_⟩
  have h1 : T X = W X := (hT X).unique ((hW X).congr_fun fun n ↦ by
    rw [iterate_commFamily_trunc hSm (n + 1) X hX])
  rw [h1]
  exact hw.bounded_sub.column X

end Trunc

omit [Fintype 𝔼] in
theorem HasRaise.sub' {X : Finset 𝔼} {S S' : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {o o' : ℝ}
    (hS : HasRaise h I J X S o) (hS' : HasRaise h I J X S' o') :
    HasRaise h I J X (S - S') (o + o') := by
  have key : ∀ {g w w' : (B → ℝ) → ℝ}, (∀ l, 0 ≤ g l) → HasColumn (energyLabel h I X) g S w →
      HasColumn (energyLabel h I X) g S' w' →
        HasColumn (energyLabel h I X) g (S - S') fun l ↦ w l + w' l := fun hg hw hw' ↦ by
    have h5 := HasColumn.add hw (hw'.smul (-1)) hg
    rw [neg_one_smul, ← sub_eq_add_neg] at h5
    exact h5.mono fun l ↦ le_of_eq (by rw [norm_neg, norm_one, one_mul])
  exact ⟨key (fun _ ↦ zero_le_one) hS.column hS'.column,
    (key labelEnergy_nonneg hS.energy hS'.energy).mono fun l ↦ le_of_eq (add_mul _ _ _).symm⟩

omit [Fintype 𝔼] in
/-- The columns of the adjoint of an operator that acts on low configurations only. -/
theorem IsVacuumPair.hasColumn_star (hp : IsVacuumPair h I J θ μ a q 𝒮 Sm Λ) {X : Finset 𝔼}
    {T : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {o : ℝ} (hT0 : X = ∅ ∨ X ∉ 𝒮 → T = 0)
    (hTL : T * lowCut h I Λ X = T) (ho : 0 ≤ o)
    (hT : HasColumn (energyLabel h I X) 1 T fun _ ↦ o) :
    HasColumn (energyLabel h I X) 1 (star T) fun _ ↦ 2 * o := by
  classical
  rcases X.eq_empty_or_nonempty with rfl | hX
  · rw [hT0 (.inl rfl), star_zero]; exact HasColumn.zero fun _ ↦ by positivity
  by_cases hS : X ∈ 𝒮
  swap
  · rw [hT0 (.inr hS), star_zero]; exact HasColumn.zero fun _ ↦ by positivity
  have h1 : ∀ p : 𝔼 → κ, HasColumn (energyLabel h I X) 1 (star (T * vacCut h I p X))
      fun _ ↦ o := fun p ↦
    (hasColumn_starAt (g := 1) (by rw [mul_assoc, vacCut_mul_self]) ho zero_le_one
      (hasColumn_mul_vacCut (p := p) hT)).mono fun _ ↦ le_of_eq (one_mul _)
  have h2 : star T = star (T * vacCut h I a X) +
      if Sm X then star (T * vacCut h I q X) else 0 := by
    conv_lhs => rw [← hTL, hp.lowCut_eq hS hX, mul_add, star_add]
    split_ifs
    · rfl
    · rw [mul_zero, star_zero]
  rw [h2]
  refine (HasColumn.add (h1 a) (w' := fun _ ↦ o) ?_ fun _ ↦ zero_le_one).mono fun _ ↦
    le_of_eq (two_mul o).symm
  split_ifs
  exacts [h1 q, HasColumn.zero fun _ ↦ ho]

omit [Fintype 𝔼] in
/-- A constant bound relative to the energy. -/
theorem HasColumn.toEnergy {X : Finset 𝔼} {T : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {o : ℝ}
    (hJ : 0 ≤ J) (ho : 0 ≤ o) (hT : HasColumn (energyLabel h I X) 1 T fun _ ↦ o * J) :
    HasEnergyColumn h I J X T o :=
  hT.mono fun _ ↦ mul_le_mul_of_nonneg_left (le_max_right _ _) ho

/-! ### Stages -/

/-- **A stage of the block-diagonalization above the vacuum `a` and the false vacuum `q`.** -/
structure IsPairStage (h : B → (𝔼 → κ) → ℝ) (I : B → Finset 𝔼) (J μ : ℝ)
    (Sm : Finset 𝔼 → Prop) (Λ : Finset 𝔼 → Set (B → ℝ))
    (𝒞 : Finset 𝔼 → Submodule ℂ (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ))
    (C : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (c A u : ℝ)
    (V K : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (d v r k : Finset 𝔼 → ℝ) : Prop where
  bounded : IsBoundedFamily h I J 𝒞 V v
  isSelfAdjoint : ∀ X, IsSelfAdjoint (V X)
  mul_low : ∀ X, V X * lowCut h I Λ X = 0
  weight : HasWeight c (fun X ↦ (1 + X.card) * v X) A
  shift_nonneg : ∀ X, 0 ≤ r X
  shift_le : ∀ X, |d X| ≤ μ * r X
  shift_large : ∀ X, ¬Sm X → d X = 0
  shift_empty : d ∅ = 0
  shift_mem : ∀ X, (d X : ℂ) • 1 ∈ 𝒞 X
  shift_weight : HasWeight c (fun X ↦ (1 + X.card) * r X) A
  creator_mem : ∀ X, K X ∈ 𝒞 X
  creator_mul : ∀ X, K X * lowCut h I Λ X = K X
  mul_creator : ∀ X, lowCut h I Λ X * K X = 0
  creator_nonneg : ∀ X, 0 ≤ k X
  creator_column : ∀ X, HasColumn (energyLabel h I X) 1 (K X) fun _ ↦ k X * J
  creator_weight : HasWeight c k u
  graded : ∀ X, Sm X → HasEnergyColumn h I J X (V X - conj C (V X)) (μ / J * v X)
  creator_graded : ∀ X, Sm X → HasColumn (energyLabel h I X) 1 (K X - conj C (K X))
    fun _ ↦ μ / J * (k X * J)

/-- **An operator that acts on low configurations and its adjoint**: the difference under the
exchange of the vacua. -/
theorem IsExchange.hasColumn_pair (hC : IsExchange h I μ a q Sm 𝒞 C f)
    (hp : IsVacuumPair h I J θ μ a q 𝒮 Sm Λ) {X : Finset 𝔼} (hX : Sm X)
    {T : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {o : ℝ} (hT0 : X = ∅ ∨ X ∉ 𝒮 → T = 0)
    (hTL : T * lowCut h I Λ X = T) (ho : 0 ≤ o)
    (hT : HasColumn (energyLabel h I X) 1 (T - conj C T) fun _ ↦ o) :
    HasColumn (energyLabel h I X) 1 ((T + star T) - conj C (T + star T)) fun _ ↦ 3 * o := by
  have h4 : (T - conj C T) * lowCut h I Λ X = T - conj C T := by
    rcases X.eq_empty_or_nonempty with rfl | hne
    · rw [hT0 (.inl rfl), conj_zero, sub_zero, zero_mul]
    · rw [sub_mul, hTL]
      congr 1
      conv_lhs => rw [← hC.conj_lowCut hp hX hne, ← conj_mul hC.star_mul_self, hTL]
  have h5 := hp.hasColumn_star (fun h0 ↦ by rw [hT0 h0, conj_zero, sub_zero]) h4 ho hT
  have h6 : (T + star T) - conj C (T + star T) = (T - conj C T) + star (T - conj C T) := by
    rw [conj_add, conj_star, star_sub]; abel
  rw [h6]
  exact (HasColumn.add hT h5 fun _ ↦ zero_le_one).mono fun _ ↦ le_of_eq (by ring)

/-- The norm of a sum of operators on at least `n₀` sites. -/
theorem norm_sum_le_of_large {R : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {c b : ℝ}
    {v : Finset 𝔼 → ℝ} (hc : 0 ≤ c) (hJ : 0 ≤ J) (hn₀ : 0 < n₀) (hv : ∀ X, 0 ≤ v X)
    (hR0 : ∀ X, X.card < n₀ → R X = 0) (hRn : ∀ X, ‖R X‖ ≤ v X * J) (hw : HasWeight c v b) :
    ‖∑ X, R X‖ ≤ J * (Fintype.card 𝔼 * (Real.exp (-(c * n₀)) * b)) := by
  have h1 : ∀ X, ‖R X‖ ≤ ∑ e ∈ X, J * (Real.exp (-(c * n₀)) * (Real.exp (c * X.card) * v X)) :=
    fun X ↦ by
    have hterm0 : ∀ e ∈ X, 0 ≤ J * (Real.exp (-(c * n₀)) * (Real.exp (c * X.card) * v X)) :=
      fun _ _ ↦ mul_nonneg hJ (mul_nonneg (Real.exp_pos _).le
        (mul_nonneg (Real.exp_pos _).le (hv X)))
    by_cases hX : X.card < n₀
    · rw [hR0 X hX, norm_zero]
      exact Finset.sum_nonneg hterm0
    · push Not at hX
      obtain ⟨e, he⟩ := Finset.card_pos.1 (hn₀.trans_le hX)
      refine le_trans ?_ (Finset.single_le_sum hterm0 he)
      refine (hRn X).trans ?_
      rw [mul_comm, ← mul_assoc (Real.exp _), ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (hv X) (Real.one_le_exp ?_)) hJ
      have h2 : (n₀ : ℝ) ≤ X.card := by exact_mod_cast hX
      nlinarith [mul_le_mul_of_nonneg_left h2 hc]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun X _ ↦ h1 X).trans ?_)
  have h3 : ∑ X, ∑ e ∈ X, J * (Real.exp (-(c * n₀)) * (Real.exp (c * X.card) * v X)) =
      J * ∑ e, Real.exp (-(c * n₀)) * ∑ X with e ∈ X, Real.exp (c * X.card) * v X := by
    rw [Finset.mul_sum]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun e ↦ Finset.univ.filter fun X ↦ e ∈ X)
      fun X e ↦ by simp]
  rw [h3]
  refine mul_le_mul_of_nonneg_left ?_ hJ
  refine (Finset.sum_le_card_nsmul _ _ (Real.exp (-(c * n₀)) * b) fun e _ ↦
    mul_le_mul_of_nonneg_left (hw e) (Real.exp_pos _).le).trans (le_of_eq ?_)
  rw [Finset.card_univ, nsmul_eq_mul]

section Step

variable {V K : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {d v r k : Finset 𝔼 → ℝ} {c A u δ : ℝ}

/-- The interaction with the differences `d_X` is a bounded family. -/
theorem IsPairStage.isBoundedFamily_withShift (hs : IsPairStage h I J μ Sm Λ 𝒞 C c A u V K d v r k)
    (h𝒞 : IsVacuumSpace h I a q 𝒮 Sm 𝒞 n₀) (hp : IsVacuumPair h I J θ μ a q 𝒮 Sm Λ) (hJ : 0 < J)
    (hμ0 : 0 ≤ μ) : IsBoundedFamily h I J 𝒞 (withShift h I q V d) fun X ↦ v X + r X := by
  have hv0 := hs.bounded.nonneg
  have hr0 := hs.shift_nonneg
  let W := withShift h I q V d
  have hdJ : ∀ X, |d X| ≤ r X * J := fun X ↦ by
    by_cases hX : Sm X
    · rcases X.eq_empty_or_nonempty with rfl | hne
      · rw [hs.shift_empty, abs_zero]; exact mul_nonneg (hr0 _) hJ.le
      · have h1 : (1 : ℝ) ≤ X.card := by exact_mod_cast hne.card_pos
        have h2 : μ ≤ J := (le_mul_of_one_le_right hμ0 h1).trans (hp.mass_small X hX)
        calc |d X| ≤ μ * r X := hs.shift_le X
          _ ≤ J * r X := mul_le_mul_of_nonneg_right h2 (hr0 X)
          _ = _ := mul_comm _ _
    · rw [hs.shift_large X hX, abs_zero]; exact mul_nonneg (hr0 _) hJ.le
  have hWm : ∀ X, W X ∈ 𝒞 X := fun X ↦ Submodule.add_mem _ (hs.bounded.mem X) (by
    have h1 := h𝒞.vacCut_mul_mem q (hs.shift_mem X)
    rwa [mul_smul_comm, mul_one] at h1)
  exact ⟨hWm, fun X ↦ add_nonneg (hv0 X) (hr0 X), fun X ↦ by
      have h1 : HasEnergyColumn h I J X ((d X : ℂ) • vacCut h I q X) (r X) :=
        HasColumn.toEnergy hJ.le (hr0 X) (((hasColumn_vacCut q X).smul (d X : ℂ)).mono fun _ ↦ by
          rw [mul_one, Complex.norm_real, Real.norm_eq_abs]; exact hdJ X)
      exact (HasColumn.add (hs.bounded.column X) h1 fun _ ↦ zero_le_one).mono
        fun l ↦ le_of_eq (add_mul _ _ _).symm⟩

/-- The interaction with the differences `d_X` is almost invariant under the exchange. -/
theorem IsPairStage.withShift_graded (hs : IsPairStage h I J μ Sm Λ 𝒞 C c A u V K d v r k)
    (hC : IsExchange h I μ a q Sm 𝒞 C f) (hJ : 0 < J) (X : Finset 𝔼) (hX : Sm X) :
    HasEnergyColumn h I J X (withShift h I q V d X - conj C (withShift h I q V d X))
      (μ / J * (v X + 2 * r X)) := by
  have hr0 := hs.shift_nonneg
  let W := withShift h I q V d
  set m := μ / J with hm
  have hmJ : m * J = μ := by rw [hm]; field_simp
  have hm0 : 0 ≤ m * r X := by
    have h1 := (abs_nonneg _).trans (hs.shift_le X)
    rw [hm, div_mul_eq_mul_div]
    exact div_nonneg h1 hJ.le
  have h1 : withShift h I q V d X - conj C (withShift h I q V d X) = (V X - conj C (V X)) +
      ((d X : ℂ) • vacCut h I q X + (-(d X : ℂ)) • vacCut h I a X) := by
    change V X + (d X : ℂ) • vacCut h I q X - conj C (V X + (d X : ℂ) • vacCut h I q X) = _
    rw [conj_add, conj_smul, hC.conj_vacCut' hX, neg_smul]
    abel
  have h2 : HasEnergyColumn h I J X ((d X : ℂ) • vacCut h I q X +
      (-(d X : ℂ)) • vacCut h I a X) (m * (2 * r X)) := by
    refine HasColumn.toEnergy hJ.le (by nlinarith) ((HasColumn.add
      ((hasColumn_vacCut q X).smul (d X : ℂ)) ((hasColumn_vacCut a X).smul (-(d X : ℂ)))
        fun _ ↦ zero_le_one).mono fun _ ↦ ?_)
    rw [norm_neg, Complex.norm_real, Real.norm_eq_abs]
    calc |d X| * 1 + |d X| * 1 = 2 * |d X| := by ring
      _ ≤ 2 * (μ * r X) := mul_le_mul_of_nonneg_left (hs.shift_le X) zero_le_two
      _ = _ := by rw [← hmJ]; ring
  rw [h1]
  exact (HasColumn.add (hs.graded X hX) h2 fun _ ↦ zero_le_one).mono fun l ↦
    le_of_eq (by ring)

private theorem secondOrder_size {x δ : ℝ} (hx : 0 ≤ x) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    1400 * (24 * (x * δ ^ 2)) ^ 2 / δ ^ 2 + (Real.exp 1 * (28800 * (x * (4010 * x))) +
      Real.exp 1 * (28800 * (x * (9 * x)))) ≤ 360000000 * x ^ 2 := by
  have he : Real.exp 1 ≤ 2.72 := Real.exp_one_lt_d9.le.trans (by norm_num)
  have h1 : 1400 * (24 * (x * δ ^ 2)) ^ 2 / δ ^ 2 = 806400 * (x ^ 2 * δ ^ 2) := by
    field_simp; ring
  have h2 : x ^ 2 * δ ^ 2 ≤ x ^ 2 := mul_le_of_le_one_right (sq_nonneg x) (by nlinarith)
  have h3 : Real.exp 1 * (28800 * (x * (4010 * x))) ≤ 2.72 * (28800 * (x * (4010 * x))) :=
    mul_le_mul_of_nonneg_right he (by positivity)
  have h4 : Real.exp 1 * (28800 * (x * (9 * x))) ≤ 2.72 * (28800 * (x * (9 * x))) :=
    mul_le_mul_of_nonneg_right he (by positivity)
  rw [h1]
  nlinarith [sq_nonneg x]

private theorem quasi_size {x δ : ℝ} (hx : 0 ≤ x) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hu : 80000 * x ≤ 1) : 12 * Real.exp 1 * (24 * (x * δ ^ 2)) / δ ≤ 1 / 2 ∧
      24 * Real.exp 1 * (24 * (x * δ ^ 2)) / δ ≤ 1600 * x := by
  have he : Real.exp 1 ≤ 2.72 := Real.exp_one_lt_d9.le.trans (by norm_num)
  have h0 : x * δ ≤ x := mul_le_of_le_one_right hx hδ1
  have h1 : 12 * Real.exp 1 * (24 * (x * δ ^ 2)) / δ = Real.exp 1 * (288 * (x * δ)) := by
    field_simp; ring
  have h2 : 24 * Real.exp 1 * (24 * (x * δ ^ 2)) / δ = Real.exp 1 * (576 * (x * δ)) := by
    field_simp; ring
  rw [h1, h2]
  constructor
  · calc _ ≤ 2.72 * (288 * (x * δ)) := mul_le_mul_of_nonneg_right he (by positivity)
      _ ≤ _ := by linarith
  · calc _ ≤ 2.72 * (576 * (x * δ)) := mul_le_mul_of_nonneg_right he (by positivity)
      _ ≤ _ := by linarith

/-- The exponential of the generator and its inverse are quasi-local. -/
private theorem exp_locality (h𝒞 : IsLocalSpace h I 𝒞) (hJ : 0 < J)
    {S : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {o : Finset 𝔼 → ℝ} (hS : ∀ X, S X ∈ 𝒞 X)
    (hSs : ∀ X, star (S X) = -S X) (ho : ∀ X, 0 ≤ o X) (hSo : ∀ X, HasRaise h I J X (S X) (o X))
    {c δ s r : ℝ} (hc : 4 * δ ≤ c) (hδ : 0 < δ) (hs : HasWeight c o s) (hs0 : 0 ≤ s)
    (hr : 12 * Real.exp 1 * s / δ ≤ 1 / 2 ∧ 24 * Real.exp 1 * s / δ ≤ r) :
    IsQuasiLocal h I J 𝒞 c (c - 4 * δ) r (exp (∑ X, S X)) ∧
      ∀ ρ, 4 * δ ≤ ρ → ρ ≤ c → IsNormLocal 𝒞 ρ (ρ - 4 * δ) r (star (exp (∑ X, S X))) :=
  ⟨(isQuasiLocal_exp h𝒞 hJ hS hSs ho hSo (by linarith : δ ≤ c) hδ hs hs0 hr.1).mono
    (by linarith) hr.2, fun _ hρ hρc ↦ isNormLocal_star_exp h𝒞 hS hSs ho hSo
      (by linarith) hρc hδ hs hs0 hr.1 (by linarith) hr.2⟩

/-- **The conjugation of a stage**, with the operators of second order and their differences under
the exchange of the vacua. -/
theorem IsPairStage.exists_conjugation (hs : IsPairStage h I J μ Sm Λ 𝒞 C c A u V K d v r k)
    (h𝒞 : IsVacuumSpace h I a q 𝒮 Sm 𝒞 n₀) (hp : IsVacuumPair h I J θ μ a q 𝒮 Sm Λ)
    (hC : IsExchange h I μ a q Sm 𝒞 C f) (hJ : 0 < J) (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hμ : 0 < μ)
    (hI : ∀ b, (I b).Nonempty) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hc : 4 * δ ≤ c) (hA0 : 0 ≤ A)
    (hA : A ≤ θ / 32) (hu0 : 0 ≤ u) (hu : 80000 * (u / (θ * δ ^ 2)) ≤ 1) :
    ∃ (U : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)
      (Q T : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (g τ : Finset 𝔼 → ℝ),
      IsBoundedFamily h I J 𝒞 Q g ∧ (∀ X, IsSelfAdjoint (Q X)) ∧
      (∀ X, Q X * lowCut h I Λ X = 0) ∧
      (∀ X, Sm X → HasEnergyColumn h I J X (Q X - conj C (Q X)) (μ / J * g X)) ∧
      HasWeight (c - 3 * δ) g (4100 * (u / (θ * δ ^ 2))) ∧
      IsBoundedFamily h I J 𝒞 T τ ∧ (∀ X, IsSelfAdjoint (T X)) ∧ T ∅ = 0 ∧
      (∀ X, Sm X → HasEnergyColumn h I J X (T X - conj C (T X)) (μ / J * τ X)) ∧
      HasWeight (c - 3 * δ) τ (360000000 * (u / (θ * δ ^ 2)) ^ 2) ∧
      IsEquivalent (fun x ↦ ∑ b, h b x) U
        (∑ X, withShift h I q V d X + ∑ X, (K X + star (K X)))
        (∑ X, withShift h I q V d X + ∑ X, Q X + ∑ X, T X) ∧
      (∀ (F : Submodule ℂ (ConfigL2 𝔼 κ)), IsClosed (F : Set (ConfigL2 𝔼 κ)) →
        (∀ X, ∀ T ∈ 𝒞 X, ∀ ψ ∈ F, T ψ ∈ F) → ∀ ψ ∈ F, U ψ ∈ F) ∧
      IsQuasiLocal h I J 𝒞 c (c - 4 * δ) (1600 * (u / (θ * δ ^ 2))) U ∧
      ∀ ρ, 4 * δ ≤ ρ → ρ ≤ c →
        IsNormLocal 𝒞 ρ (ρ - 4 * δ) (1600 * (u / (θ * δ ^ 2))) (star U) := by
  classical
  have hμ0 := hμ.le
  set m := μ / J with hm
  have hm0 : 0 < m := div_pos hμ hJ
  have hmJ : m * J = μ := by rw [hm]; field_simp
  set x := u / (θ * δ ^ 2) with hx
  have hx0 : 0 ≤ x := by positivity
  have hux : u = x * θ * δ ^ 2 := by rw [hx]; field_simp
  have hδ2 : δ ^ 2 ≤ δ := by nlinarith
  have hδ2' : δ ^ 2 ≤ 1 := by nlinarith
  have hxδ : 0 ≤ x * δ := by positivity
  -- sizes in terms of `x`
  have hu1 : u / θ = x * δ ^ 2 := by rw [hux]; field_simp
  have hu2 : u / δ ≤ x * δ := by
    rw [hux]
    have : x * θ * δ ^ 2 / δ = x * δ * θ := by field_simp
    rw [this]; exact mul_le_of_le_one_right hxδ hθ1
  have hu3 : u ≤ x := by
    rw [hux]
    calc x * θ * δ ^ 2 = x * (θ * δ ^ 2) := by ring
      _ ≤ x * 1 := mul_le_mul_of_nonneg_left (mul_le_one₀ hθ1 (by positivity) hδ2') hx0
      _ = x := mul_one x
  have hc0 : 0 ≤ c := by linarith
  have hA32 : A ≤ 1 / 32 := hA.trans (by linarith)
  have hv0 := hs.bounded.nonneg
  have hr0 := hs.shift_nonneg
  have hk0 := hs.creator_nonneg
  have he : Real.exp 1 ≤ 2.72 := Real.exp_one_lt_d9.le.trans (by norm_num)
  -- the weights
  have hvw : HasWeight c v A := hs.weight.of_le fun X ↦ by
    nlinarith [hv0 X, mul_nonneg (Nat.cast_nonneg X.card : (0 : ℝ) ≤ X.card) (hv0 X)]
  have hvw' : HasWeight c (fun X ↦ X.card * v X) A := hs.weight.of_le fun X ↦ by nlinarith [hv0 X]
  have hrw : HasWeight c r A := hs.shift_weight.of_le fun X ↦ by
    nlinarith [hr0 X, mul_nonneg (Nat.cast_nonneg X.card : (0 : ℝ) ≤ X.card) (hr0 X)]
  have hrw' : HasWeight c (fun X ↦ X.card * r X) A := hs.shift_weight.of_le fun X ↦ by
    nlinarith [hr0 X]
  -- the generator
  obtain ⟨S, L, Oa, Oq, o, l, ta, tq, hO, hSdef, hLdef, hSm, hSs, ho0, hSo, how, hLm, hLL, hl0, hLc,
    hlw, hG, hQL⟩ := h𝒞.exists_generator hp hJ hθ hθ1 hμ0 hI hc0 hs.bounded hs.isSelfAdjoint
      hs.mul_low hr0 hs.shift_le hs.shift_large hs.shift_empty hs.shift_mem hvw hvw' hrw hrw' hA0 hA
      hA0 hA hs.creator_mem hs.creator_mul hs.mul_creator hk0 hs.creator_column hs.creator_weight
      hu0
  obtain ⟨E, t, z, hEdef, hEm, hEc, hLE, htw, hz0, hzw, hz⟩ := hO.exists_difference h𝒞 hp hC hθ1
    hμ0 hI hδ hδ1 (by linarith) hs.bounded hs.isSelfAdjoint hs.mul_low hr0 hs.shift_le
    hs.shift_large hs.shift_mem hvw hvw' hrw hA0 hA32 hA0 hA32 hs.creator_mem hs.creator_mul
    hs.mul_creator hk0
    hs.creator_weight hu0 hs.graded hs.creator_graded
  have hlow0 : lowCut h I Λ ∅ = 1 := by
    refine ContinuousLinearMap.ext fun ψ ↦ lp.ext (funext fun x ↦ ?_)
    refine lowCut_apply_of_mem (hp.mem_a ∅ ?_) ψ
    funext b
    have h1 : ¬I b ⊆ ∅ := fun h0 ↦ Finset.not_nonempty_empty ((hI b).mono h0)
    rw [energyLabel, energyLabel, ite_eq_right h1, ite_eq_right h1]
  have hK0 : K ∅ = 0 := by have h1 := hs.mul_creator ∅; rwa [hlow0, one_mul] at h1
  have hlin0 : ∀ (p : 𝔼 → κ) (Sm' : Finset 𝔼 → Prop) (W O : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ]
      ConfigL2 𝔼 κ), linearTermAt h I p Sm' W O ∅ = 0 := fun p Sm' W O ↦ by
    refine Finset.sum_eq_zero fun X _ ↦ Finset.sum_eq_zero fun Y _ ↦ ite_eq_right fun h0 ↦ ?_
    have h1 := h0.2.1.mono (Finset.inter_subset_left.trans (Finset.subset_union_left (s₂ := Y)))
    rw [h0.1] at h1
    exact Finset.not_nonempty_empty h1
  have hL0 : L ∅ = 0 := by rw [hLdef, pairTerms, hlin0, hlin0, add_zero]
  -- the interaction with the differences
  let W := withShift h I q V d
  have hWb := hs.isBoundedFamily_withShift h𝒞 hp hJ hμ0
  have hWm : ∀ X, W X ∈ 𝒞 X := hWb.mem
  have hWs : ∀ X, IsSelfAdjoint (W X) := fun X ↦ (hs.isSelfAdjoint X).add
    (IsSelfAdjoint.smul (Complex.conj_ofReal _) (isSelfAdjoint_cut _))
  have hWw : HasWeight c (fun X ↦ v X + r X) (A + A) := hvw.add hrw
  -- the pairs of creators and terms
  have hpair : ∀ (T : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (y : Finset 𝔼 → ℝ),
      (∀ X, T X ∈ 𝒞 X) → (∀ X, 0 ≤ y X) → (∀ X, T X * lowCut h I Λ X = T X) → T ∅ = 0 →
      (∀ X, HasColumn (energyLabel h I X) 1 (T X) fun _ ↦ y X * J) →
        IsBoundedFamily h I J 𝒞 (fun X ↦ T X + star (T X)) fun X ↦ 2 * (3 / 2 * y X) := by
    intro T y hTm hy hTL hT0 hTc
    refine ⟨fun X ↦ Submodule.add_mem _ (hTm X) (h𝒞.star_mem X _ (hTm X)), fun X ↦ by
      have := hy X; positivity, fun X ↦ ?_⟩
    have h1 := hp.hasColumn_star (fun h0 ↦ by
        rcases h0 with h0 | h0
        exacts [by rw [h0, hT0], h𝒞.eq_zero X h0 _ (hTm X)]) (hTL X)
      (mul_nonneg (hy X) hJ.le) (hTc X)
    refine HasColumn.toEnergy hJ.le (by have := hy X; positivity)
      ((HasColumn.add (hTc X) h1 fun _ ↦ zero_le_one).mono fun _ ↦ le_of_eq (by ring))
  have hKb := hpair K k hs.creator_mem hk0 hs.creator_mul hK0 hs.creator_column
  have hLb := hpair L l hLm hl0 hLL hL0 hLc
  -- the conjugation
  have hs24 : 24 * u / θ = 24 * (x * δ ^ 2) := by rw [mul_div_assoc, hu1]
  have hsu : u ≤ u / θ := by rw [le_div_iff₀ hθ]; nlinarith
  obtain ⟨T₁, T₂, τ₀, q₀, hQb, hQs, hqw, hTb, hTs, hτw, hT₁, hT₂, hU, hinv⟩ :=
    PatternGap.exists_conjugation (W := W) (K := K) (L := L) (S := S) (o := o)
      (k := fun X ↦ 3 / 2 * k X) (l := fun X ↦ 3 / 2 * l X) (s := 24 * u / θ) (δ := δ)
      h𝒞.toIsLocalSpace hJ hWb hWs hWw (by positivity) (by linarith) hKb
      (fun X ↦ mul_nonneg (by norm_num) (hk0 X))
      ((hs.creator_weight.const_mul (r := 3 / 2) (by norm_num)).mono
        (fun X ↦ mul_nonneg (by norm_num) (hk0 X)) le_rfl (by
          rw [mul_div_assoc]; linarith)) hLb (fun X ↦ mul_nonneg (by norm_num) (hl0 X))
      ((hlw.const_mul (r := 3 / 2) (by norm_num)).mono
        (fun X ↦ mul_nonneg (by norm_num) (hl0 X)) le_rfl (by
          rw [mul_div_assoc]; linarith)) hSm hSs ho0 hSo how (by positivity) hG hδ hδ1 (by linarith)
      (by rw [hs24]; nlinarith)
  have hmax : ∀ l : B → ℝ, 0 ≤ max (labelEnergy l) J := fun l ↦ hJ.le.trans (le_max_right _ _)
  have hSmono := hp.small_mono
  -- the difference of the generator and its conjugate
  have hst0 : ∀ X, 0 ≤ ∑ b, t X b := fun X ↦ Finset.sum_nonneg fun b _ ↦ (hEc X).nonneg b
  let go : Finset 𝔼 → ℝ := fun X ↦ 12 * (∑ b, t X b) / μ
  have hgo0 : ∀ X, 0 ≤ go X := fun X ↦ by have := hst0 X; positivity
  have hSδ : ∀ X, Sm X → HasRaise h I J X (S X - conj C (S X)) (m * go X) := fun X hX ↦ by
    have h1 := (hEc X).hasRaise (hLE X) hJ (fun x hx ↦ hp.gap_small X x hX hx) fun x ↦
      hp.cap_small X x hX
    have h2 := hC.hasRaise hp hJ hX (by have := hst0 X; positivity) h1
    have h3 : S X - conj C (S X) = (E X - star (E X)) - conj C (E X - star (E X)) := by
      have h4 : E X = Oq X - conj C (Oa X) := by rw [hEdef X, ite_eq_left hX]
      have h5 : conj C (E X) = conj C (Oq X) - Oa X := by
        rw [h4, conj_sub, hC.conj_conj X _ (hO.mem_a X)]
      rw [conj_sub, conj_star, h5, h4, hSdef]
      simp only [pairGenerator, conj_add, conj_sub, conj_star, star_sub]
      abel
    rw [h3]
    refine (h1.sub' h2).mono hJ (le_of_eq ?_)
    simp only [go]
    rw [hm]
    field_simp
    ring
  have hGS := hC.isGradedRaise hp hJ hm0.le hSm ho0 hSo hgo0 hSδ
  have hosw : HasWeight (c - δ) (fun X ↦ 3 * o X + go X) (600 * (x * δ)) := fun e ↦ by
    have h1 : HasWeight (c - δ) (fun X ↦ ∑ b, t X b) (44 * (m * (u * J / δ))) := htw
    have h2 := ((how.mono ho0 (by linarith : c - δ ≤ c) le_rfl).const_mul (r := 3)
      (by norm_num)).add (h1.const_mul (r := 12 / μ) (by positivity))
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun X _ ↦ ?_)) ((h2 e).trans ?_)
    · simp only [go]; ring
    · have h3 : 12 / μ * (44 * (m * (u * J / δ))) = 528 * (u / δ) := by
        rw [hm]; field_simp; ring
      rw [h3, hs24]
      have h4 : x * δ ^ 2 ≤ x * δ := mul_le_mul_of_nonneg_left hδ2 hx0
      linarith
  -- the interaction
  have hWδ := hs.withShift_graded hC hJ
  have hGW := hC.isGradedFamily hp hJ hm0.le hWb
    (fun X ↦ add_nonneg (hv0 X) (mul_nonneg zero_le_two (hr0 X))) hWδ
  have hWhw : HasWeight c (fun X ↦ 2 * (v X + r X) + (v X + 2 * r X)) (7 * A) := fun e ↦ by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun X _ ↦ ?_))
      ((((hvw.add hrw).const_mul (r := 2) zero_le_two).add
        (hvw.add (hrw.const_mul (r := 2) zero_le_two))) e |>.trans (le_of_eq (by ring)))
    ring
  have hGc := hGW.comm hGS h𝒞.toIsLocalSpace hJ hm0.le hC.star_mul_self
  let g₀ : Finset 𝔼 → ℝ := fun Z ↦ 12 * commSize (fun X ↦ 3 * o X + go X)
    (fun X ↦ 2 * (v X + r X) + (v X + 2 * r X)) Z
  have hg₀0 : ∀ Z, 0 ≤ g₀ Z := hGc.bounded.nonneg
  have hg₀w : HasWeight (c - 2 * δ) g₀ (3150 * x) := by
    have h1 := (hasWeight_commSize (c := c - δ) (by linarith) hδ hGS.nonneg hGW.bounded.nonneg hosw
      (hWhw.mono hGW.bounded.nonneg (by linarith) le_rfl) (by positivity)
        (by positivity)).const_mul (r := 12) (by norm_num)
    rw [show c - δ - δ = c - 2 * δ by ring] at h1
    refine h1.mono hg₀0 le_rfl ?_
    have h2 : 12 * (2 * (600 * (x * δ)) * (7 * A) / δ) = 100800 * (x * A) := by field_simp; ring
    rw [h2]
    nlinarith [mul_le_mul_of_nonneg_left hA32 hx0]
  -- the terms `L`
  have hLδ : ∀ X, Sm X → HasEnergyColumn h I J X ((L X + star (L X)) -
      conj C (L X + star (L X))) (m * (6 * z X / μ)) := fun X hX ↦ by
    set Y := linearTermAt h I q Sm (fromShift h I q V d) Oq X -
      conj C (linearTermAt h I a (fun _ ↦ True) (withShift h I q V d) Oa X) with hY
    have hlam : linearTermAt h I a (fun _ ↦ True) (withShift h I q V d) Oa X ∈ 𝒞 X := by
      refine Submodule.sum_mem _ fun X' _ ↦ Submodule.sum_mem _ fun Y' _ ↦ ?_
      split_ifs with h1
      · obtain ⟨rfl, h2, -⟩ := h1
        refine h𝒞.mul_vacCut_mem a ?_
        rw [Finset.union_comm]
        exact h𝒞.mul_mem Y' X' (by rwa [Finset.inter_comm]) _ (hWm Y') _ (hO.mem_a X')
      · exact Submodule.zero_mem _
    have h1 : L X - conj C (L X) = Y - conj C Y := by
      have h2 : L X = linearTermAt h I a (fun _ ↦ True) (withShift h I q V d) Oa X +
        linearTermAt h I q Sm (fromShift h I q V d) Oq X := by rw [hLdef]; rfl
      rw [h2, hY, conj_add, conj_sub, hC.conj_conj X _ hlam]
      abel
    have h2 := HasColumn.add (hz X hX) ((hC.hasColumn_const hX (hz X hX)).smul (-1))
      fun _ ↦ zero_le_one
    rw [neg_one_smul, ← sub_eq_add_neg, ← h1] at h2
    have h3 : HasColumn (energyLabel h I X) 1 (L X - conj C (L X)) fun _ ↦ 2 * z X :=
      h2.mono fun _ ↦ le_of_eq (by rw [norm_neg, norm_one]; ring)
    refine HasColumn.toEnergy hJ.le (by have := hz0 X; positivity) ((hC.hasColumn_pair hp hX
      (fun h0 ↦ by
        rcases h0 with h0 | h0
        exacts [by rw [h0, hL0], h𝒞.eq_zero X h0 _ (hLm X)])
      (hLL X) (mul_nonneg zero_le_two (hz0 X)) h3).mono fun _ ↦
        le_of_eq ?_)
    rw [hm]; field_simp; ring
  have hKδ : ∀ X, Sm X → HasEnergyColumn h I J X ((K X + star (K X)) -
      conj C (K X + star (K X))) (m * (3 * k X)) := fun X hX ↦ by
    exact HasColumn.toEnergy hJ.le (by have := hk0 X; positivity) ((hC.hasColumn_pair hp hX
      (fun h0 ↦ by
        rcases h0 with h0 | h0
        exacts [by rw [h0, hK0], h𝒞.eq_zero X h0 _ (hs.creator_mem X)])
      (hs.creator_mul X) (mul_nonneg hm0.le (mul_nonneg (hk0 X) hJ.le))
        (hs.creator_graded X hX)).mono fun _ ↦ le_of_eq (by ring))
  -- the terms of first order
  let Q := firstOrder S W L
  let g₁ : Finset 𝔼 → ℝ := fun X ↦ g₀ X + 6 * z X / μ
  have hz6 : ∀ X, 0 ≤ 6 * z X / μ := fun X ↦ by have := hz0 X; positivity
  have hg₁0 : ∀ X, 0 ≤ g₁ X := fun X ↦ add_nonneg (hg₀0 X) (hz6 X)
  have hzw' : HasWeight (c - 2 * δ) (fun X ↦ 6 * z X / μ) (78 * x) := fun e ↦ by
    have h1 := (hzw.mono hz0 (by linarith : c - 2 * δ ≤ c - δ) le_rfl).const_mul (r := 6 / μ)
      (by positivity)
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun X _ ↦ by ring)) ((h1 e).trans ?_)
    have h3 : 6 / μ * (13 * (m * (u * J / δ))) = 78 * (u / δ) := by rw [hm]; field_simp; ring
    rw [h3]
    have h4 : x * δ ≤ x := mul_le_of_le_one_right hx0 hδ1
    linarith
  have hg₁w : HasWeight (c - 2 * δ) g₁ (3228 * x) := fun e ↦
    ((hg₀w.add hzw') e).trans (le_of_eq (by ring))
  have hQδ : ∀ X, Sm X → HasEnergyColumn h I J X (Q X - conj C (Q X)) (m * g₁ X) := fun X hX ↦ by
    have h1 : commFamily (trunc Sm S) (trunc Sm W) X = commFamily S W X :=
      iterate_commFamily_trunc hSmono 1 X hX
    have h2 : HasEnergyColumn h I J X (commFamily S W X - conj C (commFamily S W X))
        (m * g₀ X) := by
      rw [← h1]; exact hGc.bounded_sub.column X
    have h3 : Q X - conj C (Q X) = (commFamily S W X - conj C (commFamily S W X)) +
        ((L X + star (L X)) - conj C (L X + star (L X))) := by
      change commFamily S W X + (L X + star (L X)) -
        conj C (commFamily S W X + (L X + star (L X))) = _
      rw [conj_add]; abel
    rw [h3]
    exact (HasColumn.add h2 (hLδ X hX) fun _ ↦ zero_le_one).mono fun l ↦
      le_of_eq (by simp only [g₁, g₀]; ring)
  have hq₀0 := hQb.nonneg
  have h16 : 16 * (24 * u / θ) / δ = 384 * (x * δ) := by
    rw [hs24]; field_simp; ring
  have hxδx : x * δ ≤ x := mul_le_of_le_one_right hx0 hδ1
  have hqw' : HasWeight (c - 2 * δ) q₀ (384 * x) :=
    hqw.mono hq₀0 (by linarith) (by rw [h16]; linarith)
  -- the beginning of the first series
  have hkw2 : HasWeight (c - 2 * δ) k x := hs.creator_weight.mono hk0 (by linarith) hu3
  have hYb : IsBoundedFamily h I J 𝒞 (firstOrderSub S W K L) fun X ↦ q₀ X + 3 * k X :=
    ⟨fun X ↦ Submodule.sub_mem _ (hQb.mem X) (hKb.mem X), fun X ↦
      add_nonneg (hq₀0 X) (mul_nonneg (by norm_num) (hk0 X)), fun X ↦ by
      have h1 := HasColumn.add (hQb.column X) (HasColumn.smul (hKb.column X) (-1))
        fun _ ↦ zero_le_one
      rw [neg_one_smul, ← sub_eq_add_neg] at h1
      exact h1.mono fun l ↦ le_of_eq (by rw [norm_neg, norm_one]; ring)⟩
  have hYδ : ∀ X, Sm X → HasEnergyColumn h I J X (firstOrderSub S W K L X -
      conj C (firstOrderSub S W K L X)) (m * (g₁ X + 3 * k X)) := fun X hX ↦ by
    have h1 := HasColumn.add (hQδ X hX) (HasColumn.smul (hKδ X hX) (-1)) fun _ ↦ zero_le_one
    rw [neg_one_smul, ← sub_eq_add_neg] at h1
    have h3 : firstOrderSub S W K L X - conj C (firstOrderSub S W K L X) =
        (Q X - conj C (Q X)) - ((K X + star (K X)) - conj C (K X + star (K X))) := by
      change Q X - (K X + star (K X)) - conj C (Q X - (K X + star (K X))) = _
      rw [conj_sub]; abel
    rw [h3]
    exact h1.mono fun l ↦ le_of_eq (by rw [norm_neg, norm_one]; ring)
  have hk3 : ∀ X, 0 ≤ 3 * k X := fun X ↦ mul_nonneg (by norm_num) (hk0 X)
  have hGY := hC.isGradedFamily hp hJ hm0.le hYb (fun X ↦ add_nonneg (hg₁0 X) (hk3 X)) hYδ
  have hKb' : IsBoundedFamily h I J 𝒞 (fun X ↦ K X + star (K X)) fun X ↦ 3 * k X :=
    ⟨hKb.mem, hk3, fun X ↦ (hKb.column X).mono fun l ↦ le_of_eq (by ring)⟩
  have hGK := hC.isGradedFamily hp hJ hm0.le hKb' hk3 hKδ
  have hYhw : HasWeight (c - 2 * δ) (fun X ↦ 2 * (q₀ X + 3 * k X) + (g₁ X + 3 * k X))
      (4010 * x) := fun e ↦ by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun X _ ↦ ?_))
      ((((hqw'.const_mul (r := 2) zero_le_two).add hg₁w).add
        (hkw2.const_mul (r := 9) (by norm_num))) e |>.trans ?_)
    · ring
    · linarith
  have hKhw : HasWeight (c - 2 * δ) (fun X ↦ 2 * (3 * k X) + 3 * k X) (9 * x) := fun e ↦ by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun X _ ↦ ?_))
      ((hkw2.const_mul (r := 9) (by norm_num)) e)
    ring
  have hosw' : HasWeight (c - 2 * δ) (fun X ↦ 3 * o X + go X) (600 * (x * δ)) :=
    hosw.mono hGS.nonneg (by linarith) le_rfl
  have he24 : 24 * Real.exp 1 * (600 * (x * δ)) / δ = Real.exp 1 * (14400 * x) := by
    field_simp; ring
  have he48 : ∀ y, 48 * Real.exp 1 * (600 * (x * δ)) / δ * y = Real.exp 1 * (28800 * (x * y)) :=
    fun y ↦ by field_simp; ring
  have hsmall : 24 * Real.exp 1 * (600 * (x * δ)) / δ ≤ 1 / 2 := by
    rw [he24]
    calc _ ≤ 2.72 * (14400 * x) := mul_le_mul_of_nonneg_right he (by positivity)
      _ ≤ _ := by linarith
  have hsmall' := hsmall
  obtain ⟨w₁, hw₁0, hw₁w, hw₁⟩ := hGY.exists_sub_of_hasSum hGS h𝒞.toIsLocalSpace hJ hm0.le
    hC.star_mul_self hSmono (by linarith : δ ≤ c - 2 * δ) hδ hosw' hYhw (by positivity)
    (by positivity) hsmall (z := fun n ↦ (((n + 1).factorial : ℝ)⁻¹ : ℂ)) (fun n ↦ by
      rw [← Complex.ofReal_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact inv_anti₀ (by positivity) (by exact_mod_cast Nat.factorial_le (Nat.le_succ n))) hT₁
  obtain ⟨w₂, hw₂0, hw₂w, hw₂⟩ := hGK.exists_sub_of_hasSum hGS h𝒞.toIsLocalSpace hJ hm0.le
    hC.star_mul_self hSmono (by linarith : δ ≤ c - 2 * δ) hδ hosw' hKhw (by positivity)
    (by positivity) hsmall' (z := fun n ↦ ((n.factorial : ℝ)⁻¹ : ℂ)) (fun n ↦ by
      rw [← Complex.ofReal_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]) hT₂
  rw [show c - 2 * δ - δ = c - 3 * δ by ring, he48] at hw₁w hw₂w
  have hempty : ∀ (F : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (n : ℕ),
      (commFamily S)^[n + 1] F ∅ = 0 := fun F n ↦ by
    rw [Function.iterate_succ_apply']
    refine Finset.sum_eq_zero fun X _ ↦ Finset.sum_eq_zero fun Y _ ↦ ite_eq_right fun h0 ↦ ?_
    have h1 := h0.2.mono (Finset.inter_subset_left.trans (Finset.subset_union_left (s₂ := Y)))
    rw [h0.1] at h1
    exact Finset.not_nonempty_empty h1
  have hτ₀0 := hTb.nonneg
  refine ⟨exp (∑ X, S X), Q, fun X ↦ T₁ X + T₂ X, fun X ↦ q₀ X + g₁ X,
    fun X ↦ τ₀ X + (w₁ X + w₂ X),
    ⟨hQb.mem, fun X ↦ add_nonneg (hq₀0 X) (hg₁0 X), fun X ↦ (hQb.column X).mono fun l ↦
      mul_le_mul_of_nonneg_right (by linarith [hg₁0 X]) (hmax l)⟩, hQs, hQL,
    fun X hX ↦ (hQδ X hX).mono fun l ↦ mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith [hq₀0 X]) hm0.le) (hmax l), fun e ↦ ?_,
    ⟨hTb.mem, fun X ↦ add_nonneg (hτ₀0 X) (add_nonneg (hw₁0 X) (hw₂0 X)), fun X ↦
      (hTb.column X).mono fun l ↦ mul_le_mul_of_nonneg_right
        (by linarith [hw₁0 X, hw₂0 X]) (hmax l)⟩, hTs, ?_, fun X hX ↦ ?_, fun e ↦ ?_, hU, hinv, ?_⟩
  · refine (((hqw'.add hg₁w).mono (fun X ↦ add_nonneg (hq₀0 X) (hg₁0 X))
      (by linarith : c - 3 * δ ≤ c - 2 * δ) le_rfl) e).trans ?_
    linarith
  · have h1 : T₁ ∅ = 0 := (hT₁ ∅).unique (by simp only [hempty, smul_zero]; exact hasSum_zero)
    have h2 : T₂ ∅ = 0 := (hT₂ ∅).unique (by simp only [hempty, smul_zero]; exact hasSum_zero)
    change T₁ ∅ + T₂ ∅ = 0
    rw [h1, h2, add_zero]
  · have h1 := HasColumn.add (hw₁ X hX) (hw₂ X hX) fun _ ↦ zero_le_one
    have h3 : T₁ X + T₂ X - conj C (T₁ X + T₂ X) =
        (T₁ X - conj C (T₁ X)) + (T₂ X - conj C (T₂ X)) := by rw [conj_add]; abel
    rw [h3]
    refine h1.mono fun l ↦ ?_
    rw [← add_mul, ← mul_add]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith [hτ₀0 X]) hm0.le) (hmax l)
  · refine (((hτw.mono hτ₀0 (by linarith : c - 3 * δ ≤ c - 2 * δ) le_rfl).add
      (hw₁w.add hw₂w)) e).trans ?_
    rw [hs24]
    exact secondOrder_size hx0 hδ hδ1
  · have h1 := quasi_size hx0 hδ hδ1 hu
    rw [← hs24] at h1
    exact exp_locality h𝒞.toIsLocalSpace hJ hSm hSs ho0 hSo hc hδ how (by positivity) h1

end Step

end PatternGap

end LGT

end
