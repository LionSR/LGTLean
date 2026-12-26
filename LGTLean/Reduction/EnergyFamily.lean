/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SchriefferWolff.AdjointSeries
import LGTLean.Reduction.EnergyEquation

/-!
# Families of local operators and their iterated commutators

A family of operators `V_X`, one for every set `X` of sites, has the size `a` with the weight `c`
(`LGT.PatternGap.HasWeight`) if `∑_{X ∋ e} e^{c |X|} v_X ≤ a` for every site `e`, where `v_X` bounds
`V_X` relative to the energy (`LGT.PatternGap.IsBoundedFamily`). The commutator of two families is a
family (`LGT.PatternGap.commFamily`), with a part of the weight lost
(`LGT.PatternGap.hasWeight_commSize`). After `n` commutators with the same family the loss can be
divided among them, so that the factorial of the exponential series compensates for it
(`LGT.PatternGap.exists_adjoint_series`).

The file mentions no gauge theory and belongs in QICLean.
-/

open ManyBody LGT.FluxTail LGT.ProductVacuum Filter Topology
open scoped lp

noncomputable section

namespace LGT

namespace PatternGap

/-! ### Weights -/

section Weight

variable {𝔼 : Type*} [Fintype 𝔼] [DecidableEq 𝔼]

/-- `∑_{X ∋ e} e^{c |X|} v_X ≤ a` for every site `e`. -/
def HasWeight (c : ℝ) (v : Finset 𝔼 → ℝ) (a : ℝ) : Prop :=
  ∀ e, ∑ X with e ∈ X, Real.exp (c * X.card) * v X ≤ a

theorem HasWeight.mono {c c' a a' : ℝ} {v : Finset 𝔼 → ℝ} (h : HasWeight c v a)
    (hv : ∀ X, 0 ≤ v X) (hc : c' ≤ c) (ha : a ≤ a') : HasWeight c' v a' := fun e ↦ by
  refine (Finset.sum_le_sum fun X _ ↦ mul_le_mul_of_nonneg_right ?_ (hv X)).trans ((h e).trans ha)
  exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _))

theorem HasWeight.of_le {c a : ℝ} {v v' : Finset 𝔼 → ℝ} (h : HasWeight c v a)
    (hv : ∀ X, v' X ≤ v X) : HasWeight c v' a := fun e ↦
  (Finset.sum_le_sum fun X _ ↦ mul_le_mul_of_nonneg_left (hv X) (Real.exp_pos _).le).trans (h e)

theorem HasWeight.add {c a a' : ℝ} {v v' : Finset 𝔼 → ℝ} (h : HasWeight c v a)
    (h' : HasWeight c v' a') : HasWeight c (fun X ↦ v X + v' X) (a + a') := fun e ↦ by
  simp only [mul_add, Finset.sum_add_distrib]
  exact add_le_add (h e) (h' e)

theorem HasWeight.const_mul {c a : ℝ} {v : Finset 𝔼 → ℝ} (h : HasWeight c v a) {r : ℝ}
    (hr : 0 ≤ r) : HasWeight c (fun X ↦ r * v X) (r * a) := fun e ↦ by
  simp only [mul_left_comm _ r]
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (h e) hr

/-- A part of the weight pays for the number of the sites. -/
theorem HasWeight.card_mul {c a δ : ℝ} {v : Finset 𝔼 → ℝ} (h : HasWeight c v a)
    (hv : ∀ X, 0 ≤ v X) (hδ : 0 < δ) :
    HasWeight (c - δ) (fun X ↦ X.card * v X) (a / δ) := fun e ↦ by
  rw [le_div_iff₀ hδ, Finset.sum_mul]
  refine (Finset.sum_le_sum fun X _ ↦ ?_).trans (h e)
  have h1 : δ * X.card ≤ Real.exp (δ * X.card) := by
    linarith [Real.add_one_le_exp (δ * X.card)]
  have h2 : Real.exp (c * X.card) = Real.exp ((c - δ) * X.card) * Real.exp (δ * X.card) := by
    rw [← Real.exp_add]; ring_nf
  rw [h2]
  calc Real.exp ((c - δ) * X.card) * (X.card * v X) * δ
      = Real.exp ((c - δ) * X.card) * (δ * X.card) * v X := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le) (hv X)

/-- The size of the commutator of two families. -/
def commSize (o v : Finset 𝔼 → ℝ) (Z : Finset 𝔼) : ℝ :=
  ∑ X, ∑ Y, if X ∪ Y = Z ∧ (X ∩ Y).Nonempty then o X * v Y else 0

theorem commSize_nonneg {o v : Finset 𝔼 → ℝ} (ho : ∀ X, 0 ≤ o X) (hv : ∀ X, 0 ≤ v X)
    (Z : Finset 𝔼) : 0 ≤ commSize o v Z :=
  Finset.sum_nonneg fun X _ ↦ Finset.sum_nonneg fun Y _ ↦ by
    split_ifs
    exacts [mul_nonneg (ho X) (hv Y), le_rfl]

/-- **The weight of a commutator.** -/
theorem hasWeight_commSize {o v : Finset 𝔼 → ℝ} {c δ s a : ℝ} (hc : 0 ≤ c - δ) (hδ : 0 < δ)
    (ho : ∀ X, 0 ≤ o X) (hv : ∀ X, 0 ≤ v X) (hs : HasWeight c o s) (ha : HasWeight c v a)
    (hs0 : 0 ≤ s) (ha0 : 0 ≤ a) : HasWeight (c - δ) (commSize o v) (2 * s * a / δ) := by
  intro e
  let E : Finset 𝔼 → ℝ := fun X ↦ Real.exp ((c - δ) * X.card)
  have hE : ∀ X, 0 < E X := fun X ↦ Real.exp_pos _
  have hEu : ∀ X Y, E (X ∪ Y) ≤ E X * E Y := fun X Y ↦ by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast Finset.card_union_le X Y) hc
  -- one of the two families contains the site
  have key : ∀ {f g : Finset 𝔼 → ℝ} {m n : ℝ}, (∀ X, 0 ≤ f X) → (∀ X, 0 ≤ g X) →
      HasWeight c f m → HasWeight c g n → 0 ≤ n →
        ∑ X, ∑ Y, (if e ∈ X ∧ (X ∩ Y).Nonempty then E X * E Y * (f X * g Y) else 0) ≤
          m * n / δ := by
    intro f g m n hf hg hm hn hn0
    have h1 : ∀ X, ∑ Y, (if (X ∩ Y).Nonempty then E Y * g Y else 0) ≤ X.card * n := fun X ↦ by
      calc _ ≤ ∑ Y, ∑ x ∈ X, if x ∈ Y then E Y * g Y else 0 := by
            refine Finset.sum_le_sum fun Y _ ↦ ?_
            have h0 : 0 ≤ E Y * g Y := mul_nonneg (hE Y).le (hg Y)
            have h2 : ∀ x ∈ X, 0 ≤ if x ∈ Y then E Y * g Y else 0 := fun x _ ↦ by
              split_ifs
              exacts [h0, le_rfl]
            split_ifs with h3
            · obtain ⟨x, hx⟩ := h3
              refine le_trans ?_ (Finset.single_le_sum h2 (Finset.mem_inter.1 hx).1)
              rw [ite_eq_left (Finset.mem_inter.1 hx).2]
            · exact Finset.sum_nonneg h2
        _ = ∑ x ∈ X, ∑ Y with x ∈ Y, E Y * g Y := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun x _ ↦ (Finset.sum_filter _ _).symm
        _ ≤ ∑ _x ∈ X, n := Finset.sum_le_sum fun x _ ↦
            hn.mono hg (by linarith) le_rfl x
        _ = X.card * n := by rw [Finset.sum_const, nsmul_eq_mul]
    calc _ = ∑ X with e ∈ X, E X * f X * ∑ Y, (if (X ∩ Y).Nonempty then E Y * g Y else 0) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun X _ ↦ ?_
          by_cases hX : e ∈ X
          · rw [ite_eq_left hX, Finset.mul_sum]
            refine Finset.sum_congr rfl fun Y _ ↦ ?_
            by_cases hXY : (X ∩ Y).Nonempty
            · rw [ite_eq_left ⟨hX, hXY⟩, ite_eq_left hXY]; ring
            · rw [ite_eq_right fun h ↦ hXY h.2, ite_eq_right hXY, mul_zero]
          · rw [ite_eq_right hX]
            exact Finset.sum_eq_zero fun Y _ ↦ ite_eq_right fun h ↦ hX h.1
      _ ≤ ∑ X with e ∈ X, E X * (X.card * f X) * n := by
          refine Finset.sum_le_sum fun X _ ↦ ?_
          exact (mul_le_mul_of_nonneg_left (h1 X) (mul_nonneg (hE X).le (hf X))).trans
            (le_of_eq (by ring))
      _ ≤ m / δ * n := by
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right (hm.card_mul hf hδ e) hn0
      _ = _ := by ring
  have h1 : ∑ Z with e ∈ Z, E Z * commSize o v Z =
      ∑ X, ∑ Y, if e ∈ X ∪ Y ∧ (X ∩ Y).Nonempty then E (X ∪ Y) * (o X * v Y) else 0 := by
    simp only [commSize, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun X _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun Y _ ↦ ?_
    rw [Finset.sum_filter]
    rw [Finset.sum_eq_single (X ∪ Y)]
    · by_cases h0 : e ∈ X ∪ Y <;> by_cases h2 : (X ∩ Y).Nonempty <;> simp [h0, h2]
    · intro Z _ hZ
      simp [Ne.symm hZ]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  change ∑ Z with e ∈ Z, E Z * commSize o v Z ≤ _
  rw [h1]
  have h2 : ∀ X Y, (if e ∈ X ∪ Y ∧ (X ∩ Y).Nonempty then E (X ∪ Y) * (o X * v Y) else 0) ≤
      (if e ∈ X ∧ (X ∩ Y).Nonempty then E X * E Y * (o X * v Y) else 0) +
        if e ∈ Y ∧ (Y ∩ X).Nonempty then E Y * E X * (v Y * o X) else 0 := fun X Y ↦ by
    have h3 : 0 ≤ o X * v Y := mul_nonneg (ho X) (hv Y)
    have h4 : 0 ≤ E X * E Y * (o X * v Y) := mul_nonneg (mul_pos (hE X) (hE Y)).le h3
    have h5 : E (X ∪ Y) * (o X * v Y) ≤ E X * E Y * (o X * v Y) :=
      mul_le_mul_of_nonneg_right (hEu X Y) h3
    have h6 : E Y * E X * (v Y * o X) = E X * E Y * (o X * v Y) := by ring
    rw [h6, Finset.inter_comm Y X]
    by_cases hXY : (X ∩ Y).Nonempty <;> by_cases hX : e ∈ X <;> by_cases hY : e ∈ Y <;>
      simp [hXY, hX, hY] <;> linarith
  refine (Finset.sum_le_sum fun X _ ↦ Finset.sum_le_sum fun Y _ ↦ h2 X Y).trans ?_
  simp only [Finset.sum_add_distrib]
  refine (add_le_add (key ho hv hs ha ha0) ?_).trans (le_of_eq (by ring :
    s * a / δ + a * s / δ = 2 * s * a / δ))
  rw [Finset.sum_comm]
  exact key hv ho ha hs hs0

end Weight

/-! ### Families of operators -/

section Family

variable {𝔼 κ B : Type*} [Fintype 𝔼] [DecidableEq 𝔼] [Fintype B] {h : B → (𝔼 → κ) → ℝ}
  {I : B → Finset 𝔼} {J : ℝ} {S V : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
  {o v : Finset 𝔼 → ℝ}

/-- A family of admissible operators in given spaces with bounds relative to the energy. -/
structure IsBoundedFamily (h : B → (𝔼 → κ) → ℝ) (I : B → Finset 𝔼) (J : ℝ)
    (𝒞 : Finset 𝔼 → Submodule ℂ (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ))
    (V : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (v : Finset 𝔼 → ℝ) : Prop where
  /-- The operators are in the given spaces. -/
  mem : ∀ X, V X ∈ 𝒞 X
  /-- The bounds are not negative. -/
  nonneg : ∀ X, 0 ≤ v X
  /-- The bounds. -/
  column : ∀ X, HasEnergyColumn h I J X (V X) (v X)

/-- The spaces of local operators: closed, admissible, and closed under the commutators of sets that
meet; operators of disjoint sets commute. -/
structure IsLocalSpace (h : B → (𝔼 → κ) → ℝ) (I : B → Finset 𝔼)
    (𝒞 : Finset 𝔼 → Submodule ℂ (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)) : Prop where
  isClosed : ∀ X, IsClosed (𝒞 X : Set (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ))
  admissible : ∀ X, ∀ A ∈ 𝒞 X, IsAdmissible h I X A
  star_mem : ∀ X, ∀ A ∈ 𝒞 X, star A ∈ 𝒞 X
  mul_mem : ∀ X Y, (X ∩ Y).Nonempty → ∀ A ∈ 𝒞 X, ∀ A' ∈ 𝒞 Y, A * A' ∈ 𝒞 (X ∪ Y)
  commute : ∀ X Y, ¬(X ∩ Y).Nonempty → ∀ A ∈ 𝒞 X, ∀ A' ∈ 𝒞 Y, Commute A A'

/-- The commutator of two families. -/
def commFamily (S V : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (Z : Finset 𝔼) :
    ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ :=
  ∑ X, ∑ Y, if X ∪ Y = Z ∧ (X ∩ Y).Nonempty then S X * V Y - V Y * S X else 0

/-- The sum of the commutator family is the commutator of the sums. -/
theorem sum_commFamily {𝒞 : Finset 𝔼 → Submodule ℂ (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)}
    (h𝒞 : IsLocalSpace h I 𝒞) (hS : ∀ X, S X ∈ 𝒞 X) (hV : ∀ X, V X ∈ 𝒞 X) :
    ∑ Z, commFamily S V Z = adMap (∑ X, S X) (∑ X, V X) := by
  rw [adMap_apply, Ring.lie_def, Finset.sum_mul_sum, Finset.sum_mul_sum]
  rw [Finset.sum_comm (f := fun Y X ↦ V Y * S X), ← Finset.sum_sub_distrib]
  simp only [commFamily]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun X _ ↦ ?_
  rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun Y _ ↦ ?_
  by_cases hXY : (X ∩ Y).Nonempty
  · rw [Finset.sum_eq_single (X ∪ Y)]
    · rw [ite_eq_left ⟨rfl, hXY⟩]
    · exact fun Z _ hZ ↦ ite_eq_right fun h0 ↦ hZ h0.1.symm
    · exact fun h0 ↦ absurd (Finset.mem_univ _) h0
  · rw [Finset.sum_eq_zero fun Z _ ↦ ite_eq_right fun h0 ↦ hXY h0.2,
      (h𝒞.commute X Y hXY _ (hS X) _ (hV Y)).eq, sub_self]

/-- A bound that holds with every larger constant. -/
theorem HasEnergyColumn.of_forall_pos {X : Finset 𝔼} {A : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
    {f : ℝ → ℝ} {a : ℝ} (hf : Tendsto f (𝓝[>] 0) (𝓝 a))
    (hA : ∀ ε, 0 < ε → HasEnergyColumn h I J X A (f ε)) : HasEnergyColumn h I J X A a :=
  fun l F ↦ ge_of_tendsto (hf.mul_const _)
    (Filter.eventually_of_mem self_mem_nhdsWithin fun ε hε ↦ hA ε hε l F)

theorem HasRaise.mono {X : Finset 𝔼} {A : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {s s' : ℝ}
    (hA : HasRaise h I J X A s) (hJ : 0 < J) (hs : s ≤ s') : HasRaise h I J X A s' where
  column := hA.column.mono fun _ ↦ hs
  energy := hA.energy.mono fun l ↦
    mul_le_mul_of_nonneg_right hs (hJ.le.trans (le_max_right _ _))

/-- **The commutator of a family with a family of bounded raises.** -/
theorem IsBoundedFamily.comm {𝒞 : Finset 𝔼 → Submodule ℂ (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)}
    (h𝒞 : IsLocalSpace h I 𝒞) (hJ : 0 < J) (hV : IsBoundedFamily h I J 𝒞 V v)
    (hS : ∀ X, S X ∈ 𝒞 X) (ho : ∀ X, 0 ≤ o X) (hSo : ∀ X, HasRaise h I J X (S X) (o X)) :
    IsBoundedFamily h I J 𝒞 (commFamily S V) fun Z ↦ 6 * commSize o v Z where
  mem Z := by
    refine Submodule.sum_mem _ fun X _ ↦ Submodule.sum_mem _ fun Y _ ↦ ?_
    by_cases hXY : X ∪ Y = Z ∧ (X ∩ Y).Nonempty
    · rw [ite_eq_left hXY, ← hXY.1]
      refine Submodule.sub_mem _ (h𝒞.mul_mem X Y hXY.2 _ (hS X) _ (hV.mem Y)) ?_
      rw [Finset.union_comm]
      exact h𝒞.mul_mem Y X (by rw [Finset.inter_comm]; exact hXY.2) _ (hV.mem Y) _ (hS X)
    · rw [ite_eq_right hXY]
      exact Submodule.zero_mem _
  nonneg Z := mul_nonneg (by norm_num) (commSize_nonneg ho hV.nonneg Z)
  column Z := by
    have h1 : HasColumn (energyLabel h I Z) 1 (commFamily S V Z) fun l ↦ ∑ X, ∑ Y,
        if X ∪ Y = Z ∧ (X ∩ Y).Nonempty then 6 * o X * v Y * max (labelEnergy l) J else 0 := by
      refine HasColumn.sum (fun _ ↦ zero_le_one) _ fun X _ ↦
        HasColumn.sum (fun _ ↦ zero_le_one) _ fun Y _ ↦ ?_
      by_cases hXY : X ∪ Y = Z ∧ (X ∩ Y).Nonempty
      · simp only [ite_eq_left hXY]
        rw [← hXY.1]
        have h2 : Tendsto (fun ε : ℝ ↦ 6 * (o X + ε) * (v Y + ε)) (𝓝[>] 0)
            (𝓝 (6 * o X * v Y)) := by
          have h3 : Continuous fun ε : ℝ ↦ 6 * (o X + ε) * (v Y + ε) := by fun_prop
          have h4 := h3.tendsto 0
          simp only [add_zero] at h4
          exact h4.mono_left nhdsWithin_le_nhds
        refine HasEnergyColumn.of_forall_pos h2 fun ε hε ↦ ?_
        have h5 : HasEnergyColumn h I J Y (V Y) (v Y + ε) := (hV.column Y).mono fun l ↦
          mul_le_mul_of_nonneg_right (by linarith) (hJ.le.trans (le_max_right _ _))
        exact h5.commutator (h𝒞.admissible Y _ (hV.mem Y)) (by linarith [hV.nonneg Y]) hJ
          ((hSo X).mono hJ (by linarith)) (h𝒞.admissible X _ (hS X)) (by linarith [ho X])
      · simp only [ite_eq_right hXY]
        exact HasColumn.zero fun _ ↦ le_rfl
    refine h1.mono fun l ↦ le_of_eq ?_
    rw [commSize, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun X _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun Y _ ↦ ?_
    split_ifs <;> ring

/-- Iterated commutators, with the loss of the weight divided among them. -/
theorem IsBoundedFamily.exists_iterate
    {𝒞 : Finset 𝔼 → Submodule ℂ (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)}
    (h𝒞 : IsLocalSpace h I 𝒞) (hJ : 0 < J) (hV : IsBoundedFamily h I J 𝒞 V v)
    (hS : ∀ X, S X ∈ 𝒞 X) (ho : ∀ X, 0 ≤ o X) (hSo : ∀ X, HasRaise h I J X (S X) (o X))
    {c δ s a : ℝ} (hc : δ ≤ c) (hδ : 0 < δ) (hs : HasWeight c o s) (ha : HasWeight c v a)
    (hs0 : 0 ≤ s) (ha0 : 0 ≤ a) (n : ℕ) :
    ∃ w : Finset 𝔼 → ℝ, IsBoundedFamily h I J 𝒞 ((commFamily S)^[n] V) w ∧
      ∑ X, (commFamily S)^[n] V X = ((adMap (∑ X, S X)) ^ n) (∑ X, V X) ∧
        HasWeight (c - δ) w ((12 * s * n / δ) ^ n * a) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨v, hV, by simp, by simpa using ha.mono hV.nonneg (by linarith) le_rfl⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set ε := δ / n with hε
  have hε0 : 0 < ε := div_pos hδ hn'
  have key : ∀ j : ℕ, j ≤ n → ∃ w : Finset 𝔼 → ℝ,
      IsBoundedFamily h I J 𝒞 ((commFamily S)^[j] V) w ∧
        ∑ X, (commFamily S)^[j] V X = ((adMap (∑ X, S X)) ^ j) (∑ X, V X) ∧
          HasWeight (c - j * ε) w ((12 * s / ε) ^ j * a) := by
    intro j
    induction j with
    | zero => exact fun _ ↦ ⟨v, hV, by simp, by simpa using ha⟩
    | succ j ih =>
      intro hj
      obtain ⟨w, hW, hWs, hWw⟩ := ih (Nat.le_of_succ_le hj)
      have hjn : ((j : ℝ) + 1) * ε ≤ δ := by
        have h1 : ((j : ℝ) + 1) ≤ n := by exact_mod_cast hj
        calc ((j : ℝ) + 1) * ε ≤ n * ε := mul_le_mul_of_nonneg_right h1 hε0.le
          _ = δ := by rw [hε]; field_simp
      rw [Function.iterate_succ_apply']
      refine ⟨_, hW.comm h𝒞 hJ hS ho hSo, ?_, ?_⟩
      · rw [sum_commFamily h𝒞 hS hW.mem, hWs, pow_succ']; rfl
      · have h1 := (hasWeight_commSize (c := c - j * ε) (δ := ε) (by linarith) hε0 ho hW.nonneg
          (hs.mono ho (by nlinarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]) le_rfl) hWw hs0
          (by positivity)).const_mul (r := 6) (by norm_num)
        refine h1.mono (fun X ↦ mul_nonneg (by norm_num) (commSize_nonneg ho hW.nonneg X))
          (by push_cast; linarith) (le_of_eq ?_)
        rw [pow_succ]
        ring
  obtain ⟨w, h1, h2, h3⟩ := key n le_rfl
  refine ⟨w, h1, h2, ?_⟩
  have h4 : (n : ℝ) * ε = δ := by rw [hε]; field_simp
  have h5 : 12 * s / ε = 12 * s * n / δ := by rw [hε]; field_simp
  rwa [h4, h5] at h3

/-- **A series of iterated commutators is a family.** The coefficients are at most `1 / n!`, and the
series begins with the commutator number one. -/
theorem IsBoundedFamily.exists_adjoint_series
    {𝒞 : Finset 𝔼 → Submodule ℂ (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)}
    (h𝒞 : IsLocalSpace h I 𝒞) (hJ : 0 < J) (hV : IsBoundedFamily h I J 𝒞 V v)
    (hS : ∀ X, S X ∈ 𝒞 X) (ho : ∀ X, 0 ≤ o X) (hSo : ∀ X, HasRaise h I J X (S X) (o X))
    {c δ s a : ℝ} (hc : δ ≤ c) (hδ : 0 < δ) (hs : HasWeight c o s) (ha : HasWeight c v a)
    (hs0 : 0 ≤ s) (ha0 : 0 ≤ a) (hsδ : 12 * Real.exp 1 * s / δ ≤ 1 / 2) {z : ℕ → ℂ}
    (hz : ∀ n, ‖z n‖ ≤ (n.factorial : ℝ)⁻¹) :
    ∃ (W : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (w : Finset 𝔼 → ℝ),
      IsBoundedFamily h I J 𝒞 W w ∧
        (∀ X, HasSum (fun n ↦ z (n + 1) • (commFamily S)^[n + 1] V X) (W X)) ∧
        HasSum (fun n ↦ z (n + 1) • ((adMap (∑ X, S X)) ^ (n + 1)) (∑ X, V X)) (∑ X, W X) ∧
          HasWeight (c - δ) w (24 * Real.exp 1 * s / δ * a) := by
  classical
  set q := 12 * Real.exp 1 * s / δ with hq
  have hq0 : 0 ≤ q := by positivity
  choose w hw hws hww using fun n ↦ hV.exists_iterate h𝒞 hJ hS ho hSo hc hδ hs ha hs0 ha0 n
  -- the empty set does not occur in a commutator
  have hempty : ∀ n, (commFamily S)^[n + 1] V ∅ = 0 := fun n ↦ by
    rw [Function.iterate_succ_apply']
    refine Finset.sum_eq_zero fun X _ ↦ Finset.sum_eq_zero fun Y _ ↦ ite_eq_right fun h0 ↦ ?_
    have h1 := h0.2.mono (Finset.inter_subset_left.trans (Finset.subset_union_left (s₂ := Y)))
    rw [h0.1] at h1
    exact Finset.not_nonempty_empty h1
  let u : ℕ → Finset 𝔼 → ℝ := fun n X ↦ if X = ∅ then 0 else ‖z (n + 1)‖ * w (n + 1) X
  have hu0 : ∀ n X, 0 ≤ u n X := fun n X ↦ by
    simp only [u]
    split_ifs
    exacts [le_rfl, mul_nonneg (norm_nonneg _) ((hw (n + 1)).nonneg X)]
  -- the factorial compensates for the loss
  have hcoef : ∀ n : ℕ, ‖z (n + 1)‖ * ((12 * s * ((n + 1 : ℕ) : ℝ) / δ) ^ (n + 1) * a) ≤
      q ^ (n + 1) * a := fun n ↦ by
    have h1 : ((n + 1 : ℕ) : ℝ) ^ (n + 1) / ((n + 1).factorial : ℝ) ≤ Real.exp 1 ^ (n + 1) := by
      have h2 := Real.pow_div_factorial_le_exp ((n + 1 : ℕ) : ℝ) (Nat.cast_nonneg _) (n + 1)
      rwa [← Real.exp_one_pow] at h2
    have h3 : (0 : ℝ) ≤ (12 * s / δ) ^ (n + 1) := by positivity
    calc _ ≤ ((n + 1).factorial : ℝ)⁻¹ * ((12 * s * ((n + 1 : ℕ) : ℝ) / δ) ^ (n + 1) * a) :=
          mul_le_mul_of_nonneg_right (hz _) (by positivity)
      _ = (12 * s / δ) ^ (n + 1) * (((n + 1 : ℕ) : ℝ) ^ (n + 1) / ((n + 1).factorial : ℝ)) * a := by
          rw [show 12 * s * ((n + 1 : ℕ) : ℝ) / δ = 12 * s / δ * ((n + 1 : ℕ) : ℝ) by ring, mul_pow]
          ring
      _ ≤ (12 * s / δ) ^ (n + 1) * Real.exp 1 ^ (n + 1) * a :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 h3) ha0
      _ = _ := by rw [← mul_pow, hq]; congr 2; ring
  have huw : ∀ n, HasWeight (c - δ) (u n) (q ^ (n + 1) * a) := fun n ↦ by
    refine HasWeight.of_le (v := fun X ↦ ‖z (n + 1)‖ * w (n + 1) X) ?_ fun X ↦ ?_
    · exact fun e ↦ ((hww (n + 1)).const_mul (norm_nonneg _) e).trans (hcoef n)
    · simp only [u]
      split_ifs
      exacts [mul_nonneg (norm_nonneg _) ((hw (n + 1)).nonneg X), le_rfl]
  have hgeo : HasSum (fun n : ℕ ↦ q ^ (n + 1) * a) (q / (1 - q) * a) := by
    have h1 := ((hasSum_geometric_of_lt_one hq0 (by linarith)).mul_left q).mul_right a
    refine (h1.congr_fun fun n ↦ ?_)
    rw [pow_succ']
  -- the bounds of a set are summable
  have husum : ∀ X, Summable fun n ↦ u n X := fun X ↦ by
    rcases X.eq_empty_or_nonempty with rfl | ⟨e, he⟩
    · simp only [u, ite_true]
      exact summable_zero
    · refine Summable.of_nonneg_of_le (fun n ↦ hu0 n X) (fun n ↦ ?_) hgeo.summable
      have h1 := Finset.single_le_sum (f := fun X : Finset 𝔼 ↦
        Real.exp ((c - δ) * X.card) * u n X) (fun X _ ↦ mul_nonneg (Real.exp_pos _).le (hu0 n X))
          (show X ∈ Finset.univ.filter fun X ↦ e ∈ X from
            Finset.mem_filter.2 ⟨Finset.mem_univ X, he⟩)
      refine le_trans ?_ (h1.trans (huw n e))
      exact le_mul_of_one_le_left (hu0 n X)
        (Real.one_le_exp (mul_nonneg (by linarith) (Nat.cast_nonneg _)))
  -- the operators are summable: a crude bound of their norms
  obtain ⟨M, hM0, hM⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ n X,
      ‖(commFamily S)^[n] V X‖ ≤ M ^ n * ∑ Y, ‖V Y‖ := by
    set P : ℝ := ∑ _X : Finset 𝔼, ∑ Y, 2 * ‖S Y‖ with hP
    have hP0 : 0 ≤ P := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun Y _ ↦ by positivity
    refine ⟨P, hP0, fun n ↦ ?_⟩
    induction n with
    | zero =>
      intro X
      rw [pow_zero, one_mul]
      exact Finset.single_le_sum (f := fun Y ↦ ‖V Y‖) (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ X)
    | succ n ih =>
      intro Z
      rw [Function.iterate_succ_apply', commFamily]
      have hN : 0 ≤ P ^ n * ∑ Y, ‖V Y‖ :=
        mul_nonneg (pow_nonneg hP0 _) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
      calc _ ≤ ∑ X, ∑ _Y : Finset 𝔼, 2 * ‖S X‖ * (P ^ n * ∑ Y, ‖V Y‖) := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun X _ ↦
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun Y _ ↦ ?_))
            split_ifs
            · refine (norm_sub_le _ _).trans ((add_le_add (norm_mul_le _ _)
                (norm_mul_le _ _)).trans ?_)
              have h1 := mul_le_mul_of_nonneg_left (ih Y) (norm_nonneg (S X))
              linarith
            · rw [norm_zero]; positivity
        _ = _ := by
            rw [Finset.sum_comm, pow_succ', hP, mul_assoc, Finset.sum_mul]
            exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul _ _ _).symm
  have hWsum : ∀ X, Summable fun n ↦ z (n + 1) • (commFamily S)^[n + 1] V X := fun X ↦ by
    have h1 : Summable fun n : ℕ ↦ M ^ (n + 1) / ((n + 1).factorial : ℝ) * ∑ Y, ‖V Y‖ :=
      ((summable_nat_add_iff 1).2 (Real.summable_pow_div_factorial M)).mul_right _
    refine Summable.of_norm_bounded h1 fun n ↦ ?_
    rw [norm_smul]
    refine (mul_le_mul (hz _) (hM (n + 1) X) (norm_nonneg _) (by positivity)).trans (le_of_eq ?_)
    ring
  refine ⟨fun X ↦ ∑' n, z (n + 1) • (commFamily S)^[n + 1] V X, fun X ↦ ∑' n, u n X,
    ⟨fun X ↦ ?_, fun X ↦ tsum_nonneg fun n ↦ hu0 n X, fun X ↦ ?_⟩,
    fun X ↦ (hWsum X).hasSum, ?_, fun e ↦ ?_⟩
  · exact (h𝒞.isClosed X).mem_of_tendsto (hWsum X).hasSum (Eventually.of_forall fun t ↦
      Submodule.sum_mem _ fun n _ ↦ Submodule.smul_mem _ _ ((hw (n + 1)).mem X))
  · refine HasColumn.of_tendsto (F := atTop)
      (V := fun t : Finset ℕ ↦ ∑ n ∈ t, z (n + 1) • (commFamily S)^[n + 1] V X)
      (W := fun t l ↦ ∑ n ∈ t, u n X * max (labelEnergy l) J) (fun t ↦ ?_) (hWsum X).hasSum
      fun l ↦ (husum X).hasSum.mul_right _
    refine HasColumn.sum (fun _ ↦ zero_le_one) t fun n _ ↦ ?_
    by_cases hX : X = ∅
    · subst hX
      rw [hempty, smul_zero]
      exact HasColumn.zero fun l ↦ mul_nonneg (hu0 n ∅) (hJ.le.trans (le_max_right _ _))
    · refine (HasColumn.smul ((hw (n + 1)).column X) (z (n + 1))).mono fun l ↦ le_of_eq ?_
      simp only [u, ite_eq_right hX]
      ring
  · have h1 := hasSum_sum (s := Finset.univ) fun X _ ↦ (hWsum X).hasSum
    refine h1.congr_fun fun n ↦ ?_
    rw [← Finset.smul_sum, hws]
  · have h1 : HasSum (fun n ↦ ∑ X with e ∈ X, Real.exp ((c - δ) * X.card) * u n X)
        (∑ X with e ∈ X, Real.exp ((c - δ) * X.card) * ∑' n, u n X) :=
      hasSum_sum fun X _ ↦ (husum X).hasSum.mul_left _
    refine (hasSum_le (fun n ↦ huw n e) h1 hgeo).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ ha0
    rw [div_le_iff₀ (by linarith)]
    have h2 : 24 * Real.exp 1 * s / δ = 2 * q := by rw [hq]; ring
    rw [h2]
    nlinarith

end Family

end PatternGap

end LGT

end
