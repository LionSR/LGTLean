/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.KernelForest
import LGTLean.Net.TorusPeierls

/-!
# Order in a spin model of a positive kernel on the torus

Let `K(x, y)` be a kernel on a probability space with a square root and with `∫ K(x, y) dμ(y) = 1`
(`LGT.IsLinkKernel`). On the torus `(ℤ/L)^D`, `4 ∣ L`, `D ≥ 2`, the weight
`W(g) = Π_{(x, y)} K(g_x, g_y)` orders the spins, uniformly in `L` and for all pairs of vertices, if

* `K` is much smaller than its supremum `M` unless both spins are in one of two sets, the same for
  both, and
* the partition function per vertex is at least of the order `M^{D-1}`

(`LGT.IsLinkKernel.kernel_order`). The same holds for a law that is reflection positive and lies
between
`c₁^{L^D} W` and `c₂^{L^D} W` (`LGT.IsReflectedLaw.law_order`). For the kernel of the electric
  energy of a compact group at high
temperature these sets are the neighbourhoods of a central element and of the other central
elements.

## Method

*Reflections.* A reflection through the centres of links exchanges the two sublattices of the torus.
With the three symbols of the spins (first set, neither, second set) reversed on one sublattice, the
law of the symbols is reflection positive in the sense of `LGTLean/Net/TorusReflection.lean`, and a
link is bad there if and only if the symbols of the two spins do not agree or one of them is
"neither". So the theorem of `LGTLean/Net/TorusPeierls.lean` applies.

*The number of bad links.* For a given set of bad links one direction is integrated exactly, line by
line, except for one link of every line; at least half of the bad links are in the other directions.
No configurations with a period have to be considered.

The file mentions no gauge theory and belongs in QICLean.
-/

open MeasureTheory Finset Function

noncomputable section

namespace LGT

variable {D L : ℕ}

/-! ### The links and the reflections of the torus -/

/-- The first end of a link of the torus. -/
abbrev torusSrc (e : (Fin D → ZMod L) × Fin D) : Fin D → ZMod L := e.1

/-- The second end of a link of the torus. -/
abbrev torusDst (e : (Fin D → ZMod L) × Fin D) : Fin D → ZMod L := e.1 + Pi.single e.2 1

/-- The reflection of the vertices as a permutation. -/
def reflectPerm (i : Fin D) (c : ZMod L) : Equiv.Perm (Fin D → ZMod L) :=
  Function.Involutive.toPerm (reflectVertex i c) (reflectVertex_reflectVertex i c)

theorem reflectPerm_apply (i : Fin D) (c : ZMod L) (x : Fin D → ZMod L) :
    reflectPerm i c x = reflectVertex i c x := rfl

theorem reflectVertex_add_single_self (i : Fin D) (c : ZMod L) (x : Fin D → ZMod L) :
    reflectVertex i c (x + Pi.single i 1) + Pi.single i 1 = reflectVertex i c x := by
  funext j
  by_cases hj : j = i
  · subst hj
    simp only [reflectVertex, Pi.add_apply, update_self, Pi.single_eq_same]
    ring
  · simp [reflectVertex, hj]

theorem reflectVertex_add_single_of_ne {i j : Fin D} (h : j ≠ i) (c : ZMod L)
    (x : Fin D → ZMod L) :
    reflectVertex i c (x + Pi.single j 1) = reflectVertex i c x + Pi.single j 1 := by
  funext k
  by_cases hk : k = i
  · subst hk
    simp [reflectVertex, Ne.symm h]
  · simp [reflectVertex, hk]

/-- The reflection of the links. -/
def reflectLink (i : Fin D) (c : ZMod L) (e : (Fin D → ZMod L) × Fin D) :
    (Fin D → ZMod L) × Fin D :=
  if e.2 = i then (reflectVertex i c (e.1 + Pi.single i 1), i) else (reflectVertex i c e.1, e.2)

theorem involutive_reflectLink (i : Fin D) (c : ZMod L) : Involutive (reflectLink i c) := by
  rintro ⟨x, j⟩
  by_cases hj : j = i
  · subst hj
    simp only [reflectLink, ite_true, reflectVertex_add_single_self, reflectVertex_reflectVertex]
  · simp only [reflectLink, hj, ite_false, reflectVertex_reflectVertex]

theorem isLinkReflection_torus [NeZero L] (hL : Even L) (i : Fin D) (c : ZMod L) :
    IsLinkReflection torusSrc torusDst (reflectPerm i c) (involutive_reflectLink i c).toPerm
      (· ∈ halfTorus i c) := by
  obtain ⟨l, hl⟩ := hL
  have hLpos := NeZero.pos L
  have hval : ∀ u : ZMod L, (-u - 1).val = L - 1 - u.val := fun u ↦ by
    have h1 : -u - 1 = ((L - 1 - u.val : ℕ) : ZMod L) := by
      have h2 : u.val + 1 ≤ L := ZMod.val_lt u
      rw [show L - 1 - u.val = L - (u.val + 1) by omega, Nat.cast_sub h2, ZMod.natCast_self,
        Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]
      ring
    rw [h1, ZMod.val_natCast_of_lt (by omega)]
  refine ⟨reflectVertex_reflectVertex i c, fun x ↦ ?_, fun e he ↦ ?_, fun e ↦ ?_⟩
  · change (reflectVertex i c x i - (c + 1)).val < L / 2 ↔ ¬ (x i - (c + 1)).val < L / 2
    have h1 : reflectVertex i c x i - (c + 1) = -(x i - (c + 1)) - 1 := by
      rw [reflectVertex, update_self]
      ring
    have h2 := ZMod.val_lt (x i - (c + 1))
    rw [h1, hval]
    omega
  · obtain ⟨x, j⟩ := e
    change ¬ ((x i - (c + 1)).val < L / 2 ↔ ((x + Pi.single j 1 : Fin D → ZMod L) i -
      (c + 1)).val < L / 2) at he
    have hj : j = i := by
      by_contra hj
      rw [Pi.add_apply, Pi.single_eq_of_ne (Ne.symm hj), add_zero] at he
      exact he Iff.rfl
    subst hj
    rw [Pi.add_apply, Pi.single_eq_same] at he
    set u := x j - (c + 1) with hu
    have h1 : x j + 1 - (c + 1) = u + 1 := by rw [hu]; ring
    rw [h1] at he
    have hu' : ((u.val : ℕ) : ZMod L) = u := ZMod.natCast_zmod_val u
    have hlt := ZMod.val_lt u
    have h2 : 2 * u + 2 = 0 := by
      by_cases hlast : u.val + 1 = L
      · have h3 : u + 1 = 0 := by
          rw [← hu', ← Nat.cast_one, ← Nat.cast_add, hlast, ZMod.natCast_self]
        linear_combination 2 * h3
      · have h3 : (u + 1).val = u.val + 1 := by
          rw [← hu', ← Nat.cast_one, ← Nat.cast_add, ZMod.val_natCast_of_lt (by omega),
            ZMod.val_natCast_of_lt hlt]
        rw [h3] at he
        have h4 : 2 * u.val + 2 = L := by omega
        have h5 : ((2 * u.val + 2 : ℕ) : ZMod L) = 0 := by rw [h4, ZMod.natCast_self]
        push_cast at h5
        rwa [hu'] at h5
    change x + Pi.single j 1 = reflectVertex j c x
    funext k
    by_cases hk : k = j
    · subst hk
      rw [Pi.add_apply, Pi.single_eq_same, reflectVertex, update_self]
      rw [hu] at h2
      linear_combination h2
    · simp [reflectVertex, hk]
  · obtain ⟨x, j⟩ := e
    change ((reflectLink i c (x, j)).1 = reflectVertex i c x ∧
        (reflectLink i c (x, j)).1 + Pi.single (reflectLink i c (x, j)).2 1 =
          reflectVertex i c (x + Pi.single j 1)) ∨
      ((reflectLink i c (x, j)).1 = reflectVertex i c (x + Pi.single j 1) ∧
        (reflectLink i c (x, j)).1 + Pi.single (reflectLink i c (x, j)).2 1 = reflectVertex i c x)
    by_cases hj : j = i
    · subst hj
      refine Or.inr ?_
      simp only [reflectLink, ite_true, reflectVertex_add_single_self, and_self]
    · refine Or.inl ?_
      simp only [reflectLink, hj, ite_false, reflectVertex_add_single_of_ne hj, and_self]

/-- The reflections exchange the two colours of the vertices. -/
theorem colour_reflectVertex [NeZero L] {c : (Fin D → ZMod L) → Bool}
    (hc : ∀ x i, c (x + Pi.single i 1) = !c x) (i : Fin D) (k : ZMod L) (x : Fin D → ZMod L) :
    c (reflectVertex i k x) = !c x := by
  have h1 : ∀ m : ℕ, c (x + Pi.single i (m : ZMod L)) = (c x ^^ decide (m % 2 = 1)) := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      have h2 : x + Pi.single i ((m + 1 : ℕ) : ZMod L) =
          x + Pi.single i (m : ZMod L) + Pi.single i 1 := by
        rw [add_assoc, ← Pi.single_add, Nat.cast_add, Nat.cast_one]
      rw [h2, hc, ih]
      rcases Nat.mod_two_eq_zero_or_one m with h | h
      · have h3 : (m + 1) % 2 = 1 := by omega
        simp [h, h3]
      · have h3 : (m + 1) % 2 = 0 := by omega
        simp [h, h3]
  have h2 : reflectVertex i k x =
      x + Pi.single i ((2 * (k - x i).val + 1 : ℕ) : ZMod L) := by
    funext j
    by_cases hj : j = i
    · subst hj
      rw [reflectVertex, update_self, Pi.add_apply, Pi.single_eq_same]
      push_cast
      rw [ZMod.natCast_zmod_val]
      ring
    · simp [reflectVertex, hj]
  have h3 : (2 * (k - x i).val + 1) % 2 = 1 := by omega
  rw [h2, h1, h3]
  simp

/-! ### The links of a direction -/

/-- The links in the direction `j` that do not close a line. -/
def openLinks [NeZero L] (j : Fin D) : Finset ((Fin D → ZMod L) × Fin D) :=
  univ.filter fun e ↦ e.2 = j ∧ (e.1 j).val + 1 ≠ L

theorem openLinks_forest [NeZero L] (j : Fin D) :
    (∀ e ∈ openLinks (L := L) j, (torusSrc e j).val < (torusDst e j).val) ∧
      Set.InjOn torusDst (openLinks (L := L) j : Set ((Fin D → ZMod L) × Fin D)) := by
  constructor
  · rintro ⟨x, i⟩ he
    obtain ⟨rfl, h⟩ := (mem_filter.1 he).2
    change (x i).val + 1 ≠ L at h
    have h1 := ZMod.val_lt (x i)
    change (x i).val < ((x + Pi.single i 1 : Fin D → ZMod L) i).val
    rw [Pi.add_apply, Pi.single_eq_same]
    have h2 : x i + 1 = (((x i).val + 1 : ℕ) : ZMod L) := by
      rw [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]
    rw [h2, ZMod.val_natCast_of_lt (by omega)]
    omega
  · rintro ⟨x, i⟩ he ⟨x', i'⟩ he' h
    obtain ⟨rfl, -⟩ := (mem_filter.1 (mem_coe.1 he)).2
    obtain ⟨h1, -⟩ := (mem_filter.1 (mem_coe.1 he')).2
    dsimp only at h1
    subst h1
    rw [add_right_cancel (show x + Pi.single i' 1 = x' + Pi.single i' 1 from h)]

/-- The number of the other links. -/
theorem exists_card_sdiff_openLinks [NeZero L] (j : Fin D) :
    ∃ m, #(univ \ openLinks (L := L) j) = (D - 1) * L ^ D + m ∧ m * L ≤ L ^ D := by
  have hcard : Fintype.card (Fin D → ZMod L) = L ^ D := by simp [ZMod.card]
  set A : Finset (Fin D → ZMod L) := univ.filter fun x ↦ (x j).val + 1 = L with hA
  refine ⟨#A, ?_, ?_⟩
  · have h1 : univ \ openLinks (L := L) j =
        (univ : Finset (Fin D → ZMod L)) ×ˢ (univ.erase j) ∪ A ×ˢ {j} := by
      ext ⟨x, i⟩
      simp only [openLinks, mem_sdiff, mem_univ, true_and, mem_filter, mem_union, mem_product,
        mem_erase, mem_singleton, hA, and_true]
      by_cases hi : i = j
      · subst hi
        simp
      · simp [hi]
    rw [h1, card_union_of_disjoint, card_product, card_product, card_singleton, mul_one,
      card_erase_of_mem (mem_univ j), card_univ, card_univ, Fintype.card_fin, hcard, mul_comm]
    rw [Finset.disjoint_left]
    rintro ⟨x, i⟩ h2 h3
    simp only [mem_product, mem_erase, mem_singleton] at h2 h3
    exact h2.2.1 h3.2
  · have h1 : #(A ×ˢ (univ : Finset (ZMod L))) ≤ #(univ : Finset (Fin D → ZMod L)) := by
      refine card_le_card_of_injOn (fun p ↦ update p.1 j p.2) (fun _ _ ↦ mem_coe.2 (mem_univ _)) ?_
      rintro ⟨x, t⟩ hx ⟨x', t'⟩ hx' h
      have h2 : (x j).val + 1 = L := (mem_filter.1 (mem_product.1 (mem_coe.1 hx)).1).2
      have h3 : (x' j).val + 1 = L := (mem_filter.1 (mem_product.1 (mem_coe.1 hx')).1).2
      have h4 : x j = x' j := ZMod.val_injective L (by omega)
      dsimp only at h
      refine Prod.ext (funext fun k ↦ ?_) ?_
      · by_cases hk : k = j
        · rw [hk]
          exact h4
        · have := congrFun h k
          rwa [update_of_ne hk, update_of_ne hk] at this
      · have := congrFun h j
        rwa [update_self, update_self] at this
    rwa [card_product, card_univ, card_univ, ZMod.card, hcard] at h1

/-- A direction can be left out without losing more than half of a set of links. -/
theorem exists_direction [NeZero L] (hD : 2 ≤ D) (B : Finset ((Fin D → ZMod L) × Fin D)) :
    ∃ j : Fin D, #B ≤ 2 * #(B \ openLinks (L := L) j) := by
  by_contra! h
  have h1 : ∀ j, #(B \ openLinks (L := L) j) + #(B.filter fun e ↦ e.2 = j) ≥ #B := fun j ↦ by
    have h2 : B ⊆ (B \ openLinks (L := L) j) ∪ B.filter fun e ↦ e.2 = j := fun e he ↦ by
      by_cases hj : e.2 = j
      · exact mem_union_right _ (mem_filter.2 ⟨he, hj⟩)
      · exact mem_union_left _ (mem_sdiff.2 ⟨he, fun h' ↦ hj (mem_filter.1 h').2.1⟩)
    exact (card_le_card h2).trans (card_union_le _ _)
  have h2 : ∑ j : Fin D, #(B.filter fun e ↦ e.2 = j) = #B :=
    (card_eq_sum_card_fiberwise fun e _ ↦ mem_coe.2 (mem_univ e.2)).symm
  have h3 := add_le_sum (f := fun j : Fin D ↦ #(B.filter fun e ↦ e.2 = j)) (fun _ _ ↦ Nat.zero_le _)
    (mem_univ (⟨0, by omega⟩ : Fin D)) (mem_univ (⟨1, by omega⟩ : Fin D)) (by simp)
  rw [h2] at h3
  have h4 := h ⟨0, by omega⟩
  have h5 := h ⟨1, by omega⟩
  have h6 := h1 ⟨0, by omega⟩
  have h7 := h1 ⟨1, by omega⟩
  omega

/-! ### The theorem -/

section Order

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {K κ : X → X → ℝ}

/-- The symbols of a configuration, reversed on one of the two sublattices. -/
def staggeredSymbols (σ : X → Fin 3) (c : (Fin D → ZMod L) → Bool) (g : (Fin D → ZMod L) → X)
    (x : Fin D → ZMod L) : Fin 3 := if c x then Fin.rev (σ (g x)) else σ (g x)

theorem measurable_staggeredSymbols {σ : X → Fin 3} (hσ : Measurable σ)
    (c : (Fin D → ZMod L) → Bool) : Measurable (staggeredSymbols (X := X) σ c) := by
  refine Measurable.of_eval fun x ↦ ?_
  have h1 : Measurable fun g : (Fin D → ZMod L) → X ↦ σ (g x) := hσ.comp (measurable_pi_apply x)
  simp only [staggeredSymbols]
  split_ifs
  · exact (measurable_from_top (f := Fin.rev)).comp h1
  · exact h1

/-- **A law of the spins** on the torus: a bounded weight that is positive under the reflections
through the centres of the links, without a transformation of the spins. -/
structure IsReflectedLaw [NeZero L] (μ : Measure X) (W : ((Fin D → ZMod L) → X) → ℝ) : Prop where
  measurable : Measurable W
  bounded : ∃ C, ∀ g, |W g| ≤ C
  nonneg : ∀ g, 0 ≤ W g
  reflection : ∀ (i : Fin D) (k : ZMod L) (F : ((Fin D → ZMod L) → X) → ℂ), Measurable F →
    (∃ C, ∀ g, ‖F g‖ ≤ C) → (∀ g g', (∀ x ∈ halfTorus i k, g x = g' x) → F g = F g') →
      ∃ r : ℝ, 0 ≤ r ∧ ∫ g, (W g : ℂ) * (F g * star (F (g ∘ reflectPerm i k)))
        ∂Measure.pi (fun _ : Fin D → ZMod L ↦ μ) = r

/-- **The law of the symbols.** -/
def symbolWeight [NeZero L] (μ : Measure X) [IsProbabilityMeasure μ]
    (W : ((Fin D → ZMod L) → X) → ℝ)
    (σ : X → Fin 3) (c : (Fin D → ZMod L) → Bool) (n : (Fin D → ZMod L) → Fin 3) : ℝ :=
  (∫ g, W g ∂Measure.pi fun _ : Fin D → ZMod L ↦ μ)⁻¹ *
    ∫ g, (staggeredSymbols σ c ⁻¹' {n}).indicator W g
      ∂Measure.pi fun _ : Fin D → ZMod L ↦ μ

variable [NeZero L] {W : ((Fin D → ZMod L) → X) → ℝ} (hW : IsReflectedLaw μ W)
  (hK : IsLinkKernel μ K κ) {σ : X → Fin 3} (hσ : Measurable σ)
  (c : (Fin D → ZMod L) → Bool)

include hK

theorem IsLinkKernel.integrable_kernelWeight :
    Integrable (kernelWeight K torusSrc torusDst)
      (Measure.pi fun _ : Fin D → ZMod L ↦ μ) := by
  obtain ⟨C, hC⟩ := hK.exists_abs_prod_le (V := Fin D → ZMod L)
    (E := (Fin D → ZMod L) × Fin D) torusSrc torusDst univ
  exact Integrable.of_bound (hK.measurable_kernelWeight _ _).aestronglyMeasurable C
    (.of_forall fun g ↦ hC g)

/-- The weight of a positive kernel is a law of this kind. -/
theorem IsLinkKernel.isReflectedLaw (hL : Even L) :
    IsReflectedLaw (D := D) (L := L) μ (kernelWeight K torusSrc torusDst) where
  measurable := hK.measurable_kernelWeight _ _
  bounded := hK.exists_abs_prod_le torusSrc torusDst univ
  nonneg := hK.kernelWeight_nonneg _ _
  reflection i k _ hFm hFb hF := hK.reflection_positive (isLinkReflection_torus hL i k) hFm hFb hF

omit hK

include hW

theorem IsReflectedLaw.integrable : Integrable W (Measure.pi fun _ : Fin D → ZMod L ↦ μ) := by
  obtain ⟨C, hC⟩ := hW.bounded
  exact Integrable.of_bound hW.measurable.aestronglyMeasurable C (.of_forall hC)

include hσ

/-- The mean of a function of the symbols. -/
theorem IsReflectedLaw.sum_symbolWeight {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (h : ((Fin D → ZMod L) → Fin 3) → F) :
    ∑ n, symbolWeight μ W σ c n • h n =
      (∫ g, W g ∂Measure.pi fun _ : Fin D → ZMod L ↦ μ)⁻¹ •
        ∫ g, W g • h (staggeredSymbols σ c g)
          ∂Measure.pi fun _ : Fin D → ZMod L ↦ μ := by
  have hm := measurable_staggeredSymbols (D := D) (L := L) hσ c
  have hi : ∀ n, Integrable
      ((staggeredSymbols σ c ⁻¹' {n}).indicator W)
      (Measure.pi fun _ : Fin D → ZMod L ↦ μ) := fun n ↦
    hW.integrable.indicator (hm (measurableSet_singleton n))
  have h1 : ∀ g, W g • h (staggeredSymbols σ c g) =
      ∑ n, (staggeredSymbols σ c ⁻¹' {n}).indicator W g • h n :=
    fun g ↦ by
      rw [sum_eq_single (staggeredSymbols σ c g)]
      · rw [Set.indicator_of_mem (by rfl)]
      · intro n _ hn
        rw [Set.indicator_of_notMem (s := staggeredSymbols σ c ⁻¹' {n})
          (fun h' ↦ hn (Set.mem_singleton_iff.1 h').symm), zero_smul]
      · exact fun h' ↦ absurd (mem_univ _) h'
  simp only [h1]
  rw [integral_finsetSum _ fun n _ ↦ (hi n).smul_const _, smul_sum]
  refine sum_congr rfl fun n _ ↦ ?_
  rw [integral_smul_const, symbolWeight, mul_smul]

/-- **Reflection positivity of the symbols.** -/
theorem IsReflectedLaw.isTorusReflectionPositive
    (hc : ∀ x i, c (x + Pi.single i 1) = !c x) :
    IsTorusReflectionPositive (N := 2) (symbolWeight (D := D) (L := L) μ W σ c) := by
  intro i k f hf
  have hm := measurable_staggeredSymbols (D := D) (L := L) hσ c
  have h1 : ∀ g : (Fin D → ZMod L) → X, reflectOccupation (N := 2) i k (staggeredSymbols σ c g) =
      staggeredSymbols σ c (g ∘ reflectPerm i k) := fun g ↦ funext fun x ↦ by
    change Fin.rev (staggeredSymbols σ c g (reflectVertex i k x)) = _
    simp only [staggeredSymbols, colour_reflectVertex hc, Function.comp_apply, reflectPerm_apply]
    cases c x <;> simp
  obtain ⟨C, hC⟩ : ∃ C, ∀ n, ‖f n‖ ≤ C := by
    refine ⟨∑ n, ‖f n‖, fun n ↦ ?_⟩
    exact single_le_sum (f := fun n ↦ ‖f n‖) (fun _ _ ↦ norm_nonneg _) (mem_univ n)
  obtain ⟨r, hr, h2⟩ := hW.reflection i k (fun g ↦ f (staggeredSymbols σ c g))
    ((measurable_of_countable f).comp hm) ⟨C, fun g ↦ hC _⟩ fun g g' h ↦ hf _ _ fun x hx ↦ by
      simp only [staggeredSymbols, h x hx]
  have h3 := hW.sum_symbolWeight hσ c fun n ↦ f n * star (f (reflectOccupation i k n))
  simp only [Complex.real_smul, h1] at h3
  have h4 : ∑ n, (symbolWeight μ W σ c n : ℂ) * (f n * star (f (reflectOccupation i k n))) =
      (((∫ g, W g
        ∂Measure.pi fun _ : Fin D → ZMod L ↦ μ)⁻¹ * r : ℝ) : ℂ) := by
    rw [h3, Complex.ofReal_mul]
    congr 1
  rw [h4]
  refine ⟨?_, Complex.ofReal_im _⟩
  rw [Complex.ofReal_re]
  exact mul_nonneg (inv_nonneg.2 (integral_nonneg fun g ↦ hW.nonneg g)) hr

omit hW hσ [IsProbabilityMeasure μ] [MeasurableSpace X] in
/-- A bad link of the symbols, for the kernel. -/
theorem isBadPair_staggeredSymbols (hc : ∀ x i, c (x + Pi.single i 1) = !c x)
    {g : (Fin D → ZMod L) → X} {e : (Fin D → ZMod L) × Fin D}
    (h : e ∈ torusBadLinks (N := 2) (staggeredSymbols σ c g)) :
    IsBadPair (N := 2) (σ (g (torusSrc e))) (Fin.rev (σ (g (torusDst e)))) := by
  have h1 := mem_torusBadLinks.1 h
  simp only [staggeredSymbols, hc] at h1
  cases hx : c e.1
  · simpa [hx] using h1
  · rw [← isBadPair_rev, Fin.rev_rev]
    simpa [hx] using h1

omit hW in
include hK in
/-- **The bad links are rare.** -/
theorem IsLinkKernel.integral_badLinks_le (hL : Even L) (hD : 2 ≤ D)
    (hc : ∀ x i, c (x + Pi.single i 1) = !c x) {M θ : ℝ} (hM : 1 ≤ M) (hKM : ∀ x y, K x y ≤ M)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hbad : ∀ x y, IsBadPair (N := 2) (σ x) (Fin.rev (σ y)) → K x y ≤ θ ^ 2 ^ (D + 1) * M)
    (hML : M ≤ 2 ^ L) :
    ∫ g, kernelWeight K torusSrc torusDst g • Set.indicator
        {n | (L / 2) ^ D ≤ #(torusBadLinks (N := 2) n)} (fun _ ↦ (1 : ℝ)) (staggeredSymbols σ c g)
      ∂Measure.pi (fun _ : Fin D → ZMod L ↦ μ) ≤ (2 ^ (D + 1) * θ * M ^ (D - 1)) ^ L ^ D := by
  classical
  have hm := measurable_staggeredSymbols (D := D) (L := L) hσ c
  have hcard : Fintype.card (Fin D → ZMod L) = L ^ D := by simp [ZMod.card]
  set π := Measure.pi fun _ : Fin D → ZMod L ↦ μ with hπ
  set W : ((Fin D → ZMod L) → X) → ℝ := kernelWeight K torusSrc torusDst with hW
  set f : Finset ((Fin D → ZMod L) × Fin D) → ((Fin D → ZMod L) → X) → ℝ := fun B g ↦
    if torusBadLinks (N := 2) (staggeredSymbols σ c g) = B then 1 else 0 with hf
  have hfm : ∀ B, Measurable (f B) := fun B ↦
    (measurable_of_countable fun n : (Fin D → ZMod L) → Fin 3 ↦
      if torusBadLinks (N := 2) n = B then (1 : ℝ) else 0).comp hm
  have hf0 : ∀ B g, 0 ≤ f B g := fun B g ↦ by
    simp only [hf]
    split_ifs <;> simp
  have hf1 : ∀ B g, f B g ≤ 1 := fun B g ↦ by
    simp only [hf]
    split_ifs <;> simp
  have hWi := hK.integrable_kernelWeight (D := D) (L := L)
  have hfi : ∀ B, Integrable (fun g ↦ f B g * W g) π := fun B ↦
    hWi.bdd_mul (c := 1) (hfm B).aestronglyMeasurable (.of_forall fun g ↦ by
      rw [Real.norm_of_nonneg (hf0 B g)]
      exact hf1 B g)
  set 𝒮 : Finset (Finset ((Fin D → ZMod L) × Fin D)) := univ.filter fun B ↦ (L / 2) ^ D ≤ #B
    with h𝒮
  have hdec : ∀ g, W g • Set.indicator {n | (L / 2) ^ D ≤ #(torusBadLinks (N := 2) n)}
      (fun _ ↦ (1 : ℝ)) (staggeredSymbols σ c g) = ∑ B ∈ 𝒮, f B g * W g := fun g ↦ by
    rw [← sum_mul, smul_eq_mul, mul_comm]
    congr 1
    simp only [hf]
    rw [sum_ite_eq]
    simp [h𝒮, Set.indicator_apply]
  simp only [hdec]
  rw [integral_finsetSum _ fun B _ ↦ hfi B]
  have hone : ∀ B ∈ 𝒮, ∫ g, f B g * W g ∂π ≤ (M ^ (D - 1) * 2 * θ) ^ L ^ D := fun B hB ↦ by
    have hB1 : (L / 2) ^ D ≤ #B := (mem_filter.1 hB).2
    obtain ⟨j, hj⟩ := exists_direction hD B
    obtain ⟨m, hm1, hm2⟩ := exists_card_sdiff_openLinks (L := L) j
    obtain ⟨hF1, hF2⟩ := openLinks_forest (L := L) j
    have h1 := hK.integral_bad_le (src := torusSrc) (dst := torusDst)
      (rk := fun x : Fin D → ZMod L ↦ (x j).val) (T := openLinks j) hF1 hF2 (zero_le_one.trans hM)
      hKM (pow_nonneg hθ0 (2 ^ (D + 1))) (B := B) (hfm B) (hf0 B) (hf1 B) fun g hg e he ↦
        hbad _ _ (isBadPair_staggeredSymbols c hc (by
          have h2 : torusBadLinks (N := 2) (staggeredSymbols σ c g) = B := by
            by_contra h2
            exact hg (by simp only [hf, h2, ite_false])
          rw [h2]
          exact he))
    refine h1.trans ?_
    have h2 : 2 ^ D * (L / 2) ^ D = L ^ D := by
      rw [← mul_pow, Nat.two_mul_div_two_of_even hL]
    have h3 : L ^ D ≤ 2 ^ (D + 1) * #(B \ openLinks (L := L) j) := by
      calc L ^ D = 2 ^ D * (L / 2) ^ D := h2.symm
        _ ≤ 2 ^ D * (2 * #(B \ openLinks (L := L) j)) := Nat.mul_le_mul_left _ (hB1.trans hj)
        _ = _ := by ring
    have h4 : (θ ^ 2 ^ (D + 1)) ^ #(B \ openLinks (L := L) j) ≤ θ ^ L ^ D := by
      rw [← pow_mul]
      exact pow_le_pow_of_le_one hθ0 hθ1 h3
    have h5 : M ^ m ≤ 2 ^ L ^ D := by
      calc M ^ m ≤ (2 ^ L) ^ m := pow_le_pow_left₀ (zero_le_one.trans hM) hML _
        _ = 2 ^ (m * L) := by rw [← pow_mul, mul_comm]
        _ ≤ _ := pow_le_pow_right₀ one_le_two hm2
    rw [hm1, pow_add, pow_mul, mul_pow, mul_pow]
    have h6 : 0 ≤ M := zero_le_one.trans hM
    gcongr
  refine (sum_le_sum hone).trans ?_
  rw [sum_const, nsmul_eq_mul]
  have h7 : (#𝒮 : ℝ) ≤ (2 ^ D) ^ L ^ D := by
    have h8 : #𝒮 ≤ 2 ^ (L ^ D * D) := by
      refine (card_le_univ _).trans_eq ?_
      rw [Fintype.card_finset, Fintype.card_prod, hcard, Fintype.card_fin]
    calc (#𝒮 : ℝ) ≤ ((2 ^ (L ^ D * D) : ℕ) : ℝ) := by exact_mod_cast h8
      _ = _ := by
        push_cast
        rw [mul_comm, pow_mul]
  have h9 : 0 ≤ M := zero_le_one.trans hM
  calc _ ≤ (2 ^ D) ^ L ^ D * (M ^ (D - 1) * 2 * θ) ^ L ^ D := by gcongr
    _ = _ := by
      rw [← mul_pow]
      congr 1
      ring

omit hW in
include hK in
/-- **Order for a law that is comparable with a kernel weight.** The conclusion of
`LGT.IsLinkKernel.kernel_order` for a reflection positive law `W` of the spins with

`c₁^{L^D} Π K(g_x, g_y) ≤ W(g) ≤ c₂^{L^D} Π K(g_x, g_y)`,

if `c₂ 2^{D+1} θ M^{D-1} ≤ r² c₁ v k^D`. For the kernel weight itself `c₁ = c₂ = 1`. -/
theorem IsReflectedLaw.law_order (hW : IsReflectedLaw μ W) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁)
    (hc₂ : 0 ≤ c₂)
    (hW₁ : ∀ g, c₁ ^ L ^ D * kernelWeight K torusSrc torusDst g ≤ W g)
    (hW₂ : ∀ g, W g ≤ c₂ ^ L ^ D * kernelWeight K torusSrc torusDst g) (hL : 4 ∣ L) (hD : 2 ≤ D)
    (hc : ∀ x i, c (x + Pi.single i 1) = !c x) {M θ v k r : ℝ} (hM : 1 ≤ M)
    (hKM : ∀ x y, K x y ≤ M) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hbad : ∀ x y, IsBadPair (N := 2) (σ x) (Fin.rev (σ y)) → K x y ≤ θ ^ 2 ^ (D + 1) * M)
    {S : Set X} (hS : MeasurableSet S) (hv0 : 0 < v) (hv : v ≤ μ.real S) (hk0 : 0 < k)
    (hk : ∀ x ∈ S, ∀ y ∈ S, k ≤ K x y) (hML : M ≤ 2 ^ L) (hr0 : 0 ≤ r)
    (hr1 : 16 * Real.exp 1 * r ≤ 1) (hr : c₂ * (2 ^ (D + 1) * θ * M ^ (D - 1)) ≤ r ^ 2 * (c₁ * (v *
    k ^ D)))
    (x y : Fin D → ZMod L) :
    0 < ∫ g, W g ∂Measure.pi (fun _ : Fin D → ZMod L ↦ μ) ∧
    1 - (256 * Real.exp 1 * D + 4) * r ≤
      (∫ g, W g ∂Measure.pi fun _ : Fin D → ZMod L ↦ μ)⁻¹ *
        ∫ g, W g *
          ((1 - ((σ (g x) : ℕ) : ℝ)) * (1 - ((σ (g y) : ℕ) : ℝ)))
            ∂Measure.pi fun _ : Fin D → ZMod L ↦ μ := by
  classical
  have hcard : Fintype.card (Fin D → ZMod L) = L ^ D := by simp [ZMod.card]
  have hLe : Even L := (even_iff_two_dvd).2 ((by norm_num : 2 ∣ 4).trans hL)
  set Z := ∫ g, W g ∂Measure.pi fun _ : Fin D → ZMod L ↦ μ with hZ
  have hKi := hK.integrable_kernelWeight (D := D) (L := L)
  have hZle : (c₁ * (v * k ^ D)) ^ L ^ D ≤ Z := by
    have h1 := hK.le_integral_kernelWeight (V := Fin D → ZMod L) (E := (Fin D → ZMod L) × Fin D)
      (src := torusSrc) (dst := torusDst) hS hv0.le hv hk0.le hk
    rw [Fintype.card_prod, hcard, Fintype.card_fin] at h1
    have h2 := integral_mono (hKi.const_mul (c₁ ^ L ^ D)) hW.integrable hW₁
    rw [integral_const_mul] at h2
    refine le_trans ?_ h2
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h1 (by positivity))
    rw [mul_pow, mul_pow, ← pow_mul, mul_comm D]
  have hZ0 : 0 < Z := lt_of_lt_of_le (by positivity) hZle
  refine ⟨hZ0, ?_⟩
  have hρ0 : ∀ n, 0 ≤ symbolWeight (D := D) (L := L) μ W σ c n := fun n ↦
    mul_nonneg (inv_nonneg.2 hZ0.le) (integral_nonneg fun g ↦
      Set.indicator_nonneg (fun g _ ↦ hW.nonneg g) g)
  have hρ1 : ∑ n, symbolWeight (D := D) (L := L) μ W σ c n = 1 := by
    have h1 := hW.sum_symbolWeight (D := D) (L := L) hσ c fun _ ↦ (1 : ℝ)
    simp only [smul_eq_mul, mul_one] at h1
    rw [h1]
    exact inv_mul_cancel₀ hZ0.ne'
  have hP : eventWeight (symbolWeight (D := D) (L := L) μ W σ c)
      {n | (L / 2) ^ D ≤ #(torusBadLinks (N := 2) n)} ≤ r ^ (2 ^ (D + 1) * (L / 2) ^ D) := by
    have h1 := hW.sum_symbolWeight (D := D) (L := L) hσ c
      (Set.indicator {n | (L / 2) ^ D ≤ #(torusBadLinks (N := 2) n)} fun _ ↦ (1 : ℝ))
    have h2 : eventWeight (symbolWeight (D := D) (L := L) μ W σ c)
        {n | (L / 2) ^ D ≤ #(torusBadLinks (N := 2) n)} = ∑ n, symbolWeight μ W σ c n •
          Set.indicator {n | (L / 2) ^ D ≤ #(torusBadLinks (N := 2) n)} (fun _ ↦ (1 : ℝ)) n :=
      sum_congr rfl fun n _ ↦ by
        by_cases hn : n ∈ {n | (L / 2) ^ D ≤ #(torusBadLinks (N := 2) n)}
        · rw [Set.indicator_of_mem hn, Set.indicator_of_mem hn, smul_eq_mul, mul_one]
        · rw [Set.indicator_of_notMem hn, Set.indicator_of_notMem hn, smul_zero]
    have h3 : 2 ^ (D + 1) * (L / 2) ^ D = 2 * L ^ D := by
      rw [pow_succ, mul_comm (2 ^ D) 2, mul_assoc, ← mul_pow, Nat.two_mul_div_two_of_even hLe]
    rw [h2, h1, smul_eq_mul, inv_mul_le_iff₀ hZ0, h3]
    set A : ((Fin D → ZMod L) → Fin 3) → ℝ :=
      Set.indicator {n | (L / 2) ^ D ≤ #(torusBadLinks (N := 2) n)} fun _ ↦ (1 : ℝ) with hA
    have hA0 : ∀ n, 0 ≤ A n := fun n ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) n
    have hA1 : ∀ n, A n ≤ 1 := fun n ↦ Set.indicator_le_self' (fun _ _ ↦ zero_le_one) n
    have hAm : Measurable fun g : (Fin D → ZMod L) → X ↦ A (staggeredSymbols σ c g) :=
      (measurable_of_countable A).comp (measurable_staggeredSymbols hσ c)
    have hAb : ∀ g : (Fin D → ZMod L) → X, ‖A (staggeredSymbols σ c g)‖ ≤ 1 := fun g ↦ by
      rw [Real.norm_of_nonneg (hA0 _)]
      exact hA1 _
    calc _ ≤ ∫ g, c₂ ^ L ^ D * (kernelWeight K torusSrc torusDst g • A (staggeredSymbols σ c g))
            ∂Measure.pi fun _ : Fin D → ZMod L ↦ μ := by
          refine integral_mono (hW.integrable.mul_bdd (c := 1) hAm.aestronglyMeasurable
            (.of_forall hAb)) ((hKi.mul_bdd (c := 1) hAm.aestronglyMeasurable
              (.of_forall hAb)).const_mul _) fun g ↦ ?_
          change W g * _ ≤ _ * (_ * _)
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (hW₂ g) (hA0 _)
      _ ≤ c₂ ^ L ^ D * (2 ^ (D + 1) * θ * M ^ (D - 1)) ^ L ^ D := by
          rw [integral_const_mul]
          exact mul_le_mul_of_nonneg_left
            (hK.integral_badLinks_le hσ c hLe hD hc hM hKM hθ0 hθ1 hbad hML) (by positivity)
      _ ≤ (r ^ 2 * (c₁ * (v * k ^ D))) ^ L ^ D := by
          have h9 : 0 ≤ M := zero_le_one.trans hM
          rw [← mul_pow]
          gcongr
      _ = (c₁ * (v * k ^ D)) ^ L ^ D * r ^ (2 * L ^ D) := by
          rw [mul_pow, ← pow_mul, mul_comm]
      _ ≤ _ := by gcongr
  have key := (hW.isTorusReflectionPositive hσ c hc).staggered_order hL one_le_two hD hρ0 hρ1
    hr0 hr1 hP hc x y
  have h1 := hW.sum_symbolWeight (D := D) (L := L) hσ c fun n ↦
    staggeredDensity 2 c x (n x) * staggeredDensity 2 c y (n y)
  simp only [smul_eq_mul] at h1
  rw [h1] at key
  refine key.trans_eq ?_
  congr 1
  refine integral_congr_ae (.of_forall fun g ↦ ?_)
  have h2 : ∀ z, staggeredDensity 2 c z (staggeredSymbols σ c g z) = 1 - ((σ (g z) : ℕ) : ℝ) :=
    fun z ↦ by
      rw [staggeredDensity, staggeredSymbols]
      have h3 : (σ (g z) : ℕ) ≤ 2 := Fin.is_le _
      cases c z
      · simp only [Bool.false_eq_true, ite_false]
        push_cast
        ring
      · simp only [ite_true, Fin.val_rev]
        rw [Nat.cast_sub (by omega)]
        push_cast
        ring
  dsimp only
  rw [h2, h2]

omit hW in
include hK in
/-- **Order in a spin model of a positive kernel on the torus.** Let `4 ∣ L`, `D ≥ 2`, and let
`K ≤ M` be a kernel with `∫ K(x, y) dμ(y) = 1` and a square root (`LGT.IsLinkKernel`). Let the
symbol `σ(x) ∈ {0, 1, 2}` of a spin have the property that `K(x, y) ≤ θ^{2^{D+1}} M`, `θ ≤ 1`,
unless `σ(x) = σ(y) ∈ {0, 2}`. Let `K ≥ k` on a set of measure at least `v`, `M ≤ 2^L` and

`2^{D+1} θ M^{D-1} ≤ r² v k^D`, `16 e r ≤ 1`.

Then the mean of `s(g_x) s(g_y)`, `s = 1 - σ`, with the weight `Π K(g_x, g_y)` is at least
`1 - (256 e D + 4) r` for all vertices `x` and `y`. -/
theorem IsLinkKernel.kernel_order (hL : 4 ∣ L) (hD : 2 ≤ D)
    (hc : ∀ x i, c (x + Pi.single i 1) = !c x) {M θ v k r : ℝ} (hM : 1 ≤ M)
    (hKM : ∀ x y, K x y ≤ M) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hbad : ∀ x y, IsBadPair (N := 2) (σ x) (Fin.rev (σ y)) → K x y ≤ θ ^ 2 ^ (D + 1) * M)
    {S : Set X} (hS : MeasurableSet S) (hv0 : 0 < v) (hv : v ≤ μ.real S) (hk0 : 0 < k)
    (hk : ∀ x ∈ S, ∀ y ∈ S, k ≤ K x y) (hML : M ≤ 2 ^ L) (hr0 : 0 ≤ r)
    (hr1 : 16 * Real.exp 1 * r ≤ 1) (hr : 2 ^ (D + 1) * θ * M ^ (D - 1) ≤ r ^ 2 * (v * k ^ D))
    (x y : Fin D → ZMod L) :
    0 < ∫ g, kernelWeight K torusSrc torusDst g ∂Measure.pi (fun _ : Fin D → ZMod L ↦ μ) ∧
    1 - (256 * Real.exp 1 * D + 4) * r ≤
      (∫ g, kernelWeight K torusSrc torusDst g ∂Measure.pi fun _ : Fin D → ZMod L ↦ μ)⁻¹ *
        ∫ g, kernelWeight K torusSrc torusDst g *
          ((1 - ((σ (g x) : ℕ) : ℝ)) * (1 - ((σ (g y) : ℕ) : ℝ)))
            ∂Measure.pi fun _ : Fin D → ZMod L ↦ μ := by
  have hLe : Even L := (even_iff_two_dvd).2 ((by norm_num : 2 ∣ 4).trans hL)
  exact (hK.isReflectedLaw (D := D) (L := L) hLe).law_order hK hσ c one_pos zero_le_one
    (fun g ↦ by rw [one_pow, one_mul]) (fun g ↦ by rw [one_pow, one_mul]) hL hD hc hM hKM hθ0 hθ1
    hbad hS hv0 hv hk0 hk hML hr0 hr1 (by rwa [one_mul, one_mul]) x y

end Order

end LGT
