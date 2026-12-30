/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.EntropyMoments

/-!
# Localizing entropy after eliminating blocks

In a product of positive factors, integrate out a set of internal
coordinates for each factor. If the resulting law tensorizes with cost
`K`, the original law admits a block entropy inequality with the same
cost (for `K ≥ 1`). Each surviving update only needs the internal
coordinates of the factors it touches. No ratio bound on the original
factors enters this step.

A second estimate gives a polynomial cost when the averaged factors
allow an ordered chain of coordinates and integrating this chain leaves
a flat marginal. Other coordinates can cross the chain arbitrarily.
-/

noncomputable section

open Finset Real MeasureTheory

namespace LGT.HeatBath.Weight

variable {E G ι : Type*} [TopologicalSpace G] [DecidableEq E]
  [Fintype E] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  (μ : E → Measure G) [∀ e, IsProbabilityMeasure (μ e)] (W : Weight E G)

/-- Approximate entropy factorization over a family of update blocks. -/
def BlockEntropy (I : Finset ι) (T : ι → Finset E) (K : ℝ) : Prop :=
  ∀ F, W.entropy μ univ F ≤ K * ∑ i ∈ I, W.entropy μ (T i) F

variable {μ W} {I : Finset ι} {T : ι → Finset E} {K L : ℝ} {δ : ℕ}

theorem BlockEntropy.entropyOf_le (h : W.BlockEntropy μ I T K)
    {f : C(E → G, ℝ)} (hf : 0 ≤ f) :
    W.entropyOf μ univ f ≤ K * ∑ i ∈ I, W.entropyOf μ (T i) f := by
  have hc : Continuous fun t : ℝ ↦ K * ∑ i ∈ I, W.entropyOf μ (T i) (f + t • 1) :=
    continuous_const.mul (continuous_finsetSum _ fun i _ ↦ W.continuous_entropyOf_add μ (T i) f)
  have h' : Set.Ioi 0 ⊆ {t : ℝ | W.entropyOf μ univ (f + t • 1) ≤
      K * ∑ i ∈ I, W.entropyOf μ (T i) (f + t • 1)} := by
    intro t ht
    let F : Weight E G := ⟨f + t • 1, fun x ↦ by
      simpa using add_pos_of_nonneg_of_pos (show 0 ≤ f x from hf x) (show 0 < t from ht)⟩
    simpa only [Set.mem_ofPred_eq, entropy_eq_entropyOf, F] using h F
  have hh := (isClosed_le (W.continuous_entropyOf_add μ univ f) hc).closure_subset_iff.mpr h'
    (by simp [closure_Ioi] : (0 : ℝ) ∈ closure (Set.Ioi 0))
  simpa using hh

omit [CompactSpace G] [T2Space G] [SecondCountableTopology G] [TopologicalSpace G]
  [MeasurableSpace G] [BorelSpace G] in
private theorem overlap_sum {X : E → ℝ} (hx : ∀ e, 0 ≤ X e)
    (hd : ∀ e, #{i ∈ I | e ∈ T i} ≤ δ) :
    ∑ i ∈ I, ∑ e ∈ T i, X e ≤ δ * ∑ e, X e := by
  calc
    _ = ∑ i ∈ I, ∑ e, if e ∈ T i then X e else 0 :=
      sum_congr rfl fun i _ ↦ by rw [sum_ite_mem, univ_inter]
    _ = ∑ e, (#{i ∈ I | e ∈ T i} : ℝ) * X e := by
      rw [sum_comm]
      simp only [← sum_filter, sum_const, nsmul_eq_mul]
    _ ≤ _ := by
      rw [mul_sum]
      exact sum_le_sum fun e _ ↦ mul_le_mul_of_nonneg_right (by exact_mod_cast hd e) (hx e)

/-- The cost of applying local inequalities depends on maximum overlap. -/
theorem BlockEntropy.bound (h : W.BlockEntropy μ I T K) (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hd : ∀ e, #{i ∈ I | e ∈ T i} ≤ δ) {f : C(E → G, ℝ)} (hf : 0 ≤ f)
    {X : E → ℝ} (hx : ∀ e, 0 ≤ X e)
    (hl : ∀ i ∈ I, W.entropyOf μ (T i) f ≤ L * ∑ e ∈ T i, X e) :
    W.entropyOf μ univ f ≤ K * L * δ * ∑ e, X e := by
  rw [mul_assoc, mul_assoc]
  refine (h.entropyOf_le hf).trans (mul_le_mul_of_nonneg_left ?_ hK)
  refine (sum_le_sum hl).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (overlap_sum hx hd) hL

theorem BlockEntropy.tensorizes (h : W.BlockEntropy μ I T K) (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hd : ∀ e, #{i ∈ I | e ∈ T i} ≤ δ)
    (hl : ∀ i ∈ I, W.Tensorizes μ (T i) L) :
    W.Tensorizes μ univ (K * L * δ) := by
  intro F
  rw [entropy_eq_entropyOf]
  refine h.bound hK hL hd (fun x ↦ (F.pos x).le)
    (fun e ↦ W.entropy_nonneg μ F {e}) ?_
  intro i hi
  rw [← entropy_eq_entropyOf]
  exact hl i hi F

/-- Each factor ignores the internal coordinates assigned to other
factors. `J e` lists the factors that may see coordinate `e`. -/
structure Blocks (W : Weight E G) (I : Finset ι) (D : ι → Finset E)
    (J : E → Finset ι) (φ : ι → C(E → G, ℝ)) : Prop where
  pos : ∀ i ∈ I, ∀ x, 0 < φ i x
  product : W.val = ∏ i ∈ I, φ i
  internal : ∀ i ∈ I, ∀ e ∈ D i, ∀ j ∈ J e, j = i
  support : ∀ i ∈ I, ∀ A, (∀ e ∈ A, i ∉ J e) → Off A (φ i)

namespace Blocks

variable {D : ι → Finset E} {J : E → Finset ι} {φ : ι → C(E → G, ℝ)}
  {A B P : Finset E} (h : W.Blocks I D J φ)

include h

omit [DecidableEq E] [Fintype E] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
private theorem cut (hc : ∀ i ∈ I, Off A (φ i) ∨ Off B (φ i)) : W.Cut A B 1 := by
  classical
  let p i := Off B (φ i)
  have hp (s : Finset ι) (hs : s ⊆ I) (x : E → G) : 0 < (∏ i ∈ s, φ i) x := by
    rw [prod_apply]
    exact prod_pos fun i hi ↦ h.pos i (hs hi) x
  refine ⟨⟨_, hp _ (filter_subset p I)⟩, ⟨_, hp _ (filter_subset (fun i ↦ ¬p i) I)⟩,
    Off.prod fun i hi ↦ (mem_filter.mp hi).2, Off.prod fun i hi ↦
      (hc i (mem_filter.mp hi).1).resolve_right (mem_filter.mp hi).2, fun x ↦ ?_⟩
  simp only [h.product, one_mul, ← mul_apply, prod_filter_mul_prod_filter_not,
    le_refl, and_self]

omit [Fintype E] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
private theorem off_block {i : ι} (hi : i ∈ I) {S : Finset ι} (hs : S ⊆ I) (hn : i ∉ S) :
    Off (S.biUnion D) (φ i) := by
  refine h.support i hi _ ?_
  intro e he hie
  obtain ⟨j, hj, hej⟩ := mem_biUnion.mp he
  exact hn ((h.internal j (hs hj) e hej i hie).symm ▸ hj)

variable (μ)

/-- The marginal is the product of the separately averaged factors. -/
theorem marginal :
    (W.marginal μ (I.biUnion D)).val = ∏ i ∈ I, resample μ (D i) (φ i) := by
  classical
  change resample μ _ W.val = _
  rw [h.product]
  suffices ∀ S ⊆ I, resample μ (S.biUnion D) (∏ i ∈ S, φ i) =
      ∏ i ∈ S, resample μ (D i) (φ i) from this I Subset.rfl
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro _
    simp only [prod_empty, resample_fixed μ (Off.one _)]
  | @insert i S hi ih =>
    intro hs
    have hi' := hs (mem_insert_self i S)
    have hs' := (subset_insert i S).trans hs
    have ho : Off (D i) (∏ j ∈ S, φ j) := by
      refine Off.prod fun j hj ↦ h.support j (hs' hj) _ ?_
      exact fun e he hje ↦ hi ((h.internal i hi' e he j hje) ▸ hj)
    rw [prod_insert hi, prod_insert hi, biUnion_insert, union_comm, ← resample_resample,
      mul_comm (φ i), resample_mul μ ho, mul_comm, resample_mul μ
        (resample_off_of_off μ _ (h.off_block hi' hs' hi)), ih hs']

private theorem internal_entropy (F : Weight E G) :
    W.entropy μ (I.biUnion D) F ≤ ∑ i ∈ I, W.entropy μ (D i) F := by
  classical
  suffices ∀ S ⊆ I, W.entropy μ (S.biUnion D) F ≤ ∑ i ∈ S, W.entropy μ (D i) F from
    this I Subset.rfl
  intro S
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    intro hs
    have hi' := hs (mem_insert_self i S)
    have hs' := (subset_insert i S).trans hs
    have hc : W.Cut (D i) (S.biUnion D) 1 := by
      apply h.cut
      intro j hj
      by_cases hji : j = i
      · subst j
        exact Or.inr (h.off_block hi' hs' hi)
      · exact Or.inl (h.support j hj _ fun e he hje ↦ hji (h.internal i hi' e he j hje))
    rw [biUnion_insert, sum_insert hi]
    have ht := hc.entropy_union_le μ F zero_le_one
    rw [one_mul] at ht
    exact ht.trans (add_le_add le_rfl (ih hs'))

private theorem external_entropy (F : Weight E G) (e : E) :
    W.entropy μ (I.biUnion D ∪ {e}) F - W.entropy μ (I.biUnion D) F ≤
      W.entropy μ (insert e ((J e).biUnion D)) F := by
  classical
  let U := (I \ J e).biUnion D
  let X := (I ∩ J e).biUnion D
  have hc : W.Cut U (insert e X) 1 := by
    apply h.cut
    intro i hi
    by_cases he : i ∈ J e
    · exact Or.inl (h.off_block hi sdiff_subset (fun hx ↦ (mem_sdiff.mp hx).2 he))
    · right
      rw [← singleton_union]
      refine Off.union (h.support i hi _ ?_) (h.off_block hi inter_subset_left
        fun hx ↦ he (mem_inter.mp hx).2)
      simpa using he
  have ht := hc.entropy_union_le μ F zero_le_one
  have heq : U ∪ insert e X = I.biUnion D ∪ {e} := by
    unfold U X
    rw [← singleton_union, union_left_comm, ← union_biUnion, sdiff_union_inter,
      union_comm]
  rw [heq, one_mul] at ht
  refine sub_le_iff_le_add'.mpr (ht.trans (add_le_add
    (W.entropy_mono μ F (biUnion_subset_biUnion_of_subset_left D sdiff_subset))
    (W.entropy_mono μ F ?_)))
  exact insert_subset_insert e (biUnion_subset_biUnion_of_subset_left D inter_subset_right)

/-- Lifting the entropy inequality for the averaged law. The only
enlargement of a surviving update is by its own incident blocks. -/
theorem of_marginal (hu : I.biUnion D ∪ A = univ) (hK : 1 ≤ K)
    (ht : (W.marginal μ (I.biUnion D)).Tensorizes μ A K) :
    W.BlockEntropy μ (I.disjSum A)
      (Sum.elim D fun e ↦ insert e ((J e).biUnion D)) K := by
  intro F
  have h₀ := h.internal_entropy μ F
  have ha := h₀.trans (le_mul_of_one_le_left
    (sum_nonneg fun i _ ↦ W.entropy_nonneg μ F (D i)) hK)
  have hh := ht.entropy_increments F
  rw [hu] at hh
  rw [sum_disjSum, mul_add]
  exact hh.trans (add_le_add ha (mul_le_mul_of_nonneg_left
    (sum_le_sum fun e _ ↦ h.external_entropy μ F e) (zero_le_one.trans hK)))

end Blocks

omit [Fintype E] [DecidableEq E] in
/-- Coloring a family of bounded-size sets of bounded multiplicity.
The ambient index type need not be finite. -/
theorem exists_disjoint_color [DecidableEq ι] {A : Finset E} {J : E → Finset ι} {d : ℕ}
    (hc : ∀ e ∈ A, #(J e) ≤ d) (hd : ∀ i, #{e ∈ A | i ∈ J e} ≤ δ) :
    ∃ c : E → Fin (d * δ + 1), ∀ e ∈ A, ∀ f ∈ A, e ≠ f → c e = c f → Disjoint (J e) (J f) := by
  classical
  induction A using Finset.induction_on with
  | empty => exact ⟨fun _ ↦ 0, by simp⟩
  | @insert e A he ih =>
    have hs := subset_insert e A
    obtain ⟨c, h⟩ := ih (fun f hf ↦ hc f (hs hf))
      (fun i ↦ (card_le_card (filter_subset_filter _ hs)).trans (hd i))
    let U := (J e).biUnion fun i ↦ A.filter (fun f ↦ i ∈ J f)
    have hu : #(U.image c) < #(univ : Finset (Fin (d * δ + 1))) := by
      rw [card_univ, Fintype.card_fin]
      refine Nat.lt_succ_of_le (card_image_le.trans (card_biUnion_le.trans ?_))
      refine (sum_le_sum fun i _ ↦
        (card_le_card (filter_subset_filter _ hs)).trans (hd i)).trans ?_
      rw [sum_const, smul_eq_mul]
      exact Nat.mul_le_mul_right _ (hc e (mem_insert_self _ _))
    obtain ⟨a, _, ha⟩ := exists_mem_notMem_of_card_lt_card hu
    have hg (f : E) (hf : f ∈ A) (heq : a = c f) : Disjoint (J e) (J f) := by
      refine disjoint_left.mpr fun i hie hif ↦ ha ?_
      exact mem_image.mpr ⟨f, mem_biUnion.mpr ⟨i, hie, mem_filter.mpr ⟨hf, hif⟩⟩, heq.symm⟩
    refine ⟨Function.update c e a, ?_⟩
    intro f hf g hg' hfg heq
    rcases mem_insert.mp hf with rfl | hfa <;> rcases mem_insert.mp hg' with rfl | hga
    · exact (hfg rfl).elim
    · rw [Function.update_self, Function.update_of_ne hfg.symm] at heq
      exact hg g hga heq
    · rw [Function.update_of_ne hfg, Function.update_self] at heq
      exact (hg f hfa heq.symm).symm
    · rw [Function.update_of_ne (ne_of_mem_of_not_mem hfa he),
        Function.update_of_ne (ne_of_mem_of_not_mem hga he)] at heq
      exact h f hfa g hga hfg heq

namespace Blocks

/-- A convenient polynomial bound. `δ` counts the other updates that
can see any one factor. `r` bounds the ratios *after* averaging. -/
def cost (δ : ℕ) (r : ℝ) : ℝ := 15361 * (1 + ((2 * δ + 1 : ℕ) : ℝ) * 34) * r ^ 9

variable {r : ℝ}

theorem one_le_cost (hr : 1 ≤ r) : 1 ≤ cost δ r := by
  unfold cost
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
    (by norm_num) (le_add_of_nonneg_right (by positivity))) (one_le_pow₀ hr)

private theorem cost_le (hr : 1 ≤ r) :
    (1 + Fintype.card (Fin (2 * δ + 1)) * (34 * (r ^ 2) ^ 2)) *
      (15360 * (↑(1 : ℕ) : ℝ) * r ^ 3 * (1 + log r) ^ 2 + 1) ≤ cost δ r := by
  have hp := zero_lt_one.trans_le hr
  have hl : (1 + log r) ^ 2 ≤ r ^ 2 := by
    have h := log_nonneg hr
    exact pow_le_pow_left₀ (by positivity) (by linarith only [log_le_sub_one_of_pos hp]) _
  rw [Fintype.card_fin, Nat.cast_one, mul_one]
  let b : ℝ := (2 * δ + 1 : ℕ)
  calc
    _ ≤ ((1 + b * 34) * r ^ 4) * (15361 * r ^ 5) := by
      gcongr
      · unfold b
        linarith only [one_le_pow₀ (n := 4) hr]
      · linarith only [one_le_pow₀ (n := 5) hr,
          mul_le_mul_of_nonneg_left hl (show 0 ≤ 15360 * r ^ 3 by positivity)]
    _ = _ := by unfold b cost; ring

variable (μ) [DecidableEq ι] {D : ι → Finset E} {J : E → Finset ι}
  {φ : ι → C(E → G, ℝ)} {A P : Finset E}

/-- Polynomial block entropy bound. Once the interiors have been
averaged, the surviving coordinates consist of an ordered chain `P`
and arbitrary extra coordinates `A`, each incident to at most two
factors. Integrating `P` must erase the dependence on `A`. -/
theorem of_chain (h : W.Blocks I D J φ) (hu : I.biUnion D ∪ (P ∪ A) = univ)
    (ho : Off A (resample μ (I.biUnion D ∪ P) W.val))
    (hr : 1 ≤ r) {a : ι → ℝ} (ha : ∀ i ∈ I, 0 < a i)
    (hb : ∀ i ∈ I, ∀ x, a i ≤ resample μ (D i) (φ i) x ∧
      resample μ (D i) (φ i) x ≤ r * a i)
    (p : E → ℕ) (j : ι → ℕ) (hp : Set.InjOn p P) (hj : Set.InjOn j I)
    (ht : ∀ e ∈ P, ∀ i ∈ J e, j i ≤ p e ∧ p e ≤ j i + 1)
    (hc : ∀ e ∈ A, #(J e) ≤ 2) (hd : ∀ i, #{e ∈ A | i ∈ J e} ≤ δ) :
    W.BlockEntropy μ (I.disjSum (P ∪ A))
      (Sum.elim D fun e ↦ insert e ((J e).biUnion D)) (cost δ r) := by
  let U := W.marginal μ (I.biUnion D)
  let g (i : ι) := resample μ (D i) (φ i)
  have hw : U.val = 1 * ∏ i ∈ I, g i := by rw [one_mul]; exact h.marginal μ
  have h₁ (x : E → G) : 0 < (1 : C(E → G, ℝ)) x := one_pos
  have h' (i : ι) (hi : i ∈ I) (S : Finset E) (hs : ∀ e ∈ S, i ∉ J e) :
      Off S (g i) := resample_off_of_off μ _ (h.support i hi S hs)
  obtain ⟨hcut, hsep⟩ := U.interval_cuts (d := 1) P p hr I j hj h₁ (Off.one _) hw ha hb
    (fun i hi ↦ h' i hi _ fun e he hie ↦ by
      obtain ⟨he, he'⟩ := mem_filter.mp he
      have := ht e he i hie
      omega)
  have hp' := U.tensorizes_of_order μ P p hp hr (fun k ↦ by
    obtain ⟨L, R, _, hl, hr, hh⟩ := hcut k
    exact Cut.symm ⟨L, R, hl, hr, hh⟩) (by decide : 0 < 1) hsep
  have hu' : Off A (resample μ P U.val) := by
    change Off A (resample μ P (resample μ _ W.val))
    rw [resample_resample, union_comm]
    exact ho
  have hsingle (e : E) (he : e ∈ A) : U.Cut {e} {e} (r ^ 2) := by
    refine cut_of_product I (J e) (hc e he) h₁ (Off.one _) hw hr ha hb fun i hi hn ↦ ?_
    exact Or.inl (h' i hi _ (by simpa using hn))
  obtain ⟨c, hcol⟩ := exists_disjoint_color hc hd
  refine h.of_marginal μ hu (one_le_cost hr)
    ((hp'.extend_flat (by positivity) (one_le_pow₀ hr) hu' hsingle c ?_).mono (cost_le hr))
  intro e he f hf hef heq
  have hdis := hcol e he f hf hef heq
  rw [← pow_zero r]
  refine cut_of_product I ∅ (by simp) h₁ (Off.one _) hw hr ha hb fun i hi _ ↦ ?_
  by_cases hie : i ∈ J e
  · have hif := disjoint_left.mp hdis hie
    exact Or.inr (h' i hi _ (by simpa using hif))
  · exact Or.inl (h' i hi _ (by simpa using hie))

end Blocks

section Transfer

variable {E' G' : Type*} [TopologicalSpace G']

/-- Pull back the density along a continuous map of configurations. -/
def precompose (W : Weight E G) (u : C(E' → G', E → G)) : Weight E' G' :=
  ⟨W.val.comp u, fun x ↦ W.pos (u x)⟩

variable [DecidableEq E'] [Fintype E'] [CompactSpace G'] [T2Space G']
  [SecondCountableTopology G'] [MeasurableSpace G'] [BorelSpace G']
  {ν : E' → Measure G'} [∀ e, IsProbabilityMeasure (ν e)]
  {u : C(E' → G', E → G)} {S : ι → Finset E'}

/-- Projecting a block inequality from a larger reference space.
A lifted update can be charged to any physical block outside which
the physical configuration stays fixed. -/
theorem BlockEntropy.transfer (h : (W.precompose u).BlockEntropy ν I S K)
    (hK : 0 ≤ K) (hm : ∀ f : C(E → G, ℝ), mean ν (f.comp u) = mean μ f)
    (hs : ∀ i ∈ I, ∀ x y, (∀ e ∉ S i, x e = y e) → ∀ e ∉ T i, u x e = u y e) :
    W.BlockEntropy μ I T K := by
  intro F
  have h₀ : (W.precompose u).entropy ν univ (F.precompose u) = W.entropy μ univ F := by
    rw [entropy_eq_entropyOf, entropy_eq_entropyOf, entropyOf_univ, entropyOf_univ]
    exact congrArg₂ (· - ·) (hm (W.val * xlogx F.val))
      (congrArg₂ (· * ·) (hm (W.val * F.val))
        (congrArg log (congrArg₂ (· / ·) (hm (W.val * F.val)) (hm (W.val * 1)))))
  rw [← h₀]
  refine (h (F.precompose u)).trans (mul_le_mul_of_nonneg_left (sum_le_sum ?_) hK)
  intro i hi
  let H := W.cond μ (T i) F
  have ho : Off (S i) (H.precompose u).val :=
    fun x y hxy ↦ W.cond_off μ _ _ (hs i hi x y hxy)
  exact ((W.precompose u).entropy_le_rel ν _ _ ho).trans_eq
    (hm (W.val * (F.val * (F.logVal - H.logVal) - F.val + H.val)))

end Transfer

end LGT.HeatBath.Weight
