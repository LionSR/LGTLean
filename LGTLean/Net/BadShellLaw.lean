/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.PlaquetteSteps
import LGTLean.Net.ProductDomination
import LGTLean.Net.InnerBox
import LGTLean.Net.ShellChains

/-!
# The conditional probability that a shell is not good

Let `K = [lo, hi] ⊂ K' = [lo', hi']` be sub-boxes of a box. In the random clusters of its plaquettes
and links all elements outside of `K'` are given, with any values. The box can be a part of a larger
system, for example of a torus.

* `LGT.SpinClusters.mean_map` — a mean if only elements in the range of a map can be open.
* `LGT.CubicCells.IsBadDual` — the event `LGT.Clusters.IsBad` for all closed plaquettes and open
  links of `K'`, with one vertex for everything outside.
* `LGT.CubicCells.mean_notGood_le` — **if this event has a probability of at most `ε` for
  independent open links and, independently of them, closed plaquettes with the law of the dual
  random clusters, the shell between `K` and `K'` is not good with a conditional probability of at
  most `ε`.** *Proof:* to be not good implies the event (`LGTLean/Net/ShellChains.lean`), the event
  is increasing in the open links and closed plaquettes, and the conditional law is dominated by the
  product law (`LGT.SpinClusters.mean_le_product`).

This file mentions no gauge theory; it belongs in QICLean.
-/

open Finset LGT.Ising LGT.Clusters

noncomputable section

namespace LGT.SpinClusters

variable {V E P : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype P]
  [DecidableEq P]

/-- **Only elements in the range of `j` can be open.** -/
theorem mean_map (S : E → Finset V) (j : P ↪ E) {q : E → ℝ} (hq : ∀ e, e ∉ Set.range j → q e = 0)
    (G : Finset E → ℝ) :
    mean S q G = mean (fun p ↦ S (j p)) (fun p ↦ q (j p)) fun O ↦ G (O.map j) := by
  have h1 : ∀ O : Finset P, weight S q (O.map j) = weight (fun p ↦ S (j p)) (fun p ↦ q (j p)) O :=
    fun O ↦ by
      rw [weight, weight, rank_map S j O]
      congr 1
      rw [bernoulli, bernoulli, ← prod_subset (subset_univ (univ.map j)) fun e _ he ↦ ?_, prod_map]
      · exact prod_congr rfl fun p _ ↦ by simp only [mem_map']
      · have h2 : e ∉ Set.range j := fun ⟨p, hp⟩ ↦ he (hp ▸ mem_map_of_mem j (mem_univ p))
        have h3 : e ∉ O.map j := fun h ↦ he (map_subset_map.2 (subset_univ O) h)
        rw [ite_eq_right h3, hq e h2, sub_zero]
  have h2 : ∀ G : Finset E → ℝ, ∑ O, G O * weight S q O =
      ∑ O : Finset P, G (O.map j) * weight (fun p ↦ S (j p)) (fun p ↦ q (j p)) O := fun G ↦ by
    simp only [← h1]
    rw [← sum_subset (subset_univ (univ.map (mapEmbedding j).toEmbedding)) fun O _ hO ↦ ?_, sum_map]
    · rfl
    · -- an open element outside the range
      obtain ⟨e, he, h3⟩ : ∃ e ∈ O, e ∉ Set.range j := by
        by_contra h3
        push Not at h3
        refine hO (mem_map.2 ⟨O.preimage j j.injective.injOn, mem_univ _, ?_⟩)
        change map j _ = O
        ext e
        simp only [mem_map, mem_preimage]
        exact ⟨fun ⟨p, hp, h4⟩ ↦ h4 ▸ hp, fun he ↦ by
          obtain ⟨p, rfl⟩ := h3 e he
          exact ⟨p, he, rfl⟩⟩
      rw [weight, bernoulli, prod_eq_zero (mem_univ e), zero_mul, mul_zero]
      rw [ite_eq_left he, hq e h3]
  have h3 := h2 fun _ ↦ 1
  simp only [one_mul] at h3
  rw [mean, mean, h2, h3]

section Sum

variable {W L : Type*} [Fintype W] [DecidableEq W] [Fintype L] [DecidableEq L]

open scoped Classical in
/-- **Open elements of one kind and the dual graph**: only the elements of a set `D` of the first
kind can be open. -/
theorem mean_inl_eq_dual {S : P ⊕ L → Finset V} {src dst : P → W} (D : Finset P)
    (h : IsExact (fun q : D ↦ S (.inl q)) (fun q ↦ src q) fun q ↦ dst q)
    (hne : ∀ p ∈ D, src p ≠ dst p) {q : P → ℝ} (hq0 : ∀ p, 0 < q p) (hq1 : ∀ p, q p ≤ 1)
    (f : Finset P → ℝ) :
    mean S (Sum.elim (fun p ↦ if p ∈ D then q p else 0) fun _ ↦ 0)
        (fun B ↦ f (D.filter fun p ↦ .inl p ∉ B)) *
      ∑ ω ∈ D.powerset, clusterWeight (bondEnds src dst) (fun p ↦ 2 * (1 - q p) / q p) ω =
      ∑ ω ∈ D.powerset, f ω *
        clusterWeight (bondEnds src dst) (fun p ↦ 2 * (1 - q p) / q p) ω := by
  set j : P ↪ P ⊕ L := ⟨Sum.inl, Sum.inl_injective⟩ with hj
  set qD : P → ℝ := fun p ↦ if p ∈ D then q p else 0 with hqD
  have h1 := mean_map S j (q := Sum.elim qD fun _ ↦ 0) (fun e he ↦ by
    rcases e with p | l
    · exact absurd ⟨p, rfl⟩ he
    · rfl) fun B ↦ f (D.filter fun p ↦ .inl p ∉ B)
  rw [h1]
  have h2 := mean_eq_dual (S := fun p : P ↦ S (.inl p)) D h hne (q := qD)
    (fun p hp ↦ ite_eq_right hp) (fun p hp ↦ by simp only [hqD, hp, ite_true]; exact hq0 p)
    (fun p ↦ by simp only [hqD]; split_ifs; exacts [hq1 p, zero_le_one])
    fun O ↦ f (D.filter fun p ↦ .inl p ∉ O.map j)
  have hw : ∀ ω ⊆ D, clusterWeight (bondEnds src dst) (fun p ↦ 2 * (1 - qD p) / qD p) ω =
      clusterWeight (bondEnds src dst) (fun p ↦ 2 * (1 - q p) / q p) ω := fun ω hω ↦ by
    rw [clusterWeight, clusterWeight, oddsWeight, oddsWeight]
    congr 1
    exact prod_congr rfl fun p hp ↦ by simp only [hqD, hω hp, ite_true]
  have hf : ∀ ω ⊆ D, (D.filter fun p ↦ .inl p ∉ (D \ ω).map j) = ω := fun ω hω ↦ by
    ext p
    have h3 : (Sum.inl p : P ⊕ L) ∈ (D \ ω).map j ↔ p ∈ D \ ω := mem_map' j
    rw [mem_filter, h3, Finset.mem_sdiff]
    have := @hω p
    tauto
  have h3 : ∑ ω ∈ D.powerset, clusterWeight (bondEnds src dst)
      (fun p ↦ 2 * (1 - qD p) / qD p) ω = ∑ ω ∈ D.powerset, clusterWeight (bondEnds src dst)
        (fun p ↦ 2 * (1 - q p) / q p) ω := sum_congr rfl fun ω hω ↦ hw ω (mem_powerset.1 hω)
  have h4 : ∑ ω ∈ D.powerset, f (D.filter fun p ↦ .inl p ∉ (D \ ω).map j) *
      clusterWeight (bondEnds src dst) (fun p ↦ 2 * (1 - qD p) / qD p) ω =
      ∑ ω ∈ D.powerset, f ω * clusterWeight (bondEnds src dst)
        (fun p ↦ 2 * (1 - q p) / q p) ω := sum_congr rfl fun ω hω ↦ by
    rw [hw ω (mem_powerset.1 hω), hf ω (mem_powerset.1 hω)]
  rw [h3, h4] at h2
  exact h2

omit [Fintype V] [DecidableEq V] in
open scoped Classical in
/-- **Independent elements of the second kind**, in a set `D`. -/
theorem sum_inr_eq (D : Finset L) {P' : P ⊕ L → ℝ} {p : L → ℝ}
    (hP : ∀ l ∈ D, P' (.inr l) = p l) (hp1 : ∀ l, p l < 1) (f : Finset L → ℝ) :
    (∑ A, bernoulli P' A * f (D.filter fun l ↦ .inr l ∈ A)) *
        ∑ X ∈ D.powerset, oddsWeight (fun l ↦ p l / (1 - p l)) X =
      ∑ X ∈ D.powerset, oddsWeight (fun l ↦ p l / (1 - p l)) X * f X := by
  set j : L ↪ P ⊕ L := ⟨Sum.inr, Sum.inr_injective⟩ with hj
  have hmem : ∀ e ∈ D.map j, ∃ l ∈ D, Sum.inr l = e := fun e he ↦ mem_map.1 he
  have h1 := sum_bernoulli_mul_inter (p := P') (D.map j) (fun e he ↦ by
    obtain ⟨l, hl, rfl⟩ := hmem e he
    rw [hP l hl]
    exact hp1 l) fun A ↦ f (D.filter fun l ↦ .inr l ∈ A)
  have hmap : ∀ g : Finset (P ⊕ L) → ℝ,
      ∑ X ∈ (D.map j).powerset, g X = ∑ X ∈ D.powerset, g (X.map j) := fun g ↦ by
    refine (sum_bij' (fun X _ ↦ X.map j) (fun X _ ↦ X.preimage j j.injective.injOn)
      (fun X hX ↦ ?_) (fun X hX ↦ ?_) (fun X _ ↦ ?_) (fun X hX ↦ ?_) fun X _ ↦ rfl).symm
    · exact mem_powerset.2 (map_subset_map.2 (mem_powerset.1 hX))
    · refine mem_powerset.2 fun l hl ↦ ?_
      exact (mem_map' _).1 (mem_powerset.1 hX (mem_preimage.1 hl))
    · ext l
      simp only [mem_preimage, mem_map']
    · ext e
      simp only [mem_map, mem_preimage]
      refine ⟨fun ⟨l, hl, h2⟩ ↦ h2 ▸ hl, fun he ↦ ?_⟩
      obtain ⟨l, -, rfl⟩ := hmem e (mem_powerset.1 hX he)
      exact ⟨l, he, rfl⟩
  have hodds : ∀ X ⊆ D, oddsWeight (fun e ↦ P' e / (1 - P' e)) (X.map j) =
      oddsWeight (fun l ↦ p l / (1 - p l)) X := fun X hX ↦ by
    rw [oddsWeight, oddsWeight, prod_map]
    refine prod_congr rfl fun l hl ↦ ?_
    change P' (.inr l) / (1 - P' (.inr l)) = _
    rw [hP l (hX hl)]
  have hopen : ∀ X ⊆ D, (D.filter fun l ↦ .inr l ∈ X.map j) = X := fun X hX ↦ by
    ext l
    have h3 : (Sum.inr l : P ⊕ L) ∈ X.map j ↔ l ∈ X := mem_map' j
    rw [mem_filter, h3]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hX h, h⟩⟩
  have hinter : ∀ A, (D.filter fun l ↦ .inr l ∈ A ∩ D.map j) =
      D.filter fun l ↦ .inr l ∈ A := fun A ↦ by
    refine filter_congr fun l hl ↦ ?_
    rw [mem_inter]
    exact and_iff_left (mem_map_of_mem j hl)
  have h2 : ∑ A, bernoulli P' A * f (D.filter fun l ↦ .inr l ∈ A ∩ D.map j) =
      ∑ A, bernoulli P' A * f (D.filter fun l ↦ .inr l ∈ A) :=
    sum_congr rfl fun A _ ↦ by rw [hinter]
  have h3 : ∑ X ∈ (D.map j).powerset, oddsWeight (fun e ↦ P' e / (1 - P' e)) X =
      ∑ X ∈ D.powerset, oddsWeight (fun l ↦ p l / (1 - p l)) X := by
    rw [hmap]
    exact sum_congr rfl fun X hX ↦ hodds X (mem_powerset.1 hX)
  have h4 : ∑ X ∈ (D.map j).powerset, oddsWeight (fun e ↦ P' e / (1 - P' e)) X *
      f (D.filter fun l ↦ .inr l ∈ X) =
      ∑ X ∈ D.powerset, oddsWeight (fun l ↦ p l / (1 - p l)) X * f X := by
    rw [hmap]
    exact sum_congr rfl fun X hX ↦ by
      rw [hodds X (mem_powerset.1 hX), hopen X (mem_powerset.1 hX)]
  rw [h2, h3, h4] at h1
  exact h1

end Sum

end LGT.SpinClusters

namespace LGT.CubicCells

open SpinClusters

variable {n : Fin 3 → ℕ}

/-- The inclusion of the links. -/
def linkEmb (n : Fin 3 → ℕ) : BoxLink n ↪ BoxPlaq n ⊕ BoxLink n := ⟨Sum.inr, Sum.inr_injective⟩

open scoped Classical in
/-- The links of a sub-box. -/
def linkSet (n lo hi : Fin 3 → ℕ) : Finset (BoxLink n) := univ.filter (· ∈ linksIn lo hi)

theorem mem_linkSet {lo hi : Fin 3 → ℕ} {l : BoxLink n} :
    l ∈ linkSet n lo hi ↔ l ∈ linksIn lo hi := by simp [linkSet]

/-- **A bad shell, with one vertex for everything outside of `K'`.** -/
def IsBadDual (τ : Fin 3) (m ρ R : ℕ) (lo hi lo' hi' : Fin 3 → ℕ) (O₁ : Finset (BoxPlaq n))
    (O₂ : Finset (BoxLink n)) : Prop :=
  IsBad (subEnds lo' hi') linkEnds (subBlock τ m lo' hi') (plaqBlocks τ m) (spaceLinkSet n τ)
    (hullBlocks τ m) (IsLong τ m ρ) {none} (nearBlocks τ m lo hi (ρ + 2))
    (nearBlocks τ m lo hi (ρ + 2 + R)) blockDist R O₁ O₂

theorem IsBadDual.mono {τ : Fin 3} {m ρ R : ℕ} {lo hi lo' hi' : Fin 3 → ℕ}
    {O₁ O₁' : Finset (BoxPlaq n)} {O₂ O₂' : Finset (BoxLink n)} (h₁ : O₁ ⊆ O₁') (h₂ : O₂ ⊆ O₂')
    (h : IsBadDual τ m ρ R lo hi lo' hi' O₁ O₂) : IsBadDual τ m ρ R lo hi lo' hi' O₁' O₂' :=
  IsBad.mono plaqBlocks_mono hullBlocks_mono IsLong.mono h₁ h₂ h

theorem IsBadShell.isBadDual {τ : Fin 3} {m ρ R : ℕ} {lo hi lo' hi' : Fin 3 → ℕ}
    {O₁ : Finset (BoxPlaq n)} {O₂ : Finset (BoxLink n)}
    (h : IsBadShell τ m ρ R lo hi lo' hi' O₁ O₂) : IsBadDual τ m ρ R lo hi lo' hi' O₁ O₂ := by
  classical
  have h1 := IsBad.collapse (collapse lo' hi') plaqBlocks_mono (b' := subBlock τ m lo' hi')
    (r' := {none}) (fun x v hv ↦ mem_image_of_mem _ hv)
    (fun v hv ↦ mem_singleton.2 (collapse_none (by
      simp only [outside, mem_filter, mem_univ, true_and] at hv
      exact hv))) h
  have h2 : (fun p : BoxPlaq n ↦ (plaqEnds p).image (collapse lo' hi')) = subEnds lo' hi' :=
    funext fun p ↦ by convert image_plaqEnds lo' hi' p
  rw [IsBadDual, ← h2]
  convert h1

section

variable (lo' hi' : Fin 3 → ℕ)

open scoped Classical in
/-- The plaquettes of the sub-box that are not in a set of open elements. -/
def closedIn (B : Finset (BoxPlaq n ⊕ BoxLink n)) : Finset (BoxPlaq n) :=
  (plaqSet n lo' hi').filter fun p ↦ .inl p ∉ B

open scoped Classical in
/-- The links of the sub-box in a set of open elements. -/
def openIn (A : Finset (BoxPlaq n ⊕ BoxLink n)) : Finset (BoxLink n) :=
  (linkSet n lo' hi').filter fun l ↦ .inr l ∈ A

end

/-- A shell that is not good is bad, also for all elements of `K'`. -/
theorem isBadDual_of_notMem_goodShells {τ : Fin 3} {m ρ R : ℕ} {lo hi lo' hi' : Fin 3 → ℕ}
    (hm : 0 < m) (hR : 0 < R) (hK : ∀ j, lo j ≤ hi j) (hn : ∀ j, hi' j ≤ n j)
    (hlo : ∀ j, lo' j / blockSide τ m j + (2 * R + 2 * ρ + 4) ≤ lo j / blockSide τ m j)
    (hhi : ∀ j, hi j / blockSide τ m j + (2 * R + 2 * ρ + 4) ≤ hi' j / blockSide τ m j)
    {O : Finset (BoxPlaq n ⊕ BoxLink n)}
    (h : O ∩ (cellsIn lo' hi' \ cellsIn lo hi) ∉ goodShells lo hi lo' hi') :
    IsBadDual τ m ρ R lo hi lo' hi' (closedIn lo' hi' O) (openIn lo' hi' O) := by
  classical
  refine (isBadShell_of_notMem_goodShells hm hR hK hn hlo hhi h).isBadDual.mono
    (fun p hp ↦ ?_) fun l hl ↦ ?_
  · obtain ⟨-, h1, h2⟩ := mem_filter.1 hp
    refine mem_filter.2 ⟨mem_plaqSet.2 (mem_cellsIn_inl.1 (Finset.mem_sdiff.1 h1).1), fun h3 ↦ ?_⟩
    exact h2 (mem_inter.2 ⟨h3, h1⟩)
  · obtain ⟨-, h1⟩ := mem_filter.1 hl
    obtain ⟨h2, h3⟩ := mem_inter.1 h1
    exact mem_filter.2 ⟨mem_linkSet.2 (mem_cellsIn_inr.1 (Finset.mem_sdiff.1 h3).1), h2⟩

/-! ### The two sums -/

open scoped Classical in
/-- **The plaquettes**: the mean with all links and all plaquettes outside of `K'` closed. -/
theorem mean_plaqs_eq {lo hi : Fin 3 → ℕ} (hlo : ∀ j, lo j < hi j) (hn : ∀ j, hi j ≤ n j)
    {q : BoxPlaq n → ℝ} (hq0 : ∀ p, 0 < q p) (hq1 : ∀ p, q p ≤ 1) (f : Finset (BoxPlaq n) → ℝ) :
    mean (boxSet n) (Sum.elim (fun p ↦ if p ∈ plaqSet n lo hi then q p else 0) fun _ ↦ 0)
        (fun B ↦ f (closedIn lo hi B)) *
      ∑ ω ∈ (plaqSet n lo hi).powerset, clusterWeight (subEnds lo hi) (closedOdds q) ω =
      ∑ ω ∈ (plaqSet n lo hi).powerset,
        f ω * clusterWeight (subEnds lo hi) (closedOdds q) ω := by
  have h1 := mean_inl_eq_dual (S := boxSet n) (plaqSet n lo hi) (isExact_subBox lo hi)
    (fun p hp ↦ collapse_ne hlo hn (mem_plaqSet.1 hp)) hq0 hq1 f
  have h2 : bondEnds (fun p : BoxPlaq n ↦ collapse lo hi (plaqSrc p))
      (fun p ↦ collapse lo hi (plaqDst p)) = subEnds lo hi := rfl
  have h3 : (fun p ↦ 2 * (1 - q p) / q p) = closedOdds q := rfl
  rw [h2, h3] at h1
  convert h1
  ext p
  simp only [closedIn, mem_filter]

/-- **The links**: the mean of a function of the open links of `K'`. -/
theorem sum_links_eq {lo hi : Fin 3 → ℕ} {P : BoxPlaq n ⊕ BoxLink n → ℝ} {p : BoxLink n → ℝ}
    (hP : ∀ l ∈ linksIn lo hi, P (.inr l) = p l) (hp1 : ∀ l, p l < 1)
    (f : Finset (BoxLink n) → ℝ) :
    (∑ A, bernoulli P A * f (openIn lo hi A)) *
        ∑ X ∈ (linkSet n lo hi).powerset, oddsWeight (fun l ↦ p l / (1 - p l)) X =
      ∑ X ∈ (linkSet n lo hi).powerset, oddsWeight (fun l ↦ p l / (1 - p l)) X * f X := by
  have h1 := sum_inr_eq (linkSet n lo hi) (fun l hl ↦ hP l (mem_linkSet.1 hl)) hp1 f
  convert h1
  ext l
  simp only [openIn, mem_filter]

/-! ### The conditional law -/

/-- A box in itself. -/
theorem isBox_refl (n : Fin 3 → ℕ) :
    IsBox (boxSet n) (boxSet n) (.refl _) (.refl _) := ⟨fun e ↦ map_refl.symm⟩

open scoped Classical in
/-- **The conditional probability that a shell is not good**, for a box inside of a larger system
`S`, with any values of all elements of `S` outside of `K'`. See the module docstring. -/
theorem mean_notGood_le {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq E] {S : E → Finset V} {ι : BoxLink n ↪ V} {j : BoxPlaq n ⊕ BoxLink n ↪ E}
    (hbox : IsBox (boxSet n) S ι j) {τ : Fin 3} {m ρ R : ℕ} {lo hi lo' hi' : Fin 3 → ℕ}
    (hm : 0 < m) (hR : 0 < R) (hK : ∀ j, lo j ≤ hi j) (hn : ∀ j, hi' j ≤ n j)
    (hK' : ∀ j, lo' j < hi' j)
    (hlo : ∀ j, lo' j / blockSide τ m j + (2 * R + 2 * ρ + 4) ≤ lo j / blockSide τ m j)
    (hhi : ∀ j, hi j / blockSide τ m j + (2 * R + 2 * ρ + 4) ≤ hi' j / blockSide τ m j)
    {P : E → ℝ} (hP0 : ∀ e, 0 ≤ P e) (hP1 : ∀ e, P e ≤ 1)
    {q : BoxPlaq n → ℝ} (hq0 : ∀ p, 0 < q p) (hq1 : ∀ p, q p ≤ 1)
    (hPq : ∀ p ∈ plaqsIn lo' hi', P (j (.inl p)) = q p) {p : BoxLink n → ℝ} (hp0 : ∀ l, 0 ≤ p l)
    (hp1 : ∀ l, p l < 1) (hPp : ∀ l ∈ linksIn lo' hi', P (j (.inr l)) = p l) {ε : ℝ}
    (hε : ∑ O₁ ∈ (plaqSet n lo' hi').powerset, ∑ O₂ ∈ (linkSet n lo' hi').powerset with
        IsBadDual τ m ρ R lo hi lo' hi' O₁ O₂,
        clusterWeight (subEnds lo' hi') (closedOdds q) O₁ *
          oddsWeight (fun l ↦ p l / (1 - p l)) O₂ ≤
      ε * ((∑ O ∈ (plaqSet n lo' hi').powerset, clusterWeight (subEnds lo' hi') (closedOdds q) O) *
        ∑ O ∈ (linkSet n lo' hi').powerset, oddsWeight (fun l ↦ p l / (1 - p l)) O))
    (η : Finset E) :
    mean S (outerValues ((cellsIn lo' hi').map j) P η) (fun O ↦
      if innerPart j O ∩ (cellsIn lo' hi' \ cellsIn lo hi) ∈ goodShells lo hi lo' hi' then 0
        else 1) ≤ ε := by
  set P' := outerValues ((cellsIn lo' hi').map j) P η with hP'
  have hP'0 := outerValues_nonneg ((cellsIn (n := n) lo' hi').map j) hP0 η
  have hP'1 := outerValues_le_one ((cellsIn (n := n) lo' hi').map j) hP1 η
  set D₁ := plaqSet n lo' hi' with hD₁
  set D₂ := linkSet n lo' hi' with hD₂
  set w₁ := clusterWeight (subEnds (n := n) lo' hi') (closedOdds q) with hw₁
  set w₂ := oddsWeight (fun l : BoxLink n ↦ p l / (1 - p l)) with hw₂
  set Z₁ := ∑ O ∈ D₁.powerset, w₁ O with hZ₁
  set Z₂ := ∑ O ∈ D₂.powerset, w₂ O with hZ₂
  have hw₁0 : ∀ O, 0 ≤ w₁ O := clusterWeight_nonneg (closedOdds_nonneg hq0 hq1)
  have hw₂0 : ∀ O, 0 ≤ w₂ O := oddsWeight_nonneg fun l ↦ div_nonneg (hp0 l) (by linarith [hp1 l])
  have hZ₁0 : 0 < Z₁ := lt_of_lt_of_le (by
    rw [hw₁, clusterWeight, oddsWeight, prod_empty, one_mul]
    positivity) (single_le_sum (fun O _ ↦ hw₁0 O) (empty_mem_powerset D₁))
  have hZ₂0 : 0 < Z₂ := lt_of_lt_of_le (by
    rw [hw₂, oddsWeight, prod_empty]
    exact one_pos) (single_le_sum (fun O _ ↦ hw₂0 O) (empty_mem_powerset D₂))
  -- the event for all elements of `K'`
  set I : Finset (BoxPlaq n) → Finset (BoxLink n) → ℝ := fun O₁ O₂ ↦
    if IsBadDual τ m ρ R lo hi lo' hi' O₁ O₂ then 1 else 0 with hI
  have hI0 : ∀ O₁ O₂, 0 ≤ I O₁ O₂ := fun O₁ O₂ ↦ by
    simp only [hI]; split_ifs <;> norm_num
  have hImono : ∀ {O₁ O₁' O₂ O₂'}, O₁ ⊆ O₁' → O₂ ⊆ O₂' → I O₁ O₂ ≤ I O₁' O₂' :=
    fun {O₁ O₁' O₂ O₂'} h1 h2 ↦ by
      by_cases h : IsBadDual τ m ρ R lo hi lo' hi' O₁ O₂
      · simp only [hI, h, h.mono h1 h2, ite_true, le_refl]
      · simp only [hI, h, ite_false]
        exact hI0 O₁' O₂'
  set K : Finset E := (univ.map (linkEmb n)).map j with hKdef
  have hinl : ∀ p : BoxPlaq n, j (.inl p) ∉ K := fun p h ↦ by
    obtain ⟨l, -, hl⟩ := mem_map.1 ((mem_map' j).1 h)
    exact Sum.inr_ne_inl hl
  have hinr : ∀ l : BoxLink n, j (.inr l) ∈ K := fun l ↦
    mem_map_of_mem j (mem_map_of_mem (linkEmb n) (mem_univ l))
  have hclosed : ∀ B : Finset E,
      closedIn lo' hi' (innerPart j (B \ K)) = closedIn lo' hi' (innerPart j B) := fun B ↦ by
    refine filter_congr fun p _ ↦ not_congr ?_
    rw [mem_innerPart, mem_innerPart, Finset.mem_sdiff]
    exact and_iff_left (hinl p)
  have hopen : ∀ A : Finset E,
      openIn lo' hi' (innerPart j (A ∩ K)) = openIn lo' hi' (innerPart j A) := fun A ↦ by
    refine filter_congr fun l _ ↦ ?_
    rw [mem_innerPart, mem_innerPart, mem_inter]
    exact and_iff_left (hinr l)
  -- the domination
  have h1 : mean S P' (fun O ↦
      if innerPart j O ∩ (cellsIn lo' hi' \ cellsIn lo hi) ∈ goodShells lo hi lo' hi' then 0
        else 1) ≤ mean S P' fun O ↦ I (closedIn lo' hi' (innerPart j (O \ K)))
          (openIn lo' hi' (innerPart j (O ∩ K))) := by
    refine mean_mono hP'0 hP'1 fun O ↦ ?_
    rw [hclosed, hopen]
    split_ifs with h
    · exact hI0 _ _
    · simp only [hI, isBadDual_of_notMem_goodShells hm hR hK hn hlo hhi h, ite_true, le_refl]
  set qD : BoxPlaq n ⊕ BoxLink n → ℝ :=
    Sum.elim (fun p ↦ if p ∈ D₁ then q p else 0) fun _ ↦ 0 with hqD
  set qE : E → ℝ := fun e ↦ if h : ∃ e', j e' = e then qD h.choose else 0 with hqE
  have hqj : ∀ e', qE (j e') = qD e' := fun e' ↦ by
    have h : ∃ e'', j e'' = j e' := ⟨e', rfl⟩
    rw [hqE]
    dsimp only
    rw [dite_eq_left h, j.injective h.choose_spec]
  have hq0' : ∀ e, e ∉ Set.range j → qE e = 0 := fun e he ↦ dite_eq_right he
  have hcases : ∀ e, (∃ x, j (.inl x) = e) ∨ (∃ l, j (.inr l) = e) ∨ e ∉ Set.range j :=
    fun e ↦ by
      by_cases h : e ∈ Set.range j
      · obtain ⟨x | l, rfl⟩ := h
        exacts [.inl ⟨x, rfl⟩, .inr (.inl ⟨l, rfl⟩)]
      · exact .inr (.inr h)
  have h2 := mean_le_product (S := S) hP'0 hP'1 K (q := qE)
    (fun e ↦ by
      rcases hcases e with ⟨x, rfl⟩ | ⟨l, rfl⟩ | h
      · rw [hqj]
        change 0 ≤ if x ∈ D₁ then q x else 0
        split_ifs
        exacts [(hq0 x).le, le_rfl]
      · rw [hqj]
        exact le_rfl
      · rw [hq0' e h])
    (fun e he ↦ by
      rcases hcases e with ⟨x, rfl⟩ | ⟨l, rfl⟩ | h
      · exact absurd he (hinl x)
      · rw [hqj]
        rfl
      · exact hq0' e h)
    (fun e ↦ by
      rcases hcases e with ⟨x, rfl⟩ | ⟨l, rfl⟩ | h
      · rw [hqj]
        change (if x ∈ D₁ then q x else 0) ≤ P' (j (.inl x))
        split_ifs with h
        · have h3 := mem_plaqSet.1 h
          rw [hP', outerValues, ite_eq_left (mem_map_of_mem j (mem_cellsIn_inl.2 h3)), hPq x h3]
        · exact hP'0 _
      · rw [hqj]
        exact hP'0 _
      · rw [hq0' e h]
        exact hP'0 _)
    (F := fun A B ↦ I (closedIn lo' hi' (innerPart j B)) (openIn lo' hi' (innerPart j A)))
    (fun _ _ ↦ hI0 _ _)
    (fun B A A' h ↦ hImono subset_rfl fun l hl ↦ mem_filter.2
      ⟨(mem_filter.1 hl).1, innerPart_mono h (mem_filter.1 hl).2⟩)
    fun A B B' h ↦ hImono (fun x hx ↦ mem_filter.2
      ⟨(mem_filter.1 hx).1, fun h3 ↦ (mem_filter.1 hx).2 (innerPart_mono h h3)⟩) subset_rfl
  simp only [hopen, hclosed] at h1 h2
  -- the plaquettes
  set J : Finset (BoxLink n) → ℝ := fun O₂ ↦
    mean (boxSet n) qD fun B ↦ I (closedIn lo' hi' B) O₂ with hJ
  have h3 : ∀ O₂, J O₂ * Z₁ = ∑ O₁ ∈ D₁.powerset, I O₁ O₂ * w₁ O₁ := fun O₂ ↦
    mean_plaqs_eq hK' hn hq0 hq1 fun O₁ ↦ I O₁ O₂
  -- only the elements of the box count
  have h5 : ∀ A : Finset E, mean S qE (fun B ↦ I (closedIn lo' hi' (innerPart j B))
      (openIn lo' hi' (innerPart j A))) = J (openIn lo' hi' (innerPart j A)) := fun A ↦ by
    rw [mean_map S j hq0']
    simp only [innerPart_map, hqj]
    exact hbox.mean_comp qD _
  simp only [h5] at h2
  rw [sum_bernoulli_innerPart j P' fun A ↦ J (openIn lo' hi' A)] at h2
  -- the links
  have h4 : (∑ A, bernoulli (P' ∘ j) A * J (openIn lo' hi' A)) * Z₂ =
      ∑ X ∈ D₂.powerset, w₂ X * J X :=
    sum_links_eq (P := P' ∘ j) (fun l hl ↦ by
      rw [Function.comp_apply, hP', outerValues,
        ite_eq_left (mem_map_of_mem j (mem_cellsIn_inr.2 hl)), hPp l hl]) hp1 J
  refine (h1.trans h2).trans ?_
  refine le_of_mul_le_mul_right ?_ (mul_pos hZ₁0 hZ₂0)
  refine le_trans (le_of_eq ?_) hε
  calc _ = ((∑ A, bernoulli (P' ∘ j) A * J (openIn lo' hi' A)) * Z₂) * Z₁ := by ring
    _ = ∑ X ∈ D₂.powerset, w₂ X * ∑ O₁ ∈ D₁.powerset, I O₁ X * w₁ O₁ := by
        rw [h4, sum_mul]
        exact sum_congr rfl fun X _ ↦ by rw [mul_assoc, h3]
    _ = ∑ O₁ ∈ D₁.powerset, ∑ X ∈ D₂.powerset, w₂ X * (I O₁ X * w₁ O₁) := by
        simp only [mul_sum]
        exact sum_comm
    _ = _ := by
        refine sum_congr rfl fun O₁ _ ↦ ?_
        rw [sum_filter]
        refine sum_congr rfl fun O₂ _ ↦ ?_
        simp only [hI]
        split_ifs <;> ring

end LGT.CubicCells

end
