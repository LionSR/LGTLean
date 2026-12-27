/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.PhaseExploration
import LGTLean.Net.WiredTori

/-!
# The wired phase on a torus, with its probability retained

Keep an increasing phase restriction when exploring bad chains from the outside.
The contribution from a failed exploration is bounded by the mass of that
restriction *and* failure. In particular it is bounded by the mixed event in
the phase incompatible with a nontrivial twist.
-/

open Filter Finset LGT.Clusters LGT.HomogeneousClusters LGT.BadChains LGT.DecisionTree

noncomputable section

namespace LGT.RandomCluster

variable {E : Type*} [Fintype E] [DecidableEq E] {G : Type*} [CommGroup G] [Finite G]
  {K : E → Subgroup G} {D D' : Subgroup G} {a : E → ℝ}

/-- Retaining an increasing event throughout a wired exploration. -/
theorem wired_le_restrictedMean (ha : ∀ e, 0 < a e) {A : Finset E → Prop} (hA : Monotone A)
    {f : Finset E → ℝ} (h0 : ∀ O, 0 ≤ f O) (hf : Monotone f) {R : Finset E → Finset E}
    {P : Finset E → Finset E → Prop} {Good : Finset E → Prop} (hself : ∀ O, P O O)
    (hmono : ∀ O O₁ O₂, O₁ ⊆ O₂ → P O O₁ → P O O₂)
    (hR : ∀ O O', O' ∩ R O = O ∩ R O → P O O' → R O' = R O ∧ P O' = P O ∧ (Good O' ↔ Good O))
    (hgood : ∀ O, Good O → ∃ (D'' N : Subgroup G), D'' ≤ D' ∧
      (∀ e ∈ R O, D'' ≤ K e) ∧ D'' ⊔ N = comp K D (O ∩ R O) ∧
        Disjoint D'' N ∧ (∀ e ∉ R O, N ≤ K e) ∧ ∀ O₁, f O₁ = f (O₁ \ R O)) :
    mean (weight K a D') f * restrictedMean (weight K a D) (fun O ↦ A O ∧ Good O) (fun _ ↦ 1) ≤
      restrictedMean (weight K a D) A f := by
  classical
  let R' := fun O ↦ if A O then R O else univ
  let P' := fun O O' ↦ if A O then P O O' ∧ A O' else True
  refine mean_mul_good_le_of_exploration (R := R') (P := P') (K' := K)
    (Good := fun O ↦ A O ∧ Good O) ha (fun O ↦ by split <;> first | exact h0 _ | exact le_rfl)
    (fun O ↦ ?_) (fun O O₁ O₂ h h1 ↦ ?_) (fun O O' h1 h2 ↦ ?_) (fun O hO ↦ ?_)
  · simp [P', hself]
  · by_cases ho : A O
    · simp only [P', ho, ↓reduceIte] at h1 ⊢
      exact ⟨hmono O O₁ O₂ h h1.1, hA h h1.2⟩
    · simp [P', ho]
  · by_cases ho : A O
    · simp only [P', R', ho, ↓reduceIte] at h1 h2
      obtain ⟨hr, hp, hg⟩ := hR _ _ h1 h2.1
      simp only [P', R', ho, h2.2, ↓reduceIte, hr, hp, hg, and_self, iff_self]
    · have h : O' = O := by simpa [R', ho] using h1
      simp [h]
  · obtain ⟨D'', N, h1, h2, h3, h4, h5, h6⟩ := hgood O hO.2
    simp only [R', P', hO.1, ↓reduceIte]
    exact ⟨D'', N, f, h1, h2, fun _ _ ↦ trivial, h3, h4, h5, hf, h6, fun _ ↦ le_rfl,
      fun O' _ h ↦ le_of_eq (ite_eq_left h.2).symm⟩

end LGT.RandomCluster

namespace LGT.SpaceTime

open RandomCluster

variable {d M N r n ℓ : ℕ} [NeZero M] [NeZero N] [NeZero r]
  {G : Type*} [CommGroup G] [Finite G] {x₀ : Vertex d M N}

/-- The wired mean bounds the restricted joint mean from below if no chain of
bad cells reaches the support. -/
theorem wired_mul_good_le {a : Bond d M (N * r) → ℝ}
    (ha : ∀ e, 0 < a e) (hd : 1 ≤ d) (hM : 2 * n + 2 ≤ M) (hN : 2 * n + 2 ≤ N)
    {B : Finset (Vertex d M (N * r))}
    (hB : ∀ b ∈ B, ∀ z, cellDist x₀ z ≤ n → b ∉ cellColumn r z)
    {I : Finset (Bond d M (N * r))}
    (hI : ∀ e ∈ I, ∃ z, cellDist x₀ z ≤ ℓ ∧ e ∈ cellBlock r z)
    {A : Finset (Bond d M (N * r)) → Prop} (hA : Monotone A)
    {f : Finset (Bond d M (N * r)) → ℝ} (hf0 : ∀ O, 0 ≤ f O) (hf : Monotone f)
    (hloc : ∀ O, f O = f (O ∩ I)) :
    mean (clusterWeight G ends a B) f * restrictedMean (clusterWeight G ends a ∅)
      (fun O ↦ A O ∧ AllFree n ℓ x₀ O) (fun _ ↦ 1) ≤
        restrictedMean (clusterWeight G ends a ∅) A f := by
  classical
  refine wired_le_restrictedMean (K := fun e ↦ constOn G (ends e))
    (R := fun O ↦ revealed r (outCells n x₀ O) x₀) (P := fun O ↦ Linked (outCells n x₀ O) x₀)
    ha hA hf0 hf (fun O ↦ linked_self n x₀ O) (fun _ _ _ h h1 ↦ h1.mono h)
    (fun O O' h1 h2 ↦ ?_) fun O hO ↦ ?_
  · unfold AllFree
    rw [outCells_eq hd h1 h2]
    exact ⟨rfl, rfl, Iff.rfl⟩
  let S := outCells n x₀ O
  have hx : x₀ ∉ S := fun h ↦
    (hO x₀ (((isSystem_cells d M N r).dist_self x₀).trans_le (Nat.zero_le _))).2
      ⟨x₀, h, cellAdj_self hd x₀⟩
  obtain ⟨h1, h2⟩ := exists_factor (G := G) hd hM hN hx
  have hb : B ⊆ outer r S x₀ := fun b h ↦ by
    obtain ⟨m, j, hj, hj'⟩ := exists_slabTime b.2
    have hz : b ∈ cellColumn r ((b.1, m) : Vertex d M N) := ⟨j, hj.le, Prod.ext rfl hj'⟩
    refine mem_outer.mpr ⟨_, fun h' ↦ ?_, hz⟩
    exact hB b h _ (not_lt.mp fun ht ↦ h'.2 ⟨_, mem_outCells_of_lt ht, cellAdj_self hd _⟩) hz
  refine ⟨constOn G (outer r S x₀), _, constOn_anti _ hb,
    fun _ he ↦ constOn_anti _ (ends_subset_outer he), h1, h2, fun e he g hg u hu v hv ↦ ?_,
    fun O' ↦ ?_⟩
  · exact (hg.1 u (inner_of_notMem_revealed hd he hu)).trans
      (hg.1 v (inner_of_notMem_revealed hd he hv)).symm
  · rw [hloc, hloc (O' \ _)]
    congr 1
    ext e
    by_cases h : e ∈ I
    · obtain ⟨z, hz, hez⟩ := hI e h
      have he : e ∉ revealed r S x₀ := fun h' ↦ mem_revealed.mp h' z hez (hO z hz)
      simp [h, show e ∉ revealed r (outCells n x₀ O) x₀ from he]
    · simp [h]

variable {K : Type*} [CommGroup K] [Fintype K]

local notation "E" => Bond 2 M (M * r)

/-- On the phase incompatible with the twist, the wired mean in the outer box is
a lower bound for increasing local means, with the mixed-event error. -/
theorem wired_le_restrictedMean_twist {γ : Fin 2 → K} {k : K}
    {m : ℕ} (hn : 2 * n < M) (hm : 2 * (m + (ℓ + 1)) + 2 ≤ M)
    {I J : Finset E} (hIJ : I ⊆ J) {x : Vertex 2 M M}
    (hI : ∀ e ∈ I, ∃ z, cellDist x z ≤ ℓ ∧ e ∈ cellBlock r z)
    (hB : ∀ v ∈ outerEnds J, ∀ z, cellDist x z ≤ m + (ℓ + 1) → v ∉ cellColumn r z)
    {a b q : ℝ} (ha : 0 < a) (hb : 0 < b) (hq : 0 < q)
    {f : Finset E → ℝ} (hf : Monotone f) (hloc : ∀ O, f O = f (O ∩ I))
    (hf0 : ∀ O, 0 ≤ f O) (hf1 : ∀ O, f O ≤ 1) :
    let A := fun O : Finset E ↦ ¬(slitSpins γ (fun _ ↦ k) O).Nonempty
    let B := fun O : Finset E ↦ (∃ y, Reach ends O (far (dist r) y n) y) ∧
      ∃ z, FarBad (IsBadCell r) CellAdj cellDist z m O
    let μ : Finset E → ℝ := clusterWeight K ends (odds q a b r) ∅
    boxMean (fun e ↦ constOn K (ends e)) (constOn K (outerEnds J)) (odds q a b r) J f *
      prob K q a b r A ≤ restrictedMean μ A f + prob K q a b r B := by
  classical
  intro A B μ
  have hw : ∀ e : E, 0 < odds q a b r e := odds_pos hq ha hb (Nat.cast_pos.mpr (NeZero.pos _))
  have hμ : ∀ O, 0 < μ O := clusterWeight_pos hw ∅
  have hA : Monotone A := fun _ _ h hn hp ↦ hn (slitSpins_antitone γ k h hp)
  let Gd := fun O : Finset E ↦ AllFree (m + (ℓ + 1)) ℓ x O
  let c := mean (clusterWeight K ends (odds q a b r) (outerEnds J)) f
  have hgood (O) (hp : A O) (hb : ¬ B O) : A O ∧ Gd O := by
    refine ⟨hp, ?_⟩
    by_contra hn'
    obtain ⟨s, -, hs⟩ := exists_farBad_of_not_allFree (Nat.le_add_left _ _) hn'
    rw [Nat.add_sub_cancel] at hs
    exact hp (slitSpins_nonempty_of_short _ _ hn fun y hy ↦ hb ⟨⟨y, hy⟩, s, hs⟩)
  have hc : 0 ≤ c :=
    div_nonneg (sum_nonneg fun _ _ ↦ mul_nonneg (hf0 _) (clusterWeight_pos hw _ _).le)
      (sum_nonneg fun _ _ ↦ (clusterWeight_pos hw _ _).le)
  have hc' : c ≤ 1 := mean_le_one (clusterWeight_pos hw _) hf1
  have h1 := restrictedMean_prob_le hμ hgood hc hc'
  have h2 := wired_mul_good_le (G := K) hw (by decide : 1 ≤ 2) hm hm hB hI hA hf0 hf hloc
  refine le_trans ?_ (h1.trans (add_le_add_left h2 _))
  have h3 (O) : f O = f (O ∩ J) := by
    rw [hloc, hloc (O ∩ J), inter_assoc, inter_eq_right.mpr hIJ]
  exact mul_le_mul_of_nonneg_right (boxMean_le_mean hw hf h3)
    (div_nonneg (sum_nonneg fun O _ ↦ mul_nonneg (by dsimp only; split <;> norm_num) (hμ O).le)
      (sum_nonneg fun _ _ ↦ (hμ _).le))

end LGT.SpaceTime

end
