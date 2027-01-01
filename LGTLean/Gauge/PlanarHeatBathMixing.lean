/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.PlanarHeatBathGap
import LGTLean.Gauge.PlanarStrip

/-!
# Shortening the mixing length by averaging rectangles

Along the dual path any sufficiently long interval contains a straight strip
or several complete columns. Integrating the rectangle reduces the interaction across
the cut to its boundary partition function. Thus only the short-window scan
pays the original plaquette ratio. The length of the window depends instead
on the much smaller ratio for the *averaged* strip. In particular, if every
boundary product can be realized at arbitrarily small action, the latter
ratio can be made subexponential in the coupling.
-/

noncomputable section

open MeasureTheory Finset

namespace LGT.PlanarChart

open HeatBath

variable {E G : Type*} [Group G] [TopologicalSpace G] [DecidableEq E]
  {w : G → ℝ} {W : Weight E G} {M N k : ℕ} (C : PlanarChart W.val w M N)
  {a r q : ℝ}

private theorem straight_section (hk : 0 < k) (hN : k ≤ N) {m : ℕ} (hm : m + 2 * k < M * N) :
    ∃ i j v : ℕ, i < M ∧ j + k ≤ N ∧ m ≤ v ∧ v + k ≤ m + 2 * k ∧
      ∀ l t : ℕ, l < M → t < N →
        (l = i ∧ j ≤ t ∧ t < j + k ↔
          v ≤ faceIndex 0 N (l, t) ∧ faceIndex 0 N (l, t) < v + k) := by
  have hNp : 0 < N := hk.trans_le hN
  obtain ⟨i, s, hs, hi, hlo, hhi⟩ : ∃ i s : ℕ, s + k ≤ N ∧ i < M ∧
      m ≤ i * N + s ∧ i * N + s + k ≤ m + 2 * k := by
    have h := Nat.div_add_mod m N
    rw [Nat.mul_comm N] at h
    by_cases ht : m % N + k ≤ N
    · exact ⟨m / N, m % N, ht, (Nat.div_lt_iff_lt_mul hNp).mpr (by omega), by omega, by omega⟩
    have h₁ : (m / N + 1) * N < M * N := by rw [Nat.succ_mul]; omega
    refine ⟨m / N + 1, 0, by simpa, Nat.lt_of_mul_lt_mul_right h₁, ?_, ?_⟩
    · rw [Nat.succ_mul]; have := Nat.mod_lt m hNp; omega
    · rw [Nat.succ_mul]; omega
  refine ⟨i, if i % 2 = 0 then s else N - (s + k), i * N + s, hi,
    by split <;> omega, hlo, hhi, ?_⟩
  intro l t _ ht
  by_cases he : l = i
  · subst l
    by_cases hp : i % 2 = 0 <;> simp [faceIndex, hp] <;> omega
  have hne : l + 1 ≤ i ∨ i + 1 ≤ l := by omega
  have huh : l * N + N ≤ i * N ∨ i * N + N ≤ l * N := by
    rw [← Nat.succ_mul, ← Nat.succ_mul]
    exact hne.imp (fun h ↦ Nat.mul_le_mul_right _ h) (fun h ↦ Nat.mul_le_mul_right _ h)
  simp only [faceIndex, Nat.sub_zero]
  split_ifs <;> omega

/-- All active links of a vertical strip already lie in the dual path. -/
theorem strip_subset_dualPath {i j : ℕ} (hi : i < M) (hj : j + k ≤ N) :
    C.strip i j k ⊆ C.dualPath 0 M 0 N := by
  intro e he
  rcases C.exists_of_mem_region he with ⟨l, t, ht, rfl⟩ | ⟨l, t, ht, rfl⟩
  · exact C.h_mem_dualPath (by omega) (by omega) (by omega) (by omega)
  · omega

private theorem two_incident {i j l t : ℕ} {e : E} (he : e ∈ C.region i l j t) :
    ∃ p ∈ Ico i l ×ˢ Ico j t, ∃ q ∈ Ico i l ×ˢ Ico j t,
      p ≠ q ∧ e ∈ C.face p ∧ e ∈ C.face q := by
  rcases C.exists_of_mem_region he with ⟨r, v, h, rfl⟩ | ⟨r, v, h, rfl⟩
  · refine ⟨(r, v - 1), ?_, (r, v), ?_, ?_, ?_, ?_⟩ <;>
      simp [face, Nat.sub_add_cancel (show 1 ≤ v by omega)] <;> omega
  · refine ⟨(r - 1, v), ?_, (r, v), ?_, ?_, ?_, ?_⟩ <;>
      simp [face, Nat.sub_add_cancel (show 1 ≤ r by omega)] <;> omega

variable [IsTopologicalGroup G] [MeasurableSpace G] [Fintype E] [CompactSpace G]
  [T2Space G] [SecondCountableTopology G] [BorelSpace G]
  (hw : PlaquetteBounds w a r) (ν : Measure G) [IsProbabilityMeasure ν]

/-- Worst boundary ratio of the length-`k` strip partition function. The actual
integration is over the `k - 1` internal links only. -/
def StripRatio (k : ℕ) (q : ℝ) : Prop :=
  ∀ i j, i < M → j + k ≤ N →
    ∃ l : ℝ, 0 < l ∧ ∀ x, l ≤ resample (fun _ ↦ ν) (C.strip i j k)
      (∏ b ∈ ({i} : Finset ℕ) ×ˢ Ico j (j + k), C.factor hw b) x ∧
      resample (fun _ ↦ ν) (C.strip i j k)
      (∏ b ∈ ({i} : Finset ℕ) ×ˢ Ico j (j + k), C.factor hw b) x ≤ q * l

/-- A uniform bound on the ratio of partition functions for one rectangle. -/
def RegionRatio (i₀ i₁ j₀ j₁ : ℕ) (q : ℝ) : Prop :=
  ∃ l : ℝ, 0 < l ∧ ∀ x, l ≤ resample (fun _ ↦ ν) (C.region i₀ i₁ j₀ j₁)
    (∏ b ∈ Ico i₀ i₁ ×ˢ Ico j₀ j₁, C.factor hw b) x ∧
    resample (fun _ ↦ ν) (C.region i₀ i₁ j₀ j₁)
    (∏ b ∈ Ico i₀ i₁ ×ˢ Ico j₀ j₁, C.factor hw b) x ≤ q * l

/-- Ratio bound for every rectangle containing at least `k` faces. -/
def AreaRatio (k : ℕ) (q : ℝ) : Prop :=
  ∀ i₀ i₁ j₀ j₁, i₁ ≤ M → j₁ ≤ N → k ≤ (i₁ - i₀) * (j₁ - j₀) →
    C.RegionRatio hw ν i₀ i₁ j₀ j₁ q

theorem AreaRatio.strip (h : C.AreaRatio hw ν k q) : C.StripRatio hw ν k q := by
  intro i j hi hj
  simpa only [RegionRatio, Nat.Ico_succ_singleton, PlanarChart.strip] using h i (i + 1) j (j + k)
    hi hj (by simp)

/-- The indicated spins touch only faces in `I`. On integrating them, the
product of those face factors lies in a fixed interval of ratio `q`. -/
def IntegratedRatio (I : Finset (ℕ × ℕ)) (J : Finset E) (q : ℝ) : Prop :=
  I ⊆ range M ×ˢ range N ∧
    (∀ p ∈ range M ×ˢ range N, p ∉ I → Off J (C.factor hw p)) ∧
    ∃ l : ℝ, 0 < l ∧ ∀ x, l ≤ resample (fun _ ↦ ν) J (∏ b ∈ I, C.factor hw b) x ∧
      resample (fun _ ↦ ν) J (∏ b ∈ I, C.factor hw b) x ≤ q * l

theorem RegionRatio.integrated {i₀ i₁ j₀ j₁ : ℕ} (hi : i₁ ≤ M) (hj : j₁ ≤ N)
    (hr : C.RegionRatio hw ν i₀ i₁ j₀ j₁ q) :
    C.IntegratedRatio hw ν (Ico i₀ i₁ ×ˢ Ico j₀ j₁) (C.region i₀ i₁ j₀ j₁) q := by
  refine ⟨?_, ?_, hr⟩
  · intro p hp
    simp only [mem_product, mem_Ico, mem_range] at hp ⊢
    omega
  intro p hp hn x y h
  simp only [mem_product, mem_Ico, mem_range] at hp hn
  exact congrArg w (C.planarHolonomy_congr hi hj hp.1 hp.2 (by omega) h)

namespace IntegratedRatio

variable {I D : Finset (ℕ × ℕ)} {A B : Finset E} {q' : ℝ}

/-- The ratios multiply for sets of disjoint faces, even when the rectangles
share boundary links. -/
theorem union (h : C.IntegratedRatio hw ν I A q)
    (h' : C.IntegratedRatio hw ν D B q') (hID : Disjoint I D) :
    C.IntegratedRatio hw ν (I ∪ D) (A ∪ B) (q * q') := by
  obtain ⟨hi, hoff, a₁, ha₁, h₁⟩ := h
  obtain ⟨hd, hoff', a₂, ha₂, h₂⟩ := h'
  refine ⟨union_subset hi hd, fun p hp hn ↦
    (hoff p hp (fun h ↦ hn (mem_union_left _ h))).union
      (hoff' p hp (fun h ↦ hn (mem_union_right _ h))), a₁ * a₂, mul_pos ha₁ ha₂, ?_⟩
  let F := ∏ p ∈ I, C.factor hw p
  let H := ∏ p ∈ D, C.factor hw p
  have hf : Off B F :=
    Off.prod fun p hp ↦ hoff' p (hi hp) (disjoint_left.mp hID hp)
  have hh : Off A H :=
    Off.prod fun p hp ↦ hoff p (hd hp) (disjoint_right.mp hID hp)
  have hfac : resample (fun _ ↦ ν) (A ∪ B) (∏ p ∈ I ∪ D, C.factor hw p) =
      resample (fun _ ↦ ν) A F * resample (fun _ ↦ ν) B H := by
    rw [prod_union hID, ← resample_resample, resample_mul _ hf, mul_comm F,
      resample_mul _ (resample_off_of_off _ _ hh), mul_comm]
  intro x
  rw [hfac, mul_apply]
  have h₀ := ha₁.le.trans (h₁ x).1
  have h₀' := ha₂.le.trans (h₂ x).1
  exact ⟨mul_le_mul (h₁ x).1 (h₂ x).1 ha₂.le h₀, (mul_le_mul (h₁ x).2 (h₂ x).2
    h₀' (h₀.trans (h₁ x).2)).trans_eq (by ring)⟩

/-- If all faces have been accounted for, every cut is controlled by this ratio. -/
theorem cut (h : C.IntegratedRatio hw ν (range M ×ˢ range N) A q)
    (hprod : W.val = ∏ p ∈ range M ×ˢ range N, C.factor hw p) (S T : Finset E) :
    (W.marginal (fun _ ↦ ν) A).Cut S T q := by
  obtain ⟨_, _, l, hl, h⟩ := h
  refine ⟨⟨1, fun _ ↦ one_pos⟩, ⟨ContinuousMap.const _ l, fun _ ↦ hl⟩, Off.one _,
    fun _ _ _ ↦ rfl, ?_⟩
  intro x
  change 1 * l ≤ resample (fun _ ↦ ν) A W.val x ∧
    resample (fun _ ↦ ν) A W.val x ≤ q * (1 * l)
  rw [one_mul, hprod]
  exact h x

end IntegratedRatio

omit [IsTopologicalGroup G] [Group G] in
private theorem cut_of_bundle {I T : Finset (ℕ × ℕ)} (ht : T ⊆ I)
    {A B S J : Finset E} (hs : S ⊆ A) (hj : J ⊆ S)
    {u : C(E → G, ℝ)} (hu : ∀ x, 0 < u x) (hoff : Off A u)
    {φ : ℕ × ℕ → C(E → G, ℝ)} (hW : W.val = u * ∏ b ∈ I, φ b)
    (hp : ∀ b ∈ I, ∀ x, 0 < φ b x)
    (ho : ∀ b ∈ I \ T, Off S (φ b) ∨ Off (B ∪ J) (φ b))
    {l : ℝ} (hl : 0 < l) (hb : ∀ x, l ≤ resample (fun _ ↦ ν) J (∏ b ∈ T, φ b) x ∧
      resample (fun _ ↦ ν) J (∏ b ∈ T, φ b) x ≤ q * l) :
    (W.marginal (fun _ ↦ ν) J).Cut S B q := by
  classical
  let D := I \ T
  let L := D.filter (fun b ↦ Off S (φ b))
  let R := D.filter (fun b ↦ ¬ Off S (φ b))
  have hφ (U : Finset (ℕ × ℕ)) (hU : U ⊆ D) (x) : 0 < (∏ b ∈ U, φ b) x := by
    rw [prod_apply]
    exact prod_pos fun b hb ↦ hp b (mem_sdiff.mp (hU hb)).1 x
  let F := u * ∏ b ∈ L, φ b
  let H := ∏ b ∈ R, φ b
  have hF : Off S F := (hoff.subset hs).mul (Off.prod fun _ h ↦ (mem_filter.mp h).2)
  have hH : Off (B ∪ J) H := Off.prod fun b h ↦
    (ho b (mem_filter.mp h).1).resolve_left (mem_filter.mp h).2
  have hF₀ (x) : 0 < F x := mul_pos (hu x) (hφ L (filter_subset _ _) x)
  have hH₀ (x) : 0 < H x := hφ R (filter_subset _ _) x
  have he : W.val = F * H * ∏ b ∈ T, φ b := by
    unfold F H L R D
    rw [hW, mul_assoc u, prod_filter_mul_prod_filter_not, mul_assoc, prod_sdiff ht]
  have hm : (W.marginal (fun _ ↦ ν) J).val =
      F * H * resample (fun _ ↦ ν) J (∏ b ∈ T, φ b) := by
    change resample _ _ W.val = _
    rw [he, resample_mul _ ((hF.subset hj).mul (hH.subset subset_union_right))]
  refine ⟨⟨H, hH₀⟩, ⟨l • F, fun x ↦ mul_pos hl (hF₀ x)⟩, hH.subset subset_union_left,
    hF.smul _, ?_⟩
  intro x
  rw [hm]
  change H x * (l * F x) ≤ F x * H x * _ ∧ F x * H x * _ ≤ q * (H x * (l * F x))
  rw [show H x * (l * F x) = F x * H x * l by ring, mul_left_comm q]
  exact ⟨mul_le_mul_of_nonneg_left (hb x).1 (mul_pos (hF₀ x) (hH₀ x)).le,
    mul_le_mul_of_nonneg_left (hb x).2 (mul_pos (hF₀ x) (hH₀ x)).le⟩

private def Sections (c : ℕ) (q : ℝ) : Prop :=
  ∀ m, m + c < M * N →
    ∃ i₀ i₁ j₀ j₁ v u : ℕ, i₁ ≤ M ∧ j₁ ≤ N ∧ m ≤ v ∧ v < u ∧ u ≤ m + c ∧
      C.dualPath i₀ i₁ j₀ j₁ ⊆ C.dualPath 0 M 0 N ∧
      (∀ p ∈ range M ×ˢ range N, p ∈ Ico i₀ i₁ ×ˢ Ico j₀ j₁ ↔
        v ≤ faceIndex 0 N p ∧ faceIndex 0 N p < u) ∧
      C.RegionRatio hw ν i₀ i₁ j₀ j₁ q

private theorem resample_dualPath [ν.IsHaarMeasure] {i₀ i₁ j₀ j₁ : ℕ}
    (hi : i₁ ≤ M) (hj : j₁ ≤ N) :
    let F := ∏ b ∈ Ico i₀ i₁ ×ˢ Ico j₀ j₁, C.factor hw b
    resample (fun _ ↦ ν) (C.dualPath i₀ i₁ j₀ j₁) F =
      resample (fun _ ↦ ν) (C.region i₀ i₁ j₀ j₁) F := by
  obtain ⟨u, hu, hoff, he⟩ := C.factorization hw (i₀ := i₀) (j₀ := j₀) hi hj
  have h := congrArg Weight.val (C.marginal_dualPath ν hw hi hj i₀ j₀)
  simp only [Weight.marginal, he, resample_mul _ hoff,
    resample_mul _ (hoff.subset (C.dualPath_subset_region hi hj))] at h
  ext x
  exact mul_left_cancel₀ (hu x).ne' (DFunLike.congr_fun h x)

private theorem section_marginalCut [ν.IsHaarMeasure] {d : ℕ} (hq : 1 ≤ q)
    (hratio : C.Sections hw ν d q) (p : E → ℕ)
    (hp : ∀ e ∈ C.dualPath 0 M 0 N, p e < M * N)
    (hinj : Set.InjOn (faceIndex 0 N) ↑(range M ×ˢ range N))
    (hinc : ∀ b ∈ range M ×ˢ range N, ∀ e ∈ C.dualPath 0 M 0 N, e ∈ C.face b →
      faceIndex 0 N b ≤ p e ∧ p e ≤ faceIndex 0 N b + 1) (m : ℕ) :
    let A := C.dualPath 0 M 0 N
    W.MarginalCut (fun _ ↦ ν) A (A.filter fun e ↦ m ≤ p e)
      (A.filter fun e ↦ m + d ≤ p e) q := by
  let A := C.dualPath 0 M 0 N
  let I := range M ×ˢ range N
  dsimp only
  by_cases hm : m + d < M * N
  case neg =>
    have he : (A.filter fun e ↦ m + d ≤ p e) = ∅ := by
      refine eq_empty_of_forall_notMem fun e h ↦ ?_
      obtain ⟨he, hle⟩ := mem_filter.mp h
      exact hm (hle.trans_lt (hp _ he))
    rw [he]
    refine ⟨∅, ∅, subset_rfl, empty_subset _, empty_subset _, ?_⟩
    let U := W.marginal (fun _ ↦ ν) ∅
    refine ⟨⟨1, fun _ ↦ one_pos⟩, U, Off.one _, fun x y h ↦
      congrArg U.val (funext fun e ↦ h e (by simp)), ?_⟩
    intro x
    change 1 * U.val x ≤ U.val x ∧ U.val x ≤ q * (1 * U.val x)
    rw [one_mul]
    exact ⟨le_rfl, le_mul_of_one_le_left (U.pos x).le hq⟩
  obtain ⟨i₀, i₁, j₀, j₁, v, u, hi, hj, hlo, hvu, hhi, hsub, ha, hr⟩ := hratio m hm
  let T := Ico i₀ i₁ ×ˢ Ico j₀ j₁
  let S := A.filter fun e ↦ v + 1 ≤ p e
  let J := C.dualPath i₀ i₁ j₀ j₁
  have hT : T ⊆ I := by
    intro b h
    simp only [T, I, mem_product, mem_Ico, mem_range] at h ⊢
    omega
  have hJ (e : E) (he : e ∈ J) : e ∈ A ∧ v < p e ∧ p e < u := by
    obtain ⟨b, hb, b', hb', hne, h₁, h₂⟩ := C.two_incident
      (C.dualPath_subset_region hi hj he)
    have he' := hsub he
    have h₃ := hinc b (hT hb) e he' h₁
    have h₄ := hinc b' (hT hb') e he' h₂
    have h₅ := (ha b (hT hb)).mp hb
    have h₆ := (ha b' (hT hb')).mp hb'
    have h₇ : faceIndex 0 N b ≠ faceIndex 0 N b' := fun h ↦ hne (hinj (hT hb) (hT hb') h)
    exact ⟨he', by omega⟩
  have hs : J ⊆ S := fun _ he ↦ mem_filter.mpr ⟨(hJ _ he).1, (hJ _ he).2.1⟩
  refine ⟨S, J, ?_, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨he, h⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨he, by omega⟩
  · intro e he
    obtain ⟨he, h⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨he, by omega⟩
  · intro e he
    refine mem_sdiff.mpr ⟨hs he, fun h ↦ ?_⟩
    have := (hJ _ he).2.2
    have := (mem_filter.mp h).2
    omega
  · obtain ⟨l, hl, hb⟩ := hr
    rw [← C.resample_dualPath hw ν hi hj] at hb
    obtain ⟨f, hu, hoff, he⟩ := C.factorization hw (i₀ := 0) (j₀ := 0) le_rfl le_rfl
    rw [← range_eq_Ico, ← range_eq_Ico] at he
    refine cut_of_bundle ν hT (filter_subset _ _) hs hu
      (hoff.subset (C.dualPath_subset_region le_rfl le_rfl)) he
      (fun _ _ _ ↦ hw.pos _) ?_ hl hb
    rintro ⟨l, t⟩ ht
    obtain ⟨hb, hn⟩ := mem_sdiff.mp ht
    have h := mt (ha (l, t) hb).mpr hn
    rcases show faceIndex 0 N (l, t) < v ∨ u ≤ faceIndex 0 N (l, t) by omega with h | h
    · left
      apply C.off_factor
      refine disjoint_left.mpr fun e he hf ↦ ?_
      obtain ⟨he, hle⟩ := mem_filter.mp he
      have := hinc _ hb e he hf
      omega
    · right
      apply C.off_factor
      refine disjoint_left.mpr fun e he hf ↦ ?_
      rcases mem_union.mp he with he | he
      · obtain ⟨he, hn⟩ := mem_sdiff.mp he
        have := hinc _ hb e he hf
        exact hn (mem_filter.mpr ⟨he, by omega⟩)
      · have := hinc _ hb e (hJ _ he).1 hf
        have := (hJ _ he).2.2
        omega

/-- A seam link touching only two strips has marginal ratio at most `q²`.
Each of the two strip integrations contributes one factor `q`. -/
theorem StripRatio.marginal_cut {i j l m : ℕ} (hi : i < M) (hj : j + k ≤ N)
    (hl : l < M) (hm : m + k ≤ N) (hsep : i ≠ l ∨ j + k ≤ m ∨ m + k ≤ j)
    {e : E} (he : ∀ p ∈ range M ×ˢ range N, e ∈ C.face p →
      p ∈ ({i} : Finset ℕ) ×ˢ Ico j (j + k) ∪ ({l} : Finset ℕ) ×ˢ Ico m (m + k))
    (hprod : W.val = ∏ p ∈ range M ×ˢ range N, C.factor hw p)
    (hr : C.StripRatio hw ν k q) :
    (W.marginal (fun _ ↦ ν) (C.strip i j k ∪ C.strip l m k)).Cut {e} {e} (q ^ 2) := by
  let J := C.strip i j k ∪ C.strip l m k
  let S := {e} ∪ J
  let T := ({i} : Finset ℕ) ×ˢ Ico j (j + k)
  let U := ({l} : Finset ℕ) ×ˢ Ico m (m + k)
  have htu : Disjoint T U := by
    refine disjoint_left.mpr ?_
    rintro ⟨r, t⟩ h h'
    simp only [T, U, mem_product, mem_singleton, mem_Ico] at h h'
    omega
  have h₁ : C.IntegratedRatio hw ν T (C.strip i j k) q := by
    have h : C.RegionRatio hw ν i (i + 1) j (j + k) q := by
      simpa only [RegionRatio, Nat.Ico_succ_singleton, strip] using hr i j hi hj
    simpa only [Nat.Ico_succ_singleton, T, strip] using h.integrated C hw ν hi hj
  have h₂ : C.IntegratedRatio hw ν U (C.strip l m k) q := by
    have h : C.RegionRatio hw ν l (l + 1) m (m + k) q := by
      simpa only [RegionRatio, Nat.Ico_succ_singleton, strip] using hr l m hl hm
    simpa only [Nat.Ico_succ_singleton, U, strip] using h.integrated C hw ν hl hm
  obtain ⟨ht, hoff, a', ha', h⟩ := h₁.union C hw ν h₂ htu
  have hh : (W.marginal (fun _ ↦ ν) J).Cut S S (q ^ 2) := by
    rw [sq]
    refine cut_of_bundle ν ht (A := S) subset_rfl subset_union_right (u := 1)
      (fun _ ↦ one_pos) (Off.one _) (φ := C.factor hw) (by rw [hprod, one_mul])
      (fun _ _ _ ↦ hw.pos _) ?_ ha' h
    intro p hp
    obtain ⟨hp, hn⟩ := mem_sdiff.mp hp
    left
    refine Off.union (C.off_factor hw ?_) (hoff p hp hn)
    exact disjoint_singleton_left.mpr fun h ↦ hn (he p hp h)
  exact hh.subset subset_union_left subset_union_left

variable [ν.IsHaarMeasure]

private theorem dualPath_of_sections {c : ℕ} (hq : 1 ≤ q)
    (hratio : C.Sections hw ν c q) :
    W.Poincare (fun _ ↦ ν) (C.dualPath 0 M 0 N) (32 * (2 * c + 1 : ℝ) * q * r) ∧
    W.Tensorizes (fun _ ↦ ν) (C.dualPath 0 M 0 N)
      (15360 * (2 * c + 1 : ℝ) * q * r * (1 + Real.log q) * (1 + Real.log r)) := by
  obtain ⟨p, hp, hbound, hinj, hinc, hcut, hs, hb⟩ := C.dualPath_scan ν hw le_rfl le_rfl 0 0
  rw [← range_eq_Ico, ← range_eq_Ico] at hinj hinc
  simp only [Nat.sub_zero] at hbound
  have hc := C.section_marginalCut hw ν hq hratio p hbound hinj hinc
  constructor
  · intro f
    simpa only [Nat.cast_one] using W.energy_le_of_order_of_marginal (fun _ ↦ ν) _ p hp hq hc
      (d := 1) (by decide) hs (zero_le_one.trans hw.one_le) hb f
  simpa only [Nat.cast_one] using W.tensorizes_of_order_of_marginal (fun _ ↦ ν)
    _ p hp hw.one_le hcut hq hc (d := 1) (by decide) hs le_rfl hb

omit [ν.IsHaarMeasure] in
private theorem strip_sections {c : ℕ} (hk : 0 < k) (hN : k ≤ N) (hc : 2 * k ≤ c)
    (hratio : C.StripRatio hw ν k q) : C.Sections hw ν c q := by
  intro m hm
  obtain ⟨i, j, v, hi, hj, hlo, hhi, ha⟩ := straight_section (M := M) (m := m) hk hN (by omega)
  refine ⟨i, i + 1, j, j + k, v, v + k, hi, hj, hlo, by omega, by omega,
    (C.dualPath_subset_region hi hj).trans (C.strip_subset_dualPath hi hj), ?_, ?_⟩
  · rintro ⟨l, t⟩ hp
    simp only [mem_product, mem_range, Nat.Ico_succ_singleton, mem_singleton, mem_Ico] at hp ⊢
    exact ha l t hp.1 hp.2
  simpa only [RegionRatio, Nat.Ico_succ_singleton, PlanarChart.strip] using hratio i j hi hj

/-- Finite scans only pay the original ratio `r` once. The other factor is the
ratio `q` after averaging a strip of `k` faces. -/
theorem poincare_dualPath_of_stripRatio (hq : 1 ≤ q) (hk : 0 < k) (hN : k ≤ N)
    (hratio : C.StripRatio hw ν k q) :
    W.Poincare (fun _ ↦ ν) (C.dualPath 0 M 0 N) (32 * (4 * k + 1 : ℝ) * q * r) := by
  rw [show (4 * (k : ℝ)) = 2 * ↑(2 * k) by push_cast; ring]
  exact (C.dualPath_of_sections hw ν hq (C.strip_sections hw ν hk hN le_rfl hratio)).1

omit [ν.IsHaarMeasure] in
private theorem column_sections (hN : N < k) (hratio : C.AreaRatio hw ν k q) :
    C.Sections hw ν (3 * k) q := by
  intro m hm
  have hn : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; simp at hm)
  let i := m / N + 1
  let l := i + (k / N + 1)
  have hi : m < i * N := (Nat.div_lt_iff_lt_mul hn).mp (by unfold i; omega)
  have hi' : i * N ≤ m + N := by
    unfold i
    rw [Nat.succ_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
  have hl : k < (k / N + 1) * N := (Nat.div_lt_iff_lt_mul hn).mp (by omega)
  have hu : l * N ≤ m + 3 * k := by
    unfold l
    rw [Nat.add_mul i (k / N + 1) N, Nat.succ_mul (k / N) N]
    have := Nat.div_mul_le_self k N
    omega
  have hl' := Nat.lt_of_mul_lt_mul_right (hu.trans_lt hm)
  have hv : i * N < l * N := by
    unfold l
    rw [Nat.add_mul i (k / N + 1) N]
    omega
  refine ⟨i, l, 0, N, i * N, l * N, hl'.le, le_rfl, hi.le, hv, hu,
    C.dualPath_mono (Nat.zero_le _) hl'.le, ?_, hratio i l 0 N hl'.le le_rfl ?_⟩
  · rintro ⟨s, t⟩ hp
    simp only [mem_product, mem_range, mem_Ico] at hp ⊢
    have h (v) : v * N ≤ faceIndex 0 N (s, t) ↔ v ≤ s := by
      have ht : s * N ≤ faceIndex 0 N (s, t) ∧ faceIndex 0 N (s, t) < (s + 1) * N := by
        simp only [faceIndex, Nat.sub_zero, Nat.succ_mul]
        split <;> omega
      constructor
      · intro hx
        exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_right (hx.trans_lt ht.2))
      exact fun hx ↦ (Nat.mul_le_mul_right _ hx).trans ht.1
    simp only [lt_iff_not_ge, h]
    omega
  unfold l
  rw [Nat.add_sub_cancel_left, Nat.sub_zero]
  exact hl.le

/-- An area threshold gives both a Poincaré inequality and entropy
tensorization on the dual path. Short columns are grouped into bundles
of complete columns. Long columns contain suitable straight strips. -/
theorem dualPath_of_areaRatio (hq : 1 ≤ q) (hk : 0 < k)
    (hratio : C.AreaRatio hw ν k q) :
    W.Poincare (fun _ ↦ ν) (C.dualPath 0 M 0 N) (32 * (6 * k + 1 : ℝ) * q * r) ∧
    W.Tensorizes (fun _ ↦ ν) (C.dualPath 0 M 0 N)
      (15360 * (6 * k + 1 : ℝ) * q * r * (1 + Real.log q) * (1 + Real.log r)) := by
  rw [show (6 * (k : ℝ)) = 2 * ↑(3 * k) by push_cast; ring]
  refine C.dualPath_of_sections hw ν hq ?_
  rcases le_or_gt k N with hN | hN
  · exact C.strip_sections hw ν hk hN (by omega) (hratio.strip C hw ν)
  exact C.column_sections hw ν hN hratio

/-- The variance part of `dualPath_of_areaRatio`. -/
theorem poincare_dualPath_of_areaRatio (hq : 1 ≤ q) (hk : 0 < k)
    (hratio : C.AreaRatio hw ν k q) :
    W.Poincare (fun _ ↦ ν) (C.dualPath 0 M 0 N) (32 * (6 * k + 1 : ℝ) * q * r) :=
  (C.dualPath_of_areaRatio hw ν hq hk hratio).1

include hw in
/-- A path entropy bound extends to all interior links. With small steps
the extra term depends on the logarithm of the local plaquette ratio. -/
theorem tensorizes_extend_of_smallStar {D : (E → G) → ℝ} {V : Set G} {K β c δ ε : ℝ}
    {n : ℕ} (hβ : 0 ≤ β) (hW : ∀ x, W.val x = Real.exp (β * (c - D x)))
    (hD : SmallChanges D V δ) (hδ : 0 ≤ δ) (hε : 4 * δ ≤ ε)
    (hn : 0 < n) (hr : ∀ g : G, ∃ l : List G, l.length = n ∧ l.prod = g ∧
      ∀ h ∈ l, (∀ x : G, x⁻¹ * h * x ∈ V) ∧ h⁻¹ ∈ V)
    (hK : 0 ≤ K) (h : W.Tensorizes (fun _ ↦ ν) (C.dualPath 0 M 0 N) K) :
    W.Tensorizes (fun _ ↦ ν) (C.region 0 M 0 N)
      (K + (2 + 64 * (1 + 2 * Real.log (r ^ 2)) * n ^ 2 * 4 * Real.exp (β * ε)) * 2) := by
  have h₁ := one_le_pow₀ hw.one_le (n := 2)
  have hl := Real.log_nonneg h₁
  have : ν.IsMulRightInvariant := RepFunctions.isMulRightInvariant_of_compactSpace ν
  refine C.tensorizes_extend_dualPath ν le_rfl le_rfl hK (by positivity) h ?_
  intro i j hi hj e he S hm F
  obtain ⟨σ, ht, hc, hs⟩ := C.exists_smallStar hw ν hi hj hβ hW hD hδ hε hr
  have hcut := C.cut_singleton hw le_rfl le_rfl (C.vertexStar_subset_region hi hj
    le_rfl le_rfl (Nat.zero_le _) hi (Nat.zero_le _) hj he)
  refine (σ.entropy_insert_of_smallSteps ν (ht e he) he hm h₁ hcut hn
    (Real.exp_pos _).le hs F).trans (add_le_add le_rfl ?_)
  apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun _ _ ↦ W.entropy_nonneg _ _ _)
  gcongr

variable {u : G → ℝ} {s β c ε δ : ℝ} {V : Set G}

omit [Fintype E] [DecidableEq E] [CompactSpace G] [T2Space G] [MeasurableSpace G]
  [SecondCountableTopology G] [BorelSpace G] in
private theorem strip_product (hw' : ∀ g, w g = Real.exp (β * (c - u g)))
    (x : E → G) (i j k : ℕ) :
    (∏ b ∈ ({i} : Finset ℕ) ×ˢ Ico j (j + k), C.factor hw b) x =
      Real.exp (β * (k * c - C.stripSum u x i j k)) := by
  simp [prod_apply, factor, hw', ← Real.exp_sum, ← mul_sum, sum_sub_distrib,
    stripSum, sum_const, nsmul_eq_mul]

/-- The partition function of a strip is almost insensitive to the boundary
when every group element admits a cheap filling. Uniform continuity is needed
only for changes of the interior links. -/
theorem stripRatio_of_fillings (hβ : 0 ≤ β)
    (hw' : ∀ g, w g = Real.exp (β * (c - u g)))
    (hu : ∀ g h, u (h * g * h⁻¹) = u g) (hu₀ : ∀ g, 0 ≤ u g)
    (hfill : CanFill u k s) (hV : IsOpen V) (h1 : (1 : G) ∈ V)
    (hδ : 0 ≤ δ) (he : k * δ ≤ ε) (hvar : SmallChanges (C.total u) V δ) :
    C.StripRatio hw ν k ((ν.real V ^ k)⁻¹ * Real.exp (β * (s + ε))) := by
  intro i j hi hj
  let H : C(E → G, ℝ) := ContinuousMap.const _ (k * c)
  let d (x) := C.stripSum u x i j k
  have hp : 0 < ν.real V :=
    ENNReal.toReal_pos (hV.measure_pos ν ⟨1, h1⟩).ne' (measure_ne_top _ _)
  refine ⟨ν.real V ^ k * Real.exp (β * (k * c - (s + ε))), by positivity, ?_⟩
  refine resample_of_fillings ν (H := H) (d := d) hβ
    (fun x ↦ C.strip_product hw hw' x i j k) (fun _ _ _ ↦ rfl)
    (fun _ ↦ sum_nonneg fun _ _ ↦ hu₀ _)
    (fun _ _ h ↦ C.total_sub_of_strip hi hj u h) ?_
    hV h1 (C.strip_card i j k) hδ he hvar
  intro x
  obtain ⟨l, hl, hprod, hcost⟩ := hfill (C.stripHol x i j k)
  obtain ⟨y, hy, hfy⟩ := C.fill_strip hi hj x l hl hprod
  exact ⟨y, hy, (hfy u hu).le.trans hcost⟩

end LGT.PlanarChart
