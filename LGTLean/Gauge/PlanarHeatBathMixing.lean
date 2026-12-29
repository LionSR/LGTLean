/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.PlanarHeatBathGap
import LGTLean.Gauge.PlanarStrip

/-!
# Shortening the mixing length by averaging strips

Along the dual path any sufficiently long interval contains a straight strip.
Integrating the interior links of such a strip reduces the interaction across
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

omit [IsTopologicalGroup G] [Group G] in
private theorem cut_of_bundle {I T : Finset (ℕ × ℕ)} (ht : T ⊆ I)
    {A S J : Finset E} (hs : S ⊆ A) (hj : J ⊆ S)
    {u : C(E → G, ℝ)} (hu : ∀ x, 0 < u x) (hoff : Off A u)
    {φ : ℕ × ℕ → C(E → G, ℝ)} (hW : W.val = u * ∏ b ∈ I, φ b)
    (hp : ∀ b ∈ I, ∀ x, 0 < φ b x)
    (ho : ∀ b ∈ I \ T, Off S (φ b) ∨ Off ((A \ S) ∪ J) (φ b))
    {l : ℝ} (hl : 0 < l) (hb : ∀ x, l ≤ resample (fun _ ↦ ν) J (∏ b ∈ T, φ b) x ∧
      resample (fun _ ↦ ν) J (∏ b ∈ T, φ b) x ≤ q * l) :
    (W.marginal (fun _ ↦ ν) J).Cut S (A \ S) q := by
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
  have hH : Off ((A \ S) ∪ J) H := Off.prod fun b h ↦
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

private theorem strip_marginalCut (hq : 1 ≤ q) (hk : 0 < k) (hN : k ≤ N)
    (hratio : C.StripRatio hw ν k q) (p : E → ℕ)
    (hp : ∀ e ∈ C.dualPath 0 M 0 N, p e < M * N)
    (hinj : Set.InjOn (faceIndex 0 N) ↑(range M ×ˢ range N))
    (hinc : ∀ b ∈ range M ×ˢ range N, ∀ e ∈ C.dualPath 0 M 0 N, e ∈ C.face b →
      faceIndex 0 N b ≤ p e ∧ p e ≤ faceIndex 0 N b + 1) (m : ℕ) :
    let A := C.dualPath 0 M 0 N
    W.MarginalCut (fun _ ↦ ν) A (A.filter fun e ↦ m ≤ p e)
      (A.filter fun e ↦ m + 2 * k ≤ p e) q := by
  let A := C.dualPath 0 M 0 N
  let I := range M ×ˢ range N
  dsimp only
  by_cases hm : m + 2 * k < M * N
  case neg =>
    have he : (A.filter fun e ↦ m + 2 * k ≤ p e) = ∅ := by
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
  obtain ⟨i, j, v, hi, hj, hlo, hhi, ha⟩ := straight_section hk hN hm
  let T := ({i} : Finset ℕ) ×ˢ Ico j (j + k)
  let S := A.filter fun e ↦ v + 1 ≤ p e
  let J := C.strip i j k
  have hT : T ⊆ I := by
    rintro ⟨l, t⟩ h
    simp only [T, I, mem_product, mem_singleton, mem_Ico, mem_range] at h ⊢
    omega
  have hJ (e : E) (he : e ∈ J) : e ∈ A ∧ v < p e ∧ p e < v + k := by
    rcases C.exists_of_mem_region he with ⟨l, t, ht, rfl⟩ | ⟨l, t, ht, rfl⟩
    · have hli : l = i := by omega
      subst l
      have h' : C.h i t ∈ A := C.h_mem_dualPath (by omega) hi (by omega) (by omega)
      refine ⟨h', ?_⟩
      have ht₁ : (i, t - 1) ∈ I := by simp [I]; omega
      have ht₂ : (i, t) ∈ I := by simp [I]; omega
      have h₁ := hinc _ ht₁ _ h' ((C.h_mem_face hi (by omega) (by omega) hi (by omega)).mpr
        ⟨rfl, Or.inr (by omega)⟩)
      have h₂ := hinc _ ht₂ _ h' ((C.h_mem_face hi (by omega) (by omega) hi (by omega)).mpr
        ⟨rfl, Or.inl rfl⟩)
      have ha₁ := (ha i (t - 1) hi (by omega)).mp (by omega)
      have ha₂ := (ha i t hi (by omega)).mp (by omega)
      have hne : faceIndex 0 N (i, t) ≠ faceIndex 0 N (i, t - 1) := fun h ↦ by
        have hh := congrArg Prod.snd (hinj ht₂ ht₁ h)
        dsimp at hh
        omega
      omega
    · omega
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
  · obtain ⟨l, hl, hb⟩ := hratio i j hi hj
    obtain ⟨u, hu, hoff, he⟩ := C.factorization hw (i₀ := 0) (j₀ := 0) le_rfl le_rfl
    rw [← range_eq_Ico, ← range_eq_Ico] at he
    refine cut_of_bundle ν hT (filter_subset _ _) hs hu
      (hoff.subset (C.dualPath_subset_region le_rfl le_rfl)) he
      (fun _ _ _ ↦ hw.pos _) ?_ hl hb
    rintro ⟨l, t⟩ ht
    obtain ⟨hb, hn⟩ := mem_sdiff.mp ht
    have hlt := hb
    simp only [I, T, mem_product, mem_singleton, mem_Ico, mem_range] at hlt hn
    have h := mt (ha l t hlt.1 hlt.2).mpr hn
    rcases show faceIndex 0 N (l, t) < v ∨ v + k ≤ faceIndex 0 N (l, t) by omega with h | h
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

variable [ν.IsHaarMeasure]

/-- Finite scans only pay the original ratio `r` once. The other factor is the
ratio `q` after averaging a strip of `k` faces. -/
theorem poincare_dualPath_of_stripRatio (hq : 1 ≤ q) (hk : 0 < k) (hN : k ≤ N)
    (hratio : C.StripRatio hw ν k q) :
    W.Poincare (fun _ ↦ ν) (C.dualPath 0 M 0 N) (32 * (4 * k + 1 : ℝ) * q * r) := by
  obtain ⟨p, hp, hbound, hinj, hinc, -, hs, hb⟩ := C.dualPath_scan ν hw le_rfl le_rfl 0 0
  rw [← range_eq_Ico, ← range_eq_Ico] at hinj hinc
  simp only [Nat.sub_zero] at hbound
  have hc := C.strip_marginalCut hw ν hq hk hN hratio p hbound hinj hinc
  intro f
  have h := W.energy_le_of_order_of_marginal (fun _ ↦ ν) _ p hp hq hc (d := 1)
    (by decide) hs (zero_le_one.trans hw.one_le) hb f
  convert h using 1
  push_cast
  ring

/-- Every group element admits a length-`k` factorization of total cost at most `s`. -/
def CanFill (u : G → ℝ) (k : ℕ) (s : ℝ) : Prop :=
  ∀ g, ∃ l : List G, l.length = k ∧ l.prod = g ∧ (l.map u).sum ≤ s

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
  let A := C.strip i j k
  let F := ∏ b ∈ ({i} : Finset ℕ) ×ˢ Ico j (j + k), C.factor hw b
  have hf (x) : F x = Real.exp (β * (k * c - C.stripSum u x i j k)) :=
    C.strip_product hw hw' x i j k
  have hp : 0 < ν.real V :=
    ENNReal.toReal_pos (hV.measure_pos ν ⟨1, h1⟩).ne' (measure_ne_top _ _)
  refine ⟨ν.real V ^ k * Real.exp (β * (k * c - (s + ε))), by positivity, ?_⟩
  intro x
  constructor
  · obtain ⟨l, hl, hprod, hcost⟩ := hfill (C.stripHol x i j k)
    obtain ⟨y, hy, hfy⟩ := C.fill_strip hi hj x l hl hprod
    have hF : 0 ≤ F := fun x ↦ show 0 ≤ F x by rw [hf]; positivity
    refine resample_ge_of_near ν hV (C.strip_card i j k) hF hy (Real.exp_pos _).le ?_
    intro z hz hv
    have hd := (le_abs_self _).trans ((hvar.block hz hv).trans
      ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (C.strip_card i j k)) hδ).trans he))
    rw [C.total_sub_of_strip hi hj u hz.symm, hfy u hu] at hd
    rw [hf, Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_left (by linarith) hβ
  · have hc : F ≤ Real.exp (β * (k * c)) • (1 : C(E → G, ℝ)) := by
      intro y
      change F y ≤ _ * (1 : ℝ)
      rw [mul_one, hf, Real.exp_le_exp]
      exact mul_le_mul_of_nonneg_left (sub_le_self _ (sum_nonneg fun _ _ ↦ hu₀ _)) hβ
    have hr := resample_mono (fun _ ↦ ν) A hc x
    rw [map_smul, resample_fixed _ (Off.one _)] at hr
    change resample (fun _ ↦ ν) A F x ≤ Real.exp (β * (k * c)) * 1 at hr
    rw [mul_one] at hr
    refine hr.trans_eq ?_
    rw [mul_mul_mul_comm, inv_mul_cancel₀ (pow_ne_zero _ hp.ne'), one_mul, ← Real.exp_add]
    congr 1
    ring

end LGT.PlanarChart
