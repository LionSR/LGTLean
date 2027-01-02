/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.PlanarHeatBathMixing
import LGTLean.Gauge.PlanarTwist
import LGTLean.Gauge.TorusHeatBathBarrier

/-!
# The cost of weak coupling on a periodic lattice

A single power of the plaquette ratio suffices, up to the cost of one
small gauge rotation and of the boundary dependence of a strip partition
function. After the dual-path estimate, insert each of the two seam links
by averaging two disjoint strips. Complete the remaining links by local
gauge transformations. When a rectangle partition estimate is available,
two translated charts cover the torus with four rectangles in their overlap.
For abelian groups there is another option on small tori, moving all parallel
links across a dual cycle by a common group element.

For a continuous class action on a compact connected group, if every
boundary product admits arbitrarily cheap long fillings, the exponential
growth rate of the inverse gap is at most the oscillation of the action
in every joint large-volume, low-temperature limit.
-/

noncomputable section

open Finset MeasureTheory

namespace LGT

open HeatBath

section General

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (ν : Measure G) [ν.IsHaarMeasure] [IsProbabilityMeasure ν]
  {M N : ℕ} [NeZero M] [NeZero N] {k n : ℕ} {β c δ q : ℝ} {V : Set G}

namespace PlaquetteBounds

variable {w : G → ℝ} {a r : ℝ} (hw : PlaquetteBounds w a r)

private theorem split_disjoint {s t : ℕ} : Disjoint (Ico 0 s) (Ico s t) := by
  refine disjoint_left.mpr fun p hp hp' ↦ ?_
  exact (mem_Ico.mp hp).2.not_ge (mem_Ico.mp hp').1

omit [ν.IsHaarMeasure] in
/-- Cut along two different rows and columns. Their common interior contains
all four open subrectangles. Integrating these subrectangles
bounds the interaction between the two cuts. -/
theorem cut_torus_of_quadrants {m n : ℕ}
    (hm : 0 < m) (hm' : m < M) (hn : 0 < n) (hn' : n < N)
    (hratio : ∀ i₀ i₁ j₀ j₁, (i₀ = 0 ∧ i₁ = m ∨ i₀ = m ∧ i₁ = M) →
      (j₀ = 0 ∧ j₁ = n ∨ j₀ = n ∧ j₁ = N) →
      (hw.chart (0 : ZMod M × ZMod N)).RegionRatio hw.inv ν i₀ i₁ j₀ j₁ q) :
    ∃ v : ZMod M × ZMod N,
      let A := (hw.chart (0 : ZMod M × ZMod N)).region 0 M 0 N
      let B := (hw.chart v).region 0 M 0 N
      A ∪ B = univ ∧ ∃ J ⊆ A ∩ B, ((hw.torus M N).marginal (fun _ ↦ ν) J).Cut A B (q ^ 4) := by
  let C := hw.chart (0 : ZMod M × ZMod N)
  let A := C.region 0 M 0 N
  let B := (hw.chart ((m : ZMod M), (n : ZMod N))).region 0 M 0 N
  have hs : A ∪ B = univ := by
    apply eq_univ_of_forall
    rintro ⟨⟨x, y⟩, _ | _⟩
    · rw [mem_union]
      by_cases hy : y = 0
      · right
        apply (horizontal_mem_torusChart_region hw.central _ _).mpr
        change y ≠ (n : ZMod N)
        rw [hy]
        exact fun he ↦ hn.ne (by simpa [ZMod.val_natCast_of_lt hn'] using congrArg ZMod.val he)
      exact .inl ((horizontal_mem_torusChart_region hw.central _ _).mpr hy)
    · rw [mem_union]
      by_cases hx : x = 0
      · right
        apply (vertical_mem_torusChart_region hw.central _ _).mpr
        change x ≠ (m : ZMod M)
        rw [hx]
        exact fun he ↦ hm.ne (by simpa [ZMod.val_natCast_of_lt hm'] using congrArg ZMod.val he)
      exact .inl ((vertical_mem_torusChart_region hw.central _ _).mpr hx)
  have hsub (i₀ i₁ j₀ j₁ : ℕ)
      (hi : i₀ = 0 ∧ i₁ = m ∨ i₀ = m ∧ i₁ = M)
      (hj : j₀ = 0 ∧ j₁ = n ∨ j₀ = n ∧ j₁ = N) :
      C.region i₀ i₁ j₀ j₁ ⊆ A ∩ B := by
    intro e he
    rcases C.exists_of_mem_region he with ⟨u, v, h, rfl⟩ | ⟨u, v, h, rfl⟩
    · have hv : v < N := by omega
      refine mem_inter.mpr ⟨(C.h_mem_region le_rfl le_rfl (by omega) hv.le).mpr (by omega), ?_⟩
      apply (horizontal_mem_torusChart_region hw.central _ _).mpr
      change 0 + (v : ZMod N) ≠ (n : ZMod N)
      rw [zero_add, ne_eq, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hv, Nat.mod_eq_of_lt hn']
      omega
    · have hu : u < M := by omega
      refine mem_inter.mpr ⟨(C.v_mem_region le_rfl le_rfl hu.le (by omega)).mpr (by omega), ?_⟩
      apply (vertical_mem_torusChart_region hw.central _ _).mpr
      change 0 + (u : ZMod M) ≠ (m : ZMod M)
      rw [zero_add, ne_eq, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hm']
      omega
  have half (i₀ i₁ : ℕ) (hi : i₀ = 0 ∧ i₁ = m ∨ i₀ = m ∧ i₁ = M) :
      ∃ J ⊆ A ∩ B, C.IntegratedRatio hw.inv ν (Ico i₀ i₁ ×ˢ range N) J (q * q) := by
    have hi' : i₁ ≤ M := by omega
    have h₁ := (hratio i₀ i₁ 0 n hi (.inl ⟨rfl, rfl⟩)).integrated C hw.inv ν hi' hn'.le
    have h₂ := (hratio i₀ i₁ n N hi (.inr ⟨rfl, rfl⟩)).integrated C hw.inv ν hi' le_rfl
    have h := h₁.union C hw.inv ν h₂ (disjoint_product.mpr (.inr split_disjoint))
    rw [← product_union, Ico_union_Ico_eq_Ico (Nat.zero_le _) hn'.le, ← range_eq_Ico] at h
    exact ⟨_, union_subset (hsub _ _ _ _ hi (.inl ⟨rfl, rfl⟩))
      (hsub _ _ _ _ hi (.inr ⟨rfl, rfl⟩)), h⟩
  obtain ⟨J, hJ, h₁⟩ := half 0 m (.inl ⟨rfl, rfl⟩)
  obtain ⟨L, hL, h₂⟩ := half m M (.inr ⟨rfl, rfl⟩)
  have h := h₁.union C hw.inv ν h₂ (disjoint_product.mpr (.inl split_disjoint))
  rw [← union_product, Ico_union_Ico_eq_Ico (Nat.zero_le _) hm'.le, ← range_eq_Ico,
    show q * q * (q * q) = q ^ 4 by ring] at h
  have hprod : (hw.torus M N).val = ∏ p ∈ range M ×ˢ range N, C.factor hw.inv p := by
    ext x
    rw [prod_apply, C.weight_eq]
    change 1 * _ = _
    rw [one_mul]
    rfl
  exact ⟨((m : ZMod M), (n : ZMod N)), hs, J ∪ L, union_subset hJ hL, h.cut C hw.inv ν hprod A B⟩

omit [ν.IsHaarMeasure] in
/-- If the area is at least nine times the required area of one block, both
bisectors can be placed so all four rectangles meet the threshold. -/
theorem cut_torus_of_areaRatio (hM : 2 ≤ M) (hN : 2 ≤ N)
    (hV : 9 * k ≤ M * N)
    (hratio : (hw.chart (0 : ZMod M × ZMod N)).AreaRatio hw.inv ν k q) :
    ∃ v : ZMod M × ZMod N,
      let A := (hw.chart (0 : ZMod M × ZMod N)).region 0 M 0 N
      let B := (hw.chart v).region 0 M 0 N
      A ∪ B = univ ∧ ∃ J ⊆ A ∩ B, ((hw.torus M N).marginal (fun _ ↦ ν) J).Cut A B (q ^ 4) := by
  refine hw.cut_torus_of_quadrants ν (m := M / 2) (n := N / 2)
    (by omega) (by omega) (by omega) (by omega) ?_
  intro i₀ i₁ j₀ j₁ hi hj
  apply hratio _ _ _ _ (by omega) (by omega)
  have h : M * N ≤ 9 * ((i₁ - i₀) * (j₁ - j₀)) := calc
    _ ≤ 3 * (i₁ - i₀) * (3 * (j₁ - j₀)) :=
      Nat.mul_le_mul (by omega) (by omega)
    _ = _ := by ring
  omega

omit [ν.IsHaarMeasure] in
/-- The two chart interiors cover all links with multiplicity at most two. -/
theorem poincare_torus_of_areaRatio {K : ℝ} (hM : 2 ≤ M) (hN : 2 ≤ N)
    (hV : 9 * k ≤ M * N) (hq : 1 ≤ q) (hK : 0 ≤ K)
    (hratio : (hw.chart (0 : ZMod M × ZMod N)).AreaRatio hw.inv ν k q)
    (hp : ∀ v : ZMod M × ZMod N,
      (hw.torus M N).Poincare (fun _ ↦ ν) ((hw.chart v).region 0 M 0 N) K) :
    (hw.torus M N).Poincare (fun _ ↦ ν) univ (2 * q ^ 4 * K) := by
  obtain ⟨v, hu, J, hj, hc⟩ := hw.cut_torus_of_areaRatio ν hM hN hV hratio
  obtain ⟨ha, hb⟩ := subset_inter_iff.mp hj
  rw [← hu]
  exact (hp 0).union_of_marginal (hp v) hK ha hb hc (one_le_pow₀ hq)

omit [ν.IsHaarMeasure] in
/-- The same cover combines two entropy bounds. -/
theorem tensorizes_torus_of_areaRatio {K : ℝ} (hM : 2 ≤ M) (hN : 2 ≤ N)
    (hV : 9 * k ≤ M * N) (hq : 1 ≤ q) (hK : 0 ≤ K)
    (hratio : (hw.chart (0 : ZMod M × ZMod N)).AreaRatio hw.inv ν k q)
    (hp : ∀ v : ZMod M × ZMod N,
      (hw.torus M N).Tensorizes (fun _ ↦ ν) ((hw.chart v).region 0 M 0 N) K) :
    (hw.torus M N).Tensorizes (fun _ ↦ ν) univ (2 * q ^ 4 * K) := by
  obtain ⟨v, hu, J, hj, hc⟩ := hw.cut_torus_of_areaRatio ν hM hN hV hratio
  obtain ⟨ha, hb⟩ := subset_inter_iff.mp hj
  rw [← hu]
  exact (hp 0).union_of_marginal (hp v) hK ha hb hc (one_le_pow₀ hq)

/-- Only the initial path scan incurs a factor `r` from the original plaquette
ratio. Each seam link costs a factor involving the *averaged* ratio `q`.
All other links are inserted at no further cost. -/
theorem poincare_torus_of_stripRatio (hM : 2 ≤ M) (hk : 0 < k) (hN : 2 * k ≤ N)
    (hq : 1 ≤ q) (hratio : (hw.chart (0 : ZMod M × ZMod N)).StripRatio hw.inv ν k q)
    {D : ((ZMod M × ZMod N) × Bool → G) → ℝ} (hβ : 0 ≤ β)
    (hW : ∀ x, (hw.torus M N).val x = Real.exp (β * (c - D x)))
    (hD : SmallChanges D V δ) (hδ : 0 ≤ δ)
    (hn : 0 < n) (hr : ∀ g : G, ∃ l : List G, l.length = n ∧ l.prod = g ∧
      ∀ h ∈ l, (∀ x : G, x⁻¹ * h * x ∈ V) ∧ h⁻¹ ∈ V) :
    (hw.torus M N).Poincare (fun _ ↦ ν) univ
      ((1 + 16 * n ^ 2 * q ^ 2 * Real.exp (β * δ)) ^ 2 *
        max (32 * (4 * k + 1 : ℝ) * q * r) (16 * n ^ 2 * Real.exp (β * (4 * δ)))) := by
  have : ν.IsMulRightInvariant := RepFunctions.isMulRightInvariant_of_compactSpace ν
  let C := hw.chart (0 : ZMod M × ZMod N)
  let A := C.dualPath 0 M 0 N
  let K := max (32 * (4 * k + 1 : ℝ) * q * r) (16 * n ^ 2 * Real.exp (β * (4 * δ)))
  let L := 1 + 16 * n ^ 2 * q ^ 2 * Real.exp (β * δ)
  have hL : 1 ≤ L := le_add_of_nonneg_right (by positivity)
  have hK : 1 ≤ K := le_max_of_le_left (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (by norm_num) (le_add_of_nonneg_left (by positivity))) hq) hw.one_le)
  have hprod : (hw.torus M N).val = ∏ p ∈ range M ×ˢ range N, C.factor hw.inv p := by
    ext x
    rw [prod_apply, C.weight_eq]
    change 1 * _ = _
    rw [one_mul]
    rfl
  have hpath : (hw.torus M N).Poincare (fun _ ↦ ν) A K :=
    (C.poincare_dualPath_of_stripRatio hw.inv ν hq hk (by omega) hratio).mono
      (le_max_left _ _)
  have hins {S : Finset ((ZMod M × ZMod N) × Bool)} {K' : ℝ}
      (hs : A ⊆ S) (hK' : 1 ≤ K') (hp : (hw.torus M N).Poincare (fun _ ↦ ν) S K')
      {i j : ℕ} (hi : i < M) (hj : j + k ≤ N) (hsep : 0 ≠ i ∨ k ≤ j) {e}
      (he : ∀ p ∈ range M ×ˢ range N, e ∈ C.face p →
        p ∈ ({0} : Finset ℕ) ×ˢ Ico 0 (0 + k) ∪ ({i} : Finset ℕ) ×ˢ Ico j (j + k)) :
      (hw.torus M N).Poincare (fun _ ↦ ν) (insert e S) (L * K') := by
    have hi₀ : 0 < M := by omega
    have hj₀ : 0 + k ≤ N := by omega
    have hc := hratio.marginal_cut C hw.inv ν hi₀ hj₀ hi hj (by omega) he hprod
    have hJ := union_subset (C.strip_subset_dualPath hi₀ hj₀) (C.strip_subset_dualPath hi hj)
    refine hp.insert_of_marginal ν hK' (hJ.trans hs) hc (sq_nonneg _) hβ hW hD hδ hn ?_
    intro g
    obtain ⟨l, hl, hprod', ht⟩ := hr g
    exact ⟨l, hl, hprod', fun t h ↦ (ht t h).2⟩
  have hx : (hw.torus M N).Poincare (fun _ ↦ ν) (insert (0, false) A) (L * K) := by
    refine hins subset_rfl hK hpath (i := 0) (j := N - k) (by omega) (by omega)
      (by omega) ?_
    intro p hp he
    have h : p = (0, 0) ∨ p = (0, N - 1) :=
      or_iff_not_imp_left.mpr fun h ↦ (hw.seam_incident p (mem_erase.mpr ⟨h, hp⟩)).1 he
    rcases h with rfl | rfl <;> simp <;> omega
  have hy : (hw.torus M N).Poincare (fun _ ↦ ν)
      (insert (0, true) (insert (0, false) A)) (L * (L * K)) := by
    refine hins (subset_insert _ _) (one_le_mul_of_one_le_of_one_le hL hK) hx
      (i := M - 1) (j := 0) (by omega) (by omega) (by omega) ?_
    intro p hp he
    have h : p = (0, 0) ∨ p = (M - 1, 0) :=
      or_iff_not_imp_left.mpr fun h ↦ (hw.seam_incident p (mem_erase.mpr ⟨h, hp⟩)).2 he
    rcases h with rfl | rfl <;> simp <;> omega
  have hseed : (hw.torus M N).Poincare (fun _ ↦ ν) (hw.seed M N) (L ^ 2 * K) := by
    rw [seed, union_comm, insert_union, singleton_union, insert_comm, pow_two, mul_assoc]
    exact hy
  refine hw.poincare_torus_of_seed ν hseed ?_
  intro v S e he hm hs
  refine (hw.chart v).poincare_insert_of_smallStar hw.inv ν (i := 0) (j := 0)
    hM (by omega) he hm hβ hW hD hδ le_rfl hn hr ?_ hs
  exact (le_max_right _ _).trans (le_mul_of_one_le_left (zero_le_one.trans hK)
    (one_le_pow₀ hL))

/-- Collect the local estimates before varying the inverse temperature. -/
private theorem growth_bound {p s ε : ℝ} (hp : 0 < p) (hs : 0 ≤ s)
    (hβ : 0 ≤ β) (hδ : 0 ≤ δ) (he : 4 * δ ≤ ε) (hr : 1 ≤ r)
    (k n : ℕ) :
    let q := p * Real.exp (β * (s + ε))
    (1 + 16 * n ^ 2 * q ^ 2 * Real.exp (β * δ)) ^ 2 *
        max (32 * (4 * k + 1 : ℝ) * q * r) (16 * n ^ 2 * Real.exp (β * (4 * δ))) ≤
      ((1 + 16 * n ^ 2 * p ^ 2) ^ 2 * max (32 * (4 * k + 1 : ℝ) * p) (16 * n ^ 2)) *
        Real.exp (β * (5 * s + 7 * ε)) * r := by
  have hε : 0 ≤ ε := by linarith
  have hr₀ := zero_le_one.trans hr
  let q := p * Real.exp (β * (s + ε))
  let a := Real.exp (β * (2 * s + 3 * ε))
  let b := Real.exp (β * (s + ε))
  let R := max (32 * (4 * k + 1 : ℝ) * p) (16 * n ^ 2)
  have h₁ : 1 + 16 * n ^ 2 * q ^ 2 * Real.exp (β * δ) ≤ (1 + 16 * n ^ 2 * p ^ 2) * a := by
    rw [add_mul, one_mul]
    refine add_le_add (Real.one_le_exp (by positivity)) ?_
    unfold q
    rw [mul_pow, ← mul_assoc, mul_assoc _ (Real.exp _ ^ 2), ← Real.exp_natCast_mul,
      ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    push_cast
    nlinarith
  have h₂ : max (32 * (4 * k + 1 : ℝ) * q * r) (16 * n ^ 2 * Real.exp (β * (4 * δ))) ≤
      R * b * r := by
    apply max_le
    · change 32 * (4 * k + 1 : ℝ) * (p * b) * r ≤ _
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_max_left _ _) (Real.exp_pos _).le) hr₀
    · refine le_trans ?_ (le_mul_of_one_le_right (by unfold R b; positivity) hr)
      exact mul_le_mul (le_max_right _ _) (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (by linarith) hβ)) (Real.exp_pos _).le
        (le_trans (by positivity) (le_max_right _ _))
  have h₃ : Real.exp (β * (5 * s + 7 * ε)) = a ^ 2 * b := by
    unfold a b
    rw [← Real.exp_natCast_mul, ← Real.exp_add]
    congr 1
    push_cast
    ring
  rw [h₃]
  refine (mul_le_mul (pow_le_pow_left₀ (by positivity) h₁ 2) h₂
    (by positivity) (sq_nonneg _)).trans_eq ?_
  unfold R
  ring

variable [PreconnectedSpace G] {u : G → ℝ} {η s : ℝ}

/-- **Weak coupling with a prescribed filling cost.** The same prefactor works
for all couplings, volumes, additive constants, and aspect ratios in the stated
range. The factor `r` is the original single-plaquette ratio. -/
theorem poincare_torus_of_fillings (hc : Continuous u)
    (hu : ∀ g h, u (h * g * h⁻¹) = u g) (hu₀ : ∀ g, 0 ≤ u g)
    (hk : 0 < k) (hfill : PlanarChart.CanFill u k s) (hη : 5 * s < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ {M N : ℕ} [NeZero M] [NeZero N], 2 ≤ M → 2 * k ≤ N →
      ∀ {β c a r : ℝ} {w : G → ℝ}, 0 ≤ β → ∀ hw : PlaquetteBounds w a r,
      (∀ g, w g = Real.exp (β * (c - u g⁻¹))) →
      (hw.torus M N).Poincare (fun _ ↦ ν) univ (C * Real.exp (β * η) * r) := by
  have hs : 0 ≤ s := by
    obtain ⟨l, _, _, h⟩ := hfill 1
    refine le_trans (List.sum_nonneg fun x hx ↦ ?_) h
    obtain ⟨g, _, rfl⟩ := List.mem_map.mp hx
    exact hu₀ g
  let ε := (η - 5 * s) / 7
  have hε : 0 < ε := div_pos (sub_pos.mpr hη) (by norm_num)
  let δ := ε / (k + 4 : ℝ)
  have hδ : 0 < δ := by unfold δ; positivity
  have ha : (k + 4 : ℝ) * δ = ε := mul_div_cancel₀ _ (by positivity)
  have he : 4 * δ ≤ ε := by nlinarith [mul_nonneg (Nat.cast_nonneg k) hδ.le]
  have he' : (k : ℝ) * δ ≤ ε := by linarith
  obtain ⟨V, hV, h1, hv⟩ := PlaquetteBarrier.exists_smallChanges hc hu hδ
  obtain ⟨n, hn, hr⟩ := exists_small_product hV h1
  let p := (ν.real V ^ k)⁻¹
  have hν : 0 < ν.real V :=
    ENNReal.toReal_pos (hV.measure_pos ν ⟨1, h1⟩).ne' (measure_ne_top _ _)
  have hp : 1 ≤ p := (one_le_inv₀ (by positivity)).mpr
    (pow_le_one₀ hν.le measureReal_le_one)
  have hp₀ := zero_lt_one.trans_le hp
  refine ⟨(1 + 16 * n ^ 2 * p ^ 2) ^ 2 * max (32 * (4 * k + 1 : ℝ) * p)
    (16 * n ^ 2), by positivity, ?_⟩
  intro M N _ _ hM hN β c a r w hβ hw hw'
  let T := hw.chart (0 : ZMod M × ZMod N)
  let q := p * Real.exp (β * (s + ε))
  have hq : 1 ≤ q := one_le_mul_of_one_le_of_one_le hp (Real.one_le_exp (by positivity))
  have hvar := hv hM (show 2 ≤ N by omega)
  have hrat : T.StripRatio hw.inv ν k q := by
    have hvar' : SmallChanges (T.total u) V δ := by
      rw [torusPlaquetteSum_eq_total hu hw.central 0] at hvar
      exact hvar
    exact T.stripRatio_of_fillings hw.inv ν hβ (c := c) (fun g ↦ by
      rw [hw', inv_inv]) hu hu₀ hfill hV h1 hδ.le he' hvar'
  refine (hw.poincare_torus_of_stripRatio ν hM hk hN hq hrat hβ (torusWeight_exp_eq hw')
    hvar hδ.le hn hr).mono ?_
  have h := growth_bound hp₀ hs hβ hδ.le he hw.one_le k n
  rw [show 5 * s + 7 * ε = η by unfold ε; ring] at h
  exact h

/-- **A single plaquette ratio up to subexponential corrections.** If a
compact connected group admits uniformly cheap fillings, any positive
exponential overhead is sufficient on all sufficiently tall tori. -/
theorem poincare_torus_of_cheap_fillings (hc : Continuous u)
    (hu : ∀ g h, u (h * g * h⁻¹) = u g) (hu₀ : ∀ g, 0 ≤ u g)
    (hfill : ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, 0 < k ∧ PlanarChart.CanFill u k ε)
    (hη : 0 < η) :
    ∃ k : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ {M N : ℕ} [NeZero M] [NeZero N], 2 ≤ M → k ≤ N →
      ∀ {β c a r : ℝ} {w : G → ℝ}, 0 ≤ β → ∀ hw : PlaquetteBounds w a r,
      (∀ g, w g = Real.exp (β * (c - u g⁻¹))) →
      (hw.torus M N).Poincare (fun _ ↦ ν) univ (C * Real.exp (β * η) * r) := by
  obtain ⟨k, hk, hf⟩ := hfill (η / 6) (by positivity)
  exact ⟨2 * k, poincare_torus_of_fillings ν hc hu hu₀ hk hf (by linarith)⟩

end PlaquetteBounds

end General

section Commutative

namespace PlaquetteBounds

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  {M N : ℕ} [NeZero M] [NeZero N] {w : G → ℝ} {a r : ℝ}
  (hw : PlaquetteBounds w a r)

/-- The parallel links crossing one dual cycle. -/
private def line (e : (ZMod M × ZMod N) × Bool) :=
  if e.2 then univ.image (fun i : ZMod M ↦ ((i, e.1.2), true))
  else univ.image (fun j : ZMod N ↦ ((e.1.1, j), false))

private theorem card_line (e : (ZMod M × ZMod N) × Bool) :
    #(line e) ≤ max M N := by
  unfold line
  split
  · exact card_image_le.trans (by simp [ZMod.card])
  exact card_image_le.trans (by simp [ZMod.card])

private theorem line_subset (e : (ZMod M × ZMod N) × Bool)
    (he : e ∉ (hw.chart (0 : ZMod M × ZMod N)).region 0 M 0 N) :
    line e ⊆ insert e ((hw.chart (0 : ZMod M × ZMod N)).region 0 M 0 N) := by
  obtain ⟨⟨u, v⟩, _ | _⟩ := e
  · have hv : v = 0 := not_not.mp fun h ↦
      he ((horizontal_mem_torusChart_region hw.central _ _).mpr h)
    rintro f hf
    obtain ⟨j, _, rfl⟩ := mem_image.mp (show f ∈ univ.image
      (fun j : ZMod N ↦ ((u, j), false)) from hf)
    by_cases hj : j = 0
    · exact mem_insert.mpr (.inl (by rw [hv, hj]))
    exact mem_insert.mpr (.inr ((horizontal_mem_torusChart_region hw.central _ _).mpr hj))
  · have hu : u = 0 := not_not.mp fun h ↦
      he ((vertical_mem_torusChart_region hw.central _ _).mpr h)
    rintro f hf
    obtain ⟨i, _, rfl⟩ := mem_image.mp (show f ∈ univ.image
      (fun i : ZMod M ↦ ((i, v), true)) from hf)
    by_cases hi : i = 0
    · exact mem_insert.mpr (.inl (by rw [hu, hi]))
    exact mem_insert.mpr (.inr ((vertical_mem_torusChart_region hw.central _ _).mpr hi))

private theorem line_invariant (e : (ZMod M × ZMod N) × Bool)
    (g : G) (x : (ZMod M × ZMod N) × Bool → G) :
    (hw.torus M N).val (fun d ↦ if d ∈ line e then g * x d else x d) =
      (hw.torus M N).val x := by
  let C := hw.chart (0 : ZMod M × ZMod N)
  let y (d) := if d ∈ line e then g else 1
  have hy (p : ℕ × ℕ) : C.faceHom p y = 1 := by
    change planarHolonomy C.h C.v y p.1 p.2 = 1
    rcases e with ⟨⟨u, v⟩, _ | _⟩ <;>
      simp [planarHolonomy, C, torusChart, y, line]
    split <;> simp_all only [inv_mul_cancel, inv_one]
  have h : (fun d ↦ if d ∈ line e then g * x d else x d) = y * x := by
    funext d
    simp [y, ite_mul]
  rw [h, C.weight_eq, C.weight_eq]
  change 1 * _ = 1 * _
  refine congrArg (fun u ↦ 1 * u) (prod_congr rfl fun p _ ↦ ?_)
  change w (C.faceHom p (y * x))⁻¹ = w (C.faceHom p x)⁻¹
  rw [map_mul, hy, one_mul]

variable [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
  [BorelSpace G] (ν : Measure G) [ν.IsHaarMeasure] [IsProbabilityMeasure ν]

private def lineSymmetry (e : (ZMod M × ZMod N) × Bool) :
    Weight.Symmetry (fun _ ↦ ν) (hw.torus M N) G (line e) where
  act d g x := if d ∈ line e then g * x else x
  continuous d := by
    by_cases h : d ∈ line e <;> simp only [h, ↓reduceIte] <;> fun_prop
  mul d g h x := by by_cases hd : d ∈ line e <;> simp [hd, mul_assoc]
  fixed d hd _ _ := by simp [hd]
  preserving d g := by
    by_cases hd : d ∈ line e
    · simpa only [hd, ↓reduceIte] using measurePreserving_mul_left ν g
    simp only [hd, ↓reduceIte]
    exact MeasurePreserving.id ν
  invariant := hw.line_invariant e

private theorem mem_line (e : (ZMod M × ZMod N) × Bool) : e ∈ line e := by
  rcases e with ⟨⟨u, v⟩, _ | _⟩ <;> simp [line]

private theorem line_eq {d e : (ZMod M × ZMod N) × Bool} (hd : d ∈ line e) :
    line d = line e := by
  rcases e with ⟨⟨u, v⟩, _ | _⟩ <;> rcases d with ⟨⟨i, j⟩, _ | _⟩ <;>
    simp [line] at hd <;> subst_vars <;> rfl

omit [CompactSpace G] [T2Space G] [SecondCountableTopology G] [IsProbabilityMeasure ν] in
private theorem line_transitive {d e : (ZMod M × ZMod N) × Bool} (hd : d ∈ line e)
    (x y : G) : ∃ g, (hw.lineSymmetry ν e).act d g x = y :=
  ⟨y * x⁻¹, by simp [lineSymmetry, hd]⟩

omit [CompactSpace G] [T2Space G] [SecondCountableTopology G] [IsProbabilityMeasure ν] in
private theorem line_steps {D : ((ZMod M × ZMod N) × Bool → G) → ℝ}
    {n : ℕ} {β c δ ε : ℝ} {V : Set G} (hβ : 0 ≤ β)
    (hW : ∀ x, (hw.torus M N).val x = Real.exp (β * (c - D x)))
    (hD : SmallChanges D V δ) (hδ : 0 ≤ δ) (hε : ↑(max M N) * δ ≤ ε)
    (hr : ∀ g : G, ∃ l : List G, l.length = n ∧ l.prod = g ∧ ∀ t ∈ l, t ∈ V)
    (e : (ZMod M × ZMod N) × Bool) :
    (hw.lineSymmetry ν e).SmallSteps (hw.torus M N) (line e) n (Real.exp (β * ε)) := by
  have hc := Nat.cast_le (α := ℝ) |>.mpr (card_line e)
  refine (hw.lineSymmetry ν e).smallSteps_of_action hβ hW hD hδ
    ((mul_le_mul_of_nonneg_right hc hδ).trans hε) ?_
  intro g
  obtain ⟨l, hl, hg, hv⟩ := hr g
  refine ⟨l, hl, hg, fun t ht d hd x ↦ ?_⟩
  simpa [lineSymmetry, hd, mul_comm t x, ← mul_assoc] using hv t ht

/-- On an abelian torus, flat translations insert the missing links of the
two seams. The side lengths enter only the cost of moving a whole line, which
is compared with the planar bound by a maximum. -/
theorem poincare_torus_of_lines {D : ((ZMod M × ZMod N) × Bool → G) → ℝ}
    {n : ℕ} {β c δ ε K : ℝ} {V : Set G} (hβ : 0 ≤ β)
    (hW : ∀ x, (hw.torus M N).val x = Real.exp (β * (c - D x)))
    (hD : SmallChanges D V δ) (hδ : 0 ≤ δ) (hε : ↑(max M N) * δ ≤ ε)
    (hn : 0 < n) (hr : ∀ g : G, ∃ l : List G, l.length = n ∧ l.prod = g ∧ ∀ t ∈ l, t ∈ V)
    (hK : 4 * n ^ 2 * ↑(max M N) * Real.exp (β * ε) ≤ K)
    (hp : (hw.torus M N).Poincare (fun _ ↦ ν)
      ((hw.chart (0 : ZMod M × ZMod N)).region 0 M 0 N) K) :
    (hw.torus M N).Poincare (fun _ ↦ ν) univ K := by
  have : ν.IsMulRightInvariant := RepFunctions.isMulRightInvariant_of_compactSpace ν
  refine Weight.extend_by_insert
    (P := fun S ↦ (hw.torus M N).Poincare (fun _ ↦ ν) S K) hp (subset_univ _) ?_
  intro S hs _ h hmax e _
  by_contra he
  let σ := hw.lineSymmetry ν e
  have hm := (hw.line_subset e (fun h ↦ he (hs h))).trans (insert_subset_insert e hs)
  have hc := Nat.cast_le (α := ℝ) |>.mpr (card_line e)
  have ht := hw.line_transitive ν (mem_line e)
  refine he (hmax e (mem_univ _) (σ.poincare_insert_of_smallSteps ν ht hm
    (le_trans (by positivity) hK) h hn (hw.line_steps ν hβ hW hD hδ hε hr e) ?_))
  refine le_trans ?_ hK
  gcongr

/-- For entropy the cost of moving the lines is additive. Distinct links
missing from one chart have disjoint line supports. -/
theorem tensorizes_torus_of_lines {D : ((ZMod M × ZMod N) × Bool → G) → ℝ}
    {n : ℕ} {β c δ ε K : ℝ} {V : Set G} (hM : 2 ≤ M) (hN : 2 ≤ N) (hβ : 0 ≤ β)
    (hW : ∀ x, (hw.torus M N).val x = Real.exp (β * (c - D x)))
    (hD : SmallChanges D V δ) (hδ : 0 ≤ δ) (hε : ↑(max M N) * δ ≤ ε)
    (hn : 0 < n) (hr : ∀ g : G, ∃ l : List G, l.length = n ∧ l.prod = g ∧ ∀ t ∈ l, t ∈ V)
    (hK : 0 ≤ K)
    (hp : (hw.torus M N).Tensorizes (fun _ ↦ ν)
      ((hw.chart (0 : ZMod M × ZMod N)).region 0 M 0 N) K) :
    (hw.torus M N).Tensorizes (fun _ ↦ ν) univ
      (K + (2 + 64 * (1 + 2 * Real.log (r ^ 2)) * n ^ 2 * ↑(max M N) * Real.exp (β * ε))) := by
  have : ν.IsMulRightInvariant := RepFunctions.isMulRightInvariant_of_compactSpace ν
  let A := (hw.chart (0 : ZMod M × ZMod N)).region 0 M 0 N
  let I := univ \ A
  have h₁ := one_le_pow₀ hw.one_le (n := 2)
  have hl := Real.log_nonneg h₁
  refine (hp.extend_of_increments hK (subset_univ _) I line (fun _ _ ↦ subset_univ _)
    (K' := 2 + 64 * (1 + 2 * Real.log (r ^ 2)) * n ^ 2 * ↑(max M N) * Real.exp (β * ε))
    (by positivity) ?_ (D := 1) ?_ ?_).mono (by simp)
  · intro e _ d hd S hm F
    have hc := Nat.cast_le (α := ℝ) |>.mpr (card_line e)
    have h := (hw.lineSymmetry ν e).entropy_insert_of_smallSteps ν
      (hw.line_transitive ν hd) hd hm h₁ (hw.cut_singleton_torus hM hN d) hn
      (Real.exp_pos _).le (hw.line_steps ν hβ hW hD hδ hε hr e) F
    refine h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_
      (sum_nonneg fun _ _ ↦ Weight.entropy_nonneg _ _ _ _)))
    gcongr
  · intro d _
    refine card_le_one.mpr ?_
    intro e he f hf
    obtain ⟨he, h₁⟩ := mem_filter.mp he
    obtain ⟨hf, h₂⟩ := mem_filter.mp hf
    have hem : e ∈ line f := by rw [← line_eq h₂, line_eq h₁]; exact mem_line e
    exact (mem_insert.mp (hw.line_subset f (mem_sdiff.mp hf).2 hem)).resolve_right
      (mem_sdiff.mp he).2
  intro S hs hclose e _
  by_cases he : e ∈ A
  · exact hs he
  exact hclose e (mem_sdiff.mpr ⟨mem_univ _, he⟩) e (mem_line e)
    ((hw.line_subset e he).trans (insert_subset_insert e hs))

end PlaquetteBounds

end Commutative

end LGT
