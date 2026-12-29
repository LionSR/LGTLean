/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.PlanarHeatBathStar
import LGTLean.Net.HeatBathBarrier

/-!
# Prescribing plaquettes along a strip

In a column of `n` plaquettes with fixed boundary, the `n - 1` interior horizontal
links can realize any list of conjugacy classes admitting representatives whose
ordered product is the boundary holonomy. Thus even for a nonabelian group,
the new values of *all* additive class observables are known simultaneously.
Only the distinctness properties of interior links in a planar chart are used.
-/

noncomputable section

open Finset MeasureTheory

namespace LGT.PlanarChart

open HeatBath

variable {E G : Type*} [Group G] {W : (E → G) → ℝ} {w : G → ℝ}
  {M N i j n : ℕ} (C : PlanarChart W w M N)

private def vertical (x : E → G) (i j : ℕ) : ℕ → G
  | 0 => 1
  | n + 1 => x (C.v i j) * vertical x i (j + 1) n

/-- Holonomy of a strip, based at its lower right corner. -/
def stripHol (x : E → G) (i j n : ℕ) : G :=
  (x (C.h i j))⁻¹ * C.vertical x i j n * x (C.h i (j + n)) * (C.vertical x (i + 1) j n)⁻¹

theorem stripHol_succ (x : E → G) (i j n : ℕ) :
    C.stripHol x i j (n + 1) = planarHolonomy C.h C.v x i j * x (C.v (i + 1) j) *
      C.stripHol x i (j + 1) n * (x (C.v (i + 1) j))⁻¹ := by
  rw [stripHol, stripHol, vertical, vertical, show j + (n + 1) = j + 1 + n by omega]
  unfold planarHolonomy
  group

/-- Additive class observable restricted to a column. -/
def stripSum (f : G → ℝ) (x : E → G) (i j n : ℕ) : ℝ :=
  ∑ t ∈ Ico j (j + n), f (planarHolonomy C.h C.v x i t)

theorem stripSum_succ (f : G → ℝ) (x : E → G) (i j n : ℕ) :
    C.stripSum f x i j (n + 1) =
      f (planarHolonomy C.h C.v x i j) + C.stripSum f x i (j + 1) n := by
  have h : Ico j (j + (n + 1)) = insert j (Ico (j + 1) (j + 1 + n)) := by
    ext t
    simp only [mem_Ico, mem_insert]
    omega
  rw [stripSum, h, sum_insert (by simp), stripSum]

variable [DecidableEq E]

/-- The active links of a vertical strip. -/
def strip (i j n : ℕ) : Finset E := C.region i (i + 1) j (j + n)

theorem strip_card (i j n : ℕ) : #(C.strip i j n) ≤ n := by
  unfold strip region
  refine (card_union_le _ _).trans ((Nat.add_le_add card_image_le card_image_le).trans ?_)
  rw [card_product, card_product, Nat.card_Ico, Nat.card_Ioo, Nat.card_Ioo, Nat.card_Ico]
  simp

omit [DecidableEq E] in
private theorem vertical_congr {x y : E → G} {k l r : ℕ}
    (h : ∀ t, l ≤ t → t < l + r → x (C.v k t) = y (C.v k t)) :
    C.vertical x k l r = C.vertical y k l r := by
  induction r generalizing l with
  | zero => rfl
  | succ r ih =>
    rw [vertical, vertical, h _ le_rfl (by omega), ih (l := l + 1)]
    exact fun _ _ _ ↦ h _ (by omega) (by omega)

theorem stripHol_congr (hi : i < M) (hj : j + n ≤ N) {x y : E → G}
    (h : AgreeOff (C.strip i j n) x y) : C.stripHol x i j n = C.stripHol y i j n := by
  have hv (k) (hk : k ≤ M) : C.vertical x k j n = C.vertical y k j n := by
    apply C.vertical_congr
    intro t _ _
    apply h
    rw [strip, C.v_mem_region hi hj hk (by omega)]
    omega
  rw [stripHol, stripHol, hv _ hi.le, hv _ hi,
    h (C.h i j), h (C.h i (j + n))]
  · rw [strip, C.h_mem_region hi hj hi hj]
    omega
  · rw [strip, C.h_mem_region hi hj hi (by omega)]
    omega

private theorem strip_tail_subset : C.strip i (j + 1) n ⊆ C.strip i j (n + 1) := by
  intro e he
  rcases C.exists_of_mem_region he with ⟨a, b, h, rfl⟩ | ⟨a, b, h, rfl⟩
  · exact mem_union_left _ (mem_image.mpr ⟨(a, b),
      mem_product.mpr ⟨mem_Ico.mpr ⟨h.1, h.2.1⟩, mem_Ioo.mpr ⟨by omega, by omega⟩⟩, rfl⟩)
  · omega

private theorem fill_aux (hi : i < M) (hj : j + n ≤ N)
    (x : E → G) (z : G) (l : List G) (hl : l.length = n)
    (hp : z * C.stripHol x i j n * z⁻¹ = l.prod) :
    ∃ y, AgreeOff (C.strip i j n) x y ∧
      ∀ f : G → ℝ, (∀ g h, f (h * g * h⁻¹) = f g) → C.stripSum f y i j n = (l.map f).sum := by
  induction n generalizing j x z l with
  | zero =>
    obtain rfl := List.length_eq_zero_iff.mp hl
    exact ⟨x, fun _ _ ↦ rfl, fun _ _ ↦ by simp [stripSum]⟩
  | succ n ih =>
    cases l with
    | nil => simp at hl
    | cons a l =>
      simp only [List.length_cons, Nat.succ.injEq] at hl
      simp only [List.prod_cons] at hp
      by_cases hn : n = 0
      · subst hn
        obtain rfl := List.length_eq_zero_iff.mp hl
        refine ⟨x, fun _ _ ↦ rfl, fun f hf ↦ ?_⟩
        rw [stripHol_succ] at hp
        simp [stripHol, vertical] at hp
        rw [stripSum_succ]
        simp [stripSum, ← hp, hf]
      let e := C.h i (j + 1)
      let v := x (C.v (i + 1) j)
      let y := Function.update x e ((x (C.v i j))⁻¹ * x (C.h i j) * (z⁻¹ * a * z) * v)
      have he : e ∈ C.strip i j (n + 1) :=
        (C.h_mem_region hi hj hi (by omega)).mpr ⟨le_rfl, by omega, by omega, by omega⟩
      have hxy : AgreeOff (C.strip i j (n + 1)) x y :=
        fun t ht ↦ (Function.update_of_ne (show t ≠ e from fun h ↦ ht (h ▸ he)) _ _).symm
      have hv (k) (hk : k ≤ M) : y (C.v k j) = x (C.v k j) :=
        Function.update_of_ne (C.v_ne_h hk (by omega) hi (by omega) (by omega)) _ _
      have hp₁ : planarHolonomy C.h C.v y i j = z⁻¹ * a * z := by
        have hb : y (C.h i j) = x (C.h i j) := Function.update_of_ne
          (fun h ↦ by have := C.h_inj hi (by omega) hi (by omega) (by omega) h; omega) _ _
        rw [planarHolonomy, hb, hv _ hi.le, hv _ hi]
        unfold y e v
        rw [Function.update_self]
        group
      have hp₂ : z * v * C.stripHol y i (j + 1) n * (z * v)⁻¹ = l.prod := by
        rw [C.stripHol_congr hi hj hxy, stripHol_succ, hp₁, hv _ hi] at hp
        apply mul_left_cancel (a := a)
        rw [← hp]
        unfold v
        group
      obtain ⟨u, hu, hfu⟩ := ih (j := j + 1) (by omega) y (z * v) l hl hp₂
      refine ⟨u, hxy.trans (hu.mono C.strip_tail_subset), fun f hf ↦ ?_⟩
      have hpu : planarHolonomy C.h C.v u i j = planarHolonomy C.h C.v y i j :=
        C.planarHolonomy_congr hi (show j + 1 + n ≤ N by omega) hi (by omega)
          (by omega) hu.symm
      have hfa : f (z⁻¹ * a * z) = f a := by simpa using hf a z⁻¹
      rw [stripSum_succ, hpu, hp₁, hfu f hf, hfa, List.map_cons, List.sum_cons]

/-- Prescribe the plaquettes of a strip up to conjugacy, with no change at or
outside the boundary. The only compatibility condition is their product. -/
theorem fill_strip (hi : i < M) (hj : j + n ≤ N)
    (x : E → G) (l : List G) (hl : l.length = n) (hp : l.prod = C.stripHol x i j n) :
    ∃ y, AgreeOff (C.strip i j n) x y ∧
      ∀ f : G → ℝ, (∀ g h, f (h * g * h⁻¹) = f g) → C.stripSum f y i j n = (l.map f).sum :=
  C.fill_aux hi hj x 1 l hl (by simp [hp])


/-- Sum of a plaquette observable on a set of faces. -/
def faceSum (f : G → ℝ) (x : E → G) (I : Finset (ℕ × ℕ)) : ℝ :=
  ∑ p ∈ I, f (planarHolonomy C.h C.v x p.1 p.2)

/-- Sum of a one-plaquette observable over all faces of the chart. -/
def total (f : G → ℝ) (x : E → G) : ℝ :=
  ∑ p ∈ range M ×ˢ range N, f (planarHolonomy C.h C.v x p.1 p.2)

omit [DecidableEq E] in
theorem total_sub_of_congr (f : G → ℝ) {T : Finset (ℕ × ℕ)}
    (ht : T ⊆ range M ×ˢ range N) {x y : E → G}
    (hc : ∀ p ∈ range M ×ˢ range N, p ∉ T →
      planarHolonomy C.h C.v x p.1 p.2 = planarHolonomy C.h C.v y p.1 p.2) :
    C.total f x - C.total f y =
      ∑ p ∈ T, f (planarHolonomy C.h C.v x p.1 p.2) -
      ∑ p ∈ T, f (planarHolonomy C.h C.v y p.1 p.2) := by
  unfold total
  rw [← sum_sdiff ht, ← sum_sdiff (f := fun p ↦ f (planarHolonomy C.h C.v y p.1 p.2)) ht]
  have he : ∑ p ∈ (range M ×ˢ range N) \ T, f (planarHolonomy C.h C.v x p.1 p.2) =
      ∑ p ∈ (range M ×ˢ range N) \ T, f (planarHolonomy C.h C.v y p.1 p.2) :=
    sum_congr rfl fun p hp ↦ congrArg f (hc p (mem_sdiff.mp hp).1 (mem_sdiff.mp hp).2)
  rw [he, add_sub_add_left_eq_sub]

/-- A filling changes the total by the change in the strip alone. -/
theorem total_sub_of_strip (hi : i < M) (hj : j + n ≤ N) (f : G → ℝ) {x y : E → G}
    (h : AgreeOff (C.strip i j n) x y) :
    C.total f x - C.total f y = C.stripSum f x i j n - C.stripSum f y i j n := by
  have ht : {i} ×ˢ Ico j (j + n) ⊆ range M ×ˢ range N := by
    rintro ⟨k, t⟩ ht
    simp only [mem_product, mem_singleton, mem_Ico, mem_range] at *
    omega
  rw [C.total_sub_of_congr f ht (x := x) (y := y)]
  · simp [stripSum]
  · rintro ⟨k, t⟩ hkt ht
    simp only [mem_product, mem_singleton, mem_Ico, mem_range] at hkt ht
    exact C.planarHolonomy_congr hi hj hkt.1 hkt.2 (by omega) h

theorem stripSum_congr {k l r : ℕ} (hi : i < M) (hj : j + n ≤ N)
    (hk : k < M) (hl : l + r ≤ N) (hsep : i ≠ k ∨ j + n ≤ l ∨ l + r ≤ j)
    (f : G → ℝ) {x y : E → G} (h : AgreeOff (C.strip k l r) x y) :
    C.stripSum f x i j n = C.stripSum f y i j n := by
  refine sum_congr rfl fun t ht ↦ congrArg f ?_
  rw [mem_Ico] at ht
  exact C.planarHolonomy_congr hk hl hi (by omega) (by omega) h

/-- Every group element admits a length-`k` factorization of total cost at most `s`. -/
def CanFill (u : G → ℝ) (k : ℕ) (s : ℝ) : Prop :=
  ∀ g, ∃ l : List G, l.length = k ∧ l.prod = g ∧ (l.map u).sum ≤ s

/-- Two disjoint strips can be filled successively. Their combined action is
the only part of the total that can change. -/
theorem fill_disjoint_strips {k l : ℕ} (hi : i < M) (hj : j + n ≤ N)
    (hk : k < M) (hl : l + n ≤ N) (hsep : i ≠ k ∨ j + n ≤ l ∨ l + n ≤ j)
    {a : G → ℝ} {s : ℝ} (hc : ∀ g h, a (h * g * h⁻¹) = a g)
    (hfill : CanFill a n s) (x : E → G) :
    ∃ y, AgreeOff (C.strip i j n ∪ C.strip k l n) x y ∧
      C.stripSum a y i j n + C.stripSum a y k l n ≤ 2 * s ∧
      C.total a y ≤ C.total a x - (C.stripSum a x i j n + C.stripSum a x k l n - 2 * s) := by
  obtain ⟨u, hu, hp, hb⟩ := hfill (C.stripHol x i j n)
  obtain ⟨y, hy, hfy⟩ := C.fill_strip hi hj x u hu hp
  obtain ⟨v, hv, hq, hd⟩ := hfill (C.stripHol y k l n)
  obtain ⟨z, hz, hfz⟩ := C.fill_strip hk hl y v hv hq
  have h₁ := (hfy a hc).le.trans hb
  have h₂ := (hfz a hc).le.trans hd
  refine ⟨z, (hy.mono subset_union_left).trans (hz.mono subset_union_right), ?_, ?_⟩
  · rw [← C.stripSum_congr hi hj hk hl hsep a hz, two_mul]
    exact add_le_add h₁ h₂
  · have hxy := C.total_sub_of_strip hi hj a hy
    have hyz := C.total_sub_of_strip hk hl a hz
    have heq := C.stripSum_congr hk hl hi hj (by omega) a hy
    linarith only [hxy, hyz, heq, h₁, h₂]

section Continuous

variable [TopologicalSpace G] [IsTopologicalGroup G]

omit [DecidableEq E] in
theorem continuous_stripSum {f : G → ℝ} (hf : Continuous f) (i j n : ℕ) :
    Continuous fun x ↦ C.stripSum f x i j n :=
  continuous_finsetSum _ fun _ _ ↦ hf.comp (by unfold planarHolonomy; fun_prop)

omit [DecidableEq E] in
theorem continuous_faceSum {f : G → ℝ} (hf : Continuous f) (I : Finset (ℕ × ℕ)) :
    Continuous fun x ↦ C.faceSum f x I :=
  continuous_finsetSum _ fun _ _ ↦ hf.comp (by unfold planarHolonomy; fun_prop)

omit [DecidableEq E] in
theorem continuous_total {f : G → ℝ} (hf : Continuous f) : Continuous (C.total f) :=
  continuous_finsetSum _ fun _ _ ↦ hf.comp (by unfold planarHolonomy; fun_prop)

variable [MeasurableSpace G] [Fintype E] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [BorelSpace G] (μ : E → Measure G)
  [∀ e, IsProbabilityMeasure (μ e)]

/-- Centered block residuals on rectangles with disjoint faces do not
depend on one another's interior links. Boundary links may coincide. -/
theorem off_residual_of_region {i₀ i₁ j₀ j₁ k₀ k₁ l₀ l₁ : ℕ}
    (hi : i₁ ≤ M) (hj : j₁ ≤ N) (hk : k₁ ≤ M) (hl : l₁ ≤ N)
    (hsep : Disjoint (Ico i₀ i₁ ×ˢ Ico j₀ j₁) (Ico k₀ k₁ ×ˢ Ico l₀ l₁))
    {U : Weight E G} {F : C(E → G, ℝ)} {β c : ℝ} {a u : G → ℝ}
    (ha : Continuous a) (hu : Continuous u)
    (hU : ∀ x, U.val x = Real.exp (β * (c - C.total a x)))
    (hF : ∀ x, F x = C.total u x) :
    Off (C.region k₀ k₁ l₀ l₁) (F - U.proj μ (C.region i₀ i₁ j₀ j₁) F) := by
  let B := C.region i₀ i₁ j₀ j₁
  let D := C.region k₀ k₁ l₀ l₁
  let I := Ico i₀ i₁ ×ˢ Ico j₀ j₁
  have hI : I ⊆ range M ×ˢ range N := by
    intro p hp
    simp only [I, mem_product, mem_range, mem_Ico] at hp ⊢
    omega
  have hother (f : G → ℝ) {x y} (h : AgreeOff D x y) :
      C.faceSum f x I = C.faceSum f y I := by
    refine sum_congr rfl fun p hp ↦ congrArg f ?_
    have hnot := disjoint_left.mp hsep hp
    simp only [I, mem_product, mem_Ico] at hnot hp
    exact C.planarHolonomy_congr hk hl (by omega) (by omega) (by omega) h
  have hchange (f : G → ℝ) {x y} (h : AgreeOff B x y) :
      C.total f x - C.total f y = C.faceSum f x I - C.faceSum f y I := by
    refine C.total_sub_of_congr f hI ?_
    intro p hp hn
    simp only [I, mem_product, mem_range, mem_Ico] at hp hn
    exact C.planarHolonomy_congr hi hj hp.1 hp.2 (by omega) h
  let L : Weight E G := ⟨⟨fun x ↦ Real.exp (-β * C.faceSum a x I),
    (continuous_const.mul (C.continuous_faceSum ha I)).rexp⟩, fun x ↦ Real.exp_pos _⟩
  let R : Weight E G := ⟨⟨fun x ↦ Real.exp (β * (c - (C.total a x - C.faceSum a x I))),
    (continuous_const.mul (continuous_const.sub
      ((C.continuous_total ha).sub (C.continuous_faceSum ha I)))).rexp⟩,
        fun x ↦ Real.exp_pos _⟩
  have hcut : U.Cut B D 1 := by
    refine ⟨L, R, ?_, ?_, ?_⟩
    · intro x y h
      exact congrArg (fun z ↦ Real.exp (-β * z)) (hother a h)
    · intro x y h
      exact congrArg (fun z ↦ Real.exp (β * (c - z)))
        (sub_eq_sub_iff_sub_eq_sub.mp (hchange a h))
    · intro x
      have he : L.val x * R.val x = U.val x := by
        rw [hU]
        simp only [L, R, ContinuousMap.coe_mk, ← Real.exp_add]
        congr 1
        ring
      rw [he, one_mul]
      exact ⟨le_rfl, le_rfl⟩
  let v : C(E → G, ℝ) := ⟨fun x ↦ C.faceSum u x I, C.continuous_faceSum hu I⟩
  have hv : Off D v := fun _ _ h ↦ hother u h
  have he : Off B (F - v) := by
    intro x y h
    simp only [sub_apply, hF]
    exact sub_eq_sub_iff_sub_eq_sub.mp (hchange u h)
  have hp := U.proj_fixed μ he
  rw [map_sub] at hp
  have heq : F - U.proj μ B F = v - U.proj μ B v := sub_eq_sub_iff_sub_eq_sub.mp hp.symm
  rw [heq]
  exact hv.sub (hcut.proj_off μ hv)

private theorem upper_tile {m p : ℕ} (h : p < M / m) : m * p + m ≤ M := by
  rw [← Nat.mul_succ]
  exact (Nat.mul_le_mul_left m h).trans (Nat.mul_div_le M m)

private theorem eq_of_mem_tile {m p q z : ℕ}
    (hp : z ∈ Ico (m * p) (m * p + m)) (hq : z ∈ Ico (m * q) (m * q + m)) : p = q := by
  rw [mem_Ico, ← Nat.mul_succ] at hp hq
  exact le_antisymm (le_of_not_gt fun h ↦ hq.2.not_ge ((Nat.mul_le_mul_left m h).trans hp.1))
    (le_of_not_gt fun h ↦ hp.2.not_ge ((Nat.mul_le_mul_left m h).trans hq.1))

/-- Test a Poincaré inequality against the sum of a plaquette observable.
Each rectangle contributes its local conditional variance. The bound holds for
any choice of nonnegative local energies, including heat bath and Langevin. -/
theorem ge_of_rectangles {m : ℕ} (hm : 0 < m) (hn : 0 < n) (hM : m ≤ M) (hN : n ≤ N)
    {U : Weight E G} {F : C(E → G, ℝ)} {β c K s t R : ℝ} {a u : G → ℝ}
    (ha : Continuous a) (hu : Continuous u)
    (hU : ∀ x, U.val x = Real.exp (β * (c - C.total a x)))
    (hF : ∀ x, F x = C.total u x)
    (T : E → ℝ) (hT : ∀ e, 0 ≤ T e) (h : U.energy μ univ F ≤ K * ∑ e, T e)
    (hR : 0 < R) (hcard : (#(univ : Finset E) : ℝ) ≤ R * ↑(M / m * (N / n)))
    (hs : 0 < s) (ht : 0 < t)
    (hl : ∀ i j, i + m ≤ M → j + n ≤ N →
      s * U.mass μ 1 ≤ U.energy μ (C.region i (i + m) j (j + n)) F)
    (he : ∀ e, T e ≤ t * U.mass μ 1) :
    s / (R * t) ≤ K := by
  let I := range (M / m) ×ˢ range (N / n)
  let S (p : ℕ × ℕ) := C.region (m * p.1) (m * p.1 + m) (n * p.2) (n * p.2 + n)
  have hI : I.Nonempty := ⟨(0, 0), mem_product.mpr
    ⟨mem_range.mpr ((Nat.le_div_iff_mul_le hm).mpr (by simpa)),
      mem_range.mpr ((Nat.le_div_iff_mul_le hn).mpr (by simpa))⟩⟩
  refine U.ge_of_blocks μ I S F T (fun e _ ↦ hT e) h hI hR (by simpa [I] using hcard)
    hs ht (fun _ _ ↦ subset_univ _) ?_ ?_ (fun e _ ↦ he e)
  · rintro ⟨i, j⟩ hij ⟨l, r⟩ hlr hne
    simp only [I, mem_product, mem_range] at hij hlr
    refine C.off_residual_of_region μ (upper_tile hij.1) (upper_tile hij.2)
      (upper_tile hlr.1) (upper_tile hlr.2) ?_ ha hu hU hF
    refine disjoint_left.mpr fun p hp hp' ↦ hne ?_
    rw [mem_product] at hp hp'
    exact Prod.ext (eq_of_mem_tile hp.1 hp'.1) (eq_of_mem_tile hp.2 hp'.2)
  · rintro ⟨i, j⟩ hij
    simp only [I, mem_product, mem_range] at hij
    exact hl _ _ (upper_tile hij.1) (upper_tile hij.2)

end Continuous

end LGT.PlanarChart
