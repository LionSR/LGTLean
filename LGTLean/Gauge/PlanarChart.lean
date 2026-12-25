/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.RectangleIntegration
import LGTLean.Net.HeatBath
import LGTLean.Net.OverlapMixing

/-!
# Rectangles of plaquettes in a two-dimensional lattice gauge theory

Let `W` be a weight on the configurations `E → G` of the links of a finite system with values in a
finite gauge group. A **planar chart** of size `M × N` (`LGT.PlanarChart`) is a part of the system
which looks like a rectangle of `M × N` plaquettes of the square lattice: links `h i j` from the
point `(i, j)` to the right and `v i j` from `(i, j)` upwards, such that `W` is the product of
`w(U_p)` over the plaquettes `p` of the rectangle and of a further positive factor which does not
depend on the links inside the rectangle. Rectangles in a torus or in a larger lattice are examples,
and so is a torus cut open along a row and a column (`LGTLean/Gauge/TorusHeatBathGap.lean`); the
size of the system and the further factor are arbitrary.

For `i₀ ≤ i₁` and `j₀ ≤ j₁` let `region i₀ i₁ j₀ j₁` be the links inside the rectangle
`[i₀, i₁] × [j₀, j₁]`, those of its boundary excluded.

* The rectangles `[i₀, c'] × [j₀, j₁]` and `[c, i₁] × [j₀, j₁]` with `c < c'` have as union the
  rectangle `[i₀, i₁] × [j₀, j₁]` and as overlap `[c, c'] × [j₀, j₁]`, also for the links inside
  them (`region_union`, `region_inter`).
* **The two-region estimate** (`exists_forall_norm_condProj_region_le`): the heat baths of the two
  rectangles, one after the other, are the heat bath of the union up to an operator of norm at most
  `C ρ^{(c' - c)(j₁ - j₀) - 1}`, where `C` and `ρ < 1` depend on `w` only. This holds at every
  coupling.
* Reflection in the diagonal gives a chart for the weight `w(g⁻¹)` (`transpose`), and with it the
  estimate for two rectangles on top of each other.
-/

open Finset Matrix
open scoped Matrix.Norms.L2Operator

namespace LGT

open ConditionalProjection HeatBath ConvolutionPower RectangleIntegration

variable {E G : Type*} [Group G]

/-- The holonomy of the plaquette with lower left corner `(i, j)`, from the lower right corner
clockwise, for horizontal links `h` and vertical links `v`. -/
def planarHolonomy (h v : ℕ → ℕ → E) (ω : E → G) (i j : ℕ) : G :=
  (ω (h i j))⁻¹ * ω (v i j) * ω (h i (j + 1)) * (ω (v (i + 1) j))⁻¹

/-- A planar chart of size `M × N` of a system with the weight `W`: a rectangle of plaquettes with
the Boltzmann factor `w`, and a further factor independent of the links inside the rectangle. The
links inside the rectangle are distinct from each other and from those of its boundary; the latter
may coincide, as they do for a torus cut open along a row and a column. -/
structure PlanarChart (W : (E → G) → ℝ) (w : G → ℝ) (M N : ℕ) where
  /-- The link from `(i, j)` to `(i + 1, j)`. -/
  h : ℕ → ℕ → E
  /-- The link from `(i, j)` to `(i, j + 1)`. -/
  v : ℕ → ℕ → E
  /-- The factor of the weight independent of the links inside the rectangle. -/
  rest : (E → G) → ℝ
  h_inj : ∀ {i j i' j'}, i < M → j ≤ N → i' < M → 0 < j' → j' < N → h i j = h i' j' →
    i = i' ∧ j = j'
  v_inj : ∀ {i j i' j'}, i ≤ M → j < N → 0 < i' → i' < M → j' < N → v i j = v i' j' →
    i = i' ∧ j = j'
  h_ne_v : ∀ {i j i' j'}, i < M → j ≤ N → 0 < i' → i' < M → j' < N → h i j ≠ v i' j'
  v_ne_h : ∀ {i j i' j'}, i ≤ M → j < N → i' < M → 0 < j' → j' < N → v i j ≠ h i' j'
  rest_pos : ∀ ω, 0 < rest ω
  rest_congr : ∀ ω ω', (∀ e, (∀ i j, i < M → 0 < j → j < N → e ≠ h i j) →
    (∀ i j, 0 < i → i < M → j < N → e ≠ v i j) → ω e = ω' e) → rest ω = rest ω'
  weight_eq : ∀ ω, W ω = rest ω *
    ∏ p ∈ range M ×ˢ range N, w (planarHolonomy h v ω p.1 p.2)

namespace PlanarChart

variable {W : (E → G) → ℝ} {w : G → ℝ} {M N : ℕ}

theorem weight_pos (C : PlanarChart W w M N) (hw : ∀ g, 0 < w g) (ω : E → G) : 0 < W ω := by
  rw [C.weight_eq]
  exact mul_pos (C.rest_pos ω) (prod_pos fun _ _ ↦ hw _)

/-- Reflection in the diagonal. The holonomies become inverse up to conjugation. -/
def transpose (C : PlanarChart W w M N) (hclass : ∀ g h, w (h * g * h⁻¹) = w g) :
    PlanarChart W (fun g ↦ w g⁻¹) N M where
  h i j := C.v j i
  v i j := C.h j i
  rest := C.rest
  h_inj hi hj hi' hj₀ hj' h := (C.v_inj hj hi hj₀ hj' hi' h).symm
  v_inj hi hj hi₀ hi' hj' h := (C.h_inj hj hi hj' hi₀ hi' h).symm
  h_ne_v hi hj hi₀ hi' hj' := C.v_ne_h hj hi hj' hi₀ hi'
  v_ne_h hi hj hi' hj₀ hj' := C.h_ne_v hj hi hj₀ hj' hi'
  rest_pos := C.rest_pos
  rest_congr ω ω' h := C.rest_congr ω ω' fun e h₁ h₂ ↦
    h e (fun i j hi hj hj' ↦ h₂ j i hj hj' hi) fun i j hi hi' hj ↦ h₁ j i hj hi hi'
  weight_eq ω := by
    rw [C.weight_eq, prod_product, prod_product, prod_comm]
    refine congrArg _ (prod_congr rfl fun j _ ↦ prod_congr rfl fun i _ ↦ ?_)
    simp only [planarHolonomy]
    rw [← hclass _ (ω (C.h i (j + 1)) * (ω (C.v (i + 1) j))⁻¹)]
    congr 1
    group

variable [DecidableEq E]

/-- The links inside the rectangle `[i₀, i₁] × [j₀, j₁]`, those of its boundary excluded. -/
def region (C : PlanarChart W w M N) (i₀ i₁ j₀ j₁ : ℕ) : Finset E :=
  ((Ico i₀ i₁ ×ˢ Ioo j₀ j₁).image fun p ↦ C.h p.1 p.2) ∪
    (Ioo i₀ i₁ ×ˢ Ico j₀ j₁).image fun p ↦ C.v p.1 p.2

theorem region_transpose (C : PlanarChart W w M N) (hclass : ∀ g h, w (h * g * h⁻¹) = w g)
    (i₀ i₁ j₀ j₁ : ℕ) : (C.transpose hclass).region j₀ j₁ i₀ i₁ = C.region i₀ i₁ j₀ j₁ := by
  ext e
  simp only [region, transpose, mem_union, mem_image, mem_product, Prod.exists]
  constructor
  · rintro (⟨i, j, ⟨h₁, h₂⟩, h⟩ | ⟨i, j, ⟨h₁, h₂⟩, h⟩)
    exacts [Or.inr ⟨j, i, ⟨h₂, h₁⟩, h⟩, Or.inl ⟨j, i, ⟨h₂, h₁⟩, h⟩]
  · rintro (⟨i, j, ⟨h₁, h₂⟩, h⟩ | ⟨i, j, ⟨h₁, h₂⟩, h⟩)
    exacts [Or.inr ⟨j, i, ⟨h₂, h₁⟩, h⟩, Or.inl ⟨j, i, ⟨h₂, h₁⟩, h⟩]

variable (C : PlanarChart W w M N) {i₀ i₁ j₀ j₁ c c' i j : ℕ}

theorem h_mem_region (hi₁ : i₁ ≤ M) (hj₁ : j₁ ≤ N) (hi : i < M) (hj : j ≤ N) :
    C.h i j ∈ C.region i₀ i₁ j₀ j₁ ↔ i₀ ≤ i ∧ i < i₁ ∧ j₀ < j ∧ j < j₁ := by
  simp only [region, mem_union, mem_image, mem_product, mem_Ico, mem_Ioo, Prod.exists]
  constructor
  · rintro (⟨i', j', ⟨⟨h₁, h₂⟩, h₃, h₄⟩, h⟩ | ⟨i', j', ⟨⟨h₁, h₂⟩, h₃, h₄⟩, h⟩)
    · obtain ⟨rfl, rfl⟩ := C.h_inj hi hj (h₂.trans_le hi₁) (by omega) (h₄.trans_le hj₁) h.symm
      exact ⟨h₁, h₂, h₃, h₄⟩
    · exact absurd h.symm (C.h_ne_v hi hj (by omega) (h₂.trans_le hi₁) (h₄.trans_le hj₁))
  · rintro ⟨h₁, h₂, h₃, h₄⟩
    exact Or.inl ⟨i, j, ⟨⟨h₁, h₂⟩, h₃, h₄⟩, rfl⟩

theorem v_mem_region (hi₁ : i₁ ≤ M) (hj₁ : j₁ ≤ N) (hi : i ≤ M) (hj : j < N) :
    C.v i j ∈ C.region i₀ i₁ j₀ j₁ ↔ i₀ < i ∧ i < i₁ ∧ j₀ ≤ j ∧ j < j₁ := by
  simp only [region, mem_union, mem_image, mem_product, mem_Ico, mem_Ioo, Prod.exists]
  constructor
  · rintro (⟨i', j', ⟨⟨h₁, h₂⟩, h₃, h₄⟩, h⟩ | ⟨i', j', ⟨⟨h₁, h₂⟩, h₃, h₄⟩, h⟩)
    · exact absurd h.symm (C.v_ne_h hi hj (h₂.trans_le hi₁) (by omega) (h₄.trans_le hj₁))
    · obtain ⟨rfl, rfl⟩ := C.v_inj hi hj (by omega) (h₂.trans_le hi₁) (h₄.trans_le hj₁) h.symm
      exact ⟨h₁, h₂, h₃, h₄⟩
  · rintro ⟨h₁, h₂, h₃, h₄⟩
    exact Or.inr ⟨i, j, ⟨⟨h₁, h₂⟩, h₃, h₄⟩, rfl⟩

/-- A link inside the rectangle `[i₀, i₁] × [j₀, j₁]` is one of the links of the chart. -/
theorem exists_of_mem_region {e : E} (he : e ∈ C.region i₀ i₁ j₀ j₁) :
    (∃ i j, (i₀ ≤ i ∧ i < i₁ ∧ j₀ < j ∧ j < j₁) ∧ e = C.h i j) ∨
      ∃ i j, (i₀ < i ∧ i < i₁ ∧ j₀ ≤ j ∧ j < j₁) ∧ e = C.v i j := by
  simp only [region, mem_union, mem_image, mem_product, mem_Ico, mem_Ioo, Prod.exists] at he
  rcases he with ⟨i, j, ⟨⟨h₁, h₂⟩, h₃, h₄⟩, h⟩ | ⟨i, j, ⟨⟨h₁, h₂⟩, h₃, h₄⟩, h⟩
  exacts [Or.inl ⟨i, j, ⟨h₁, h₂, h₃, h₄⟩, h.symm⟩, Or.inr ⟨i, j, ⟨h₁, h₂, h₃, h₄⟩, h.symm⟩]

/-- The union of two overlapping rectangles side by side. -/
theorem region_union (hc : i₀ ≤ c) (hcc' : c < c') (hc' : c' ≤ i₁) (hi₁ : i₁ ≤ M) (hj₁ : j₁ ≤ N) :
    C.region i₀ c' j₀ j₁ ∪ C.region c i₁ j₀ j₁ = C.region i₀ i₁ j₀ j₁ := by
  ext e
  rw [mem_union]
  constructor
  · rintro (he | he) <;>
    · obtain ⟨i, j, hij, rfl⟩ | ⟨i, j, hij, rfl⟩ := C.exists_of_mem_region he
      · rw [C.h_mem_region hi₁ hj₁ (by omega) (by omega)]
        omega
      · rw [C.v_mem_region hi₁ hj₁ (by omega) (by omega)]
        omega
  · intro he
    obtain ⟨i, j, hij, rfl⟩ | ⟨i, j, hij, rfl⟩ := C.exists_of_mem_region he
    · rw [C.h_mem_region (hc'.trans hi₁) hj₁ (by omega) (by omega),
        C.h_mem_region hi₁ hj₁ (by omega) (by omega)]
      omega
    · rw [C.v_mem_region (hc'.trans hi₁) hj₁ (by omega) (by omega),
        C.v_mem_region hi₁ hj₁ (by omega) (by omega)]
      omega

/-- The overlap of two rectangles side by side. -/
theorem region_inter (hc : i₀ ≤ c) (hc' : c' ≤ i₁) (hi₁ : i₁ ≤ M) (hj₁ : j₁ ≤ N) :
    C.region i₀ c' j₀ j₁ ∩ C.region c i₁ j₀ j₁ = C.region c c' j₀ j₁ := by
  ext e
  rw [mem_inter]
  constructor
  · rintro ⟨he, he'⟩
    obtain ⟨i, j, hij, rfl⟩ | ⟨i, j, hij, rfl⟩ := C.exists_of_mem_region he
    · rw [C.h_mem_region hi₁ hj₁ (by omega) (by omega)] at he'
      rw [C.h_mem_region (hc'.trans hi₁) hj₁ (by omega) (by omega)]
      omega
    · rw [C.v_mem_region hi₁ hj₁ (by omega) (by omega)] at he'
      rw [C.v_mem_region (hc'.trans hi₁) hj₁ (by omega) (by omega)]
      omega
  · intro he
    obtain ⟨i, j, hij, rfl⟩ | ⟨i, j, hij, rfl⟩ := C.exists_of_mem_region he
    · rw [C.h_mem_region (hc'.trans hi₁) hj₁ (by omega) (by omega),
        C.h_mem_region hi₁ hj₁ (by omega) (by omega)]
      omega
    · rw [C.v_mem_region (hc'.trans hi₁) hj₁ (by omega) (by omega),
        C.v_mem_region hi₁ hj₁ (by omega) (by omega)]
      omega

/-! ### Dependence of the weight on the links of a region -/

/-- The holonomy of a plaquette outside a rectangle does not depend on the links inside it. -/
theorem planarHolonomy_congr (hi₁ : i₁ ≤ M) (hj₁ : j₁ ≤ N) (hi : i < M) (hj : j < N)
    (hij : ¬(i₀ ≤ i ∧ i < i₁ ∧ j₀ ≤ j ∧ j < j₁)) {ω ω' : E → G}
    (h : ∀ e ∉ C.region i₀ i₁ j₀ j₁, ω e = ω' e) :
    planarHolonomy C.h C.v ω i j = planarHolonomy C.h C.v ω' i j := by
  rw [planarHolonomy, planarHolonomy, h (C.h i j), h (C.v i j), h (C.h i (j + 1)),
    h (C.v (i + 1) j)]
  · rw [C.v_mem_region hi₁ hj₁ (by omega) (by omega)]
    omega
  · rw [C.h_mem_region hi₁ hj₁ (by omega) (by omega)]
    omega
  · rw [C.v_mem_region hi₁ hj₁ (by omega) (by omega)]
    omega
  · rw [C.h_mem_region hi₁ hj₁ (by omega) (by omega)]
    omega

theorem rest_congr_region (hi₁ : i₁ ≤ M) (hj₁ : j₁ ≤ N) {ω ω' : E → G}
    (h : ∀ e ∉ C.region i₀ i₁ j₀ j₁, ω e = ω' e) : C.rest ω = C.rest ω' := by
  refine C.rest_congr ω ω' fun e h₁ h₂ ↦ h e fun he ↦ ?_
  obtain ⟨i, j, hij, rfl⟩ | ⟨i, j, hij, rfl⟩ := C.exists_of_mem_region he
  · exact h₁ i j (by omega) (by omega) (by omega) rfl
  · exact h₂ i j (by omega) (by omega) (by omega) rfl

/-! ### The joint weight of two rectangles side by side -/

/-- The labels of the links inside a rectangle of `(m + 1) × (n + 1)` plaquettes. -/
abbrev InnerLabel (m n : ℕ) : Type :=
  (Fin (m + 1) × Fin n) ⊕ (Fin m × Fin (n + 1))

/-- The links inside the rectangle of `(m + 1) × (n + 1)` plaquettes with lower left corner
`(c, j₀)`. -/
def innerLink (c j₀ m n : ℕ) : InnerLabel m n → E
  | .inl p => C.h (c + p.1) (j₀ + p.2 + 1)
  | .inr p => C.v (c + p.1 + 1) (j₀ + p.2)

omit [DecidableEq E] in
theorem innerLink_injective {m n : ℕ} (hc : c + m + 1 ≤ M) (hj : j₀ + n + 1 ≤ N) :
    Function.Injective (C.innerLink c j₀ m n) := by
  rintro (⟨p, q⟩ | ⟨p, q⟩) (⟨p', q'⟩ | ⟨p', q'⟩) h
  · obtain ⟨h₁, h₂⟩ := C.h_inj (by omega) (by omega) (by omega) (by omega) (by omega) h
    exact congrArg Sum.inl (Prod.ext (Fin.ext (by simpa using h₁)) (Fin.ext (by simpa using h₂)))
  · exact absurd h (C.h_ne_v (by omega) (by omega) (by omega) (by omega) (by omega))
  · exact absurd h.symm (C.h_ne_v (by omega) (by omega) (by omega) (by omega) (by omega))
  · obtain ⟨h₁, h₂⟩ := C.v_inj (by omega) (by omega) (by omega) (by omega) (by omega) h
    exact congrArg Sum.inr (Prod.ext (Fin.ext (by simpa using h₁)) (Fin.ext (by simpa using h₂)))

theorem mem_region_iff_exists_innerLink {m n : ℕ} (e : E) :
    e ∈ C.region c (c + m + 1) j₀ (j₀ + n + 1) ↔ ∃ p, C.innerLink c j₀ m n p = e := by
  constructor
  · intro he
    obtain ⟨i, j, hij, rfl⟩ | ⟨i, j, hij, rfl⟩ := C.exists_of_mem_region he
    · refine ⟨.inl (⟨i - c, by omega⟩, ⟨j - j₀ - 1, by omega⟩), ?_⟩
      simp only [innerLink]
      congr 1 <;> omega
    · refine ⟨.inr (⟨i - c - 1, by omega⟩, ⟨j - j₀, by omega⟩), ?_⟩
      simp only [innerLink]
      congr 1 <;> omega
  · rintro ⟨⟨p, q⟩ | ⟨p, q⟩, rfl⟩
    · refine mem_union_left _ (mem_image.mpr ⟨(c + p, j₀ + q + 1), ?_, rfl⟩)
      simp only [mem_product, mem_Ico, mem_Ioo]
      omega
    · refine mem_union_right _ (mem_image.mpr ⟨(c + p + 1, j₀ + q), ?_, rfl⟩)
      simp only [mem_product, mem_Ico, mem_Ioo]
      omega

/-- The configurations of the links inside a rectangle, column by column and line by line. -/
def innerEquiv (G : Type*) (m n : ℕ) :
    (InnerLabel m n → G) ≃ (Fin (m + 1) → Fin n → G) × (Fin m → Fin (n + 1) → G) :=
  (Equiv.sumArrowEquivProdArrow _ _ _).trans
    ((Equiv.curry _ _ _).prodCongr (Equiv.curry _ _ _))

omit [DecidableEq E] in
/-- The holonomies inside the rectangle, for a configuration `τ` changed on the links inside it. -/
theorem planarHolonomy_extend {m n : ℕ} (hc : c + m + 1 ≤ M) (hj : j₀ + n + 1 ≤ N) (τ : E → G)
    (s : InnerLabel m n → G) (p : Fin (m + 1)) (q : Fin (n + 1)) :
    planarHolonomy C.h C.v (Function.extend (C.innerLink c j₀ m n) s τ) (c + p) (j₀ + q) =
      plaquette (fun p : Fin (m + 1) ↦ τ (C.h (c + p) j₀))
        (fun p : Fin (m + 1) ↦ τ (C.h (c + p) (j₀ + n + 1)))
        (fun q : Fin (n + 1) ↦ τ (C.v c (j₀ + q)))
        (fun q : Fin (n + 1) ↦ τ (C.v (c + m + 1) (j₀ + q)))
        (innerEquiv G m n s).1 (innerEquiv G m n s).2 p q := by
  classical
  have hinj := C.innerLink_injective hc hj
  have hout : ∀ e ∉ C.region c (c + m + 1) j₀ (j₀ + n + 1),
      Function.extend (C.innerLink c j₀ m n) s τ e = τ e := fun e he ↦
    Function.extend_apply' _ _ _ fun h ↦ he ((C.mem_region_iff_exists_innerLink e).mpr h)
  have hin : ∀ l, Function.extend (C.innerLink c j₀ m n) s τ (C.innerLink c j₀ m n l) = s l :=
    fun l ↦ hinj.extend_apply _ _ l
  have hh₀ : Function.extend (C.innerLink c j₀ m n) s τ (C.h (c + p) (j₀ + q)) =
      (Fin.cons (τ (C.h (c + p) j₀)) ((innerEquiv G m n s).1 p) : Fin (n + 1) → G) q := by
    cases q using Fin.cases with
    | zero =>
      rw [hout]
      · simp
      · rw [C.h_mem_region hc hj (by omega) (by omega)]
        simp
    | succ q => exact hin (.inl (p, q))
  have hh₁ : Function.extend (C.innerLink c j₀ m n) s τ (C.h (c + p) (j₀ + q + 1)) =
      (Fin.snoc ((innerEquiv G m n s).1 p) (τ (C.h (c + p) (j₀ + n + 1))) :
        Fin (n + 1) → G) q := by
    cases q using Fin.lastCases with
    | last =>
      rw [hout]
      · simp
      · rw [C.h_mem_region hc hj (by omega) (by simp; omega)]
        simp
    | cast q =>
      rw [Fin.snoc_castSucc]
      exact hin (.inl (p, q))
  have hv₀ : Function.extend (C.innerLink c j₀ m n) s τ (C.v (c + p) (j₀ + q)) =
      (Fin.cons (fun q : Fin (n + 1) ↦ τ (C.v c (j₀ + q))) (innerEquiv G m n s).2 :
        Fin (m + 1) → Fin (n + 1) → G) p q := by
    cases p using Fin.cases with
    | zero =>
      rw [hout]
      · simp
      · rw [C.v_mem_region hc hj (by simp; omega) (by omega)]
        simp
    | succ p => exact hin (.inr (p, q))
  have hv₁ : Function.extend (C.innerLink c j₀ m n) s τ (C.v (c + p + 1) (j₀ + q)) =
      (Fin.snoc (innerEquiv G m n s).2 (fun q : Fin (n + 1) ↦ τ (C.v (c + m + 1) (j₀ + q))) :
        Fin (m + 1) → Fin (n + 1) → G) p q := by
    cases p using Fin.lastCases with
    | last =>
      rw [hout]
      · simp
      · rw [C.v_mem_region hc hj (by simp; omega) (by omega)]
        simp
    | cast p =>
      rw [Fin.snoc_castSucc]
      exact hin (.inr (p, q))
  rw [planarHolonomy, plaquette, hh₀, hh₁, hv₀, hv₁]

variable [Fintype E] [Fintype G] [DecidableEq G]

/-- The holonomy around the rectangle `[c, c + m + 1] × [j₀, j₀ + n + 1]`. -/
def rectangleHolonomy (c j₀ m n : ℕ) (τ : E → G) : G :=
  boundaryHolonomy (fun p : Fin (m + 1) ↦ τ (C.h (c + p) j₀))
    (fun p : Fin (m + 1) ↦ τ (C.h (c + p) (j₀ + n + 1)))
    (fun q : Fin (n + 1) ↦ τ (C.v c (j₀ + q)))
    (fun q : Fin (n + 1) ↦ τ (C.v (c + m + 1) (j₀ + q)))

omit [DecidableEq E] [Fintype E] in
/-- The sum over the links inside a rectangle of the weights of its plaquettes. -/
theorem sum_prod_planarHolonomy_extend (hclass : ∀ g h, w (h * g * h⁻¹) = w g) {m n : ℕ}
    (hc : c + m + 1 ≤ M) (hj : j₀ + n + 1 ≤ N) (τ : E → G) :
    ∑ s : InnerLabel m n → G, ∏ p ∈ Ico c (c + m + 1) ×ˢ Ico j₀ (j₀ + n + 1),
        w (planarHolonomy C.h C.v (Function.extend (C.innerLink c j₀ m n) s τ) p.1 p.2) =
      (Fintype.card G : ℝ) ^ (n * (m + 1) + (n + 1) * m) *
        convPow w ((n + 1) * (m + 1)) (C.rectangleHolonomy c j₀ m n τ) := by
  rw [rectangleHolonomy, ← sum_rectangle_eq_convPow hclass, ← (innerEquiv G m n).sum_comp]
  refine sum_congr rfl fun s _ ↦ ?_
  have hc₁ : c + m + 1 - c = m + 1 := by omega
  have hj₁ : j₀ + n + 1 - j₀ = n + 1 := by omega
  rw [prod_product, prod_Ico_eq_prod_range, hc₁, prod_range]
  refine prod_congr rfl fun p _ ↦ ?_
  rw [prod_Ico_eq_prod_range, hj₁, prod_range]
  exact prod_congr rfl fun q _ ↦ congrArg w (C.planarHolonomy_extend hc hj τ s p q)

/-- **The joint weight of two rectangles side by side**: a function of the links outside the first
one, times a function of the links outside the second one, times a convolution power of `w` with
one factor for each plaquette of the overlap. -/
theorem exists_jointWeight_eq (hw : ∀ g, 0 < w g) (hclass : ∀ g h, w (h * g * h⁻¹) = w g)
    (hc : i₀ ≤ c) (hcc' : c < c') (hc' : c' ≤ i₁) (hi₁ : i₁ ≤ M) (hj : j₀ < j₁) (hj₁ : j₁ ≤ N) :
    ∃ (a b : (E → G) → ℝ) (H : (E → G) → (E → G) → G), (∀ x, 0 ≤ a x) ∧ (∀ y, 0 ≤ b y) ∧
      ∀ x y, keep (C.region i₀ i₁ j₀ j₁) x = keep (C.region i₀ i₁ j₀ j₁) y →
        jointWeight W (keep (C.region i₀ c' j₀ j₁)) (keep (C.region c i₁ j₀ j₁)) x y =
          a x * b y * convPow w ((c' - c) * (j₁ - j₀)) (H x y) := by
  obtain ⟨m, rfl⟩ : ∃ m, c' = c + m + 1 := ⟨c' - c - 1, by omega⟩
  obtain ⟨n, rfl⟩ : ∃ n, j₁ = j₀ + n + 1 := ⟨j₁ - j₀ - 1, by omega⟩
  set A := C.region i₀ (c + m + 1) j₀ (j₀ + n + 1) with hA
  set B := C.region c i₁ j₀ (j₀ + n + 1) with hB
  -- the plaquettes of the overlap, of the first rectangle, and all of them
  set O := Ico c (c + m + 1) ×ˢ Ico j₀ (j₀ + n + 1) with hO
  set Q := Ico i₀ (c + m + 1) ×ˢ Ico j₀ (j₀ + n + 1) with hQ
  set P := range M ×ˢ range N with hP
  have hOQ : O ⊆ Q := product_subset_product (Ico_subset_Ico_left hc) subset_rfl
  have hQP : Q ⊆ P := fun p hp ↦ by
    simp only [hQ, hP, mem_product, mem_Ico, mem_range] at hp ⊢
    omega
  set F : (E → G) → ℕ × ℕ → ℝ := fun ω p ↦ w (planarHolonomy C.h C.v ω p.1 p.2) with hF
  have hF0 : ∀ ω s, 0 ≤ ∏ p ∈ s, F ω p := fun ω s ↦ prod_nonneg fun _ _ ↦ (hw _).le
  refine ⟨fun x ↦ if keep A x = x then (Fintype.card G : ℝ) ^ (n * (m + 1) + (n + 1) * m) *
      (C.rest x * ∏ p ∈ P \ Q, F x p) else 0,
    fun y ↦ if keep B y = y then ∏ p ∈ Q \ O, F y p else 0,
    fun x y ↦ C.rectangleHolonomy c j₀ m n (A.piecewise y x), fun x ↦ ?_, fun y ↦ ?_,
    fun x y hxy ↦ ?_⟩
  · dsimp only
    split_ifs
    exacts [mul_nonneg (by positivity) (mul_nonneg (C.rest_pos x).le (hF0 _ _)), le_rfl]
  · dsimp only
    split_ifs
    exacts [hF0 _ _, le_rfl]
  have hempty : ∀ X x', keep X x' ≠ x' → ∀ ω : E → G, keep X ω ≠ x' := by
    rintro X x' h ω rfl
    exact h (keep_keep_of_subset subset_rfl ω)
  beta_reduce
  by_cases hx : keep A x = x
  swap
  · rw [ite_eq_right hx, zero_mul, zero_mul, jointWeight, filter_eq_empty_iff.mpr, sum_empty]
    exact fun ω _ h ↦ hempty A x hx ω h.1
  by_cases hy : keep B y = y
  swap
  · rw [ite_eq_right hy, mul_zero, zero_mul, jointWeight, filter_eq_empty_iff.mpr, sum_empty]
    exact fun ω _ h ↦ hempty B y hy ω h.2
  rw [ite_eq_left hx, ite_eq_left hy]
  have hinter : A ∩ B = C.region c (c + m + 1) j₀ (j₀ + n + 1) := C.region_inter hc hc' hi₁ hj₁
  have hunion : A ∪ B = C.region i₀ i₁ j₀ (j₀ + n + 1) := C.region_union hc hcc' hc' hi₁ hj₁
  have hinj := C.innerLink_injective (hc'.trans hi₁) hj₁
  have hrange : ∀ e, e ∈ A ∩ B ↔ ∃ p, C.innerLink c j₀ m n p = e := fun e ↦ by
    rw [hinter]
    exact C.mem_region_iff_exists_innerLink e
  rw [jointWeight_keep_eq_sum hinj hrange hx hy (by rw [hunion]; exact hxy)]
  set τ := A.piecewise y x with hτ
  have hxy' := keep_eq_keep_iff.mp hxy
  -- the configurations over `(x, y)` agree with `x` outside `A` and with `y` outside `B`
  have hext : ∀ (s : InnerLabel m n → G), ∀ e ∉ A ∩ B,
      Function.extend (C.innerLink c j₀ m n) s τ e = τ e := fun s e he ↦
    Function.extend_apply' _ _ _ fun h ↦ he (hinter ▸ (C.mem_region_iff_exists_innerLink e).mpr h)
  have hωx : ∀ (s : InnerLabel m n → G), ∀ e ∉ A,
      Function.extend (C.innerLink c j₀ m n) s τ e = x e := fun s e he ↦ by
    rw [hext s e fun h ↦ he (mem_inter.mp h).1, hτ, piecewise_eq_of_notMem _ _ _ he]
  have hωy : ∀ (s : InnerLabel m n → G), ∀ e ∉ B,
      Function.extend (C.innerLink c j₀ m n) s τ e = y e := fun s e he ↦ by
    rw [hext s e fun h ↦ he (mem_inter.mp h).2, hτ]
    by_cases heA : e ∈ A
    · exact piecewise_eq_of_mem _ _ _ heA
    · rw [piecewise_eq_of_notMem _ _ _ heA]
      refine hxy' e ?_
      rw [← hunion, mem_union, not_or]
      exact ⟨heA, he⟩
  have hterm : ∀ s : InnerLabel m n → G,
      W (Function.extend (C.innerLink c j₀ m n) s τ) =
        (C.rest x * ∏ p ∈ P \ Q, F x p) * (∏ p ∈ Q \ O, F y p) *
          ∏ p ∈ O, F (Function.extend (C.innerLink c j₀ m n) s τ) p := by
    intro s
    set ω := Function.extend (C.innerLink c j₀ m n) s τ with hω
    have h₁ : ∏ p ∈ P \ Q, F ω p = ∏ p ∈ P \ Q, F x p := prod_congr rfl fun p hp ↦ by
      simp only [hP, hQ, mem_sdiff, mem_product, mem_Ico, mem_range] at hp
      exact congrArg w (C.planarHolonomy_congr (hc'.trans hi₁) hj₁ (by omega) (by omega)
        (by omega) (hωx s))
    have h₂ : ∏ p ∈ Q \ O, F ω p = ∏ p ∈ Q \ O, F y p := prod_congr rfl fun p hp ↦ by
      simp only [hO, hQ, mem_sdiff, mem_product, mem_Ico] at hp
      exact congrArg w (C.planarHolonomy_congr hi₁ hj₁ (by omega) (by omega) (by omega) (hωy s))
    have hprod : ∏ p ∈ P, F ω p =
        (∏ p ∈ P \ Q, F ω p) * ((∏ p ∈ Q \ O, F ω p) * ∏ p ∈ O, F ω p) := by
      rw [prod_sdiff hOQ, prod_sdiff hQP]
    rw [C.weight_eq, C.rest_congr_region (hc'.trans hi₁) hj₁ (hωx s)]
    change C.rest x * ∏ p ∈ P, F ω p = _
    rw [hprod, h₁, h₂]
    ring
  rw [sum_congr rfl fun s _ ↦ hterm s, ← mul_sum,
    C.sum_prod_planarHolonomy_extend hclass (hc'.trans hi₁) hj₁ τ]
  have hN : (c + m + 1 - c) * (j₀ + n + 1 - j₀) = (n + 1) * (m + 1) := by
    rw [show c + m + 1 - c = m + 1 by omega, show j₀ + n + 1 - j₀ = n + 1 by omega, mul_comm]
  rw [hN]
  ring

/-- **The two-region estimate in two space-time dimensions, at every coupling.** There are `C` and
`ρ < 1` depending on the positive class function `w` on the finite gauge group only, such that in
every system with a planar chart, the heat baths of two overlapping rectangles
`[i₀, c'] × [j₀, j₁]` and `[c, i₁] × [j₀, j₁]`, one after the other, are the heat bath of their
union up to an operator of norm at most `C ρ^{(c' - c)(j₁ - j₀) - 1}`. The exponent is the area of
the overlap minus one. -/
theorem _root_.LGT.exists_forall_norm_condProj_region_le.{u, v} {G : Type u} [Group G] [Fintype G]
    [DecidableEq G] {w : G → ℝ} (hw : ∀ g, 0 < w g) (hclass : ∀ g h, w (h * g * h⁻¹) = w g) :
    ∃ K ρ : ℝ, 0 ≤ K ∧ 0 ≤ ρ ∧ ρ < 1 ∧ ∀ (E : Type v) [Fintype E] [DecidableEq E]
      (W : (E → G) → ℝ) (M N : ℕ) (C : PlanarChart W w M N) (i₀ i₁ j₀ j₁ c c' : ℕ),
      i₀ ≤ c → c < c' → c' ≤ i₁ → i₁ ≤ M → j₀ < j₁ → j₁ ≤ N →
        ‖condProj W (keep (C.region c i₁ j₀ j₁)) * condProj W (keep (C.region i₀ c' j₀ j₁)) -
          condProj W (keep (C.region i₀ i₁ j₀ j₁))‖ ≤ K * ρ ^ ((c' - c) * (j₁ - j₀) - 1) := by
  obtain ⟨K, ρ, hK, hρ, hρ1, h⟩ := OverlapMixing.exists_forall_norm_condProj_le.{max u v} hw
  refine ⟨K, ρ, hK, hρ, hρ1, fun E _ _ W M N C i₀ i₁ j₀ j₁ c c' hc hcc' hc' hi₁ hj hj₁ ↦ ?_⟩
  obtain ⟨a, b, H, ha, hb, hJ⟩ := C.exists_jointWeight_eq hw hclass hc hcc' hc' hi₁ hj hj₁
  have hunion := C.region_union (j₀ := j₀) hc hcc' hc' hi₁ hj₁
  have hpos : 0 < (c' - c) * (j₁ - j₀) := Nat.mul_pos (by omega) (by omega)
  refine h _ (E → G) (E → G) (E → G) (E → G) W _ _ _ (keep (C.region i₀ i₁ j₀ j₁))
    (keep (C.region i₀ i₁ j₀ j₁)) a b H (C.weight_pos hw)
    (fun ω ↦ (keep_keep_of_subset (hunion ▸ subset_union_left) ω).symm)
    (fun ω ↦ (keep_keep_of_subset (hunion ▸ subset_union_right) ω).symm) ha hb fun x y hxy ↦ ?_
  rw [Nat.sub_add_cancel hpos]
  exact hJ x y hxy

end PlanarChart

end LGT
