/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.Schwinger.WalkEnergy

/-!
# Lower bounds for an energy by a map on the end of a chain

A configuration consists of a core `c` and a right part `i`, which meet at a height `x i`; the core
and the right part have to fit at this height. The energy of the core depends on the height, a hop
changes the core or the right part, and a hop of the right part may change the height.

Two such systems have the same cores and different right parts. A linear map `A` on the right parts
that keeps the height maps the states of the first system to states of the second one, whose
energy is at least `F` times their norm. The part of a state that `A` does not use is estimated by
the lowest energies of the cores. If what remains, a quadratic form on the right parts alone, is at
least `δ`, then the lowest energy of the first system is at least `F + δ`
(`LGT.WalkEnergy.add_le_energy_glued`).

The paper version is `docs/conjectures/charge_sector_ordering.md`, section 7.
-/

open Finset

noncomputable section

namespace LGT

namespace WalkEnergy

variable {K I I₀ Λ : Type*} [Fintype K] [Fintype I] [Fintype I₀] [Fintype Λ]

/-- The cores that fit at the height `z`. -/
def coreSystem (fit : K → ℤ → Prop) (U : K → ℤ → ℝ) (h : K → K → Prop)
    (hs : ∀ a b, h a b → h b a) (hi : ∀ a, ¬ h a a) (z : ℤ) : System {c : K // fit c z} where
  hop a b := h a.1 b.1
  symm a b := hs a.1 b.1
  irrefl a := hi a.1
  V a := U a.1 z

/-- Cores and right parts that fit. -/
def gluedSystem (fit : K → ℤ → Prop) (U : K → ℤ → ℝ) (h : K → K → Prop)
    (hs : ∀ a b, h a b → h b a) (hi : ∀ a, ¬ h a a) (x : I → ℤ) (W : I → ℝ) (r : I → I → Prop)
    (rs : ∀ a b, r a b → r b a) (ri : ∀ a, ¬ r a a) : System {p : K × I // fit p.1 (x p.2)} where
  hop p q := (h p.1.1 q.1.1 ∧ p.1.2 = q.1.2) ∨ (p.1.1 = q.1.1 ∧ r p.1.2 q.1.2)
  symm := by
    rintro p q (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact .inl ⟨hs _ _ h1, h2.symm⟩
    · exact .inr ⟨h1.symm, rs _ _ h2⟩
  irrefl := by
    rintro p (⟨h1, -⟩ | ⟨-, h2⟩)
    · exact hi _ h1
    · exact ri _ h2
  V p := U p.1.1 (x p.1.2) + W p.1.2

open Classical in
/-- The bilinear energy form of the cores at the height `z`. -/
def coreForm (U : K → ℤ → ℝ) (h : K → K → Prop) (w : ℝ) (z : ℤ) (f g : K → ℝ) : ℝ :=
  ∑ c, U c z * (f c * g c) - w * ∑ c, ∑ c', if h c c' then f c * g c' else 0

open Classical in
/-- The energy form of the right parts. -/
def endForm (W : I → ℝ) (r : I → I → Prop) (w : ℝ) (v : I → ℝ) : ℝ :=
  ∑ i, W i * v i ^ 2 - w * ∑ i, ∑ i', if r i i' then v i * v i' else 0

theorem sum_subtype_eq {α : Type*} [Fintype α] (P : α → Prop) [Fintype {a // P a}] (f : α → ℝ)
    (h : ∀ a, ¬ P a → f a = 0) : ∑ a : {a // P a}, f a.1 = ∑ a, f a := by
  classical
  rw [← sum_subtype (univ.filter P) (by simp) f]
  exact sum_filter_of_ne fun a _ ha ↦ by
    by_contra hc
    exact ha (h a hc)

variable {fit : K → ℤ → Prop} {U : K → ℤ → ℝ} {h : K → K → Prop}
  {hs : ∀ a b, h a b → h b a} {hi : ∀ a, ¬ h a a} {w : ℝ}

theorem coreSystem_form [∀ z, Fintype {c : K // fit c z}] (z : ℤ) (f : K → ℝ)
    (hf : ∀ c, ¬ fit c z → f c = 0) :
    (coreSystem fit U h hs hi z).form w (fun c ↦ f c.1) = coreForm U h w z f f := by
  classical
  rw [System.form, coreForm]
  congr 1
  · rw [← sum_subtype_eq (fun c ↦ fit c z) _ fun c hc ↦ by rw [hf c hc]; ring]
    exact sum_congr rfl fun c _ ↦ by rw [sq]; rfl
  · congr 1
    rw [← sum_subtype_eq (fun c ↦ fit c z) _ fun c hc ↦ by simp [hf c hc]]
    refine sum_congr rfl fun c _ ↦ ?_
    rw [← sum_subtype_eq (fun c ↦ fit c z) _ fun c' hc ↦ by simp [hf c' hc]]
    rfl

variable {x : I → ℤ} {W : I → ℝ} {r : I → I → Prop} {rs : ∀ a b, r a b → r b a}
  {ri : ∀ a, ¬ r a a}

/-- The energy of a state of the glued system. -/
theorem gluedSystem_form [Fintype {p : K × I // fit p.1 (x p.2)}] (f : K → I → ℝ)
    (hf : ∀ c i, ¬ fit c (x i) → f c i = 0) :
    (gluedSystem fit U h hs hi x W r rs ri).form w (fun p ↦ f p.1.1 p.1.2) =
      ∑ i, coreForm U h w (x i) (fun c ↦ f c i) (fun c ↦ f c i) +
        ∑ c, endForm W r w (f c) := by
  classical
  have e1 : ∑ p : {p : K × I // fit p.1 (x p.2)},
      (gluedSystem fit U h hs hi x W r rs ri).V p * f p.1.1 p.1.2 ^ 2 =
      ∑ c, ∑ i, (U c (x i) + W i) * f c i ^ 2 := by
    rw [← Fintype.sum_prod_type']
    exact sum_subtype_eq (fun p : K × I ↦ fit p.1 (x p.2))
      (fun p ↦ (U p.1 (x p.2) + W p.2) * f p.1 p.2 ^ 2) fun p hp ↦ by simp [hf _ _ hp]
  have e2 : ∑ p : {p : K × I // fit p.1 (x p.2)}, ∑ q : {p : K × I // fit p.1 (x p.2)},
      (if (gluedSystem fit U h hs hi x W r rs ri).hop p q then f p.1.1 p.1.2 * f q.1.1 q.1.2
        else 0) =
      ∑ c, ∑ i, ((∑ c', if h c c' then f c i * f c' i else 0) +
        ∑ i', if r i i' then f c i * f c i' else 0) := by
    have e3 : ∀ p : K × I, ∑ q : {p : K × I // fit p.1 (x p.2)},
        (if (h p.1 q.1.1 ∧ p.2 = q.1.2) ∨ (p.1 = q.1.1 ∧ r p.2 q.1.2) then
          f p.1 p.2 * f q.1.1 q.1.2 else 0) =
        (∑ c', if h p.1 c' then f p.1 p.2 * f c' p.2 else 0) +
          ∑ i', if r p.2 i' then f p.1 p.2 * f p.1 i' else 0 := by
      rintro ⟨c, i⟩
      rw [sum_subtype_eq (fun p : K × I ↦ fit p.1 (x p.2))
        (fun q ↦ if (h c q.1 ∧ i = q.2) ∨ (c = q.1 ∧ r i q.2) then f c i * f q.1 q.2 else 0)
        fun q hq ↦ by simp [hf _ _ hq]]
      have e4 : ∀ q : K × I,
          (if (h c q.1 ∧ i = q.2) ∨ (c = q.1 ∧ r i q.2) then f c i * f q.1 q.2 else 0) =
          (if i = q.2 then (if h c q.1 then f c i * f q.1 q.2 else 0) else 0) +
            if c = q.1 then (if r i q.2 then f c i * f q.1 q.2 else 0) else 0 := by
        rintro ⟨c', i'⟩
        by_cases h1 : c = c'
        · subst h1
          simp [hi c]
        · by_cases h2 : i = i' <;> simp [h1, h2]
      rw [sum_congr rfl fun q _ ↦ e4 q, sum_add_distrib, Fintype.sum_prod_type,
        Fintype.sum_prod_type_right]
      congr 1
      · exact sum_congr rfl fun c' _ ↦ by simp
      · exact sum_congr rfl fun i' _ ↦ by simp
    rw [← Fintype.sum_prod_type' fun c i ↦ (∑ c', if h c c' then f c i * f c' i else 0) +
        ∑ i', if r i i' then f c i * f c i' else 0,
      ← sum_subtype_eq (fun p : K × I ↦ fit p.1 (x p.2)) _ fun p hp ↦ by simp [hf _ _ hp]]
    refine sum_congr rfl fun p _ ↦ ?_
    convert e3 p.1
    rfl
  rw [System.form, e1, e2]
  simp only [coreForm, endForm, sum_add_distrib, sum_sub_distrib, add_mul, ← mul_sum]
  have c1 : ∑ i, ∑ c, U c (x i) * (f c i * f c i) = ∑ c, ∑ i, U c (x i) * f c i ^ 2 := by
    rw [sum_comm]
    simp only [sq]
  have c2 : ∑ i, ∑ c, ∑ c', (if h c c' then f c i * f c' i else 0) =
      ∑ c, ∑ i, ∑ c', if h c c' then f c i * f c' i else 0 := sum_comm
  rw [c1, c2]
  ring

open Classical in
theorem coreForm_sum_left (z : ℤ) (a : I → ℝ) (f : K → I → ℝ) (g : K → ℝ) :
    coreForm U h w z (fun c ↦ ∑ i, a i * f c i) g =
      ∑ i, a i * coreForm U h w z (fun c ↦ f c i) g := by
  have e : ∀ f : K → ℝ, coreForm U h w z f g =
      ∑ c, f c * (U c z * g c - w * ∑ c', if h c c' then g c' else 0) := by
    intro f
    rw [coreForm, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun c _ ↦ ?_
    have e1 : ∑ c', (if h c c' then f c * g c' else 0) =
        f c * ∑ c', if h c c' then g c' else 0 := by
      rw [mul_sum]
      exact sum_congr rfl fun c' _ ↦ by split_ifs <;> simp
    rw [e1]
    ring
  simp only [e, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [mul_sum]
  exact sum_congr rfl fun c _ ↦ mul_assoc _ _ _

open Classical in
theorem coreForm_sum_right (z : ℤ) (a : I → ℝ) (f : K → I → ℝ) (g : K → ℝ) :
    coreForm U h w z g (fun c ↦ ∑ i, a i * f c i) =
      ∑ i, a i * coreForm U h w z g fun c ↦ f c i := by
  have e : ∀ f : K → ℝ, coreForm U h w z g f =
      ∑ c, f c * (U c z * g c - w * ∑ c', if h c' c then g c' else 0) := by
    intro f
    rw [coreForm, sum_comm, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun c _ ↦ ?_
    have e1 : ∑ c', (if h c' c then g c' * f c else 0) =
        f c * ∑ c', if h c' c then g c' else 0 := by
      rw [mul_sum]
      exact sum_congr rfl fun c' _ ↦ by split_ifs <;> simp [mul_comm]
    rw [e1]
    ring
  simp only [e, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [mul_sum]
  exact sum_congr rfl fun c _ ↦ mul_assoc _ _ _

/-- The form of a combination of functions, for a combination whose terms lie at one height. -/
theorem coreForm_sum (z : ℤ) (a : I → ℝ) (ha : ∀ i, a i ≠ 0 → x i = z) (f : K → I → ℝ) :
    coreForm U h w z (fun c ↦ ∑ i, a i * f c i) (fun c ↦ ∑ i, a i * f c i) =
      ∑ i, ∑ i', a i * a i' * coreForm U h w (x i) (fun c ↦ f c i) fun c ↦ f c i' := by
  rw [coreForm_sum_left]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [coreForm_sum_right, mul_sum]
  refine sum_congr rfl fun i' _ ↦ ?_
  by_cases hz : a i = 0
  · rw [hz]
    ring
  · rw [ha i hz]
    ring

theorem sum_comm₃ {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] (f : α → β → γ → ℝ) :
    ∑ a, ∑ b, ∑ c, f a b c = ∑ b, ∑ c, ∑ a, f a b c := by
  rw [sum_comm]
  exact sum_congr rfl fun b _ ↦ sum_comm

variable {x₀ : I₀ → ℤ} {W₀ : I₀ → ℝ} {r₀ : I₀ → I₀ → Prop} {rs₀ : ∀ a b, r₀ a b → r₀ b a}
  {ri₀ : ∀ a, ¬ r₀ a a}

/-- **Lower bound by a map on the right parts.** The map is `A`; the rows `R l`, with weights
`D l ≥ 0` and heights `ξ l`, describe the part of a state that is not used, `Σ D R Rᵀ + AᵀA = 1`.
`F` is a lower bound for the energy of the second system and `F + b l` for the cores at `ξ l`. -/
theorem add_le_energy_glued [∀ z, Fintype {c : K // fit c z}]
    [Fintype {p : K × I // fit p.1 (x p.2)}] [Fintype {p : K × I₀ // fit p.1 (x₀ p.2)}]
    [Nonempty {p : K × I // fit p.1 (x p.2)}] {F δ : ℝ}
    (A : I₀ → I → ℝ) (hA : ∀ j i, A j i ≠ 0 → x i = x₀ j)
    (ξ : Λ → ℤ) (D : Λ → ℝ) (hD : ∀ l, 0 ≤ D l) (R : Λ → I → ℝ) (hR : ∀ l i, R l i ≠ 0 → x i = ξ l)
    (hone : ∀ v : I → ℝ, ∀ u : I → ℝ, ∑ l, D l * ((∑ i, R l i * v i) * ∑ i, R l i * u i) +
      ∑ j, (∑ i, A j i * v i) * (∑ i, A j i * u i) = ∑ i, v i * u i)
    (hF : F ≤ (gluedSystem fit U h hs hi x₀ W₀ r₀ rs₀ ri₀).energy w) (b : Λ → ℝ)
    (hb : ∀ l, Nonempty {c : K // fit c (ξ l)} →
      F + b l ≤ (coreSystem fit U h hs hi (ξ l)).energy w)
    (hQ : ∀ v : I → ℝ, δ * ∑ i, v i ^ 2 ≤ endForm W r w v -
      endForm W₀ r₀ w (fun j ↦ ∑ i, A j i * v i) + ∑ l, D l * (b l * (∑ i, R l i * v i) ^ 2)) :
    F + δ ≤ (gluedSystem fit U h hs hi x W r rs ri).energy w := by
  classical
  refine le_csInf (System.energies_nonempty _ w) ?_
  rintro _ ⟨ψ, hψ, rfl⟩
  -- the state, extended by zero
  let f : K → I → ℝ := fun c i ↦ if hc : fit c (x i) then ψ ⟨(c, i), hc⟩ else 0
  have hf : ∀ c i, ¬ fit c (x i) → f c i = 0 := fun c i hc ↦ dite_eq_right hc
  have hfψ : (fun p : {p : K × I // fit p.1 (x p.2)} ↦ f p.1.1 p.1.2) = ψ := by
    funext p
    exact dite_eq_left p.2
  have hnorm : ∑ c, ∑ i, f c i ^ 2 = 1 := by
    rw [← Fintype.sum_prod_type', ← hψ, ← hfψ]
    exact (sum_subtype_eq (fun p : K × I ↦ fit p.1 (x p.2)) (fun p ↦ f p.1 p.2 ^ 2)
      fun p hp ↦ by simp [hf _ _ hp]).symm
  -- its image and the unused part
  let g : K → I₀ → ℝ := fun c j ↦ ∑ i, A j i * f c i
  have hg : ∀ c j, ¬ fit c (x₀ j) → g c j = 0 := by
    intro c j hc
    refine sum_eq_zero fun i _ ↦ ?_
    by_cases hz : A j i = 0
    · rw [hz, zero_mul]
    · rw [hf c i (by rwa [hA j i hz]), mul_zero]
  let q : Λ → K → ℝ := fun l c ↦ ∑ i, R l i * f c i
  have hq : ∀ l c, ¬ fit c (ξ l) → q l c = 0 := by
    intro l c hc
    refine sum_eq_zero fun i _ ↦ ?_
    by_cases hz : R l i = 0
    · rw [hz, zero_mul]
    · rw [hf c i (by rwa [hR l i hz]), mul_zero]
  -- the energy of the cores is distributed over the image and the unused part
  have hcore : ∑ i, coreForm U h w (x i) (fun c ↦ f c i) (fun c ↦ f c i) =
      ∑ l, D l * coreForm U h w (ξ l) (q l) (q l) +
        ∑ j, coreForm U h w (x₀ j) (fun c ↦ g c j) fun c ↦ g c j := by
    have e1 : ∀ l, coreForm U h w (ξ l) (q l) (q l) = ∑ i, ∑ i', R l i * R l i' *
        coreForm U h w (x i) (fun c ↦ f c i) fun c ↦ f c i' := fun l ↦
      coreForm_sum (ξ l) (R l) (hR l) f
    have e2 : ∀ j, coreForm U h w (x₀ j) (fun c ↦ g c j) (fun c ↦ g c j) =
        ∑ i, ∑ i', A j i * A j i' * coreForm U h w (x i) (fun c ↦ f c i) fun c ↦ f c i' :=
      fun j ↦ coreForm_sum (x₀ j) (A j) (hA j) f
    have e3 : ∀ i i', ∑ l, D l * (R l i * R l i') + ∑ j, A j i * A j i' =
        if i = i' then 1 else 0 := by
      intro i i'
      have h1 := hone (Pi.single i 1) (Pi.single i' 1)
      simpa [Pi.single_apply, eq_comm] using h1
    simp only [e1, e2, mul_sum]
    have s1 := sum_comm₃ fun l i i' ↦ D l * (R l i * R l i' *
      coreForm U h w (x i) (fun c ↦ f c i) fun c ↦ f c i')
    have s2 := sum_comm₃ fun j i i' ↦ A j i * A j i' *
      coreForm U h w (x i) (fun c ↦ f c i) fun c ↦ f c i'
    rw [s1, s2, ← sum_add_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [← sum_add_distrib]
    have e4 : ∀ i', ∑ l, D l * (R l i * R l i' * coreForm U h w (x i) (fun c ↦ f c i)
        fun c ↦ f c i') + ∑ j, A j i * A j i' * coreForm U h w (x i) (fun c ↦ f c i)
          (fun c ↦ f c i') = (if i = i' then 1 else 0) *
            coreForm U h w (x i) (fun c ↦ f c i) fun c ↦ f c i' := by
      intro i'
      rw [← e3, add_mul, sum_mul, sum_mul]
      congr 1
      exact sum_congr rfl fun l _ ↦ by ring
    rw [sum_congr rfl fun i' _ ↦ e4 i']
    simp
  -- the bounds for the image and for the unused part
  have hN : ∀ c, ∑ l, D l * q l c ^ 2 + ∑ j, g c j ^ 2 = ∑ i, f c i ^ 2 := by
    intro c
    have h1 := hone (f c) (f c)
    simpa [sq] using h1
  have hB₀ : F * ∑ c, ∑ j, g c j ^ 2 ≤
      ∑ j, coreForm U h w (x₀ j) (fun c ↦ g c j) (fun c ↦ g c j) + ∑ c, endForm W₀ r₀ w (g c) := by
    rw [← gluedSystem_form (hs := hs) (hi := hi) (rs := rs₀) (ri := ri₀) g hg]
    refine le_trans ?_ (System.energy_mul_le _ w _)
    have h1 : ∑ p : {p : K × I₀ // fit p.1 (x₀ p.2)}, g p.1.1 p.1.2 ^ 2 = ∑ c, ∑ j, g c j ^ 2 := by
      rw [← Fintype.sum_prod_type']
      exact sum_subtype_eq (fun p : K × I₀ ↦ fit p.1 (x₀ p.2)) (fun p ↦ g p.1 p.2 ^ 2)
        fun p hp ↦ by simp [hg _ _ hp]
    rw [h1]
    exact mul_le_mul_of_nonneg_right hF (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hB : ∀ l, (F + b l) * ∑ c, q l c ^ 2 ≤ coreForm U h w (ξ l) (q l) (q l) := by
    intro l
    have h1 : ∑ c : {c : K // fit c (ξ l)}, q l c.1 ^ 2 = ∑ c, q l c ^ 2 :=
      sum_subtype_eq _ (fun c ↦ q l c ^ 2) fun c hc ↦ by simp [hq l c hc]
    rw [← coreSystem_form (hs := hs) (hi := hi) (ξ l) (q l) (hq l)]
    refine le_trans ?_ (System.energy_mul_le _ w _)
    rw [h1]
    rcases isEmpty_or_nonempty {c : K // fit c (ξ l)} with he | hne
    · rw [← h1, univ_eq_empty, sum_empty, mul_zero, mul_zero]
    · exact mul_le_mul_of_nonneg_right (hb l hne) (sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hB' : ∑ l, D l * ((F + b l) * ∑ c, q l c ^ 2) ≤
      ∑ l, D l * coreForm U h w (ξ l) (q l) (q l) :=
    sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_left (hB l) (hD l)
  have hE := sum_le_sum fun c (_ : c ∈ (univ : Finset K)) ↦ hQ (f c)
  rw [← hfψ, gluedSystem_form f hf, hcore]
  have e5 : ∑ l, D l * ((F + b l) * ∑ c, q l c ^ 2) =
      F * ∑ c, ∑ l, D l * q l c ^ 2 + ∑ c, ∑ l, D l * (b l * q l c ^ 2) := by
    have t1 : ∑ c, ∑ l, D l * q l c ^ 2 = ∑ l, ∑ c, D l * q l c ^ 2 := sum_comm
    have t2 : ∑ c, ∑ l, D l * (b l * q l c ^ 2) = ∑ l, ∑ c, D l * (b l * q l c ^ 2) := sum_comm
    rw [t1, t2, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun l _ ↦ ?_
    simp only [← mul_sum]
    ring
  have e6 : F * ∑ c, ∑ l, D l * q l c ^ 2 + F * ∑ c, ∑ j, g c j ^ 2 = F := by
    rw [← mul_add, ← sum_add_distrib, sum_congr rfl fun c _ ↦ hN c, hnorm, mul_one]
  have e7 : ∑ c, (δ * ∑ i, f c i ^ 2) = δ := by rw [← mul_sum, hnorm, mul_one]
  rw [e7] at hE
  simp only [sum_add_distrib, sum_sub_distrib] at hE
  change δ ≤ ∑ c, endForm W r w (f c) - ∑ c, endForm W₀ r₀ w (g c) +
    ∑ c, ∑ l, D l * (b l * q l c ^ 2) at hE
  linarith

end WalkEnergy

end LGT

end
