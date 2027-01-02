/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.Schwinger.HeightGap
import LGTLean.Models.Schwinger.LocalMap

/-!
# The staggered chain cut before its last three sites

The height configurations of the staggered chain on `N = 2 a + 4` sites that end at `y` are written
as a core, the heights on the columns `0, …, 2 a`, and a right part, the steps of the last three
sites. They meet at the height of the column `2 a + 1`. The cores that fit at the height `z` are the
configurations of the chain on `2 a + 1` sites that end at `z`.

## Main results

* `LGT.HeightSystem.coreSystem_energy` — the energy of the cores.
* `LGT.HeightSystem.gluedSystem_energy` — the energy of the chain.
-/

open Finset

noncomputable section

namespace LGT

namespace HeightSystem

open WalkEnergy

variable {a : ℕ}

/-! ### Cores -/

/-- The heights of the core. -/
abbrev Core (a : ℕ) : Type := Fin (2 * a + 1) → Set.Icc (-(2 * a + 6) : ℤ) (2 * a + 6)

/-- The core continued by the height `z`. -/
def extend (c : Core a) (z : ℤ) (j : Fin (2 * (a + 1) + 3 + 1)) : ℤ :=
  if h : (j : ℕ) < 2 * a + 1 then c ⟨j, h⟩ else z

/-- The core fits at the height `z`. -/
def Fit (c : Core a) (z : ℤ) : Prop := Steps (extend c z) ∧ (c ⟨0, by omega⟩ : ℤ) = 0

/-- A hop of the core. -/
def coreHop (c c' : Core a) : Prop :=
  ∃ j, (∀ i, i ≠ j → c' i = c i) ∧ |(c' j : ℤ) - c j| = 1

theorem coreHop_symm (c c' : Core a) (h : coreHop c c') : coreHop c' c := by
  obtain ⟨j, h1, h2⟩ := h
  exact ⟨j, fun i hi ↦ (h1 i hi).symm, by rw [abs_sub_comm]; exact h2⟩

theorem coreHop_irrefl (c : Core a) : ¬ coreHop c c := by
  rintro ⟨j, -, h⟩
  simp at h

/-- The energy of the core at the height `z`. -/
def coreEnergy (J m : ℝ) (c : Core a) (z : ℤ) : ℝ :=
  potential J m (windowWeight (a + 1) (2 * a + 1)) (extend c z)

/-- The heights of a configuration as a core. -/
def toCore (L : Fin (2 * (a + 1) + 3 + 1) → ℤ) (h : Steps L) (h0 : L 0 = 0) : Core a := fun j ↦
  ⟨L ⟨j, by omega⟩, by
    have h1 := h.abs_sub_le ⟨j, by omega⟩
    rw [h0, sub_zero, abs_le] at h1
    have h2 := j.isLt
    simp only at h1
    constructor <;> omega⟩

theorem extend_of_lt (c : Core a) (z : ℤ) {j : Fin (2 * (a + 1) + 3 + 1)}
    (h : (j : ℕ) < 2 * a + 1) : extend c z j = c ⟨j, h⟩ := dite_eq_left h

theorem extend_of_le (c : Core a) (z : ℤ) {j : Fin (2 * (a + 1) + 3 + 1)}
    (h : 2 * a + 1 ≤ (j : ℕ)) : extend c z j = z := dite_eq_right (not_lt.mpr h)

/-- The cores that fit at `z` are the configurations on `2 a + 1` sites that end at `z`. -/
def coreEquiv (a : ℕ) (z : ℤ) : {c : Core a // Fit c z} ≃ Win (a + 1) (2 * a + 1) 0 z where
  toFun c := ⟨extend c.1 z, c.2.1, fun j hj ↦ by
    rcases hj with hj | hj
    · rw [extend_of_lt _ _ (by omega), endValue, ite_eq_left hj, ← c.2.2]
      exact congrArg (fun i ↦ (c.1 i : ℤ)) (Fin.ext hj)
    · rw [extend_of_le _ _ hj, endValue, ite_eq_right (by omega)]⟩
  invFun L := ⟨toCore L.1 L.2.1 (L.2.2 0 (.inl rfl)), by
    have h1 : extend (toCore L.1 L.2.1 (L.2.2 0 (.inl rfl))) z = L.1 := by
      funext j
      by_cases h : (j : ℕ) < 2 * a + 1
      · rw [extend_of_lt _ _ h]
        rfl
      · rw [extend_of_le _ _ (not_lt.mp h), L.2.2 j (.inr (not_lt.mp h)), endValue,
          ite_eq_right (by omega)]
    exact ⟨by rw [h1]; exact L.2.1, L.2.2 0 (.inl rfl)⟩⟩
  left_inv c := Subtype.ext (funext fun j ↦ Subtype.ext (extend_of_lt _ _ j.isLt))
  right_inv L := Subtype.ext (funext fun j ↦ by
    by_cases h : (j : ℕ) < 2 * a + 1
    · exact extend_of_lt _ _ h
    · change extend _ z j = L.1 j
      rw [extend_of_le _ _ (not_lt.mp h), L.2.2 j (.inr (not_lt.mp h)), endValue,
        ite_eq_right (by omega)])

instance (z : ℤ) : Fintype {c : Core a // Fit c z} := Fintype.ofFinite _

theorem hop_extend_iff (c c' : Core a) (z : ℤ) :
    Hop (extend c z) (extend c' z) ↔ coreHop c c' := by
  constructor
  · rintro ⟨j, h1, h2⟩
    have hj : (j : ℕ) < 2 * a + 1 := by
      by_contra h
      rw [extend_of_le _ _ (not_lt.mp h), extend_of_le _ _ (not_lt.mp h)] at h2
      simp at h2
    rw [extend_of_lt _ _ hj, extend_of_lt _ _ hj] at h2
    refine ⟨⟨j, hj⟩, fun i hi ↦ Subtype.ext ?_, h2⟩
    have h3 := h1 ⟨i, by omega⟩ fun h ↦ hi (Fin.ext (by simpa using congrArg Fin.val h))
    rwa [extend_of_lt _ _ i.isLt, extend_of_lt _ _ i.isLt] at h3
  · rintro ⟨j, h1, h2⟩
    refine ⟨⟨j, by omega⟩, fun i hi ↦ ?_, ?_⟩
    · by_cases h : (i : ℕ) < 2 * a + 1
      · rw [extend_of_lt _ _ h, extend_of_lt _ _ h, h1 ⟨i, h⟩ fun h' ↦ hi (Fin.ext (by
          simpa using congrArg Fin.val h'))]
      · rw [extend_of_le _ _ (not_lt.mp h), extend_of_le _ _ (not_lt.mp h)]
    · rw [extend_of_lt _ _ j.isLt, extend_of_lt _ _ j.isLt]
      exact h2

/-- **The energy of the cores at `z`** is that of the chain on `2 a + 1` sites from `0` to `z`. -/
theorem coreSystem_energy (J w m : ℝ) (z : ℤ) :
    (coreSystem (Fit (a := a)) (coreEnergy J m) coreHop coreHop_symm coreHop_irrefl z).energy w =
      windowEnergy (a + 1) (2 * a + 1) J w m 0 z :=
  System.energy_congr _ _ w (coreEquiv a z) (fun c c' ↦ (hop_extend_iff c.1 c'.1 z).symm)
    fun _ ↦ rfl

/-! ### Right parts -/

/-- The three steps of the last sites: `true` for a particle. -/
abbrev Bits : Type := Bool × Bool × Bool

/-- The value of a bit. -/
def bit (b : Bool) : ℤ := if b then 1 else 0

/-- The height of the column `2 a + 3` of a right part that ends at `y`. -/
def height₃ (y : ℤ) (t : Bits) : ℤ := y + bit t.2.2

/-- The height of the column `2 a + 2`. -/
def height₂ (y : ℤ) (t : Bits) : ℤ := height₃ y t - bit t.2.1

/-- The height of the column `2 a + 1`, where the right part meets the core. -/
def height₁ (y : ℤ) (t : Bits) : ℤ := height₂ y t + bit t.1

/-- A hop of the right part changes one of its three heights by one. -/
def bitsHop (t t' : Bits) : Prop :=
  (|height₁ 0 t' - height₁ 0 t| = 1 ∧ height₂ 0 t' = height₂ 0 t ∧ height₃ 0 t' = height₃ 0 t) ∨
  (height₁ 0 t' = height₁ 0 t ∧ |height₂ 0 t' - height₂ 0 t| = 1 ∧ height₃ 0 t' = height₃ 0 t) ∨
  (height₁ 0 t' = height₁ 0 t ∧ height₂ 0 t' = height₂ 0 t ∧ |height₃ 0 t' - height₃ 0 t| = 1)

instance : DecidableRel bitsHop := fun _ _ ↦ by unfold bitsHop; infer_instance

theorem bitsHop_symm : ∀ t t', bitsHop t t' → bitsHop t' t := by decide

theorem bitsHop_irrefl : ∀ t, ¬ bitsHop t t := by decide

theorem height_sub (y : ℤ) (t t' : Bits) :
    height₁ y t' - height₁ y t = height₁ 0 t' - height₁ 0 t ∧
      height₂ y t' - height₂ y t = height₂ 0 t' - height₂ 0 t ∧
        height₃ y t' - height₃ y t = height₃ 0 t' - height₃ 0 t := by
  simp only [height₁, height₂, height₃]
  refine ⟨?_, ?_, ?_⟩ <;> ring

theorem bits_ext (y : ℤ) {t t' : Bits} (h1 : height₁ y t = height₁ y t')
    (h2 : height₂ y t = height₂ y t') (h3 : height₃ y t = height₃ y t') : t = t' := by
  obtain ⟨t1, t2, t3⟩ := t
  obtain ⟨u1, u2, u3⟩ := t'
  simp only [height₁, height₂, height₃, bit] at h1 h2 h3
  cases t1 <;> cases t2 <;> cases t3 <;> cases u1 <;> cases u2 <;> cases u3 <;>
    first
    | rfl
    | (exfalso; simp only [Bool.false_eq_true, ite_true, ite_false] at h1 h2 h3; omega)

/-- The energy of a right part: the electric energy of the three links and the mass of the last
three sites. -/
def bitsEnergy (J m : ℝ) (y : ℤ) (t : Bits) : ℝ :=
  J * ((height₁ y t ^ 2 + height₂ y t ^ 2 + height₃ y t ^ 2 : ℤ) : ℝ) +
    m * ((bit t.1 + bit t.2.1 + bit t.2.2 : ℤ) : ℝ)

/-- The heights of a core and a right part. -/
def join (c : Core a) (y : ℤ) (t : Bits) (j : Fin (2 * (a + 1) + 3 + 1)) : ℤ :=
  if (j : ℕ) ≤ 2 * a + 1 then extend c (height₁ y t) j
  else if (j : ℕ) = 2 * a + 2 then height₂ y t
  else if (j : ℕ) = 2 * a + 3 then height₃ y t else y

theorem join_of_le (c : Core a) (y : ℤ) (t : Bits) {j : Fin (2 * (a + 1) + 3 + 1)}
    (h : (j : ℕ) ≤ 2 * a + 1) : join c y t j = extend c (height₁ y t) j := ite_eq_left h

theorem join₁ (c : Core a) (y : ℤ) (t : Bits) {j : Fin (2 * (a + 1) + 3 + 1)}
    (h : (j : ℕ) = 2 * a + 1) : join c y t j = height₁ y t := by
  rw [join_of_le _ _ _ h.le, extend_of_le _ _ h.ge]

theorem join₂ (c : Core a) (y : ℤ) (t : Bits) {j : Fin (2 * (a + 1) + 3 + 1)}
    (h : (j : ℕ) = 2 * a + 2) : join c y t j = height₂ y t := by
  rw [join, ite_eq_right (by omega), ite_eq_left h]

theorem join₃ (c : Core a) (y : ℤ) (t : Bits) {j : Fin (2 * (a + 1) + 3 + 1)}
    (h : (j : ℕ) = 2 * a + 3) : join c y t j = height₃ y t := by
  rw [join, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h]

theorem join₄ (c : Core a) (y : ℤ) (t : Bits) {j : Fin (2 * (a + 1) + 3 + 1)}
    (h : 2 * a + 4 ≤ (j : ℕ)) : join c y t j = y := by
  rw [join, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

theorem bit_eq (b : Bool) : bit b = 0 ∨ bit b = 1 := by cases b <;> simp [bit]

theorem steps_join {c : Core a} {y : ℤ} {t : Bits} (h : Fit c (height₁ y t)) :
    Steps (join c y t) := by
  intro i j hij
  have b1 := bit_eq t.1
  have b2 := bit_eq t.2.1
  have b3 := bit_eq t.2.2
  by_cases h1 : (j : ℕ) ≤ 2 * a + 1
  · rw [join_of_le _ _ _ h1, join_of_le _ _ _ (by omega)]
    exact h.1 i j hij
  · by_cases h2 : (j : ℕ) = 2 * a + 2
    · rw [join₂ _ _ _ h2, join₁ _ _ _ (by omega), lower, ite_eq_right (by omega), height₁]
      omega
    · by_cases h3 : (j : ℕ) = 2 * a + 3
      · rw [join₃ _ _ _ h3, join₂ _ _ _ (by omega), lower, ite_eq_left (by omega), height₂]
        omega
      · by_cases h4 : (j : ℕ) = 2 * a + 4
        · rw [join₄ _ _ _ (by omega), join₃ _ _ _ (by omega), lower, ite_eq_right (by omega),
            height₃]
          omega
        · rw [join₄ _ _ _ (by omega), join₄ _ _ _ (by omega), lower, ite_eq_left (by omega)]
          omega

/-- A core and a right part that fit, as a configuration of the chain. -/
def joinConf (y : ℤ) (p : {p : Core a × Bits // Fit p.1 (height₁ y p.2)}) :
    Win (a + 1) (2 * (a + 1) + 2) 0 y :=
  ⟨join p.1.1 y p.1.2, steps_join p.2, fun j hj ↦ by
    rcases hj with hj | hj
    · rw [join_of_le _ _ _ (by omega), extend_of_lt _ _ (by omega), endValue, ite_eq_left hj,
        ← p.2.2]
      exact congrArg (fun i ↦ (p.1.1 i : ℤ)) (Fin.ext hj)
    · rw [join₄ _ _ _ (by omega), endValue, ite_eq_right (by omega)]⟩

theorem joinConf_bijective (y : ℤ) : Function.Bijective (joinConf (a := a) y) := by
  constructor
  · rintro ⟨⟨c, t⟩, hp⟩ ⟨⟨c', t'⟩, hp'⟩ h
    have h1 : ∀ j, join c y t j = join c' y t' j := congrFun (congrArg Subtype.val h)
    refine Subtype.ext (Prod.ext (funext fun j ↦ Subtype.ext ?_) (bits_ext y ?_ ?_ ?_))
    · have h2 := h1 ⟨j, by omega⟩
      rwa [join_of_le _ _ _ (by simp only; omega), join_of_le _ _ _ (by simp only; omega),
        extend_of_lt _ _ j.isLt, extend_of_lt _ _ j.isLt] at h2
    · have h2 := h1 ⟨2 * a + 1, by omega⟩
      rwa [join₁ _ _ _ rfl, join₁ _ _ _ rfl] at h2
    · have h2 := h1 ⟨2 * a + 2, by omega⟩
      rwa [join₂ _ _ _ rfl, join₂ _ _ _ rfl] at h2
    · have h2 := h1 ⟨2 * a + 3, by omega⟩
      rwa [join₃ _ _ _ rfl, join₃ _ _ _ rfl] at h2
  · intro L
    have hL0 : L.1 0 = 0 := L.2.2 0 (.inl rfl)
    have hy : ∀ j : Fin (2 * (a + 1) + 3 + 1), 2 * a + 4 ≤ (j : ℕ) → L.1 j = y := by
      intro j hj
      rw [L.2.2 j (.inr (by omega)), endValue, ite_eq_right (by omega)]
    let n₁ : Fin (2 * (a + 1) + 3 + 1) := ⟨2 * a + 1, by omega⟩
    let n₂ : Fin (2 * (a + 1) + 3 + 1) := ⟨2 * a + 2, by omega⟩
    let n₃ : Fin (2 * (a + 1) + 3 + 1) := ⟨2 * a + 3, by omega⟩
    have s1 := L.2.1 n₁ n₂ rfl
    have s2 := L.2.1 n₂ n₃ rfl
    have s3 := L.2.1 n₃ ⟨2 * a + 4, by omega⟩ rfl
    rw [hy ⟨2 * a + 4, by omega⟩ le_rfl] at s3
    have o1 : ¬ (2 * a + 2) % 2 = 1 := by omega
    have o2 : (2 * a + 3) % 2 = 1 := by omega
    have o3 : ¬ (2 * a + 4) % 2 = 1 := by omega
    simp only [lower, n₁, n₂, n₃, o1, o2, o3, ite_false, ite_true] at s1 s2 s3
    let t : Bits := (decide (L.1 n₁ - L.1 n₂ = 1), decide (L.1 n₃ - L.1 n₂ = 1),
      decide (L.1 n₃ - y = 1))
    have h3 : height₃ y t = L.1 n₃ := by
      simp only [height₃, bit, t, decide_eq_true_eq]
      split_ifs <;> simp only [n₃] at * <;> omega
    have h2 : height₂ y t = L.1 n₂ := by
      rw [height₂, h3]
      simp only [bit, t, decide_eq_true_eq]
      split_ifs <;> simp only [n₂, n₃] at * <;> omega
    have h1 : height₁ y t = L.1 n₁ := by
      rw [height₁, h2]
      simp only [bit, t, decide_eq_true_eq]
      split_ifs <;> simp only [n₁, n₂] at * <;> omega
    have he : ∀ j : Fin (2 * (a + 1) + 3 + 1), (j : ℕ) ≤ 2 * a + 1 →
        extend (toCore L.1 L.2.1 hL0) (height₁ y t) j = L.1 j := by
      intro j hj
      by_cases h : (j : ℕ) < 2 * a + 1
      · rw [extend_of_lt _ _ h]
        rfl
      · rw [extend_of_le _ _ (not_lt.mp h), h1]
        exact congrArg L.1 (Fin.ext (by simp only [n₁]; omega))
    refine ⟨⟨(toCore L.1 L.2.1 hL0, t), ?_, hL0⟩, Subtype.ext (funext fun j ↦ ?_)⟩
    · intro i j hij
      by_cases h : (j : ℕ) ≤ 2 * a + 1
      · rw [he j h, he i (by omega)]
        exact L.2.1 i j hij
      · rw [extend_of_le _ _ (by omega), extend_of_le _ _ (by omega), sub_self, lower]
        split_ifs <;> simp
    · change join (toCore L.1 L.2.1 hL0) y t j = L.1 j
      by_cases h : (j : ℕ) ≤ 2 * a + 1
      · rw [join_of_le _ _ _ h, he j h]
      · by_cases h' : (j : ℕ) = 2 * a + 2
        · rw [join₂ _ _ _ h', h2]
          exact congrArg L.1 (Fin.ext h'.symm)
        · by_cases h'' : (j : ℕ) = 2 * a + 3
          · rw [join₃ _ _ _ h'', h3]
            exact congrArg L.1 (Fin.ext h''.symm)
          · rw [join₄ _ _ _ (by omega), hy j (by omega)]

instance (y : ℤ) : Fintype {p : Core a × Bits // Fit p.1 (height₁ y p.2)} := Fintype.ofFinite _

theorem hop_join_iff (y : ℤ) (c c' : Core a) (t t' : Bits) :
    Hop (join c y t) (join c' y t') ↔ (coreHop c c' ∧ t = t') ∨ (c = c' ∧ bitsHop t t') := by
  have hd := height_sub y t t'
  constructor
  · rintro ⟨j, h1, h2⟩
    have e : ∀ i : Fin (2 * a + 1), (i : ℕ) ≠ j → c' i = c i := by
      intro i hi
      have h3 := h1 ⟨i, by omega⟩ fun h ↦ hi (congrArg Fin.val h)
      rw [join_of_le _ _ _ (by simp only; omega), join_of_le _ _ _ (by simp only; omega),
        extend_of_lt _ _ i.isLt, extend_of_lt _ _ i.isLt] at h3
      exact Subtype.ext h3
    have e₁ : (j : ℕ) ≠ 2 * a + 1 → height₁ y t' = height₁ y t := by
      intro hj
      have h3 := h1 ⟨2 * a + 1, by omega⟩ fun h ↦ hj (congrArg Fin.val h).symm
      rwa [join₁ _ _ _ rfl, join₁ _ _ _ rfl] at h3
    have e₂ : (j : ℕ) ≠ 2 * a + 2 → height₂ y t' = height₂ y t := by
      intro hj
      have h3 := h1 ⟨2 * a + 2, by omega⟩ fun h ↦ hj (congrArg Fin.val h).symm
      rwa [join₂ _ _ _ rfl, join₂ _ _ _ rfl] at h3
    have e₃ : (j : ℕ) ≠ 2 * a + 3 → height₃ y t' = height₃ y t := by
      intro hj
      have h3 := h1 ⟨2 * a + 3, by omega⟩ fun h ↦ hj (congrArg Fin.val h).symm
      rwa [join₃ _ _ _ rfl, join₃ _ _ _ rfl] at h3
    by_cases hj : (j : ℕ) < 2 * a + 1
    · left
      refine ⟨⟨⟨j, hj⟩, fun i hi ↦ e i fun h ↦ hi (Fin.ext h), ?_⟩,
        (bits_ext y (e₁ (by omega)) (e₂ (by omega)) (e₃ (by omega))).symm⟩
      rwa [join_of_le _ _ _ (by omega), join_of_le _ _ _ (by omega), extend_of_lt _ _ hj,
        extend_of_lt _ _ hj] at h2
    · right
      refine ⟨(funext fun i ↦ e i (by omega)).symm, ?_⟩
      rw [bitsHop, ← hd.1, ← hd.2.1, ← hd.2.2]
      by_cases j1 : (j : ℕ) = 2 * a + 1
      · rw [join₁ _ _ _ j1, join₁ _ _ _ j1] at h2
        have := e₂ (by omega)
        have := e₃ (by omega)
        exact .inl ⟨h2, by omega, by omega⟩
      · by_cases j2 : (j : ℕ) = 2 * a + 2
        · rw [join₂ _ _ _ j2, join₂ _ _ _ j2] at h2
          have := e₁ (by omega)
          have := e₃ (by omega)
          exact .inr (.inl ⟨by omega, h2, by omega⟩)
        · by_cases j3 : (j : ℕ) = 2 * a + 3
          · rw [join₃ _ _ _ j3, join₃ _ _ _ j3] at h2
            have := e₁ (by omega)
            have := e₂ (by omega)
            exact .inr (.inr ⟨by omega, by omega, h2⟩)
          · rw [join₄ _ _ _ (by omega), join₄ _ _ _ (by omega)] at h2
            simp at h2
  · rintro (⟨h1, rfl⟩ | ⟨rfl, h1⟩)
    · obtain ⟨j, h2, h3⟩ := (hop_extend_iff c c' (height₁ y t)).mpr h1
      have hj : (j : ℕ) < 2 * a + 1 := by
        by_contra h
        rw [extend_of_le _ _ (not_lt.mp h), extend_of_le _ _ (not_lt.mp h)] at h3
        simp at h3
      refine ⟨j, fun i hi ↦ ?_, ?_⟩
      · by_cases h : (i : ℕ) ≤ 2 * a + 1
        · rw [join_of_le _ _ _ h, join_of_le _ _ _ h, h2 i hi]
        · simp only [join, h, ite_false]
      · rwa [join_of_le _ _ _ (by omega), join_of_le _ _ _ (by omega)]
    · have key : ∀ n : Fin (2 * (a + 1) + 3 + 1), 2 * a + 1 ≤ (n : ℕ) →
          ((n : ℕ) ≠ 2 * a + 1 → height₁ y t' = height₁ y t) →
          ((n : ℕ) ≠ 2 * a + 2 → height₂ y t' = height₂ y t) →
          ((n : ℕ) ≠ 2 * a + 3 → height₃ y t' = height₃ y t) →
          ∀ i, i ≠ n → join c y t' i = join c y t i := by
        intro n hn k1 k2 k3 i hi
        have hi' : (i : ℕ) ≠ n := fun h ↦ hi (Fin.ext h)
        by_cases i0 : (i : ℕ) < 2 * a + 1
        · rw [join_of_le _ _ _ (by omega), join_of_le _ _ _ (by omega), extend_of_lt _ _ i0,
            extend_of_lt _ _ i0]
        · by_cases i1 : (i : ℕ) = 2 * a + 1
          · rw [join₁ _ _ _ i1, join₁ _ _ _ i1, k1 (by omega)]
          · by_cases i2 : (i : ℕ) = 2 * a + 2
            · rw [join₂ _ _ _ i2, join₂ _ _ _ i2, k2 (by omega)]
            · by_cases i3 : (i : ℕ) = 2 * a + 3
              · rw [join₃ _ _ _ i3, join₃ _ _ _ i3, k3 (by omega)]
              · rw [join₄ _ _ _ (by omega), join₄ _ _ _ (by omega)]
      rcases h1 with ⟨h2, h3, h4⟩ | ⟨h2, h3, h4⟩ | ⟨h2, h3, h4⟩
      · refine ⟨⟨2 * a + 1, by omega⟩, key _ le_rfl (fun h ↦ absurd rfl h) (fun _ ↦ by omega)
          (fun _ ↦ by omega), ?_⟩
        rw [join₁ _ _ _ rfl, join₁ _ _ _ rfl, hd.1]
        exact h2
      · refine ⟨⟨2 * a + 2, by omega⟩, key _ (by simp only; omega) (fun _ ↦ by omega)
          (fun h ↦ absurd rfl h) (fun _ ↦ by omega), ?_⟩
        rw [join₂ _ _ _ rfl, join₂ _ _ _ rfl, hd.2.1]
        exact h3
      · refine ⟨⟨2 * a + 3, by omega⟩, key _ (by simp only; omega) (fun _ ↦ by omega)
          (fun _ ↦ by omega) (fun h ↦ absurd rfl h), ?_⟩
        rw [join₃ _ _ _ rfl, join₃ _ _ _ rfl, hd.2.2]
        exact h4

theorem potential_join (J m : ℝ) (y : ℤ) (c : Core a) (t : Bits) :
    potential J m (windowWeight (a + 1) (2 * (a + 1) + 2)) (join c y t) =
      coreEnergy J m c (height₁ y t) + bitsEnergy J m y t := by
  let n₁ : Fin (2 * (a + 1) + 3 + 1) := ⟨2 * a + 1, by omega⟩
  let n₂ : Fin (2 * (a + 1) + 3 + 1) := ⟨2 * a + 2, by omega⟩
  let n₃ : Fin (2 * (a + 1) + 3 + 1) := ⟨2 * a + 3, by omega⟩
  let i₁ : Fin (2 * (a + 1) + 3) := ⟨2 * a + 1, by omega⟩
  let i₂ : Fin (2 * (a + 1) + 3) := ⟨2 * a + 2, by omega⟩
  let i₃ : Fin (2 * (a + 1) + 3) := ⟨2 * a + 3, by omega⟩
  have h1 : ∑ j, windowWeight (a + 1) (2 * (a + 1) + 2) j * join c y t j ^ 2 =
      ∑ j, windowWeight (a + 1) (2 * a + 1) j * extend c (height₁ y t) j ^ 2 +
        (height₁ y t ^ 2 + height₂ y t ^ 2 + height₃ y t ^ 2) := by
    have e : ∀ j, windowWeight (a + 1) (2 * (a + 1) + 2) j * join c y t j ^ 2 =
        windowWeight (a + 1) (2 * a + 1) j * extend c (height₁ y t) j ^ 2 +
          ((if j = n₁ then height₁ y t ^ 2 else 0) + (if j = n₂ then height₂ y t ^ 2 else 0) +
            if j = n₃ then height₃ y t ^ 2 else 0) := by
      intro j
      simp only [windowWeight, n₁, n₂, n₃, Fin.ext_iff]
      by_cases j1 : (j : ℕ) = 2 * a + 1
      · rw [join₁ _ _ _ j1]
        split_ifs <;> first | (exfalso; omega) | simp
      · by_cases j2 : (j : ℕ) = 2 * a + 2
        · rw [join₂ _ _ _ j2]
          split_ifs <;> first | (exfalso; omega) | simp
        · by_cases j3 : (j : ℕ) = 2 * a + 3
          · rw [join₃ _ _ _ j3]
            split_ifs <;> first | (exfalso; omega) | simp
          · by_cases j4 : (j : ℕ) ≤ 2 * a + 1
            · rw [join_of_le _ _ _ j4]
              split_ifs <;> first | (exfalso; omega) | simp
            · split_ifs <;> first | (exfalso; omega) | simp
    rw [sum_congr rfl fun j _ ↦ e j]
    simp only [sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
  have h2 : particles (join c y t) = particles (extend c (height₁ y t)) +
      (bit t.1 + bit t.2.1 + bit t.2.2) := by
    have e : ∀ i : Fin (2 * (a + 1) + 3), |join c y t i.succ - join c y t i.castSucc| =
        |extend c (height₁ y t) i.succ - extend c (height₁ y t) i.castSucc| +
          ((if i = i₁ then bit t.1 else 0) + (if i = i₂ then bit t.2.1 else 0) +
            if i = i₃ then bit t.2.2 else 0) := by
      intro i
      have v1 : (i.succ : ℕ) = i + 1 := rfl
      have v2 : (i.castSucc : ℕ) = i := rfl
      simp only [i₁, i₂, i₃, Fin.ext_iff]
      by_cases j0 : (i : ℕ) ≤ 2 * a
      · rw [join_of_le _ _ _ (by omega), join_of_le _ _ _ (by omega)]
        split_ifs <;> first | (exfalso; omega) | simp
      · rw [extend_of_le _ _ (by omega), extend_of_le _ _ (by omega), sub_self, abs_zero, zero_add]
        by_cases j1 : (i : ℕ) = 2 * a + 1
        · rw [join₂ _ _ _ (by omega), join₁ _ _ _ (by omega), height₁]
          rcases bit_eq t.1 with h | h <;> rw [h] <;> split_ifs <;>
            first | (exfalso; omega) | simp
        · by_cases j2 : (i : ℕ) = 2 * a + 2
          · rw [join₃ _ _ _ (by omega), join₂ _ _ _ (by omega), height₂]
            rcases bit_eq t.2.1 with h | h <;> rw [h] <;> split_ifs <;>
              first | (exfalso; omega) | simp
          · by_cases j3 : (i : ℕ) = 2 * a + 3
            · rw [join₄ _ _ _ (by omega), join₃ _ _ _ (by omega), height₃]
              rcases bit_eq t.2.2 with h | h <;> rw [h] <;> split_ifs <;>
                simp
            · rw [join₄ _ _ _ (by omega), join₄ _ _ _ (by omega)]
              simp [j1, j2, j3]
    rw [particles, particles, sum_congr rfl fun i _ ↦ e i]
    simp only [sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
  rw [potential, h1, h2, coreEnergy, potential, bitsEnergy]
  push_cast
  ring

/-- **The energy of the chain as an energy of cores and right parts.** -/
theorem gluedSystem_energy (J w m : ℝ) (y : ℤ) :
    (gluedSystem (Fit (a := a)) (coreEnergy J m) coreHop coreHop_symm coreHop_irrefl (height₁ y)
      (bitsEnergy J m y) bitsHop bitsHop_symm bitsHop_irrefl).energy w =
      windowEnergy (a + 1) (2 * (a + 1) + 2) J w m 0 y :=
  System.energy_congr _ _ w (Equiv.ofBijective _ (joinConf_bijective y))
    (fun p p' ↦ (hop_join_iff y p.1.1 p'.1.1 p.1.2 p'.1.2).symm)
    fun p ↦ (potential_join J m y p.1.1 p.1.2).symm

end HeightSystem

end LGT

end
