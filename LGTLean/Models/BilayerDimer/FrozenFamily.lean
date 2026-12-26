/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.BilayerDimer.Subcharges

/-!
# The chiral subcharges do not determine the fragments of the bilayer dimer model

arXiv:2011.10055v1, `main.tex`, line 490, speaks for a cylinder with open ends of "the different
disconnected subspaces that each can be labelled by a set of values `{Q_φ}`" of the chiral
subcharges, at a fixed flux. These labels are incomplete: **on the cylinder of circumference 4 and
length `4 n` there are `2^n` frozen states with the same flux and the same values of all `Q_φ`**,
and no two of them are in the same fragment (`exists_frozen_family`). So the number of fragments for
one set of labels can grow exponentially with the length.

**The states.** There are two frozen states of length 2 with one winding loop, a charge `-1` with
the chirality `0` and a charge `+1` with the chirality `-1`. A rotation by two sites around the
cylinder exchanges them. Pieces of this kind are separated by pieces of length 2 with two winding
loops and no charges; each of the `n` pieces can be chosen freely (`family`).

**What this does not change.** The source concludes that the model is strongly fragmented at finite
flux density, since every set of labels has an exponentially small part of the states. Finer
fragments only strengthen this. Its conclusion that the fragmentation is weak without flux needs in
addition that one fragment dominates the states with the same labels, which is not discussed there.
In fact the fragmentation is strong without flux as well, for every even circumference from 4 on,
see `LGTLean/Models/BilayerDimer/FluxFreeSector.lean`.

**Earlier work.** For two simply connected floors Milet and Saldanha, arXiv:1404.6509v2, show that
the invariant does not determine the components in general, although it does if there is more space;
see `LGTLean/Models/BilayerDimer/Subcharges.lean`. That the number of components with the same twist
is exponential is known for open strips with two floors and width at least 3: Saldanha,
arXiv:1912.12102v2, `regulardisk.tex`, `lemma:thin`, and de Marreiros, arXiv:2209.03109v3,
`irregdisks.tex`, `thm:sizecomp` and `thm:thinrectangles`. The ordered product used there has the
`Q_φ`, `φ ≠ 0`, as exponent sums, so that the same follows for equal `Q_φ` on strips. The statement
here is for the cylinder, which is not simply connected and has a flux, with an explicit family.
-/

open Finset

namespace LGT.BilayerDimer

/-- A state is frozen if no plaquette has two parallel dimers. -/
theorem isFrozen_of {Y : ℕ} {s : Occupation Y}
    (h1 : ∀ z x y, s.a z x y = 0 ∨ s.a z x (y + 1) = 0)
    (h2 : ∀ z x y, s.b z x y = 0 ∨ s.b z (x + 1) y = 0)
    (h3 : ∀ x y, s.h x y = 0 ∨ s.h (x + 1) y = 0)
    (h4 : ∀ x y, s.a false x y = 0 ∨ s.a true x y = 0)
    (h5 : ∀ x y, s.h x y = 0 ∨ s.h x (y + 1) = 0)
    (h6 : ∀ x y, s.b false x y = 0 ∨ s.b true x y = 0) : IsFrozen s := by
  intro s'
  constructor <;> intro h
  · cases h with
    | layer c z x y => have := h1 z x y; simp [add, dimerA] at this
    | along c x y => have := h3 x y; simp [add, dimerH] at this
    | around c x y => have := h5 x y; simp [add, dimerH] at this
  · cases h with
    | layer c z x y => have := h2 z x y; simp [add, dimerB] at this
    | along c x y => have := h4 x y; simp [add, dimerA] at this
    | around c x y => have := h6 x y; simp [add, dimerB] at this

/-! ### One piece of length four -/

/-- The dimers along the cylinder in the piece `c`. -/
def pieceA (c z : Bool) (j : ℕ) (y : ZMod 4) : ℕ :=
  if j = 0 ∧ ((z = false ∧ y = if c then 2 else 0) ∨ (z = true ∧ y = if c then 0 else 2)) then 1
  else 0

/-- The dimers around the cylinder in the piece `c`. The last two columns do not depend on `c`. -/
def pieceB (c z : Bool) (j : ℕ) (y : ZMod 4) : ℕ :=
  if (j = 0 ∧ ((z = false ∧ y = if c then 3 else 1) ∨ (z = true ∧ y = if c then 2 else 0))) ∨
      (j = 1 ∧ ((z = false ∧ y = if c then 0 else 2) ∨ (z = true ∧ y = if c then 1 else 3))) ∨
      (j = 2 ∧ ((z = false ∧ (y = 1 ∨ y = 3)) ∨ (z = true ∧ (y = 0 ∨ y = 2)))) ∨
      (j = 3 ∧ ((z = false ∧ (y = 0 ∨ y = 2)) ∨ (z = true ∧ (y = 1 ∨ y = 3)))) then 1
  else 0

/-- The dimers between the layers in the piece `c`. -/
def pieceH (c : Bool) (j : ℕ) (y : ZMod 4) : ℕ :=
  if (j = 0 ∧ y = if c then 1 else 3) ∨ (j = 1 ∧ y = if c then 3 else 1) then 1 else 0

/-- **The family of states**: the pieces `c 0, …, c (n - 1)`, one after the other. -/
def family (n : ℕ) (c : ℕ → Bool) : Occupation 4 where
  a z x y := if x < 4 * n then pieceA (c (x / 4)) z (x % 4) y else 0
  b z x y := if x < 4 * n then pieceB (c (x / 4)) z (x % 4) y else 0
  h x y := if x < 4 * n then pieceH (c (x / 4)) (x % 4) y else 0

variable (n : ℕ) (c : ℕ → Bool)

/-- Two neighbouring columns are in one piece, or the last of a piece and the first of the next. -/
theorem columns (x : ℕ) : (∃ j < 3, x % 4 = j ∧ (x + 1) % 4 = j + 1 ∧ (x + 1) / 4 = x / 4) ∨
    (x % 4 = 3 ∧ (x + 1) % 4 = 0) := by
  rcases (show x % 4 < 3 ∨ x % 4 = 3 by omega) with h | h
  · exact .inl ⟨_, h, rfl, by omega, by omega⟩
  · exact .inr ⟨h, by omega⟩

theorem isState_family : IsState (4 * n) (family n c) where
  sum_eq_one z x y hx := by
    have key : ∀ (c z : Bool) (y : ZMod 4), ∀ j < 4, pieceA c z j y +
        (if j = 0 then 0 else pieceA c z (j - 1) y) + pieceB c z j y + pieceB c z j (y - 1) +
          pieceH c j y = 1 := by decide
    have h3 : ∀ (c z : Bool) (y : ZMod 4), pieceA c z 3 y = 0 := by decide
    have hl : left ((family n c).a z) x y =
        if x % 4 = 0 then 0 else pieceA (c (x / 4)) z (x % 4 - 1) y := by
      rcases x with _ | x
      · rfl
      · have hx' : x < 4 * n := by omega
        simp only [left, family, hx', ite_true]
        rcases columns x with ⟨j, hj, h1, h2, h3'⟩ | ⟨h1, h2⟩
        · rw [h1, h2, h3', ite_eq_right (by omega), Nat.add_sub_cancel]
        · rw [h1, h2, h3, ite_eq_left rfl]
    rw [hl]
    simp only [family, hx, ite_true]
    exact key _ _ _ _ (Nat.mod_lt _ (by norm_num))
  a_eq_zero z x y hx := by
    have h3 : ∀ (c z : Bool) (y : ZMod 4), pieceA c z 3 y = 0 := by decide
    simp only [family]
    split_ifs with h
    · rw [show x % 4 = 3 by omega, h3]
    · rfl
  b_eq_zero z x y hx := by simp [family, not_lt.2 hx]
  h_eq_zero x y hx := by simp [family, not_lt.2 hx]

theorem isFrozen_family : IsFrozen (family n c) := by
  have hm (x : ℕ) : x % 4 < 4 := Nat.mod_lt _ (by norm_num)
  refine isFrozen_of (fun z x y ↦ ?_) (fun z x y ↦ ?_) (fun x y ↦ ?_) (fun x y ↦ ?_)
    (fun x y ↦ ?_) (fun x y ↦ ?_)
  · have key : ∀ (c z : Bool) (y : ZMod 4), ∀ j < 4,
        pieceA c z j y = 0 ∨ pieceA c z j (y + 1) = 0 := by decide
    simp only [family]
    split_ifs
    exacts [key _ _ _ _ (hm x), .inl rfl]
  · have key : ∀ (c z : Bool) (y : ZMod 4), ∀ j < 3,
        pieceB c z j y = 0 ∨ pieceB c z (j + 1) y = 0 := by decide
    have key' : ∀ (c c' z : Bool) (y : ZMod 4), pieceB c z 3 y = 0 ∨ pieceB c' z 0 y = 0 := by
      decide
    simp only [family]
    split_ifs
    · rcases columns x with ⟨j, hj, h1, h2, h3⟩ | ⟨h1, h2⟩
      · rw [h1, h2, h3]; exact key _ _ _ _ hj
      · rw [h1, h2]; exact key' _ _ _ _
    all_goals simp
  · have key : ∀ (c : Bool) (y : ZMod 4), ∀ j < 3,
        pieceH c j y = 0 ∨ pieceH c (j + 1) y = 0 := by decide
    have key' : ∀ (c : Bool) (y : ZMod 4), pieceH c 3 y = 0 := by decide
    simp only [family]
    split_ifs
    · rcases columns x with ⟨j, hj, h1, h2, h3⟩ | ⟨h1, h2⟩
      · rw [h1, h2, h3]; exact key _ _ _ hj
      · rw [h1]; exact .inl (key' _ _)
    all_goals simp
  · have key : ∀ (c : Bool) (y : ZMod 4), ∀ j < 4,
        pieceA c false j y = 0 ∨ pieceA c true j y = 0 := by decide
    simp only [family]
    split_ifs
    exacts [key _ _ _ (hm x), .inl rfl]
  · have key : ∀ (c : Bool) (y : ZMod 4), ∀ j < 4,
        pieceH c j y = 0 ∨ pieceH c j (y + 1) = 0 := by decide
    simp only [family]
    split_ifs
    exacts [key _ _ _ (hm x), .inl rfl]
  · have key : ∀ (c : Bool) (y : ZMod 4), ∀ j < 4,
        pieceB c false j y = 0 ∨ pieceB c true j y = 0 := by decide
    simp only [family]
    split_ifs
    exacts [key _ _ _ (hm x), .inl rfl]

/-! ### The labels -/

/-- The sign and the crossings in the column `j` of the piece `c`. -/
def pieceCrossing (c : Bool) (j : ℕ) (y : ZMod 4) : ℤ :=
  sgn j y * ((pieceB c false j y : ℤ) - pieceB c true j y)

theorem sgn_four_mul_add (i j : ℕ) (y : ZMod 4) : sgn (4 * i + j) y = sgn j y := by
  rw [sgn, sgn, pow_add, pow_mul]
  norm_num

theorem crossing_family {i j : ℕ} (hi : i < n) (hj : j < 4) (y : ZMod 4) :
    crossing (family n c) (4 * i + j) y = pieceCrossing (c i) j y := by
  have h1 : 4 * i + j < 4 * n := by omega
  have h2 : (4 * i + j) / 4 = i := by omega
  have h3 : (4 * i + j) % 4 = j := by omega
  simp only [crossing, family, h1, h2, h3, ite_true, sgn_four_mul_add, pieceCrossing]

/-- Every piece has three winding loops. -/
theorem chirality_family {i : ℕ} (hi : i ≤ n) (y : ZMod 4) :
    chirality (family n c) (4 * i) y = -3 * i := by
  have key : ∀ (c : Bool) (y : ZMod 4), pieceCrossing c 0 y + pieceCrossing c 1 y +
      pieceCrossing c 2 y + pieceCrossing c 3 y = -3 := by decide
  induction i with
  | zero => simp [chirality]
  | succ i ih =>
    have h := ih (by omega)
    have e (j : ℕ) (hj : j < 4) := crossing_family n c (show i < n by omega) hj y
    rw [chirality] at h ⊢
    rw [show 4 * (i + 1) = 4 * i + 0 + 1 + 1 + 1 + 1 by ring, sum_range_succ, sum_range_succ,
      sum_range_succ, sum_range_succ, h]
    have e0 := e 0 (by norm_num)
    have e1 := e 1 (by norm_num)
    have e2 := e 2 (by norm_num)
    have e3 := e 3 (by norm_num)
    rw [add_zero] at e0
    rw [e0, e1, show 4 * i + 1 + 1 = 4 * i + 2 from rfl, e2,
      show 4 * i + 2 + 1 = 4 * i + 3 from rfl, e3]
    push_cast
    linear_combination key (c i) y

/-- The chirality in the column `j` of the piece `c`, relative to the beginning of the piece. -/
def pieceChirality (c : Bool) (j : ℕ) (y : ZMod 4) : ℤ := ∑ k ∈ range j, pieceCrossing c k y

theorem chirality_family_add {i j : ℕ} (hi : i < n) (hj : j < 4) (y : ZMod 4) :
    chirality (family n c) (4 * i + j) y = -3 * i + pieceChirality (c i) j y := by
  rw [← chirality_family n c hi.le y, chirality, chirality, sum_range_add, pieceChirality]
  congr 1
  refine sum_congr rfl fun k hk ↦ crossing_family n c hi ?_ y
  have := mem_range.1 hk
  omega

/-- The charges in one column of a piece. -/
theorem sum_column {i j : ℕ} (hi : i < n) (hj : j < 4) (φ : ℤ) :
    ∑ y, sgn (4 * i + j) y * (family n c).h (4 * i + j) y *
      (if chirality (family n c) (4 * i + j) y = φ then 1 else 0) =
    ∑ y, sgn j y * pieceH (c i) j y *
      if -3 * (i : ℤ) + pieceChirality (c i) j y = φ then 1 else 0 := by
  refine sum_congr rfl fun y _ ↦ ?_
  have h1 : 4 * i + j < 4 * n := by omega
  have h2 : (4 * i + j) / 4 = i := by omega
  have h3 : (4 * i + j) % 4 = j := by omega
  rw [chirality_family_add n c hi hj, sgn_four_mul_add]
  simp only [family, h1, h2, h3, ite_true]

/-- Every piece has the charge `-1` at its first chirality and `+1` at the next one. -/
theorem subcharge_family (φ : ℤ) : subcharge (4 * n) (family n c) φ =
    ∑ i ∈ range n,
      ((if -3 * (i : ℤ) - 1 = φ then 1 else 0) - if -3 * (i : ℤ) = φ then 1 else 0) := by
  -- a column in which all charges have the same chirality
  have col (c : Bool) (j : ℕ) (ψ q : ℤ) (F : ℤ → ℤ)
      (h1 : ∀ y : ZMod 4, pieceH c j y = 0 ∨ pieceChirality c j y = ψ)
      (h2 : ∑ y : ZMod 4, sgn j y * pieceH c j y = q) :
      ∑ y, sgn j y * pieceH c j y * F (pieceChirality c j y) = q * F ψ := by
    rw [← h2, sum_mul]
    refine sum_congr rfl fun y _ ↦ ?_
    rcases h1 y with h | h <;> simp [h]
  have k0 : ∀ (c : Bool) (y : ZMod 4), pieceH c 0 y = 0 ∨ pieceChirality c 0 y = 0 := by decide
  have k1 : ∀ (c : Bool) (y : ZMod 4), pieceH c 1 y = 0 ∨ pieceChirality c 1 y = -1 := by decide
  have k2 : ∀ (c : Bool) (y : ZMod 4), pieceH c 2 y = 0 ∨ pieceChirality c 2 y = 0 := by decide
  have k3 : ∀ (c : Bool) (y : ZMod 4), pieceH c 3 y = 0 ∨ pieceChirality c 3 y = 0 := by decide
  have q0 : ∀ c : Bool, ∑ y : ZMod 4, sgn 0 y * pieceH c 0 y = -1 := by decide
  have q1 : ∀ c : Bool, ∑ y : ZMod 4, sgn 1 y * pieceH c 1 y = 1 := by decide
  have q2 : ∀ c : Bool, ∑ y : ZMod 4, sgn 2 y * pieceH c 2 y = 0 := by decide
  have q3 : ∀ c : Bool, ∑ y : ZMod 4, sgn 3 y * pieceH c 3 y = 0 := by decide
  suffices H : ∀ k ≤ n, ∑ x ∈ range (4 * k), ∑ y, sgn x y * (family n c).h x y *
      (if chirality (family n c) x y = φ then 1 else 0) = ∑ i ∈ range k,
        ((if -3 * (i : ℤ) - 1 = φ then 1 else 0) - if -3 * (i : ℤ) = φ then 1 else 0) from
    H n le_rfl
  intro k
  induction k with
  | zero => simp
  | succ i ih =>
    intro hi
    have hi' : i < n := by omega
    let F : ℤ → ℤ := fun ψ ↦ if -3 * (i : ℤ) + ψ = φ then 1 else 0
    rw [sum_range_succ (n := i), ← ih (by omega), show 4 * (i + 1) = 4 * i + 4 by ring,
      sum_range_add, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ,
      sum_range_zero, sum_column n c hi' (by norm_num), sum_column n c hi' (by norm_num),
      sum_column n c hi' (by norm_num), sum_column n c hi' (by norm_num)]
    have e0 := col (c i) 0 0 (-1) F (k0 _) (q0 _)
    have e1 := col (c i) 1 (-1) 1 F (k1 _) (q1 _)
    have e2 := col (c i) 2 0 0 F (k2 _) (q2 _)
    have e3 := col (c i) 3 0 0 F (k3 _) (q3 _)
    simp only [F, add_zero, ← sub_eq_add_neg] at e0 e1 e2 e3
    rw [e0, e1, e2, e3]
    ring

/-- **The chiral subcharges do not determine the fragments.** On the cylinder of circumference 4 and
length `4 n` there are `2^n` frozen states with the same flux and the same subcharges, and no two of
them are connected by flips. -/
theorem exists_frozen_family (n : ℕ) : ∃ s : (Fin n → Bool) → State (4 * n) 4,
    (∀ c, IsFrozen (s c).val) ∧
    (∀ c c', flux (4 * n) (s c).val = flux (4 * n) (s c').val ∧
      subcharge (4 * n) (s c).val = subcharge (4 * n) (s c').val) ∧
    ∀ c c', c ≠ c' → ¬ Connected (4 * n) (s c) (s c') := by
  let e : (Fin n → Bool) → ℕ → Bool := fun c i ↦ if h : i < n then c ⟨i, h⟩ else false
  refine ⟨fun c ↦ ⟨family n (e c), isState_family n _⟩, fun c ↦ isFrozen_family n _,
    fun c c' ↦ ⟨?_, ?_⟩, fun c c' hc h ↦ hc ?_⟩
  · ext y
    rw [flux, flux, chirality_family n _ le_rfl, chirality_family n _ le_rfl]
  · ext φ
    rw [subcharge_family, subcharge_family]
  · have h1 := congrArg Subtype.val (h.eq_of_isFrozen.1 (isFrozen_family n _))
    ext i
    have key : ∀ c c' : Bool, pieceH c 0 1 = pieceH c' 0 1 → c = c' := by decide
    have h2 : (family n (e c)).h (4 * i) 1 = (family n (e c')).h (4 * i) 1 := by
      change family n (e c) = family n (e c') at h1
      rw [h1]
    have h3 : 4 * (i : ℕ) < 4 * n := by omega
    have h4 : 4 * (i : ℕ) / 4 = i := by omega
    have h5 : 4 * (i : ℕ) % 4 = 0 := by omega
    simp only [family, h3, h4, h5, ite_true] at h2
    have h6 := key _ _ h2
    simpa [e] using h6

end LGT.BilayerDimer
