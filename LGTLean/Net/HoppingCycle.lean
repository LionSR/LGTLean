/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.HoppingWedge

/-!
# Paths and cycles on the full occupation space

The closing edge introduces a parity sign. It cannot be dropped in a
simultaneous calculation, even though it makes no difference to the generated
algebra within one sector (compare arXiv:2610.07173v1, main.tex line 154).
Move to QICLean with HoppingGraph.
-/

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

open Matrix

namespace ManyBody.Hopping

open LGT (oddSign_true)

variable {V : Type*} [Fintype V] [DecidableEq V]

variable {G : SimpleGraph V} {i j k : V} {A B C D : Matrix V V ℝ}
  {X Y Z W : Matrix (Finset V) (Finset V) ℝ}

/-- Select the first matrix on odd weights and the second on even weights. -/
def byWeight (X Y : Matrix (Finset V) (Finset V) ℝ) : Matrix (Finset V) (Finset V) ℝ :=
  fun S T ↦ if Even S.card then Y S T else X S T

omit [Fintype V] [DecidableEq V] in
@[simp] theorem byWeight_self (X : Matrix (Finset V) (Finset V) ℝ) : byWeight X X = X := by
  ext
  simp [byWeight]

private theorem byWeight_mul (hX : X ∈ numberLie V) (hY : Y ∈ numberLie V)
    (Z W : Matrix (Finset V) (Finset V) ℝ) :
    byWeight X Y * byWeight Z W = byWeight (X * Z) (Y * W) := by
  ext S T
  simp only [byWeight, Matrix.mul_apply]
  by_cases h : Even S.card <;> simp only [h, ↓reduceIte]
  all_goals
    refine Finset.sum_congr rfl fun U _ ↦ ?_
    by_cases e : S.card = U.card
    · simp [← e, h]
    · simp [hX.2 S U e, hY.2 S U e]

theorem byWeight_lie (hX : X ∈ numberLie V) (hY : Y ∈ numberLie V)
    (hZ : Z ∈ numberLie V) (hW : W ∈ numberLie V) :
    ⁅byWeight X Y, byWeight Z W⁆ = byWeight ⁅X, Z⁆ ⁅Y, W⁆ := by
  simp only [LieRing.of_associative_ring_bracket, byWeight_mul hX hY, byWeight_mul hZ hW]
  ext S T
  simp only [byWeight, Matrix.sub_apply]
  split <;> rfl

theorem skew_lie (ha : Aᵀ = -A) (hb : Bᵀ = -B) : ⁅A, B⁆ᵀ = -⁅A, B⁆ := by
  rw [LieRing.of_associative_ring_bracket, Matrix.transpose_sub, Matrix.transpose_mul,
    Matrix.transpose_mul, ha, hb, neg_mul_neg, neg_mul_neg, neg_sub]

namespace Layout

variable (p : Layout G)

/-- The two simultaneous exterior actions, separated by weight parity. -/
def parity (A B : Matrix V V ℝ) := byWeight (p.wedge A) (p.wedge B)

theorem parity_lie (ha : Aᵀ = -A) (hb : Bᵀ = -B) (hc : Cᵀ = -C) (hd : Dᵀ = -D) :
    ⁅p.parity A B, p.parity C D⁆ = p.parity ⁅A, C⁆ ⁅B, D⁆ := by
  unfold parity
  rw [byWeight_lie (le_number G (p.wedge_mem ha)) (le_number G (p.wedge_mem hb))
    (le_number G (p.wedge_mem hc)) (le_number G (p.wedge_mem hd)), p.wedge_lie ha hc,
    p.wedge_lie hb hd]

omit [Fintype V] in
private theorem move_end (h : ∀ x, x ≠ i → x ≠ j → p.between i j x = true)
    (S T : Finset V) : move i j (fun _ ↦ false) S T =
      if Even S.card then -move i j (p.between i j) S T else move i j (p.between i j) S T := by
  unfold move
  by_cases he : i ∈ S ∧ j ∉ S ∧ T = insert j (S.erase i)
  · have e : phase (p.between i j) (S.erase i) = (-1 : ℝ) ^ (S.erase i).card := by
      rw [← Finset.prod_const]
      refine Finset.prod_congr rfl fun x hx ↦ ?_
      rw [h x (by grind) (by grind), oddSign_true]
    rw [ite_eq_left he, ite_eq_left he, e, neg_one_pow_eq_ite]
    have t : Even S.card ↔ ¬Even (S.erase i).card := by
      rw [← Nat.even_add_one, Finset.card_erase_add_one he.1]
    by_cases hs : Even (S.erase i).card <;> simp [t, hs, phase]
  · simp [he]

/-- On the closing edge the two orientations of the Jordan–Wigner
boundary sign are both computed in the occupation basis. -/
theorem closing (h : G.Adj i j) (he : p.pos i + 1 < p.pos j) :
    pairRot i j = byWeight (p.rot i j) (-p.rot i j) := by
  have t := (p.edge h (by lia)).resolve_left (by lia)
  have e : ∀ x, x ≠ i → x ≠ j → p.between i j x = true := by
    intro x hxi hxj
    obtain ⟨a, b⟩ := t x hxi hxj
    simp [between, a, b]
  rw [← dressed_zero h.ne]
  ext S T
  simp only [byWeight, rot, dressed, Matrix.sub_apply, Matrix.neg_apply, p.move_end e,
    p.move_end (i := j) (j := i) (fun x hxj hxi ↦ by rw [p.between_swap]; exact e x hxi hxj)]
  rw [p.between_swap i j]
  split <;> ring

private theorem anti_move (hij : i ≠ j) (hjk : j ≠ k)
    (h : byWeight (p.rot i j) (-p.rot i j) ∈ algebra G) :
    byWeight (p.rot i k) (-p.rot i k) ∈ algebra G := by
  have e := le_number G (p.rot_mem i j)
  have d := le_number G (p.rot_mem j k)
  have m := p.rot_mem j k
  rw [← byWeight_self (p.rot j k)] at m
  have t := (algebra G).lie_mem h m
  rwa [byWeight_lie e ((numberLie V).neg_mem e) d d, neg_lie, p.rot_chain hij hjk] at t

private theorem anti_swap (h : byWeight (p.rot i j) (-p.rot i j) ∈ algebra G) :
    byWeight (p.rot j i) (-p.rot j i) ∈ algebra G := by
  have e : byWeight (p.rot j i) (-p.rot j i) = -byWeight (p.rot i j) (-p.rot i j) := by
    rw [p.rot_swap i j]
    ext S T
    simp only [byWeight, Matrix.neg_apply]
    split <;> rfl
  rw [e]
  exact (algebra G).neg_mem h

private theorem anti_rot (hc : p.Closed) (i j : V) :
    byWeight (p.rot i j) (-p.rot i j) ∈ algebra G := by
  obtain ⟨a, b, hab, e⟩ := hc
  have t : byWeight (p.rot a b) (-p.rot a b) ∈ algebra G := by
    rw [← p.closing hab e]
    exact edge_mem hab
  have row (x : V) : byWeight (p.rot a x) (-p.rot a x) ∈ algebra G := by
    by_cases h : b = x
    · rwa [← h]
    exact p.anti_move hab.ne h t
  by_cases hi : i = a
  · rw [hi]; exact row j
  by_cases hj : a = j
  · rw [← hj]; exact p.anti_swap (row i)
  exact p.anti_move hi hj (p.anti_swap (row i))

theorem parity_mem (hc : p.Closed) (ha : Aᵀ = -A) (hb : Bᵀ = -B) :
    p.parity A B ∈ algebra G := by
  have aux (i j : V) : p.parity (site i j) 0 ∈ algebra G := by
    have e : p.parity (site i j) 0 =
        (2⁻¹ : ℝ) • (p.rot i j + byWeight (p.rot i j) (-p.rot i j)) := by
      ext S T
      simp only [parity, byWeight, wedge_site, map_zero, Matrix.zero_apply, Matrix.smul_apply,
        Matrix.add_apply, Matrix.neg_apply, smul_eq_mul]
      split <;> ring
    rw [e]
    exact (algebra G).smul_mem _ ((algebra G).add_mem (p.rot_mem i j) (p.anti_rot hc i j))
  have oddPart (C : Matrix V V ℝ) (h : Cᵀ = -C) : p.parity C 0 ∈ algebra G := by
    have e : p.parity C 0 = ∑ i, ∑ j, (2⁻¹ * C i j) • p.parity (site i j) 0 := by
      conv => lhs; rw [← sum_site h]
      ext S T
      simp only [parity, byWeight, map_sum, map_smul, map_zero, Matrix.sum_apply,
        Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply]
      split <;> simp [*]
    rw [e]
    exact Submodule.sum_mem (algebra G).toSubmodule fun i _ ↦ Submodule.sum_mem _ fun j _ ↦
      (algebra G).smul_mem _ (aux i j)
  have e : p.parity A B = p.parity A 0 + (p.wedge B - p.parity B 0) := by
    ext S T
    simp only [parity, byWeight, map_zero, Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply]
    split <;> ring
  rw [e]
  exact (algebra G).add_mem (oddPart A ha) ((algebra G).sub_mem (p.wedge_mem hb) (oddPart B hb))

private theorem parity_edge_lt (h : G.Adj i j) (e : p.pos i < p.pos j) :
    ∃ A B : Matrix V V ℝ, Aᵀ = -A ∧ Bᵀ = -B ∧ (¬p.Closed → A = B) ∧
      pairRot i j = p.parity A B := by
  by_cases t : p.pos j = p.pos i + 1
  · exact ⟨_, _, site_skew i j, site_skew i j, fun _ ↦ rfl,
      by rw [parity, p.wedge_site, byWeight_self, p.rot_adj t]⟩
  have he : p.pos i + 1 < p.pos j := by lia
  refine ⟨site i j, -site i j, site_skew i j, by rw [Matrix.transpose_neg, site_skew],
    fun h' ↦ (h' ⟨i, j, h, he⟩).elim, ?_⟩
  rw [parity, map_neg, wedge_site, p.closing h he]

private theorem parity_smul (A B : Matrix V V ℝ) (r : ℝ) :
    r • p.parity A B = p.parity (r • A) (r • B) := by
  ext S T
  simp only [parity, map_smul, byWeight, Matrix.smul_apply]
  split <;> rfl

theorem upper (h : X ∈ algebra G) :
    ∃ A B : Matrix V V ℝ, Aᵀ = -A ∧ Bᵀ = -B ∧ (¬p.Closed → A = B) ∧ X = p.parity A B := by
  induction h using LieSubalgebra.lieSpan_induction with
  | mem x hx =>
    obtain ⟨i, j, hij, rfl⟩ := hx
    rcases lt_or_gt_of_ne (mt (@p.inj i j) hij.ne) with t | t
    · exact p.parity_edge_lt hij t
    obtain ⟨A, B, ha, hb, e, f⟩ := p.parity_edge_lt hij.symm t
    refine ⟨-A, -B, by rw [Matrix.transpose_neg, ha], by rw [Matrix.transpose_neg, hb],
      fun h ↦ congrArg Neg.neg (e h), ?_⟩
    rw [pairRot_swap j i, f]
    simpa using p.parity_smul A B (-1)
  | zero => exact ⟨0, 0, by simp, by simp, fun _ ↦ rfl, by simp [parity]⟩
  | smul r x _ hx =>
    obtain ⟨A, B, ha, hb, e, rfl⟩ := hx
    exact ⟨r • A, r • B, by rw [Matrix.transpose_smul, ha, smul_neg],
      by rw [Matrix.transpose_smul, hb, smul_neg], fun h ↦ by rw [e h], p.parity_smul A B r⟩
  | add x y _ _ hx hy =>
    obtain ⟨A, B, ha, hb, e, rfl⟩ := hx
    obtain ⟨C, D, hc, hd, f, rfl⟩ := hy
    refine ⟨A + C, B + D, by rw [Matrix.transpose_add, ha, hc, neg_add],
      by rw [Matrix.transpose_add, hb, hd, neg_add], fun h ↦ by rw [e h, f h], ?_⟩
    ext S T
    simp only [parity, map_add, byWeight, Matrix.add_apply]
    split <;> rfl
  | lie x y _ _ hx hy =>
    obtain ⟨A, B, ha, hb, e, rfl⟩ := hx
    obtain ⟨C, D, hc, hd, f, rfl⟩ := hy
    exact ⟨⁅A, C⁆, ⁅B, D⁆, skew_lie ha hc, skew_lie hb hd, fun h ↦ by rw [e h, f h],
      p.parity_lie ha hb hc hd⟩

/-- On a path the same site rotation acts on every exterior power. -/
theorem path (h : ¬p.Closed) :
    X ∈ algebra G ↔ ∃ A : Matrix V V ℝ, Aᵀ = -A ∧ X = p.wedge A := by
  constructor
  · intro hx
    obtain ⟨A, B, ha, hb, e, he⟩ := p.upper hx
    exact ⟨A, ha, by rwa [parity, ← e h, byWeight_self] at he⟩
  · rintro ⟨A, ha, rfl⟩
    exact p.wedge_mem ha

/-- On a cycle arbitrary site rotations can be chosen independently
on the odd and the even exterior powers. -/
theorem cycle (h : p.Closed) :
    X ∈ algebra G ↔ ∃ A B : Matrix V V ℝ, Aᵀ = -A ∧ Bᵀ = -B ∧ X = p.parity A B := by
  constructor
  · intro hx
    obtain ⟨A, B, ha, hb, _, he⟩ := p.upper hx
    exact ⟨A, B, ha, hb, he⟩
  · rintro ⟨A, B, ha, hb, rfl⟩
    exact p.parity_mem h ha hb

omit [Fintype V] [DecidableEq V] in
private theorem skew_diag (ha : Aᵀ = -A) (i : V) : A i i = 0 := by
  have e : A i i = -A i i := congrFun (congrFun ha i) i
  linarith

/-- The first weight is faithful. -/
theorem wedge_injective (ha : Aᵀ = -A) (hb : Bᵀ = -B) (h : p.wedge A = p.wedge B) :
    A = B := by
  ext i j
  by_cases hij : i = j
  · subst j
    rw [skew_diag ha, skew_diag hb]
  have e := congrFun (congrFun h (insert i (∅ : Finset V))) (insert j ∅)
  rw [p.wedge_entry A hij (by simp) (by simp), p.wedge_entry B hij (by simp) (by simp)] at e
  simpa [phase] using e

/-- Each nontrivial weight detects the site matrix. Any desired coefficient
can be read by fixing k-1 spectators outside its two endpoints. -/
theorem wedge_sector_injective {k : ℕ} (hk : 0 < k) (hn : k < Fintype.card V)
    (ha : Aᵀ = -A) (hb : Bᵀ = -B)
    (h : ∀ S T : Finset V, S.card = k → T.card = k → p.wedge A S T = p.wedge B S T) :
    A = B := by
  ext i j
  by_cases hij : i = j
  · subst j
    rw [skew_diag ha, skew_diag hb]
  have hs : k - 1 ≤ (({i, j} : Finset V)ᶜ).card := by
    rw [Finset.card_compl, Finset.card_pair hij]
    lia
  obtain ⟨S, hS, hcard⟩ := Finset.exists_subset_card_eq hs
  have hi : i ∉ S := fun hi ↦ by simpa using hS hi
  have hj : j ∉ S := fun hj ↦ by simpa using hS hj
  have e := h (insert i S) (insert j S)
    (by rw [Finset.card_insert_of_notMem hi, hcard]; lia)
    (by rw [Finset.card_insert_of_notMem hj, hcard]; lia)
  rw [p.wedge_entry A hij hi hj, p.wedge_entry B hij hi hj] at e
  exact mul_right_cancel₀ (fun h ↦ by simpa [h] using phase_sq (p.between i j) S) e

/-- The first two weights detect both factors. -/
theorem parity_injective (hn : 3 ≤ Fintype.card V) (ha : Aᵀ = -A) (hb : Bᵀ = -B)
    (hc : Cᵀ = -C) (hd : Dᵀ = -D) (h : p.parity A B = p.parity C D) :
    A = C ∧ B = D := by
  constructor
  · apply p.wedge_sector_injective (k := 1) (by decide) (by lia) ha hc
    intro S T hs _
    simpa [parity, byWeight, hs] using congrFun (congrFun h S) T
  apply p.wedge_sector_injective (k := 2) (by decide) hn hb hd
  intro S T hs _
  simpa [parity, byWeight, hs] using congrFun (congrFun h S) T

end Layout
end ManyBody.Hopping
