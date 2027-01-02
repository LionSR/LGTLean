/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CompactEnergyDensity
import LGTLean.Examples.LabelEnergy

/-!
# The largest eigenvalue for labels on large tori

For any finite set of values of links and vertices (`LGT.SquareValues`) let `l_L` be the largest
eigenvalue of the operator with the rates `a` and `J` and the weights `b` and `h` of the satisfied
conditions on the torus `(ℤ/L)^d`.

`LGT.Hypercubic.mul_top_le`: **if `k L ≤ M`, then `k^d (l_L - C_L) ≤ l_M`**, where `C_L` is the sum
of the weights of the plaquettes and links that cross the boundary of the cube `[0, L)^d`
(`LGT.Hypercubic.boundaryWeight`). The bound does not depend on the number of the values.

*Proof.* Put `k^d` copies of the eigenvector next to each other.
-/

open Finset Function Filter Topology

noncomputable section

namespace LGT.Hypercubic

open GroupElement CompactGroup

variable {d : ℕ}

/-- The point of `ℤ^d` in the cube `[0, L)^d` above a vertex of the torus. -/
def liftPoint {L : ℕ} (v : Fin d → ZMod L) : Fin d → ℤ := fun i ↦ ((v i).val : ℤ)

/-- The variables of the copy `t` of a small torus in a large one. -/
def tileVar {k L : ℕ} (M : ℕ) [NeZero M]
    (x : (Fin d → Fin k) × (Link L d ⊕ (Fin d → ZMod L))) : Link M d ⊕ (Fin d → ZMod M) :=
  x.2.elim (fun e ↦ .inl (tileLink M (x.1, e))) fun v ↦
    .inr (wrapPoint M (liftPoint v + offset L x.1))

theorem tileVar_injective (hd : 2 ≤ d) {k L M : ℕ} [NeZero L] [NeZero M] (hk : k * L ≤ M) :
    Injective (tileVar (d := d) (k := k) (L := L) M) := by
  have H := tileLink_injective (d := d) hk
  rintro ⟨t, e | v⟩ ⟨t', e' | v'⟩ h
  · have h1 := H (Sum.inl_injective h)
    rw [Prod.ext_iff] at h1
    exact Prod.ext h1.1 (congrArg Sum.inl h1.2)
  · exact absurd h Sum.inl_ne_inr
  · exact absurd h Sum.inr_ne_inl
  · have h1 : tileLink M (t, (v, (⟨0, by omega⟩ : Fin d))) = tileLink M (t', (v', ⟨0, by omega⟩)) :=
      Prod.ext (Sum.inr_injective h) rfl
    have h2 := H h1
    rw [Prod.ext_iff] at h2
    exact Prod.ext h2.1 (congrArg Sum.inr (Prod.ext_iff.1 h2.2).1)

theorem tileVar_link {k L M : ℕ} [NeZero L] [NeZero M] (t : Fin d → Fin k) {e : IntLink d}
    (he : e ∈ cubeLinks d L) :
    tileVar (L := L) M (t, .inl (wrapLink L 0 e)) = .inl (wrapLink M (offset L t) e) := by
  change Sum.inl (wrapLink M (offset L t) (liftLink _)) = _
  rw [liftLink_link he]

theorem tileVar_point {k L M : ℕ} [NeZero L] [NeZero M] (t : Fin d → Fin k) {x : Fin d → ℤ}
    (hx : ∀ i, 0 ≤ x i ∧ x i < L) :
    tileVar (L := L) M (t, .inr (wrapPoint L x)) = .inr (wrapPoint M (x + offset L t)) := by
  change Sum.inr (wrapPoint M (liftPoint _ + offset L t)) = _
  have h1 : liftPoint (wrapPoint L x) = x := funext fun i ↦ by
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (hx i).1
    have h2 : n < L := by have := (hx i).2; omega
    change (((x i : ℤ) : ZMod L).val : ℤ) = x i
    rw [hn, Int.cast_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt h2]
  rw [h1]

/-- The links of a plaquette of `ℤ^d` above those of a torus. -/
def liftSquare (x : Fin d → ℤ) (P : Plane d) : Fin 4 → IntLink d :=
  ![(x, P.val.1), (x + Pi.single P.val.1 1, P.val.2), (x + Pi.single P.val.2 1, P.val.1),
    (x, P.val.2)]

theorem link_eq_wrapLink {N : ℕ} [Fact (1 < N)] (t x : Fin d → ℤ) (P : Plane d) (i : Fin 4) :
    (squares N d).link (wrapPoint N (x + t), P) i = wrapLink N t (liftSquare x P i) := by
  have h1 : ∀ μ : Fin d, wrapPoint N (x + Pi.single μ 1 + t) = wrapPoint N (x + t) + unit N μ :=
    fun μ ↦ by rw [add_right_comm, wrapPoint_add_single]; rfl
  fin_cases i
  · rfl
  · exact Prod.ext (h1 _).symm rfl
  · exact Prod.ext (h1 _).symm rfl
  · rfl

theorem liftSquare_mem {L : ℕ} {x : Fin d → ℤ} {P : Plane d} (h : (x, P) ∈ cubePlaquettes d L)
    (i : Fin 4) : liftSquare x P i ∈ cubeLinks d L := by
  have h0 := mem_latticeBox.1 (mem_product.1 h).1
  have h1 : ∀ μ : Fin d, x + Pi.single μ 1 ∈ latticeBox d 0 L := fun μ ↦
    mem_latticeBox.2 fun j ↦ by
      have h2 := add_single_bounds x μ j
      have h3 := h0 j
      constructor <;> linarith [h3.1, h3.2]
  have h2 : x ∈ latticeBox d 0 L := mem_latticeBox.2 fun j ↦ ⟨(h0 j).1, by linarith [(h0 j).2]⟩
  fin_cases i
  · exact mem_product.2 ⟨h2, mem_univ _⟩
  · exact mem_product.2 ⟨h1 _, mem_univ _⟩
  · exact mem_product.2 ⟨h1 _, mem_univ _⟩
  · exact mem_product.2 ⟨h2, mem_univ _⟩

variable (d) in
/-- The links that do not cross the boundary of the cube `[0, L)^d`. -/
abbrev InnerLink (L : ℕ) : Type := ↥(latticeBox d 0 (L - 1) ×ˢ (univ : Finset (Fin d)))

variable {X : Type} [SquareValues X]

/-- The weights of the satisfied conditions that do not cross the boundary of the cube. -/
def innerPot (L : ℕ) [Fact (1 < L)] (b h : ℝ) (U : Link L d ⊕ (Fin d → ZMod L) → X) : ℝ :=
  b * CircleLaw.count (fun p : ↥(cubePlaquettes d L) ↦
      (squares L d).Flat (wrapPoint L (p.val.1 + 0), p.val.2)) U +
    h * CircleLaw.count (fun e : InnerLink d L ↦ (squares L d).Aligned (wrapLink L 0 e.val)) U

/-- The sum of the weights of the plaquettes and links across the boundary of the cube. -/
def boundaryWeight (d L : ℕ) (b h : ℝ) : ℝ :=
  (b * Fintype.card (Plane d) + h * d) * ((L : ℝ) ^ d - ((L - 1 : ℕ) : ℝ) ^ d)

theorem count_comp_le {ι ι' Y : Type*} [Fintype ι] [Fintype ι'] {Q : ι → Y → Prop}
    {Q' : ι' → Y → Prop} {g : ι' → ι} (hg : Injective g) {y : Y} (h : ∀ i, Q' i y → Q (g i) y) :
    ∑ i, (open scoped Classical in if Q' i y then (1 : ℝ) else 0) ≤
      ∑ i, open scoped Classical in if Q i y then (1 : ℝ) else 0 := by
  classical
  refine (sum_le_sum fun i _ ↦ ?_).trans (sum_comp_le_sum hg
    (g := fun i ↦ if Q i y then (1 : ℝ) else 0) fun i ↦ by split_ifs <;> norm_num)
  by_cases h1 : Q' i y
  · rw [ite_eq_left h1, ite_eq_left (h i h1)]
  · rw [ite_eq_right h1]; split_ifs <;> norm_num

/-- A plaquette in the copy `t`. -/
theorem flat_tile {k L M : ℕ} [Fact (1 < L)] [NeZero L] [Fact (1 < M)] [NeZero M]
    (t : Fin d → Fin k) (p : ↥(cubePlaquettes d L)) (U : Link M d ⊕ (Fin d → ZMod M) → X) :
    (squares L d).Flat (wrapPoint L (p.val.1 + 0), p.val.2) (fun e ↦ U (tileVar M (t, e))) ↔
      (squares M d).Flat (wrapPoint M (p.val.1 + offset L t), p.val.2) U := by
  unfold Squares.Flat
  simp only [link_eq_wrapLink, tileVar_link t (liftSquare_mem p.property _)]

/-- A link in the copy `t`. -/
theorem aligned_tile {k L M : ℕ} [Fact (1 < L)] [NeZero L] [Fact (1 < M)] [NeZero M]
    (t : Fin d → Fin k) (e : InnerLink d L) (U : Link M d ⊕ (Fin d → ZMod M) → X) :
    (squares L d).Aligned (wrapLink L 0 e.val) (fun e ↦ U (tileVar M (t, e))) ↔
      (squares M d).Aligned (wrapLink M (offset L t) e.val) U := by
  have h0 := mem_latticeBox.1 (mem_product.1 e.property).1
  have h1 : ∀ i, 0 ≤ e.val.1 i ∧ e.val.1 i < L := fun i ↦ ⟨(h0 i).1, by linarith [(h0 i).2]⟩
  have h2 : ∀ i, 0 ≤ (e.val.1 + Pi.single e.val.2 1 : Fin d → ℤ) i ∧
      (e.val.1 + Pi.single e.val.2 1 : Fin d → ℤ) i < L := fun i ↦ by
    have h3 := add_single_bounds e.val.1 e.val.2 i
    have h4 := h0 i
    constructor <;> linarith [h4.1, h4.2]
  have hsrc : ∀ (N : ℕ) [Fact (1 < N)] (s : Fin d → ℤ), (squares N d).src (wrapLink N s e.val) =
      wrapPoint N (e.val.1 + s) := fun N _ s ↦ rfl
  have hdst : ∀ (N : ℕ) [Fact (1 < N)] (s : Fin d → ℤ), (squares N d).dst (wrapLink N s e.val) =
      wrapPoint N (e.val.1 + Pi.single e.val.2 1 + s) := fun N _ s ↦ by
    rw [add_right_comm, wrapPoint_add_single]; rfl
  have h5 : e.val ∈ cubeLinks d L := mem_product.2 ⟨mem_latticeBox.2 h1, mem_univ _⟩
  unfold Squares.Aligned
  rw [hsrc, hsrc, hdst, hdst, add_zero, add_zero]
  simp only [tileVar_link t h5, tileVar_point t h1, tileVar_point t h2]

/-- **The copies of the small torus** have no more satisfied conditions than the large one. -/
theorem sum_innerPot_le {k L M : ℕ} [Fact (1 < L)] [NeZero L] [Fact (1 < M)] [NeZero M]
    (hk0 : 0 < k) (hk : k * L ≤ M) {b h : ℝ} (hb : 0 ≤ b) (hh : 0 ≤ h)
    (U : Link M d ⊕ (Fin d → ZMod M) → X) :
    ∑ t : Fin d → Fin k, innerPot L b h (fun e ↦ U (tileVar M (t, e))) ≤ labelPot M d b h U := by
  classical
  have hL : L ≤ M := (Nat.le_mul_of_pos_left L hk0).trans hk
  have hp : Injective fun x : (Fin d → Fin k) × ↥(cubePlaquettes d L) ↦
      ((wrapPoint M (x.2.val.1 + offset L x.1), x.2.val.2) : Square M d) := fun x y h ↦ by
    have h1 : (embeds_cube (le_refl M) 0).index (blockTerm hk (x.1, .inl (.inl x.2))) =
        (embeds_cube (le_refl M) 0).index (blockTerm hk (y.1, .inl (.inl y.2))) := by
      rw [index_blockTerm hk hL le_rfl, index_blockTerm hk hL le_rfl]
      exact congrArg (fun z ↦ Sum.inl (Sum.inl z)) h
    have h2 := blockTerm_injective hk ((embeds_cube (le_refl M) 0).index.injective h1)
    simp only [Prod.mk.injEq, Sum.inl.injEq] at h2
    exact Prod.ext h2.1 h2.2
  have he : Injective fun x : (Fin d → Fin k) × InnerLink d L ↦
      wrapLink M (offset L x.1) x.2.val := fun x y h ↦ by
    have hm : ∀ e : InnerLink d L, e.val ∈ cubeLinks d L := fun e ↦ by
      have h0 := mem_latticeBox.1 (mem_product.1 e.property).1
      exact mem_product.2 ⟨mem_latticeBox.2 fun i ↦ ⟨(h0 i).1, by linarith [(h0 i).2]⟩, mem_univ _⟩
    obtain ⟨h1, h2⟩ := link_offset_inj hk (hm x.2) (hm y.2) h
    exact Prod.ext h1 (Subtype.ext h2)
  have h1 := count_comp_le (Q := fun p ↦ (squares M d).Flat p)
    (Q' := fun (x : (Fin d → Fin k) × ↥(cubePlaquettes d L)) U ↦ (squares L d).Flat
      (wrapPoint L (x.2.val.1 + 0), x.2.val.2) (fun e ↦ U (tileVar M (x.1, e)))) hp (y := U)
      fun x ↦ (flat_tile x.1 x.2 U).1
  have h2 := count_comp_le (Q := fun p ↦ (squares M d).Aligned p)
    (Q' := fun (x : (Fin d → Fin k) × InnerLink d L) U ↦ (squares L d).Aligned
      (wrapLink L 0 x.2.val) (fun e ↦ U (tileVar M (x.1, e)))) he (y := U)
      fun x ↦ (aligned_tile x.1 x.2 U).1
  rw [Fintype.sum_prod_type] at h1 h2
  simp only [innerPot, sum_add_distrib, ← mul_sum, labelPot]
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ hb) (mul_le_mul_of_nonneg_left ?_ hh)
  · exact h1
  · exact h2

/-- The satisfied conditions that are not counted. -/
theorem count_le_comp_add {ι ι' V Z : Type*} [Fintype ι] [Fintype ι'] {Q : ι → (V → Z) → Prop}
    {g : ι' → ι} (hg : Injective g) (y : V → Z) : CircleLaw.count Q y ≤
      CircleLaw.count (fun i ↦ Q (g i)) y + (Fintype.card ι - Fintype.card ι') := by
  classical
  have h1 : ∑ i, (1 - if Q (g i) y then (1 : ℝ) else 0) ≤ ∑ i, (1 - if Q i y then (1 : ℝ) else 0) :=
    sum_comp_le_sum hg (g := fun i ↦ 1 - if Q i y then (1 : ℝ) else 0)
      fun i ↦ by split_ifs <;> norm_num
  rw [sum_sub_distrib, sum_sub_distrib] at h1
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_one] at h1
  have h2 : CircleLaw.count Q y = ∑ i, if Q i y then (1 : ℝ) else 0 := by
    unfold CircleLaw.count; congr!
  have h3 : CircleLaw.count (fun i ↦ Q (g i)) y = ∑ i, if Q (g i) y then (1 : ℝ) else 0 := by
    unfold CircleLaw.count; congr!
  rw [h2, h3]
  linarith

theorem labelPot_le_innerPot {L : ℕ} [Fact (1 < L)] [NeZero L] {b h : ℝ} (hb : 0 ≤ b) (hh : 0 ≤ h)
    (U : Link L d ⊕ (Fin d → ZMod L) → X) :
    labelPot L d b h U ≤ innerPot L b h U + boundaryWeight d L b h := by
  have hp : Injective fun p : ↥(cubePlaquettes d L) ↦
      ((wrapPoint L (p.val.1 + 0), p.val.2) : Square L d) := fun p q h ↦ by
    have h1 := (embeds_cube (d := d) (le_refl L) 0).index.injective
      (a₁ := .inl (.inl p)) (a₂ := .inl (.inl q)) (congrArg (fun z ↦ Sum.inl (Sum.inl z)) h)
    exact Sum.inl_injective (Sum.inl_injective h1)
  have he : Injective fun e : InnerLink d L ↦ wrapLink L 0 e.val := fun e e' h ↦ by
    have hm : ∀ e : InnerLink d L, e.val ∈ cubeLinks d L := fun e ↦ by
      have h0 := mem_latticeBox.1 (mem_product.1 e.property).1
      exact mem_product.2 ⟨mem_latticeBox.2 fun i ↦ ⟨(h0 i).1, by linarith [(h0 i).2]⟩, mem_univ _⟩
    exact Subtype.ext ((embeds_cube (d := d) (le_refl L) 0).link_inj (hm e) (hm e') h)
  have h1 := count_le_comp_add (Q := (squares L d).Flat) hp U
  have h2 := count_le_comp_add (Q := (squares L d).Aligned) he U
  have hbox : (latticeBox d 0 (L - 1)).card = (L - 1) ^ d := by
    rw [card_latticeBox]; congr 1; omega
  have c1 : (Fintype.card ↥(cubePlaquettes d L) : ℝ) =
      ((L - 1 : ℕ) : ℝ) ^ d * Fintype.card (Plane d) := by
    rw [Fintype.card_coe, cubePlaquettes, card_product, hbox, card_univ]; push_cast; rfl
  have c2 : (Fintype.card (InnerLink d L) : ℝ) = ((L - 1 : ℕ) : ℝ) ^ d * d := by
    rw [Fintype.card_coe, card_product, hbox, card_univ, Fintype.card_fin]; push_cast; rfl
  have c3 : (Fintype.card (Square L d) : ℝ) = (L : ℝ) ^ d * Fintype.card (Plane d) := by
    simp only [Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin]; push_cast; rfl
  have c4 : (Fintype.card (Link L d) : ℝ) = (L : ℝ) ^ d * d := by
    simp only [Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin]; push_cast; rfl
  rw [c1, c3] at h1
  rw [c2, c4] at h2
  have h3 := mul_le_mul_of_nonneg_left h1 hb
  have h4 := mul_le_mul_of_nonneg_left h2 hh
  unfold labelPot innerPot boundaryWeight
  linarith

theorem count_mem {ι V Z : Type*} [Fintype ι] (Q : ι → (V → Z) → Prop) (y : V → Z) :
    0 ≤ CircleLaw.count Q y ∧ CircleLaw.count Q y ≤ Fintype.card ι := by
  unfold CircleLaw.count
  refine ⟨sum_nonneg fun i _ ↦ by split_ifs <;> norm_num, ?_⟩
  refine (sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun i _ ↦ by split_ifs <;> norm_num).trans_eq ?_
  simp

/-- **The largest eigenvalue on a large torus** is at least that on `k^d` small ones, up to the
terms across their boundaries. -/
theorem mul_top_le [Fintype X] (hd : 2 ≤ d) {k L M : ℕ} [Fact (1 < L)] [NeZero L] [Fact (1 < M)]
    [NeZero M] (hk0 : 0 < k) (hk : k * L ≤ M) {a b J h : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hJ : 0 < J)
    (hh : 0 ≤ h) {l l' : ℝ} {φ : (Link M d ⊕ (Fin d → ZMod M) → X) → ℝ}
    {φ' : (Link L d ⊕ (Fin d → ZMod L) → X) → ℝ}
    (hφ : VariableRates.IsTop (Squares.rate a J) (labelPot M d b h) l φ)
    (hφ' : VariableRates.IsTop (Squares.rate a J) (labelPot L d b h) l' φ') :
    (k : ℝ) ^ d * (l' - boundaryWeight d L b h) ≤ l := by
  classical
  have hz : ∀ {V E : Type} (u : E ⊕ V), 0 < Squares.rate a J u := fun u ↦ by
    rcases u with e | v
    exacts [ha, hJ]
  obtain ⟨l₀, φ₀, h₀⟩ := VariableRates.exists_isTop (G := X)
    (z := Squares.rate (E := Link L d) (V := Fin d → ZMod L) a J) hz (innerPot L b h)
  have h1 : l' - boundaryWeight d L b h ≤ l₀ := by
    refine h₀.ge_of_le_op (fun x ↦ (hφ'.pos x).le) ⟨fun _ ↦ SquareValues.one, (hφ'.pos _).ne'⟩
      fun x ↦ ?_
    have h2 := hφ'.op_eq x
    rw [VariableRates.op] at h2 ⊢
    have h3 := mul_le_mul_of_nonneg_right (labelPot_le_innerPot hb hh x) (hφ'.pos x).le
    linarith
  have hC : ∀ U : Link M d ⊕ (Fin d → ZMod M) → X, labelPot M d b h U ≤
      ∑ t : Fin d → Fin k, innerPot L b h (fun e ↦ U (tileVar M (t, e))) +
        (b * Fintype.card (Square M d) + h * Fintype.card (Link M d)) := fun U ↦ by
    refine le_add_of_nonneg_of_le (sum_nonneg fun t _ ↦ ?_) ?_
    · exact add_nonneg (mul_nonneg hb (count_mem _ _).1) (mul_nonneg hh (count_mem _ _).1)
    · exact add_le_add (mul_le_mul_of_nonneg_left (count_mem _ _).2 hb)
        (mul_le_mul_of_nonneg_left (count_mem _ _).2 hh)
  have h2 := (hφ.tile h₀ (tileVar_injective (L := L) hd hk) (fun t e ↦ by
    rcases e with e | v <;> rfl) (sum_innerPot_le hk0 hk hb hh) hC).1
  have h3 := sum_comp_le_sum (tileVar_injective (L := L) hd hk)
    (g := Squares.rate (E := Link M d) (V := Fin d → ZMod M) a J) fun u ↦ (hz u).le
  rw [Fintype.sum_prod_type] at h3
  have h4 : ∀ t : Fin d → Fin k, ∑ e, Squares.rate a J (tileVar (L := L) M (t, e)) =
      ∑ e : Link L d ⊕ (Fin d → ZMod L), Squares.rate a J e := fun t ↦
    sum_congr rfl fun e _ ↦ by rcases e with e | v <;> rfl
  rw [sum_congr rfl fun t _ ↦ h4 t, sum_const, card_univ, nsmul_eq_mul] at h3
  have h5 : (Fintype.card (Fin d → Fin k) : ℝ) = (k : ℝ) ^ d := by simp
  rw [h5] at h2 h3
  have h6 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (k : ℝ) ^ d)
  linarith

end LGT.Hypercubic

end
