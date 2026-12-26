/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.Z2Ring.Spectrum
import LGTLean.Net.RankOneLie
import Mathlib.Analysis.Complex.Order

/-!
# The `ℤ₂` gauge theory on a ring in the signs of the links

When Gauss's law of the `ℤ₂` gauge theory with staggered matter on a ring is solved for the
matter, the states are functions of the signs `x_n = ±1` of the links. The hopping term on the
link `n` flips `x_n` if the two neighbouring signs agree, the gauge term is `Σ x_n`, and the mass
term is `Σ x_{n-1} x_n`.

Every Lie algebra that contains the hopping, gauge and mass terms contains the operators of rank
one between the states `|+⋯+⟩` and `|-⋯-⟩` (`LGT.Z2Ring.LinkModel.ket_mem`). Let `d` and `u` be
the parts of the hopping term that raise the gauge term by 2 and change the mass term by `-4` and
`4`, let `c = [d, u]` and `E = [d, [c, …, [c, u]]]` with `N/2 - 1` brackets with `c`. Then `E`
raises the gauge term by `2 N`, so it only maps `|-⋯-⟩` to a multiple of `|+⋯+⟩`. The multiple is
not zero, because of all words in `d` and `u` that occur in `E` only `u (u d)^{N/2-1} d`
contributes: a state with the mass `N` has all signs equal.

This is a step to the statement of arXiv:2606.05719v1, line 548, about the families `A`, `B` and
`C` of variational circuits; the source finds it by computation and has no proof.
-/

attribute [local instance 100] LieRing.ofAssociativeRing

open Module ManyBody.RankOneLie
open scoped ComplexOrder

noncomputable section

namespace LGT.Z2Ring.LinkModel

variable (N : ℕ)

/-- The states: functions of the signs of the links; `true` is the sign `1`. -/
abbrev LinkState : Type := (Fin N → Bool) → ℂ

variable {N}

/-- The sign of a link as a number. -/
def sgn (b : Bool) : ℂ := if b then 1 else -1

/-- The configuration with the sign of the link `n` flipped. -/
def flipAt (n : Fin N) (x : Fin N → Bool) : Fin N → Bool := Function.update x n (!x n)

/-- A diagonal operator. -/
def diag (h : (Fin N → Bool) → ℂ) : End ℂ (LinkState N) where
  toFun f x := h x * f x
  map_add' _ _ := funext fun _ ↦ mul_add _ _ _
  map_smul' _ _ := funext fun _ ↦ mul_left_comm _ _ _

/-- The sum of flips of the links `n` in the configurations selected by `p n`. -/
def flips (p : Fin N → (Fin N → Bool) → Prop) [∀ n x, Decidable (p n x)] :
    End ℂ (LinkState N) where
  toFun f x := ∑ n, if p n x then f (flipAt n x) else 0
  map_add' f g := funext fun x ↦ by
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun n _ ↦ by split_ifs <;> simp
  map_smul' r f := funext fun x ↦ by
    simp only [Pi.smul_apply, Finset.smul_sum, RingHom.id_apply]
    exact Finset.sum_congr rfl fun n _ ↦ by split_ifs <;> simp

variable [NeZero N]

/-- The gauge term of the links in `A`. -/
def gaugeTerm (A : Finset (Fin N)) : End ℂ (LinkState N) := diag fun x ↦ ∑ n ∈ A, sgn (x n)

/-- The mass of a configuration. -/
def massValue (x : Fin N → Bool) : ℂ := ∑ n : Fin N, sgn (x n) * sgn (x (n + 1))

/-- The mass term. -/
def massTerm : End ℂ (LinkState N) := diag massValue

/-- The hopping term of the links in `A`. -/
def hopTerm (A : Finset (Fin N)) : End ℂ (LinkState N) :=
  flips fun n x ↦ n ∈ A ∧ x (n - 1) = x (n + 1)

/-- The part of the hopping term that raises the gauge term and changes the mass term by `-4` for
`b = false` and `4` for `b = true`: the neighbours have the sign `b`. -/
def raise (b : Bool) : End ℂ (LinkState N) :=
  flips fun n x ↦ x n = true ∧ x (n - 1) = b ∧ x (n + 1) = b

omit [NeZero N] in
theorem flipAt_same (n : Fin N) (x : Fin N → Bool) : flipAt n x n = !x n := by
  simp [flipAt]

omit [NeZero N] in
theorem flipAt_ne {n m : Fin N} (h : m ≠ n) (x : Fin N → Bool) : flipAt n x m = x m := by
  simp [flipAt, h]

omit [NeZero N] in
theorem sum_flipAt (n : Fin N) (x : Fin N → Bool) :
    ∑ m, sgn (flipAt n x m) = ∑ m, sgn (x m) - 2 * sgn (x n) := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ n),
    ← Finset.add_sum_erase Finset.univ (fun m ↦ sgn (x m)) (Finset.mem_univ n), flipAt_same,
    Finset.sum_congr rfl fun m hm ↦ by rw [flipAt_ne (Finset.ne_of_mem_erase hm)]]
  cases x n <;> simp [sgn] <;> ring

omit [NeZero N] in
theorem sgn_not (b : Bool) : sgn (!b) = -sgn b := by
  cases b <;> simp [sgn]

theorem massValue_flipAt (h2N : 2 ≤ N) (n : Fin N) (x : Fin N → Bool) :
    massValue (flipAt n x) =
      massValue x - 2 * sgn (x n) * (sgn (x (n - 1)) + sgn (x (n + 1))) := by
  have h1 : n + 1 ≠ n := (val_ne_add_one (by lia) n).symm
  have h2 : n - 1 ≠ n := fun h ↦ h1 (by nth_rw 1 [← h]; exact sub_add_cancel n 1)
  have hv : ∀ y : Fin N → Bool, massValue y = sgn (y n) * sgn (y (n + 1)) +
      (sgn (y (n - 1)) * sgn (y n) +
        ∑ m ∈ (Finset.univ.erase n).erase (n - 1), sgn (y m) * sgn (y (m + 1))) := by
    intro y
    rw [massValue, ← Finset.add_sum_erase _ _ (Finset.mem_univ n), ← Finset.add_sum_erase
      (Finset.univ.erase n) _ (Finset.mem_erase.2 ⟨h2, Finset.mem_univ (n - 1)⟩), sub_add_cancel]
  rw [hv, hv x, flipAt_same, flipAt_ne h1, flipAt_ne h2]
  have h4 : ∑ m ∈ (Finset.univ.erase n).erase (n - 1),
      sgn (flipAt n x m) * sgn (flipAt n x (m + 1)) =
      ∑ m ∈ (Finset.univ.erase n).erase (n - 1), sgn (x m) * sgn (x (m + 1)) := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have h5 := Finset.mem_erase.1 hm
    have h6 := Finset.mem_erase.1 h5.2
    rw [flipAt_ne h6.1, flipAt_ne fun h ↦ h5.1 (eq_sub_of_add_eq h)]
  rw [h4, sgn_not]
  ring

/-! ### Commutators -/

omit [NeZero N] in
theorem flips_apply (p : Fin N → (Fin N → Bool) → Prop) [∀ n x, Decidable (p n x)]
    (f : LinkState N) (x : Fin N → Bool) :
    flips p f x = ∑ n, if p n x then f (flipAt n x) else 0 :=
  rfl

omit [NeZero N] in
theorem lie_diag_flips (h : (Fin N → Bool) → ℂ) (p : Fin N → (Fin N → Bool) → Prop)
    [∀ n x, Decidable (p n x)] (f : LinkState N) (x : Fin N → Bool) :
    ⁅diag h, flips p⁆ f x =
      ∑ n, if p n x then (h x - h (flipAt n x)) * f (flipAt n x) else 0 := by
  change h x * (∑ n, if p n x then f (flipAt n x) else 0) -
    (∑ n, if p n x then h (flipAt n x) * f (flipAt n x) else 0) = _
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  split_ifs <;> ring

theorem lie_gauge_raise (b : Bool) :
    ⁅gaugeTerm (N := N) Finset.univ, raise (N := N) b⁆ = (2 : ℂ) • raise b := by
  refine LinearMap.ext fun f ↦ funext fun x ↦ ?_
  rw [gaugeTerm, raise, lie_diag_flips]
  rw [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, flips_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  split_ifs with h
  · rw [sum_flipAt, h.1]
    simp [sgn]
  · simp

theorem lie_mass_raise (h2 : 2 ≤ N) (b : Bool) :
    ⁅massTerm (N := N), raise (N := N) b⁆ = (4 * sgn b) • raise b := by
  refine LinearMap.ext fun f ↦ funext fun x ↦ ?_
  rw [massTerm, raise, lie_diag_flips]
  rw [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, flips_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  split_ifs with h
  · rw [massValue_flipAt h2, h.1, h.2.1, h.2.2]
    simp only [sgn, ite_true]
    ring
  · simp

variable {𝔨 : LieSubalgebra ℂ (End ℂ (LinkState N))}

/-- The two raising parts of the hopping term lie in every Lie algebra that contains the three
terms. -/
theorem raise_mem (h2 : 2 ≤ N) (hT : hopTerm Finset.univ ∈ 𝔨) (hG : gaugeTerm Finset.univ ∈ 𝔨)
    (hM : massTerm ∈ 𝔨) (b : Bool) : raise b ∈ 𝔨 := by
  have h1 : raise true + raise false ∈ 𝔨 := by
    have h := 𝔨.smul_mem (1 / 2) (𝔨.add_mem hT (𝔨.smul_mem (1 / 2) (𝔨.lie_mem hG hT)))
    convert h using 1
    refine LinearMap.ext fun f ↦ funext fun x ↦ ?_
    change (raise true f x + raise false f x) =
      1 / 2 * (hopTerm Finset.univ f x +
        1 / 2 * ⁅gaugeTerm (N := N) Finset.univ, hopTerm (N := N) Finset.univ⁆ f x)
    rw [gaugeTerm, hopTerm, lie_diag_flips]
    change (∑ n : Fin N, _) + (∑ n : Fin N, _) =
      1 / 2 * ((∑ n : Fin N, _) + 1 / 2 * ∑ n : Fin N, _)
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [sum_flipAt]
    cases h4 : x n <;> cases h5 : x (n - 1) <;> cases h6 : x (n + 1) <;>
      simp [sgn, h4, h5, h6] <;> ring
  have h3 := 𝔨.lie_mem hM h1
  rw [lie_add, lie_mass_raise h2, lie_mass_raise h2] at h3
  simp only [sgn, ite_true, Bool.false_eq_true, ite_false] at h3
  cases b
  · have h := 𝔨.smul_mem (1 / 2) (𝔨.sub_mem h1 (𝔨.smul_mem (1 / 4) h3))
    convert h using 1
    module
  · have h := 𝔨.smul_mem (1 / 2) (𝔨.add_mem h1 (𝔨.smul_mem (1 / 4) h3))
    convert h using 1
    module

/-! ### Configurations with extreme values -/

omit [NeZero N] in
theorem one_sub_sgn_nonneg (b : Bool) : (0 : ℂ) ≤ 1 - sgn b := by
  cases b <;> simp [sgn]; norm_num

omit [NeZero N] in
theorem eq_true_of_sum {x : Fin N → Bool} (h : ∑ n, sgn (x n) = N) : x = fun _ ↦ true := by
  have h1 : ∑ n, (1 - sgn (x n)) = 0 := by simp [Finset.sum_sub_distrib, h]
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun n _ ↦ one_sub_sgn_nonneg (x n)).1 h1
  funext n
  have h3 := h2 n (Finset.mem_univ n)
  cases h4 : x n
  · rw [h4] at h3
    norm_num [sgn] at h3
  · rfl

omit [NeZero N] in
theorem eq_const_of_gauge_sub {x y : Fin N → Bool}
    (h : ∑ n, sgn (x n) - ∑ n, sgn (y n) = 2 * N) : (x = fun _ ↦ true) ∧ y = fun _ ↦ false := by
  have h1 : ∑ n, ((1 - sgn (x n)) + (1 - sgn (!y n))) = 0 := by
    simp only [sgn_not, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    linear_combination -h
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun n _ ↦
    add_nonneg (one_sub_sgn_nonneg (x n)) (one_sub_sgn_nonneg (!y n))).1 h1
  constructor <;> funext n <;> have h3 := h2 n (Finset.mem_univ n) <;>
    cases h4 : x n <;> cases h5 : y n <;> rw [h4, h5] at h3 <;> norm_num [sgn] at h3

theorem eq_const_of_mass {x : Fin N → Bool} (h : massValue x = N) : ∀ n, x n = x 0 := by
  have h1 : ∑ n, (1 - sgn (x n) * sgn (x (n + 1))) = 0 := by
    rw [Finset.sum_sub_distrib]
    change _ - massValue x = 0
    simp [h]
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun n _ ↦ by
    cases x n <;> cases x (n + 1) <;> simp [sgn] <;> norm_num).1 h1
  have h3 : ∀ n, x (n + 1) = x n := fun n ↦ by
    have h4 := h2 n (Finset.mem_univ n)
    cases h5 : x n <;> cases h6 : x (n + 1) <;> rw [h5, h6] at h4 <;>
      norm_num [sgn] at h4
  have h4 : ∀ k : ℕ, ∀ hk : k < N, x ⟨k, hk⟩ = x 0 := by
    intro k
    induction k with
    | zero => exact fun _ ↦ rfl
    | succ k ih =>
      intro hk
      rw [← ih (by lia), ← h3 ⟨k, by lia⟩]
      congr 1
      refine Fin.ext ?_
      rw [val_add_one, ite_eq_right (by change k + 1 ≠ N; lia)]
  exact fun n ↦ h4 n.val n.isLt

/-! ### The iterated bracket -/

/-- The all-minus or all-plus state. -/
def const (b : Bool) : LinkState N := Pi.single (fun _ ↦ b) 1

/-- The vectors `(u d)^j d |-⋯-⟩`. -/
def ladder : ℕ → LinkState N
  | 0 => raise false (const false)
  | j + 1 => raise true (raise false (ladder j))

/-- The brackets `[c, …, [c, u]]` with `c = [d, u]`. -/
def nested : ℕ → End ℂ (LinkState N)
  | 0 => raise true
  | m + 1 => ⁅⁅raise (N := N) false, raise (N := N) true⁆, nested m⁆

omit [NeZero N] in
theorem diag_apply (h : (Fin N → Bool) → ℂ) (f : LinkState N) (x : Fin N → Bool) :
    diag h f x = h x * f x :=
  rfl

omit [NeZero N] in
/-- An operator with `[A, X] = r X` shifts eigenvalues of `A` by `r`. -/
theorem shift_eigen {A X : End ℂ (LinkState N)} {r s : ℂ} (h : ⁅A, X⁆ = r • X)
    {f : LinkState N} (hf : A f = s • f) : A (X f) = (s + r) • X f := by
  have h1 := LinearMap.congr_fun h f
  rw [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, hf, map_smul,
    LinearMap.smul_apply] at h1
  rw [sub_eq_iff_eq_add.1 h1]
  module

omit [NeZero N] in
theorem gauge_const : gaugeTerm Finset.univ (const (N := N) false) =
    (-N : ℂ) • const (N := N) false := by
  funext x
  rw [gaugeTerm, diag_apply, const, Pi.smul_apply, smul_eq_mul]
  by_cases h : x = fun _ ↦ false
  · subst h; simp [sgn]
  · simp [h]

theorem mass_const : massTerm (const (N := N) false) = (N : ℂ) • const (N := N) false := by
  funext x
  rw [massTerm, diag_apply, const, Pi.smul_apply, smul_eq_mul]
  by_cases h : x = fun _ ↦ false
  · subst h; simp [massValue, sgn]
  · simp [h]

theorem gauge_ladder (j : ℕ) : gaugeTerm Finset.univ (ladder (N := N) j) =
    (-N + 2 + 4 * j : ℂ) • ladder (N := N) j := by
  induction j with
  | zero =>
    rw [ladder, shift_eigen (lie_gauge_raise false) gauge_const]
    simp
  | succ j ih =>
    rw [ladder, shift_eigen (lie_gauge_raise true) (shift_eigen (lie_gauge_raise false) ih)]
    congr 1
    push_cast
    ring

theorem mass_ladder (h2 : 2 ≤ N) (j : ℕ) : massTerm (ladder (N := N) j) =
    (N - 4 : ℂ) • ladder (N := N) j := by
  induction j with
  | zero =>
    rw [ladder, shift_eigen (lie_mass_raise h2 false) mass_const]
    congr 1
    simp [sgn]
    ring
  | succ j ih =>
    rw [ladder, shift_eigen (lie_mass_raise h2 true) (shift_eigen (lie_mass_raise h2 false) ih)]
    congr 1
    simp [sgn]

/-- **Only the full ladder survives**: `u (u d)^j d |-⋯-⟩ = 0` for `j + 1 < N / 2`, since this
state has the mass `N`, so all signs are equal. -/
theorem raise_ladder (h2 : 2 ≤ N) {j : ℕ} (hj : 2 * (j + 1) < N) :
    raise true (ladder (N := N) j) = 0 := by
  set v := raise true (ladder (N := N) j) with hv
  have h1 := shift_eigen (lie_mass_raise h2 true) (mass_ladder (N := N) h2 j)
  have h3 := shift_eigen (lie_gauge_raise true) (gauge_ladder (N := N) j)
  rw [← hv] at h1 h3
  funext x
  by_contra hx
  have hx : v x ≠ 0 := hx
  have e1 := mul_right_cancel₀ hx (congrFun h1 x)
  have e2 := mul_right_cancel₀ hx (congrFun h3 x)
  have e3 := eq_const_of_mass (x := x) (by rw [e1]; simp [sgn])
  simp only [e3] at e2
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at e2
  cases h4 : x 0
  · rw [h4] at e2
    have e4 : ((4 * (j + 1) : ℕ) : ℂ) = 0 := by
      push_cast
      simp only [sgn, Bool.false_eq_true, ite_false] at e2
      linear_combination -e2
    exact absurd (Nat.cast_eq_zero.1 e4) (by lia)
  · rw [h4] at e2
    have e4 : ((4 * (j + 1) : ℕ) : ℂ) = ((2 * N : ℕ) : ℂ) := by
      push_cast
      simp only [sgn, ite_true] at e2
      linear_combination -e2
    have := Nat.cast_injective e4
    lia

theorem nested_ladder (h2 : 2 ≤ N) (m : ℕ) : ∀ j : ℕ,
    (2 * (j + m + 1) < N → nested m (ladder (N := N) j) = 0) ∧
      (2 * (j + m + 1) = N → nested m (ladder (N := N) j) =
        raise true (ladder (N := N) (j + m))) := by
  induction m with
  | zero =>
    intro j
    rw [nested, add_zero]
    exact ⟨raise_ladder h2, fun _ ↦ rfl⟩
  | succ m ih =>
    intro j
    have hc : 2 * (j + 1) < N → ⁅raise (N := N) false, raise (N := N) true⁆ (ladder (N := N) j) =
        -ladder (N := N) (j + 1) := fun h ↦ by
      rw [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp,
        raise_ladder h2 h, map_zero, zero_sub]
      rfl
    have key : 2 * (j + (m + 1) + 1) ≤ N → nested (m + 1) (ladder (N := N) j) =
        nested m (ladder (N := N) (j + 1)) := fun h ↦ by
      rw [nested, Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp,
        (ih j).1 (by lia), map_zero, hc (by lia), map_neg, zero_sub, neg_neg]
    constructor
    · intro h
      rw [key h.le]
      exact (ih (j + 1)).1 (by lia)
    · intro h
      rw [key h.le, (ih (j + 1)).2 (by lia)]
      congr 2
      lia

/-! ### Positivity -/

/-- The configuration with the sign `1` on the links `0, …, k - 1`. -/
def prefixConf (k : ℕ) : Fin N → Bool := fun n ↦ decide (n.val < k)

theorem raise_nonneg (b : Bool) {f : LinkState N} (hf : ∀ x, 0 ≤ f x) (x : Fin N → Bool) :
    0 ≤ raise b f x := by
  rw [raise, flips_apply]
  refine Finset.sum_nonneg fun n _ ↦ ?_
  split_ifs
  · exact hf _
  · exact le_rfl

theorem raise_pos {b : Bool} {f : LinkState N} (hf : ∀ x, 0 ≤ f x) {x : Fin N → Bool} (n : Fin N)
    (h : x n = true ∧ x (n - 1) = b ∧ x (n + 1) = b) (hx : 0 < f (flipAt n x)) :
    0 < raise b f x := by
  refine lt_of_lt_of_le hx ?_
  rw [raise, flips_apply]
  have h1 := Finset.single_le_sum (f := fun n ↦ if x n = true ∧ x (n - 1) = b ∧ x (n + 1) = b then
    f (flipAt n x) else 0) (fun n _ ↦ by
      split_ifs
      · exact hf _
      · exact le_rfl) (Finset.mem_univ n)
  simpa only [h, and_self, ite_true] using h1

omit [NeZero N] in
theorem const_nonneg (b : Bool) (x : Fin N → Bool) : 0 ≤ const (N := N) b x := by
  rw [const, Pi.single_apply]
  split_ifs <;> simp

theorem ladder_nonneg (j : ℕ) : ∀ x, 0 ≤ ladder (N := N) j x := by
  induction j with
  | zero => exact raise_nonneg _ (const_nonneg _)
  | succ j ih => exact raise_nonneg _ (raise_nonneg _ ih)

theorem mk_add_one {k : ℕ} (h : k + 1 < N) :
    (⟨k, by lia⟩ : Fin N) + 1 = ⟨k + 1, h⟩ :=
  Fin.ext (by rw [val_add_one, ite_eq_right (by change k + 1 ≠ N; lia)])

theorem mk_sub_one {k : ℕ} (h : k + 1 < N) :
    (⟨k + 1, h⟩ : Fin N) - 1 = ⟨k, by lia⟩ :=
  sub_eq_iff_eq_add.2 (mk_add_one h).symm

theorem last_add_one : (⟨N - 1, Nat.sub_one_lt (NeZero.ne N)⟩ : Fin N) + 1 = 0 :=
  Fin.ext (by
    have := NeZero.pos N
    rw [val_add_one, ite_eq_left (by change N - 1 + 1 = N; lia)]
    rfl)

theorem zero_sub_one : (0 : Fin N) - 1 = ⟨N - 1, Nat.sub_one_lt (NeZero.ne N)⟩ :=
  sub_eq_iff_eq_add.2 last_add_one.symm

theorem ladder_pos (j : ℕ) (hj : 2 * (j + 1) ≤ N) :
    0 < ladder (N := N) j (prefixConf (2 * j + 1)) := by
  induction j with
  | zero =>
    refine raise_pos (const_nonneg _) (0 : Fin N) ⟨?_, ?_, ?_⟩ ?_
    · simp [prefixConf]
    · rw [zero_sub_one]
      simp only [prefixConf, decide_eq_false_iff_not]
      lia
    · have h := mk_add_one (N := N) (k := 0) (by lia)
      rw [show (0 : Fin N) = ⟨0, by lia⟩ from rfl, h]
      simp [prefixConf]
    · have h : flipAt (0 : Fin N) (prefixConf (2 * 0 + 1)) = fun _ ↦ false := by
        funext m
        by_cases hm : m = 0
        · subst hm; simp [flipAt_same, prefixConf]
        · rw [flipAt_ne hm]
          have : m.val ≠ 0 := fun h ↦ hm (Fin.ext h)
          simp only [prefixConf, decide_eq_false_iff_not]
          lia
      rw [h, const, Pi.single_eq_same]
      exact zero_lt_one
  | succ j ih =>
    have h1 : 2 * j + 1 + 1 < N := by lia
    refine raise_pos (raise_nonneg _ (ladder_nonneg j)) ⟨2 * j + 1, by lia⟩ ⟨?_, ?_, ?_⟩ ?_
    · simp only [prefixConf, decide_eq_true_eq]; lia
    · rw [mk_sub_one (k := 2 * j) (by lia)]
      simp only [prefixConf, decide_eq_true_eq]; lia
    · rw [mk_add_one h1]
      simp only [prefixConf, decide_eq_true_eq]; lia
    · refine raise_pos (ladder_nonneg j) ⟨2 * j + 1 + 1, h1⟩ ⟨?_, ?_, ?_⟩ ?_
      · rw [flipAt_ne (by simp [Fin.ext_iff])]
        simp only [prefixConf, decide_eq_true_eq]; lia
      · rw [mk_sub_one h1, flipAt_same]
        simp only [prefixConf, Bool.not_eq_eq_eq_not, Bool.not_false, decide_eq_true_eq]; lia
      · rw [mk_add_one (by lia), flipAt_ne (by rw [Ne, Fin.ext_iff]; dsimp only; lia)]
        simp only [prefixConf, decide_eq_false_iff_not]; lia
      · convert ih (by lia) using 1
        congr 1
        funext m
        by_cases hm : m = ⟨2 * j + 1 + 1, h1⟩
        · subst hm
          rw [flipAt_same, flipAt_ne (by simp [Fin.ext_iff])]
          simp only [prefixConf, Bool.not_eq_eq_eq_not]
          rw [decide_eq_true (by lia), decide_eq_false (by lia)]
          rfl
        · rw [flipAt_ne hm]
          have hm' : m.val ≠ 2 * j + 1 + 1 := fun h ↦ hm (Fin.ext h)
          by_cases hk : m = ⟨2 * j + 1, by lia⟩
          · subst hk
            rw [flipAt_same]
            simp only [prefixConf]
            rw [decide_eq_true (by lia), decide_eq_false (by lia)]
            rfl
          · rw [flipAt_ne hk]
            have hk' : m.val ≠ 2 * j + 1 := fun h ↦ hk (Fin.ext h)
            simp only [prefixConf]
            exact decide_eq_decide.2 (by lia)

/-! ### The operators of rank one -/

omit [NeZero N] in
/-- The amplitude of the all-minus or the all-plus state. -/
def amp (b : Bool) : Dual ℂ (LinkState N) := LinearMap.proj fun _ ↦ b

omit [NeZero N] in
theorem lie_shift {A X Y : End ℂ (LinkState N)} {r s : ℂ} (hX : ⁅A, X⁆ = r • X)
    (hY : ⁅A, Y⁆ = s • Y) : ⁅A, ⁅X, Y⁆⁆ = (r + s) • ⁅X, Y⁆ := by
  rw [leibniz_lie, hX, hY]
  simp only [Ring.lie_def, smul_mul_assoc, mul_smul_comm]
  module

theorem lie_gauge_nested (m : ℕ) : ⁅gaugeTerm (N := N) Finset.univ, nested (N := N) m⁆ =
    (4 * m + 2 : ℂ) • nested (N := N) m := by
  induction m with
  | zero => rw [nested, lie_gauge_raise]; simp
  | succ m ih =>
    rw [nested, lie_shift (lie_shift (lie_gauge_raise false) (lie_gauge_raise true)) ih]
    congr 1
    push_cast
    ring

/-- **The iterated bracket is of rank one** and not zero. -/
theorem exists_lie_nested (hN : Even N) (h2 : 2 ≤ N) : ∃ r : ℂ, r ≠ 0 ∧
    ⁅raise (N := N) false, nested (N := N) (N / 2 - 1)⁆ = r • ket (const true) (amp false) := by
  obtain ⟨M, hM⟩ := hN
  have hM' : N / 2 = M := by lia
  have hM0 : 1 ≤ M := by lia
  set E := ⁅raise (N := N) false, nested (N := N) (N / 2 - 1)⁆ with hE
  have hG : ⁅gaugeTerm (N := N) Finset.univ, E⁆ = (2 * N : ℂ) • E := by
    rw [hE, lie_shift (lie_gauge_raise false) (lie_gauge_nested _)]
    congr 1
    rw [hM', hM]
    push_cast [Nat.cast_sub hM0]
    ring
  -- the matrix elements
  have hel : ∀ x y, E (Pi.single y 1) x ≠ 0 → (x = fun _ ↦ true) ∧ y = fun _ ↦ false := by
    intro x y hxy
    refine eq_const_of_gauge_sub ?_
    have h1 : gaugeTerm Finset.univ (Pi.single y 1 : LinkState N) =
        (∑ n, sgn (y n)) • (Pi.single y 1 : LinkState N) := by
      funext z
      rw [gaugeTerm, diag_apply, Pi.smul_apply, smul_eq_mul]
      by_cases h : z = y
      · rw [h]
      · simp [h]
    have h3 := mul_right_cancel₀ hxy (congrFun (shift_eigen hG h1) x)
    linear_combination h3
  refine ⟨E (const false) fun _ ↦ true, ?_, ?_⟩
  · have h1 : ∀ g : LinkState N, raise false g (fun _ ↦ true) = 0 := fun g ↦ by
      rw [raise, flips_apply]
      simp
    have h3 : E (const false) (fun _ ↦ true) =
        -(raise true (ladder (N := N) (M - 1)) fun _ ↦ true) := by
      rw [hE, Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp,
        Pi.sub_apply, h1, zero_sub]
      have h4 := (nested_ladder (N := N) h2 (N / 2 - 1) 0).2 (by lia)
      rw [ladder] at h4
      rw [h4, zero_add, hM']
    rw [h3, neg_ne_zero]
    refine (raise_pos (ladder_nonneg _) ⟨N - 1, by lia⟩ ⟨rfl, rfl, rfl⟩ ?_).ne'
    convert ladder_pos (N := N) (M - 1) (by lia) using 1
    congr 1
    funext m
    by_cases hm : m = ⟨N - 1, by lia⟩
    · subst hm
      rw [flipAt_same]
      simp only [prefixConf, Bool.not_true]
      exact (decide_eq_false (by lia)).symm
    · rw [flipAt_ne hm]
      have : m.val ≠ N - 1 := fun h ↦ hm (Fin.ext h)
      have := m.isLt
      exact (decide_eq_true (by lia)).symm
  · refine LinearMap.pi_ext' fun y ↦ LinearMap.ext_ring (funext fun x ↦ ?_)
    change E (Pi.single y 1) x = E (const false) (fun _ ↦ true) *
      ((Pi.single y 1 : LinkState N) (fun _ ↦ false) * const true x)
    by_cases h : (x = fun _ ↦ true) ∧ y = fun _ ↦ false
    · obtain ⟨rfl, rfl⟩ := h
      simp [const]
    · rw [not_imp_comm.1 (hel x y) h]
      rw [not_and_or] at h
      rcases h with h | h
      · simp [const, h]
      · simp [Ne.symm h]

theorem ket_mem_raise (hN : Even N) (h2 : 2 ≤ N) (hT : hopTerm Finset.univ ∈ 𝔨)
    (hG : gaugeTerm Finset.univ ∈ 𝔨) (hM : massTerm ∈ 𝔨) :
    ket (const true) (amp false) ∈ 𝔨 := by
  have hr := raise_mem h2 hT hG hM
  have hn : ∀ m, nested m ∈ 𝔨 := by
    intro m
    induction m with
    | zero => exact hr true
    | succ m ih => exact 𝔨.lie_mem (𝔨.lie_mem (hr false) (hr true)) ih
  obtain ⟨r, h0, h⟩ := exists_lie_nested (N := N) hN h2
  have h1 := 𝔨.smul_mem r⁻¹ (𝔨.lie_mem (hr false) (hn (N / 2 - 1)))
  rwa [h, smul_smul, inv_mul_cancel₀ h0, one_smul] at h1

omit [NeZero N] in
/-- The exchange of the two signs on every link. -/
def swap : LinkState N →ₗ[ℂ] LinkState N :=
  LinearMap.funLeft ℂ ℂ fun x n ↦ !x n

omit [NeZero N] in
theorem swap_apply (f : LinkState N) (x : Fin N → Bool) : swap f x = f fun n ↦ !x n :=
  rfl

/-- Every Lie algebra that contains the three terms contains the two operators of rank one between
the all-plus and the all-minus state. -/
theorem ket_mem (hN : Even N) (h2 : 2 ≤ N) (hT : hopTerm Finset.univ ∈ 𝔨)
    (hG : gaugeTerm Finset.univ ∈ 𝔨) (hM : massTerm ∈ 𝔨) (b : Bool) :
    ket (const b) (amp !b) ∈ 𝔨 := by
  cases b
  · -- conjugate with the exchange of the signs
    have hss : ∀ f : LinkState N, swap (swap f) = f := fun f ↦ funext fun x ↦ by
      simp [swap_apply]
    let c : End ℂ (LinkState N) →ₗ⁅ℂ⁆ End ℂ (LinkState N) :=
      { toFun := fun X ↦ swap ∘ₗ X ∘ₗ swap
        map_add' := fun X Y ↦ LinearMap.ext fun f ↦ by simp
        map_smul' := fun r X ↦ LinearMap.ext fun f ↦ by simp
        map_lie' := fun {X Y} ↦ LinearMap.ext fun f ↦ by
          simp [Ring.lie_def, hss] }
    have hc : ∀ (X : End ℂ (LinkState N)) (f : LinkState N) (x : Fin N → Bool),
        c X f x = X (swap f) fun n ↦ !x n := fun _ _ _ ↦ rfl
    have key : ket (const (N := N) true) (amp (N := N) false) ∈ 𝔨.comap c := by
      refine ket_mem_raise hN h2 ?_ ?_ ?_
      · change c (hopTerm Finset.univ) ∈ 𝔨
        suffices h : c (hopTerm (N := N) Finset.univ) = hopTerm (N := N) Finset.univ by
          rwa [h]
        refine LinearMap.ext fun f ↦ funext fun x ↦ ?_
        rw [hc, hopTerm, flips_apply, flips_apply]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        have h1 : swap f (flipAt n fun n ↦ !x n) = f (flipAt n x) := by
          rw [swap_apply]
          congr 1
          funext m
          by_cases hm : m = n
          · subst hm; simp [flipAt_same]
          · simp [flipAt_ne hm]
        rw [h1]
        simp
      · change c (gaugeTerm Finset.univ) ∈ 𝔨
        suffices h : c (gaugeTerm (N := N) Finset.univ) = -gaugeTerm (N := N) Finset.univ by
          rw [h]
          exact 𝔨.neg_mem hG
        refine LinearMap.ext fun f ↦ funext fun x ↦ ?_
        rw [hc, LinearMap.neg_apply, Pi.neg_apply, gaugeTerm, diag_apply, diag_apply, swap_apply]
        simp [sgn_not]
      · change c massTerm ∈ 𝔨
        suffices h : c (massTerm (N := N)) = massTerm (N := N) by
          rwa [h]
        refine LinearMap.ext fun f ↦ funext fun x ↦ ?_
        rw [hc, massTerm, diag_apply, diag_apply, swap_apply]
        simp [sgn_not, massValue]
    have h0 : ket (const (N := N) false) (amp (N := N) true) =
        c (ket (const (N := N) true) (amp (N := N) false)) := by
      refine LinearMap.ext fun f ↦ funext fun x ↦ ?_
      rw [hc]
      change f _ * const false x = f _ * const true _
      congr 1
      rw [const, const, Pi.single_apply, Pi.single_apply]
      refine ite_congr (propext ?_) (fun _ ↦ rfl) fun _ ↦ rfl
      simp [funext_iff]
    have key' : c (ket (const (N := N) true) (amp (N := N) false)) ∈ 𝔨 := key
    rw [← h0] at key'
    exact key'
  · exact ket_mem_raise hN h2 hT hG hM

end LGT.Z2Ring.LinkModel
