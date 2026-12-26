/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.InformationTheory.Hamming
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The classical Gauss's law code in `D` dimensions: a lower bound on its length

Modi, Nagano, Honda, Yoshioka and Bauer build a classical code from the Gauss law of the `ℤ₂`
lattice gauge theory on the periodic hypercubic lattice: the site variable `S_n` is copied
`p_n` times and the link variable `L_{n,μ}` is copied `q_{n,μ}` times, and the codewords are the
bit assignments satisfying the Gauss law for every choice of representatives (arXiv:2608.00165v1,
`sections/sec3.tex`, Definition `def:gaussclassical`, lines 207–223; the lattice is
`sections/sec2.tex`, lines 572–575). Its length is `n_out = Σ p_n + Σ q_{n,μ}`. The source
determines the minimal length for distance `d` in one and two dimensions (Theorems
`thm:optimal1D`, `thm:optimal2D`, lines 351–364 and 429–445, proofs in `appendices/A.tex`,
lines 5–149) and states at line 340: "The extension to higher dimensions follows straightforwardly
once the 2D case is understood, and we do not write it explicitly here."

This file proves the lower bound in every dimension `D ≥ 2`: if every nonzero codeword has
weight at least `d`, then
`8 n_out ≥ ((2D + 3) d + (d mod 2)) N`, `N` the number of sites. For `D = 2` this is the bound on
`n_out` in the proof of `thm:optimal2D` (`n_out ≥ 7dN/8`, and `(7d+1)N/8` for odd `d`); the
theorem itself concerns the rate `k/n` of the concatenated quantum code and its attainment.
For `d = 3` the minimal length is `(D + 1) N`, attained by the uncopied lattice (`p = q = 1`),
which has distance exactly three when every side has at least three sites.

The proof follows the plaquette argument of `appendices/A.tex`, lines 104–137. For a plaquette
with site multiplicities summing to `v` and link multiplicities summing to `l`, the four one-link
strings give `2v + l ≥ 4d` and the closed string around it gives `l ≥ d`; hence
`2v + 2Dl ≥ (2D + 3)d`, and the left side is even. We sum over the `DN` plaquettes
`(n, μ, σ μ)` for a fixed-point-free permutation `σ` of the directions: every site is a corner of
`4D` of them and every link lies on four.

The result and its proof were found by another session of the project; the record is
`docs/paper-gaps/mnhyb26_gauss_code_dimensions.tex`.

**Scope.** Only the bound is proved for `D ≥ 3`; its sharpness for `D ≥ 3` is not claimed here.
The hypotheses are weaker than the source's: every side `L μ ≥ 2` (the source assumes
`N_μ ≥ d` and `N_μ` even, `sec3.tex` lines 328–331), and only the link multiplicities are assumed
positive; the distance enters only through `d ≤ wt(x)` for nonzero codewords. The definition
allows `p_n = 0`, which the source excludes (positive integers, line 208): then there is no
constraint at `n`, so the code differs from the source's there; the bound holds all the same.

## Main results

* `LGT.GaussLawCode.code` — the classical Gauss's law code, Definition `def:gaussclassical`.
* `LGT.GaussLawCode.le_eight_mul_numBits` — `((2D+3)d + d % 2) N ≤ 8 n_out`, `D ≥ 2`.
* `LGT.GaussLawCode.isDistanceAtLeast_one_three` — the uncopied code has distance at least three.
* `LGT.GaussLawCode.minimal_numBits_distance_three` — for `d = 3` the minimal length is `(D+1)N`.
-/

open Finset

namespace LGT

namespace GaussLawCode

variable {D : ℕ} (L : Fin D → ℕ)

/-- The sites `n ∈ Λ` of the periodic hypercubic lattice `Λ = Π_μ ℤ/N_μ` with `N_μ = L μ`.
Source: arXiv:2608.00165v1, `sections/sec2.tex`, lines 572–575. -/
abbrev Site := ∀ μ : Fin D, ZMod (L μ)

/-- The unit vector `μ̂`. -/
def unit (μ : Fin D) : Site L := Pi.single μ 1

variable {L}
variable [∀ μ, NeZero (L μ)]

/-- The number of sites is `N = Π_μ N_μ`. -/
theorem card_site : Fintype.card (Site L) = ∏ μ, L μ := by
  simp [Fintype.card_pi, ZMod.card]

variable (p : Site L → ℕ) (q : Site L → Fin D → ℕ)

/-- The physical bits: the copies `S^{(i)}_n`, `1 ≤ i ≤ p_n`, and `L^{(j)}_{n,μ}`,
`1 ≤ j ≤ q_{n,μ}`. Source: arXiv:2608.00165v1, `sections/sec3.tex`, lines 213–217. -/
abbrev Bit := (Σ n : Site L, Fin (p n)) ⊕ (Σ e : Site L × Fin D, Fin (q e.1 e.2))

variable {p q}

/-- The copy `S^{(a)}_n`. -/
def siteBit (n : Site L) (a : Fin (p n)) : Bit p q := Sum.inl ⟨n, a⟩

/-- The copy `L^{(j)}_{n,μ}`. -/
def linkBit (n : Site L) (μ : Fin D) (j : Fin (q n μ)) : Bit p q := Sum.inr ⟨(n, μ), j⟩

variable (p q)

/-- The length `n = Σ_n p_n + Σ_n Σ_μ q_{n,μ}`. Source: arXiv:2608.00165v1, `sections/sec3.tex`,
lines 209–212. -/
def numBits : ℕ := ∑ n, p n + ∑ n, ∑ μ, q n μ

theorem card_bit : Fintype.card (Bit p q) = numBits p q := by
  simp [numBits, Fintype.card_sigma, Fintype.sum_prod_type]

/-- **The classical Gauss's law code**: the assignments `x ∈ 𝔽₂^n` with
`S^{(a)}_n + Σ_μ (L^{(b_μ)}_{n,μ} + L^{(c_μ)}_{n-μ̂,μ}) = 0` for every site `n`, every
representative `a` and all sequences of representatives `b`, `c`. Source: arXiv:2608.00165v1,
`sections/sec3.tex`, Definition `def:gaussclassical`, lines 207–223. The source takes `p` and
`q` positive (line 208); for `p_n = 0` the definition here imposes no constraint at `n`. -/
def code : Submodule (ZMod 2) (Bit p q → ZMod 2) where
  carrier := {x | ∀ (n : Site L) (a : Fin (p n)) (b : ∀ μ, Fin (q n μ))
    (c : ∀ μ, Fin (q (n - unit L μ) μ)),
    x (siteBit n a) + ∑ μ, (x (linkBit n μ (b μ)) + x (linkBit (n - unit L μ) μ (c μ))) = 0}
  zero_mem' := by intro n a b c; simp
  add_mem' := by
    intro x y hx hy n a b c
    have h₁ := hx n a b c
    have h₂ := hy n a b c
    simp only [Pi.add_apply, sum_add_distrib] at h₁ h₂ ⊢
    linear_combination h₁ + h₂
  smul_mem' := by
    intro r x hx n a b c
    have h₁ := hx n a b c
    simp only [Pi.smul_apply, smul_eq_mul, sum_add_distrib] at h₁ ⊢
    simp only [← mul_sum]
    linear_combination r * h₁

/-- Every nonzero codeword has weight at least `d`: the code distance is at least `d`. -/
def IsDistanceAtLeast (d : ℕ) : Prop :=
  ∀ x ∈ code p q, x ≠ 0 → d ≤ hammingNorm x

/-- The code distance is `d`: the minimum weight of a nonzero codeword. -/
def HasDistance (d : ℕ) : Prop :=
  IsDistanceAtLeast p q d ∧ ∃ x ∈ code p q, x ≠ 0 ∧ hammingNorm x = d

/-! ### Words given by lattice configurations -/

/-- The word that copies a lattice configuration `(s, l)` into every representative. -/
def lift (s : Site L → ZMod 2) (l : Site L → Fin D → ZMod 2) : Bit p q → ZMod 2
  | Sum.inl i => s i.1
  | Sum.inr i => l i.1.1 i.1.2

/-- The flux through the links at `m`: `Σ_κ (l_{m,κ} + l_{m-κ̂,κ})`. -/
def div (l : Site L → Fin D → ZMod 2) (m : Site L) : ZMod 2 :=
  ∑ κ, (l m κ + l (m - unit L κ) κ)

variable {p q}

omit [∀ μ, NeZero (L μ)] in
theorem lift_mem {s : Site L → ZMod 2} {l : Site L → Fin D → ZMod 2}
    (h : ∀ m, s m + div l m = 0) : lift p q s l ∈ code p q := by
  intro n a b c
  exact h n

/-- The weight of a lifted configuration. -/
theorem hammingNorm_lift (s : Site L → ZMod 2) (l : Site L → Fin D → ZMod 2) :
    hammingNorm (lift p q s l) = (∑ n, if s n = 0 then 0 else p n) +
      ∑ e : Site L × Fin D, if l e.1 e.2 = 0 then 0 else q e.1 e.2 := by
  rw [hammingNorm, card_filter, Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_sigma]
  congr 1
  · refine sum_congr rfl fun n _ ↦ ?_
    by_cases h : s n = 0 <;> simp [lift, h]
  · refine sum_congr rfl fun e _ ↦ ?_
    by_cases h : l e.1 e.2 = 0 <;> simp [lift, h]

omit [∀ μ, NeZero (L μ)] in
theorem lift_ne_zero_of_link {s : Site L → ZMod 2} {l : Site L → Fin D → ZMod 2} {n : Site L}
    {μ : Fin D} (hq : 0 < q n μ) (hl : l n μ ≠ 0) : lift p q s l ≠ 0 := by
  intro h
  exact hl (congrFun h (linkBit n μ ⟨0, hq⟩))

/-- The indicator of a site. -/
def siteDelta (a : Site L) : Site L → ZMod 2 := fun m ↦ if m = a then 1 else 0

/-- The indicator of a link. -/
def linkDelta (a : Site L) (μ : Fin D) : Site L → Fin D → ZMod 2 :=
  fun m κ ↦ if κ = μ ∧ m = a then 1 else 0

omit [∀ μ, NeZero (L μ)] in
theorem div_add (l l' : Site L → Fin D → ZMod 2) (m : Site L) :
    div (l + l') m = div l m + div l' m := by
  simp only [div, Pi.add_apply, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ ↦ by ring

omit [∀ μ, NeZero (L μ)] in
theorem div_linkDelta (a : Site L) (μ : Fin D) (m : Site L) :
    div (linkDelta a μ) m = siteDelta a m + siteDelta (a + unit L μ) m := by
  simp [div, linkDelta, siteDelta, sum_add_distrib, ite_and, sub_eq_iff_eq_add]

private theorem ite_add_le {ι : Type*} [Fintype ι] (f g : ι → ZMod 2) (w : ι → ℕ) :
    (∑ i, if f i + g i = 0 then 0 else w i) ≤
      (∑ i, if f i = 0 then 0 else w i) + ∑ i, if g i = 0 then 0 else w i := by
  rw [← sum_add_distrib]
  refine sum_le_sum fun i _ ↦ ?_
  by_cases hf : f i = 0 <;> by_cases hg : g i = 0 <;> simp [hf, hg]
  split_ifs <;> omega

private theorem sum_siteDelta (w : Site L → ℕ) (a : Site L) :
    (∑ n, if siteDelta a n = 0 then 0 else w n) = w a := by
  simp [siteDelta]

private theorem sum_linkDelta (w : Site L × Fin D → ℕ) (a : Site L) (μ : Fin D) :
    (∑ e : Site L × Fin D, if linkDelta a μ e.1 e.2 = 0 then 0 else w e) = w (a, μ) := by
  have : ∀ e : Site L × Fin D, (if linkDelta a μ e.1 e.2 = 0 then 0 else w e) =
      if e = (a, μ) then w e else 0 := by
    rintro ⟨m, κ⟩
    by_cases h₁ : κ = μ <;> by_cases h₂ : m = a <;> simp [linkDelta, h₁, h₂]
  simp [this]

/-! ### The one-link string and the plaquette -/

/-- The open string on the link `(n, μ)`: the sites `n`, `n + μ̂` and the link between them.
Source: arXiv:2608.00165v1, `sections/sec3.tex`, lines 254–260. -/
def linkString (n : Site L) (μ : Fin D) : Bit p q → ZMod 2 :=
  lift p q (siteDelta n + siteDelta (n + unit L μ)) (linkDelta n μ)

/-- The closed string around the plaquette at `n` in the plane `(μ, ν)`, with links `(n, μ)`,
`(n + μ̂, ν)`, `(n + ν̂, μ)`, `(n, ν)`. Source: arXiv:2608.00165v1, `appendices/A.tex`,
line 82; `sections/sec3.tex`, lines 262–268. -/
def plaquetteString (n : Site L) (μ ν : Fin D) : Bit p q → ZMod 2 :=
  lift p q 0 (linkDelta n μ + linkDelta (n + unit L μ) ν + linkDelta (n + unit L ν) μ +
    linkDelta n ν)

omit [∀ μ, NeZero (L μ)] in
theorem linkString_mem (n : Site L) (μ : Fin D) : linkString (p := p) (q := q) n μ ∈ code p q := by
  refine lift_mem fun m ↦ ?_
  rw [div_linkDelta, Pi.add_apply]
  have : siteDelta n m + siteDelta (n + unit L μ) m + (siteDelta n m + siteDelta (n + unit L μ) m) =
      0 := CharTwo.add_self_eq_zero _
  exact this

omit [∀ μ, NeZero (L μ)] in
theorem plaquetteString_mem (n : Site L) (μ ν : Fin D) :
    plaquetteString (p := p) (q := q) n μ ν ∈ code p q := by
  refine lift_mem fun m ↦ ?_
  simp only [div_add, div_linkDelta, Pi.zero_apply, zero_add]
  rw [add_right_comm n (unit L ν) (unit L μ)]
  set A := siteDelta n m
  set B := siteDelta (n + unit L μ) m
  set C := siteDelta (n + unit L μ + unit L ν) m
  set E := siteDelta (n + unit L ν) m
  have : A + B + (B + C) + (E + C) + (A + E) = (A + A) + (B + B) + (C + C) + (E + E) := by ring
  rw [this]
  simp [CharTwo.add_self_eq_zero]

theorem hammingNorm_linkString_le (n : Site L) (μ : Fin D) :
    hammingNorm (linkString (p := p) (q := q) n μ) ≤ p n + p (n + unit L μ) + q n μ := by
  rw [linkString, hammingNorm_lift, sum_linkDelta (fun e ↦ q e.1 e.2)]
  have := ite_add_le (siteDelta n) (siteDelta (n + unit L μ)) p
  rw [sum_siteDelta, sum_siteDelta] at this
  simp only [Pi.add_apply]
  omega

theorem hammingNorm_plaquetteString_le (n : Site L) (μ ν : Fin D) :
    hammingNorm (plaquetteString (p := p) (q := q) n μ ν) ≤
      q n μ + q (n + unit L μ) ν + q (n + unit L ν) μ + q n ν := by
  rw [plaquetteString, hammingNorm_lift]
  simp only [Pi.zero_apply, ite_true, sum_const_zero, zero_add, Pi.add_apply]
  set w : Site L × Fin D → ℕ := fun e ↦ q e.1 e.2
  have h₁ := ite_add_le (fun e : Site L × Fin D ↦ linkDelta n μ e.1 e.2 +
    linkDelta (n + unit L μ) ν e.1 e.2 + linkDelta (n + unit L ν) μ e.1 e.2)
    (fun e ↦ linkDelta n ν e.1 e.2) w
  have h₂ := ite_add_le (fun e : Site L × Fin D ↦ linkDelta n μ e.1 e.2 +
    linkDelta (n + unit L μ) ν e.1 e.2) (fun e ↦ linkDelta (n + unit L ν) μ e.1 e.2) w
  have h₃ := ite_add_le (fun e : Site L × Fin D ↦ linkDelta n μ e.1 e.2)
    (fun e ↦ linkDelta (n + unit L μ) ν e.1 e.2) w
  simp only [sum_linkDelta] at h₁ h₂ h₃
  simp only [w] at h₁ h₂ h₃ ⊢
  omega

/-! ### Lattice facts -/

theorem one_ne_zero_of_two_le {k : ℕ} (hk : 2 ≤ k) : (1 : ZMod k) ≠ 0 := by
  intro h
  have := (ZMod.natCast_eq_zero_iff 1 k).1 (by simpa using h)
  have := Nat.le_of_dvd one_pos this
  omega

theorem two_ne_zero_of_three_le {k : ℕ} (hk : 3 ≤ k) : (2 : ZMod k) ≠ 0 := by
  intro h
  have := (ZMod.natCast_eq_zero_iff 2 k).1 (by simpa using h)
  have := Nat.le_of_dvd two_pos this
  omega

omit [∀ μ, NeZero (L μ)] in
theorem add_unit_ne (hL : ∀ μ, 2 ≤ L μ) (n : Site L) (μ : Fin D) : n + unit L μ ≠ n := by
  intro h
  have := congrFun (add_eq_left.1 h) μ
  simp [unit] at this
  exact one_ne_zero_of_two_le (hL μ) this

omit [∀ μ, NeZero (L μ)] in
theorem unit_injective (hL : ∀ μ, 2 ≤ L μ) {μ ν : Fin D} (h : unit L μ = unit L ν) : μ = ν := by
  by_contra hne
  have := congrFun h μ
  simp [unit, hne] at this
  exact one_ne_zero_of_two_le (hL μ) this

omit [∀ μ, NeZero (L μ)] in
theorem unit_add_unit_ne_zero (hL : ∀ μ, 3 ≤ L μ) (μ ν : Fin D) : unit L μ + unit L ν ≠ 0 := by
  intro h
  have := congrFun h μ
  by_cases hμν : ν = μ
  · subst hμν
    simp only [unit, Pi.add_apply, Pi.single_eq_same, Pi.zero_apply] at this
    exact two_ne_zero_of_three_le (hL ν) (by rw [← this]; norm_num)
  · simp [unit, Ne.symm hμν] at this
    exact one_ne_zero_of_two_le (by have := hL μ; omega) this

theorem exists_perm_ne (hD : 2 ≤ D) : ∃ σ : Equiv.Perm (Fin D), ∀ μ, σ μ ≠ μ := by
  refine ⟨finRotate D, fun μ ↦ ?_⟩
  rw [← Equiv.Perm.mem_support, support_finRotate_of_le hD]
  exact mem_univ μ

/-! ### The lower bound -/

private theorem sum_comp_add (f : Site L → ℕ) (a : Site L) : ∑ n, f (n + a) = ∑ n, f n :=
  Equiv.sum_comp (Equiv.addRight a) f

/-- The inequality of one plaquette: `2v + 2Dl ≥ (2D + 3)d + (d mod 2)`. Source:
arXiv:2608.00165v1, `appendices/A.tex`, lines 104–134 (there for `D = 2`). -/
private theorem plaquette_ineq (D d v l : ℕ) (hD : 1 ≤ D) (h₁ : 4 * d ≤ 2 * v + l) (h₂ : d ≤ l) :
    (2 * D + 3) * d + d % 2 ≤ 2 * v + 2 * D * l := by
  have h₃ : (2 * D + 3) * d ≤ 2 * v + 2 * D * l := by nlinarith
  have h₄ : (2 * D + 3) * d = 2 * (D * d + d) + d := by ring
  have h₅ : 2 * v + 2 * D * l = 2 * (v + D * l) := by ring
  omega

/-- **The length bound in `D ≥ 2` dimensions.** If every nonzero codeword of the classical Gauss's
law code has weight at least `d`, then `8 n_out ≥ ((2D + 3) d + (d mod 2)) N`. For `D = 2` this is
the bound on `n_out` in the proof of arXiv:2608.00165v1, `sections/sec3.tex`, Theorem
`thm:optimal2D` (lines 429–445): `n_out ≥ 7dN/8`, `(7d+1)N/8` for odd `d` (`appendices/A.tex`,
lines 92–142); the theorem itself bounds the rate `k/n` of the concatenated quantum code. The
source leaves `D ≥ 3` unwritten (line 340). -/
theorem le_eight_mul_numBits (hD : 2 ≤ D) (hL : ∀ μ, 2 ≤ L μ) (hq : ∀ n μ, 0 < q n μ) {d : ℕ}
    (hd : IsDistanceAtLeast p q d) :
    ((2 * D + 3) * d + d % 2) * Fintype.card (Site L) ≤ 8 * numBits p q := by
  obtain ⟨σ, hσ⟩ := exists_perm_ne hD
  -- the one-link strings and the plaquettes
  have hlink : ∀ n μ, d ≤ p n + p (n + unit L μ) + q n μ := fun n μ ↦
    (hd _ (linkString_mem n μ) (lift_ne_zero_of_link (hq n μ)
      (by simp [linkDelta]))).trans (hammingNorm_linkString_le n μ)
  have hplaq : ∀ n μ, d ≤ q n μ + q (n + unit L μ) (σ μ) + q (n + unit L (σ μ)) μ +
      q n (σ μ) := by
    intro n μ
    refine (hd _ (plaquetteString_mem n μ (σ μ)) (lift_ne_zero_of_link (hq n μ) ?_)).trans
      (hammingNorm_plaquetteString_le n μ (σ μ))
    have h₂ : ¬ (n = n + unit L (σ μ)) := fun h ↦ add_unit_ne hL n (σ μ) h.symm
    have h₃ : ¬ (μ = σ μ) := fun h ↦ hσ μ h.symm
    simp [linkDelta, h₂, h₃]
  set v : Site L → Fin D → ℕ := fun n μ ↦
    p n + p (n + unit L μ) + p (n + unit L (σ μ)) + p (n + unit L μ + unit L (σ μ))
  set l : Site L → Fin D → ℕ := fun n μ ↦
    q n μ + q (n + unit L μ) (σ μ) + q (n + unit L (σ μ)) μ + q n (σ μ)
  have hpl : ∀ n μ, (2 * D + 3) * d + d % 2 ≤ 2 * v n μ + 2 * D * l n μ := by
    intro n μ
    refine plaquette_ineq D d _ _ (by omega) ?_ (hplaq n μ)
    have a₁ := hlink n μ
    have a₂ := hlink n (σ μ)
    have a₃ := hlink (n + unit L μ) (σ μ)
    have a₄ := hlink (n + unit L (σ μ)) μ
    rw [add_right_comm n (unit L (σ μ)) (unit L μ)] at a₄
    simp only [v, l]
    omega
  -- summing over all plaquettes
  have hsum := sum_le_sum fun n (_ : n ∈ univ) ↦ sum_le_sum fun μ (_ : μ ∈ univ) ↦ hpl n μ
  simp only [sum_const, card_univ, smul_eq_mul, Fintype.card_fin] at hsum
  have hv : ∑ n, ∑ μ, v n μ = D * (4 * ∑ n, p n) := by
    rw [sum_comm]
    have : ∀ μ, ∑ n, v n μ = 4 * ∑ n, p n := by
      intro μ
      have e := sum_comp_add (fun y ↦ p (y + unit L (σ μ))) (unit L μ)
      beta_reduce at e
      simp only [v, sum_add_distrib]
      rw [e, sum_comp_add p, sum_comp_add p]
      ring
    simp [this]
  have hl : ∑ n, ∑ μ, l n μ = 4 * ∑ n, ∑ μ, q n μ := by
    rw [sum_comm]
    have h₁ : ∀ μ, ∑ n, l n μ = 2 * ∑ n, q n μ + 2 * ∑ n, q n (σ μ) := by
      intro μ
      simp only [l, sum_add_distrib]
      rw [sum_comp_add (fun n ↦ q n (σ μ)), sum_comp_add (fun n ↦ q n μ)]
      ring
    have h₂ : ∑ μ, ∑ n, q n (σ μ) = ∑ μ, ∑ n, q n μ :=
      Equiv.sum_comp σ (fun μ ↦ ∑ n, q n μ)
    simp only [h₁, sum_add_distrib, ← mul_sum, h₂]
    rw [sum_comm]
    ring
  have htot : ∑ n, ∑ μ, (2 * v n μ + 2 * D * l n μ) = D * (8 * numBits p q) := by
    simp only [sum_add_distrib, ← mul_sum, hv, hl, numBits]
    ring
  rw [htot] at hsum
  have hD0 : 0 < D := by omega
  refine Nat.le_of_mul_le_mul_left ?_ hD0
  calc D * (((2 * D + 3) * d + d % 2) * Fintype.card (Site L))
      = Fintype.card (Site L) * (D * ((2 * D + 3) * d + d % 2)) := by ring
    _ ≤ D * (8 * numBits p q) := hsum

/-! ### Distance three -/

/-- Unit multiplicities, `p_n = 1`. -/
abbrev one₁ : Site L → ℕ := fun _ ↦ 1

/-- Unit multiplicities, `q_{n,μ} = 1`. -/
abbrev one₂ : Site L → Fin D → ℕ := fun _ _ ↦ 1

/-- The bits that enter the Gauss law at `m` in the uncopied code. -/
def IsAt (m : Site L) (β : Bit (one₁ (L := L)) one₂) : Prop :=
  β = siteBit m ⟨0, one_pos⟩ ∨
    ∃ κ, β = linkBit m κ ⟨0, one_pos⟩ ∨ β = linkBit (m - unit L κ) κ ⟨0, one_pos⟩

omit [∀ μ, NeZero (L μ)] in
theorem linkBit_one_inj {a b : Site L} {μ ν : Fin D} :
    (linkBit a μ ⟨0, one_pos⟩ : Bit (one₁ (L := L)) one₂) = linkBit b ν ⟨0, one_pos⟩ ↔
      a = b ∧ μ = ν := by
  constructor
  · intro h
    simp only [linkBit, Sum.inr.injEq, Sigma.mk.inj_iff, Prod.mk.injEq] at h
    exact h.1
  · rintro ⟨rfl, rfl⟩
    rfl

omit [∀ μ, NeZero (L μ)] in
theorem siteBit_ne_linkBit (a b : Site L) (μ : Fin D) :
    (siteBit a ⟨0, one_pos⟩ : Bit (one₁ (L := L)) one₂) ≠ linkBit b μ ⟨0, one_pos⟩ := by
  simp [siteBit, linkBit]

omit [∀ μ, NeZero (L μ)] in
theorem gauss_of_mem {x : Bit (one₁ (L := L)) one₂ → ZMod 2} (hx : x ∈ code one₁ one₂)
    (m : Site L) :
    x (siteBit m ⟨0, one_pos⟩) + ((∑ κ, x (linkBit m κ ⟨0, one_pos⟩)) +
      ∑ κ, x (linkBit (m - unit L κ) κ ⟨0, one_pos⟩)) = 0 := by
  rw [← sum_add_distrib]
  exact hx m ⟨0, one_pos⟩ (fun _ ↦ ⟨0, one_pos⟩) (fun _ ↦ ⟨0, one_pos⟩)

private theorem eq_one_of_ne_zero {a : ZMod 2} (h : a ≠ 0) : a = 1 := by
  fin_cases a
  · exact absurd rfl h
  · rfl

omit [∀ μ, NeZero (L μ)] in
/-- At the tail of a nonzero link another bit at the same site is nonzero. -/
theorem exists_at_tail (hL : ∀ μ, 2 ≤ L μ) {x : Bit (one₁ (L := L)) one₂ → ZMod 2}
    (hx : x ∈ code one₁ one₂) {a : Site L} {μ : Fin D}
    (h : x (linkBit a μ ⟨0, one_pos⟩) ≠ 0) :
    ∃ β, x β ≠ 0 ∧ β ≠ linkBit a μ ⟨0, one_pos⟩ ∧ IsAt a β := by
  by_contra hne
  push Not at hne
  have hs : x (siteBit a ⟨0, one_pos⟩) = 0 := by
    by_contra h'
    exact hne _ h' (siteBit_ne_linkBit _ _ _) (Or.inl rfl)
  have h₁ : ∑ κ, x (linkBit a κ ⟨0, one_pos⟩) = x (linkBit a μ ⟨0, one_pos⟩) := by
    refine sum_eq_single μ (fun κ _ hκ ↦ ?_) (by simp)
    by_contra h'
    exact hne _ h' (fun e ↦ hκ (linkBit_one_inj.1 e).2) (Or.inr ⟨κ, Or.inl rfl⟩)
  have h₂ : ∑ κ, x (linkBit (a - unit L κ) κ ⟨0, one_pos⟩) = 0 := by
    refine sum_eq_zero fun κ _ ↦ ?_
    by_contra h'
    refine hne _ h' (fun e ↦ ?_) (Or.inr ⟨κ, Or.inr rfl⟩)
    have e₁ := (linkBit_one_inj.1 e).1
    exact add_unit_ne hL (a - unit L κ) κ (by rw [sub_add_cancel]; exact e₁.symm)
  have := gauss_of_mem hx a
  rw [hs, h₁, h₂, eq_one_of_ne_zero h] at this
  exact absurd this (by decide)

omit [∀ μ, NeZero (L μ)] in
/-- At the head of a nonzero link another bit at the same site is nonzero. -/
theorem exists_at_head (hL : ∀ μ, 2 ≤ L μ) {x : Bit (one₁ (L := L)) one₂ → ZMod 2}
    (hx : x ∈ code one₁ one₂) {a : Site L} {μ : Fin D}
    (h : x (linkBit a μ ⟨0, one_pos⟩) ≠ 0) :
    ∃ β, x β ≠ 0 ∧ β ≠ linkBit a μ ⟨0, one_pos⟩ ∧ IsAt (a + unit L μ) β := by
  by_contra hne
  push Not at hne
  set b := a + unit L μ
  have hab : b ≠ a := add_unit_ne hL a μ
  have hs : x (siteBit b ⟨0, one_pos⟩) = 0 := by
    by_contra h'
    exact hne _ h' (siteBit_ne_linkBit _ _ _) (Or.inl rfl)
  have h₁ : ∑ κ, x (linkBit b κ ⟨0, one_pos⟩) = 0 := by
    refine sum_eq_zero fun κ _ ↦ ?_
    by_contra h'
    exact hne _ h' (fun e ↦ hab (linkBit_one_inj.1 e).1) (Or.inr ⟨κ, Or.inl rfl⟩)
  have h₂ : ∑ κ, x (linkBit (b - unit L κ) κ ⟨0, one_pos⟩) = x (linkBit a μ ⟨0, one_pos⟩) := by
    rw [sum_eq_single μ]
    · exact congrArg x (linkBit_one_inj.2 ⟨add_sub_cancel_right _ _, rfl⟩)
    · intro κ _ hκ
      by_contra h'
      exact hne _ h' (fun e ↦ hκ (linkBit_one_inj.1 e).2) (Or.inr ⟨κ, Or.inr rfl⟩)
    · simp
  have := gauss_of_mem hx b
  rw [hs, h₁, h₂, eq_one_of_ne_zero h] at this
  exact absurd this (by decide)

omit [∀ μ, NeZero (L μ)] in
/-- A bit at both ends of the link `(a, μ)` is that link, when every side has three sites. -/
theorem eq_of_isAt_isAt (hL : ∀ μ, 3 ≤ L μ) {a : Site L} {μ : Fin D}
    {β : Bit (one₁ (L := L)) one₂} (h₁ : IsAt a β) (h₂ : IsAt (a + unit L μ) β) :
    β = linkBit a μ ⟨0, one_pos⟩ := by
  have hL2 : ∀ μ, 2 ≤ L μ := fun μ ↦ by have := hL μ; omega
  have hab : a + unit L μ ≠ a := add_unit_ne hL2 a μ
  rcases h₁ with rfl | ⟨κ, rfl | rfl⟩ <;> rcases h₂ with h | ⟨κ', h | h⟩
  · exact absurd (by simpa [siteBit] using h) (Ne.symm hab)
  · exact absurd h (siteBit_ne_linkBit _ _ _)
  · exact absurd h (siteBit_ne_linkBit _ _ _)
  · exact absurd h.symm (siteBit_ne_linkBit _ _ _)
  · exact absurd (linkBit_one_inj.1 h).1 (Ne.symm hab)
  · obtain ⟨e₁, rfl⟩ := linkBit_one_inj.1 h
    have : unit L μ = unit L κ := by
      refine sub_eq_zero.1 ?_
      calc unit L μ - unit L κ = (a + unit L μ - unit L κ) - a := by abel
        _ = 0 := by rw [← e₁, sub_self]
    rw [unit_injective hL2 this]
  · exact absurd h.symm (siteBit_ne_linkBit _ _ _)
  · obtain ⟨e₁, rfl⟩ := linkBit_one_inj.1 h
    refine absurd ?_ (unit_add_unit_ne_zero hL μ κ)
    calc unit L μ + unit L κ = (a + unit L μ) - (a - unit L κ) := by abel
      _ = 0 := by rw [← e₁, sub_self]
  · obtain ⟨e₁, rfl⟩ := linkBit_one_inj.1 h
    exact absurd (sub_left_injective e₁) (Ne.symm hab)

/-- **The uncopied code has distance at least three** when every side has at least three sites.
Source: arXiv:2608.00165v1, `sections/sec3.tex`, line 110 and its footnote. -/
theorem isDistanceAtLeast_one_three (hL : ∀ μ, 3 ≤ L μ) :
    IsDistanceAtLeast (one₁ (L := L)) one₂ 3 := by
  have hL2 : ∀ μ, 2 ≤ L μ := fun μ ↦ by have := hL μ; omega
  intro x hx hx0
  -- a nonzero link
  obtain ⟨a, μ, ha⟩ : ∃ a μ, x (linkBit a μ ⟨0, one_pos⟩) ≠ 0 := by
    obtain ⟨β, hβ⟩ := Function.ne_iff.1 hx0
    rcases β with ⟨n, i⟩ | ⟨⟨n, μ⟩, j⟩
    · have hi : i = ⟨0, one_pos⟩ := Subsingleton.elim _ _
      subst hi
      have hg := gauss_of_mem hx n
      have hS : (∑ κ, x (linkBit n κ ⟨0, one_pos⟩)) +
          ∑ κ, x (linkBit (n - unit L κ) κ ⟨0, one_pos⟩) ≠ 0 := by
        intro h0
        rw [h0, add_zero] at hg
        exact hβ hg
      by_cases h1 : ∑ κ, x (linkBit n κ ⟨0, one_pos⟩) = 0
      · rw [h1, zero_add] at hS
        obtain ⟨κ, -, hκ⟩ := exists_ne_zero_of_sum_ne_zero hS
        exact ⟨_, κ, hκ⟩
      · obtain ⟨κ, -, hκ⟩ := exists_ne_zero_of_sum_ne_zero h1
        exact ⟨_, κ, hκ⟩
    · have hj : j = ⟨0, one_pos⟩ := Subsingleton.elim _ _
      subst hj
      exact ⟨n, μ, hβ⟩
  obtain ⟨β₁, hβ₁, hne₁, hat₁⟩ := exists_at_tail hL2 hx ha
  obtain ⟨β₂, hβ₂, hne₂, hat₂⟩ := exists_at_head hL2 hx ha
  have h₁₂ : β₁ ≠ β₂ := fun e ↦ hne₁ (eq_of_isAt_isAt hL hat₁ (e ▸ hat₂))
  have hsub : ({linkBit a μ ⟨0, one_pos⟩, β₁, β₂} : Finset _) ⊆ univ.filter fun i ↦ x i ≠ 0 := by
    intro i hi
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl | rfl <;> simpa
  have hcard := card_le_card hsub
  rw [card_insert_of_notMem (by
      simp only [mem_insert, mem_singleton, not_or]
      exact ⟨fun e ↦ hne₁ e.symm, fun e ↦ hne₂ e.symm⟩),
    card_pair h₁₂] at hcard
  exact hcard

/-- **Distance three.** Every code has `n_out ≥ (D + 1) N`, and the uncopied code (`p = q = 1`)
has distance exactly three and length `(D + 1) N` when every side has at least three sites: the
minimal length for `d = 3` is `(D + 1) N`. For `D = 2` this is the bound `n_out ≥ 3N` in
the case `d = 3` of the proof of arXiv:2608.00165v1, Theorem `thm:optimal2D` (`appendices/A.tex`,
lines 67–71). -/
theorem minimal_numBits_distance_three (hD : 0 < D) (hL : ∀ μ, 3 ≤ L μ) :
    (∀ (p : Site L → ℕ) (q : Site L → Fin D → ℕ), (∀ n, 0 < p n) → (∀ n μ, 0 < q n μ) →
      (D + 1) * Fintype.card (Site L) ≤ numBits p q) ∧
    HasDistance (one₁ (L := L)) one₂ 3 ∧
    numBits (one₁ (L := L)) one₂ = (D + 1) * Fintype.card (Site L) := by
  refine ⟨fun p q hp hq ↦ ?_, ⟨isDistanceAtLeast_one_three hL, ?_⟩, ?_⟩
  · have h₁ : Fintype.card (Site L) ≤ ∑ n, p n := by
      simpa using sum_le_sum fun n (_ : n ∈ univ) ↦ Nat.succ_le_of_lt (hp n)
    have h₂ : D * Fintype.card (Site L) ≤ ∑ n, ∑ μ, q n μ := by
      have := sum_le_sum fun n (_ : n ∈ univ) ↦ sum_le_sum fun μ (_ : μ ∈ univ) ↦
        Nat.succ_le_of_lt (hq n μ)
      simpa [mul_comm] using this
    simp only [numBits]
    nlinarith
  · have hL2 : ∀ μ, 2 ≤ L μ := fun μ ↦ by have := hL μ; omega
    set μ : Fin D := ⟨0, hD⟩
    have hne : linkString (p := one₁) (q := one₂) (0 : Site L) μ ≠ 0 :=
      lift_ne_zero_of_link (n := 0) (μ := μ) one_pos (by simp [linkDelta])
    refine ⟨_, linkString_mem 0 μ, hne, le_antisymm ?_ ?_⟩
    · exact (hammingNorm_linkString_le (p := one₁) (q := one₂) (0 : Site L) μ).trans
        (by norm_num)
    · exact isDistanceAtLeast_one_three hL _ (linkString_mem 0 μ) hne
  · simp [numBits, card_univ, Fintype.card_fin]
    ring

end GaussLawCode

end LGT
