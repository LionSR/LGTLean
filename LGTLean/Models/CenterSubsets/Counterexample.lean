/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.CenterSubsets.PhasePolynomial
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# A center subset with a negative weight

arXiv:1508.03522 conjectures that the weights of the center subsets of `SU(3)` configurations are
positive on every lattice (`CenterSubsetPositivity`). This is false on the `4 × 2 × 2` lattice.

In the counterexample all links are center elements: the temporal links are `1` and five spatial
links differ from `1` (`spatialExp`). On a direction of extent two the hopping between two neighbors
is `± (U - V†)` with two independent links `U, V`, so it vanishes for `V = U†`. Four hoppings
remain, one on each time slice, and they form a spiral around the time direction.

The weight is (`subsetWeight_eq`), with `X = e^{12 μ}` and mass zero,

`X⁴ + X⁻⁴ - 649 (X³ + X⁻³) - 512 (X² + X⁻²) + 27137 (X + X⁻¹) + 2579983`.

It is negative at `e^μ = 3/2` (`exists_subsetWeight_neg`).

*Proof.* The links are multiples of the identity, so the determinant is the cube of the determinant
of a matrix on the 16 sites, which has two blocks because the hopping changes the parity of a site.
The determinants of the blocks are Laurent polynomials in `e^μ` and the center phases with 17 terms.
The sum over the center elements keeps the monomials with exponents divisible by three; this is
evaluated in the kernel. A derivation by hand is in `docs/conjectures/center_subsets.md`.
-/

open Matrix Finset

namespace LGT.CenterSubsets

/-- The lattice `4 × 2 × 2`. -/
abbrev S422 : Type := Site 4 (fun _ : Fin 2 ↦ 2)

/-- The exponents of the spatial links, which are center elements. -/
def spatialExp (i : Fin 2) (x : S422) : ℕ :=
  if i = 0 then
    if x.1 = 0 ∧ x.2 1 = 0 then 2 else if x.1 = 2 ∧ x.2 0 = 1 ∧ x.2 1 = 1 then 1 else 0
  else
    if x.1 = 1 ∧ x.2 0 = 1 ∧ x.2 1 = 0 then 2 else
      if x.1 = 3 ∧ x.2 0 = 0 ∧ x.2 1 = 1 then 2 else 0

/-- The spatial links of the counterexample. -/
noncomputable def spatialLink (i : Fin 2) (x : S422) : SU3 := centerElement (spatialExp i x)

/-! ### Reduction to one color -/

section Scalar

variable {Nt d : ℕ} [NeZero Nt] {N : Fin d → ℕ} [∀ i, NeZero (N i)]

/-- The Dirac matrix for one color, with center phases on the temporal links and the center elements
`ω^{E i x}` on the spatial links. -/
noncomputable def scalarDirac (E : Fin d → Site Nt N → ℕ) (μ : ℝ) (k : Site Nt N → Fin 3) :
    Matrix (Site Nt N) (Site Nt N) ℂ := fun x y ↦
  (if y = timeShift x then Complex.exp μ * timeSign x * cubeRoot ^ (k x : ℕ) else 0) -
    (if x = timeShift y then Complex.exp (-μ) * timeSign y * star (cubeRoot ^ (k y : ℕ)) else 0) +
    ∑ i, stagger i x * ((if y = spaceShift i x then cubeRoot ^ E i x else 0) -
      (if x = spaceShift i y then star (cubeRoot ^ E i y) else 0))

theorem dirac_center (E : Fin d → Site Nt N → ℕ) (μ : ℝ) (k : Site Nt N → Fin 3) :
    dirac (fun x ↦ centerElement (k x) * 1) (fun i x ↦ centerElement (E i x)) μ 0 =
      kroneckerMap (· * ·) (scalarDirac E μ k) (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
  have h1 (n : ℕ) (a b : Fin 3) : (centerElement n : Matrix (Fin 3) (Fin 3) ℂ) a b =
      cubeRoot ^ n * (1 : Matrix (Fin 3) (Fin 3) ℂ) a b := rfl
  have h2 (n : ℕ) (a b : Fin 3) : (centerElement n : Matrix (Fin 3) (Fin 3) ℂ)ᴴ a b =
      star (cubeRoot ^ n) * (1 : Matrix (Fin 3) (Fin 3) ℂ) a b := by
    rw [coe_centerElement, conjTranspose_smul, conjTranspose_one]
    rfl
  ext ⟨x, a⟩ ⟨y, b⟩
  rw [kroneckerMap_apply]
  simp only [dirac, scalarDirac, mul_one, h1, h2, Complex.ofReal_zero, mul_zero,
    ite_self, add_zero]
  generalize (1 : Matrix (Fin 3) (Fin 3) ℂ) a b = t
  rw [add_mul, sub_mul, sum_mul]
  congr 1
  · congr 1 <;> split_ifs <;> ring
  · refine sum_congr rfl fun i _ ↦ ?_
    rw [mul_assoc, sub_mul]
    congr 2 <;> split_ifs <;> ring

theorem det_dirac_center (E : Fin d → Site Nt N → ℕ) (μ : ℝ) (k : Site Nt N → Fin 3) :
    (dirac (fun x ↦ centerElement (k x) * 1) (fun i x ↦ centerElement (E i x)) μ 0).det =
      (scalarDirac E μ k).det ^ 3 := by
  rw [dirac_center, det_kronecker, det_one, one_pow, mul_one, Fintype.card_fin]

end Scalar

/-! ### The Dirac matrix as a matrix of polynomials -/

/-- The number of a site. -/
def siteIndex (x : S422) : ℕ := 4 * x.1.val + 2 * (x.2 0).val + (x.2 1).val

theorem siteIndex_lt (x : S422) : siteIndex x < 16 := by
  have h0 : (x.2 0).val < 2 := (x.2 0).isLt
  have h1 : (x.2 1).val < 2 := (x.2 1).isLt
  unfold siteIndex
  omega

/-- The monomial `c q^n z_x^a`. -/
def linkMono (c n a : ℤ) (x : S422) : Mono :=
  ⟨c, 0, n, (List.range 16).map fun j ↦ if j = siteIndex x then a else 0⟩

/-- The monomial `c ω^k`. -/
def rootMono (c : ℤ) (k : ℕ) : Mono :=
  if k % 3 = 0 then ⟨c, 0, 0, []⟩ else if k % 3 = 1 then ⟨0, c, 0, []⟩ else ⟨-c, -c, 0, []⟩

/-- An entry of the Dirac matrix as a polynomial. -/
def diracPoly (E : Fin 2 → S422 → ℕ) (x y : S422) : PPoly :=
  PPoly.collect ((if y = timeShift x then [linkMono (timeSign x) 1 1 x] else []) ++
    (if x = timeShift y then [linkMono (-timeSign y) (-1) (-1) y] else []) ++
    ((if y = spaceShift 0 x then [rootMono (stagger 0 x) (E 0 x)] else []) ++
      (if x = spaceShift 0 y then [rootMono (-stagger 0 x) (2 * E 0 y)] else [])) ++
    ((if y = spaceShift 1 x then [rootMono (stagger 1 x) (E 1 x)] else []) ++
      (if x = spaceShift 1 y then [rootMono (-stagger 1 x) (2 * E 1 y)] else [])))

/-- The site with a given number. -/
def siteEquiv : Fin 16 ≃ S422 where
  toFun j := (⟨j.val / 4, by omega⟩, ![⟨j.val / 2 % 2, by omega⟩, ⟨j.val % 2, by omega⟩])
  invFun x := ⟨siteIndex x, siteIndex_lt x⟩
  left_inv := by decide +kernel
  right_inv := by decide +kernel

theorem phase_range (z : ℕ → ℂ) (n : ℕ) (f : ℕ → ℤ) :
    phase z ((List.range n).map f) = ∏ j ∈ range n, z j ^ f j := by
  induction n generalizing z f with
  | zero => simp [phase]
  | succ n ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, phase, ih, prod_range_succ']
    exact mul_comm _ _

/-- The phases of a configuration of center elements. -/
noncomputable def sitePhase (k : S422 → Fin 3) : ℕ → ℂ := PPoly.centerPhase fun j ↦ k (siteEquiv j)

theorem sitePhase_siteIndex (k : S422 → Fin 3) (x : S422) :
    sitePhase k (siteIndex x) = cubeRoot ^ (k x : ℕ) := by
  have h := siteIndex_lt x
  rw [sitePhase, PPoly.centerPhase_of_lt _ h]
  congr 3
  exact siteEquiv.right_inv x

theorem eval_linkMono (q : ℂ) (k : S422 → Fin 3) (c n a : ℤ) (x : S422) :
    (linkMono c n a x).eval q (sitePhase k) = c * q ^ n * (cubeRoot ^ (k x : ℕ)) ^ a := by
  have h := siteIndex_lt x
  rw [linkMono, Mono.eval, phase_range, prod_eq_single_of_mem (siteIndex x) (mem_range.mpr h),
    ite_eq_left rfl, sitePhase_siteIndex]
  · simp
  · intro j _ hj
    rw [ite_eq_right hj, zpow_zero]

theorem eval_rootMono (q : ℂ) (z : ℕ → ℂ) (c : ℤ) (k : ℕ) :
    (rootMono c k).eval q z = c * cubeRoot ^ k := by
  have h : cubeRoot ^ k = cubeRoot ^ (k % 3) := by
    conv_lhs => rw [← Nat.mod_add_div k 3]
    rw [pow_add, pow_mul, cubeRoot_pow_three, one_pow, mul_one]
  have h3 : k % 3 < 3 := Nat.mod_lt _ (by norm_num)
  rw [h, rootMono]
  generalize k % 3 = r at h3
  interval_cases r <;> simp [Mono.eval, phase]
  linear_combination (-(c : ℂ)) * cubeRoot_sq

theorem star_cubeRoot_pow (k : ℕ) : star (cubeRoot ^ k) = cubeRoot ^ (2 * k) := by
  have h : cubeRoot⁻¹ = cubeRoot ^ 2 := by
    refine inv_eq_of_mul_eq_one_right ?_
    rw [← pow_succ']
    exact cubeRoot_pow_three
  rw [star_pow, star_cubeRoot, h, ← pow_mul]

theorem eval_diracPoly (E : Fin 2 → S422 → ℕ) (μ : ℝ) (k : S422 → Fin 3) (x y : S422) :
    (diracPoly E x y).eval (Complex.exp μ) (sitePhase k) = scalarDirac E μ k x y := by
  have h1 (p : Prop) [Decidable p] (m : Mono) (q : ℂ) (z : ℕ → ℂ) :
      PPoly.eval q z (if p then [m] else []) = if p then m.eval q z else 0 := by
    split_ifs <;> simp
  have h2 (j : S422) : star (cubeRoot ^ (k j : ℕ)) = (cubeRoot ^ (k j : ℕ)) ^ (-1 : ℤ) := by
    rw [star_pow, star_cubeRoot, _root_.zpow_neg_one, inv_pow]
  rw [diracPoly, PPoly.eval_collect, scalarDirac, Fin.sum_univ_two]
  simp only [PPoly.eval_append, h1, eval_linkMono, eval_rootMono,
    star_cubeRoot_pow (E _ _), h2, zpow_one, _root_.zpow_neg_one, Complex.exp_neg]
  push_cast
  split_ifs <;> ring

/-! ### The two blocks -/

/-- The even sites. -/
def evenSite (j : Fin 8) : S422 :=
  (⟨j.val / 2, by omega⟩, ![⟨j.val % 2, by omega⟩, ⟨(j.val / 2 + j.val) % 2, by omega⟩])

/-- The odd sites. -/
def oddSite (j : Fin 8) : S422 :=
  (⟨j.val / 2, by omega⟩, ![⟨j.val % 2, by omega⟩, ⟨(j.val / 2 + j.val + 1) % 2, by omega⟩])

/-- The sites, even and odd. -/
def blockEquiv : Fin 8 ⊕ Fin 8 ≃ S422 where
  toFun := Sum.elim evenSite oddSite
  invFun x :=
    let j : Fin 8 := ⟨2 * x.1.val + (x.2 0).val, by
      have h0 : (x.2 0).val < 2 := (x.2 0).isLt
      omega⟩
    if (x.1.val + (x.2 0).val + (x.2 1).val) % 2 = 0 then .inl j else .inr j
  left_inv := by decide +kernel
  right_inv := by decide +kernel

/-- The determinant of a matrix with two off-diagonal blocks of size eight. -/
theorem det_offDiagonal (A B : Matrix (Fin 8) (Fin 8) ℂ) :
    (fromBlocks 0 A B 0).det = A.det * B.det := by
  have hJ : (fromBlocks 0 1 1 0 : Matrix (Fin 8 ⊕ Fin 8) (Fin 8 ⊕ Fin 8) ℂ).det = 1 := by
    have h1 : (fromBlocks 1 1 0 1 : Matrix (Fin 8 ⊕ Fin 8) (Fin 8 ⊕ Fin 8) ℂ) *
        fromBlocks 0 1 1 0 = fromBlocks 1 1 1 0 := by
      rw [fromBlocks_multiply]; simp
    have h2 := congrArg Matrix.det h1
    rw [det_mul, det_fromBlocks_zero₂₁, det_fromBlocks_one₁₁, det_one, one_mul, one_mul] at h2
    rw [h2, mul_one, zero_sub, det_neg, det_one, Fintype.card_fin]
    norm_num
  have h : (fromBlocks 0 A B 0 : Matrix (Fin 8 ⊕ Fin 8) (Fin 8 ⊕ Fin 8) ℂ) =
      fromBlocks A 0 0 B * fromBlocks 0 1 1 0 := by
    rw [fromBlocks_multiply]; simp
  rw [h, det_mul, hJ, det_fromBlocks_zero₂₁, mul_one]

/-- The determinant of the block from odd to even sites. -/
def evenPoly (E : Fin 2 → S422 → ℕ) : PPoly :=
  PPoly.collect (PPoly.det 8 fun i j ↦ diracPoly E (evenSite i) (oddSite j))

/-- The determinant of the block from even to odd sites. -/
def oddPoly (E : Fin 2 → S422 → ℕ) : PPoly :=
  PPoly.collect (PPoly.det 8 fun i j ↦ diracPoly E (oddSite i) (evenSite j))

/-- Two sites of the same parity are not neighbors. -/
theorem not_neighbor : ∀ s : Bool, ∀ i j, let f := if s then evenSite else oddSite
    f j ≠ timeShift (f i) ∧ ∀ l : Fin 2, f j ≠ spaceShift l (f i) := by decide +kernel

theorem diracPoly_even (E : Fin 2 → S422 → ℕ) (i j : Fin 8) :
    diracPoly E (evenSite i) (evenSite j) = [] := by
  have h := not_neighbor true i j
  have h' := not_neighbor true j i
  simp only [ite_true] at h h'
  simp only [diracPoly, h.1, h'.1, h.2, h'.2, ite_false, List.append_nil]
  rfl

theorem diracPoly_odd (E : Fin 2 → S422 → ℕ) (i j : Fin 8) :
    diracPoly E (oddSite i) (oddSite j) = [] := by
  have h := not_neighbor false i j
  have h' := not_neighbor false j i
  simp only [Bool.false_eq_true, ite_false] at h h'
  simp only [diracPoly, h.1, h'.1, h.2, h'.2, ite_false, List.append_nil]
  rfl

theorem det_scalarDirac (E : Fin 2 → S422 → ℕ) (μ : ℝ) (k : S422 → Fin 3) :
    (scalarDirac E μ k).det =
      (evenPoly E).eval (Complex.exp μ) (sitePhase k) *
        (oddPoly E).eval (Complex.exp μ) (sitePhase k) := by
  have hq := Complex.exp_ne_zero μ
  have hz : ∀ j, sitePhase k j ≠ 0 := PPoly.centerPhase_ne_zero _
  rw [evenPoly, oddPoly, PPoly.eval_collect, PPoly.eval_collect, PPoly.eval_det hq hz,
    PPoly.eval_det hq hz, ← det_offDiagonal, ← det_submatrix_equiv_self blockEquiv]
  congr 1
  ext i j
  rcases i with i | i <;> rcases j with j | j
  · simp [blockEquiv, ← eval_diracPoly, diracPoly_even]
  · simp [blockEquiv, eval_diracPoly]
  · simp [blockEquiv, eval_diracPoly]
  · simp [blockEquiv, ← eval_diracPoly, diracPoly_odd]

/-! ### The sum over the center elements -/

/-- The cube of a polynomial with the exponents reduced modulo three. -/
def cube (P : PPoly) : PPoly :=
  PPoly.collect (PPoly.reduce (PPoly.mul (PPoly.collect (PPoly.mul P P)) P))

theorem eval_cube {q : ℂ} (hq : q ≠ 0) (k : S422 → Fin 3) (P : PPoly) :
    (cube P).eval q (sitePhase k) = P.eval q (sitePhase k) ^ 3 := by
  have hz : ∀ j, sitePhase k j ≠ 0 := PPoly.centerPhase_ne_zero _
  have hz3 : ∀ j, sitePhase k j ^ (3 : ℤ) = 1 := PPoly.centerPhase_zpow_three _
  rw [cube, PPoly.eval_collect, PPoly.eval_reduce q hz3,
    PPoly.eval_mul hq hz, PPoly.eval_collect, PPoly.eval_mul hq hz]
  ring

/-- The weight as a polynomial in `e^μ`. -/
def weightPoly : PPoly :=
  [⟨1, 0, -48, []⟩, ⟨-649, 0, -36, []⟩, ⟨-512, 0, -24, []⟩, ⟨27137, 0, -12, []⟩,
    ⟨2579983, 0, 0, []⟩, ⟨27137, 0, 12, []⟩, ⟨-512, 0, 24, []⟩, ⟨-649, 0, 36, []⟩,
    ⟨1, 0, 48, []⟩]

theorem length_addExp {l l' : List ℤ} {n : ℕ} (h : l.length = n) (h' : l'.length = n) :
    (addExp l l').length = n := by
  induction l generalizing l' n with
  | nil => simpa [addExp] using h'
  | cons a l ih =>
    cases l' with
    | nil => simpa [addExp] using h
    | cons b l' =>
      subst h
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h'
      rw [addExp, List.length_cons, List.length_cons, ih rfl h']

/-- **The sum over the center elements** for given spatial links, from the evaluation of the neutral
part in the kernel. -/
theorem sum_det_scalarDirac (E : Fin 2 → S422 → ℕ) (W : PPoly)
    (hK : (∀ m ∈ cube (evenPoly E), m.e.length = 16) ∧ (∀ m ∈ cube (oddPoly E), m.e.length = 16) ∧
      PPoly.collect (PPoly.neutralPart (cube (evenPoly E)) (cube (oddPoly E)) ++
        PPoly.smul (-1) W) = []) (μ : ℝ) :
    ∑ k : S422 → Fin 3, (scalarDirac E μ k).det ^ 3 = 3 ^ 16 * W.eval (Complex.exp μ) 1 := by
  have hq := Complex.exp_ne_zero μ
  have h1 (k : S422 → Fin 3) : (scalarDirac E μ k).det ^ 3 =
      (cube (evenPoly E)).eval (Complex.exp μ) (sitePhase k) *
        (cube (oddPoly E)).eval (Complex.exp μ) (sitePhase k) := by
    rw [det_scalarDirac, eval_cube hq, eval_cube hq, mul_pow]
  simp only [h1]
  obtain ⟨hP, hQ, hK⟩ := hK
  have h2 := PPoly.sum_eval_mul hq 16 (cube (evenPoly E)) (cube (oddPoly E))
    (fun m hm n hn ↦ length_addExp (hP m hm) (hQ n hn)) 1
  have h3 := congrArg (PPoly.eval (Complex.exp μ) 1) hK
  rw [PPoly.eval_collect, PPoly.eval_append, PPoly.eval_smul, PPoly.eval_nil] at h3
  push_cast at h3
  rw [show W.eval (Complex.exp μ) 1 = PPoly.eval (Complex.exp μ) 1
    (PPoly.neutralPart (cube (evenPoly E)) (cube (oddPoly E))) by linear_combination -h3, ← h2]
  exact (Equiv.arrowCongr siteEquiv.symm (Equiv.refl (Fin 3))).sum_comp fun k ↦
    (cube (evenPoly E)).eval (Complex.exp μ) (PPoly.centerPhase k) *
      (cube (oddPoly E)).eval (Complex.exp μ) (PPoly.centerPhase k)

/-- The evaluation in the kernel for the links of the counterexample. -/
theorem neutralPart_cube :
    (∀ m ∈ cube (evenPoly spatialExp), m.e.length = 16) ∧
      (∀ m ∈ cube (oddPoly spatialExp), m.e.length = 16) ∧
      PPoly.collect (PPoly.neutralPart (cube (evenPoly spatialExp)) (cube (oddPoly spatialExp)) ++
        PPoly.smul (-1) weightPoly) = [] := by
  decide +kernel

/-! ### The weight -/

/-- The polynomial of the weight, in `e^μ`. -/
noncomputable def weightReal (μ : ℝ) : ℝ :=
  Real.exp (48 * μ) + Real.exp (-(48 * μ)) - 649 * (Real.exp (36 * μ) + Real.exp (-(36 * μ))) -
    512 * (Real.exp (24 * μ) + Real.exp (-(24 * μ))) +
      27137 * (Real.exp (12 * μ) + Real.exp (-(12 * μ))) + 2579983

theorem sum_det_scalarDirac_spatialExp (μ : ℝ) :
    ∑ k : S422 → Fin 3, (scalarDirac spatialExp μ k).det ^ 3 = 3 ^ 16 * (weightReal μ : ℂ) := by
  have h4 (n : ℤ) : Complex.exp μ ^ n = Complex.exp (n * μ) := (Complex.exp_int_mul _ _).symm
  rw [sum_det_scalarDirac _ _ neutralPart_cube, weightReal]
  simp only [weightPoly, PPoly.eval_cons, PPoly.eval_nil, Mono.eval, phase, h4]
  push_cast
  simp only [neg_mul, zero_mul, Complex.exp_zero]
  ring

theorem card_S422 : Fintype.card S422 = 16 := by
  rw [Fintype.card_congr siteEquiv.symm, Fintype.card_fin]

/-- **The weight of the subset** as a function of the chemical potential, at mass zero. -/
theorem subsetWeight_eq (μ : ℝ) :
    subsetWeight (fun _ : S422 ↦ 1) spatialLink μ 0 =
      ((Real.exp (48 * μ) + Real.exp (-(48 * μ)) -
        649 * (Real.exp (36 * μ) + Real.exp (-(36 * μ))) -
        512 * (Real.exp (24 * μ) + Real.exp (-(24 * μ))) +
        27137 * (Real.exp (12 * μ) + Real.exp (-(12 * μ))) + 2579983 : ℝ) : ℂ) := by
  have h (k : S422 → Fin 3) := det_dirac_center spatialExp μ k
  unfold subsetWeight spatialLink
  simp only [h]
  rw [sum_det_scalarDirac_spatialExp, card_S422, ← mul_assoc, one_div,
    inv_mul_cancel₀ (by norm_num), one_mul, weightReal]

theorem weightReal_neg : weightReal (Real.log (3 / 2)) < 0 := by
  have h (n : ℕ) : Real.exp (n * Real.log (3 / 2)) = (3 / 2) ^ n := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  have h48 := h 48
  have h36 := h 36
  have h24 := h 24
  have h12 := h 12
  push_cast at h48 h36 h24 h12
  rw [weightReal, Real.exp_neg, Real.exp_neg, Real.exp_neg, Real.exp_neg, h48, h36, h24, h12]
  norm_num

/-- **The weight is negative** at `e^μ = 3/2` and mass zero. -/
theorem exists_subsetWeight_neg :
    ∃ r : ℝ, r < 0 ∧ subsetWeight (fun _ : S422 ↦ 1) spatialLink (Real.log (3 / 2)) 0 = r :=
  ⟨_, weightReal_neg, subsetWeight_eq _⟩

/-- One negative weight contradicts the conjecture. The lattice is general here, since the
elaborator unfolds the determinant on a concrete one. -/
private theorem not_centerSubsetPositivity_of_neg {Nt d : ℕ} [NeZero Nt] (N : Fin d → ℕ)
    [∀ i, NeZero (N i)] (hNt : Even Nt) (hN : ∀ i, Even (N i)) {U₀ : Site Nt N → SU3}
    {U : Fin d → Site Nt N → SU3} {μ m r : ℝ} (hr : r < 0) (h1 : subsetWeight U₀ U μ m = r) :
    ¬ CenterSubsetPositivity := by
  intro h
  have h2 := h Nt d N hNt hN U₀ U μ m
  rw [h1, Complex.ofReal_re] at h2
  exact lt_asymm hr h2

/-- **The conjecture of arXiv:1508.03522 is false**: the weights of the center subsets are not
positive on all lattices. -/
theorem not_centerSubsetPositivity : ¬ CenterSubsetPositivity := by
  obtain ⟨r, hr, h1⟩ := exists_subsetWeight_neg
  exact not_centerSubsetPositivity_of_neg _ ⟨2, rfl⟩ (fun _ ↦ ⟨1, rfl⟩) hr h1

end LGT.CenterSubsets
