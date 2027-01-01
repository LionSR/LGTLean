/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.Digital.FockExp
import LGTLean.Reduction.Digital.Plaquette
import LGTLean.Reduction.Digital.ZNFourier
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import QICLean.Algebra.Combinatorics.HypercubePhasePotential

/-!
# Digital simulation of a dihedral lattice gauge theory in three dimensions

Bender, Zohar, Farace and Cirac (arXiv:1804.02082, lines 634–1011) implement the gauge theory of the
dihedral group `D_N`, `N` odd, on the cubic lattice, in detail for `D_3`. A link and a control are
an `N`-level and a two-level atom, `|p, m⟩ = |p⟩ ⊗ |m⟩` for the group element `R^p S^m`, and every
interaction of the algorithm of `LGTLean/Reduction/Digital/HypercubicStep.lean` is to be built from
interactions of two atoms. This file proves the decompositions.

* **The isometry.** The interaction `𝒰 = Σ_g |g⟩⟨g| ⊗ Θ_g` of a link with a control is a product of
  three interactions of two atoms: the shift of the control's `p̃` by `p`, the inversion of `p̃`
  controlled by `m`, and the shift of `m̃` by `m`
  (`LGT.DihedralDigital.ctrlMul_eq_mul_mul`). Shifts are phases after a Fourier transform.
* **The magnetic term.** `Tr(Ũ + Ũ†) = 2 (P̃ + P̃†)(1 - m̂)`, which for `N = 3` is
  `2 (3 Ñ_0 - 1) Ñ_↑`: an interaction of the two atoms of the control and a term of one atom
  (`LGT.DihedralDigital.exp_magneticControl`).
* **The gauge–matter term.** The rotation of the two fermions by `U = e^{2πi p̂ σ_z/N} σ_x^{m̂}` is
  a phase `e^{(2πi/N) p (n_1 - n_2)}` followed by `(V_H e^{iπ n_2} V_H)^m`, with `V_H` a Hadamard
  rotation of the fermions (`LGT.DihedralDigital.secondQ_rep`,
  `LGT.DihedralDigital.map_secondQ_reflection`).
* **The electric term.** The operator `Σ_j (dim j/2N) f(j) Tr(D^j(g) D^j(g')†)` is
  `(f_t - f_s) |l = 0⟩⟨l = 0| ⊗ (1 + σ_x)/2 + Σ_l f_l |l⟩⟨l| ⊗ 1`
  (`LGT.DihedralDigital.electric_eq`), and its two-atom term is a Hadamard-conjugated interaction
  `N_0 N_↑` (`LGT.DihedralDigital.exp_electric`).

**Corrected (false-source, plaquette isometry of `D_3`):** the source builds the interaction of a
link with the control from the shifts `Q̃_3^p Q̃_2^m` alone (equations before and after
`groupimplement`, lines 777–789). On `|ẽ⟩` they agree with `Θ_g`, so one link gives the right
isometry. For a plaquette they act one after the other and give
`|p_1 + p_2 - p_3 - p_4, m_1 + m_2 - m_3 - m_4⟩`, the product in `ℤ_3 × ℤ_2`, instead of
`|g_1 g_2 g_3⁻¹ g_4⁻¹⟩` (`LGT.DihedralDigital.shiftGate_plaquette`); the traces differ
(`LGT.DihedralDigital.exists_trace_plaquette_ne`), so the sequence does not implement `H_B`. The
inversion of `p̃` controlled by `m` repairs it and is again an interaction of two atoms.

**Local fix (electric term):** the sum over the two-dimensional representations runs over
`k = 1, …, (N - 1)/2`, not to `N - 1` (`Trace2`); the `ℤ_3` energy is `1 - P - P† = 2 - 3 N_0`, not
`Σ_{m_F} (1 + |m_F|) N_{m_F} = 2 - N_0`; and the local operation `𝒱_2` is `e^{i(λ f_r τ/2) N_0}`,
not with `N_{1/2}`. All three and the plaquette isometry are documented in
`docs/paper-gaps/bzfc18_d3_implementation.tex`.

## Main definitions

* `LGT.DihedralDigital.elem` — the element `R^p S^m`.
* `LGT.DihedralDigital.rep` — the representation `D^k(p, m) = e^{2πi k p σ_z/N} σ_x^m`.
* `LGT.DihedralDigital.controlledPerm` — a permutation of the control's states controlled by the
  state of the link.

## Main results

* `LGT.DihedralDigital.ctrlMul_eq_mul_mul`, `LGT.DihedralDigital.zmodShift_pow_eq` — the isometry
  from interactions of two atoms.
* `LGT.DihedralDigital.shiftGate_plaquette`, `LGT.DihedralDigital.exists_trace_plaquette_ne` — the
  sequence of the source and the counterexample.
* `LGT.DihedralDigital.exp_magneticControl`, `LGT.DihedralDigital.map_secondQ_rotation`,
  `LGT.DihedralDigital.map_secondQ_reflection`, `LGT.DihedralDigital.electric_eq`,
  `LGT.DihedralDigital.exp_electric`.
-/

open Matrix ZMod
open scoped Kronecker ComplexConjugate

noncomputable section

namespace LGT

namespace DihedralDigital

open Digital FermionFock

/-! ### The group and its representations -/

section Group

variable {N : ℕ}

/-- The inversion `p ↦ (-1)^m p`. -/
def flip (m : ZMod 2) : Equiv.Perm (ZMod N) :=
  if m = 0 then 1 else Equiv.neg _

theorem flip_zero : flip (N := N) 0 = 1 :=
  ite_eq_left rfl

theorem flip_one : flip (N := N) 1 = Equiv.neg _ :=
  ite_eq_right (by decide)

variable (N) in
/-- **The states of the two atoms and the group elements**: `(p, m) ↦ R^p S^m`. Source:
arXiv:1804.02082, lines 637–639. -/
def elem : ZMod N × ZMod 2 ≃ DihedralGroup N where
  toFun x := if x.2 = 0 then .r x.1 else .sr (-x.1)
  invFun
    | .r p => (p, 0)
    | .sr p => (-p, 1)
  left_inv := by
    rintro ⟨p, m⟩
    rcases Hypercube.zmod_two_eq_zero_or_one m with rfl | rfl <;> simp
  right_inv := by
    rintro (p | p) <;> simp

@[simp] theorem elem_zero (p : ZMod N) : elem N (p, 0) = .r p :=
  rfl

@[simp] theorem elem_one (p : ZMod N) : elem N (p, 1) = .sr (-p) :=
  rfl

/-- **`(p, m)(r, n) = (p + (-1)^m r, m + n)`.** Source: arXiv:1804.02082, appendix A. -/
theorem elem_mul (p r : ZMod N) (m n : ZMod 2) :
    elem N (p, m) * elem N (r, n) = elem N (p + flip m r, m + n) := by
  rcases Hypercube.zmod_two_eq_zero_or_one m with rfl | rfl <;> rcases
    Hypercube.zmod_two_eq_zero_or_one n with rfl | rfl
  · simp [flip_zero]
  · simp [flip_zero, sub_eq_add_neg, add_comm]
  · simp [flip_one]
    ring
  · have h : (1 + 1 : ZMod 2) = 0 := by decide
    simp [flip_one, h]
    ring

variable [NeZero N]

/-- **The two-dimensional representations** `D^k(p, m) = e^{2πi k p σ_z/N} σ_x^m`. Source:
arXiv:1804.02082, line 640 and the table of appendix A (lines 1044–1053). -/
def rep (k : ZMod N) : DihedralGroup N →* Matrix (Fin 2) (Fin 2) ℂ where
  toFun
    | .r i => !![stdAddChar (k * i), 0; 0, stdAddChar (-(k * i))]
    | .sr i => !![0, stdAddChar (-(k * i)); stdAddChar (k * i), 0]
  map_one' := by
    change !![stdAddChar (k * 0), 0; 0, stdAddChar (-(k * 0))] = _
    simp [Matrix.one_fin_two]
  map_mul' := by
    rintro (i | i) (j | j)
    all_goals
      simp only [DihedralGroup.r_mul_r, DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r,
        DihedralGroup.sr_mul_sr, Matrix.mul_fin_two, mul_zero, zero_mul, add_zero, zero_add,
        mul_add, mul_sub, neg_add, neg_sub, AddChar.map_add_eq_mul, AddChar.map_sub_eq_div,
        AddChar.map_neg_eq_inv, div_eq_mul_inv]
    all_goals
      ext a b
      fin_cases a <;> fin_cases b <;> simp [mul_comm]

theorem rep_r (k i : ZMod N) :
    rep k (.r i) = !![stdAddChar (k * i), 0; 0, stdAddChar (-(k * i))] :=
  rfl

theorem rep_sr (k i : ZMod N) :
    rep k (.sr i) = !![0, stdAddChar (-(k * i)); stdAddChar (k * i), 0] :=
  rfl

/-- `U = e^{2πi k p̂ σ_z/N} σ_x^{m̂}`: a rotation followed by a reflection that does not depend on
`p`. Source: arXiv:1804.02082, line 640. -/
theorem rep_elem (k p : ZMod N) (m : ZMod 2) :
    rep k (elem N (p, m)) =
      !![stdAddChar (k * p), 0; 0, stdAddChar (-(k * p))] * !![0, 1; 1, 0] ^ m.val := by
  rcases Hypercube.zmod_two_eq_zero_or_one m with rfl | rfl
  · simp [rep_r]
  · simp [rep_sr, ZMod.val_one]

/-- The trace vanishes on the reflections. -/
theorem trace_rep_elem (k p : ZMod N) (m : ZMod 2) :
    (rep k (elem N (p, m))).trace =
      if m = 0 then stdAddChar (k * p) + stdAddChar (-(k * p)) else 0 := by
  rcases Hypercube.zmod_two_eq_zero_or_one m with rfl | rfl
  · simp [rep_r, Matrix.trace_fin_two]
  · simp [rep_sr, Matrix.trace_fin_two]

/-- The trace of `D^k` is real. -/
theorem trace_rep_inv (k : ZMod N) (g : DihedralGroup N) :
    (rep k g⁻¹).trace = (rep k g).trace := by
  rcases g with i | i
  · simp [rep_r, Matrix.trace_fin_two, add_comm]
  · simp

/-- `e^{2πi p/3} + e^{-2πi p/3} = 3 δ_{p0} - 1`. Source: arXiv:1804.02082, line 798. -/
theorem stdAddChar_three (p : ZMod 3) :
    (stdAddChar p : ℂ) + stdAddChar (-p) = 3 * (if p = 0 then 1 else 0) - 1 := by
  have h := AddChar.sum_mulShift p (ZMod.isPrimitive_stdAddChar 3)
  have hs : ∑ x : ZMod 3, stdAddChar (x * p) =
      (stdAddChar (0 * p) : ℂ) + stdAddChar (1 * p) + stdAddChar (-1 * p) := by
    rw [show (Finset.univ : Finset (ZMod 3)) = {0, 1, -1} by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton, add_assoc]
  rw [hs, zero_mul, one_mul, neg_one_mul, AddChar.map_zero_eq_one, ZMod.card] at h
  split_ifs at h ⊢ <;> push_cast at h <;> linear_combination h

end Group

/-! ### The isometry from interactions of two atoms -/

section Isometry

variable {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- **A permutation of the states of the control controlled by the state of the link**:
`|x⟩|y⟩ ↦ |x⟩|π_x y⟩`. -/
def controlledPerm (π : X → Equiv.Perm Y) : Matrix (X × Y) (X × Y) ℂ :=
  of fun a b ↦ if a.1 = b.1 ∧ a.2 = π b.1 b.2 then 1 else 0

omit [Fintype X] [Fintype Y] in
theorem controlledPerm_apply (π : X → Equiv.Perm Y) (a b : X × Y) :
    controlledPerm π a b = if a.1 = b.1 ∧ a.2 = π b.1 b.2 then 1 else 0 :=
  rfl

theorem controlledPerm_mulVec_single (π : X → Equiv.Perm Y) (x : X) (y : Y) :
    controlledPerm π *ᵥ Pi.single (x, y) 1 = Pi.single (x, π x y) 1 := by
  ext ⟨x', y'⟩
  simp only [mulVec_single_one, col_apply, controlledPerm_apply, Pi.single_apply, Prod.mk.injEq]

theorem controlledPerm_mul (π π' : X → Equiv.Perm Y) :
    controlledPerm π * controlledPerm π' = controlledPerm (π * π') := by
  refine Matrix.ext_of_mulVec_single fun ⟨x, y⟩ ↦ ?_
  rw [← mulVec_mulVec]
  simp only [controlledPerm_mulVec_single]
  rfl

omit [Fintype X] [Fintype Y] in
theorem conjTranspose_controlledPerm (π : X → Equiv.Perm Y) :
    (controlledPerm π)ᴴ = controlledPerm π⁻¹ := by
  ext ⟨x, y⟩ ⟨x', y'⟩
  simp only [conjTranspose_apply, controlledPerm_apply, Pi.inv_apply, Equiv.Perm.eq_inv_iff_eq,
    apply_ite (star (R := ℂ)), star_one, star_zero]
  refine if_congr ⟨?_, ?_⟩ rfl rfl
  · rintro ⟨rfl, h⟩
    exact ⟨rfl, h.symm⟩
  · rintro ⟨rfl, h⟩
    exact ⟨rfl, h.symm⟩

variable {N : ℕ} [NeZero N]

/-- **The interaction of a link with a control is a product of three interactions of two atoms**:
for a link in the state `R^{p(x)} S^{m(x)}`, the translation `|h⟩ ↦ |g h⟩` of the control is the
shift of `m̃` by `m`, the inversion of `p̃` controlled by `m`, and the shift of `p̃` by `p`, in this
order. Source: arXiv:1804.02082, `groupstatorcreate` for `D_N`; the source has no controlled
inversion (`statorimp`, line 752, and `groupimplement`, line 778). -/
theorem ctrlMul_eq_mul_mul (p : X → ZMod N) (m : X → ZMod 2) :
    (ctrlMul ℂ fun x ↦ elem N (p x, m x)).submatrix
        (Prod.map id (elem N)) (Prod.map id (elem N)) =
      controlledPerm (fun x ↦ (Equiv.addLeft (p x)).prodCongr 1) *
        controlledPerm (fun x ↦ (flip (m x)).prodCongr 1) *
          controlledPerm fun x ↦ Equiv.prodCongr 1 (Equiv.addLeft (m x)) := by
  rw [controlledPerm_mul, controlledPerm_mul]
  ext ⟨x, r, n⟩ ⟨x', r', n'⟩
  simp only [submatrix_apply, ctrlMul_apply, controlledPerm_apply, Prod.map, id, elem_mul,
    EmbeddingLike.apply_eq_iff_eq]
  rfl

variable (N) in
/-- **The shift is a phase after a Fourier transform**: `Q^p = V† P^p V`, so that the controlled
shift is the interaction `e^{2πi p̂ p̃/N}` of two atoms between two operations on the control.
Source: arXiv:1804.02082, lines 756–765. -/
theorem zmodShift_pow_eq (p : ℕ) :
    zmodShift ℂ N ^ p = (zmodFourier N)ᴴ * zmodClock N ^ p * zmodFourier N := by
  induction p with
  | zero => rw [pow_zero, pow_zero, Matrix.mul_one, zmodFourier_conjTranspose_mul_self]
  | succ p ih =>
    rw [pow_succ, ih, pow_succ, Matrix.mul_assoc, zmodFourier_mul_zmodShift]
    simp only [Matrix.mul_assoc]

/-- The interaction `𝒰' = Σ_{p,m} |p, m⟩⟨p, m| ⊗ Q̃_N^p Q̃_2^m` of the source, conjugated with the
transformations `Ṽ`. Source: arXiv:1804.02082, lines 749–769. -/
def shiftGate (c : X → ZMod N × ZMod 2) :
    Matrix (X × (ZMod N × ZMod 2)) (X × (ZMod N × ZMod 2)) ℂ :=
  controlledPerm fun x ↦ Equiv.addLeft (c x)

/-- **For one link the interaction of the source gives the right isometry**: on the control's state
`|ẽ⟩ = |0̃, 0̃⟩` it gives `|p, m⟩`. Source: arXiv:1804.02082, line 752. -/
theorem shiftGate_mulVec (c : X → ZMod N × ZMod 2) (x : X) :
    shiftGate c *ᵥ Pi.single (x, 0) 1 = Pi.single (x, c x) 1 := by
  rw [shiftGate, controlledPerm_mulVec_single]
  simp

/-- **For a plaquette the sequence of the source multiplies in `ℤ_N × ℤ_2`**: the product
`𝒰'_1 𝒰'_2 𝒰'_3† 𝒰'_4†` sends the control from `|0̃, 0̃⟩` to `|c_1 + c_2 - c_3 - c_4⟩`, not to the
state of the holonomy `g_1 g_2 g_3⁻¹ g_4⁻¹`. Source: arXiv:1804.02082, line 784. -/
theorem shiftGate_plaquette (c₁ c₂ c₃ c₄ : X → ZMod N × ZMod 2) (x : X) :
    (shiftGate c₁ * shiftGate c₂ * (shiftGate c₃)ᴴ * (shiftGate c₄)ᴴ) *ᵥ Pi.single (x, 0) 1 =
      Pi.single (x, c₁ x + c₂ x - c₃ x - c₄ x) 1 := by
  simp only [shiftGate, conjTranspose_controlledPerm, controlledPerm_mul,
    controlledPerm_mulVec_single]
  congr 2
  simp only [Pi.mul_apply, Pi.inv_apply, Equiv.Perm.mul_apply, Equiv.Perm.inv_def,
    Equiv.addLeft_symm, Equiv.coe_addLeft]
  abel

/-- **The sequence of the source does not measure the trace of the plaquette of `D_3`**: there are
four links whose holonomy is a rotation by `2π/3`, of trace `-1`, while the product in `ℤ_3 × ℤ_2`
is the identity, of trace `2`. Source: arXiv:1804.02082, lines 781–789. -/
theorem exists_trace_plaquette_ne : ∃ c₁ c₂ c₃ c₄ : ZMod 3 × ZMod 2,
    (rep 1 (elem 3 c₁ * elem 3 c₂ * (elem 3 c₃)⁻¹ * (elem 3 c₄)⁻¹)).trace = -1 ∧
      (rep 1 (elem 3 (c₁ + c₂ - c₃ - c₄))).trace = 2 := by
  refine ⟨(0, 1), (1, 0), (0, 1), (1, 0), ?_, ?_⟩
  · have h : elem 3 (0, 1) * elem 3 (1, 0) * (elem 3 (0, 1))⁻¹ * (elem 3 (1, 0))⁻¹ =
        elem 3 (1, 0) := by decide
    rw [h, trace_rep_elem, ite_eq_left rfl, mul_one, stdAddChar_three]
    simp
  · have h : ((0, 1) + (1, 0) - (0, 1) - (1, 0) : ZMod 3 × ZMod 2) = (0, 0) := by decide
    rw [h, trace_rep_elem]
    norm_num

end Isometry

/-! ### The magnetic term -/

section Magnetic

variable {N : ℕ} [NeZero N]

variable (N) in
/-- The projection `N_0 = |0⟩⟨0|` onto the state `0` of an atom. -/
def zeroProj : Matrix (ZMod N) (ZMod N) ℂ :=
  diagonal (Pi.single 0 1)

theorem zeroProj_mul_self : zeroProj N * zeroProj N = zeroProj N := by
  rw [zeroProj, diagonal_mul_diagonal]
  congr 1
  funext i
  simp [Pi.single_apply]

/-- **The magnetic operator of the control** is `Tr(Ũ + Ũ†) = 2 (P̃ + P̃†) (1 - m̂)`. Source:
arXiv:1804.02082, lines 792–796. -/
theorem magneticControl_eq (k : ZMod N) :
    (magneticControl ℂ (rep k)).submatrix (elem N) (elem N) =
      diagonal fun x ↦ if x.2 = 0 then
        2 * ((stdAddChar (k * x.1) : ℂ) + stdAddChar (-(k * x.1))) else 0 := by
  rw [magneticControl, submatrix_diagonal_equiv]
  congr 1
  funext ⟨p, m⟩
  simp only [Function.comp_apply, trace_rep_inv, trace_rep_elem]
  split_ifs <;> ring

/-- For `N = 3` it is `2 (3 Ñ_0 - 1) Ñ_↑`, with `Ñ_↑` the projection onto the state `m = 0` of the
two-level atom. Source: arXiv:1804.02082, lines 798–803. -/
theorem magneticControl_three :
    (magneticControl ℂ (rep (1 : ZMod 3))).submatrix (elem 3) (elem 3) =
      (6 : ℂ) • (zeroProj 3 ⊗ₖ zeroProj 2) - (2 : ℂ) • (1 ⊗ₖ zeroProj 2) := by
  rw [magneticControl_eq, zeroProj, zeroProj, ← diagonal_one, diagonal_kronecker_diagonal,
    diagonal_kronecker_diagonal, ← diagonal_smul, ← diagonal_smul, diagonal_sub]
  congr 1
  funext ⟨p, m⟩
  simp only [one_mul, stdAddChar_three, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
  split_ifs <;> ring

/-- **The evolution of the control under the magnetic term** is a phase of the two-level atom and
an interaction `Ñ_0 Ñ_↑` of the two atoms of the control:
`e^{-iτH̃_B} = e^{2iλτ Ñ_↑} e^{-6iλτ Ñ_0 Ñ_↑}`, here with `z = -iλτ`. Source: arXiv:1804.02082,
lines 800–804. -/
theorem exp_magneticControl (z : ℂ) :
    NormedSpace.exp (z • (magneticControl ℂ (rep (1 : ZMod 3))).submatrix (elem 3) (elem 3)) =
      NormedSpace.exp (-(2 * z) • ((1 : Matrix (ZMod 3) (ZMod 3) ℂ) ⊗ₖ zeroProj 2)) *
        NormedSpace.exp ((6 * z) • (zeroProj 3 ⊗ₖ zeroProj 2)) := by
  have hc : Commute ((1 : Matrix (ZMod 3) (ZMod 3) ℂ) ⊗ₖ zeroProj 2)
      (zeroProj 3 ⊗ₖ zeroProj 2) := by
    rw [Commute, SemiconjBy, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul,
      Matrix.mul_one]
  rw [← Matrix.exp_add_of_commute _ _ ((hc.smul_left _).smul_right _), magneticControl_three]
  congr 1
  module

end Magnetic

/-! ### The gauge–matter term -/

section GaugeMatter

/-- The Hadamard rotation `V_H = (σ_x + σ_z)/√2` of the two fermions. Source: arXiv:1804.02082,
line 897. -/
def hadamard : Matrix (Fin 2) (Fin 2) ℂ :=
  Complex.invSqrt 2 • !![1, 1; 1, -1]

theorem invSqrt_two_mul_self : Complex.invSqrt 2 * Complex.invSqrt 2 = 1 / 2 := by
  rw [Complex.invSqrt_mul_self (by norm_num)]
  norm_num

theorem hadamard_mul_self : hadamard * hadamard = 1 := by
  rw [hadamard, smul_mul_smul_comm, invSqrt_two_mul_self, Matrix.mul_fin_two, Matrix.one_fin_two]
  ext a b
  fin_cases a <;> fin_cases b <;> norm_num

theorem hadamard_conj :
    hadamard * diagonal (Pi.mulSingle 1 (-1)) * hadamard = !![0, 1; 1, 0] := by
  have h : (diagonal (Pi.mulSingle 1 (-1)) : Matrix (Fin 2) (Fin 2) ℂ) = !![1, 0; 0, -1] := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp
  rw [h, hadamard, smul_mul_assoc, smul_mul_smul_comm, invSqrt_two_mul_self, Matrix.mul_fin_two,
    Matrix.mul_fin_two]
  ext a b
  fin_cases a <;> fin_cases b <;> norm_num

variable {N : ℕ} [NeZero N]

/-- The rotation of the fermions by the link in the state `(p, m)` is the rotation by `p` after the
`m`-th power of a reflection that does not depend on `p`: `𝒰_W = 𝒰_{W,p} 𝒰_{W,m}`. Source:
arXiv:1804.02082, lines 852–867. -/
theorem secondQ_rep (k p : ZMod N) (m : ZMod 2) :
    secondQ (rep k (elem N (p, m))) =
      secondQ (rep k (.r p)) * secondQ !![0, 1; 1, 0] ^ m.val := by
  rcases Hypercube.zmod_two_eq_zero_or_one m with rfl | rfl
  · simp
  · rw [rep_elem, secondQ_mul, ZMod.val_one, pow_one, pow_one]
    rfl

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸]
  (φ : Module.End ℂ (Fock (Fin 2)) →ₐ[ℂ] 𝔸)

/-- **`𝒰_{W,p} = e^{(2πi/N) p (ψ†_1 ψ_1 - ψ†_2 ψ_2)}`**, for `k = 1`. Source: arXiv:1804.02082,
line 853. -/
theorem map_secondQ_rotation (k p : ZMod N) :
    φ (secondQ (rep k (.r p))) = NormedSpace.exp
      ((2 * Real.pi * Complex.I * (k * p).val / N : ℂ) • (φ (number 0) - φ (number 1))) := by
  set t : ℂ := 2 * Real.pi * Complex.I * (k * p).val / N
  have ht : (stdAddChar (k * p) : ℂ) = Complex.exp t := by
    rw [stdAddChar_apply, toCircle_apply]
  have h : rep k (.r p) = diagonal fun a ↦ Complex.exp (![t, -t] a) := by
    rw [rep_r, AddChar.map_neg_eq_inv, ht, ← Complex.exp_neg]
    ext a b
    fin_cases a <;> fin_cases b <;> simp
  rw [h, map_secondQ_diagonal_exp, Fin.sum_univ_two]
  congr 1
  simp [sub_eq_add_neg]

/-- **`𝒰_{W,m} = V_H e^{iπ ψ†_2 ψ_2} V_H`** for `m = 1`. Source: arXiv:1804.02082, line 894. -/
theorem map_secondQ_reflection :
    φ (secondQ !![0, 1; 1, 0]) = φ (secondQ hadamard) *
      NormedSpace.exp ((Real.pi * Complex.I : ℂ) • φ (number 1)) * φ (secondQ hadamard) := by
  have hi : IsIdempotentElem (φ (number 1)) := by
    rw [IsIdempotentElem, ← map_mul, number_mul_self]
  rw [Digital.exp_smul_of_isIdempotentElem hi, Complex.exp_pi_mul_I, ← hadamard_conj, secondQ_mul,
    secondQ_mul, secondQ_diagonal_mulSingle, map_mul, map_mul, map_add, map_one, _root_.map_smul]

/-- **`𝒰_{W,m} = e^{(iπ/2)(ψ†_1 ψ_1 + ψ†_2 ψ_2 - ψ†_1 ψ_2 - ψ†_2 ψ_1)}`** for `m = 1`. Source:
arXiv:1804.02082, line 857. -/
theorem map_secondQ_reflection_exp :
    φ (secondQ !![0, 1; 1, 0]) = NormedSpace.exp ((Real.pi * Complex.I / 2 : ℂ) •
      φ (number 0 + number 1 - cdag 0 * c 1 - cdag 1 * c 0)) := by
  have hV : secondQ hadamard * secondQ hadamard = 1 := by
    rw [← secondQ_mul, hadamard_mul_self, secondQ_one]
  have hq : secondQ hadamard * number 1 * secondQ hadamard =
      (1 / 2 : ℂ) • (number 0 + number 1 - cdag 0 * c 1 - cdag 1 * c 0) := by
    rw [number, ← mul_assoc, secondQ_mul_cdag, mul_assoc (∑ _, _),
      secondQ_mul_c hadamard_mul_self, mul_assoc, mul_assoc, hV, mul_one, Fin.sum_univ_two,
      Fin.sum_univ_two]
    have h₂ : ∀ x y z w : Module.End ℂ (Fock (Fin 2)),
        (Complex.invSqrt 2 • x + -Complex.invSqrt 2 • y) *
          (Complex.invSqrt 2 • z + -Complex.invSqrt 2 • w) =
        (1 / 2 : ℂ) • (x * z + y * w - x * w - y * z) := fun x y z w ↦ by
      rw [← invSqrt_two_mul_self]
      simp only [add_mul, mul_add, smul_mul_smul_comm]
      module
    have h₃ := h₂ (cdag 0) (cdag 1) (c 0) (c 1)
    simpa [hadamard, number] using h₃
  have hi : IsIdempotentElem (φ (secondQ hadamard * number 1 * secondQ hadamard)) := by
    rw [IsIdempotentElem, ← map_mul]
    congr 1
    calc _ = secondQ hadamard * (number 1 * (secondQ hadamard * secondQ hadamard) * number 1) *
          secondQ hadamard := by simp only [mul_assoc]
      _ = _ := by rw [hV, mul_one, number_mul_self]
  have he : (Real.pi * Complex.I / 2 : ℂ) • φ (number 0 + number 1 - cdag 0 * c 1 -
      cdag 1 * c 0) = (Real.pi * Complex.I : ℂ) •
        φ (secondQ hadamard * number 1 * secondQ hadamard) := by
    rw [hq, _root_.map_smul, smul_smul]
    congr 1
    ring
  rw [he, Digital.exp_smul_of_isIdempotentElem hi, Complex.exp_pi_mul_I, ← hadamard_conj,
    secondQ_mul, secondQ_mul, secondQ_diagonal_mulSingle, mul_add, add_mul, mul_one, hV,
    mul_smul_comm, smul_mul_assoc, map_add, map_one, _root_.map_smul]

end GaugeMatter

/-! ### The electric term -/

section Electric

theorem fourier_conj_diagonal {N : ℕ} [NeZero N] (f : ZMod N → ℂ) (p p' : ZMod N) :
    ((zmodFourier N)ᴴ * diagonal f * zmodFourier N) p p' =
      (N : ℂ)⁻¹ * ∑ l, f l * stdAddChar (l * (p' - p)) := by
  have h : Complex.invSqrt N * Complex.invSqrt N = (N : ℂ)⁻¹ := by
    rw [Complex.invSqrt_mul_self (Nat.cast_nonneg N), Complex.ofReal_natCast]
  rw [Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [mul_diagonal, conjTranspose_apply, zmodFourier, of_apply, of_apply, star_mul', ← h,
    mul_sub, sub_eq_neg_add, AddChar.map_add_eq_mul, ← conj_stdAddChar]
  change conj (Complex.invSqrt N) * _ * _ * _ = _
  rw [Complex.conj_invSqrt]
  change _ * conj _ * _ * _ = _
  ring

/-- A sum over `ℤ_{2n+1}` as the term at `0` and the pairs `±(k + 1)`, `k < n`. -/
theorem sum_zmod_odd (n : ℕ) (F : ZMod (2 * n + 1) → ℂ) :
    ∑ l, F l = F 0 + ∑ k ∈ Finset.range n,
      (F ((k + 1 : ℕ) : ZMod (2 * n + 1)) + F (-((k + 1 : ℕ) : ZMod (2 * n + 1)))) := by
  have h₁ : ∑ l, F l = ∑ i ∈ Finset.range (2 * n + 1), F (i : ZMod (2 * n + 1)) := by
    refine (Finset.sum_nbij' (fun i : ℕ ↦ (i : ZMod (2 * n + 1))) ZMod.val
      (fun _ _ ↦ Finset.mem_univ _) (fun l _ ↦ Finset.mem_range.mpr (ZMod.val_lt l))
      (fun i hi ↦ ZMod.val_natCast_of_lt (Finset.mem_range.mp hi))
      (fun l _ ↦ ZMod.natCast_zmod_val l) fun _ _ ↦ rfl).symm
  have h₂ : ∀ g : ℕ → ℂ, ∑ i ∈ Finset.range (2 * n), g i =
      ∑ i ∈ Finset.range n, g i + ∑ i ∈ Finset.range n, g (n + i) := fun g ↦ by
    rw [two_mul, Finset.sum_range_add]
  rw [h₁, Finset.sum_range_succ', Nat.cast_zero, add_comm, h₂, Finset.sum_add_distrib]
  congr 2
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun k hk ↦ congrArg F ?_
  have hk' := Finset.mem_range.mp hk
  rw [eq_neg_iff_add_eq_zero, ← Nat.cast_add,
    show n + (n - 1 - k) + 1 + (k + 1) = 2 * n + 1 by omega, ZMod.natCast_self]

/-- `Tr(D^k(g) D^k(g')†) = δ_{mm'} (e^{2πi k(p - p')/N} + e^{-2πi k(p - p')/N})`. Source:
arXiv:1804.02082, appendix A, before `Trace2`. -/
theorem trace_rep_mul_conjTranspose {N : ℕ} [NeZero N] (k p p' : ZMod N) (m m' : ZMod 2) :
    (rep k (elem N (p, m)) * (rep k (elem N (p', m')))ᴴ).trace =
      if m = m' then (stdAddChar (k * (p' - p)) : ℂ) + stdAddChar (-(k * (p' - p))) else 0 := by
  have hs : ∀ x : ZMod N, star (stdAddChar x : ℂ) = (stdAddChar x)⁻¹ := fun x ↦ by
    rw [← AddChar.map_neg_eq_inv]
    exact conj_stdAddChar N x
  simp only [Matrix.trace_fin_two, Matrix.mul_apply, conjTranspose_apply, Fin.sum_univ_two]
  rcases Hypercube.zmod_two_eq_zero_or_one m with rfl | rfl <;> rcases
    Hypercube.zmod_two_eq_zero_or_one m' with rfl | rfl <;>
    simp [rep_r, rep_sr, hs, mul_sub, AddChar.map_sub_eq_div, AddChar.map_neg_eq_inv,
      div_eq_mul_inv, mul_comm, add_comm]

/-- **The electric operator of `D_N`, `N = 2n + 1`, in the group-element basis**:
`Σ_j (dim j/|G|) f(j) Tr(D^j(g) D^j(g')†)` over the trivial representation, the sign
representation and the two-dimensional ones `D^1, …, D^n`, with the coefficients `f_t`, `f_s`
and `f_k`. Source: arXiv:1804.02082, `Trace` (line 1056) and `Trace2` (line 1068), where the last
sum is printed up to `N - 1`; `D^{N-k}` is equivalent to `D^k`. -/
def electric (n : ℕ) (fₜ fₛ : ℂ) (f : ZMod (2 * n + 1) → ℂ) :
    Matrix (ZMod (2 * n + 1) × ZMod 2) (ZMod (2 * n + 1) × ZMod 2) ℂ :=
  of fun x y ↦ (1 / (2 * (2 * n + 1 : ℕ)) : ℂ) *
    (fₜ + fₛ * (if x.2 = y.2 then 1 else -1) + ∑ k ∈ Finset.range n,
      2 * f ((k + 1 : ℕ) : ZMod (2 * n + 1)) *
        (rep ((k + 1 : ℕ) : ZMod (2 * n + 1)) (elem _ x) *
          (rep ((k + 1 : ℕ) : ZMod (2 * n + 1)) (elem _ y))ᴴ).trace)

/-- **The electric operator in terms of the two atoms** (`ElDN`):
`h_E = (f_t - f_s) |l = 0⟩⟨l = 0| ⊗ (1 + σ_x)/2 + Σ_l f_l |l⟩⟨l| ⊗ 1`, with `f_0 = f_s`,
`f_{-l} = f_l`, and `|l⟩` the Fourier transforms of the states `|p⟩`. Source: arXiv:1804.02082,
lines 654–662 and the last display of appendix A. -/
theorem electric_eq (n : ℕ) (fₜ : ℂ) {f : ZMod (2 * n + 1) → ℂ} (hf : ∀ l, f (-l) = f l) :
    electric n fₜ (f 0) f =
      (fₜ - f 0) • (((zmodFourier (2 * n + 1))ᴴ * zeroProj _ * zmodFourier (2 * n + 1)) ⊗ₖ
          ((1 / 2 : ℂ) • (1 + zmodShift ℂ 2))) +
        ((zmodFourier (2 * n + 1))ᴴ * diagonal f * zmodFourier (2 * n + 1)) ⊗ₖ 1 := by
  have hX : ∀ m m' : ZMod 2, (1 + zmodShift ℂ 2) m m' = 1 := fun m m' ↦ by
    rcases Hypercube.zmod_two_eq_zero_or_one m with rfl | rfl <;> rcases
      Hypercube.zmod_two_eq_zero_or_one m' with rfl | rfl <;>
      simp [zmodShift, show (1 + 1 : ZMod 2) = 0 by decide]
  have h₀ : ∀ x : ZMod (2 * n + 1), ∑ l : ZMod (2 * n + 1),
      (Pi.single 0 1 : ZMod (2 * n + 1) → ℂ) l * stdAddChar (l * x) = 1 := fun x ↦ by
    simp [Pi.single_apply]
  ext ⟨p, m⟩ ⟨p', m'⟩
  simp only [electric, of_apply, trace_rep_mul_conjTranspose, Matrix.add_apply,
    Matrix.smul_apply,
    kroneckerMap_apply, zeroProj, fourier_conj_diagonal, h₀, hX, Matrix.one_apply, smul_eq_mul,
    sum_zmod_odd n fun l ↦ f l * stdAddChar (l * (p' - p)), hf]
  have hN : ((2 * n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  split_ifs with h
  · simp only [zero_mul, AddChar.map_zero_eq_one, mul_assoc, ← Finset.mul_sum, neg_mul, ← mul_add]
    field_simp
    ring
  · simp only [mul_zero, Finset.sum_const_zero]
    field_simp
    ring

/-- **The `ℤ_3` part of the electric term** is `1 - P - P† = 2 - 3 N_0`; the source prints
`Σ_{m_F} (1 + |m_F|) N_{m_F} = 2 - N_0`. Source: arXiv:1804.02082, lines 944–953. -/
theorem one_sub_clock_three :
    1 - zmodClock 3 - (zmodClock 3)ᴴ = (2 : ℂ) • 1 - (3 : ℂ) • zeroProj 3 := by
  rw [zmodClock, zeroProj, diagonal_conjTranspose, ← diagonal_one, ← diagonal_smul,
    ← diagonal_smul, diagonal_sub, diagonal_sub, diagonal_sub]
  congr 1
  funext p
  have h := stdAddChar_three p
  rw [← conj_stdAddChar] at h
  simp only [Pi.star_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
  change 1 - _ - conj _ = _
  linear_combination -h

/-- **The interaction of the two atoms of a link in the electric term**:
`e^{-iθ N_0 σ_x} = V_H e^{iθ N_0} e^{-2iθ N_0 N_↑} V_H`, here with `z = iθ` and `V_H` the Fourier
transform of `ℤ_2`. Source: arXiv:1804.02082, lines 963–975, where the local operation is printed
with `N_{1/2}` in place of `N_0`. -/
theorem exp_electric {N : ℕ} [NeZero N] (z : ℂ) :
    NormedSpace.exp (-z • (zeroProj N ⊗ₖ zmodShift ℂ 2)) =
      ((1 : Matrix (ZMod N) (ZMod N) ℂ) ⊗ₖ (zmodFourier 2)ᴴ) *
        (NormedSpace.exp (z • (zeroProj N ⊗ₖ (1 : Matrix (ZMod 2) (ZMod 2) ℂ))) *
          NormedSpace.exp (-(2 * z) • (zeroProj N ⊗ₖ zeroProj 2))) *
        ((1 : Matrix (ZMod N) (ZMod N) ℂ) ⊗ₖ zmodFourier 2) := by
  let U : (Matrix (ZMod N × ZMod 2) (ZMod N × ZMod 2) ℂ)ˣ :=
    ⟨1 ⊗ₖ zmodFourier 2, 1 ⊗ₖ (zmodFourier 2)ᴴ,
      by rw [← mul_kronecker_mul, zmodFourier_mul_self_conjTranspose, Matrix.one_mul,
        one_kronecker_one],
      by rw [← mul_kronecker_mul, zmodFourier_conjTranspose_mul_self, Matrix.one_mul,
        one_kronecker_one]⟩
  have hc : Commute (zeroProj N ⊗ₖ (1 : Matrix (ZMod 2) (ZMod 2) ℂ))
      (zeroProj N ⊗ₖ zeroProj 2) := by
    rw [Commute, SemiconjBy, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul,
      Matrix.mul_one]
  have hZ : zmodClock 2 = (2 : ℂ) • zeroProj 2 - 1 := by
    rw [zmodClock, zeroProj, ← diagonal_one, ← diagonal_smul, diagonal_sub]
    congr 1
    funext m
    rcases Hypercube.zmod_two_eq_zero_or_one m with rfl | rfl
    · norm_num
    · have h : (stdAddChar (1 : ZMod 2) : ℂ) = -1 := by
        rw [stdAddChar_apply, toCircle_apply, ZMod.val_one]
        rw [← Complex.exp_pi_mul_I]
        congr 1
        push_cast
        ring
      simp [h]
  have hX : -z • (zeroProj N ⊗ₖ zmodShift ℂ 2) =
      (↑U⁻¹ : Matrix (ZMod N × ZMod 2) (ZMod N × ZMod 2) ℂ) *
      (z • (zeroProj N ⊗ₖ (1 : Matrix (ZMod 2) (ZMod 2) ℂ)) +
        -(2 * z) • (zeroProj N ⊗ₖ zeroProj 2)) *
        (U : Matrix (ZMod N × ZMod 2) (ZMod N × ZMod 2) ℂ) := by
    have h : z • (zeroProj N ⊗ₖ (1 : Matrix (ZMod 2) (ZMod 2) ℂ)) +
        -(2 * z) • (zeroProj N ⊗ₖ zeroProj 2) = -z • (zeroProj N ⊗ₖ zmodClock 2) := by
      rw [hZ]
      ext ⟨a, b⟩ ⟨a', b'⟩
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, kroneckerMap_apply,
        smul_eq_mul]
      ring
    rw [h, mul_smul_comm, Matrix.smul_mul, zmodShift_eq_zmodFourier]
    change _ = -z • ((1 ⊗ₖ (zmodFourier 2)ᴴ) * _ * (1 ⊗ₖ zmodFourier 2))
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  rw [hX, Matrix.exp_units_conj', Matrix.exp_add_of_commute _ _
    ((hc.smul_left _).smul_right _)]
  rfl

end Electric

end DihedralDigital

end LGT
