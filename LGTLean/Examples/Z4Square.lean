/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.ZNLimit
import LGTLean.Gauge.Lattices.RectangleHeights
import LGTLean.Rep.Intertwiner
import Mathlib.Analysis.InnerProductSpace.TensorProduct

/-!
# The `ℤ₄` gauge theory on a rectangle is two copies of the `ℤ₂` gauge theory

For the pure `ℤ_N` gauge theory in two space dimensions with the Hamiltonian `H_N = -h ∑_p (U_p +
U_p†) + g ∑_e (2 - 2 cos (2 π E_e / N))`, Wu and Liu (arXiv:2503.20566v3, `main_v2.tex`, lines
246–247) observe that the critical couplings for `N = 2` and `N = 4` agree, recall that the
classical `ℤ₄` theory is equivalent to the `ℤ₂ × ℤ₂` theory, and write: "While no proof is
available in the quantum case, we *conjecture* the equivalence here." This file proves it on the
open square lattice of a rectangle, the lattice of the source, for every size and all couplings:
there is a unitary from the gauge-invariant space of the `ℤ₄` theory to the tensor square of that
of the `ℤ₂` theory that transforms `H₄` into `H₂ ⊗ 1 / 2 + 1 ⊗ H₂ / 2`, with the same `h` and `g`
(`LGT.Z4Square.unitary_physicalHamiltonian`). So the eigenvalues of `H₄` are the means of two
eigenvalues of `H₂`, and the energies of the ground states are equal.

**The proof.** The fluxes that satisfy the Gauss law without charges are the height functions on
the plaquettes (`LGT.Rectangle.heightEquiv`), which turns the gauge theory into the `ℤ_N` clock
model in a transverse field, with height zero outside the rectangle. A height modulo four is a
pair of signs `a, b` with `i ^ x = e ^ (i π / 4) (a - i b) / √2`. Then `2 cos (π (x - x') / 2) = a
a' + b b'`, and one step up or down changes exactly one of the two signs. The unitary permutes
basis states.

**What is known.** The decoupling of the four-state clock model into two Ising models is
classical: see arXiv:1108.2276v1, `duality_BKT.tex`, lines 2042–2063, for the same formulas. The
equivalence of the two classical gauge theories is due to H. Grosse, C. B. Lang and H. Nicolai,
Phys. Lett. B 98 (1981) 69. ArXiv:2405.14830v2, `main.tex`, line 487, states the decomposition of
the `ℤ₄` theory for every coupling with a reference to this paper. The content here is that the
conjecture for the Hamiltonian follows from the duality and the decoupling.

**Scope restriction (open rectangle):** the statement is for open boundaries, as in the source. On
a torus the correspondence of fluxes and heights fails, because of the fluxes around the torus and
the constraint on the plaquettes. A computation on the torus with `2 × 2` plaquettes, in another
session of this project, found that the energies of the ground states agree there and the spectra
do not. See `docs/paper-gaps/z4_square_scope.tex`.

The conjecture was found, and the result checked on `1 × 2` and `2 × 2` plaquettes by exact
diagonalization, in another session of this project.

## Main definitions

* `LGT.Z4Square.hamiltonian`, `LGT.Z4Square.physicalHamiltonian` — the `ℤ_N` Hamiltonian and its
  restriction to the gauge-invariant space.
* `LGT.Z4Square.unitary` — the unitary.
* `LGT.Z4Square.doubledHamiltonian` — `H₂ ⊗ 1 / 2 + 1 ⊗ H₂ / 2`.

## Main results

* `LGT.Z4Square.physicalHamiltonian_heightState` — the gauge theory as a clock model.
* `LGT.Z4Square.heightEnergy_four`, `LGT.Z4Square.heightBits_step` — the clock model step.
* `LGT.Z4Square.unitary_physicalHamiltonian` — **the equivalence**.
* `LGT.Z4Square.hasEigenvalue_four_iff`, `LGT.Z4Square.isLeast_eigenvalue_iff` — the spectra and the
  ground state energies.
-/

open ManyBody LGT.Compression LGT.AbelianFlux
open scoped TensorProduct

noncomputable section

namespace LGT

namespace Z4Square

open Rectangle ZNLimit

variable {m n : ℕ}

/-! ### The Hamiltonian -/

/-- The links of the rectangle with `m × n` plaquettes. -/
abbrev Link (m n : ℕ) : Type := (Fin m × Fin (n + 1)) ⊕ (Fin (m + 1) × Fin n)

/-- The electric energy `2 - 2 cos (2 π E / N)` of the flux `E`. -/
def electricEnergy (N : ℕ) (x : ZMod N) : ℝ := 2 - 2 * Real.cos (2 * Real.pi / N * x.val)

/-- **The Hamiltonian of the pure `ℤ_N` gauge theory** on the open square lattice of a rectangle,
`-h ∑_p (U_p + U_p†) + g ∑_e (2 - 2 cos (2 π E_e / N))`, on the finitely supported functions of
the fluxes (arXiv:2503.20566v3, `main_v2.tex`, lines 150–160, without matter): the Kogut–Susskind
Hamiltonian `LGT.PureFlux.hamiltonian` of the library. -/
def hamiltonian (m n N : ℕ) (h g : ℝ) : Module.End ℂ ((Link m n → ZMod N) →₀ ℂ) :=
  PureFlux.hamiltonian (zmodPairing N (zmodChar N) (zmodChar_pow N)) 1
    (zmodPairing_one N (zmodChar N) (zmodChar_pow N)) (squareRectangle m n)
    (PureFlux.withReverse _ fun p : Fin m × Fin n ↦ ⟨_, rectanglePlaquette p⟩)
    (Sum.elim (fun _ ↦ -(h : ℂ)) fun _ ↦ -(h : ℂ)) fun _ x ↦ ((g * electricEnergy N x : ℝ) : ℂ)

/-- The flux configurations that satisfy the Gauss law without charges, equation `eq:gauss_N` of the
source with `Q = 0`. -/
def gaussFluxes (m n N : ℕ) [NeZero N] : Finset (Link m n → ZMod N) := by
  classical exact {l | (squareRectangle m n).IsDivergenceFree l}

theorem mem_gaussFluxes {N : ℕ} [NeZero N] (l : Link m n → ZMod N) :
    l ∈ gaussFluxes m n N ↔ (squareRectangle m n).IsDivergenceFree l := by
  simp [gaussFluxes]

/-- **The gauge-invariant Hilbert space**, with the flux configurations that satisfy the Gauss law
as an orthonormal basis. -/
abbrev PhysicalSpace (m n N : ℕ) [NeZero N] : Type := EuclideanSpace ℂ (gaussFluxes m n N)

/-- **The gauge-invariant Hamiltonian**: the restriction of the Hamiltonian to the gauge-invariant
space, which it preserves. -/
def physicalHamiltonian (m n N : ℕ) [NeZero N] (h g : ℝ) : Module.End ℂ (PhysicalSpace m n N) :=
  compress (gaussFluxes m n N) (hamiltonian m n N h g)

/-! ### Heights: the `ℤ_N` clock model -/

/-- Heights on the plaquettes are the fluxes that satisfy the Gauss law. -/
def heightIndex (m n N : ℕ) [NeZero N] : (Fin m × Fin n → ZMod N) ≃ gaussFluxes m n N :=
  (heightEquiv (ZMod N) m n).trans (Equiv.subtypeEquivRight fun l ↦ (mem_gaussFluxes l).symm)

theorem coe_heightIndex {N : ℕ} [NeZero N] (φ : Fin m × Fin n → ZMod N) :
    (heightIndex m n N φ : Link m n → ZMod N) = heightFlux φ := rfl

/-- The state of the gauge theory with given heights. -/
def heightState {N : ℕ} [NeZero N] (φ : Fin m × Fin n → ZMod N) : PhysicalSpace m n N :=
  EuclideanSpace.single (heightIndex m n N φ) 1

/-- The electric energy of a height function. -/
def heightEnergy {N : ℕ} (φ : Fin m × Fin n → ZMod N) : ℝ :=
  ∑ e, electricEnergy N (heightFlux φ e)

theorem compress_single {X : Type*} [DecidableEq X] (s : Finset X) (Y : Module.End ℂ (X →₀ ℂ))
    (c c' : s) : compress s Y (EuclideanSpace.single c 1) c' = Y (Finsupp.single (c : X) 1) c' := by
  rw [compress_apply, Finset.sum_eq_single c] <;> simp +contextual

/-- **The gauge theory is the `ℤ_N` clock model on the plaquettes**: on the height states the
Hamiltonian is the energy of the height differences plus the shifts of the heights by one unit. -/
theorem physicalHamiltonian_heightState {N : ℕ} [NeZero N] (h g : ℝ)
    (φ : Fin m × Fin n → ZMod N) :
    physicalHamiltonian m n N h g (heightState φ) =
      ((g * heightEnergy φ : ℝ) : ℂ) • heightState φ -
        (h : ℂ) • ∑ p, (heightState (φ + Pi.single p 1) + heightState (φ + Pi.single p (-1))) := by
  classical
  have hs : ∀ (ψ : Fin m × Fin n → ZMod N) (c' : gaussFluxes m n N),
      (heightState ψ : PhysicalSpace m n N) c' =
        Finsupp.single (heightFlux ψ) (1 : ℂ) (c' : Link m n → ZMod N) := by
    intro ψ c'
    rw [heightState, PiLp.single_apply, Finsupp.single_apply, ← coe_heightIndex]
    simp only [Subtype.coe_inj, eq_comm]
  ext c'
  rw [physicalHamiltonian, heightState, compress_single, hamiltonian,
    PureFlux.hamiltonian_withReverse, coe_heightIndex]
  simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, diagEnd_single,
    raise_single, lower_single, Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.smul_apply,
    PiLp.sub_apply, PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, PiLp.add_apply]
  rw [← heightState]
  simp only [hs, heightFlux_add_single, smul_neg, smul_eq_mul]
  rw [sub_eq_add_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
  congr 1
  · rw [heightEnergy, Finset.mul_sum]
    simp only [Finsupp.single_apply, mul_one, Complex.ofReal_sum]
    split_ifs <;> simp
  · refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [neg_mul, sub_eq_add_neg]
    rfl

/-- **The Hamiltonian preserves the Gauss law.** -/
theorem preserves_hamiltonian (N : ℕ) [NeZero N] (h g : ℝ) :
    Preserves (gaussFluxes m n N) (hamiltonian m n N h g) := by
  intro c hc l hl
  have hf : ∀ p : Fin m × Fin n, (squareRectangle m n).IsDivergenceFree
      fun e ↦ (rectanglePlaquette p).flow e • (1 : ZMod N) := fun p v ↦ by
    rw [Lattice.divergence_zsmul_right, Lattice.Path.divergence_flow_loop, zero_smul]
  have hne : ∀ k : Link m n → ZMod N, (squareRectangle m n).IsDivergenceFree k → k ≠ l := by
    rintro k hk rfl
    exact hl ((mem_gaussFluxes k).2 hk)
  rw [mem_gaussFluxes] at hc
  rw [hamiltonian, PureFlux.hamiltonian_withReverse]
  simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, diagEnd_single,
    raise_single, lower_single, Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.smul_apply]
  rw [Finsupp.single_eq_of_ne (hne c hc).symm, Finset.sum_eq_zero, add_zero]
  intro p _
  rw [Finsupp.single_eq_of_ne (hne _ fun v ↦ by
      rw [Lattice.divergence_add, hc v, hf p v, add_zero]).symm,
    Finsupp.single_eq_of_ne (hne _ fun v ↦ by
      rw [Lattice.divergence_sub, hc v, hf p v, sub_zero]).symm, add_zero, smul_zero]

/-! ### The heights modulo four -/

/-- The first sign of a residue modulo four: `i ^ x = e ^ (i π / 4) (a - i b) / √2` with the signs
`a = (-1) ^ (firstBit x)` and `b = (-1) ^ (secondBit x)`. -/
def firstBit (x : ZMod 4) : ZMod 2 := if x = 2 ∨ x = 3 then 1 else 0

/-- The second sign of a residue modulo four. -/
def secondBit (x : ZMod 4) : ZMod 2 := if x = 1 ∨ x = 2 then 1 else 0

/-- A residue modulo four is a pair of signs. -/
def bitsEquiv : ZMod 4 ≃ ZMod 2 × ZMod 2 where
  toFun x := (firstBit x, secondBit x)
  invFun a := if a.1 = 0 then (if a.2 = 0 then 0 else 1) else if a.2 = 0 then 3 else 2
  left_inv := by decide
  right_inv := by decide

/-- One step up or down changes exactly one of the two signs. -/
theorem bits_step : ∀ x : ZMod 4,
    (bitsEquiv (x + 1) = (firstBit x + 1, secondBit x) ∧
      bitsEquiv (x + -1) = (firstBit x, secondBit x + 1)) ∨
    (bitsEquiv (x + 1) = (firstBit x, secondBit x + 1) ∧
      bitsEquiv (x + -1) = (firstBit x + 1, secondBit x)) := by decide

theorem electricEnergy_two (x : ZMod 2) : electricEnergy 2 x = if x = 0 then 0 else 4 := by
  rcases (show x = 0 ∨ x = 1 by revert x; decide) with rfl | rfl
  · simp [electricEnergy]
  · have h : (2 * Real.pi / ((2 : ℕ) : ℝ) * ((1 : ZMod 2).val : ℝ)) = Real.pi := by
      rw [ZMod.val_one]; push_cast; ring
    rw [electricEnergy, h, Real.cos_pi]; norm_num

theorem electricEnergy_four (x : ZMod 4) :
    electricEnergy 4 x = if x = 0 then 0 else if x = 2 then 4 else 2 := by
  have h4 : ∀ x : ZMod 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by decide
  rcases h4 x with rfl | rfl | rfl | rfl
  · simp [electricEnergy]
  · have h : (2 * Real.pi / ((4 : ℕ) : ℝ) * ((1 : ZMod 4).val : ℝ)) = Real.pi / 2 := by
      rw [show (1 : ZMod 4).val = 1 from rfl]; push_cast; ring
    rw [electricEnergy, h, Real.cos_pi_div_two, ite_eq_right (by decide), ite_eq_right (by decide)]
    norm_num
  · have h : (2 * Real.pi / ((4 : ℕ) : ℝ) * ((2 : ZMod 4).val : ℝ)) = Real.pi := by
      rw [show (2 : ZMod 4).val = 2 from rfl]; push_cast; ring
    rw [electricEnergy, h, Real.cos_pi, ite_eq_right (by decide), ite_eq_left rfl]
    norm_num
  · have h : (2 * Real.pi / ((4 : ℕ) : ℝ) * ((3 : ZMod 4).val : ℝ)) =
        Real.pi / 2 + Real.pi := by
      rw [show (3 : ZMod 4).val = 3 from rfl]; push_cast; ring
    rw [electricEnergy, h, Real.cos_add_pi, Real.cos_pi_div_two, ite_eq_right (by decide),
      ite_eq_right (by decide)]
    norm_num

/-- **The electric energy modulo four is half the sum of the two energies modulo two.** -/
theorem electricEnergy_four_sub (x y : ZMod 4) : electricEnergy 4 (x - y) =
    (electricEnergy 2 (firstBit x - firstBit y) + electricEnergy 2 (secondBit x - secondBit y)) /
      2 := by
  have h : ∀ x y : ZMod 4, (if x - y = 0 then (0 : ℤ) else if x - y = 2 then 4 else 2) * 2 =
      (if firstBit x - firstBit y = 0 then 0 else 4) +
        if secondBit x - secondBit y = 0 then 0 else 4 := by decide
  have h1 := congrArg (Int.cast : ℤ → ℝ) (h x y)
  push_cast at h1
  rw [electricEnergy_four, electricEnergy_two, electricEnergy_two, eq_div_iff two_ne_zero, ← h1]

/-- **The clock model step, electric term.** -/
theorem heightEnergy_four (φ : Fin m × Fin n → ZMod 4) : heightEnergy φ =
    (heightEnergy (fun p ↦ firstBit (φ p)) + heightEnergy fun p ↦ secondBit (φ p)) / 2 := by
  rw [heightEnergy, heightEnergy, heightEnergy, ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have h1 : firstBit 0 = 0 := rfl
  have h2 : secondBit 0 = 0 := rfl
  rcases e with ⟨i, b⟩ | ⟨a, j⟩
  · simp only [heightFlux_inl]
    rw [electricEnergy_four_sub, ← fromAbove_comp firstBit h1, ← fromBelow_comp firstBit h1,
      ← fromAbove_comp secondBit h2, ← fromBelow_comp secondBit h2]
  · simp only [heightFlux_inr]
    rw [electricEnergy_four_sub, ← fromAbove_comp firstBit h1, ← fromBelow_comp firstBit h1,
      ← fromAbove_comp secondBit h2, ← fromBelow_comp secondBit h2]

/-- The two families of signs of the heights modulo four. -/
def heightBits : (Fin m × Fin n → ZMod 4) ≃ (Fin m × Fin n → ZMod 2) × (Fin m × Fin n → ZMod 2) :=
  (Equiv.arrowCongr (Equiv.refl _) bitsEquiv).trans (Equiv.arrowProdEquivProdArrow _ _ _)

theorem heightBits_apply (φ : Fin m × Fin n → ZMod 4) :
    heightBits φ = (fun p ↦ firstBit (φ p), fun p ↦ secondBit (φ p)) := rfl

/-- **The clock model step, magnetic term**: one step up or down of the height of a plaquette
changes the height of the plaquette in exactly one of the two copies. -/
theorem heightBits_step (φ : Fin m × Fin n → ZMod 4) (p : Fin m × Fin n) :
    (heightBits (φ + Pi.single p 1) = ((heightBits φ).1 + Pi.single p 1, (heightBits φ).2) ∧
      heightBits (φ + Pi.single p (-1)) = ((heightBits φ).1, (heightBits φ).2 + Pi.single p 1)) ∨
    (heightBits (φ + Pi.single p 1) = ((heightBits φ).1, (heightBits φ).2 + Pi.single p 1) ∧
      heightBits (φ + Pi.single p (-1)) =
        ((heightBits φ).1 + Pi.single p 1, (heightBits φ).2)) := by
  have key : ∀ (u : ZMod 4) (f : ZMod 4 → ZMod 2) (c : ZMod 2),
      f (φ p + u) = f (φ p) + c →
        (fun q ↦ f ((φ + Pi.single p u : Fin m × Fin n → ZMod 4) q)) =
          (fun q ↦ f (φ q)) + Pi.single p c := by
    intro u f c h
    funext q
    by_cases hq : q = p
    · subst hq; simpa using h
    · simp [Pi.single_eq_of_ne hq]
  have key0 : ∀ (u : ZMod 4) (f : ZMod 4 → ZMod 2), f (φ p + u) = f (φ p) →
      (fun q ↦ f ((φ + Pi.single p u : Fin m × Fin n → ZMod 4) q)) = fun q ↦ f (φ q) := by
    intro u f h
    rw [key u f 0 (by rw [h, add_zero]), Pi.single_zero, add_zero]
  simp only [heightBits_apply]
  rcases bits_step (φ p) with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine Or.inl ⟨Prod.ext (key 1 firstBit 1 (congrArg Prod.fst h1))
      (key0 1 secondBit (congrArg Prod.snd h1)), Prod.ext (key0 (-1) firstBit
        (congrArg Prod.fst h2)) (key (-1) secondBit 1 (congrArg Prod.snd h2))⟩
  · refine Or.inr ⟨Prod.ext (key0 1 firstBit (congrArg Prod.fst h1))
      (key 1 secondBit 1 (congrArg Prod.snd h1)), Prod.ext (key (-1) firstBit 1
        (congrArg Prod.fst h2)) (key0 (-1) secondBit (congrArg Prod.snd h2))⟩

/-! ### The equivalence -/

/-- A flux configuration modulo four that satisfies the Gauss law is a pair of flux configurations
modulo two that satisfy it. -/
def fluxBits (m n : ℕ) : gaussFluxes m n 4 ≃ gaussFluxes m n 2 × gaussFluxes m n 2 :=
  (heightIndex m n 4).symm.trans
    (heightBits.trans ((heightIndex m n 2).prodCongr (heightIndex m n 2)))

/-- **The unitary**: it maps the orthonormal basis of the fluxes modulo four that satisfy the Gauss
law to the orthonormal basis of the pairs of fluxes modulo two that satisfy it. -/
def unitary (m n : ℕ) :
    PhysicalSpace m n 4 ≃ₗᵢ[ℂ] PhysicalSpace m n 2 ⊗[ℂ] PhysicalSpace m n 2 :=
  (EuclideanSpace.basisFun _ ℂ).equiv
    ((EuclideanSpace.basisFun _ ℂ).tensorProduct (EuclideanSpace.basisFun _ ℂ)) (fluxBits m n)

theorem unitary_heightState (φ : Fin m × Fin n → ZMod 4) :
    unitary m n (heightState φ) =
      heightState (heightBits φ).1 ⊗ₜ[ℂ] heightState (heightBits φ).2 := by
  have h := OrthonormalBasis.equiv_apply_basis (EuclideanSpace.basisFun (gaussFluxes m n 4) ℂ)
    ((EuclideanSpace.basisFun (gaussFluxes m n 2) ℂ).tensorProduct
      (EuclideanSpace.basisFun (gaussFluxes m n 2) ℂ)) (fluxBits m n) (heightIndex m n 4 φ)
  rw [EuclideanSpace.basisFun_apply, OrthonormalBasis.tensorProduct_apply',
    EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_apply] at h
  rw [unitary, heightState, h]
  simp [fluxBits, heightState]

/-- **Two copies of the `ℤ₂` theory at half the energy**: `H₂ ⊗ 1 / 2 + 1 ⊗ H₂ / 2`. -/
def doubledHamiltonian (m n : ℕ) (h g : ℝ) :
    Module.End ℂ (PhysicalSpace m n 2 ⊗[ℂ] PhysicalSpace m n 2) :=
  (1 / 2 : ℂ) • (TensorProduct.map (physicalHamiltonian m n 2 h g) 1 +
    TensorProduct.map 1 (physicalHamiltonian m n 2 h g))

theorem physicalHamiltonian_two (h g : ℝ) (φ : Fin m × Fin n → ZMod 2) :
    physicalHamiltonian m n 2 h g (heightState φ) =
      ((g * heightEnergy φ : ℝ) : ℂ) • heightState φ -
        (2 * h : ℂ) • ∑ p, heightState (φ + Pi.single p 1) := by
  rw [physicalHamiltonian_heightState]
  simp only [show (-1 : ZMod 2) = 1 from rfl, ← two_smul ℂ (heightState _ : PhysicalSpace m n 2),
    ← Finset.smul_sum, smul_smul]
  rw [mul_comm (h : ℂ) 2]

/-- **The `ℤ₄` gauge theory is equivalent to two copies of the `ℤ₂` gauge theory.** On the open
square lattice of a rectangle, with any number of plaquettes and all couplings `h`, `g`, the unitary
`LGT.Z4Square.unitary` transforms the gauge-invariant `ℤ₄` Hamiltonian into
`H₂ ⊗ 1 / 2 + 1 ⊗ H₂ / 2`, with `H₂` the gauge-invariant `ℤ₂` Hamiltonian with the same couplings on
the same lattice. This is the equivalence conjectured in arXiv:2503.20566v3, `main_v2.tex`,
lines 246–247. -/
theorem unitary_physicalHamiltonian (m n : ℕ) (h g : ℝ) (x : PhysicalSpace m n 4) :
    unitary m n (physicalHamiltonian m n 4 h g x) =
      doubledHamiltonian m n h g (unitary m n x) := by
  have hb : (unitary m n).toLinearEquiv.toLinearMap ∘ₗ physicalHamiltonian m n 4 h g =
      doubledHamiltonian m n h g ∘ₗ (unitary m n).toLinearEquiv.toLinearMap := by
    refine (EuclideanSpace.basisFun (gaussFluxes m n 4) ℂ).toBasis.ext fun i ↦ ?_
    obtain ⟨φ, rfl⟩ := (heightIndex m n 4).surjective i
    rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
    change unitary m n (physicalHamiltonian m n 4 h g (heightState φ)) =
      doubledHamiltonian m n h g (unitary m n (heightState φ))
    have hstep : ∀ p, unitary m n (heightState (φ + Pi.single p 1)) +
        unitary m n (heightState (φ + Pi.single p (-1))) =
          heightState ((heightBits φ).1 + Pi.single p 1) ⊗ₜ[ℂ] heightState (heightBits φ).2 +
            heightState (heightBits φ).1 ⊗ₜ[ℂ]
              heightState ((heightBits φ).2 + Pi.single p 1) := by
      intro p
      rw [unitary_heightState, unitary_heightState]
      rcases heightBits_step φ p with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]
      · rw [h1, h2, add_comm]
    have hE : heightEnergy φ =
        (heightEnergy (heightBits φ).1 + heightEnergy (heightBits φ).2) / 2 :=
      heightEnergy_four φ
    rw [physicalHamiltonian_heightState, map_sub, map_smul, map_smul, map_sum]
    simp only [map_add, hstep]
    rw [unitary_heightState, doubledHamiltonian, LinearMap.smul_apply, LinearMap.add_apply,
      TensorProduct.map_tmul, TensorProduct.map_tmul, one_apply_eq_self, one_apply_eq_self,
      physicalHamiltonian_two, physicalHamiltonian_two, hE]
    simp only [TensorProduct.sub_tmul, TensorProduct.tmul_sub, ← TensorProduct.smul_tmul',
      TensorProduct.tmul_smul, TensorProduct.sum_tmul, TensorProduct.tmul_sum,
      Finset.sum_add_distrib]
    push_cast
    module
  exact LinearMap.congr_fun hb x

/-! ### Spectra -/

/-- The Hamiltonian is the library's `ℤ_N` Hamiltonian `LGT.ZNLimit.hamiltonianZN` with the
couplings `2 g` and `2 h`, up to a constant. -/
theorem hamiltonian_eq_hamiltonianZN (N : ℕ) (h g : ℝ) : hamiltonian m n N h g =
    hamiltonianZN (squareRectangle m n) (fun p : Fin m × Fin n ↦ ⟨_, rectanglePlaquette p⟩) N
      (2 * g) (2 * h) + ((2 * g * Fintype.card (Link m n) : ℝ) : ℂ) • 1 := by
  rw [hamiltonian, hamiltonianZN, PureFlux.hamiltonian_withReverse,
    PureFlux.hamiltonian_withReverse, add_right_comm]
  congr 1
  · refine Finsupp.lhom_ext fun l a ↦ ?_
    simp only [LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self, diagEnd_single,
      Finsupp.smul_single, ← Finsupp.single_add, clockPhase_add_conj, electricEnergy, smul_eq_mul]
    congr 1
    rw [← add_mul]
    congr 1
    rw [← sub_eq_iff_eq_add']
    push_cast
    rw [← Finset.sum_sub_distrib]
    have h1 : ∀ e : Link m n, (g : ℂ) * (2 - 2 * Complex.cos (2 * Real.pi / N * ((l e).val : ℂ))) -
        -(2 * (g : ℂ) / 2) * (2 * Complex.cos (2 * Real.pi / N * ((l e).val : ℂ))) = 2 * g :=
      fun e ↦ by ring
    rw [Finset.sum_congr rfl fun e _ ↦ h1 e, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  · refine Finset.sum_congr rfl fun p _ ↦ ?_
    congr 1
    push_cast; ring

theorem isSymmetric_physicalHamiltonian (N : ℕ) [NeZero N] (h g : ℝ) :
    (physicalHamiltonian m n N h g).IsSymmetric := by
  rw [physicalHamiltonian, hamiltonian_eq_hamiltonianZN, compress_eq_compressAlong]
  exact isSymmetric_compressAlong id (isHermitianKernel_hamiltonianZN _ _ _ _ _ _)

/-- **The spectrum**: the eigenvalues of the `ℤ₄` theory are the means of two eigenvalues of the
`ℤ₂` theory. -/
theorem hasEigenvalue_four_iff (m n : ℕ) (h g : ℝ) (μ : ℂ) :
    (physicalHamiltonian m n 4 h g).HasEigenvalue μ ↔
      ∃ μ₁ μ₂, (physicalHamiltonian m n 2 h g).HasEigenvalue μ₁ ∧
        (physicalHamiltonian m n 2 h g).HasEigenvalue μ₂ ∧ μ = (μ₁ + μ₂) / 2 := by
  have hD : ∀ (μ₁ μ₂ : ℂ) (x y : PhysicalSpace m n 2),
      physicalHamiltonian m n 2 h g x = μ₁ • x → physicalHamiltonian m n 2 h g y = μ₂ • y →
        doubledHamiltonian m n h g (x ⊗ₜ y) = ((μ₁ + μ₂) / 2) • (x ⊗ₜ[ℂ] y) := by
    intro μ₁ μ₂ x y hx hy
    rw [doubledHamiltonian, LinearMap.smul_apply, LinearMap.add_apply, TensorProduct.map_tmul,
      TensorProduct.map_tmul, one_apply_eq_self, one_apply_eq_self, hx, hy,
      ← TensorProduct.smul_tmul', TensorProduct.tmul_smul]
    module
  constructor
  · intro hμ
    obtain ⟨x, hx⟩ := hμ.exists_hasEigenvector
    have hx1 := hx.apply_eq_smul
    have hsym := isSymmetric_physicalHamiltonian (m := m) (n := n) 2 h g
    let b := hsym.eigenvectorBasis rfl
    let c := b.tensorProduct b
    have hc : ∀ i, doubledHamiltonian m n h g (c.toBasis i) =
        (((hsym.eigenvalues rfl i.1 : ℂ) + hsym.eigenvalues rfl i.2) / 2) • c.toBasis i := by
      intro i
      rw [OrthonormalBasis.coe_toBasis, OrthonormalBasis.tensorProduct_apply']
      exact hD _ _ _ _ (hsym.apply_eigenvectorBasis rfl i.1) (hsym.apply_eigenvectorBasis rfl i.2)
    have hy0 : unitary m n x ≠ 0 := fun h0 ↦ hx.2 (by simpa using h0)
    have hy : doubledHamiltonian m n h g (unitary m n x) = μ • unitary m n x := by
      rw [← unitary_physicalHamiltonian, hx1, map_smul]
    obtain ⟨i, hi⟩ : ∃ i, c.toBasis.repr (unitary m n x) i ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hy0 (c.toBasis.ext_elem fun i ↦ by rw [hcon, map_zero]; rfl)
    have h1 := c.toBasis.repr_apply_eq_mul_of_apply_eq_smul _ _ hc (unitary m n x) i
    rw [hy, map_smul, Finsupp.smul_apply, smul_eq_mul] at h1
    exact ⟨_, _, hsym.hasEigenvalue_eigenvalues rfl i.1, hsym.hasEigenvalue_eigenvalues rfl i.2,
      mul_right_cancel₀ hi h1⟩
  · rintro ⟨μ₁, μ₂, h1, h2, rfl⟩
    obtain ⟨x, hx⟩ := h1.exists_hasEigenvector
    obtain ⟨y, hy⟩ := h2.exists_hasEigenvector
    have hxy : x ⊗ₜ[ℂ] y ≠ 0 := by
      rw [← norm_ne_zero_iff, TensorProduct.norm_tmul]
      exact mul_ne_zero (norm_ne_zero_iff.2 hx.2) (norm_ne_zero_iff.2 hy.2)
    refine Module.End.hasEigenvalue_of_hasEigenvector (x := (unitary m n).symm (x ⊗ₜ y))
      ⟨Module.End.mem_eigenspace_iff.2 ((unitary m n).injective ?_),
        fun h0 ↦ hxy (by simpa using h0)⟩
    rw [unitary_physicalHamiltonian, map_smul, LinearIsometryEquiv.apply_symm_apply]
    exact hD _ _ _ _ hx.apply_eq_smul hy.apply_eq_smul

/-- **The energies of the ground states are equal**: the lowest eigenvalues of the `ℤ₄` theory and
of the `ℤ₂` theory with the same couplings on the same lattice coincide. -/
theorem isLeast_eigenvalue_iff (m n : ℕ) (h g E : ℝ) :
    IsLeast {r : ℝ | (physicalHamiltonian m n 4 h g).HasEigenvalue r} E ↔
      IsLeast {r : ℝ | (physicalHamiltonian m n 2 h g).HasEigenvalue r} E := by
  have hreal : ∀ μ, (physicalHamiltonian m n 2 h g).HasEigenvalue μ → ∃ r : ℝ, μ = r := fun μ hμ ↦
    ⟨μ.re, (Complex.conj_eq_iff_re.1
      ((isSymmetric_physicalHamiltonian 2 h g).conj_eigenvalue_eq_self hμ)).symm⟩
  have hdiag : ∀ r : ℝ, (physicalHamiltonian m n 2 h g).HasEigenvalue r →
      (physicalHamiltonian m n 4 h g).HasEigenvalue r := fun r hr ↦
    (hasEigenvalue_four_iff m n h g r).2 ⟨r, r, hr, hr, by ring⟩
  have hsplit : ∀ r : ℝ, (physicalHamiltonian m n 4 h g).HasEigenvalue r → ∃ a b : ℝ,
      (physicalHamiltonian m n 2 h g).HasEigenvalue a ∧
        (physicalHamiltonian m n 2 h g).HasEigenvalue b ∧ r = (a + b) / 2 := by
    intro r hr
    obtain ⟨μ₁, μ₂, h1, h2, h3⟩ := (hasEigenvalue_four_iff m n h g r).1 hr
    obtain ⟨a, rfl⟩ := hreal μ₁ h1
    obtain ⟨b, rfl⟩ := hreal μ₂ h2
    exact ⟨a, b, h1, h2, by exact_mod_cast h3⟩
  constructor
  · rintro ⟨hE, hlow⟩
    obtain ⟨a, b, ha, hb, hab⟩ := hsplit E hE
    have h1 := hlow (hdiag a ha)
    have h2 := hlow (hdiag b hb)
    have h3 : a = E := by linarith
    exact ⟨h3 ▸ ha, fun r hr ↦ hlow (hdiag r hr)⟩
  · rintro ⟨hE, hlow⟩
    refine ⟨hdiag E hE, fun r hr ↦ ?_⟩
    obtain ⟨a, b, ha, hb, hab⟩ := hsplit r hr
    have h1 := hlow ha
    have h2 := hlow hb
    linarith

end Z4Square

end LGT

end
