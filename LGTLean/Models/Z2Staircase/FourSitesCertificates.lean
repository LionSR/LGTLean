/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.Z2Staircase.Action

/-!
# Four sites: the resonance of the gauge-breaking error, as identities between integers

For `L = 4` sites and `H₀ = J_a (A - f X)`, where `A` is the hopping term, `X = Σ_j τˣ_{j,j+1}` and
`f = J_f / J_a`, this file gives vectors `y`, `z`, `u`, `w` whose components are polynomials in `f`
with integer coefficients, such that `y` and `z` have the energy zero and, for the four parts `E_i`
of the gauge-breaking error,
```
d(f) E_i y = e(f) z + (A - f X) u,    d'(f) E_i z = e'(f) y + (A - f X) w.
```
The identities are compared coefficient by coefficient on the `256` configurations by the kernel
(`LGT.Z2Staircase.IsCert`). The vectors have the momentum `0` or `π`, and are given by the values
on one configuration of each orbit of the translation. They were found by linear algebra over the
field of rational functions of `f`, by the script `scripts/numerics/staircase_four_sites.py`.

The vectors are in `LGTLean/Models/Z2Staircase/FourSitesMomentumZero.lean` and
`LGTLean/Models/Z2Staircase/FourSitesMomentumPi.lean`. The consequences for the dynamics are in
`LGTLean/Models/Z2Staircase/FourSites.lean`.

## Main definitions

* `LGT.Z2Staircase.IsZeroMode`, `LGT.Z2Staircase.IsCert`, `LGT.Z2Staircase.polyVec`.

## Main results

* `LGT.Z2Staircase.IsZeroMode.hamiltonian_mulVec_eq_zero`, `LGT.Z2Staircase.IsCert.eq`.
-/

open Finset ManyBody Matrix

noncomputable section

namespace LGT

namespace Z2Staircase

open QuantumLinkRing

/-- The number whose binary digits are the configuration: the digits `0`-`3` are the links, the
digits `4`-`7` the sites. -/
def code (a : Config 4) : ℕ :=
  (a.1 0).toNat + 2 * (a.1 1).toNat + 4 * (a.1 2).toNat + 8 * (a.1 3).toNat +
    16 * (a.2 0).toNat + 32 * (a.2 1).toNat + 64 * (a.2 2).toNat + 128 * (a.2 3).toNat

/-! ### The actions on wave functions of the code -/

/-- `flipAct` on the codes. -/
def flipN (j : Fin 4) (G : ℕ → ℤ) (n : ℕ) : ℤ := G (n ^^^ 2 ^ (j : ℕ))

/-- `matterAct` on the codes. -/
def matterN (j : Fin 4) (v : Bool) (G : ℕ → ℤ) (n : ℕ) : ℤ :=
  bif (n.testBit (4 + j)).xor v then 0 else G (n ^^^ 2 ^ (4 + (j : ℕ)))

/-- The multiplication by the eigenvalue of `τˣ` on the codes. -/
def sgnN (j : Fin 4) (G : ℕ → ℤ) (n : ℕ) : ℤ := bif n.testBit j then G n else -G n

/-- `pmAct` on the codes. -/
def pmN (j : Fin 4) (v : Bool) (G : ℕ → ℤ) (n : ℕ) : ℤ :=
  sgnN j G n + bif v then flipN j (sgnN j G) n else -flipN j (sgnN j G) n

/-- `pairAct` on the codes. -/
def pairN (j : Fin 4) (X Y : (ℕ → ℤ) → ℕ → ℤ) (G : ℕ → ℤ) (n : ℕ) : ℤ :=
  matterN j true (X (matterN (j + 1) false G)) n + matterN (j + 1) true (Y (matterN j false G)) n

/-- The sum over the four links. -/
def sumN (F : Fin 4 → ℤ) : ℤ := F 0 + F 1 + F 2 + F 3

/-- `hopAct` on the codes. -/
def hopN (G : ℕ → ℤ) (n : ℕ) : ℤ := sumN fun j ↦ pairN j (flipN j) (flipN j) G n

/-- `fieldAct` on the codes. -/
def fieldN (G : ℕ → ℤ) (n : ℕ) : ℤ := sumN fun j ↦ sgnN j G n

/-- `errorAct` on the codes. -/
def errorN : Fin 4 → (ℕ → ℤ) → ℕ → ℤ
  | 0 => fun G n ↦ sumN fun j ↦ pairN j (pmN j true) (pmN j false) G n
  | 1 => fun G n ↦ sumN fun j ↦ pairN j (pmN j false) (pmN j true) G n
  | 2 => fun G n ↦ sumN fun j ↦ bif n.testBit (4 + j) then flipN j G n else 0
  | 3 => fun G n ↦ -sumN fun j ↦ bif n.testBit (4 + j) then flipN (j - 1) G n else 0

theorem code_flip : ∀ (a : Config 4) (j : Fin 4),
    code (Function.update a.1 j (!a.1 j), a.2) = code a ^^^ 2 ^ (j : ℕ) := by decide +kernel

theorem code_matter : ∀ (a : Config 4) (j : Fin 4),
    code (a.1, Function.update a.2 j (!a.2 j)) = code a ^^^ 2 ^ (4 + (j : ℕ)) := by decide +kernel

theorem testBit_link : ∀ (a : Config 4) (j : Fin 4), (code a).testBit j = a.1 j := by
  decide +kernel

theorem testBit_site : ∀ (a : Config 4) (j : Fin 4), (code a).testBit (4 + j) = a.2 j := by
  decide +kernel

theorem code_lt : ∀ a : Config 4, code a < 256 := by decide +kernel

variable (G : ℕ → ℤ)

theorem flipAct_code (j : Fin 4) : flipAct j (G ∘ code) = flipN j G ∘ code := by
  funext a
  rw [flipAct, Function.comp_apply, code_flip]
  rfl

theorem matterAct_code (j : Fin 4) (v : Bool) :
    matterAct j v (G ∘ code) = matterN j v G ∘ code := by
  funext a
  have h1 := code_matter a j
  simp only [matterAct, Function.comp_apply, matterN, testBit_site, ← h1]
  cases h : a.2 j <;> cases v <;> simp

theorem sgnAct_code (j : Fin 4) :
    (fun c : Config 4 ↦ sgn (c.1 j) * (G ∘ code) c) = sgnN j G ∘ code := by
  funext a
  rw [Function.comp_apply, Function.comp_apply, sgnN, testBit_link]
  cases h : a.1 j <;> simp [sgn]

theorem pmAct_code (j : Fin 4) (v : Bool) : pmAct j v (G ∘ code) = pmN j v G ∘ code := by
  funext a
  rw [pmAct, sgnAct_code, flipAct_code, show sgn (a.1 j) * (G ∘ code) a = sgnN j G (code a) from
    congrFun (sgnAct_code G j) a, Function.comp_apply, Function.comp_apply, pmN]
  cases v <;> simp [sgn]

theorem pairAct_code (j : Fin 4) {X Y : (Config 4 → ℤ) → Config 4 → ℤ}
    {X' Y' : (ℕ → ℤ) → ℕ → ℤ} (hX : ∀ G, X (G ∘ code) = X' G ∘ code)
    (hY : ∀ G, Y (G ∘ code) = Y' G ∘ code) : pairAct j X Y (G ∘ code) = pairN j X' Y' G ∘ code := by
  funext a
  rw [pairAct, matterAct_code, hX, matterAct_code, matterAct_code, hY, matterAct_code]
  rfl

theorem hopAct_code (a : Config 4) : hopAct (G ∘ code) a = hopN G (code a) := by
  simp only [hopAct, pairAct_code G _ (fun G ↦ flipAct_code G _) fun G ↦ flipAct_code G _,
    Fin.sum_univ_four]
  rfl

theorem fieldAct_code (a : Config 4) : fieldAct (G ∘ code) a = fieldN G (code a) := by
  have h : ∀ j : Fin 4, sgn (a.1 j) * (G ∘ code) a = sgnN j G (code a) := fun j ↦
    congrFun (sgnAct_code G j) a
  rw [fieldAct, sum_mul, sum_congr rfl fun j _ ↦ h j, Fin.sum_univ_four]
  rfl

theorem errorAct_code (i : Fin 4) (a : Config 4) :
    errorAct i (G ∘ code) a = errorN i G (code a) := by
  have hp : ∀ (j : Fin 4) (v v' : Bool), pairAct j (pmAct j v) (pmAct j v') (G ∘ code) =
      pairN j (pmN j v) (pmN j v') G ∘ code := fun j v v' ↦
    pairAct_code G j (fun G ↦ pmAct_code G j v) fun G ↦ pmAct_code G j v'
  have hf : ∀ j k : Fin 4, (if a.2 j then flipAct k (G ∘ code) a else 0) =
      bif (code a).testBit (4 + j) then flipN k G (code a) else 0 := fun j k ↦ by
    rw [testBit_site, flipAct_code]
    cases a.2 j <;> rfl
  fin_cases i
  · simp only [Fin.zero_eta, errorAct, hp, Fin.sum_univ_four]
    rfl
  · simp only [Fin.mk_one, errorAct, hp, Fin.sum_univ_four]
    rfl
  · simp only [Fin.reduceFinMk, errorAct, hf, Fin.sum_univ_four]
    rfl
  · simp only [Fin.reduceFinMk, errorAct, hf, Fin.sum_univ_four]
    rfl

/-! ### The certificates -/

/-- The value at `n` of a list of pairs of a code and a value, zero if `n` is not in the list. -/
def lookCode : List (ℕ × ℤ) → ℕ → ℤ
  | [], _ => 0
  | p :: l, n => bif p.1.beq n then p.2 else lookCode l n

/-- The code of the configuration translated back by `i` sites. -/
def rotCode (i n : ℕ) : ℕ :=
  ((n % 16 * 17) >>> i) % 16 + 16 * (((n / 16 * 17) >>> i) % 16)

/-- The wave function `Σ_i σ^i S^i r` for the translation `S` and a wave function `r` given by a
list, as a function of the code. -/
def orbitN (σ : ℤ) (r : List (ℕ × ℤ)) (n : ℕ) : ℤ :=
  lookCode r n + σ * lookCode r (rotCode 1 n) + lookCode r (rotCode 2 n) +
    σ * lookCode r (rotCode 3 n)

/-- The wave function `orbitN` on the configurations. -/
def orbitSum (σ : ℤ) (r : List (ℕ × ℤ)) : Config 4 → ℤ := orbitN σ r ∘ code

/-- The coefficients of `(A - f X) (v₀ + f v₁ + f² v₂)` vanish. -/
def IsZeroMode (σ : ℤ) (v : Fin 3 → List (ℕ × ℤ)) : Prop := ∀ n < 256,
  hopN (orbitN σ (v 0)) n = 0 ∧
  hopN (orbitN σ (v 1)) n = fieldN (orbitN σ (v 0)) n ∧
  hopN (orbitN σ (v 2)) n = fieldN (orbitN σ (v 1)) n ∧
  fieldN (orbitN σ (v 2)) n = 0

instance (σ : ℤ) (v : Fin 3 → List (ℕ × ℤ)) : Decidable (IsZeroMode σ v) :=
  Nat.decidableBallLT 256 _

/-- The comparison of coefficients in `IsCert`, for the values `V`, `R`, `U`, `F` of the
coefficients of `E_i v`, `r`, `A u`, `X u` at one configuration. -/
def Agree (d e : Fin 4 → ℤ) (V R U F : Fin 3 → ℤ) : Prop :=
  d 0 * V 0 = e 0 * R 0 + U 0 ∧
  d 0 * V 1 + d 1 * V 0 = e 0 * R 1 + e 1 * R 0 + U 1 - F 0 ∧
  d 0 * V 2 + d 1 * V 1 + d 2 * V 0 = e 0 * R 2 + e 1 * R 1 + e 2 * R 0 + U 2 - F 1 ∧
  d 1 * V 2 + d 2 * V 1 + d 3 * V 0 = e 1 * R 2 + e 2 * R 1 + e 3 * R 0 - F 2 ∧
  d 2 * V 2 + d 3 * V 1 = e 2 * R 2 + e 3 * R 1 ∧
  d 3 * V 2 = e 3 * R 2

instance (d e : Fin 4 → ℤ) (V R U F : Fin 3 → ℤ) : Decidable (Agree d e V R U F) := by
  unfold Agree
  infer_instance

/-- The coefficients of `d(f) E_i v(f)` and of `e(f) r(f) + (A - f X) u(f)` agree. -/
def IsCert (σ : ℤ) (i : Fin 4) (d : Fin 4 → ℤ) (v : Fin 3 → List (ℕ × ℤ)) (e : Fin 4 → ℤ)
    (r u : Fin 3 → List (ℕ × ℤ)) : Prop := ∀ n < 256,
  Agree d e (fun k ↦ errorN i (orbitN σ (v k)) n) (fun k ↦ orbitN σ (r k) n)
    (fun k ↦ hopN (orbitN σ (u k)) n) (fun k ↦ fieldN (orbitN σ (u k)) n)

instance (σ : ℤ) (i : Fin 4) (d : Fin 4 → ℤ) (v : Fin 3 → List (ℕ × ℤ)) (e : Fin 4 → ℤ)
    (r u : Fin 3 → List (ℕ × ℤ)) : Decidable (IsCert σ i d v e r u) :=
  Nat.decidableBallLT 256 _

/-! ### Evaluation of the polynomials -/

/-- The value of a polynomial with integer coefficients. -/
def polyVal (f : ℝ) (d : Fin 4 → ℤ) : ℂ := d 0 + f * d 1 + f ^ 2 * d 2 + f ^ 3 * d 3

/-- The wave function `v₀ + f v₁ + f² v₂`. -/
def polyVec (f : ℝ) (σ : ℤ) (v : Fin 3 → List (ℕ × ℤ)) : Config 4 → ℂ :=
  toC (orbitSum σ (v 0)) + (f : ℂ) • toC (orbitSum σ (v 1)) +
    ((f : ℂ) ^ 2) • toC (orbitSum σ (v 2))

/-- The value of `E_i (v₀ + f v₁ + f² v₂)`. -/
def errorVal (f : ℝ) (σ : ℤ) (i : Fin 4) (v : Fin 3 → List (ℕ × ℤ)) : Config 4 → ℂ := fun a ↦
  errorAct i (orbitSum σ (v 0)) a + f * errorAct i (orbitSum σ (v 1)) a +
    f ^ 2 * errorAct i (orbitSum σ (v 2)) a

variable {f : ℝ} {σ : ℤ} {v r u : Fin 3 → List (ℕ × ℤ)}

theorem hamiltonian_mulVec_polyVec (Ja : ℝ) (a : Config 4) :
    (hamiltonian 4 Ja (Ja * f) *ᵥ polyVec f σ u) a =
      Ja * ((hopAct (orbitSum σ (u 0)) a - f * fieldAct (orbitSum σ (u 0)) a) +
        f * (hopAct (orbitSum σ (u 1)) a - f * fieldAct (orbitSum σ (u 1)) a) +
        f ^ 2 * (hopAct (orbitSum σ (u 2)) a - f * fieldAct (orbitSum σ (u 2)) a)) := by
  rw [polyVec, mulVec_add, mulVec_add, mulVec_smul, mulVec_smul, Pi.add_apply, Pi.add_apply,
    Pi.smul_apply, Pi.smul_apply, hamiltonian_mulVec, hamiltonian_mulVec, hamiltonian_mulVec]
  push_cast
  simp only [smul_eq_mul]
  ring

theorem errorTerm_mulVec_polyVec (c₁ c₂ c₃ c₄ : ℝ) :
    errorTerm 4 c₁ c₂ c₃ c₄ *ᵥ polyVec f σ v = (c₁ / 2 : ℂ) • errorVal f σ 0 v +
      (c₂ / 2 : ℂ) • errorVal f σ 1 v + (c₃ : ℂ) • errorVal f σ 2 v +
        (c₄ : ℂ) • errorVal f σ 3 v := by
  funext a
  rw [polyVec, mulVec_add, mulVec_add, mulVec_smul, mulVec_smul, Pi.add_apply, Pi.add_apply,
    Pi.smul_apply, Pi.smul_apply, errorTerm_mulVec, errorTerm_mulVec, errorTerm_mulVec]
  simp only [errorVal, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- A zero mode has the energy zero, for all couplings `J_a` and `J_f = f J_a`. -/
theorem IsZeroMode.hamiltonian_mulVec_eq_zero (h : IsZeroMode σ v) (Ja : ℝ) :
    hamiltonian 4 Ja (Ja * f) *ᵥ polyVec f σ v = 0 := by
  funext a
  obtain ⟨h0, h1, h2, h3⟩ := h (code a) (code_lt a)
  simp only [hamiltonian_mulVec_polyVec, orbitSum, hopAct_code, fieldAct_code]
  rw [h0, h1, h2, h3, Pi.zero_apply]
  push_cast
  ring

/-- **The meaning of a certificate**: `J_a d(f) E_i v = J_a e(f) r + H₀ u`. -/
theorem IsCert.eq {i : Fin 4} {d e : Fin 4 → ℤ} (h : IsCert σ i d v e r u) (Ja : ℝ) :
    (Ja * polyVal f d) • errorVal f σ i v = (Ja * polyVal f e) • polyVec f σ r +
      hamiltonian 4 Ja (Ja * f) *ᵥ polyVec f σ u := by
  funext a
  rw [Pi.add_apply, hamiltonian_mulVec_polyVec]
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h (code a) (code_lt a)
  have h0 := congrArg (Int.cast : ℤ → ℂ) h0
  have h1 := congrArg (Int.cast : ℤ → ℂ) h1
  have h2 := congrArg (Int.cast : ℤ → ℂ) h2
  have h3 := congrArg (Int.cast : ℤ → ℂ) h3
  have h4 := congrArg (Int.cast : ℤ → ℂ) h4
  have h5 := congrArg (Int.cast : ℤ → ℂ) h5
  push_cast at h0 h1 h2 h3 h4 h5
  simp only [Pi.smul_apply, smul_eq_mul, errorVal, polyVec, Pi.add_apply, toC, polyVal, orbitSum,
    hopAct_code, fieldAct_code, errorAct_code, Function.comp_apply]
  linear_combination (Ja : ℂ) * (h0 + f * h1 + f ^ 2 * h2 + f ^ 3 * h3 + f ^ 4 * h4 + f ^ 5 * h5)

end Z2Staircase

end LGT

end
