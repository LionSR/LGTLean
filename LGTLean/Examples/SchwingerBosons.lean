/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.CutoffFlux
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Example: the compact QED link from two Schwinger bosons

The review realizes the link of compact QED in one dimension by two bosonic species `a` and `b`
on every link, through Schwinger's representation of `SU(2)`:
`L_z = (a†a - b†b)/2`, `ℓ = (a†a + b†b)/2`, `L₊ = a†b`, `L₋ = b†a`. The number of bosons on a
link is conserved, so `ℓ` is fixed by it, and `L₊` acts on the states of `N = 2ℓ` bosons as the
ladder operator of spin `ℓ`, integer or half-integer.

The Fock states `|n_a, n_b⟩` are the basis states of `ℤ × ℤ →₀ ℂ` with nonnegative labels. This
file defines the bosonic operators, and proves:

* `L₊ = a† b` is a weighted raising operator by `(1, -1)`, so the link with `U = L₊`, `U† = L₋`
  and the gauge transformations `|n_a, n_b⟩ ↦ c(g)^{n_a} |n_a, n_b⟩` is a gauge link
  (`LGT.AbelianFlux.weightedLink`); the interaction `c† L₊ d + d† L₋ c` of the source is gauge
  invariant;
* `[L_z, L₊] = L₊` everywhere, and `[L₊, L₋] = 2 L_z` on the Fock states;
* the number of bosons commutes with `L₊`;
* on `N = 2ℓ` bosons, `L₊ |ℓ + m, ℓ - m⟩ = √(ℓ(ℓ+1) - m(m+1)) |ℓ + m + 1, ℓ - m - 1⟩`, the
  matrix element of spin `ℓ`, for every `ℓ ∈ ½ ℕ`.

Source: Zohar, Cirac and Reznik, arXiv:1503.02312v2, lines 2056–2085 (`eq:schinw`, `eq:gip`).

## Main results

* `LGT.SchwingerBosons.Lp_eq` — `L₊ = a† b`.
* `LGT.SchwingerBosons.link` — the gauge link.
* `LGT.SchwingerBosons.Lz_mul_Lp_sub`, `LGT.SchwingerBosons.commutator_Lp_Lm_single` — the
  angular momentum relations.
* `LGT.SchwingerBosons.number_mul_Lp` — the number of bosons is conserved.
* `LGT.SchwingerBosons.Lp_single_spin` — the spin-`ℓ` matrix elements.
* `LGT.SchwingerBosons.casimir_single` — `L² = (N/2)(N/2 + 1)`.
-/

noncomputable section

namespace LGT

namespace SchwingerBosons

open AbelianFlux

/-- The square root of a natural number, as a complex number. -/
abbrev sq (n : ℤ) : ℂ :=
  (Real.sqrt n : ℂ)

/-- `a†`: `|n_a, n_b⟩ ↦ √(n_a + 1) |n_a + 1, n_b⟩` on the Fock states. -/
def adag : Module.End ℂ (ℤ × ℤ →₀ ℂ) :=
  raiseW (1, 0) fun x ↦ if 0 ≤ x.1 ∧ 0 ≤ x.2 then sq (x.1 + 1) else 0

/-- `b`: `|n_a, n_b⟩ ↦ √n_b |n_a, n_b - 1⟩` on the Fock states. -/
def b : Module.End ℂ (ℤ × ℤ →₀ ℂ) :=
  lowerW (0, 1) fun x ↦ if 0 ≤ x.1 ∧ 0 ≤ x.2 then sq x.2 else 0

/-- `a`: `|n_a, n_b⟩ ↦ √n_a |n_a - 1, n_b⟩` on the Fock states. -/
def a : Module.End ℂ (ℤ × ℤ →₀ ℂ) :=
  lowerW (1, 0) fun x ↦ if 0 ≤ x.1 ∧ 0 ≤ x.2 then sq x.1 else 0

/-- `b†`: `|n_a, n_b⟩ ↦ √(n_b + 1) |n_a, n_b + 1⟩` on the Fock states. -/
def bdag : Module.End ℂ (ℤ × ℤ →₀ ℂ) :=
  raiseW (0, 1) fun x ↦ if 0 ≤ x.1 ∧ 0 ≤ x.2 then sq (x.2 + 1) else 0

/-- The weight of `L₊` at `|n_a, n_b⟩`: `√((n_a + 1) n_b)` on the Fock states. -/
def wPlus (x : ℤ × ℤ) : ℂ :=
  if 0 ≤ x.1 ∧ 0 ≤ x.2 then sq (x.1 + 1) * sq x.2 else 0

/-- The weight of `L₋` at `|n_a, n_b⟩`: `√(n_a (n_b + 1))` on the Fock states. -/
def wMinus (x : ℤ × ℤ) : ℂ :=
  if 0 ≤ x.1 ∧ 0 ≤ x.2 then sq x.1 * sq (x.2 + 1) else 0

/-- `L₊`, raising `n_a` and lowering `n_b`. -/
def Lp : Module.End ℂ (ℤ × ℤ →₀ ℂ) :=
  raiseW (1, -1) wPlus

/-- `L₋`, lowering `n_a` and raising `n_b`. -/
def Lm : Module.End ℂ (ℤ × ℤ →₀ ℂ) :=
  lowerW (1, -1) wMinus

theorem sq_zero : sq 0 = 0 := by
  simp [sq]

/-- **`L₊ = a† b`.** Source: arXiv:1503.02312v2, line 2067. -/
theorem Lp_eq : Lp = adag * b :=
  Finsupp.lhom_ext fun x z ↦ by
    obtain ⟨p, q⟩ := x
    simp only [Lp, adag, b, Module.End.mul_apply, raiseW_single, lowerW_single, wPlus]
    have hx : ((p, q) : ℤ × ℤ) + (1, -1) = (p, q) - (0, 1) + (1, 0) := by
      ext <;> simp; ring
    rw [hx]
    congr 1
    simp only [Prod.mk_sub_mk, sub_zero]
    by_cases h : 0 ≤ p ∧ 0 ≤ q
    · by_cases h2 : q = 0
      · subst h2
        simp [sq_zero]
      · rw [ite_eq_left h, ite_eq_left h, ite_eq_left ⟨h.1, by omega⟩]
        ring
    · rw [ite_eq_right h, ite_eq_right h]
      simp

/-- The gauge transformations `|n_a, n_b⟩ ↦ c(g)^{n_a} |n_a, n_b⟩`, through the character of the
first label. -/
def pairing {G : Type*} [Group G] (c : G →* ℂˣ) : Multiplicative (ℤ × ℤ) →* G →* ℂˣ :=
  (integerPairing c).comp (AddMonoidHom.toMultiplicative (AddMonoidHom.fst ℤ ℤ))

theorem pairing_u {G : Type*} [Group G] (c : G →* ℂˣ) :
    pairing c (Multiplicative.ofAdd (1, -1)) = c := by
  simp [pairing, integerPairing]

/-- **The Schwinger-boson link** with `U = L₊` and `U† = L₋`: a gauge link of `U(1)`, so the
interaction `c† L₊ d + d† L₋ c` and the electric energy `L_z²` are gauge invariant. Source:
arXiv:1503.02312v2, lines 2069–2079. -/
def link {G : Type*} [Group G] (c : G →* ℂˣ) : GaugeLink (charRep c) (Module.End ℂ (ℤ × ℤ →₀ ℂ)) :=
  weightedLink (pairing c) (1, -1) (pairing_u c) wPlus wMinus

theorem link_U {G : Type*} [Group G] (c : G →* ℂˣ) : (link c).U = Matrix.of fun _ _ ↦ Lp :=
  rfl

theorem link_Urev {G : Type*} [Group G] (c : G →* ℂˣ) : (link c).Urev = Matrix.of fun _ _ ↦ Lm :=
  rfl

/-- `L_z = (n_a - n_b)/2`. -/
def Lz : Module.End ℂ (ℤ × ℤ →₀ ℂ) :=
  fluxOperator fun x ↦ ((x.1 - x.2 : ℤ) : ℂ) / 2

/-- The number of bosons `n_a + n_b = 2ℓ`. -/
def number : Module.End ℂ (ℤ × ℤ →₀ ℂ) :=
  fluxOperator fun x ↦ ((x.1 + x.2 : ℤ) : ℂ)

/-- **`[L_z, L₊] = L₊`.** -/
theorem Lz_mul_Lp_sub : Lz * Lp - Lp * Lz = Lp :=
  Finsupp.lhom_ext fun x z ↦ by
    simp only [Lz, Lp, fluxOperator, LinearMap.sub_apply, Module.End.mul_apply, raiseW_single,
      diagEnd_single, ← Finsupp.single_sub, Prod.fst_add, Prod.snd_add]
    congr 1
    push_cast
    ring

/-- **The number of bosons is conserved**: `N̂ L₊ = L₊ N̂`, so `ℓ` is fixed on every link. Source:
arXiv:1503.02312v2, lines 2071–2073. -/
theorem number_mul_Lp : number * Lp = Lp * number :=
  Finsupp.lhom_ext fun x z ↦ by
    simp only [number, Lp, fluxOperator, Module.End.mul_apply, raiseW_single, diagEnd_single,
      Prod.fst_add, Prod.snd_add]
    congr 1
    push_cast
    ring

theorem sq_mul_sq {n : ℤ} (hn : 0 ≤ n) : sq n * sq n = n := by
  rw [sq, ← Complex.ofReal_mul, Real.mul_self_sqrt (by exact_mod_cast hn)]
  push_cast
  rfl

/-- `L₊ L₋ |n_a, n_b⟩ = n_a (n_b + 1) |n_a, n_b⟩` on the Fock states. -/
theorem Lp_mul_Lm_single {x : ℤ × ℤ} (h1 : 0 ≤ x.1) (h2 : 0 ≤ x.2) (z : ℂ) :
    (Lp * Lm) (Finsupp.single x z) = Finsupp.single x ((x.1 * (x.2 + 1) : ℤ) * z) := by
  simp only [Lp, Lm, Module.End.mul_apply, raiseW_single, lowerW_single, wPlus, wMinus,
    sub_add_cancel, h1, h2, and_self, ite_true]
  by_cases h0 : x.1 = 0
  · simp [h0, sq_zero]
  · have h' : 0 ≤ (x - (1, -1)).1 ∧ 0 ≤ (x - (1, -1)).2 := by
      constructor <;> simp <;> omega
    rw [ite_eq_left h']
    congr 1
    have e1 : (x - (1, -1)).1 + 1 = x.1 := by simp
    have e2 : (x - (1, -1)).2 = x.2 + 1 := by simp
    rw [e1, e2]
    calc sq x.1 * sq (x.2 + 1) * (sq x.1 * sq (x.2 + 1) * z) =
        (sq x.1 * sq x.1) * (sq (x.2 + 1) * sq (x.2 + 1)) * z := by ring
      _ = _ := by
        rw [sq_mul_sq h1, sq_mul_sq (by omega)]
        push_cast
        ring

/-- `L₋ L₊ |n_a, n_b⟩ = (n_a + 1) n_b |n_a, n_b⟩` on the Fock states. -/
theorem Lm_mul_Lp_single {x : ℤ × ℤ} (h1 : 0 ≤ x.1) (h2 : 0 ≤ x.2) (z : ℂ) :
    (Lm * Lp) (Finsupp.single x z) = Finsupp.single x (((x.1 + 1) * x.2 : ℤ) * z) := by
  simp only [Lp, Lm, Module.End.mul_apply, raiseW_single, lowerW_single, wPlus, wMinus,
    add_sub_cancel_right, h1, h2, and_self, ite_true]
  by_cases h0 : x.2 = 0
  · simp [h0, sq_zero]
  · have h' : 0 ≤ (x + (1, -1)).1 ∧ 0 ≤ (x + (1, -1)).2 := by
      constructor <;> simp <;> omega
    rw [ite_eq_left h']
    congr 1
    have e1 : (x + (1, -1)).1 = x.1 + 1 := by simp
    have e2 : (x + (1, -1)).2 + 1 = x.2 := by simp
    rw [e1, e2]
    calc sq (x.1 + 1) * sq x.2 * (sq (x.1 + 1) * sq x.2 * z) =
        (sq (x.1 + 1) * sq (x.1 + 1)) * (sq x.2 * sq x.2) * z := by ring
      _ = _ := by
        rw [sq_mul_sq (by omega), sq_mul_sq h2]
        push_cast
        ring

/-- **`[L₊, L₋] = 2 L_z`** on the Fock states. -/
theorem commutator_Lp_Lm_single {x : ℤ × ℤ} (h1 : 0 ≤ x.1) (h2 : 0 ≤ x.2) (z : ℂ) :
    (Lp * Lm - Lm * Lp) (Finsupp.single x z) = 2 • Lz (Finsupp.single x z) := by
  rw [LinearMap.sub_apply, Lp_mul_Lm_single h1 h2, Lm_mul_Lp_single h1 h2, ← Finsupp.single_sub,
    Lz, fluxOperator, diagEnd_single, Finsupp.smul_single]
  congr 1
  push_cast
  ring

/-- **The spin-`ℓ` matrix elements**: on `N = 2ℓ` bosons, with `n_a = ℓ + m` and `n_b = ℓ - m`,
`L₊` has the matrix element `√(ℓ(ℓ+1) - m(m+1))`; this covers half-integer `ℓ`. Source:
arXiv:1503.02312v2, lines 2063–2073. -/
theorem Lp_single_spin {x : ℤ × ℤ} (h1 : 0 ≤ x.1) (h2 : 0 ≤ x.2) (z : ℂ) :
    Lp (Finsupp.single x z) = Finsupp.single (x + (1, -1))
      ((Real.sqrt (((x.1 + x.2 : ℤ) / 2 : ℝ) * ((x.1 + x.2 : ℤ) / 2 + 1) -
        ((x.1 - x.2 : ℤ) / 2 : ℝ) * ((x.1 - x.2 : ℤ) / 2 + 1)) : ℂ) * z) := by
  simp only [Lp, raiseW_single, wPlus, h1, h2, and_self, ite_true]
  congr 2
  have h0 : (0 : ℝ) ≤ ((x.1 + 1 : ℤ) : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) ≤ x.1 + 1)
  rw [sq, sq, ← Complex.ofReal_mul, ← Real.sqrt_mul h0]
  congr 2
  push_cast
  ring

/-- The Casimir `L² = L_z² + (L₊ L₋ + L₋ L₊)/2`. -/
def casimir : Module.End ℂ (ℤ × ℤ →₀ ℂ) :=
  Lz * Lz + (1 / 2 : ℂ) • (Lp * Lm + Lm * Lp)

/-- **`L² = (N/2)(N/2 + 1)`** on the Fock states: the Casimir is fixed by the number of bosons,
`ℓ = N/2`. With two pairs of oscillators of equal numbers, as in the prepotential formulation of
`SU(2)`, the left and right Casimirs agree. Source: arXiv:1503.02312v2, `eq:schinw` and
lines 2127–2133. -/
theorem casimir_single {x : ℤ × ℤ} (h1 : 0 ≤ x.1) (h2 : 0 ≤ x.2) (z : ℂ) :
    casimir (Finsupp.single x z) =
      Finsupp.single x (((x.1 + x.2 : ℤ) / 2 : ℂ) * ((x.1 + x.2 : ℤ) / 2 + 1) * z) := by
  simp only [casimir, LinearMap.add_apply, LinearMap.smul_apply, Module.End.mul_apply]
  rw [← Module.End.mul_apply Lp, ← Module.End.mul_apply Lm, Lp_mul_Lm_single h1 h2,
    Lm_mul_Lp_single h1 h2]
  simp only [Lz, fluxOperator, diagEnd_single, ← Finsupp.single_add, Finsupp.smul_single,
    smul_eq_mul]
  congr 1
  push_cast
  ring

end SchwingerBosons

end LGT

end
