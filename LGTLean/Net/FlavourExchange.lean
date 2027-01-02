/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.FermionOccupation
import Mathlib.Data.Matrix.Basic

/-!
# The exchange of the flavours of two fermions

Let `ψ_{x,a}` be fermionic modes labelled by a site `x` and a flavour `a` in a finite set, in any
algebra. The operators `S_x^{ab} = ψ†_{x,a} ψ_{x,b}` generate the rotations of the flavours at `x`,
`N_x = Σ_a S_x^{aa}` is the number of fermions and
```
Π_{xy} = Σ_{a,b} S_x^{ab} S_y^{ba}
```
the exchange. If one fermion sits at `x` and one at `y`, `Π_{xy}` exchanges their flavours. A hop
`h = Σ_a ψ†_{x,a} ψ_{y,a}` from `y` to `x ≠ y`, its return `h' = Σ_a ψ†_{y,a} ψ_{x,a}`, and the
two in the other order add up, for every occupation of the two sites, to
```
h h' + h' h = N_x + N_y - 2 Π_{xy} .
```
For one flavour this is `(n_x - n_y)²`. This is the algebra behind the Heisenberg exchange of
fermions with a strong repulsion, or with a strong electric field energy of a lattice gauge theory.
For two flavours `Π_{xy} = 2 S⃗_x · S⃗_y + N_x N_y / 2` with the spin operators
`S⃗_x = ½ Σ_{ab} ψ†_{x,a} σ⃗_{ab} ψ_{x,b}`.

The adjoint is not used: `ψ†` need not be the adjoint of `ψ`. This file mentions no gauge theory and
belongs in QICLean. The statements are not taken from a source.

## Main definitions

* `ManyBody.flavourUnit`, `ManyBody.siteNumber`, `ManyBody.flavourExchange`, `ManyBody.flavourSpin`,
  `ManyBody.spinDot`.

## Main results

* `ManyBody.IsFermionModes.hop_mul_hop_add_hop_mul_hop` — **a hop and its return**.
* `ManyBody.IsFermionModes.flavourExchange_mul` — `Π_{xy}` exchanges the flavours of two fermions.
* `ManyBody.IsFermionModes.commute_flavourExchange_sum` — `Π_{xy}` commutes with the global
  rotations of the flavours.
* `ManyBody.flavourExchange_two` — the spin form for two flavours.
* `ManyBody.smul_flavourExchange_sub_one_mul` — the exchange on the states with one fermion at every
  site as a product of spins.
-/

open Finset

noncomputable section

namespace ManyBody

variable {V Φ 𝒜 : Type*} [Ring 𝒜]

/-- The operator `S_x^{ab} = ψ†_{x,a} ψ_{x,b}`. -/
def flavourUnit (cd c : V × Φ → 𝒜) (x : V) (a b : Φ) : 𝒜 := cd (x, a) * c (x, b)

variable [Fintype Φ]

/-- The number of fermions `N_x = Σ_a ψ†_{x,a} ψ_{x,a}` at the site `x`. -/
def siteNumber (cd c : V × Φ → 𝒜) (x : V) : 𝒜 := ∑ a, flavourUnit cd c x a a

/-- **The exchange of the flavours** at two sites, `Π_{xy} = Σ_{ab} S_x^{ab} S_y^{ba}`. -/
def flavourExchange (cd c : V × Φ → 𝒜) (x y : V) : 𝒜 :=
  ∑ a, ∑ b, flavourUnit cd c x a b * flavourUnit cd c y b a

/-- For one flavour the exchange is the product of the occupation numbers. -/
theorem flavourExchange_of_unique [Unique Φ] (cd c : V × Φ → 𝒜) (x y : V) :
    flavourExchange cd c x y = siteNumber cd c x * siteNumber cd c y := by
  simp [flavourExchange, siteNumber]

variable [Algebra ℂ 𝒜]

/-- The bilinear `½ Σ_{ab} ψ†_{x,a} M_{ab} ψ_{x,b}` of a matrix on the flavours: for two flavours
and the Pauli matrices these are the components of the spin at `x`. -/
def flavourSpin (cd c : V × Φ → 𝒜) (M : Matrix Φ Φ ℂ) (x : V) : 𝒜 :=
  (1 / 2 : ℂ) • ∑ a, ∑ b, M a b • flavourUnit cd c x a b

/-- **The scalar product `S⃗_x · S⃗_y` of the spins at two sites**, for two flavours, with
`S⃗_x = ½ Σ_{ab} ψ†_{x,a} σ⃗_{ab} ψ_{x,b}` and the Pauli matrices `σ⃗`. -/
def spinDot (cd c : V × Fin 2 → 𝒜) (x y : V) : 𝒜 :=
  flavourSpin cd c !![0, 1; 1, 0] x * flavourSpin cd c !![0, 1; 1, 0] y +
    flavourSpin cd c !![0, -Complex.I; Complex.I, 0] x *
      flavourSpin cd c !![0, -Complex.I; Complex.I, 0] y +
    flavourSpin cd c !![1, 0; 0, -1] x * flavourSpin cd c !![1, 0; 0, -1] y

/-- **For two flavours the exchange is the scalar product of the spins**,
`Π_{xy} = 2 S⃗_x · S⃗_y + N_x N_y / 2`, for every occupation of the sites. -/
theorem flavourExchange_two (cd c : V × Fin 2 → 𝒜) (x y : V) :
    flavourExchange cd c x y =
      (2 : ℂ) • spinDot cd c x y + (1 / 2 : ℂ) • (siteNumber cd c x * siteNumber cd c y) := by
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  simp only [flavourExchange, spinDot, flavourSpin, siteNumber, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    zero_smul, one_smul, zero_add, add_zero, smul_mul_smul_comm, mul_add, add_mul, neg_mul,
    mul_neg, neg_neg, hI]
  simp only [smul_mul_assoc, mul_smul_comm]
  module

/-- **The Heisenberg exchange**: for two flavours and the electric energy `(g² / 2) Σ_e E_e²`, that
is `λ = g² / 2`, the exchange term `(2 |t|² / λ) (Π_{xy} - 1)` is
`(8 |t|² / g²) (S⃗_x · S⃗_y - 1/4)` on the states with one fermion at every vertex. -/
theorem smul_flavourExchange_sub_one_mul {cd c : V × Fin 2 → 𝒜} {B : 𝒜}
    (hN : ∀ v, siteNumber cd c v * B = B) (r g : ℝ)
    (x y : V) :
    (2 * r ^ 2 / (g ^ 2 / 2)) • ((flavourExchange cd c x y - 1) * B) =
      (8 * r ^ 2 / g ^ 2) • ((spinDot cd c x y - algebraMap ℂ 𝒜 (1 / 4)) * B) := by
  have h1 : (flavourExchange cd c x y - 1) * B =
      (2 : ℝ) • ((spinDot cd c x y - algebraMap ℂ 𝒜 (1 / 4)) * B) := by
    rw [flavourExchange_two, sub_mul, add_mul, smul_mul_assoc, smul_mul_assoc, mul_assoc _ _ B, hN,
      hN, one_mul, sub_mul, ← Algebra.smul_def, ← Complex.coe_smul, Complex.ofReal_ofNat]
    module
  rw [h1, smul_smul]
  congr 1
  ring

namespace IsFermionModes

variable [DecidableEq V] [DecidableEq Φ] {𝒞 : Type*} [CommRing 𝒞] [Algebra ℂ 𝒞] {φ : 𝒞 →ₐ[ℂ] 𝒜}
  {cd c : V × Φ → 𝒜} (h : IsFermionModes φ cd c)
include h

section Units

omit [Fintype Φ]

/-- `S_x^{ab} ψ†_{z,e} = ψ†_{z,e} S_x^{ab} + δ_{xz} δ_{be} ψ†_{x,a}`. -/
theorem flavourUnit_mul_cd (x z : V) (a b e : Φ) : flavourUnit cd c x a b * cd (z, e) =
    cd (z, e) * flavourUnit cd c x a b + if x = z ∧ b = e then cd (x, a) else 0 := by
  have h1 := eq_sub_of_add_eq (h.c_cd (x, b) (z, e))
  have h2 := eq_neg_of_add_eq_zero_left (h.cd_cd (x, a) (z, e))
  rw [flavourUnit, mul_assoc, h1, mul_sub, ← mul_assoc, h2, neg_mul, sub_neg_eq_add, mul_assoc,
    add_comm]
  congr 1
  simp only [Prod.mk.injEq]
  split_ifs <;> simp

/-- `S_x^{ab} ψ_{z,e} = ψ_{z,e} S_x^{ab} - δ_{xz} δ_{ae} ψ_{x,b}`. -/
theorem flavourUnit_mul_c (x z : V) (a b e : Φ) : flavourUnit cd c x a b * c (z, e) =
    c (z, e) * flavourUnit cd c x a b - if z = x ∧ e = a then c (x, b) else 0 := by
  have h1 := eq_sub_of_add_eq' (h.c_cd (z, e) (x, a))
  have h2 := eq_neg_of_add_eq_zero_left (h.c_c (x, b) (z, e))
  rw [flavourUnit, mul_assoc, h2, mul_neg, ← mul_assoc, h1, sub_mul, neg_sub, mul_assoc]
  congr 1
  simp only [Prod.mk.injEq]
  split_ifs <;> simp

/-- **The operators `S_x^{ab}` generate the rotations of the flavours**:
`[S_x^{ab}, S_z^{de}] = δ_{xz} (δ_{bd} S_x^{ae} - δ_{ea} S_x^{db})`. -/
theorem flavourUnit_mul_flavourUnit (x z : V) (a b d e : Φ) :
    flavourUnit cd c x a b * flavourUnit cd c z d e =
      flavourUnit cd c z d e * flavourUnit cd c x a b +
        if x = z then (if b = d then flavourUnit cd c x a e else 0) -
          (if e = a then flavourUnit cd c x d b else 0) else 0 := by
  rw [flavourUnit.eq_1 cd c z, ← mul_assoc, h.flavourUnit_mul_cd, add_mul, mul_assoc,
    h.flavourUnit_mul_c, mul_sub, ← mul_assoc]
  by_cases hx : x = z
  · subst hx
    simp only [true_and, ite_true, flavourUnit]
    split_ifs <;> noncomm_ring
  · simp [hx, Ne.symm hx]

theorem commute_flavourUnit {x z : V} (hxz : x ≠ z) (a b d e : Φ) :
    Commute (flavourUnit cd c x a b) (flavourUnit cd c z d e) := by
  rw [Commute, SemiconjBy, h.flavourUnit_mul_flavourUnit, ite_eq_right hxz, add_zero]

/-- Two hops between the sites `x ≠ y`, for given flavours:
`ψ†_{x,a} ψ_{y,b} ψ†_{y,d} ψ_{x,e} = δ_{bd} S_x^{ae} - S_x^{ae} S_y^{db}`. -/
theorem hopUnit_mul_hopUnit {x y : V} (hxy : x ≠ y) (a b d e : Φ) :
    cd (x, a) * c (y, b) * (cd (y, d) * c (x, e)) =
      (if b = d then flavourUnit cd c x a e else 0) -
        flavourUnit cd c x a e * flavourUnit cd c y d b := by
  have h1 := eq_sub_of_add_eq (h.c_cd (y, b) (y, d))
  have h2 := h.flavourUnit_mul_c y x d b e
  rw [ite_eq_right fun h' ↦ hxy h'.1, sub_zero] at h2
  rw [(h.commute_flavourUnit hxy a e d b).eq]
  have h3 := h.flavourUnit_mul_cd y x d b a
  rw [ite_eq_right fun h' ↦ hxy h'.1.symm, add_zero] at h3
  calc cd (x, a) * c (y, b) * (cd (y, d) * c (x, e))
      = cd (x, a) * (c (y, b) * cd (y, d)) * c (x, e) := by noncomm_ring
    _ = cd (x, a) * (if b = d then 1 else 0) * c (x, e) -
        cd (x, a) * (flavourUnit cd c y d b * c (x, e)) := by
        rw [h1, flavourUnit]
        simp only [Prod.mk.injEq, true_and]
        noncomm_ring
    _ = _ := by
        rw [h2, ← mul_assoc, flavourUnit.eq_1 cd c x, ← mul_assoc, h3, mul_assoc _ _ (c (x, e)),
          mul_assoc _ _ (c (x, e)), h2]
        split_ifs <;> simp [mul_assoc]

end Units

theorem flavourExchange_comm {x y : V} (hxy : x ≠ y) :
    flavourExchange cd c x y = flavourExchange cd c y x := by
  rw [flavourExchange, sum_comm]
  exact sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ (h.commute_flavourUnit hxy _ _ _ _).eq

/-- **A hop and its return**: for `x ≠ y`,
`Σ_a ψ†_{x,a} ψ_{y,a} · Σ_b ψ†_{y,b} ψ_{x,b} = N_x - Π_{xy}`. -/
theorem hop_mul_hop {x y : V} (hxy : x ≠ y) :
    (∑ a, cd (x, a) * c (y, a)) * ∑ b, cd (y, b) * c (x, b) =
      siteNumber cd c x - flavourExchange cd c x y := by
  simp only [sum_mul_sum, h.hopUnit_mul_hopUnit hxy, sum_sub_distrib, sum_ite_eq, mem_univ,
    ite_true]
  rfl

/-- **A hop and its return, in both orders**: `h h' + h' h = N_x + N_y - 2 Π_{xy}`, for every
occupation of the sites `x ≠ y`. -/
theorem hop_mul_hop_add_hop_mul_hop {x y : V} (hxy : x ≠ y) :
    (∑ a, cd (x, a) * c (y, a)) * (∑ b, cd (y, b) * c (x, b)) +
        (∑ b, cd (y, b) * c (x, b)) * (∑ a, cd (x, a) * c (y, a)) =
      siteNumber cd c x + siteNumber cd c y - 2 • flavourExchange cd c x y := by
  rw [h.hop_mul_hop hxy, h.hop_mul_hop hxy.symm, h.flavourExchange_comm hxy.symm]
  abel

/-- **`Π_{xy}` exchanges the flavours of a fermion at `x` and a fermion at `y`**: on a state `Ω`
without fermions at these sites,
`Π_{xy} ψ†_{x,d} ψ†_{y,e} Ω = ψ†_{x,e} ψ†_{y,d} Ω`. -/
theorem flavourExchange_mul {x y : V} (hxy : x ≠ y) {Ω : 𝒜} (hx : ∀ a, c (x, a) * Ω = 0)
    (hy : ∀ a, c (y, a) * Ω = 0) (d e : Φ) :
    flavourExchange cd c x y * (cd (x, d) * cd (y, e) * Ω) = cd (x, e) * cd (y, d) * Ω := by
  have hx0 (a b : Φ) : flavourUnit cd c x a b * Ω = 0 := by
    rw [flavourUnit, mul_assoc, hx, mul_zero]
  have hy0 (a b : Φ) : flavourUnit cd c y a b * Ω = 0 := by
    rw [flavourUnit, mul_assoc, hy, mul_zero]
  have key (a b : Φ) : flavourUnit cd c x a b * flavourUnit cd c y b a *
      (cd (x, d) * cd (y, e) * Ω) = if a = e ∧ b = d then cd (x, e) * cd (y, d) * Ω else 0 := by
    have h1 := h.flavourUnit_mul_cd y x b a d
    rw [ite_eq_right fun h' ↦ hxy h'.1.symm, add_zero] at h1
    have h2 : flavourUnit cd c y b a * (cd (x, d) * cd (y, e) * Ω) =
        if a = e then cd (x, d) * cd (y, b) * Ω else 0 := by
      rw [← mul_assoc, ← mul_assoc, h1, mul_assoc (cd (x, d)), h.flavourUnit_mul_cd, mul_add,
        add_mul, mul_assoc, mul_assoc (cd (y, e)), hy0, mul_zero, mul_zero, zero_add]
      simp only [true_and]
      split_ifs <;> simp
    have h3 : flavourUnit cd c x a b * (cd (x, d) * cd (y, b) * Ω) =
        if b = d then cd (x, a) * cd (y, b) * Ω else 0 := by
      have h4 := h.flavourUnit_mul_cd x y a b b
      rw [ite_eq_right fun h' ↦ hxy h'.1, add_zero] at h4
      rw [← mul_assoc, ← mul_assoc, h.flavourUnit_mul_cd, add_mul, mul_assoc, h4, add_mul,
        mul_assoc, mul_assoc (cd (y, b)), hx0, mul_zero, mul_zero, zero_add]
      simp only [true_and]
      split_ifs <;> simp
    rw [mul_assoc, h2]
    by_cases ha : a = e
    · subst ha
      rw [ite_eq_left rfl, h3]
      by_cases hb : b = d
      · subst hb; simp
      · simp [hb]
    · simp [ha]
  simp only [flavourExchange, sum_mul, key, ite_and]
  simp

/-- **The exchange commutes with the global rotations of the flavours**, generated by
`Σ_{z ∈ s} S_z^{ab}` for the sites `s ∋ x, y`. -/
theorem commute_flavourExchange_sum {x y : V} (hxy : x ≠ y) {s : Finset V} (hx : x ∈ s)
    (hy : y ∈ s) (a b : Φ) :
    Commute (flavourExchange cd c x y) (∑ z ∈ s, flavourUnit cd c z a b) := by
  have hy' : y ∈ s.erase x := mem_erase.mpr ⟨hxy.symm, hy⟩
  rw [← add_sum_erase _ _ hx, ← add_sum_erase _ _ hy', ← add_assoc]
  refine Commute.add_right ?_ (Commute.sum_right _ _ _ fun z hz ↦ ?_)
  · have key (d e : Φ) : flavourUnit cd c x d e * flavourUnit cd c y e d *
          (flavourUnit cd c x a b + flavourUnit cd c y a b) =
        (flavourUnit cd c x a b + flavourUnit cd c y a b) *
            (flavourUnit cd c x d e * flavourUnit cd c y e d) +
          (((if e = a then flavourUnit cd c x d b * flavourUnit cd c y a d else 0) -
              (if b = d then flavourUnit cd c x a e * flavourUnit cd c y e b else 0)) +
            ((if d = a then flavourUnit cd c x a e * flavourUnit cd c y e b else 0) -
              (if b = e then flavourUnit cd c x d b * flavourUnit cd c y a d else 0))) := by
      have h1 := h.flavourUnit_mul_flavourUnit x x d e a b
      have h2 := h.flavourUnit_mul_flavourUnit y y e d a b
      have h3 := (h.commute_flavourUnit hxy a b e d).eq
      have h4 := (h.commute_flavourUnit hxy d e a b).eq
      rw [ite_eq_left rfl] at h1 h2
      have e1 : flavourUnit cd c x d e * flavourUnit cd c y e d * flavourUnit cd c x a b =
          flavourUnit cd c x d e * flavourUnit cd c x a b * flavourUnit cd c y e d := by
        rw [mul_assoc, ← h3, mul_assoc]
      have e2 : flavourUnit cd c x d e * flavourUnit cd c y e d * flavourUnit cd c y a b =
          flavourUnit cd c x d e * (flavourUnit cd c y e d * flavourUnit cd c y a b) :=
        mul_assoc _ _ _
      have e3 : flavourUnit cd c y a b * (flavourUnit cd c x d e * flavourUnit cd c y e d) =
          flavourUnit cd c x d e * (flavourUnit cd c y a b * flavourUnit cd c y e d) := by
        rw [← mul_assoc, ← h4, mul_assoc]
      rw [mul_add, e1, e2, h1, h2, add_mul, add_mul (flavourUnit cd c x a b), e3]
      split_ifs <;> subst_vars <;> noncomm_ring
    rw [Commute, SemiconjBy, flavourExchange]
    simp only [sum_mul, mul_sum, key, sum_add_distrib, sum_sub_distrib]
    simp
  · obtain ⟨hzy, hz⟩ := mem_erase.mp hz
    have hzx := (mem_erase.mp hz).1
    exact Commute.sum_left _ _ _ fun d _ ↦ Commute.sum_left _ _ _ fun e _ ↦
      (h.commute_flavourUnit (Ne.symm hzx) _ _ _ _).mul_left
        (h.commute_flavourUnit (Ne.symm hzy) _ _ _ _)

end IsFermionModes

end ManyBody
