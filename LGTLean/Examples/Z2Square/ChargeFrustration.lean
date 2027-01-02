/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.Z2Square.SignedDuality
import LGTLean.Examples.Z2Square.FrustrationCost
import LGTLean.Net.SectorMaximum

/-!
# The cost of a reversed plaquette sign at fixed static charges

Consider on the states of the links of the `L × L` torus the Hamiltonian

`H_r = a Σ_e (1 - X_e) - b Σ_p r_p W_p`, `a ≥ 0`, `b > 0`, `r_p = ±1`.

Fix static charges `s` with `Π_v s_v = 1`, that is the eigenvalues of the products `A_v` of the
`X_e` at the vertices, and the values `w` of the two 't Hooft loops. The lowest energy of `H_r` at
fixed `(s, w)` depends on `r` only through `Π_p r_p`. Let `E` be its value for `Π_p r_p = 1` and
`E + D` its value for `Π_p r_p = -1`. We prove

`D(1, 1) ≤ D(s, w) ≤ 2 b`,

where the lower bound `D(1, 1)` is the cost without charges and with trivial 't Hooft loops,
`LGT.Z2.frustrationCost L a b`.

*Proof.* By duality (`LGT.Z2.signedEigenspaceEquiv`), `D` is the difference of the largest
eigenvalues on the even and on the odd functions of the spins in an Ising model in a transverse
field, whose couplings have signs determined by `(s, w)`. A correlation inequality for two copies
of the model compares this difference with that of the model without signs. Multiplication of an
even eigenfunction by one spin gives the upper bound.

## Main definitions

* `LGT.Z2.IsClassMinimum`: the lowest eigenvalue at fixed charges and 't Hooft loops.
* `LGT.Z2.IsParityMaximum`: the largest eigenvalue of the dual model on functions of given parity.

## Main results

* `LGT.Z2.exists_isClassMinimum`: the lowest eigenvalue exists.
* `LGT.Z2.exists_class_frustration`: the two bounds for `D`.
* `LGT.Z2.exists_trivial_class_frustration`: equality without charges and with trivial loops.
-/

open LGT.GroupElement (sgn)
open Matrix Finset ManyBody

noncomputable section

namespace LGT.Z2

open GroupElement Ising Ising.Boundary FieldResponse

variable {L : ℕ} [NeZero L]

local notation "𝕍" => ZMod L × ZMod L
local notation "𝓗" => StateSpace (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool)
local notation "𝒞" => ((ZMod L × ZMod L) × Bool → ℤˣ)

local notation "𝕌" => (Fin 2 → ZMod L) → Multiplicative (ZMod 2)
local notation "𝕁" => (Fin 2 → ZMod L) × Fin 2 → ℤˣ

variable {a b : ℝ} {s : ZMod L × ZMod L → ℤˣ} {w : ℤˣ × ℤˣ}

/-- `E` is the lowest eigenvalue of `A` at the static charges `s` and the values `w` of the 't
Hooft loops: it is an eigenvalue there, and all eigenvalues there are real and at least `E`. -/
def IsClassMinimum (A : Module.End ℂ 𝓗) (s : 𝕍 → ℤˣ) (w : ℤˣ × ℤˣ) (E : ℝ) : Prop :=
  HasClassEigenvalue A s w E ∧
  ∀ z : ℂ, HasClassEigenvalue A s w z → ∃ t : ℝ, z = t ∧ E ≤ t

theorem IsClassMinimum.unique {A : Module.End ℂ 𝓗} {E F : ℝ}
    (h : IsClassMinimum A s w E) (h' : IsClassMinimum A s w F) : E = F := by
  obtain ⟨t, ht, h1⟩ := h.2 _ h'.1
  obtain ⟨u, hu, h2⟩ := h'.2 _ h.1
  rw [← Complex.ofReal_injective ht] at h1
  rw [← Complex.ofReal_injective hu] at h2
  exact le_antisymm h1 h2

/-- `v` is the largest eigenvalue of the matrix of the Ising model with the signs `J` of the
couplings on the real functions of the spins of parity `ε`: it is an eigenvalue with such an
eigenfunction, and it bounds the quadratic form on all such functions. -/
def IsParityMaximum (J : 𝕁) (a b : ℝ) (ε : ℤˣ) (v : ℝ) : Prop :=
  (∃ f : 𝕌 → ℝ, f ≠ 0 ∧ (∀ U, f (flipAll U) = ((ε : ℤ) : ℝ) * f U) ∧
    twistedMatrix J a b *ᵥ f = v • f) ∧
  ∀ f : 𝕌 → ℝ, (∀ U, f (flipAll U) = ((ε : ℤ) : ℝ) * f U) →
    form (twistedMatrix J a b) f ≤ v * ∑ U, f U ^ 2

/-- The largest eigenvalue on the functions of given parity exists. -/
theorem exists_isParityMaximum (J : 𝕁) (a b : ℝ) (ε : ℤˣ) :
    ∃ v, IsParityMaximum J a b ε v := by
  let P (f : 𝕌 → ℝ) := ∀ U, f (flipAll U) = ((ε : ℤ) : ℝ) * f U
  have hp : ∀ f, P f → ∀ t : ℝ, P (twistedMatrix J a b *ᵥ f - t • f) := by
    intro f hf t U
    have hu : (twistedMatrix J a b *ᵥ f) (flipAll U) =
        ((ε : ℤ) : ℝ) * (twistedMatrix J a b *ᵥ f) U := by
      simp only [mulVec, dotProduct]
      rw [← Equiv.sum_comp flipAll, mul_sum]
      exact sum_congr rfl fun V _ ↦ by rw [twistedMatrix_flipAll, hf, mul_left_comm]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hu, hf U]
    ring
  obtain ⟨f, hf, hn⟩ : ∃ f, P f ∧ f ≠ 0 := by
    rcases Int.units_eq_one_or ε with rfl | rfl
    · exact ⟨fun _ ↦ 1, fun _ ↦ by simp, fun h ↦ one_ne_zero (congrFun h 1)⟩
    · refine ⟨fun U ↦ sgn (U 0), fun U ↦ ?_, fun h ↦ ?_⟩
      · have ht : sgn (flipAll U 0) = -sgn (U 0) := signR_ofAdd_mul _
        simpa using ht
      · have he : sgn ((1 : 𝕌) 0) = 0 := congrFun h 1
        rcases GroupElement.sgn_eq ((1 : 𝕌) 0) with h | h <;> linarith
  obtain ⟨v, g, hg, hg0, he, hu⟩ := exists_max_on (isHermitian_twistedMatrix J a b) hp hf hn
  exact ⟨v, ⟨g, hg0, hg, he⟩, hu⟩

/-- Let `j` be signs on the links whose products at the vertices are `s` and along the two loops
are given by `w`. If `v` is the largest eigenvalue of the dual model with the signs `j` on the
functions of parity `Π_p r_p`, the lowest energy of the gauge theory with the plaquette signs `r` is
`-v - b L²`. -/
theorem IsParityMaximum.isClassMinimum {j : 𝒞}
    (h1 : ∀ v, linkCharacter j (starConfig v) = s v)
    (h2 : ∀ u, linkCharacter j (windingConfig u) = sectorSign w u)
    (r : 𝕍 → ℤˣ) {v : ℝ} (hv : IsParityMaximum (dualSigns j) a b (∏ p, r p) v) :
    IsClassMinimum (plaquetteHamiltonian a (fun p ↦ b * ((r p : ℤ) : ℂ))) s w
      (-v - b * L ^ 2) := by
  constructor
  · obtain ⟨f, hn, hp, he⟩ := hv.1
    rw [hasClassEigenvalue_iff h1 h2]
    refine ⟨fun U ↦ f U, fun h ↦ hn (funext fun U ↦ Complex.ofReal_eq_zero.mp
      (congrFun h U)), ?_, ?_⟩
    · intro U
      have h := congrArg (fun t : ℝ ↦ (t : ℂ)) (hp U)
      simpa only [Complex.ofReal_mul, Complex.ofReal_intCast] using h
    · have hshift : -((-v - b * L ^ 2 : ℝ) : ℂ) - ((b * L ^ 2 : ℝ) : ℂ) = v := by
        push_cast
        ring
      rw [hshift]
      funext U
      have hh := congrArg (fun y : ℝ ↦ (y : ℂ)) (congrFun he U)
      simpa only [mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul,
        Complex.ofReal_sum, Complex.ofReal_mul] using hh
  · intro z hz
    obtain ⟨f, hn, hp, he⟩ := (hasClassEigenvalue_iff h1 h2 r a b z).mp hz
    obtain ⟨t, ht, htv⟩ := parity_eigenvalue_le (isHermitian_twistedMatrix _ _ _) hv.2 hn
      (fun U ↦ by rw [Complex.ofReal_intCast]; exact hp U) he
    refine ⟨-t - b * L ^ 2, ?_, by linarith⟩
    push_cast at ht ⊢
    linear_combination -ht

/-- For static charges of product one, all values of the 't Hooft loops, all plaquette signs and
all real couplings `a`, `b` the lowest eigenvalue exists. -/
theorem exists_isClassMinimum (hs : ∏ v, s v = 1) (w : ℤˣ × ℤˣ) (r : 𝕍 → ℤˣ) (a b : ℝ) :
    ∃ E, IsClassMinimum (plaquetteHamiltonian a (fun p ↦ b * ((r p : ℤ) : ℂ))) s w E := by
  obtain ⟨j, h1, h2⟩ := exists_linkSigns hs w
  obtain ⟨v, hv⟩ := exists_isParityMaximum (dualSigns j) a b (∏ p, r p)
  exact ⟨_, hv.isClassMinimum h1 h2 r⟩

/-- For `b > 0` the largest eigenvalue on the even functions is the largest one of the whole
matrix. -/
theorem IsParityMaximum.even_isGreatest {J : 𝕁} {v : ℝ} (hb : 0 < b)
    (hv : IsParityMaximum J a b 1 v) :
    IsGreatest (Set.range (isHermitian_twistedMatrix J a b).eigenvalues) v := by
  let M := isHermitian_twistedMatrix J a b
  obtain ⟨i, hi⟩ := Finite.exists_max M.eigenvalues
  have hn : M.eigenfunction i ≠ 0 := by
    intro h
    have h1 := M.sum_eigenfunction_mul i i
    simp [h] at h1
  have hle : M.eigenvalues i ≤ v :=
    le_of_form_le hn (M.mulVec_eigenfunction i) (hv.2 _ (fun U ↦ by
      simpa only [Units.val_one, Int.cast_one, one_mul] using (twistedMatrix_top J a hb hi).2 U))
  obtain ⟨g, hg, _, he⟩ := hv.1
  have hge : v ≤ M.eigenvalues i := by
    apply le_of_form_le hg he
    rw [form, M.sum_mul_mulVec, M.sum_sq, mul_sum]
    exact sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (hi k) (sq_nonneg _)
  exact ⟨⟨i, le_antisymm hle hge⟩, by rintro _ ⟨k, rfl⟩; exact (hi k).trans hle⟩

/-- For `a ≥ 0` and `b > 0` and all signs of the couplings, the difference of the largest
eigenvalues on the even and on the odd functions is at least `frustrationCost L a b`, its value
for the model without signs. -/
theorem IsParityMaximum.sub_le {J : 𝕁} {u v : ℝ}
    (ha : 0 ≤ a) (hb : 0 < b) (hu : IsParityMaximum J a b 1 u)
    (hv : IsParityMaximum J a b (-1) v) : v ≤ u - frustrationCost L a b := by
  obtain ⟨f, hn, hp, he⟩ := hv.1
  have ht := hu.even_isGreatest hb
  have hm := isHermitian_twistedMatrix J a b
  have hall (g) : form (twistedMatrix J a b) g ≤ u * ∑ U, g U ^ 2 := by
    rw [form, hm.sum_mul_mulVec, hm.sum_sq, mul_sum]
    exact sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (ht.2 ⟨k, rfl⟩) (sq_nonneg _)
  exact le_of_form_le hn he (signed_odd_bound hb (isGreatest_frustrationCost L ha hb).1
    (abs_of_nonneg ha).le le_rfl J hall f (by simpa using hp))

/-- Without signs of the couplings the difference of the largest eigenvalues on the even and on
the odd functions is `frustrationCost L a b`. -/
theorem IsParityMaximum.periodic_eq {u v : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (hu : IsParityMaximum (L := L) (fun _ ↦ 1) a b 1 u)
    (hv : IsParityMaximum (L := L) (fun _ ↦ 1) a b (-1) v) :
    u - v = frustrationCost L a b := by
  refine le_antisymm ((isGreatest_frustrationCost L ha hb).2 ?_) (by linarith [hu.sub_le ha hb hv])
  intro Λ hΛ f hf
  rw [hΛ.unique (hu.even_isGreatest hb), sub_sub_cancel]
  exact hv.2 f (by simpa using hf)

/-- For all signs of the couplings the largest eigenvalues on the even and on the odd functions
differ by at most `2 b`, since multiplication by one spin changes the parity. -/
theorem IsParityMaximum.sub_le_two_mul {J : 𝕁} {u v : ℝ} (hb : 0 ≤ b)
    (hu : IsParityMaximum J a b 1 u) (hv : IsParityMaximum J a b (-1) v) :
    u - v ≤ 2 * b := by
  obtain ⟨f, hn, hp, he⟩ := hu.1
  let S (U : 𝕌) := sgn (U 0)
  let g (U : 𝕌) := S U * f U
  have ho : ∀ U, g (flipAll U) = (((-1 : ℤˣ) : ℤ) : ℝ) * g U := by
    intro U
    have hs : S (flipAll U) = -S U := signR_ofAdd_mul _
    simp [g, hs, hp]
  have hnorm : ∑ U, g U ^ 2 = ∑ U, f U ^ 2 :=
    sum_congr rfl fun U _ ↦ by
      rcases GroupElement.sgn_eq (U 0) with h | h <;> simp [g, S, h]
  have hm (U : 𝕌) : (twistedMatrix J a b *ᵥ g) U =
      S U * ((twistedMatrix J a b *ᵥ f) U - 2 * b * f (flipSpin 0 U)) := by
    have hs : (∑ p, (g U - g (flipSpin p U))) =
        S U * (∑ p, (f U - f (flipSpin p U))) + 2 * S U * f (flipSpin 0 U) := by
      rw [mul_sum, ← sub_eq_iff_eq_add', ← sum_sub_distrib, sum_eq_single 0]
      · have ht : S (flipSpin 0 U) = -S U := by
          simp only [S, flipSpin, Function.update_self, signR_ofAdd_mul]
        dsimp only [g]
        rw [ht]
        ring
      · intro p _ h
        have ht : S (flipSpin p U) = S U := by
          simp only [S, flipSpin, Function.update_of_ne (Ne.symm h)]
        dsimp only [g]
        rw [ht]
        ring
      · exact fun h ↦ (h (mem_univ _)).elim
    rw [twistedMatrix_mulVec_real, twistedMatrix_mulVec_real, hs]
    dsimp only [g]
    ring
  have hl : form (twistedMatrix J a b) f ≤
      form (twistedMatrix J a b) g + 2 * b * ∑ U, f U ^ 2 := by
    have hfg : ∑ U, f U ^ 2 = ∑ U, f (flipSpin 0 U) ^ 2 :=
      (sum_flipSpin 0 (fun U ↦ f U ^ 2)).symm
    rw [show 2 * b * ∑ U, f U ^ 2 =
        b * ∑ U, (f U ^ 2 + f (flipSpin 0 U) ^ 2) by
          rw [sum_add_distrib, ← hfg]; ring, form, form, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun U _ ↦ ?_
    have h := mul_nonneg hb (sq_nonneg (f U - f (flipSpin 0 U)))
    rw [hm]
    rcases GroupElement.sgn_eq (U 0) with hs | hs <;> simp only [g, S, hs] <;> linarith
  have hg := hv.2 g ho
  rw [hnorm] at hg
  have ht : u ≤ v + 2 * b :=
    le_of_form_le hn he (by rw [add_mul]; exact hl.trans (add_le_add_left hg _))
  linarith

/-- **The cost of a reversed plaquette sign at fixed static charges.** For `a ≥ 0`, `b > 0` and
charges of product one there are `E` and `D` with `frustrationCost L a b ≤ D ≤ 2 b` such that the
lowest energy is `E` for all plaquette signs of product one and `E + D` for all plaquette signs of
product minus one. -/
theorem exists_class_frustration (ha : 0 ≤ a) (hb : 0 < b)
    (hs : ∏ v, s v = 1) (w : ℤˣ × ℤˣ) :
    ∃ E D : ℝ, frustrationCost L a b ≤ D ∧ D ≤ 2 * b ∧
      (∀ r : 𝕍 → ℤˣ, ∏ p, r p = 1 →
        IsClassMinimum (plaquetteHamiltonian a (fun p ↦ b * ((r p : ℤ) : ℂ))) s w E) ∧
      (∀ r : 𝕍 → ℤˣ, ∏ p, r p = -1 →
        IsClassMinimum (plaquetteHamiltonian a (fun p ↦ b * ((r p : ℤ) : ℂ))) s w (E + D)) := by
  obtain ⟨j, h1, h2⟩ := exists_linkSigns hs w
  obtain ⟨u, hu⟩ := exists_isParityMaximum (dualSigns j) a b 1
  obtain ⟨v, hv⟩ := exists_isParityMaximum (dualSigns j) a b (-1)
  refine ⟨-u - b * L ^ 2, u - v, by linarith [hu.sub_le ha hb hv],
    hu.sub_le_two_mul hb.le hv, fun r hr ↦ ?_, fun r hr ↦ ?_⟩
  · exact IsParityMaximum.isClassMinimum h1 h2 r (by rwa [hr])
  · rw [show -u - b * L ^ 2 + (u - v) = -v - b * L ^ 2 by ring]
    exact IsParityMaximum.isClassMinimum h1 h2 r (by rwa [hr])

variable (L) in
/-- **The lower bound is attained**: without charges and with trivial 't Hooft loops the cost of
an odd number of reversed plaquette signs is equal to `frustrationCost L a b`. -/
theorem exists_trivial_class_frustration (ha : 0 ≤ a) (hb : 0 < b) :
    ∃ E : ℝ, (∀ r : 𝕍 → ℤˣ, ∏ p, r p = 1 →
      IsClassMinimum (plaquetteHamiltonian a (fun p ↦ b * ((r p : ℤ) : ℂ))) 1 1 E) ∧
      (∀ r : 𝕍 → ℤˣ, ∏ p, r p = -1 →
        IsClassMinimum (plaquetteHamiltonian a (fun p ↦ b * ((r p : ℤ) : ℂ))) 1 1
          (E + frustrationCost L a b)) := by
  have hc (g : 𝒞) : linkCharacter 1 g = 1 := by
    simp [linkCharacter_apply, signPairing]
  have h1 (x : 𝕍) : linkCharacter 1 (starConfig x) = (1 : 𝕍 → ℤˣ) x := hc _
  have h2 (y : ℤˣ × ℤˣ) : linkCharacter (1 : 𝒞) (windingConfig y) = sectorSign 1 y := by
    rw [hc, sectorSign_one_left]
  obtain ⟨u, hu⟩ := exists_isParityMaximum (dualSigns (1 : 𝒞)) a b 1
  obtain ⟨v, hv⟩ := exists_isParityMaximum (dualSigns (1 : 𝒞)) a b (-1)
  have hj : dualSigns (1 : 𝒞) = fun _ ↦ 1 := by
    funext e
    simp [dualSigns]
  have he : u - v = frustrationCost L a b := by
    rw [hj] at hu hv
    exact IsParityMaximum.periodic_eq ha hb hu hv
  refine ⟨-u - b * L ^ 2, fun r hr ↦ ?_, fun r hr ↦ ?_⟩
  · exact IsParityMaximum.isClassMinimum h1 h2 r (by rwa [hr])
  · rw [← he, show -u - b * L ^ 2 + (u - v) = -v - b * L ^ 2 by ring]
    exact IsParityMaximum.isClassMinimum h1 h2 r (by rwa [hr])

end LGT.Z2
