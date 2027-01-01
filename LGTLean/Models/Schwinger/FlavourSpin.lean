/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.Schwinger.FlavourModes

/-!
# The spin Hamiltonian of the Schwinger model with several flavours

After the elimination of the gauge field and the Jordan–Wigner transformation the Schwinger model
with `F` flavours on `N = L + 1` sites is a chain of `N F` spins one half. With the modes
`(n, f)` in lexicographic order, `p = nF + f`, its Hamiltonian is

`W = -Σ_{n,f} x (σ⁺_{n,f} (iσᶻ) ⋯ (iσᶻ) σ⁻_{n+1,f} + h.c.)
  + Σ_{n,f} (μ_f (-1)^n + ν_f) (1 + σᶻ_{n,f})/2
  + Σ_{n ≤ N-2} (F/2 Σ_{k ≤ n} (-1)^k + ½ Σ_{k ≤ n} Σ_f σᶻ_{k,f})²`,

with the string of the `F - 1` modes strictly between `(n, f)` and `(n + 1, f)`. This file proves
the formula, with its signs and strings as printed in arXiv:1611.00705, `spin_hamiltonian_raw`, for
any number of flavours, hopping amplitudes depending on the link and the flavour, any diagonal
masses, background charges and electric couplings, on an open chain of any length.

The source writes the hopping term as `-i x Σ (φ†_n U_n φ_{n+1} - h.c.)` with
`φ_{n,f} = ∏_{l < p} (iσᶻ_l) σ⁻_p = (-i)^{nF+f} ψ_{n,f}`, where `ψ` are the fermions with the string
`∏ (-σᶻ)` of this library, so `φ†_{n,f} φ_{n+1,f} = (-i)^F ψ†_{n,f} ψ_{n+1,f}`. The hopping
matrices of `ψ` are therefore `-i x (-i)^F` along and `i x i^F` against the links.

The hopping sum of the source runs over `p = 0, …, NF - 1`; the factor `σ⁻_{p+F}` exists only for
`p ≤ (N - 1)F - 1`, and this is the range of the sum here, over the links and the flavours.

For one flavour the string is empty and the hopping term is `-x (σ⁺_n σ⁻_{n+1} + h.c.)`.

## Main definitions

* `LGT.Schwinger.spinFlux` — the flux on a link in terms of the spins.
* `LGT.Schwinger.flavourSpinHamiltonian` — the Hamiltonian `W`.
* `LGT.Schwinger.staggeredBackground` — `F (1 - (-1)^n)/2`.

## Main results

* `LGT.Schwinger.flavourEffectiveHamiltonian_eq_spin` — **the effective Hamiltonian of the
  fermions is `W`**.
* `LGT.Schwinger.flavourHamiltonian_comp_speciesEmbed_spin` — the Hamiltonian of the gauge theory
  acts on the states that satisfy the Gauss law as `W`.
* `LGT.Schwinger.spinFlux_staggeredBackground` — the flux of the staggered background, as printed.
-/

open ManyBody Matrix

noncomputable section

namespace LGT

namespace Schwinger

open AbelianFlux FermionFock
open SpeciesMatter (siteCharge)

variable {G : Type*} [Group G] {Φ : Type*} [Fintype Φ] [LinearOrder Φ] {c : G →* ℂˣ} {L : ℕ}

/-- The flux on the link `e` in terms of the spins, for the background charges `bg`:
`Σ_{k ≤ e} (F/2 - bg_k + ½ Σ_f σᶻ_{k,f})`. -/
def spinFlux (Φ : Type*) [Fintype Φ] [LinearOrder Φ] (bg : Fin (L + 1) → ℤ) (e : Fin L) :
    Module.End ℂ ((Fin (L + 1) → Finset Φ) →₀ ℂ) :=
  (∑ k ∈ Finset.Iic (Fin.castSucc e), ((Fintype.card Φ : ℂ) / 2 - bg k)) • 1 +
    (1 / 2 : ℂ) • ∑ k ∈ Finset.Iic (Fin.castSucc e), ∑ a : Φ, spinZ (toLex (k, a))

/-- The modes strictly between the flavour `a` of the source and of the target of a link. -/
def linkModes (e : Fin L) (a : Φ) : Finset (Fin (L + 1) ×ₗ Φ) :=
  modesBetween (toLex (Fin.castSucc e, a)) (toLex (Fin.succ e, a))

/-- **The spin Hamiltonian of the Schwinger model with several flavours**, with hopping amplitudes
`x` and `x'` of the two directions, conjugate to each other for a Hermitian Hamiltonian, diagonal
masses and chemical potentials `m`, electric couplings `κ` and background charges `bg`. Source:
arXiv:1611.00705, `spin_hamiltonian_raw`, where `x` and `κ = 1` are the same for all links. -/
def flavourSpinHamiltonian (bg : Fin (L + 1) → ℤ) (κ : Fin L → ℂ) (m : Fin (L + 1) → Φ → ℂ)
    (x x' : Fin L → Φ → ℂ) : Module.End ℂ ((Fin (L + 1) → Finset Φ) →₀ ℂ) :=
  ∑ e, κ e • spinFlux Φ bg e ^ 2 +
    (∑ v, ∑ a, (m v a / 2) • (1 + spinZ (toLex (v, a))) +
      -∑ e : Fin L, ∑ a,
        (x e a • (spinUp (toLex (Fin.castSucc e, a)) * spinString Complex.I (linkModes e a) *
            spinDown (toLex (Fin.succ e, a))) +
          x' e a • (spinUp (toLex (Fin.succ e, a)) * spinString (-Complex.I) (linkModes e a) *
            spinDown (toLex (Fin.castSucc e, a)))))

/-- The flux determined by the Gauss law is the operator `spinFlux`. -/
theorem spinFlux_eq_diagEnd (bg : Fin (L + 1) → ℤ) (e : Fin L) :
    spinFlux Φ bg e =
      diagEnd fun s ↦ (gaussFlux (siteCharge (fun v ↦ flavourCharge (bg v)) s) e : ℂ) := by
  refine Finsupp.lhom_ext' fun s ↦ LinearMap.ext_ring ?_
  have hcard : ∀ k, ∑ a, spinValue s (toLex (k, a)) = 2 * ((s k).card : ℂ) - Fintype.card Φ :=
    fun k ↦ by
      have h : ∀ a, spinValue s (toLex (k, a)) = 2 * (if a ∈ s k then 1 else 0) - 1 := fun a ↦ by
        change (if a ∈ s k then (1 : ℂ) else -1) = _
        split_ifs <;> norm_num
      rw [Finset.sum_congr rfl fun a _ ↦ h a, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_ite_mem]
      simp
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, spinFlux, LinearMap.add_apply,
    LinearMap.smul_apply, one_apply_eq_self, LinearMap.sum_apply, spinZ, diagEnd_single,
    mul_one, ← Finsupp.single_finsetSum, Finsupp.smul_single, ← Finsupp.single_add, smul_eq_mul]
  congr 1
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, gaussFlux, Int.cast_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hcard, siteCharge, flavourCharge]
  push_cast
  ring

omit [Fintype Φ] in
theorem linkModes_lt (e : Fin L) (a : Φ) :
    toLex (Fin.castSucc e, a) < toLex (Fin.succ e, a) :=
  Prod.Lex.toLex_lt_toLex.mpr (Or.inl Fin.castSucc_lt_succ)

/-- **The string on a link has `F - 1` factors.** -/
theorem card_linkModes (e : Fin L) (a : Φ) : (linkModes e a).card + 1 = Fintype.card Φ :=
  card_modesBetween ⟨Fin.castSucc_lt_succ, fun v h h' ↦ by
    simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at h h'
    omega⟩ a

variable (bg : Fin (L + 1) → ℤ) (κ : Fin L → ℂ) (m : Fin (L + 1) → Φ → ℂ) (x x' : Fin L → Φ → ℂ)

/-- **The effective Hamiltonian of the fermions is the spin Hamiltonian `W`.** The hopping
matrices are those of `-i (x φ†_n φ_{n+1} - x' φ†_{n+1} φ_n)` for the fermions
`φ_{n,f} = (-i)^{nF+f} ψ_{n,f}` of the source. Source: arXiv:1611.00705, `spin_hamiltonian_raw`. -/
theorem flavourEffectiveHamiltonian_eq_spin (c : G →* ℂˣ) :
    flavourEffectiveHamiltonian (1 : ℤ) bg (fun e l ↦ κ e * (l : ℂ) ^ 2)
      (fun v ↦ diagonal (m v))
      (fun e ↦ diagonal fun a ↦ -Complex.I * x e a * (-Complex.I) ^ Fintype.card Φ)
      (fun e ↦ diagonal fun a ↦ Complex.I * x' e a * Complex.I ^ Fintype.card Φ) c =
      flavourSpinHamiltonian bg κ m x x' := by
  have hdiag : ∀ (d : Φ → ℂ) (K : Φ → Φ → Module.End ℂ ((Fin (L + 1) → Finset Φ) →₀ ℂ)),
      ∑ b, ∑ a, diagonal d a b • K a b = ∑ a, d a • K a a := fun d K ↦ by
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.sum_eq_single b (fun a _ h ↦ by rw [diagonal_apply_ne _ h, zero_smul])
      (fun h ↦ absurd (Finset.mem_univ b) h), diagonal_apply_eq]
  rw [flavourEffectiveHamiltonian, speciesEffectiveHamiltonian, flavourSpinHamiltonian, diagEnd_sum]
  congr 1
  · refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [spinFlux_eq_diagEnd, sq, diagEnd_mul, ← diagEnd_const_mul]
    congr 1
    funext s
    simp [sq]
  congr 1
  · exact Finset.sum_congr rfl fun v _ ↦ flavourBilinear_diagonal_eq_spin v (m v)
  rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [hdiag, hdiag, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have h1 := jwCreation_mul_jwAnnihilation_of_lt c bg (linkModes_lt e a)
  have h2 := jwCreation_mul_jwAnnihilation_of_gt c bg (linkModes_lt e a)
  have hs1 := spinString_eq_smul (-Complex.I) (-1) (linkModes e a)
  have hs2 := spinString_eq_smul Complex.I (-1) (linkModes e a)
  rw [neg_mul_neg, mul_one] at hs1
  rw [mul_neg_one] at hs2
  rw [h1, h2, hs1, hs2, ← card_linkModes e a, neg_add]
  change _ • (_ * spinString (-1) (linkModes e a) * _) +
    _ • (_ * spinString (-1) (linkModes e a) * _) = _
  simp only [mul_smul_comm, smul_mul_assoc, smul_smul, ← neg_smul]
  congr 2
  · rw [pow_succ]
    linear_combination x e a * (-Complex.I) ^ (linkModes e a).card * Complex.I_mul_I
  · rw [pow_succ]
    linear_combination x' e a * Complex.I ^ (linkModes e a).card * Complex.I_mul_I

/-- **The gauge theory on the states that satisfy the Gauss law is the chain of spins `W`**, for
any number of flavours. Source: arXiv:1611.00705, from `hamiltonian` to `spin_hamiltonian_raw`. -/
theorem flavourHamiltonian_comp_speciesEmbed_spin (χ : Multiplicative ℤ →* G →* ℂˣ)
    (hc : χ (Multiplicative.ofAdd 1) = c) :
    flavourHamiltonian χ 1 hc bg (fun e l ↦ κ e * (l : ℂ) ^ 2) (fun v ↦ diagonal (m v))
        (fun e ↦ diagonal fun a ↦ -Complex.I * x e a * (-Complex.I) ^ Fintype.card Φ)
        (fun e ↦ diagonal fun a ↦ Complex.I * x' e a * Complex.I ^ Fintype.card Φ) ∘ₗ
        speciesEmbed (1 : ℤ) (fun v ↦ flavourCharge (bg v)) =
      speciesEmbed (1 : ℤ) (fun v ↦ flavourCharge (bg v)) ∘ₗ
        flavourSpinHamiltonian bg κ m x x' := by
  rw [flavourHamiltonian_comp_speciesEmbed, flavourEffectiveHamiltonian_eq_spin]

/-- **The number of fermions of every flavour is conserved** by the spin Hamiltonian, in every
sector of the total charge. Source: arXiv:1611.00705, section on the locations of the phase
transitions. -/
theorem commute_flavourNumber_spin (a : Φ) :
    Commute (flavourNumber L a) (flavourSpinHamiltonian bg κ m x x') := by
  rw [← flavourEffectiveHamiltonian_eq_spin bg κ m x x' (1 : ℂˣ →* ℂˣ)]
  exact commute_flavourNumber 1 bg _ m _ _ a (integerPairing 1) (integerPairing_one 1)

/-! ### The staggered background -/

/-- The staggered background charge `F (1 - (-1)^n)/2`: `0` at even and `F` at odd sites. -/
def staggeredBackground (Φ : Type*) [Fintype Φ] (v : Fin (L + 1)) : ℤ :=
  if Even (v : ℕ) then 0 else Fintype.card Φ

/-- **The flux of the staggered background**:
`F/2 Σ_{k ≤ n} (-1)^k + ½ Σ_{k ≤ n} Σ_f σᶻ_{k,f}`, the bracket of `spin_hamiltonian_raw` in
arXiv:1611.00705. -/
theorem spinFlux_staggeredBackground (e : Fin L) :
    spinFlux Φ (staggeredBackground Φ) e =
      ((Fintype.card Φ : ℂ) / 2 * ∑ k ∈ Finset.Iic (Fin.castSucc e), (-1) ^ (k : ℕ)) • 1 +
        (1 / 2 : ℂ) • ∑ k ∈ Finset.Iic (Fin.castSucc e), ∑ a : Φ, spinZ (toLex (k, a)) := by
  rw [spinFlux, Finset.mul_sum]
  congr 2
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [staggeredBackground]
  split_ifs with h
  · simp [h.neg_one_pow]
  · rw [(Nat.not_even_iff_odd.mp h).neg_one_pow]
    push_cast
    ring

end Schwinger

end LGT

end
