/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.Schwinger.FlavourSpin
import LGTLean.Net.BlockLevels

/-!
# The phase transitions of the Schwinger model with flavours at finite density

The chemical potentials `ν_a` of the flavours enter the spin Hamiltonian `W` of the Schwinger model
as `Σ_a ν_a N_a`, and the numbers `N_a` are conserved. In the block with the numbers `q_a` the
lowest level is `Σ_a ν_a q_a + E_min(W_aux)`. For two flavours the lowest levels of two blocks with
the same total number cross at one value of `ν₁ - ν₀`, which is computed from one energy in each
block. The number of sites, the masses, the hopping amplitudes, the electric couplings and the
background charges are arbitrary; only `W` is taken Hermitian.

Source: Bañuls, Cichy, Cirac, Jansen and Kühn, arXiv:1611.00705, supplement, lines 172–201.

**Local fix (numbers of the second block):** in the printed second form of the crossing point,
line 195, the energy of the block `(N, ΔN')` is reduced by `ν'₀ N₀ + ν'₁ N₁` with the numbers of
the other block. The printed value is off by `ν'₀ - ν'₁`
(`LGT.Schwinger.printed_crossing_ne`). See `docs/paper-gaps/bccjk16_crossing_point.tex`.

## Main definitions

* `LGT.Schwinger.hermitianSpinHamiltonian` — `W`, with real parameters.

## Main results

* `LGT.Schwinger.hermitianSpinHamiltonian_add` — `W = W_aux + Σ_a ν_a N_a`.
* `LGT.Schwinger.exists_isLeast_levels_flavour` — every block has a lowest level.
* `LGT.Schwinger.eq_iff_crossing_of_levels`, `LGT.Schwinger.lt_iff_crossing_of_levels` — **the
  crossing point of two blocks from one energy in each**.
-/

open ManyBody

noncomputable section

namespace LGT

namespace Schwinger

open AbelianFlux

/-! ### The spin operators and their adjoints -/

section Adjoint

variable {V Φ : Type*} [LinearOrder V] [LinearOrder Φ]

/-- The occupation basis. -/
abbrev flavourBasis (V Φ : Type*) : Module.Basis (V → Finset Φ) ℂ ((V → Finset Φ) →₀ ℂ) :=
  Finsupp.basisSingleOne

omit [LinearOrder V] [LinearOrder Φ] in
theorem isAdjoint_diagEnd {f g : (V → Finset Φ) → ℂ} (h : ∀ s, star (f s) = g s) :
    IsAdjoint (flavourBasis V Φ) (diagEnd f) (diagEnd g) := by
  classical
  rw [isAdjoint_iff]
  intro s t
  simp only [Finsupp.coe_basisSingleOne, diagEnd_single, Finsupp.basisSingleOne_repr,
    LinearEquiv.refl_apply, Finsupp.single_apply]
  by_cases hs : s = t
  · subst hs
    simp [h]
  · simp [hs, Ne.symm hs]

theorem fillMode_eq_iff {k : V ×ₗ Φ} {s t : V → Finset Φ} (hs : ¬Occupied s k)
    (ht : Occupied t k) : fillMode k s = t ↔ emptyMode k t = s := by
  constructor
  · rintro rfl
    rw [emptyMode, fillMode, Function.update_self, Function.update_idem, Finset.erase_insert hs,
      Function.update_eq_self]
  · rintro rfl
    rw [emptyMode, fillMode, Function.update_self, Function.update_idem, Finset.insert_erase ht,
      Function.update_eq_self]

/-- `σ⁺` and `σ⁻` are adjoint. -/
theorem isAdjoint_spinUp (k : V ×ₗ Φ) :
    IsAdjoint (flavourBasis V Φ) (spinUp k) (spinDown k) := by
  rw [isAdjoint_iff]
  intro s t
  simp only [Finsupp.coe_basisSingleOne, spinUp_single, spinDown_single,
    Finsupp.basisSingleOne_repr, LinearEquiv.refl_apply]
  by_cases hs : Occupied s k <;> by_cases ht : Occupied t k
  · have : emptyMode k t ≠ s := fun h ↦ not_occupied_emptyMode k t (h ▸ hs)
    simp [hs, ht, this]
  · simp [hs, ht]
  · by_cases h : fillMode k s = t
    · have h1 := (fillMode_eq_iff hs ht).mp h
      simp [hs, ht, h, h1]
    · have h1 := mt (fillMode_eq_iff hs ht).mpr h
      simp [hs, ht, h, h1]
  · have : fillMode k s ≠ t := fun h ↦ ht (h ▸ by simp [Occupied, fillMode])
    simp [hs, ht, this]

omit [LinearOrder V] in
theorem star_spinValue (s : V → Finset Φ) (k : V ×ₗ Φ) : star (spinValue s k) = spinValue s k := by
  rw [spinValue]
  split_ifs <;> simp

omit [LinearOrder V] in
theorem isAdjoint_spinZ (k : V ×ₗ Φ) : IsAdjoint (flavourBasis V Φ) (spinZ k) (spinZ k) :=
  isAdjoint_diagEnd fun s ↦ star_spinValue s k

omit [LinearOrder V] in
theorem isAdjoint_spinString (ζ : ℂ) (J : Finset (V ×ₗ Φ)) :
    IsAdjoint (flavourBasis V Φ) (spinString ζ J) (spinString (star ζ) J) :=
  isAdjoint_diagEnd fun s ↦ by
    rw [star_prod]
    exact Finset.prod_congr rfl fun k _ ↦ by rw [star_mul', star_spinValue]

end Adjoint

variable {Φ : Type*} [Fintype Φ] [LinearOrder Φ] {L : ℕ}

/-- **The spin Hamiltonian `W`** with real masses and chemical potentials `m`, real electric
couplings `κ` and the hopping amplitudes `x` and their conjugates. Source: arXiv:1611.00705,
`spin_hamiltonian_raw`. -/
def hermitianSpinHamiltonian (bg : Fin (L + 1) → ℤ) (κ : Fin L → ℝ) (m : Fin (L + 1) → Φ → ℝ)
    (x : Fin L → Φ → ℂ) : Module.End ℂ ((Fin (L + 1) → Finset Φ) →₀ ℂ) :=
  flavourSpinHamiltonian bg (fun e ↦ κ e) (fun v a ↦ m v a) x fun e a ↦ star (x e a)

variable (bg : Fin (L + 1) → ℤ) (κ : Fin L → ℝ) (m : Fin (L + 1) → Φ → ℝ) (x : Fin L → Φ → ℂ)

theorem isAdjoint_hermitianSpinHamiltonian :
    IsAdjoint (flavourBasis (Fin (L + 1)) Φ) (hermitianSpinHamiltonian bg κ m x)
      (hermitianSpinHamiltonian bg κ m x) := by
  have hflux : ∀ e, IsAdjoint (flavourBasis (Fin (L + 1)) Φ) (spinFlux Φ bg e)
      (spinFlux Φ bg e) := fun e ↦ by
    rw [spinFlux_eq_diagEnd]
    exact isAdjoint_diagEnd fun s ↦ map_intCast (starRingEnd ℂ) _
  have hreal : ∀ r : ℝ, star (r : ℂ) = r := Complex.conj_ofReal
  refine IsAdjoint.add (IsAdjoint.sum _ fun e _ ↦ ?_) (IsAdjoint.add
    (IsAdjoint.sum _ fun v _ ↦ IsAdjoint.sum _ fun a _ ↦ ?_) ?_)
  · have h := ((hflux e).mul (hflux e)).smul (κ e : ℂ)
    rwa [hreal, ← sq] at h
  · have h := (IsAdjoint.one.add (isAdjoint_spinZ (toLex (v, a)))).smul ((m v a : ℂ) / 2)
    rwa [show star ((m v a : ℂ) / 2) = (m v a : ℂ) / 2 by
      rw [star_div₀, hreal, star_ofNat]] at h
  · have h : IsAdjoint (flavourBasis (Fin (L + 1)) Φ) (∑ e : Fin L, ∑ a,
        (x e a • (spinUp (toLex (Fin.castSucc e, a)) * spinString Complex.I (linkModes e a) *
            spinDown (toLex (Fin.succ e, a))) +
          star (x e a) • (spinUp (toLex (Fin.succ e, a)) *
            spinString (-Complex.I) (linkModes e a) * spinDown (toLex (Fin.castSucc e, a)))))
        (∑ e : Fin L, ∑ a,
        (x e a • (spinUp (toLex (Fin.castSucc e, a)) * spinString Complex.I (linkModes e a) *
            spinDown (toLex (Fin.succ e, a))) +
          star (x e a) • (spinUp (toLex (Fin.succ e, a)) *
            spinString (-Complex.I) (linkModes e a) * spinDown (toLex (Fin.castSucc e, a))))) := by
      refine IsAdjoint.sum _ fun e _ ↦ IsAdjoint.sum _ fun a _ ↦ ?_
      have h1 := (((isAdjoint_spinUp (toLex (Fin.castSucc e, a))).mul
        (isAdjoint_spinString Complex.I (linkModes e a))).mul
        (isAdjoint_spinUp (toLex (Fin.succ e, a))).symm).smul (x e a)
      rw [Complex.star_def, Complex.conj_I, ← mul_assoc, ← Complex.star_def] at h1
      have h2 := h1.add h1.symm
      rwa [add_comm (star (x e a) • _)] at h2
    have h3 := h.smul (-1)
    rwa [star_neg, star_one, neg_one_smul] at h3

/-- **The chemical potentials**: `W = W_aux + Σ_a ν_a N_a`. Source: arXiv:1611.00705, supplement,
line 175. -/
theorem hermitianSpinHamiltonian_add (ν : Φ → ℝ) :
    hermitianSpinHamiltonian bg κ (fun v a ↦ m v a + ν a) x =
      hermitianSpinHamiltonian bg κ m x + ∑ a, (ν a : ℂ) • flavourNumber L a := by
  have h1 : ∀ a : Φ, flavourNumber L a =
      ∑ v, (1 / 2 : ℂ) • (1 + spinZ (toLex (v, a))) := fun a ↦ by
    refine Finsupp.lhom_ext' fun s ↦ LinearMap.ext_ring ?_
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, flavourNumber_single,
      LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.add_apply, one_apply_eq_self, spinZ,
      diagEnd_single, mul_one, ← Finsupp.single_add, Finsupp.smul_single, smul_eq_mul,
      ← Finsupp.single_finsetSum]
    congr 1
    rw [Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    change _ = 1 / 2 * (1 + if a ∈ s v then (1 : ℂ) else -1)
    split_ifs <;> norm_num
  have h2 : ∑ a, (ν a : ℂ) • flavourNumber L a =
      ∑ v, ∑ a, ((ν a : ℂ) / 2) • (1 + spinZ (toLex (v, a))) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [h1, Finset.smul_sum]
    exact Finset.sum_congr rfl fun v _ ↦ by rw [smul_smul, mul_one_div]
  have h3 : ∑ v, ∑ a, (((m v a + ν a : ℝ) : ℂ) / 2) • (1 + spinZ (toLex (v, a))) =
      ∑ v, ∑ a, ((m v a : ℂ) / 2) • (1 + spinZ (toLex (v, a))) +
        ∑ v, ∑ a, ((ν a : ℂ) / 2) •
          (1 + spinZ (toLex (v, a)) : Module.End ℂ ((Fin (L + 1) → Finset Φ) →₀ ℂ)) := by
    simp only [← Finset.sum_add_distrib, ← add_smul, ← add_div, Complex.ofReal_add]
  rw [hermitianSpinHamiltonian, hermitianSpinHamiltonian, flavourSpinHamiltonian,
    flavourSpinHamiltonian, h3, h2]
  abel

/-- **Every block has a lowest level**, for all numbers up to the number of sites. -/
theorem exists_isLeast_levels_flavour {q : Φ → ℕ} (hq : ∀ a, q a ≤ L + 1) :
    ∃ r, IsLeast (levels (hermitianSpinHamiltonian bg κ m x) (numberBlock (flavourNumber L) q))
      r := by
  refine exists_isLeast_levels (flavourBasis (Fin (L + 1)) Φ)
    (isAdjoint_hermitianSpinHamiltonian bg κ m x) (fun v hv ↦ map_mem_numberBlock
      (fun a ↦ commute_flavourNumber_spin bg _ _ x _ a) hv) fun h ↦ ?_
  let s : Fin (L + 1) → Finset Φ := fun v ↦ Finset.univ.filter fun a ↦ (v : ℕ) < q a
  have h1 : Finsupp.single s (1 : ℂ) ∈ numberBlock (flavourNumber L) q := by
    refine mem_numberBlock.mpr fun a ↦ ?_
    rw [flavourNumber_single, Finsupp.smul_single, smul_eq_mul, mul_one]
    congr 2
    have h2 : (Finset.univ.filter fun v : Fin (L + 1) ↦ a ∈ s v) =
        Finset.univ.filter fun v : Fin (L + 1) ↦ (v : ℕ) < q a := by
      ext v
      simp [s]
    rw [h2, Fin.card_filter_val_lt, min_eq_right (hq a)]
  rw [h, Submodule.mem_bot, Finsupp.single_eq_zero] at h1
  exact one_ne_zero h1

/-- **The lowest level of a block** as a function of the chemical potentials: if it is `r` for the
potentials `ν`, it is `r + Σ_a (w_a - ν_a) q_a` for the potentials `w`. Source: arXiv:1611.00705,
supplement, equation `Eblock`. -/
theorem isLeast_levels_flavour {q : Φ → ℕ} {ν : Φ → ℝ} {r : ℝ}
    (h : IsLeast (levels (hermitianSpinHamiltonian bg κ (fun v a ↦ m v a + ν a) x)
      (numberBlock (flavourNumber L) q)) r) (w : Φ → ℝ) :
    IsLeast (levels (hermitianSpinHamiltonian bg κ (fun v a ↦ m v a + w a) x)
      (numberBlock (flavourNumber L) q)) (r - ∑ a, ν a * q a + ∑ a, w a * q a) := by
  rw [hermitianSpinHamiltonian_add] at h ⊢
  rw [isLeast_levels_add_smul_iff]
  rwa [← isLeast_levels_add_smul_iff _ ν, sub_add_cancel]

/-! ### Two flavours -/

section TwoFlavours

variable {bg κ x} {m : Fin (L + 1) → Fin 2 → ℝ} {x : Fin L → Fin 2 → ℂ} {q q' : Fin 2 → ℕ}
  {ν ν' w : Fin 2 → ℝ} {E E' t t' : ℝ}

/-- **The crossing point of two blocks from one energy in each.** Let `E` be the lowest level of
the block `(q₀, q₁)` at the potentials `ν` and `E'` that of the block `(q'₀, q'₁)`, with
`q'₀ + q'₁ = q₀ + q₁` and `q'₀ ≠ q₀`, at `ν'`. The lowest levels `t`, `t'` of the two blocks at `w`
agree if and only if

`w₁ - w₀ = (E' - ν'₀ q'₀ - ν'₁ q'₁ - E + ν₀ q₀ + ν₁ q₁)/(q'₀ - q₀)`.

Source: arXiv:1611.00705, supplement, equations `jumplocs_emin` and `jumplocs`. -/
theorem eq_iff_crossing_of_levels (hN : q 0 + q 1 = q' 0 + q' 1) (hq : q 0 ≠ q' 0)
    (hE : IsLeast (levels (hermitianSpinHamiltonian bg κ (fun v a ↦ m v a + ν a) x)
      (numberBlock (flavourNumber L) q)) E)
    (hE' : IsLeast (levels (hermitianSpinHamiltonian bg κ (fun v a ↦ m v a + ν' a) x)
      (numberBlock (flavourNumber L) q')) E')
    (ht : IsLeast (levels (hermitianSpinHamiltonian bg κ (fun v a ↦ m v a + w a) x)
      (numberBlock (flavourNumber L) q)) t)
    (ht' : IsLeast (levels (hermitianSpinHamiltonian bg κ (fun v a ↦ m v a + w a) x)
      (numberBlock (flavourNumber L) q')) t') :
    t = t' ↔ w 1 - w 0 =
      (E' - ν' 0 * q' 0 - ν' 1 * q' 1 - E + ν 0 * q 0 + ν 1 * q 1) / (q' 0 - q 0) := by
  have h1 := ht.unique (isLeast_levels_flavour bg κ m x hE w)
  have h2 := ht'.unique (isLeast_levels_flavour bg κ m x hE' w)
  have h3 := blockEnergy_eq_iff (e := E - ∑ a, ν a * q a) (e' := E' - ∑ a, ν' a * q' a) hN hq w
  rw [blockEnergy, blockEnergy, ← h1, ← h2] at h3
  rw [h3, crossing, Fin.sum_univ_two, Fin.sum_univ_two]
  ring_nf

/-- **On the two sides of the crossing point**: for `q₀ < q'₀` the block `(q₀, q₁)` is the lower
one if and only if `w₁ - w₀` is smaller than the crossing point. -/
theorem lt_iff_crossing_of_levels (hN : q 0 + q 1 = q' 0 + q' 1) (hq : q 0 < q' 0)
    (hE : IsLeast (levels (hermitianSpinHamiltonian bg κ (fun v a ↦ m v a + ν a) x)
      (numberBlock (flavourNumber L) q)) E)
    (hE' : IsLeast (levels (hermitianSpinHamiltonian bg κ (fun v a ↦ m v a + ν' a) x)
      (numberBlock (flavourNumber L) q')) E')
    (ht : IsLeast (levels (hermitianSpinHamiltonian bg κ (fun v a ↦ m v a + w a) x)
      (numberBlock (flavourNumber L) q)) t)
    (ht' : IsLeast (levels (hermitianSpinHamiltonian bg κ (fun v a ↦ m v a + w a) x)
      (numberBlock (flavourNumber L) q')) t') :
    t < t' ↔ w 1 - w 0 <
      (E' - ν' 0 * q' 0 - ν' 1 * q' 1 - E + ν 0 * q 0 + ν 1 * q 1) / (q' 0 - q 0) := by
  have h1 := ht.unique (isLeast_levels_flavour bg κ m x hE w)
  have h2 := ht'.unique (isLeast_levels_flavour bg κ m x hE' w)
  have h3 := blockEnergy_lt_iff (e := E - ∑ a, ν a * q a) (e' := E' - ∑ a, ν' a * q' a) hN hq w
  rw [blockEnergy, blockEnergy, ← h1, ← h2] at h3
  rw [h3, crossing, Fin.sum_univ_two, Fin.sum_univ_two]
  ring_nf

/-- **The printed formula fails** whenever the energy of the block `(q'₀, q'₁)` is taken at
`ν'₀ ≠ ν'₁`: for all numbers `q_a, q'_a ≤ L + 1` of the two blocks the lowest levels `E`, `E'`
exist, and at the printed value of `w₁ - w₀` the lowest levels of the two blocks differ.
Source: arXiv:1611.00705, supplement, equation `jumplocs`, line 195. -/
theorem printed_crossing_ne (bg : Fin (L + 1) → ℤ) (κ : Fin L → ℝ) (m : Fin (L + 1) → Fin 2 → ℝ)
    (x : Fin L → Fin 2 → ℂ) (hN : q 0 + q 1 = q' 0 + q' 1) (hq : q 0 ≠ q' 0)
    (hqL : ∀ a, q a ≤ L + 1) (hqL' : ∀ a, q' a ≤ L + 1) (hν : ν' 0 ≠ ν' 1) :
    ∃ E E', IsLeast (levels (hermitianSpinHamiltonian bg κ (fun v a ↦ m v a + ν a) x)
        (numberBlock (flavourNumber L) q)) E ∧
      IsLeast (levels (hermitianSpinHamiltonian bg κ (fun v a ↦ m v a + ν' a) x)
        (numberBlock (flavourNumber L) q')) E' ∧
      ∀ w : Fin 2 → ℝ, w 1 - w 0 =
          (E' - ν' 0 * q 0 - ν' 1 * q 1 - E + ν 0 * q 0 + ν 1 * q 1) / (q' 0 - q 0) →
        ∃ t t', t ≠ t' ∧
          IsLeast (levels (hermitianSpinHamiltonian bg κ (fun v a ↦ m v a + w a) x)
            (numberBlock (flavourNumber L) q)) t ∧
          IsLeast (levels (hermitianSpinHamiltonian bg κ (fun v a ↦ m v a + w a) x)
            (numberBlock (flavourNumber L) q')) t' := by
  obtain ⟨E, hE⟩ := exists_isLeast_levels_flavour bg κ (fun v a ↦ m v a + ν a) x hqL
  obtain ⟨E', hE'⟩ := exists_isLeast_levels_flavour bg κ (fun v a ↦ m v a + ν' a) x hqL'
  refine ⟨E, E', hE, hE', fun w hw ↦ ?_⟩
  obtain ⟨t, ht⟩ := exists_isLeast_levels_flavour bg κ (fun v a ↦ m v a + w a) x hqL
  obtain ⟨t', ht'⟩ := exists_isLeast_levels_flavour bg κ (fun v a ↦ m v a + w a) x hqL'
  refine ⟨t, t', fun h ↦ ?_, ht, ht'⟩
  rw [eq_iff_crossing_of_levels hN hq hE hE' ht ht'] at h
  have h1 := printed_crossing_eq (e := E - ∑ a, ν a * q a) (e' := E' - ∑ a, ν' a * q' a) hN hq ν ν'
  rw [crossing_of_values ν ν', blockEnergy, blockEnergy, sub_add_cancel, sub_add_cancel, ← h,
    ← hw] at h1
  exact hν (sub_eq_zero.mp (by linarith))

end TwoFlavours

end Schwinger

end LGT
