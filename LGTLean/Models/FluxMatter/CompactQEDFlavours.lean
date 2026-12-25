/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.FluxMatter.ClosedFluxElimination
import LGTLean.Models.Schwinger.Flavours

/-!
# Compact QED with several flavours of staggered fermions

The Kogut–Susskind Hamiltonian of compact QED coupled to fermions `ψ_{x,α}` with flavours `α ∈ Φ`,
`H = (g²/2) Σ_e E_e² + g_mag Σ_p (1 - cos θ_p)
  - t Σ_{e,α} (ψ†_{src e,α} e^{iθ_e} ψ_{dst e,α} + h.c.) + Σ_{x,α} (m_x + μ_α) ψ†_{x,α} ψ_{x,α}`,
with integer electric fields, on an arbitrary lattice with arbitrary closed paths as plaquettes and
any masses `m_x`; for the staggered mass `m (-1)^x` on the square torus this is the model in `2 + 1`
dimensions. It is an instance of `LGT.SpeciesMatter.hamiltonian`, so that the gauge constraints are
eliminated by `LGT.SpeciesMatter.hamiltonian_comp_closedEmbed`.

The generator `Σ_x Σ_{αβ} ψ†_{x,α} Y_{αβ} ψ_{x,β}` commutes with `H` when the matrix `Y` commutes
with the chemical potentials: for all `Y` when these are equal, and for the numbers `N_α` always.
For two flavours the chemical potentials enter as `½ μ₊ N + ½ μ₋ ΔN`, with `N = N₁ + N₂`,
`ΔN = N₁ - N₂`, `μ_± = μ₁ ± μ₂`.

The background charge of the staggered fermions is the number of flavours on the odd sites and zero
on the even sites. With it the state without electric flux in which exactly the odd sites are filled
satisfies the Gauss law without static charges.

**Local fix (staggered charge):** the source prints the background charge on the even sites, for
which this state violates the Gauss law at every site. See
`docs/paper-gaps/bec23_staggered_charge.tex`.

**Local fix (isospin chemical potential):** the source prints `-½ μ₋ ΔN`. See
`docs/paper-gaps/bec23_isospin_sign.tex`.

Source: Bender, Emonts and Cirac, arXiv:2304.05916: `eq:full_hamiltonian` (lines 118–127), the
Gauss law (lines 143–155), the state `|D⟩` (lines 260–264) and the chemical potentials
(lines 674–694).

## Main definitions

* `LGT.CompactQED.fermionHamiltonian` — the Hamiltonian.
* `LGT.CompactQED.flavourGenerator`, `LGT.CompactQED.flavourNumber` — `Σ_x ψ†_x Y ψ_x` and `N_α`.
* `LGT.CompactQED.staggeredBackground` — the background charge.
* `LGT.CompactQED.oddFilling` — the configuration with the odd sites filled.

## Main results

* `LGT.CompactQED.fermionMagneticEnergy_tensorBasis` — the magnetic term is
  `g_mag Σ_p (1 - cos θ_p)`.
* `LGT.CompactQED.commute_gauge_fermionHamiltonian` — **gauge invariance**.
* `LGT.CompactQED.fermionHamiltonian_comp_closedEmbed` — **elimination of the constraints**.
* `LGT.CompactQED.commute_flavourGenerator`, `LGT.CompactQED.commute_flavourNumber` — **the flavour
  symmetry and the conservation of `N_α`**.
* `LGT.CompactQED.fermionHamiltonian_eq_add_chemical`, `LGT.CompactQED.chemical_two_flavours`,
  `LGT.CompactQED.chemical_printed_iff` — the chemical potentials.
* `LGT.CompactQED.gaussOp_oddFilling`, `LGT.CompactQED.gaussOp_oddFilling_ne_zero_of_printed` — the
  background charge.
-/

open scoped TensorProduct
open ManyBody Matrix

noncomputable section

namespace LGT

namespace CompactQED

open AbelianFlux FermionFock
open Schwinger (flavourSite flavourParity flavourCharge flavourBilinear isCharge_flavourSite
  flavourParity_mem_invariants flavourBilinear_mem_invariants transports_flavourBilinear
  isGenerator_flavourBilinear commute_flavourBilinear_parity commute_flavourBilinear
  flavourBilinear_diagonal)
open SpeciesMatter (StateSpace siteCharge closedEmbed closedHamiltonian)

variable {G : Type*} [Group G] (c : G →* ℂˣ) {V E : Type*} [DecidableEq V] [DecidableEq E]
  (Λ : Lattice V E) {Φ : Type*} [Fintype Φ] [LinearOrder Φ] (bg : V → ℤ)

/-- The gauge system: integer electric fields on the links and the fermions with the flavours `Φ`
and the background charge `bg` on the sites. -/
abbrev fermionSystem :=
  SpeciesMatter.system (integerPairing c) 1 (integerPairing_one c) Λ
    fun v ↦ flavourSite (Φ := Φ) c (bg v)

/-- The magnetic term `g_mag Σ_p (1 - cos θ_p)` with `cos θ_p = (W(p) + W(p)†) / (2 N_f)`: the trace
of the Wilson loop over the flavours has the factor `N_f`. -/
def fermionMagneticEnergy {P : Type*} [Fintype P] (plaq : P → Σ x : V, Λ.Path x x) (gmag : ℝ) :
    Module.End ℂ (StateSpace ℂ ℤ (fun _ : V ↦ Finset Φ) E) :=
  (gmag * Fintype.card P : ℂ) • 1 +
    ∑ p, (-gmag / (2 * Fintype.card Φ) : ℂ) • ((fermionSystem c Λ bg).wilsonLoop (plaq p).2 +
      (fermionSystem c Λ bg).wilsonLoop (plaq p).2.reverse)

/-- **Two flavours**: `μ₁ N₁ + μ₂ N₂ = ½ μ₊ N + ½ μ₋ ΔN`, with `N = N₁ + N₂`, `ΔN = N₁ - N₂`,
`μ_± = μ₁ ± μ₂`. The source prints the second term with the opposite sign
(arXiv:2304.05916, lines 678 and 690–694). -/
theorem chemical_two_flavours {A : Type*} [AddCommGroup A] [Module ℂ A] (N : Fin 2 → A)
    (μ : Fin 2 → ℂ) :
    ∑ α, μ α • N α = ((μ 0 + μ 1) / 2) • (N 0 + N 1) + ((μ 0 - μ 1) / 2) • (N 0 - N 1) := by
  rw [Fin.sum_univ_two]
  module

/-! ### The numbers of fermions -/

section Number

variable [Fintype V]

/-- The operator `Σ_x Σ_{αβ} ψ†_{x,α} Y_{αβ} ψ_{x,β}`. -/
def flavourGenerator (Y : Matrix Φ Φ ℂ) :
    Module.End ℂ (StateSpace ℂ ℤ (fun _ : V ↦ Finset Φ) E) :=
  (fermionSystem c Λ bg).globalGenerator fun _ ↦ flavourBilinear Y

variable (Φ) in
/-- The number `N_α = Σ_x ψ†_{x,α} ψ_{x,α}` of the fermions of the flavour `α`. -/
def flavourNumber (α : Φ) : Module.End ℂ (StateSpace ℂ ℤ (fun _ : V ↦ Finset Φ) E) :=
  flavourGenerator c Λ bg (diagonal (Pi.single α 1))

/-- `Σ_x ψ†_x Y ψ_x` with a diagonal matrix `Y` on the product basis states. -/
theorem flavourGenerator_diagonal_tensorBasis (y : Φ → ℂ) (s : V → Finset Φ) (l : E → ℤ) :
    flavourGenerator c Λ bg (diagonal y) (tensorBasis ℂ s l) =
      (∑ v, ∑ a ∈ s v, y a) • tensorBasis ℂ s l := by
  rw [flavourGenerator, GaugeSystem.globalGenerator, LinearMap.sum_apply, Finset.sum_smul]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [SpeciesMatter.lifts_matterEmb _ _ _ Λ _ v _ s l, siteOp_single, flavourBilinear_diagonal,
    diagEnd_single, mul_one, Finsupp.mapDomain_single, Function.update_eq_self,
    Finsupp.linearCombination_single, id_eq]

/-- `N_α` counts the sites occupied by the flavour `α`. -/
theorem flavourNumber_tensorBasis (α : Φ) (s : V → Finset Φ) (l : E → ℤ) :
    flavourNumber c Λ Φ bg α (tensorBasis ℂ s l) =
      ((Finset.univ.filter fun v ↦ α ∈ s v).card : ℂ) • tensorBasis ℂ s l := by
  rw [flavourNumber, flavourGenerator_diagonal_tensorBasis]
  congr 1
  simp [Pi.single_apply]

theorem flavourGenerator_diagonal (y : Φ → ℂ) :
    flavourGenerator c Λ bg (diagonal y) = ∑ α, y α • flavourNumber c Λ Φ bg α := by
  have h : (diagonal y : Matrix Φ Φ ℂ) = ∑ α, y α • diagonal (Pi.single α 1) := by
    ext a b
    rw [Matrix.sum_apply]
    by_cases hab : a = b
    · subst hab
      simp [Pi.single_apply]
    · simp [hab]
  simp only [flavourNumber, flavourGenerator, GaugeSystem.globalGenerator, h, flavourBilinear,
    map_sum, map_smul, Finset.smul_sum]
  exact Finset.sum_comm

/-- **The printed sign is right for equal chemical potentials only**: `μ₁ N₁ + μ₂ N₂` equals
`½ μ₊ N - ½ μ₋ ΔN` if and only if `μ₁ = μ₂`, on every lattice with a site.
Source: arXiv:2304.05916, line 678. -/
theorem chemical_printed_iff [Nonempty V] [Finite E] (μ : Fin 2 → ℂ) :
    ∑ α, μ α • flavourNumber c Λ (Fin 2) bg α =
        ((μ 0 + μ 1) / 2) • (flavourNumber c Λ (Fin 2) bg 0 + flavourNumber c Λ (Fin 2) bg 1) -
          ((μ 0 - μ 1) / 2) • (flavourNumber c Λ (Fin 2) bg 0 - flavourNumber c Λ (Fin 2) bg 1) ↔
      μ 0 = μ 1 := by
  have h2 := chemical_two_flavours (fun α ↦ flavourNumber c Λ (Fin 2) bg α) μ
  refine (Eq.congr_left h2).trans ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h1 := LinearMap.congr_fun h (tensorBasis ℂ (fun _ : V ↦ ({0} : Finset (Fin 2)))
      (fun _ : E ↦ (0 : ℤ)))
    have hb : tensorBasis ℂ (fun _ : V ↦ ({0} : Finset (Fin 2))) (fun _ : E ↦ (0 : ℤ)) ≠ 0 :=
      linearIndependent_tensorBasis.ne_zero
        (⟨fun _ ↦ {0}, fun _ ↦ 0⟩ : (V → Finset (Fin 2)) × (E → ℤ))
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      flavourNumber_tensorBasis] at h1
    have h0 : (Finset.univ.filter fun _ : V ↦ (0 : Fin 2) ∈ ({0} : Finset (Fin 2))) =
        Finset.univ := by simp
    have h0' : (Finset.univ.filter fun _ : V ↦ (1 : Fin 2) ∈ ({0} : Finset (Fin 2))) = ∅ := by
      simp
    rw [h0, h0', Finset.card_univ, Finset.card_empty, Nat.cast_zero, zero_smul, sub_zero, add_zero]
      at h1
    have h2 : ((μ 0 - μ 1) * (Fintype.card V : ℂ)) • tensorBasis ℂ
        (fun _ : V ↦ ({0} : Finset (Fin 2))) (fun _ : E ↦ (0 : ℤ)) = 0 := by
      rw [← sub_eq_zero.mpr h1]
      module
    rw [smul_eq_zero, or_iff_left hb, mul_eq_zero, or_iff_left (Nat.cast_ne_zero.mpr
        Fintype.card_ne_zero)] at h2
    exact sub_eq_zero.mp h2
  · rw [h, sub_self, zero_div, zero_smul, add_zero, sub_zero]

end Number

/-! ### The staggered charge -/

section Staggered

variable [Finite V] [Fintype E] (Φ) (odd : V → Prop) [DecidablePred odd]

/-- **The background charge of staggered fermions**: `N_f` on the odd sites and zero on the even
sites, `Σ_α ½ (1 - (-1)^x)`. The source prints `Σ_α ½ (1 + (-1)^x)`, which is this function for the
even sites (arXiv:2304.05916, line 150). -/
def staggeredBackground (v : V) : ℤ :=
  if odd v then Fintype.card Φ else 0

/-- The configuration of the state `|D⟩`: the odd sites are filled, the even sites are empty.
Source: arXiv:2304.05916, `eq:diracstate`, lines 260–264. -/
def oddFilling (v : V) : Finset Φ :=
  if odd v then Finset.univ else ∅

omit [LinearOrder Φ] [DecidableEq V] [Finite V] in
theorem card_oddFilling (v : V) :
    ((oddFilling Φ odd v).card : ℤ) = staggeredBackground Φ odd v := by
  rw [oddFilling, staggeredBackground]
  split_ifs <;> simp

/-- **The state `|D⟩` without electric flux satisfies the Gauss law without static charges**, with
the background charge on the odd sites. -/
theorem gaussOp_oddFilling (v : V) :
    SpeciesMatter.gaussOp (integerPairing_one c) Λ
        (fun v ↦ flavourSite (Φ := Φ) c (staggeredBackground Φ odd v))
        (fun v ↦ flavourCharge (staggeredBackground Φ odd v)) v
        (tensorBasis ℂ (oddFilling Φ odd) 0) = 0 := by
  rw [SpeciesMatter.gaussOp_tensorBasis, Lattice.divergence_zero, siteCharge, flavourCharge,
    card_oddFilling, sub_self, sub_self, Int.cast_zero, zero_smul]

/-- **With the printed background charge**, on the even sites, `|D⟩` without electric flux violates
the Gauss law at every site: it is an eigenvector of the Gauss operator with the eigenvalue `-N_f`
on the odd and `N_f` on the even sites. Source: arXiv:2304.05916, line 150. -/
theorem gaussOp_oddFilling_ne_zero_of_printed [Nonempty Φ] (v : V) :
    SpeciesMatter.gaussOp (integerPairing_one c) Λ
        (fun v ↦ flavourSite (Φ := Φ) c (staggeredBackground Φ (fun v ↦ ¬ odd v) v))
        (fun v ↦ flavourCharge (staggeredBackground Φ (fun v ↦ ¬ odd v) v)) v
        (tensorBasis ℂ (oddFilling Φ odd) 0) ≠ 0 := by
  rw [SpeciesMatter.gaussOp_tensorBasis, Lattice.divergence_zero, siteCharge, flavourCharge,
    card_oddFilling]
  refine smul_ne_zero (Int.cast_ne_zero.mpr ?_) (linearIndependent_tensorBasis.ne_zero
    (⟨oddFilling Φ odd, 0⟩ : (V → Finset Φ) × (E → ℤ)))
  have h : (Fintype.card Φ : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr Fintype.card_ne_zero
  by_cases hv : odd v <;> simp [staggeredBackground, hv]

end Staggered

/-! ### The Hamiltonian -/

variable {P : Type*} [Fintype P]
  (plaq : P → Σ x : V, Λ.Path x x)

/-- **`1 - cos θ_p` on the product basis states**: `cos θ_p` is half the sum of the two shifts of
the electric fields by the flow of the plaquette. -/
theorem fermionMagneticEnergy_tensorBasis [Finite V] [Nonempty Φ] (gmag : ℝ) (s : V → Finset Φ)
    (l : E → ℤ) :
    fermionMagneticEnergy c Λ bg plaq gmag (tensorBasis ℂ s l) =
      (gmag : ℂ) • ∑ p, (tensorBasis ℂ s l - (1 / 2 : ℂ) •
        (tensorBasis ℂ s (l + (plaq p).2.flow) + tensorBasis ℂ s (l - (plaq p).2.flow))) := by
  have h : ∀ {x : V} (p : Λ.Path x x), (fermionSystem c Λ bg).wilsonLoop p (tensorBasis ℂ s l) =
      (Fintype.card Φ : ℂ) • tensorBasis ℂ s (l + p.flow) := fun p ↦ by
    have h1 := SpeciesMatter.lifts_wilsonLoop (integerPairing c) 1 (integerPairing_one c) Λ
      (fun v ↦ flavourSite (Φ := Φ) c (bg v)) p s l
    rw [h1, LinearMap.smul_apply, one_apply_eq_self, map_smul, Finsupp.linearCombination_single,
      one_smul]
    congr 2
    funext e
    simp
  have hΦ : (Fintype.card Φ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [fermionMagneticEnergy, LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self,
    LinearMap.sum_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, smul_sub,
    sub_eq_add_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
  congr 1
  · rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  · refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [LinearMap.smul_apply, LinearMap.add_apply, h, h, Lattice.Path.flow_reverse,
      ← sub_eq_add_neg, ← smul_add, smul_smul, smul_smul, ← neg_smul]
    congr 1
    field_simp

/-- The plaquettes in both directions. -/
def bothDirections : P × Bool → Σ x : V, Λ.Path x x
  | (p, false) => plaq p
  | (p, true) => ⟨(plaq p).1, (plaq p).2.reverse⟩

variable [LinearOrder V] [Fintype V] [Fintype E]

/-- **The Kogut–Susskind Hamiltonian of compact QED with the flavours `Φ`**, with masses `m x` of
the sites and chemical potentials `μ α` of the flavours.
Source: arXiv:2304.05916, `eq:full_hamiltonian`, lines 118–127. -/
def fermionHamiltonian (g gmag t : ℝ) (m : V → ℝ) (μ : Φ → ℝ) :
    Module.End ℂ (StateSpace ℂ ℤ (fun _ : V ↦ Finset Φ) E) :=
  (gmag * Fintype.card P : ℂ) • 1 +
    SpeciesMatter.hamiltonian (integerPairing c) 1 (integerPairing_one c) Λ
      (fun v ↦ flavourSite c (bg v)) (fun _ ↦ flavourParity Φ) (bothDirections Λ plaq)
      (fun _ ↦ -gmag / (2 * Fintype.card Φ)) (fun _ l ↦ g ^ 2 / 2 * (l : ℂ) ^ 2)
      (fun v ↦ flavourBilinear (diagonal fun α ↦ ((m v + μ α : ℝ) : ℂ)))
      (fun _ ↦ -(t : ℂ) • 1) (fun _ ↦ -(t : ℂ) • 1)

variable (g gmag t : ℝ) (m : V → ℝ) (μ : Φ → ℝ)

/-- The Hamiltonian as the sum `H_E + H_M + H_B + H_GM`. -/
theorem fermionHamiltonian_eq :
    fermionHamiltonian c Λ bg plaq g gmag t m μ =
      ∑ e, (fermionSystem c Λ bg).linkEmb e (fluxOperator fun l : ℤ ↦ g ^ 2 / 2 * (l : ℂ) ^ 2) +
        ∑ v, (fermionSystem c Λ bg).matterEmb v
          (flavourBilinear (diagonal fun α ↦ ((m v + μ α : ℝ) : ℂ))) +
        fermionMagneticEnergy c Λ bg plaq gmag +
        (∑ e, (fermionSystem c Λ bg).diracHopping (fun _ ↦ flavourParity Φ) (-(t : ℂ) • 1)
            (.forward e (.nil (Λ.dst e)) : Λ.Path (Λ.src e) (Λ.dst e)) +
          ∑ e, (fermionSystem c Λ bg).diracHopping (fun _ ↦ flavourParity Φ) (-(t : ℂ) • 1)
            (.backward e (.nil (Λ.src e)) : Λ.Path (Λ.dst e) (Λ.src e))) := by
  rw [fermionHamiltonian, SpeciesMatter.hamiltonian, fermionMagneticEnergy, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, bothDirections, smul_add, add_comm
    ((-gmag / (2 * Fintype.card Φ) : ℂ) • (fermionSystem c Λ bg).wilsonLoop (plaq _).2.reverse)]
  abel

/-- **Gauge invariance.** -/
theorem commute_gauge_fermionHamiltonian (h : V → G) :
    Commute ((fermionSystem (Φ := Φ) c Λ bg).gauge h :
        Module.End ℂ (StateSpace ℂ ℤ (fun _ : V ↦ Finset Φ) E))
      (fermionHamiltonian c Λ bg plaq g gmag t m μ) :=
  ((Commute.one_right _).smul_right _).add_right
    (SpeciesMatter.commute_gauge_hamiltonian _ _ _ Λ (fun v ↦ flavourParity_mem_invariants c (bg v))
      _ _ _ (fun v ↦ flavourBilinear_mem_invariants c (bg v) _) _ _ h)

/-! ### The elimination of the gauge constraints -/

variable {T : (V → ℤ) →+ (E → ℤ)} (hT : ∀ q : V → ℤ, ∑ v, q v = 0 → Λ.divergence (T q) = q)

/-- The Hamiltonian without gauge constraints, on the configurations of the fermions and the
divergence-free fluxes. -/
def fermionClosedHamiltonian :
    Module.End ℂ ((V → Finset Φ) × SpeciesMatter.ClosedFlux Λ ℤ →₀ ℂ) :=
  (gmag * Fintype.card P : ℂ) •
      (1 : Module.End ℂ ((V → Finset Φ) × SpeciesMatter.ClosedFlux Λ ℤ →₀ ℂ)) +
    closedHamiltonian (1 : ℤ) Λ (fun v ↦ flavourSite c (bg v)) (fun _ ↦ flavourParity Φ)
      (fun v ↦ flavourCharge (bg v)) hT (bothDirections Λ plaq)
      (fun _ ↦ -gmag / (2 * Fintype.card Φ)) (fun _ l ↦ g ^ 2 / 2 * (l : ℂ) ^ 2)
      (fun v ↦ flavourBilinear (diagonal fun α ↦ ((m v + μ α : ℝ) : ℂ)))
      (fun _ ↦ -(t : ℂ) • 1) (fun _ ↦ -(t : ℂ) • 1)

/-- **The gauge constraints of compact QED with fermions are eliminated** on every lattice: with an
additive `T` such that `div T(q) = q` for charges of total zero, `H ∘ W = W ∘ H_eff`, where `H_eff`
acts on the configurations of the fermions and the divergence-free fluxes without constraint. By
`LGT.SpeciesMatter.mem_range_closedEmbed_iff` the states that satisfy the Gauss law are the images
under `W` of the states of total charge zero. -/
theorem fermionHamiltonian_comp_closedEmbed :
    fermionHamiltonian c Λ bg plaq g gmag t m μ ∘ₗ closedEmbed (Λ := Λ) (tensorBasis ℂ) T
        (siteCharge fun v ↦ flavourCharge (Φ := Φ) (bg v)) 1 =
      closedEmbed (tensorBasis ℂ) T (siteCharge fun v ↦ flavourCharge (bg v)) 1 ∘ₗ
        fermionClosedHamiltonian c Λ bg plaq g gmag t m μ hT := by
  rw [fermionHamiltonian, fermionClosedHamiltonian]
  refine SpeciesMatter.intertwine_add ?_ ?_
  · rw [LinearMap.smul_comp, LinearMap.comp_smul]
    rfl
  · exact SpeciesMatter.hamiltonian_comp_closedEmbed (integerPairing c) 1 (integerPairing_one c) Λ
      hT (fun v ↦ isCharge_flavourSite c (bg v)) _ _ _
      (fun v ↦ transports_flavourBilinear (bg v) _) _ _

/-! ### Flavour symmetry -/

variable {μ}

/-- **The flavour symmetry**: `Σ_x ψ†_x Y ψ_x` commutes with the Hamiltonian when `Y` commutes with
the chemical potentials. For equal chemical potentials `Y` is arbitrary and the operators generate
`GL(N_f)`; for two flavours these include the three components of the isospin. -/
theorem commute_flavourGenerator {Y : Matrix Φ Φ ℂ}
    (hY : Commute Y (diagonal fun α ↦ (μ α : ℂ))) :
    Commute (flavourGenerator c Λ bg Y) (fermionHamiltonian c Λ bg plaq g gmag t m μ) := by
  refine ((Commute.one_right _).smul_right _).add_right
    (SpeciesMatter.commute_globalGenerator_hamiltonian _ _ _ Λ
      (fun v ↦ isGenerator_flavourBilinear c (bg v) Y) (fun _ ↦ commute_flavourBilinear_parity Y)
      _ _ _ (fun v ↦ commute_flavourBilinear ?_) (fun _ ↦ (Commute.one_right Y).smul_right _)
      fun _ ↦ (Commute.one_right Y).smul_right _)
  have h : (diagonal fun α ↦ ((m v + μ α : ℝ) : ℂ)) =
      (m v : ℂ) • (1 : Matrix Φ Φ ℂ) + diagonal fun α ↦ (μ α : ℂ) := by
    ext a b
    by_cases hab : a = b
    · subst hab; simp
    · simp [hab]
  rw [h]
  exact ((Commute.one_right Y).smul_right _).add_right hY

/-- **The number of the fermions of every flavour is conserved**, for all chemical potentials.
Source: arXiv:2304.05916, lines 684–686. -/
theorem commute_flavourNumber (α : Φ) :
    Commute (flavourNumber c Λ Φ bg α) (fermionHamiltonian c Λ bg plaq g gmag t m μ) :=
  commute_flavourGenerator c Λ bg plaq g gmag t m (commute_diagonal _ _)

/-! ### The chemical potentials -/

variable (μ)

/-- **The chemical potentials enter as `Σ_α μ_α N_α`.** -/
theorem fermionHamiltonian_eq_add_chemical :
    fermionHamiltonian c Λ bg plaq g gmag t m μ =
      fermionHamiltonian c Λ bg plaq g gmag t m 0 +
        ∑ α, (μ α : ℂ) • flavourNumber c Λ Φ bg α := by
  rw [← flavourGenerator_diagonal, fermionHamiltonian_eq, fermionHamiltonian_eq]
  have h : ∀ v, flavourBilinear (diagonal fun α ↦ ((m v + μ α : ℝ) : ℂ)) =
      flavourBilinear (diagonal fun α ↦ ((m v + (0 : Φ → ℝ) α : ℝ) : ℂ)) +
        flavourBilinear (diagonal fun α ↦ (μ α : ℂ)) := fun v ↦ by
    rw [flavourBilinear, flavourBilinear, flavourBilinear, ← map_add, ← map_add, diagonal_add]
    congr 3
    funext α
    push_cast
    simp
  simp only [h, map_add, Finset.sum_add_distrib, flavourGenerator, GaugeSystem.globalGenerator]
  abel

end CompactQED

end LGT

end
