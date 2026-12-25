/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.Schwinger.Species
import LGTLean.Realization.FermionCharge

/-!
# The Schwinger model with several flavours of fermions

Every site of the open chain carries fermions `ψ_{v,a}` with flavours `a` in a finite ordered set
`Φ`, in the occupation basis: the basis states of a site are the sets `t` of occupied flavours, and
the charge of `t` at the site `v` is `|t| - s_v` with a background charge `s_v`. The site is
`LGT.FermionFock.basisMatter` for the character `c` times the identity; the Hamiltonian
`LGT.Schwinger.speciesHamiltonian` has arbitrary mass matrices
`Σ_{ab} ψ†_{v,a} (μ_v)_{ab} ψ_{v,b}` and hopping matrices on the flavour index. For diagonal
matrices these are flavour-dependent masses, chemical potentials and hopping amplitudes.

This file proves, for any number of flavours: the gauge invariance, the elimination of the gauge
field `H ∘ W = W ∘ H_eff`, and the global symmetries. The generator
`Σ_v Σ_{ab} ψ†_{v,a} Y_{ab} ψ_{v,b}` of a matrix `Y` commutes with `H` and `H_eff` when `Y` commutes
with the mass and hopping matrices. For equal couplings of all flavours these are all
generators of `GL(F)`, in particular of the flavour group `SU(F)`; for diagonal couplings they are
the numbers `N_a` of the fermions of each flavour, which are conserved in every charge sector.

Source: Bañuls, Cichy, Cirac, Jansen and Kühn, arXiv:1611.00705, equation `hamiltonian`, and the
conservation of `N_0` and `N_1`, stated there in the sector of vanishing total charge
(section on the locations of the phase transitions).

## Main definitions

* `LGT.Schwinger.flavourSite`, `LGT.Schwinger.flavourCharge` — the site and its charge.
* `LGT.Schwinger.flavourHamiltonian`, `LGT.Schwinger.flavourEffectiveHamiltonian`.
* `LGT.Schwinger.flavourGenerator` — `Σ_v ψ†_v Y ψ_v` on the matter alone.

## Main results

* `LGT.Schwinger.commute_gauge_flavourHamiltonian` — gauge invariance.
* `LGT.Schwinger.flavourHamiltonian_comp_speciesEmbed` — **elimination of the gauge field**.
* `LGT.Schwinger.commute_flavourHamiltonian`, `LGT.Schwinger.commute_flavourGenerator` — **the
  flavour symmetry** of the gauge theory and of the matter alone.
* `LGT.Schwinger.commute_flavourNumber` — **the number of fermions of every flavour is
  conserved**.
-/

open ManyBody Matrix

noncomputable section

namespace LGT

namespace Schwinger

open AbelianFlux FermionFock
open SpeciesMatter (Transports IsCharge)

variable {G : Type*} [Group G] {Φ : Type*} [Fintype Φ] [LinearOrder Φ]

/-! ### The site -/

section Site

variable (c : G →* ℂˣ) (s : ℤ)

/-- **The site with fermions of the flavours `Φ`** and background charge `s`: all flavours carry
the character `c`. -/
def flavourSite : Matter (scalarRep c Φ) (Module.End ℂ (Finset Φ →₀ ℂ)) :=
  basisMatter (scalarRep c Φ) (c ^ (-s))

/-- The parity `(-1)^{|t|}` of the site, the string element. -/
def flavourParity (Φ : Type*) : Module.End ℂ (Finset Φ →₀ ℂ) :=
  diagEnd fun t ↦ (-1 : ℂ) ^ t.card

/-- The charge `|t| - s` of the set `t` of occupied flavours. -/
def flavourCharge (t : Finset Φ) : ℤ :=
  t.card - s

/-- The gauge transformations of the site multiply `|t⟩` by `c(g)^{|t| - s}`. -/
theorem flavourSite_charge (g : G) :
    ((flavourSite (Φ := Φ) c s).charge g : Module.End ℂ (Finset Φ →₀ ℂ)) =
      diagEnd fun t ↦ ((c g ^ flavourCharge s t : ℂˣ) : ℂ) := by
  rw [flavourSite, basisMatter_charge, scalarRep_apply, basisConj_secondQ_smul_one, powNumber,
    ← diagEnd_const_mul]
  congr 1
  funext t
  rw [flavourCharge, sub_eq_add_neg, _root_.zpow_add, zpow_natCast, Units.val_mul, mul_comm]
  simp

theorem flavourParity_eq : flavourParity Φ = basisConj Φ parity :=
  basisConj_parity.symm

theorem flavourParity_mem_invariants :
    flavourParity Φ ∈ (flavourSite (Φ := Φ) c s).invariants :=
  parity_mem_basisMatter_invariants _ _

theorem isCAR_flavourSite : (flavourSite (Φ := Φ) c s).IsCAR where
  ψ_ψ a b := by
    have h := congrArg (basisConj Φ) (c_c a b)
    rw [map_add, map_mul, map_mul, map_zero] at h
    exact h
  ψdag_ψdag a b := by
    have h := congrArg (basisConj Φ) (cdag_cdag a b)
    rw [map_add, map_mul, map_mul, map_zero] at h
    exact h
  ψ_ψdag a b := by
    have h := congrArg (basisConj Φ) (c_cdag a b)
    rw [map_add, map_mul, map_mul] at h
    refine h.trans ?_
    split_ifs <;> simp

theorem isJWString_flavourParity : (flavourSite (Φ := Φ) c s).IsJWString (flavourParity Φ) where
  mul_self := by rw [flavourParity_eq, ← map_mul, parity_mul_self, map_one]
  mem_invariants := flavourParity_mem_invariants c s
  anticomm_ψ a := by
    have h := congrArg (basisConj Φ) (parity_anticomm_c a)
    rwa [map_mul, map_neg, map_mul, ← flavourParity_eq] at h
  anticomm_ψdag a := by
    have h := congrArg (basisConj Φ) (parity_anticomm_cdag a)
    rwa [map_mul, map_neg, map_mul, ← flavourParity_eq] at h

theorem transports_cdag (a : Φ) :
    Transports (flavourCharge (Φ := Φ) s) 1 (basisConj Φ (cdag a)) := by
  intro t t' h
  rw [basisConj_cdag_single] at h
  split_ifs at h with ha
  · simp at h
  · rw [Finsupp.single_apply] at h
    rw [← (ite_ne_right_iff.mp h).1, flavourCharge, flavourCharge, Finset.card_insert_of_notMem ha]
    push_cast
    ring

theorem transports_c (a : Φ) :
    Transports (flavourCharge (Φ := Φ) s) (-1) (basisConj Φ (FermionFock.c a)) := by
  intro t t' h
  rw [basisConj_c_single] at h
  split_ifs at h with ha
  · rw [Finsupp.single_apply] at h
    have hc := Finset.card_erase_add_one ha
    rw [← (ite_ne_right_iff.mp h).1, flavourCharge, flavourCharge]
    omega
  · simp at h

/-- The operators of the site change its charge by `±1`. -/
theorem isCharge_flavourSite :
    IsCharge (flavourSite (Φ := Φ) c s) (flavourParity Φ) (flavourCharge s) where
  ψdag := transports_cdag s
  ψ := transports_c s
  string := Transports.diagEnd _

/-! ### Bilinears of the site -/

/-- The operator `Σ_{ab} ψ†_a Y_{ab} ψ_b` of a site, in the occupation basis. -/
def flavourBilinear (Y : Matrix Φ Φ ℂ) : Module.End ℂ (Finset Φ →₀ ℂ) :=
  basisConj Φ (oneBody Y)

/-- The bilinears preserve the charge. -/
theorem transports_flavourBilinear (Y : Matrix Φ Φ ℂ) :
    Transports (flavourCharge (Φ := Φ) s) 0 (flavourBilinear Y) := by
  rw [flavourBilinear, oneBody_apply]
  simp only [map_sum, map_smul, map_mul]
  exact Transports.sum _ fun a _ ↦ Transports.sum _ fun b _ ↦ Transports.smul
    (by simpa using (transports_cdag s a).mul (transports_c s b)) _

/-- `Σ_{ab} ψ†_a Y_{ab} ψ_b` acts on the multiplets of the site by the matrix `Y`. -/
theorem isGenerator_flavourBilinear (Y : Matrix Φ Φ ℂ) :
    (flavourSite (Φ := Φ) c s).IsGenerator Y (flavourBilinear Y) where
  ψdag a := by
    have h := congrArg (basisConj Φ) ((isGenerator_oneBody (scalarRep c Φ) Y).ψdag a)
    rw [map_sub, map_mul, map_mul] at h
    refine h.trans ?_
    simp only [vecMul, dotProduct, liftMatrix_apply, map_sum, map_mul, AlgEquiv.commutes]
    rfl
  ψ a := by
    have h := congrArg (basisConj Φ) ((isGenerator_oneBody (scalarRep c Φ) Y).ψ a)
    rw [map_sub, map_mul, map_mul] at h
    refine h.trans ?_
    simp only [mulVec, dotProduct, liftMatrix_apply, map_sum, map_neg, map_mul,
      AlgEquiv.commutes]
    rfl

theorem commute_flavourBilinear_parity (Y : Matrix Φ Φ ℂ) :
    Commute (flavourBilinear Y) (flavourParity Φ) := by
  rw [flavourParity_eq]
  exact (commute_oneBody_parity Y).map (basisConj Φ)

theorem commute_flavourBilinear {Y Z : Matrix Φ Φ ℂ} (h : Commute Y Z) :
    Commute (flavourBilinear Y) (flavourBilinear Z) := by
  refine Commute.map ?_ (basisConj Φ)
  rw [Commute, SemiconjBy, ← sub_eq_zero, oneBody_mul_oneBody_sub, h.eq, sub_self, map_zero]

/-- The bilinears are gauge invariant. -/
theorem flavourBilinear_mem_invariants (Y : Matrix Φ Φ ℂ) :
    flavourBilinear Y ∈ (flavourSite (Φ := Φ) c s).invariants := by
  refine (Matter.mem_invariants_iff _).mpr fun g ↦ ?_
  have h := (flavourSite (Φ := Φ) c s).vecMul_liftMatrix_dotProduct_ψ_mem_invariants
    (Γ := Y) fun g ↦ commute_scalarRep c Φ Y g
  have hY : ((flavourSite (Φ := Φ) c s).ψdag ᵥ* liftMatrix _ Y) ⬝ᵥ (flavourSite c s).ψ =
      flavourBilinear Y := by
    rw [flavourBilinear, oneBody_apply]
    simp only [vecMul, dotProduct, Finset.sum_mul, map_sum, map_smul, map_mul, liftMatrix_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← Algebra.commutes, mul_assoc, Algebra.smul_def]
    rfl
  exact (Matter.mem_invariants_iff _).mp (hY ▸ h) g

/-- A bilinear with a diagonal matrix is diagonal in the occupation basis: `Σ_{a ∈ t} m_a`. -/
theorem flavourBilinear_diagonal (m : Φ → ℂ) :
    flavourBilinear (diagonal m) = diagEnd fun t : Finset Φ ↦ ∑ a ∈ t, m a := by
  refine Finsupp.lhom_ext fun t r ↦ ?_
  have h : oneBody (diagonal m) = ∑ a, m a • number a := by
    rw [oneBody_apply]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_eq_single a (fun b _ hb ↦ by rw [diagonal_apply_ne' _ hb, zero_smul])
      (fun h ↦ absurd (Finset.mem_univ a) h), diagonal_apply_eq, number]
  rw [flavourBilinear, h, basisConj_single, diagEnd_single, map_smul, LinearMap.sum_apply]
  simp only [LinearMap.smul_apply, number_basis, smul_ite, smul_zero]
  rw [Finset.sum_ite_mem, Finset.univ_inter, ← Finset.sum_smul, map_smul, map_smul,
    Module.Basis.repr_self, Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul, smul_eq_mul,
    mul_one, mul_comm]

end Site

/-! ### The model -/

variable {Λ : Type*} [AddCommGroup Λ] (χ : Multiplicative Λ →* G →* ℂˣ) (u : Λ) {c : G →* ℂˣ}
  (hc : χ (Multiplicative.ofAdd u) = c) {L : ℕ} (bg : Fin (L + 1) → ℤ) (f : Fin L → Λ → ℂ)
  (μ : Fin (L + 1) → Matrix Φ Φ ℂ) (t t' : Fin L → Matrix Φ Φ ℂ)

/-- **The Hamiltonian of the Schwinger model with the flavours `Φ`** on the open chain, with
background charges `bg`, electric energies `f`, mass matrices `μ` and hopping matrices `t` along
and `t'` against the links. Source: arXiv:1611.00705, equation `hamiltonian`. -/
def flavourHamiltonian :
    Module.End ℂ (SpeciesMatter.StateSpace ℂ Λ (fun _ : Fin (L + 1) ↦ Finset Φ) (Fin L)) :=
  speciesHamiltonian χ u hc (fun v ↦ flavourSite c (bg v)) (fun _ ↦ flavourParity Φ) f
    (fun v ↦ flavourBilinear (μ v)) t t'

/-- **The effective Hamiltonian of the fermions alone.** -/
def flavourEffectiveHamiltonian (c : G →* ℂˣ) :
    Module.End ℂ ((Fin (L + 1) → Finset Φ) →₀ ℂ) :=
  speciesEffectiveHamiltonian u (fun v ↦ flavourSite c (bg v)) (fun _ ↦ flavourParity Φ)
    (fun v ↦ flavourCharge (bg v)) f (fun v ↦ flavourBilinear (μ v)) t t'

/-- **Gauge invariance** of the Schwinger model with several flavours. -/
theorem commute_gauge_flavourHamiltonian (g : Fin (L + 1) → G) :
    Commute ((SpeciesMatter.system χ u hc (chain L) fun v ↦ flavourSite (Φ := Φ) c (bg v)).gauge g :
      Module.End ℂ (SpeciesMatter.StateSpace ℂ Λ (fun _ : Fin (L + 1) ↦ Finset Φ) (Fin L)))
      (flavourHamiltonian χ u hc bg f μ t t') :=
  SpeciesMatter.commute_gauge_hamiltonian χ u hc (chain L)
    (fun v ↦ flavourParity_mem_invariants c (bg v)) _ _ f
    (fun v ↦ flavourBilinear_mem_invariants c (bg v) (μ v)) t t' g

/-- **Elimination of the gauge field of the Schwinger model with several flavours**:
`H ∘ W = W ∘ H_eff`. Source: arXiv:1611.00705, from `hamiltonian` to `spin_hamiltonian_raw`. -/
theorem flavourHamiltonian_comp_speciesEmbed :
    flavourHamiltonian χ u hc bg f μ t t' ∘ₗ speciesEmbed u (fun v ↦ flavourCharge (bg v)) =
      speciesEmbed u (fun v ↦ flavourCharge (bg v)) ∘ₗ
        flavourEffectiveHamiltonian u bg f μ t t' c :=
  speciesHamiltonian_comp_speciesEmbed χ u hc (fun v ↦ isCharge_flavourSite c (bg v)) f
    (fun v ↦ transports_flavourBilinear (bg v) (μ v)) t t'

/-! ### Flavour symmetry -/

variable {μ t t'}

/-- **The flavour symmetry of the gauge theory**: `Σ_v Σ_{ab} ψ†_{v,a} Y_{ab} ψ_{v,b}` commutes with
the Hamiltonian when `Y` commutes with the mass and hopping matrices. When these are scalars, `Y`
is arbitrary, and the operators generate `GL(F)`. -/
theorem commute_flavourHamiltonian {Y : Matrix Φ Φ ℂ} (hμ : ∀ v, Commute Y (μ v))
    (ht : ∀ e, Commute Y (t e)) (ht' : ∀ e, Commute Y (t' e)) :
    Commute ((SpeciesMatter.system χ u hc (chain L)
        fun v ↦ flavourSite (Φ := Φ) c (bg v)).globalGenerator fun _ ↦ flavourBilinear Y)
      (flavourHamiltonian χ u hc bg f μ t t') :=
  SpeciesMatter.commute_globalGenerator_hamiltonian χ u hc (chain L)
    (fun v ↦ isGenerator_flavourBilinear c (bg v) Y) (fun _ ↦ commute_flavourBilinear_parity Y)
    _ _ f
    (fun v ↦ commute_flavourBilinear (hμ v)) ht ht'

/-- The operator `Σ_v Σ_{ab} ψ†_{v,a} Y_{ab} ψ_{v,b}` on the fermions alone. -/
def flavourGenerator (L : ℕ) (Y : Matrix Φ Φ ℂ) :
    Module.End ℂ ((Fin (L + 1) → Finset Φ) →₀ ℂ) :=
  ∑ v, siteOp v (flavourBilinear Y)

/-- **The flavour symmetry of the fermions alone.** -/
theorem commute_flavourGenerator {Y : Matrix Φ Φ ℂ} (hμ : ∀ v, Commute Y (μ v))
    (ht : ∀ e, Commute Y (t e)) (ht' : ∀ e, Commute Y (t' e)) (χ : Multiplicative Λ →* G →* ℂˣ)
    (hc : χ (Multiplicative.ofAdd u) = c) :
    Commute (flavourGenerator L Y) (flavourEffectiveHamiltonian u bg f μ t t' c) :=
  commute_globalGenerator_speciesEffectiveHamiltonian u
    (fun v ↦ isCharge_flavourSite c (bg v)) f
    (fun v ↦ transports_flavourBilinear (bg v) (μ v))
    (fun v ↦ isGenerator_flavourBilinear c (bg v) Y)
    (fun v ↦ transports_flavourBilinear (bg v) Y) (fun _ ↦ commute_flavourBilinear_parity Y)
    (fun v ↦ commute_flavourBilinear (hμ v)) ht ht' χ hc

/-- The number `N_a = Σ_v ψ†_{v,a} ψ_{v,a}` of the fermions of the flavour `a`. -/
def flavourNumber (L : ℕ) (a : Φ) : Module.End ℂ ((Fin (L + 1) → Finset Φ) →₀ ℂ) :=
  flavourGenerator L (diagonal (Pi.single a 1))

/-- `N_a` counts the sites at which the flavour `a` is occupied. -/
theorem flavourNumber_single (a : Φ) (s : Fin (L + 1) → Finset Φ) :
    flavourNumber L a (Finsupp.single s 1) =
      Finsupp.single s ((Finset.univ.filter fun v ↦ a ∈ s v).card : ℂ) := by
  rw [flavourNumber, flavourGenerator, LinearMap.sum_apply]
  simp only [siteOp_single, flavourBilinear_diagonal, diagEnd_single, mul_one,
    Finsupp.mapDomain_single, Function.update_eq_self]
  rw [← Finsupp.single_finsetSum]
  congr 1
  simp [Pi.single_apply]

/-- **The number of fermions of every flavour is conserved** when the mass and hopping matrices
are diagonal, whatever the masses, chemical potentials and hopping amplitudes of the flavours, and
in every sector of the total charge. Source: arXiv:1611.00705, section on the locations of the
phase transitions, where it is stated for two flavours in the sector of vanishing total charge. -/
theorem commute_flavourNumber (m : Fin (L + 1) → Φ → ℂ) (x x' : Fin L → Φ → ℂ) (a : Φ)
    (χ : Multiplicative Λ →* G →* ℂˣ) (hc : χ (Multiplicative.ofAdd u) = c) :
    Commute (flavourNumber L a) (flavourEffectiveHamiltonian u bg f (fun v ↦ diagonal (m v))
      (fun e ↦ diagonal (x e)) (fun e ↦ diagonal (x' e)) c) :=
  commute_flavourGenerator u bg f (fun _ ↦ commute_diagonal _ _) (fun _ ↦ commute_diagonal _ _)
    (fun _ ↦ commute_diagonal _ _) χ hc

/-- **The flavour group**: when all flavours have the same masses and hopping amplitudes, the
operator of every matrix `Y` on the flavour index commutes with the Hamiltonian; for traceless
anti-Hermitian `Y` these generate the action of `SU(F)`. -/
theorem commute_flavourGenerator_scalar (Y : Matrix Φ Φ ℂ) (m : Fin (L + 1) → ℂ) (x x' : Fin L → ℂ)
    (χ : Multiplicative Λ →* G →* ℂˣ) (hc : χ (Multiplicative.ofAdd u) = c) :
    Commute (flavourGenerator L Y) (flavourEffectiveHamiltonian u bg f (fun v ↦ m v • 1)
      (fun e ↦ x e • 1) (fun e ↦ x' e • 1) c) :=
  commute_flavourGenerator u bg f (fun _ ↦ (Commute.one_right Y).smul_right _)
    (fun _ ↦ (Commute.one_right Y).smul_right _) (fun _ ↦ (Commute.one_right Y).smul_right _) χ hc

end Schwinger

end LGT

end
