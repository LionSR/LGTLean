/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureFlux.ZNLimit
import LGTLean.Gauge.Lattices.SquareTorusPoisson
import LGTLean.Gauge.PrescribedDivergence

/-!
# Compact QED on the torus in plaquette variables

On the `L × L` torus the Kogut–Susskind Hamiltonian of compact QED,
`(g²/2) Σ_e E_e² + (1/2g²) Σ_p (2 - U_p - U_p†)`, preserves the static charges `div E` and the two
windings of the flux. A sector is that of an integer flux `T`, and its fluxes are `T + curl n` with
`n` a height function on the plaquettes, unique up to a constant (`LGT.SquareTorus.sectorEquiv`).

On the wave functions of `n`, finitely supported functions on `ℤ^P / ℤ(1, …, 1)`, the Hamiltonian
is `E_C + (1/g²) Σ_p (1 - cos θ_p) + (g²/2) Σ_p Σ_i (L_p - L_{p - e_i} + ε_p - ε_{p - e_i})²`
(`LGT.CompactQED.plaquetteHamiltonian`), with `-Δ ε = rot T`, `-Δ φ = div T`, `m` the mean of `T`
and `E_C = (g²/2) (L² (m₁² + m₂²) + Σ_e (∇φ)_e²)`. This is
`LGT.CompactQED.hamiltonianKS_comp_sectorInclusion`: the inclusion of the wave functions of `n` into
those of the flux is injective, has the wave functions of the sector as its range, and intertwines
the two Hamiltonians. It holds for all static charges and in all winding sectors; the source treats
two charges on one row and the winding sector of the straight string, for which `m = (d / L², 0)`
(`LGT.CompactQED.coulombEnergy_string`).

**Local fix (global constraint):** the source takes wave functions of the plaquette variables
`(L_p) ∈ ℤ^P` themselves and imposes `∏_p U_p ψ = ψ`. Only `ψ = 0` satisfies this
(`LGT.CompactQED.prod_raise_apply_eq_self_iff`), also among the square-summable functions
(`LGT.CompactQED.eq_zero_of_summable_of_add_one`). On the functions of the classes modulo constants
`∏_p U_p = 1` is an identity (`LGT.CompactQED.prod_raise_heights`). See
`docs/paper-gaps/bezc20_plaquette_constraint.tex`.

**Local fix (Coulomb energy):** `E_C` has the sum of the squares of the Coulomb field, where the
source prints the sum of the field. See `docs/paper-gaps/bezc20_coulomb_energy.tex`.

Source: Bender, Emonts, Zohar and Cirac, arXiv:2006.10038v2: `kogutsusskind` (lines 127–131), the
Gauss law (lines 143–146), `Hamiltonianref` (lines 163–172), `globalconstraint` (lines 174–176) and
the appendix `appformulation` (lines 609–699).

## Main definitions

* `LGT.CompactQED.plaquetteHamiltonian` — the Hamiltonian in the plaquette variables.
* `LGT.CompactQED.sectorInclusion` — the wave functions of the heights as those of a sector.
* `LGT.CompactQED.coulombEnergy` — the energy offset `E_C`.

## Main results

* `LGT.CompactQED.hamiltonianKS_comp_sectorInclusion` — **the plaquette formulation**.
* `LGT.CompactQED.hamiltonianKS_apply_eq` — the same for the matrix elements.
* `LGT.CompactQED.exists_divergence_eq_iff` — the static charges that occur.
-/

open Finset LGT.AbelianFlux LGT.SquareTorus

noncomputable section

namespace LGT

namespace CompactQED

/-! ### The plaquette Hamiltonian -/

variable {L : ℕ} [NeZero L]

/-- The energy of the transversal field of a height function `L_p`, on top of the field `ε` of the
static charges: `Σ_p Σ_i (L_p - L_{p - e_i} + ε_p - ε_{p - e_i})²`
(`LGT.CompactQED.transversalEnergy_mk`). It depends on the differences of the `L_p` only. -/
def transversalEnergy (ε : ZMod L × ZMod L → ℝ) (q : Heights L ℤ) : ℝ :=
  ∑ e, (((Heights.curl q e : ℤ) : ℝ) + curl ε e) ^ 2

/-- Source: arXiv:2006.10038v2, the last term of `Hamiltonianref`, lines 163–172. -/
theorem transversalEnergy_mk (ε : ZMod L × ZMod L → ℝ) (n : ZMod L × ZMod L → ℤ) :
    transversalEnergy ε (Heights.mk n) =
      ∑ p, (((n p : ℝ) - n (p.1 - 1, p.2) + ε p - ε (p.1 - 1, p.2)) ^ 2 +
        ((n p : ℝ) - n (p.1, p.2 - 1) + ε p - ε (p.1, p.2 - 1)) ^ 2) := by
  rw [transversalEnergy, sum_links, ← sum_add_distrib]
  exact sum_congr rfl fun p _ ↦ by
    simp only [Heights.curl_mk, curl_horizontal, curl_vertical, Int.cast_sub]
    ring

/-- The class of the height function `δ_p`: `U_p` raises the flux around the plaquette `p`. -/
def plaquetteStep (p : ZMod L × ZMod L) : Heights L ℤ :=
  Heights.mk (Pi.single p 1)

/-- **The Hamiltonian of compact QED in the plaquette variables**,
`E_C + (1/g²) Σ_p (1 - cos θ_p) + (g²/2) Σ_p Σ_i (L_p - L_{p - e_i} + ε_p - ε_{p - e_i})²` with
`cos θ_p = (U_p + U_p†) / 2`, on the finitely supported functions of the heights modulo constants.
Source: arXiv:2006.10038v2, `Hamiltonianref`, lines 163–172. -/
def plaquetteHamiltonian (g EC : ℝ) (ε : ZMod L × ZMod L → ℝ) :
    Module.End ℂ (Heights L ℤ →₀ ℂ) :=
  diagEnd (fun q ↦ ((EC + g ^ 2 / 2 * transversalEnergy ε q : ℝ) : ℂ)) +
    (((g ^ 2)⁻¹ : ℝ) : ℂ) • ∑ p : ZMod L × ZMod L,
      (1 - (1 / 2 : ℂ) • (raise (plaquetteStep p) + lower (plaquetteStep p)))

/-- **The Coulomb energy** `E_C = (g²/2) (L² (m₁² + m₂²) + Σ_e (∇φ)_e²)` of a flux of mean `m`.
Source: arXiv:2006.10038v2, line 697, where `m = (d / L², 0)`, with the square of `∇φ`. -/
def coulombEnergy (g : ℝ) (m : ℝ × ℝ) (φ : ZMod L × ZMod L → ℝ) : ℝ :=
  g ^ 2 / 2 * ((L : ℝ) ^ 2 * (m.1 ^ 2 + m.2 ^ 2) + ∑ e, coulombField φ e ^ 2)

/-! ### The sectors -/

/-- **The wave functions of the heights as wave functions of the flux** in the sector of `T`:
`|q⟩ ↦ |T + curl q⟩`. -/
def sectorInclusion (T : (ZMod L × ZMod L) × Bool → ℤ) :
    (Heights L ℤ →₀ ℂ) →ₗ[ℂ] (((ZMod L × ZMod L) × Bool → ℤ) →₀ ℂ) :=
  Finsupp.lmapDomain ℂ ℂ fun q ↦ T + Heights.curl q

@[simp]
theorem sectorInclusion_single (T : (ZMod L × ZMod L) × Bool → ℤ) (q : Heights L ℤ) (c : ℂ) :
    sectorInclusion T (Finsupp.single q c) = Finsupp.single (T + Heights.curl q) c :=
  Finsupp.mapDomain_single

theorem sectorMap_injective (T : (ZMod L × ZMod L) × Bool → ℤ) :
    Function.Injective fun q : Heights L ℤ ↦ T + Heights.curl q :=
  fun _ _ h ↦ Heights.curl_injective (add_left_cancel h)

theorem sectorInclusion_injective (T : (ZMod L × ZMod L) × Bool → ℤ) :
    Function.Injective (sectorInclusion T) :=
  Finsupp.mapDomain_injective (sectorMap_injective T)

/-- **The range of the inclusion** is the space of the wave functions with the static charges
`div T` and the windings of `T`. -/
theorem range_sectorInclusion (T : (ZMod L × ZMod L) × Bool → ℤ) :
    LinearMap.range (sectorInclusion T) = Finsupp.supported ℂ ℂ (sector T) := by
  rw [LinearMap.range_eq_map, ← Finsupp.supported_univ, sectorInclusion,
    Finsupp.lmapDomain_supported, Set.image_univ]
  congr 1
  ext l
  rw [mem_sector_iff]
  exact exists_congr fun q ↦ eq_comm

/-- **The static charges** `Q` for which the Gauss law has a solution are those of total zero. -/
theorem exists_divergence_eq_iff (Q : ZMod L × ZMod L → ℤ) :
    (∃ T : (ZMod L × ZMod L) × Bool → ℤ, (squareTorus L).divergence T = Q) ↔ ∑ v, Q v = 0 := by
  constructor
  · rintro ⟨T, rfl⟩
    exact Lattice.sum_divergence T
  · intro h
    obtain ⟨T, hT⟩ := (squareTorus L).exists_divergence_eq_of_sum_reachable (q := Q) fun v ↦ by
      classical
      rw [← h]
      exact sum_congr (filter_true_of_mem fun w _ ↦ Z2.squareTorus_connected v w) fun _ _ ↦ rfl
    exact ⟨T, funext hT⟩

/-- `U_p` on the fluxes raises the height at `p`. -/
theorem raise_comp_sectorInclusion (T : (ZMod L × ZMod L) × Bool → ℤ) (p : ZMod L × ZMod L) :
    raise (𝕜 := ℂ) (squareTorusPlaquettes L p).2.flow ∘ₗ sectorInclusion T =
      sectorInclusion T ∘ₗ raise (plaquetteStep p) := by
  have h : (squareTorusPlaquettes L p).2.flow = Heights.curl (plaquetteStep p) := by
    rw [plaquetteStep, Heights.curl_mk, ← flow_smul_eq_curl_single]
    simp [squareTorusPlaquettes]
  refine Finsupp.lhom_ext fun q c ↦ ?_
  simp only [LinearMap.comp_apply, sectorInclusion_single, raise_single, h, map_add, add_assoc]

theorem lower_comp_sectorInclusion (T : (ZMod L × ZMod L) × Bool → ℤ) (p : ZMod L × ZMod L) :
    lower (𝕜 := ℂ) (squareTorusPlaquettes L p).2.flow ∘ₗ sectorInclusion T =
      sectorInclusion T ∘ₗ lower (plaquetteStep p) := by
  have h : (squareTorusPlaquettes L p).2.flow = Heights.curl (plaquetteStep p) := by
    rw [plaquetteStep, Heights.curl_mk, ← flow_smul_eq_curl_single]
    simp [squareTorusPlaquettes]
  refine Finsupp.lhom_ext fun q c ↦ ?_
  simp only [LinearMap.comp_apply, sectorInclusion_single, lower_single, h, map_sub, add_sub_assoc]

/-! ### The plaquette formulation -/

/-- The electric energy in a sector. -/
theorem sum_sq_sector {T : (ZMod L × ZMod L) × Bool → ℤ} {φ ε : ZMod L × ZMod L → ℝ}
    (hφ : ∀ v, -laplacian φ v = (squareTorus L).divergence T v)
    (hε : ∀ v, -laplacian ε v = rot T v) (q : Heights L ℤ) (g : ℝ) :
    g ^ 2 / 2 * ∑ e, (((T + Heights.curl q) e : ℤ) : ℝ) ^ 2 =
      coulombEnergy g (mean fun e ↦ (T e : ℝ)) φ + g ^ 2 / 2 * transversalEnergy ε q := by
  induction q using QuotientAddGroup.induction_on with
  | H n =>
    have hφ' : ∀ v, -laplacian φ v = (squareTorus L).divergence (fun e ↦ (T e : ℝ)) v :=
      fun v ↦ by
        rw [hφ, divergence_apply, divergence_apply]
        push_cast
        rfl
    have hε' : ∀ v, -laplacian ε v = rot (fun e ↦ (T e : ℝ)) v := fun v ↦ by
      rw [hε, rot, rot]
      push_cast
      rfl
    have h := sum_sq_add_curl hφ' hε' fun v ↦ (n v : ℝ)
    have hc : ∀ e, (((T + Heights.curl (Heights.mk n)) e : ℤ) : ℝ) =
        ((fun e ↦ (T e : ℝ)) + curl fun v ↦ (n v : ℝ)) e := by
      rintro ⟨v, b⟩
      cases b <;> simp
    rw [transversalEnergy_mk, coulombEnergy, ← mul_add, ← h]
    exact congrArg _ (sum_congr rfl fun e _ ↦ by rw [← hc e])

/-- **The plaquette formulation of compact QED on the torus.** Let `T` be an integer flux, `φ` and
`ε` solutions of `-Δ φ = div T` and `-Δ ε = rot T`. The Kogut–Susskind Hamiltonian
`(g²/2) Σ E² + (1/2g²) Σ_p (2 - U_p - U_p†)`, the library's Hamiltonian plus the constant `L² / g²`,
is on the sector of `T` the plaquette Hamiltonian with the Coulomb energy of `φ` and of the mean of
`T`. The static charges `div T` and the windings of `T` are arbitrary. Source: arXiv:2006.10038v2,
`kogutsusskind` and `Hamiltonianref`, lines 127–131 and 163–172, and lines 690–699. -/
theorem hamiltonianKS_comp_sectorInclusion {T : (ZMod L × ZMod L) × Bool → ℤ}
    {φ ε : ZMod L × ZMod L → ℝ}
    (hφ : ∀ v, -laplacian φ v = (squareTorus L).divergence T v)
    (hε : ∀ v, -laplacian ε v = rot T v) (g : ℝ) :
    (ZNLimit.hamiltonianKS (squareTorus L) (squareTorusPlaquettes L) g +
        (((L : ℝ) ^ 2 / g ^ 2 : ℝ) : ℂ) • 1) ∘ₗ sectorInclusion T =
      sectorInclusion T ∘ₗ
        plaquetteHamiltonian g (coulombEnergy g (mean fun e ↦ (T e : ℝ)) φ) ε := by
  have hE : (((g ^ 2 / 2 : ℝ) : ℂ) • diagEnd (𝕜 := ℂ)
        (fun l : (ZMod L × ZMod L) × Bool → ℤ ↦ ∑ e, ((l e : ℤ) : ℂ) ^ 2)) ∘ₗ sectorInclusion T =
      sectorInclusion T ∘ₗ diagEnd (fun q ↦ ((coulombEnergy g (mean fun e ↦ (T e : ℝ)) φ +
        g ^ 2 / 2 * transversalEnergy ε q : ℝ) : ℂ)) := by
    refine Finsupp.lhom_ext fun q c ↦ ?_
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, sectorInclusion_single, diagEnd_single,
      Finsupp.smul_single, smul_eq_mul, ← sum_sq_sector hφ hε q g]
    push_cast
    rw [mul_assoc]
  have hM : ((∑ p, ((-((g ^ 2)⁻¹ / 2) : ℝ) : ℂ) • (raise (𝕜 := ℂ)
        (squareTorusPlaquettes L p).2.flow + lower (squareTorusPlaquettes L p).2.flow)) +
        (((L : ℝ) ^ 2 / g ^ 2 : ℝ) : ℂ) • 1) ∘ₗ sectorInclusion T =
      sectorInclusion T ∘ₗ ((((g ^ 2)⁻¹ : ℝ) : ℂ) • ∑ p : ZMod L × ZMod L,
        (1 - (1 / 2 : ℂ) • (raise (plaquetteStep p) + lower (plaquetteStep p)))) := by
    have hr : ∀ p ψ, raise (𝕜 := ℂ) (squareTorusPlaquettes L p).2.flow (sectorInclusion T ψ) =
        sectorInclusion T (raise (plaquetteStep p) ψ) := fun p ↦
      LinearMap.congr_fun (raise_comp_sectorInclusion T p)
    have hl : ∀ p ψ, lower (𝕜 := ℂ) (squareTorusPlaquettes L p).2.flow (sectorInclusion T ψ) =
        sectorInclusion T (lower (plaquetteStep p) ψ) := fun p ↦
      LinearMap.congr_fun (lower_comp_sectorInclusion T p)
    refine LinearMap.ext fun ψ ↦ ?_
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sum_apply,
      LinearMap.smul_apply, LinearMap.sub_apply, one_apply_eq_self, map_smul, map_sum, map_sub,
      map_add, hr, hl, sum_sub_distrib, ← smul_sum, sum_const, card_univ, Fintype.card_prod,
      ZMod.card, ← Nat.cast_smul_eq_nsmul ℂ]
    match_scalars <;> ring
  rw [ZNLimit.hamiltonianKS_eq, add_assoc, LinearMap.add_comp, hE, hM, ← LinearMap.comp_add,
    plaquetteHamiltonian]

/-- **The plaquette formulation with the explicit fields** `φ` and `ε` of the source, for static
charges and windings given by an arbitrary integer flux `T`. -/
theorem hamiltonianKS_comp_sectorInclusion_poissonSolution
    (T : (ZMod L × ZMod L) × Bool → ℤ) (g : ℝ) :
    (ZNLimit.hamiltonianKS (squareTorus L) (squareTorusPlaquettes L) g +
        (((L : ℝ) ^ 2 / g ^ 2 : ℝ) : ℂ) • 1) ∘ₗ sectorInclusion T =
      sectorInclusion T ∘ₗ plaquetteHamiltonian g
        (coulombEnergy g (mean fun e ↦ (T e : ℝ))
          (poissonSolution fun v ↦ (((squareTorus L).divergence T v : ℤ) : ℝ)))
        (poissonSolution fun v ↦ ((rot T v : ℤ) : ℝ)) := by
  refine hamiltonianKS_comp_sectorInclusion (fun v ↦ neg_laplacian_poissonSolution ?_ v)
    (fun v ↦ neg_laplacian_poissonSolution ?_ v) g
  · rw [← Int.cast_sum, Lattice.sum_divergence, Int.cast_zero]
  · refine Eq.trans (sum_congr rfl fun v _ ↦ ?_) (sum_rot fun e ↦ (T e : ℝ))
    simp only [rot, Int.cast_sub]

/-- **The matrix elements of the two Hamiltonians agree**: that of the plaquette Hamiltonian between
two classes of heights is that of the Kogut–Susskind Hamiltonian between their fluxes. -/
theorem hamiltonianKS_apply_eq {T : (ZMod L × ZMod L) × Bool → ℤ} {φ ε : ZMod L × ZMod L → ℝ}
    (hφ : ∀ v, -laplacian φ v = (squareTorus L).divergence T v)
    (hε : ∀ v, -laplacian ε v = rot T v) (g : ℝ) (q q' : Heights L ℤ) :
    (ZNLimit.hamiltonianKS (squareTorus L) (squareTorusPlaquettes L) g +
        (((L : ℝ) ^ 2 / g ^ 2 : ℝ) : ℂ) • 1)
        (Finsupp.single (T + Heights.curl q) 1) (T + Heights.curl q') =
      plaquetteHamiltonian g (coulombEnergy g (mean fun e ↦ (T e : ℝ)) φ) ε
        (Finsupp.single q 1) q' := by
  have h := LinearMap.congr_fun (hamiltonianKS_comp_sectorInclusion hφ hε g) (Finsupp.single q 1)
  rw [LinearMap.comp_apply, sectorInclusion_single, LinearMap.comp_apply] at h
  rw [h]
  exact Finsupp.mapDomain_apply_of_injective (sectorMap_injective T) _ q'

/-! ### The straight string -/

/-- The flow of a horizontal walk of `d` links has `d` on the horizontal links in total. -/
theorem sum_flow_rowWalk (y : ZMod L) : ∀ (d : ℕ) (x : ZMod L),
    ∑ v, (Z2.rowWalk y d x).flow (v, false) = d ∧ ∑ v, (Z2.rowWalk y d x).flow (v, true) = 0
  | 0, x => by simp [Z2.rowWalk, Lattice.Path.flow]
  | d + 1, x => by
    obtain ⟨h1, h2⟩ := sum_flow_rowWalk y d (x + 1)
    simp only [Z2.rowWalk, Lattice.Path.flow_cast, Lattice.Path.flow, Pi.add_apply, sum_add_distrib]
    constructor
    · refine (congrArg _ h1).trans ?_
      simp [Pi.single_apply, add_comm]
    · refine (congrArg _ h2).trans ?_
      simp

/-- **The Coulomb energy of the string of the source**: for the straight string of `d` links along
the row `d₂` between two opposite charges, `E_C = (g²/2) (d² / L² + Σ_e (∇φ)_e²)`. Source:
arXiv:2006.10038v2, line 697, with the square of the Coulomb field. -/
theorem coulombEnergy_string (g : ℝ) (x d₂ : ZMod L) (d : ℕ) (φ : ZMod L × ZMod L → ℝ) :
    coulombEnergy g (mean fun e ↦ ((Z2.rowWalk d₂ d x).flow e : ℝ)) φ =
      g ^ 2 / 2 * ((d : ℝ) ^ 2 / (L : ℝ) ^ 2 + ∑ e, coulombField φ e ^ 2) := by
  have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  obtain ⟨h1, h2⟩ := sum_flow_rowWalk d₂ d x
  rw [coulombEnergy, mean]
  simp only [← Int.cast_sum, h1, h2]
  push_cast
  congr 2
  field_simp
  ring

/-! ### The global constraint -/

/-- A product of raising operators raises by the sum. -/
theorem prod_map_raise {X ι : Type*} [AddCommGroup X] (w : ι → X) (l : List ι) :
    (l.map fun i ↦ raise (𝕜 := ℂ) (w i)).prod = raise (l.map w).sum := by
  induction l with
  | nil => exact (Finsupp.lhom_ext fun x c ↦ by simp)
  | cons i l ih => rw [List.map_cons, List.prod_cons, ih, PureFlux.raise_mul_raise, List.map_cons,
      List.sum_cons, add_comm]

/-- **The global constraint is an identity on the heights modulo constants**: `∏_p U_p = 1`. Source:
arXiv:2006.10038v2, `globalconstraint`, lines 174–176. -/
theorem prod_raise_heights :
    ((univ : Finset (ZMod L × ZMod L)).toList.map fun p ↦
      raise (𝕜 := ℂ) (plaquetteStep p)).prod = 1 := by
  have h : ((univ : Finset (ZMod L × ZMod L)).toList.map plaquetteStep).sum = 0 := by
    rw [Finset.sum_map_toList]
    change ∑ p, QuotientAddGroup.mk' _ (Pi.single p (1 : ℤ)) = 0
    rw [← map_sum]
    refine (QuotientAddGroup.eq_zero_iff _).mpr ⟨1, ?_⟩
    exact (Finset.univ_sum_single (fun _ : ZMod L × ZMod L ↦ (1 : ℤ))).symm
  rw [prod_map_raise, h]
  exact Finsupp.lhom_ext fun q c ↦ by simp

/-- **A square-summable function of the plaquette variables that is invariant under raising all of
them by one vanishes.** -/
theorem eq_zero_of_summable_of_add_one {P : Type*} [Nonempty P] {f : (P → ℤ) → ℂ}
    (hf : Summable fun n ↦ ‖f n‖ ^ 2) (h : ∀ n, f (n + 1) = f n) : f = 0 := by
  funext n
  have hc : ∀ m : ℕ, f (n + m) = f n := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.cast_succ, ← add_assoc, h, ih]
  have hi : Function.Injective fun m : ℕ ↦ n + (m : P → ℤ) := fun a b hab ↦ by
    have := congrFun (add_left_cancel hab) (Classical.arbitrary P)
    simpa using this
  have hs := hf.comp_injective hi
  simp only [Function.comp_def, hc] at hs
  exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp ((summable_const_iff _).mp hs))

/-- **The global constraint on functions of the plaquette variables themselves has the solution zero
only**: a finitely supported `ψ` on `ℤ^P` with `∏_p U_p ψ = ψ` vanishes. Source: arXiv:2006.10038v2,
lines 152–159 and `globalconstraint`, lines 174–176. -/
theorem prod_raise_apply_eq_self_iff {P : Type*} [Fintype P] [DecidableEq P] [Nonempty P]
    (ψ : (P → ℤ) →₀ ℂ) :
    ((univ : Finset P).toList.map fun p ↦
      raise (𝕜 := ℂ) (Pi.single p (1 : ℤ) : P → ℤ)).prod ψ = ψ ↔ ψ = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, map_zero]⟩
  rw [prod_map_raise, Finset.sum_map_toList,
    show ∑ p : P, (Pi.single p (1 : ℤ) : P → ℤ) = 1 from
      Finset.univ_sum_single (fun _ : P ↦ (1 : ℤ))] at h
  refine DFunLike.coe_injective (eq_zero_of_summable_of_add_one (f := ψ) ?_ fun n ↦ ?_)
  · refine summable_of_ne_finset_zero (s := ψ.support) fun n hn ↦ ?_
    rw [Finsupp.notMem_support_iff.mp hn, norm_zero, zero_pow two_ne_zero]
  · conv_lhs => rw [← h]
    exact Finsupp.mapDomain_apply_of_injective (add_left_injective (1 : P → ℤ)) ψ n

end CompactQED

end LGT

end
