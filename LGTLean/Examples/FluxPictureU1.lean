/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.MeasureTheory.Group.Circle
import LGTLean.Examples.CutoffSpectrumU1
import LGTLean.Models.PureFlux.FunctionPicture

/-!
# Compact QED in the flux basis and on the wave functions of the gauge field

The Kogut–Susskind Hamiltonian of compact QED is studied in this library in two forms: on the
integer fluxes, `H = (g²/2) Σ_e m_e² - (1/2g²) Σ_p (U_p + U_p†)` (`LGT.ZNLimit.hamiltonianKS`), and,
as the case `G = U(1)` of the Yang–Mills Hamiltonian of a compact group, on the functions of the
gauge field in `L²(U(1)^E)`. The Fourier series identifies the two:

* `LGT.StrongCoupling.functionEquiv_hamiltonianKS` — it carries one Hamiltonian into the other;
* `LGT.StrongCoupling.minMaxValue_physical_eq` — the min–max values on the physical states are
  those on the divergence-free fluxes, and `LGT.StrongCoupling.minMaxValue_staticCharge_eq` those
  with static charges `q` are those on the fluxes with divergence `q`;
* `LGT.StrongCoupling.exists_unitary_hamiltonianKS` — the self-adjoint Hamiltonians are unitarily
  equivalent.

So the theorems on the strong coupling expansion and on the flux cutoff in the flux basis
(`LGTLean/Examples/CutoffSpectrumU1.lean`) and those for every compact group
(`LGTLean/Models/YangMills/CutoffStrongCoupling.lean`) are about the same operator. The generators
of the Yang–Mills Hamiltonian are normalized by `tr(T_a T_b) = δ_{ab}/2`, for which the Casimir of
the flux `m` is `m²/2`; the electric coupling is therefore `g²` there.

Source: arXiv:1409.3085v2, lines 367–406.
-/

open Matrix ManyBody MeasureTheory LGT.AbelianFlux LGT.RepFunctions LGT.ZNLimit LGT.PureFlux
  LGT.Compression

noncomputable section

namespace LGT

namespace StrongCoupling

/-- The defining character of `U(1)` has infinite order. -/
theorem zpow_toUnits_eq_one (m : ℤ) (h : (Circle.toUnits : Circle →* ℂˣ) ^ m = 1) : m = 0 := by
  by_contra hm
  have h1 := congrArg (Units.val : ℂˣ → ℂ) (DFunLike.congr_fun h (Circle.exp (Real.pi / m)))
  have h2 : ((Circle.exp (Real.pi / m) : ℂ)) ^ m = Complex.exp (Real.pi * Complex.I) := by
    rw [Circle.coe_exp, ← Complex.exp_intCast_mul]
    congr 1
    push_cast
    field_simp
  rw [MonoidHom.zpow_apply, MonoidHom.one_apply, Units.val_zpow_eq_zpow_val, Units.val_one] at h1
  have h3 := h2.symm.trans h1
  rw [Complex.exp_pi_mul_I] at h3
  norm_num at h3

theorem continuous_charRep_toUnits : Continuous (charRep Circle.toUnits) := by
  refine continuous_pi fun _ ↦ continuous_pi fun _ ↦ ?_
  exact continuous_subtypeVal

theorem charRep_toUnits_mem (z : Circle) : charRep Circle.toUnits z ∈ unitaryGroup Unit ℂ := by
  rw [mem_unitaryGroup_iff]
  ext
  simp [Matrix.mul_apply, star_eq_conjTranspose, Complex.mul_conj]

variable {V E P : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype P]
  (Λ : Lattice V E) (plaq : P → Σ x : V, Λ.Path x x) (g : ℝ) {ι : Type*} [Fintype ι]
  [DecidableEq ι] {T : ι → lieAlgebra (charRep Circle.toUnits)} (hT : IsColourBasis T)

variable (V E) in
/-- **The Fourier series** `|l⟩ ↦ ∏_e u_e^{l_e}` on the lattice. -/
abbrev fourier :=
  functionEquiv zpow_toUnits_eq_one V E

variable (T) in
/-- The Kogut–Susskind Hamiltonian of compact QED on the functions of the gauge field: the
Yang–Mills Hamiltonian of `U(1)` with the couplings `g²` and `-1/(2g²)`. -/
abbrev functionHamiltonian :=
  YangMills.couplingHamiltonian Λ (YangMills.noMatter V (charRep Circle.toUnits)) T
    (fun _ ↦ g ^ 2) (fun _ : P ↦ ((-((g ^ 2)⁻¹ / 2) : ℝ) : ℂ)) plaq

theorem hamiltonianKS_eq_electric : hamiltonianKS Λ plaq g =
    hermitianHamiltonian (integerPairing Circle.toUnits) 1 (integerPairing_one Circle.toUnits) Λ
      plaq (fun _ ↦ ((-((g ^ 2)⁻¹ / 2) : ℝ) : ℂ)) fun _ m ↦ g ^ 2 * ((m : ℝ) ^ 2 / 2) := by
  rw [hamiltonianKS_eq_hermitianHamiltonian]
  congr 1
  funext _ m
  ring

include hT

/-- **The Fourier series carries the Hamiltonian of the integer fluxes into that of the functions
of the gauge field.** -/
theorem functionEquiv_hamiltonianKS (x : (E → ℤ) →₀ ℂ) :
    fourier V E (hamiltonianKS Λ plaq g x) =
      functionHamiltonian Λ plaq g T (fourier V E x) := by
  rw [hamiltonianKS_eq_electric]
  exact functionEquiv_hermitianHamiltonian _ Λ plaq _ (fun _ ↦ g ^ 2) hT x

variable (μ : Measure Circle) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]

theorem minMaxValue_fourier (S : Set (E → ℤ)) (k : ℕ) :
    YangMills.minMaxValue (YangMills.noMatterBasis V) μ (functionHamiltonian Λ plaq g T)
        ((Finsupp.supported ℂ ℂ S).map (fourier V E).toLinearMap) k =
      minMaxValue (hamiltonianKS Λ plaq g) S k := by
  rw [minMaxValue_eq_minMaxValueOn, hamiltonianKS_eq_electric]
  exact minMaxValueOn_functionEquiv _ μ continuous_charRep_toUnits charRep_toUnits_mem Λ plaq _
    (fun _ ↦ g ^ 2) hT _ k

/-- **The eigenvalues with static charges**: the min–max values on the states that a gauge
transformation multiplies by `∏_v g_v^{-q_v}` are those on the fluxes with divergence `q`. -/
theorem minMaxValue_staticCharge_eq (q : V → ℤ) (k : ℕ) :
    YangMills.minMaxValue (YangMills.noMatterBasis V) μ (functionHamiltonian Λ plaq g T)
        (sector (YangMills.system Λ (YangMills.noMatter V (charRep Circle.toUnits))).gauge
          (staticPhase Circle.toUnits q)) k =
      minMaxValue (hamiltonianKS Λ plaq g) (fluxSector Λ q) k := by
  rw [← minMaxValue_fourier Λ plaq g hT μ]
  congr 1
  exact (map_supported_divergence zpow_toUnits_eq_one Λ q).symm

/-- **The eigenvalues of compact QED on the physical states are those of the divergence-free
fluxes.** -/
theorem minMaxValue_physical_eq (k : ℕ) :
    YangMills.minMaxValue (YangMills.noMatterBasis V) μ (functionHamiltonian Λ plaq g T)
        (YangMills.system Λ (YangMills.noMatter V (charRep Circle.toUnits))).physical k =
      minMaxValue (hamiltonianKS Λ plaq g) (fluxSector Λ 0) k := by
  rw [← minMaxValue_fourier Λ plaq g hT μ]
  congr 1
  exact (map_supported_divergence_zero zpow_toUnits_eq_one Λ).symm

/-- **The self-adjoint Hamiltonians of compact QED in the two pictures are unitarily equivalent**,
at every coupling `g ≠ 0` and with every configuration `q` of static charges: a unitary map from the
Hilbert space of the fluxes with divergence `q` onto the closure in `L²(U(1)^E)` of the states with
the static charges `q` extends the Fourier series and carries
`LGT.StrongCoupling.sectorOperator` into the closed Yang–Mills Hamiltonian. -/
theorem exists_unitary_hamiltonianKS [μ.IsOpenPosMeasure] (hg : g ≠ 0) (q : V → ℤ) :
    ∃ (hL : ∀ x ∈ (Finsupp.supported ℂ ℂ (fluxSector Λ q)).map (fourier V E).toLinearMap,
        functionHamiltonian Λ plaq g T x ∈
          (Finsupp.supported ℂ ℂ (fluxSector Λ q)).map (fourier V E).toLinearMap)
      (W : L2Closure (fluxBasis ℤ E) (Finsupp.supported ℂ ℂ (fluxSector Λ q)) ≃ₗᵢ[ℂ]
        YangMills.StateSpace (YangMills.noMatterBasis V) μ continuous_charRep_toUnits
          ((Finsupp.supported ℂ ℂ (fluxSector Λ q)).map (fourier V E).toLinearMap)),
      (∀ x : Finsupp.supported ℂ ℂ (fluxSector Λ q), W (toL2Closure (fluxBasis ℤ E) _ x) =
        YangMills.toStateSpace (YangMills.noMatterBasis V) μ continuous_charRep_toUnits _
          ⟨fourier V E x, Submodule.mem_map_of_mem x.property⟩) ∧
      ∀ u v, (W u, W v) ∈ (YangMills.closedOperator (YangMills.noMatterBasis V) μ
          continuous_charRep_toUnits (functionHamiltonian Λ plaq g T) hL).graph ↔
        (u, v) ∈ (sectorOperator (preservesFluxes_fluxSector (Λ := Λ) (plaq := plaq) (g := g)
          q)).graph := by
  have hS : ∀ p, ∀ l ∈ fluxSector Λ q,
      l + (plaq p).2.flow ∈ fluxSector Λ q ∧ l - (plaq p).2.flow ∈ fluxSector Λ q := by
    intro p l hl
    have h1 : ∀ v, Λ.divergence l v = q v := fun v ↦ congrFun hl v
    constructor <;> refine funext fun v ↦ ?_
    · rw [Lattice.divergence_add, (plaq p).2.divergence_flow_loop, add_zero, h1]
    · rw [Lattice.divergence_sub, (plaq p).2.divergence_flow_loop, sub_zero, h1]
  obtain ⟨hL, hL', W, hW, h⟩ := exists_unitary_functionEquiv zpow_toUnits_eq_one μ
    continuous_charRep_toUnits charRep_toUnits_mem Λ plaq
    (fun _ : P ↦ ((-((g ^ 2)⁻¹ / 2) : ℝ) : ℂ)) (fun _ ↦ g ^ 2) hT (fun _ ↦ by positivity) hS
  refine ⟨hL', W, hW, fun u v ↦ (h u v).trans ?_⟩
  unfold sectorOperator
  simp only [hamiltonianKS_eq_electric]

end StrongCoupling

end LGT

end
