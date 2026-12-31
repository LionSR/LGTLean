/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.CompactGroupFermion.Hypercubic
import LGTLean.Models.SU2Lattice.TruncatedMatrix
import LGTLean.Realization.SU2Haar
import LGTLean.Reduction.TruncatedLinkSystem
import LGTLean.Models.SU2Lattice.FluxTruncation

/-!
# Protection of the Gauss law of `SU(2)` with fermions and truncated links

The Hamiltonian of `SU(2)` lattice gauge theory with a colour doublet of fermions at every vertex,
on any finite lattice and with the spins `j ≤ N/2` on the links,
```
H₀ = Σ_e f(2 j_e) + Σ_v m_v n_v + Σ_p β_p Tr U_p + Σ_e (t_e ψ†_x U_e ψ_y + h.c.),
```
acts on the matrices over the configurations of the states `|j m n⟩` of the links and of the
occupations of the vertices (`LGT.SU2Lattice.truncatedSystem`). For the Kogut–Susskind Hamiltonian
`f(2 j) = (g²/2) j (j + 1)`. The truncated link variable is a contraction as a `2 × 2` matrix of
operators, for every `N`, and the gauge group acts unitarily and continuously. So the protection of
the Gauss law of a compact group applies: with arbitrary self-adjoint terms `W_j` that break the
gauge invariance, the penalty `λ Σ_v (1 - P_v)` and the linear protection `λ Σ_v c_v (1 - P_v)`
with the projections `P_v = ∫ Θ_{g at v} dg` onto the singlets at `v`. The three generators of
`SU(2)` at a vertex do not commute, and the projection `1 - P_v` replaces them; the Casimir
operator at `v` is not used.

On the hypercubic torus the strength at a vertex is
```
J(κ) = 2 d e^{2 κ} (ε + 4 t) + e^κ μ + 8 d (d - 1) e^{4 κ} |λ_B| + b e^{r κ} δ,
```
with `ε = g² N (N + 2) / 8` for the Kogut–Susskind Hamiltonian; the spin cutoff `N` enters only
through this electric energy of a link. On the gauge-invariant space the effective Hamiltonian is
```
H₀ + P W P - λ⁻¹ Σ_{j, k : T_j ∩ T_k ≠ ∅} P W_j R W_k P
```
with an error of the third order per vertex, uniformly in the volume, where `P` is the projection
onto this space and `R` the inverse of the number `Σ_v (1 - P_v)` of violated Gauss laws on its
complement.

The gauge group is any compact group with a continuous homomorphism `D` to `SU(2)`, such as `SU(2)`
itself.

**Scope restriction (spin cutoff):** the operators act on the states with `j_e ≤ N/2`. See
`docs/paper-gaps/truncated_u1_protection.tex`.

Source of the Hamiltonian: arXiv:1503.02312v2, `eq:KS_Ham`, line 699; of the truncation,
arXiv:1409.3085v2, `LGT.tex`, lines 569–573; of the penalty, for commuting generators,
arXiv:2007.00668, lines 148–280.

## Main definitions

* `LGT.SU2Lattice.truncatedLink` — the link with the spins `j ≤ N/2`.
* `LGT.SU2Lattice.truncatedSystem` — the gauge system with fermions.
* `LGT.SU2Lattice.truncatedModel` — the Hamiltonian on the hypercubic torus.
* `LGT.SU2Lattice.truncatedNet` — the net of local algebras over the vertices.

## Main results

* `LGT.SU2Lattice.isUnitaryLink_truncatedLink`.
* `LGT.SU2Lattice.isUnitaryFermionSystem_truncatedSystem`,
  `LGT.SU2Lattice.isContinuousAction_truncatedSystem`.
* `LGT.SU2Lattice.truncated_penalty_hypercubic`,
  `LGT.SU2Lattice.exists_truncated_effective_hypercubic`,
  `LGT.SU2Lattice.exists_truncated_linear_protection_hypercubic`.
-/

open ManyBody Matrix Finset MeasureTheory
open scoped Matrix.Norms.L2Operator NNReal

noncomputable section

namespace LGT

namespace SU2Lattice

open SU2Irreps Untruncated

variable {G : Type*} [Group G] {D : G →* Matrix (Fin 2) (Fin 2) ℂ} (hD : ∀ g, (D g).det = 1)

private theorem preserves_of_level {T : Module.End ℂ (RepBasis.Space fun k : ℕ ↦
    Fin (k + 1))} {N : ℕ} (h : ∀ k r, r.1 ≠ k.1 → linkBasis.repr (T (linkBasis k)) r = 0) :
    PreservesRange linkBasis (TruncatedLabel.toLabel (N := N)) T := fun k r hkr ↦ by
  have h1 : r.1 = k.1 := by
    by_contra h2
    exact hkr (h k r h2)
  rw [Set.mem_range, Set.mem_range, TruncatedLabel.exists_toLabel_eq_iff,
    TruncatedLabel.exists_toLabel_eq_iff, h1]

private theorem repr_left_of_ne (g : G) (k r : Σ K : ℕ, Fin (K + 1) × Fin (K + 1))
    (h : r.1 ≠ k.1) : linkBasis.repr (((normCoupling D hD).gaugeLink.left g : Module.End ℂ
      (RepBasis.Space fun k : ℕ ↦ Fin (k + 1))) (linkBasis k)) r = 0 := by
  have h1 := repr_leftRight_linkBasis_of_ne D (normCoupling D hD) g 1 h
  rwa [GaugeLink.leftRight_apply, map_one, mul_one] at h1

private theorem repr_right_of_ne (g : G) (k r : Σ K : ℕ, Fin (K + 1) × Fin (K + 1))
    (h : r.1 ≠ k.1) : linkBasis.repr (((normCoupling D hD).gaugeLink.right g : Module.End ℂ
      (RepBasis.Space fun k : ℕ ↦ Fin (k + 1))) (linkBasis k)) r = 0 := by
  have h1 := repr_leftRight_linkBasis_of_ne D (normCoupling D hD) 1 g h
  rwa [GaugeLink.leftRight_apply, map_one, one_mul] at h1

/-- **The link of `SU(2)` with the spins `j ≤ N/2`**, on the functions of the states `|j m n⟩`:
the truncation of the link with all spins. Source: arXiv:1409.3085v2, lines 569–573. -/
def truncatedLink (N : ℕ) : GaugeLink D (Module.End ℂ (TruncatedLabel N →₀ ℂ)) :=
  (normCoupling D hD).gaugeLink.compress linkBasis TruncatedLabel.toLabel_injective
    (fun g ↦ preserves_of_level (repr_left_of_ne hD g))
    fun g ↦ preserves_of_level (repr_right_of_ne hD g)

/-- **The left translations of the link are unitary** in the basis `|j m n⟩`, for a unitary doublet
`D`. -/
theorem isAdjoint_gaugeLink_left (hU : ∀ g, (D g)ᴴ * D g = 1) (g : G) :
    IsAdjoint linkBasis
      ((normCoupling D hD).gaugeLink.left g :
        Module.End ℂ (RepBasis.Space fun k : ℕ ↦ Fin (k + 1)))
      ((normCoupling D hD).gaugeLink.left g⁻¹ :
        (Module.End ℂ (RepBasis.Space fun k : ℕ ↦ Fin (k + 1)))ˣ) := fun Ψ Φ ↦ by
  have h1 : RepBasis.leftHom (irrep D) g (RepBasis.leftHom (irrep D) g⁻¹ Φ) = Φ := by
    rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
  have h2 := linkInnerHom_leftHom hU g Ψ (RepBasis.leftHom (irrep D) g⁻¹ Φ)
  rw [h1, linkInnerHom_eq_basisInner, linkInnerHom_eq_basisInner] at h2
  exact h2

/-- **The right translations of the link are unitary** in the basis `|j m n⟩`, for a unitary doublet
`D`. -/
theorem isAdjoint_gaugeLink_right (hU : ∀ g, (D g)ᴴ * D g = 1) (g : G) :
    IsAdjoint linkBasis
      ((normCoupling D hD).gaugeLink.right g :
        Module.End ℂ (RepBasis.Space fun k : ℕ ↦ Fin (k + 1)))
      ((normCoupling D hD).gaugeLink.right g⁻¹ :
        (Module.End ℂ (RepBasis.Space fun k : ℕ ↦ Fin (k + 1)))ˣ) := fun Ψ Φ ↦ by
  have h1 : RepBasis.rightHom (irrep D) g (RepBasis.rightHom (irrep D) g⁻¹ Φ) = Φ := by
    rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
  have h2 := linkInnerHom_rightHom hU g Ψ (RepBasis.rightHom (irrep D) g⁻¹ Φ)
  rw [h1, linkInnerHom_eq_basisInner, linkInnerHom_eq_basisInner] at h2
  exact h2

/-- **The truncated link has unitary translations and a contractive link variable**, for every
cutoff. -/
theorem isUnitaryLink_truncatedLink (hU : ∀ g, D g ∈ unitaryGroup (Fin 2) ℂ) (N : ℕ) :
    (truncatedLink hD N).IsUnitaryLink :=
  GaugeLink.isUnitaryLink_compress (ℓ := (normCoupling D hD).gaugeLink) _ _ _
    (isAdjoint_gaugeLink_left hD fun g ↦ mem_unitaryGroup_iff'.mp (hU g))
    (isAdjoint_gaugeLink_right hD fun g ↦ mem_unitaryGroup_iff'.mp (hU g))
    (isAdjoint_U D hD) (normCoupling_isInvertible hD).2

section Continuous

variable [TopologicalSpace G] (hDc : Continuous D)
include hDc

private theorem continuous_irrep (k : ℕ) : Continuous (irrep D k) := by
  refine continuous_matrix fun a b ↦ ?_
  have ha : ((monoNorm k a : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (monoNorm_pos k a).ne'
  have hb : ((monoNorm k b : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (monoNorm_pos k b).ne'
  have h : (fun g ↦ irrep D k g a b) = fun g ↦
      ((monoNorm k b : ℝ) : ℂ) / ((monoNorm k a : ℝ) : ℂ) * wigner k (D g) a b := funext fun g ↦ by
    have h1 := wignerIrrep_apply D k g a b
    change wigner k (D g) a b = _ at h1
    rw [h1]
    field_simp
  rw [h]
  exact continuous_const.mul ((continuous_wigner_apply k a b).comp hDc)

theorem continuous_truncatedLink_left [ContinuousInv G] (N : ℕ) (x y : TruncatedLabel N) :
    Continuous fun g ↦ ((truncatedLink hD N).left g : Module.End ℂ (TruncatedLabel N →₀ ℂ))
      (Finsupp.single y 1) x := by
  simp only [truncatedLink, GaugeLink.compress_left, basisCompression_single_apply]
  change Continuous fun g ↦ linkBasis.repr (RepBasis.leftHom (irrep D) g (linkBasis y.toLabel))
    ⟨x.toLabel.1, x.toLabel.2⟩
  simp only [linkBasis_repr_apply, RepBasis.leftHom_apply, toOrthonormal_apply]
  exact continuous_const.mul ((((continuous_irrep hDc _).comp continuous_inv).matrix_transpose.mul
    continuous_const).matrix_elem _ _)

theorem continuous_truncatedLink_right (N : ℕ) (x y : TruncatedLabel N) :
    Continuous fun g ↦ ((truncatedLink hD N).right g : Module.End ℂ (TruncatedLabel N →₀ ℂ))
      (Finsupp.single y 1) x := by
  simp only [truncatedLink, GaugeLink.compress_right, basisCompression_single_apply]
  change Continuous fun g ↦ linkBasis.repr (RepBasis.rightHom (irrep D) g (linkBasis y.toLabel))
    ⟨x.toLabel.1, x.toLabel.2⟩
  simp only [linkBasis_repr_apply, RepBasis.rightHom_apply, toOrthonormal_apply]
  exact continuous_const.mul ((continuous_const.mul
    (continuous_irrep hDc _).matrix_transpose).matrix_elem _ _)

end Continuous

/-- A function of the spin on a link is gauge invariant. -/
theorem diagEnd_mem_truncatedLink_invariants (N : ℕ) (f : ℕ → ℝ) :
    diagEnd (fun k : TruncatedLabel N ↦ (f k.1 : ℂ)) ∈ (truncatedLink hD N).invariants := by
  have key : ∀ T : Module.End ℂ (TruncatedLabel N →₀ ℂ),
      (∀ x y : TruncatedLabel N, x.toLabel.1 ≠ y.toLabel.1 → T (Finsupp.single y 1) x = 0) →
      Commute T (diagEnd fun k : TruncatedLabel N ↦ (f k.1 : ℂ)) := fun T hT ↦ by
    refine Finsupp.lhom_ext' fun y ↦ LinearMap.ext_ring (Finsupp.ext fun x ↦ ?_)
    change T (diagEnd _ (Finsupp.single y 1)) x = diagEnd _ (T (Finsupp.single y 1)) x
    rw [diagEnd_single, diagEnd_apply, mul_one, ← Finsupp.smul_single_one, map_smul,
      Finsupp.smul_apply, smul_eq_mul]
    by_cases h : x.toLabel.1 = y.toLabel.1
    · rw [show (x.1 : ℕ) = y.1 from h]
    · rw [hT x y h, mul_zero, mul_zero]
  refine (GaugeLink.mem_invariants_iff _).mpr ⟨fun g ↦ key _ fun x y h ↦ ?_,
    fun g ↦ key _ fun x y h ↦ ?_⟩
  · rw [truncatedLink, GaugeLink.compress_left, basisCompression_single_apply]
    exact repr_left_of_ne hD g _ _ h
  · rw [truncatedLink, GaugeLink.compress_right, basisCompression_single_apply]
    exact repr_right_of_ne hD g _ _ h

/-! ### The gauge system with fermions -/

section System

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] (Λ : Lattice V E)

/-- **`SU(2)` with a doublet of fermions at every vertex and the spins `j ≤ N/2` on the links**, on
the matrices of the configurations. -/
def truncatedSystem (N : ℕ) :
    GaugeSystem Λ D (fun _ ↦ Module.End ℂ (TruncatedLabel N →₀ ℂ))
      (fun _ ↦ Module.End ℂ (Finset (Fin 2) →₀ ℂ))
      (Matrix ((E → TruncatedLabel N) × (V → Finset (Fin 2)))
        ((E → TruncatedLabel N) × (V → Finset (Fin 2))) ℂ) :=
  configurationSystem Λ (fun _ ↦ truncatedLink hD N) fun _ ↦ FermionFock.basisMatter D 1

/-- The parity of the fermions of a vertex. -/
abbrev parity : Module.End ℂ (Finset (Fin 2) →₀ ℂ) :=
  diagEnd fun s : Finset (Fin 2) ↦ (-1 : ℂ) ^ s.card

/-- **The truncated theory satisfies the hypotheses of the protection of the Gauss law.** -/
theorem isUnitaryFermionSystem_truncatedSystem (hU : ∀ g, D g ∈ unitaryGroup (Fin 2) ℂ) (N : ℕ) :
    (truncatedSystem hD Λ N).IsUnitaryFermionSystem fun _ ↦ parity :=
  isUnitaryFermionSystem_configurationSystem (fun _ ↦ isUnitaryLink_truncatedLink hD hU N)
    fun _ ↦ FermionFock.isFermionSite_basisMatter hU fun g ↦ by simp

/-- **The gauge group acts continuously on the truncated theory.** -/
theorem isContinuousAction_truncatedSystem [TopologicalSpace G] [ContinuousInv G]
    (hDc : Continuous D) (N : ℕ) : (truncatedSystem hD Λ N).IsContinuousAction :=
  isContinuousAction_configurationSystem (fun _ ↦ continuous_truncatedLink_left hD hDc N)
    (fun _ ↦ continuous_truncatedLink_right hD hDc N)
    fun _ s t ↦ FermionFock.continuous_charge_basisMatter hDc continuous_const s t

theorem isSelfAdjoint_truncatedElectric (N : ℕ) (f : ℕ → ℝ) (e : E) :
    IsSelfAdjoint ((truncatedSystem hD Λ N).linkEmb e
      (diagEnd fun k : TruncatedLabel N ↦ (f k.1 : ℂ))) := by
  rw [truncatedSystem, configurationSystem_linkEmb_diagEnd, IsSelfAdjoint, star_eq_conjTranspose,
    diagonal_conjTranspose]
  congr 1
  funext q
  simp

/-- The norm of a function of the spin of a link is at most its largest value for `j ≤ N/2`. -/
theorem norm_truncatedElectric_le (N : ℕ) {f : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ k ≤ N, |f k| ≤ C) (e : E) :
    ‖(truncatedSystem hD Λ N).linkEmb e (diagEnd fun k : TruncatedLabel N ↦ (f k.1 : ℂ))‖ ≤ C := by
  rw [truncatedSystem, configurationSystem_linkEmb_diagEnd, l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg hC).mpr fun q ↦ ?_
  rw [Complex.norm_real]
  exact hf _ (Nat.lt_succ_iff.mp (q.1 e).1.isLt)

theorem isSelfAdjoint_truncatedMass (N : ℕ) (m : ℝ) (v : V) :
    IsSelfAdjoint ((truncatedSystem hD Λ N).matterEmb v
      ((m : ℂ) • diagEnd fun s : Finset (Fin 2) ↦ (s.card : ℂ))) := by
  rw [map_smul, truncatedSystem, configurationSystem_matterEmb_diagEnd, IsSelfAdjoint,
    star_eq_conjTranspose, conjTranspose_smul, diagonal_conjTranspose, Complex.star_def,
    Complex.conj_ofReal]
  congr 2
  funext q
  simp

/-- The mass term of a doublet has norm at most `2 |m|`. -/
theorem norm_truncatedMass_le (N : ℕ) (m : ℝ) (v : V) :
    ‖(truncatedSystem hD Λ N).matterEmb v
      ((m : ℂ) • diagEnd fun s : Finset (Fin 2) ↦ (s.card : ℂ))‖ ≤ 2 * |m| := by
  rw [map_smul, norm_smul, Complex.norm_real, truncatedSystem,
    configurationSystem_matterEmb_diagEnd, l2_opNorm_diagonal, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg m)
  refine (pi_norm_le_iff_of_nonneg zero_le_two).mpr fun q ↦ ?_
  rw [Complex.norm_natCast]
  exact_mod_cast (card_le_univ (q.2 v)).trans_eq (Fintype.card_fin 2)

end System

/-! ### The hypercubic torus -/

section Hypercubic

open GaugeSystem PeriodicAverage FiniteGroupFermion

/- The equality of the vertices is decided by their linear order, as in the general statement. -/
attribute [local instance high] LinearOrder.toDecidableEq

variable {L d : ℕ} [NeZero L] [LinearOrder (Fin d → ZMod L)] (N : ℕ) (g2 : ℝ≥0)
  (m : (Fin d → ZMod L) → ℝ) (lamB : ℂ) (t : (Fin d → ZMod L) × Fin d → ℂ)

/-- The equality of the configurations is decided on the links and on the vertices. -/
local instance : DecidableEq (((Fin d → ZMod L) × Fin d → TruncatedLabel N) ×
    ((Fin d → ZMod L) → Finset (Fin 2))) :=
  instDecidableEqProd

/-- **The Hamiltonian of `SU(2)` lattice gauge theory with a doublet of fermions on the hypercubic
torus**, with the spins `j ≤ N/2` on the links: the electric energy `(g²/2) j (j + 1)`, the mass
`m_v n_v`, the plaquettes `λ_B Tr U_p + h.c.` and the hops `t_e ψ†_x U_e ψ_y + h.c.` Source:
arXiv:1503.02312v2, `eq:KS_Ham`, line 699. -/
def truncatedModel : (truncatedSystem hD (hypercubicTorus L d) N).KogutSusskind
    (HypercubicPlaquetteIndex L d) (((Fin d → ZMod L) × Fin d) × Bool) :=
  KogutSusskind.linkHopping (truncatedSystem hD (hypercubicTorus L d) N)
    (fun _ ↦ diagEnd fun k : TruncatedLabel N ↦
      ((g2 / 2 * ((k.1 : ℕ) / 2 * ((k.1 : ℕ) / 2 + 1)) : ℝ) : ℂ))
    (fun _ ↦ diagEnd_mem_truncatedLink_invariants hD N
      fun k ↦ g2 / 2 * ((k : ℝ) / 2 * ((k : ℝ) / 2 + 1)))
    (fun v ↦ (m v : ℂ) • diagEnd fun s : Finset (Fin 2) ↦ (s.card : ℂ))
    (fun _ ↦ Subalgebra.smul_mem _ (FermionFock.number_mem_basisMatter_invariants D 1) _)
    hypercubicOrientedPlaquette (hypercubicCoupling lamB) t fun e ↦ star (t e)

variable (L d) in
omit [LinearOrder (Fin d → ZMod L)] in
/-- The electric energy of the spins `j ≤ N/2` is at most `g² N (N + 2) / 8`. -/
theorem norm_truncatedModel_electric_le [DecidableEq (Fin d → ZMod L)]
    (e : (Fin d → ZMod L) × Fin d) :
    ‖(truncatedSystem hD (hypercubicTorus L d) N).linkEmb e
      (diagEnd fun k : TruncatedLabel N ↦
        ((g2 / 2 * ((k.1 : ℕ) / 2 * ((k.1 : ℕ) / 2 + 1)) : ℝ) : ℂ))‖ ≤
      (g2 * (N * (N + 2)) / 8 : ℝ≥0) := by
  refine norm_truncatedElectric_le hD (hypercubicTorus L d) N
    (f := fun k ↦ g2 / 2 * ((k : ℝ) / 2 * ((k : ℝ) / 2 + 1))) (NNReal.coe_nonneg _)
    (fun k hk ↦ ?_) e
  have hk' : (k : ℝ) ≤ N := by exact_mod_cast hk
  rw [abs_of_nonneg (by positivity)]
  push_cast
  calc _ = (g2 : ℝ) * (k * (k + 2)) / 8 := by ring
    _ ≤ _ := by gcongr

omit [LinearOrder (Fin d → ZMod L)] in
/-- The mass terms of the model have norm at most `2 μ`, if `|m_v| ≤ μ`. -/
theorem norm_truncatedModel_mass_le [DecidableEq (Fin d → ZMod L)] {μ : ℝ≥0} (hμ : ∀ v, |m v| ≤ μ)
    (v : Fin d → ZMod L) :
    ‖(truncatedSystem hD (hypercubicTorus L d) N).matterEmb v
      ((m v : ℂ) • diagEnd fun s : Finset (Fin 2) ↦ (s.card : ℂ))‖ ≤ (2 * μ : ℝ≥0) := by
  refine (norm_truncatedMass_le hD (hypercubicTorus L d) N (m v) v).trans ?_
  rw [NNReal.coe_mul, NNReal.coe_ofNat]
  exact mul_le_mul_of_nonneg_left (hμ v) zero_le_two

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G] (ν : Measure G) [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant]
  (hDc : Continuous D) (hU : ∀ g, D g ∈ unitaryGroup (Fin 2) ℂ)

set_option quotPrecheck false in
/-- The projection `P_v` onto the states that are invariant under the gauge transformations at
`v`. -/
local notation "𝖯" => (truncatedSystem hD (hypercubicTorus L d) N).haarGaussProjector ν

/-- **The net over the vertices** of truncated `SU(2)` with fermions, generated by the links, the
matter and the Gauss laws `1 - P_v`. -/
abbrev truncatedNet : LocalNet ℂ (Fin d → ZMod L)
    (Matrix (((Fin d → ZMod L) × Fin d → TruncatedLabel N) × ((Fin d → ZMod L) → Finset (Fin 2)))
      (((Fin d → ZMod L) × Fin d → TruncatedLabel N) × ((Fin d → ZMod L) → Finset (Fin 2))) ℂ) :=
  (isUnitaryFermionSystem_truncatedSystem hD (hypercubicTorus L d) hU N).net ν
    (isContinuousAction_truncatedSystem hD (hypercubicTorus L d) hDc N)

variable {J : Type*} [Fintype J] {T : J → Finset (Fin d → ZMod L)}
  {W : J → Matrix (((Fin d → ZMod L) × Fin d → TruncatedLabel N) ×
    ((Fin d → ZMod L) → Finset (Fin 2))) (((Fin d → ZMod L) × Fin d → TruncatedLabel N) ×
    ((Fin d → ZMod L) → Finset (Fin 2))) ℂ}
  (hW : ∀ j, IsSelfAdjoint (W j)) {b r : ℕ} {μ t₀ δ : ℝ≥0}
  (hb : ∀ x, #{j | x ∈ T j} ≤ b) (hr : ∀ j, #(T j) ≤ r)
  (hμ : ∀ v, |m v| ≤ μ) (ht : ∀ e, ‖t e‖ ≤ t₀) (hδ : ∀ j, ‖W j‖ ≤ δ)
  (hT : ∀ j, (T j).Nonempty)

include hU hDc hW hb hr hμ ht hδ hT

/-- **The penalty `λ Σ_v (1 - P_v)` for truncated `SU(2)` with fermions on the hypercubic torus**:
the number of violated Gauss laws changes by at most `2 L^d J(0) / λ` at all times, with
`J(0) = 2 d (g² N (N + 2) / 8 + 4 t) + 2 μ + 8 d (d - 1) |λ_B| + b δ`. -/
theorem truncated_penalty_hypercubic {lam : ℝ} (hl : 0 < lam) (x : ℝ) :
    ‖flow (lam • ∑ v, (1 - 𝖯 v) +
        ((truncatedModel hD N g2 m lamB t).fermionicHamiltonian (fun _ ↦ parity) + ∑ j, W j)) x
        (∑ v, (1 - 𝖯 v)) - ∑ v, (1 - 𝖯 v)‖ ≤
      (L : ℝ) ^ d * (2 * couplingStrength (2 * d) (4 * (d * d - d)) 4 b r 2
        (g2 * (N * (N + 2)) / 8) (2 * μ) ‖lamB‖₊ t₀ δ 0 / lam) := by
  have h := (isUnitaryFermionSystem_truncatedSystem hD (hypercubicTorus L d) hU
    N).penalty_hypercubic (μ := 2 * μ) ν
    (isContinuousAction_truncatedSystem hD (hypercubicTorus L d) hDc N)
    (helec := fun _ ↦ diagEnd_mem_truncatedLink_invariants hD N
      fun k ↦ g2 / 2 * ((k : ℝ) / 2 * ((k : ℝ) / 2 + 1)))
    (hmass := fun _ ↦ Subalgebra.smul_mem _ (FermionFock.number_mem_basisMatter_invariants D 1) _)
    (isSelfAdjoint_truncatedElectric hD (hypercubicTorus L d) N
      fun k ↦ g2 / 2 * ((k : ℝ) / 2 * ((k : ℝ) / 2 + 1)))
    (fun v ↦ isSelfAdjoint_truncatedMass hD (hypercubicTorus L d) N (m v) v) hW lamB hb hr
    (norm_truncatedModel_electric_le hD L d N g2) (norm_truncatedModel_mass_le hD N m hμ) ht hδ hT
    hl x
  simp only [Fintype.card_fin, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_add, NNReal.coe_natCast,
    NNReal.coe_ofNat] at h
  exact h

variable (hWT : ∀ j, W j ∈ (truncatedNet hD N ν hDc hU).region (T j))
include hWT

/-- **The effective Hamiltonian of truncated `SU(2)` with fermions on the gauge-invariant space of
the hypercubic torus, to second order.** With `J₀` the strength `J(κ₀)` and
`λ₁ = 60 π e^{-κ'} J₀ / (κ₀ - κ')`, for `n ≥ 1` and `λ ≥ n λ₁` there is a unitary `Y` that turns
`λ Σ_v (1 - P_v) + H₀ + Σ_j W_j` on the gauge-invariant space into
`H₀ + P W P - λ⁻¹ Σ_{j, k} P W_j R W_k P`, with the sum over the pairs of terms whose supports meet,
up to `L^d (2^{-n} · 2 J₀ + (5 / 8) n (λ₁ / λ)² J₀)`. -/
theorem exists_truncated_effective_hypercubic {κ₀ κ' lam J₀ : ℝ} {n : ℕ}
    (hJ₀ : J₀ = couplingStrength (2 * d) (4 * (d * d - d)) 4 b r 2 (g2 * (N * (N + 2)) / 8) (2 * μ)
      ‖lamB‖₊ t₀ δ κ₀)
    (hl : 0 < lam) (hκ' : 0 ≤ κ') (hκ : κ' < κ₀) (hn : 0 < n)
    (hlam : n * energyScale J₀ κ₀ κ' ≤ lam) :
    ∃ Y ∈ unitary (Matrix (((Fin d → ZMod L) × Fin d → TruncatedLabel N) ×
        ((Fin d → ZMod L) → Finset (Fin 2))) (((Fin d → ZMod L) × Fin d → TruncatedLabel N) ×
        ((Fin d → ZMod L) → Finset (Fin 2))) ℂ),
      ∀ P R, IsReducedResolvent P (∑ v, (1 - 𝖯 v)) 0 R →
      ‖Y * (lam • ∑ v, (1 - 𝖯 v) +
          ((truncatedModel hD N g2 m lamB t).fermionicHamiltonian (fun _ ↦ parity) + ∑ j, W j)) *
            star Y * P -
          ((truncatedModel hD N g2 m lamB t).fermionicHamiltonian (fun _ ↦ parity) * P +
            P * (∑ j, W j) * P -
            lam⁻¹ • ∑ p : J × J with ¬Disjoint (T p.1) (T p.2), P * W p.1 * R * W p.2 * P)‖ ≤
        (L : ℝ) ^ d * ((1 / 2) ^ n * (2 * J₀) +
          5 / 8 * n * (energyScale J₀ κ₀ κ' / lam) ^ 2 * J₀) := by
  subst hJ₀
  have h2 : (Fintype.card (Fin d → ZMod L) : ℝ) = (L : ℝ) ^ d := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    push_cast
    rfl
  have hS := isUnitaryFermionSystem_truncatedSystem hD (hypercubicTorus L d) hU N
  have h := hS.exists_isEffectiveHamiltonian_penalty_hypercubic (μ := 2 * μ) (κ₀ := κ₀) (κ' := κ')
    (lam := lam) (m := n) ν
    (isContinuousAction_truncatedSystem hD (hypercubicTorus L d) hDc N)
    (helec := fun _ ↦ diagEnd_mem_truncatedLink_invariants hD N
      fun k ↦ g2 / 2 * ((k : ℝ) / 2 * ((k : ℝ) / 2 + 1)))
    (hmass := fun _ ↦ Subalgebra.smul_mem _ (FermionFock.number_mem_basisMatter_invariants D 1) _)
    (isSelfAdjoint_truncatedElectric hD (hypercubicTorus L d) N
      fun k ↦ g2 / 2 * ((k : ℝ) / 2 * ((k : ℝ) / 2 + 1)))
    (fun v ↦ isSelfAdjoint_truncatedMass hD (hypercubicTorus L d) N (m v) v) hW lamB hb hr
    (norm_truncatedModel_electric_le hD L d N g2) (norm_truncatedModel_mass_le hD N m hμ) ht hδ
    (fun v ↦ by
      change diagEnd _ * _ = _ * diagEnd _
      rw [mul_smul_comm, smul_mul_assoc, diagEnd_mul, diagEnd_mul]
      simp only [mul_comm]) hWT hT hl hκ' hκ hn
  simp only [Fintype.card_fin, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_add, NNReal.coe_natCast,
    NNReal.coe_ofNat] at h
  obtain ⟨Y, D', V', K₂, H⟩ := h hlam
  refine ⟨Y, H.mem_unitary, fun P R hP ↦ ?_⟩
  rw [← h2]
  exact hS.norm_conj_mul_proj_sub_le ν _ hWT H hP

omit hT in
/-- **The linear protection of the Gauss law of truncated `SU(2)` with fermions on the hypercubic
torus**: for every `R ≥ 1` there are integers `1 ≤ c_v ≤ 2^{(2 R - 1)^d - 1}` such that, for
`ln 2 / 2 ≤ κ' < κ₀` and `λ ≥ κ' (R + 1) λ₁ / ln 2`, under `λ Σ_v c_v (1 - P_v) + H₀ + Σ_j W_j`
`‖τ_x(P_v) - P_v‖ ≤ 2 ((λ₁ / λ) e^{κ₀ - κ'} + 10 |x| J(κ₀) e^{-κ' (R + 1)})`
at every vertex and for all times. The constants do not depend on `L`. -/
theorem exists_truncated_linear_protection_hypercubic [Fact (1 < L)]
    (hΓT : ∀ j, IsConnectedIn (hypercubicNeighbours L d) (T j)) {R : ℕ} (hR : 1 ≤ R) :
    ∃ a : (Fin d → ZMod L) → ℤ, (∀ v, 1 ≤ a v ∧ a v ≤ 2 ^ ((2 * R - 1) ^ d - 1)) ∧
      ∀ {κ₀ κ' lam J₀ : ℝ}, J₀ = couplingStrength (2 * d) (4 * (d * d - d)) 4 b r 2
          (g2 * (N * (N + 2)) / 8) (2 * μ) ‖lamB‖₊ t₀ δ κ₀ →
        0 < lam → Real.log 2 ≤ 2 * κ' → κ' < κ₀ →
        κ' * (R + 1) / Real.log 2 * energyScale J₀ κ₀ κ' ≤ lam →
        ∀ (v : Fin d → ZMod L) (x : ℝ),
        ‖flow (lam • ∑ u, (a u : ℝ) • (1 - 𝖯 u) +
            ((truncatedModel hD N g2 m lamB t).fermionicHamiltonian (fun _ ↦ parity) +
              ∑ j, W j)) x (𝖯 v) - 𝖯 v‖ ≤
          2 * (energyScale J₀ κ₀ κ' / lam * Real.exp (κ₀ - κ') +
            10 * |x| * J₀ * Real.exp (-(κ' * (R + 1)))) := by
  have h := (isUnitaryFermionSystem_truncatedSystem hD (hypercubicTorus L d) hU
    N).exists_linear_protection_hypercubic (μ := 2 * μ) ν
    (isContinuousAction_truncatedSystem hD (hypercubicTorus L d) hDc N)
    (helec := fun _ ↦ diagEnd_mem_truncatedLink_invariants hD N
      fun k ↦ g2 / 2 * ((k : ℝ) / 2 * ((k : ℝ) / 2 + 1)))
    (hmass := fun _ ↦ Subalgebra.smul_mem _ (FermionFock.number_mem_basisMatter_invariants D 1) _)
    (isSelfAdjoint_truncatedElectric hD (hypercubicTorus L d) N
      fun k ↦ g2 / 2 * ((k : ℝ) / 2 * ((k : ℝ) / 2 + 1)))
    (fun v ↦ isSelfAdjoint_truncatedMass hD (hypercubicTorus L d) N (m v) v) hW lamB hb hr
    (norm_truncatedModel_electric_le hD L d N g2) (norm_truncatedModel_mass_le hD N m hμ) ht hδ
    (fun v ↦ by
      change diagEnd _ * _ = _ * diagEnd _
      rw [mul_smul_comm, smul_mul_assoc, diagEnd_mul, diagEnd_mul]
      simp only [mul_comm]) hWT hΓT hR
  simp only [Fintype.card_fin, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_add, NNReal.coe_natCast,
    NNReal.coe_ofNat] at h
  obtain ⟨a, ha, h⟩ := h
  refine ⟨a, ha, fun {κ₀ κ' lam J₀} hJ₀ ↦ ?_⟩
  subst hJ₀
  exact h

end Hypercubic

end SU2Lattice

end LGT
