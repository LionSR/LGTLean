/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.Girth
import LGTLean.Models.SU2Lattice.FluxTubeNonzero
import LGTLean.Realization.RepresentationBasisSupport
import LGTLean.Realization.SU2Schur

/-!
# The gap of pure `SU(2)` lattice gauge theory in the strong-coupling limit

The strong-coupling Hamiltonian of the pure `SU(2)` gauge theory is the electric energy
`H_E = (g²/2) Σ_e j_e (j_e + 1)`. On the untruncated link space with all spins, for `g² > 0` and on
any finite lattice, this file proves:

* the state without flux is the unique state without energy
  (`LGT.SU2Lattice.Untruncated.pure_electric_eq_zero_iff`);
* every other energy of a gauge-invariant state is at least `(g²/2)(3/4)` times the length of a
  shortest cycle of the lattice, and the Wilson loop of a shortest cycle on the vacuum attains it
  (`LGT.SU2Lattice.Untruncated.isLeast_strongCoupling_gap_girth`);
* hence on the square torus and on the hypercubic torus with `L ≥ 4`, and on the open hypercubic
  lattice, in every dimension `d ≥ 2`, **the gap is `4 · (g²/2) · (3/4) = (3/2) g²`**, the energy of
  the plaquette `Tr U_p |Ω⟩` (`LGT.SU2Lattice.Untruncated.isLeast_strongCoupling_gap_squareTorus`,
  `LGT.SU2Lattice.Untruncated.isLeast_strongCoupling_gap_hypercubicTorus`,
  `LGT.SU2Lattice.Untruncated.isLeast_strongCoupling_gap_hypercubicOpen`), uniformly in the volume.

The gauge group is any group `G` mapped by `D` into `SL(2, ℂ)` with an image that contains `SU(2)`,
so that the representations of positive spin have no invariant vector
(`LGT.SU2Irreps.isTrivialLabel_irrep`); `G = SU(2)` is the case of the source. The lower bound
comes from the Gauss law alone: the excited links of a gauge-invariant state have no loose end.

**Scope restriction (finite lattice, electric Hamiltonian alone):** the source works on the infinite
lattice `ℤ^d`, and the gap is that of `H_E`, the limit `g² → ∞` at a fixed lattice spacing; it is
not a statement about the continuum limit. See
`docs/paper-gaps/zcr16_su2_strong_coupling_gap.tex`.

Source: Zohar, Cirac and Reznik, arXiv:1503.02312v2, lines 1075–1132; Kogut and Susskind,
Phys. Rev. D 11 (1975) 395.
-/

open Matrix ManyBody
open scoped TensorProduct

noncomputable section

namespace LGT

namespace SU2Irreps

variable {G : Type*} [Group G] {D : G →* Matrix (Fin 2) (Fin 2) ℂ}

/-- **The label `k = 0` is the trivial label of the representations of `SU(2)`**: when the image
of `D` contains `SU(2)`, the representations of positive spin have no invariant vector or
covector, by Schur's lemma between spin `k/2` and spin zero. -/
theorem isTrivialLabel_irrep
    (hSU : ∀ M ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ, ∃ g, D g = M) :
    IsTrivialLabel (irrep D) 0 where
  trivial g := by rw [irrep_apply, rep_zero]
  invariants J hJ := by
    refine (Submodule.eq_bot_iff _).mpr fun w hw ↦ ?_
    have hA : (Matrix.of fun (a : Fin (J + 1)) (_ : Fin (0 + 1)) ↦
        ((monoNorm J a : ℝ) : ℂ) * w a) = 0 := by
      refine eq_zero_of_forall_wigner_mul_eq hJ fun g ↦ ?_
      obtain ⟨k, hk⟩ := hSU g g.property
      have h := hw k
      rw [mulVecRepresentation_apply, irrep_apply, hk] at h
      rw [wigner_zero, Matrix.mul_one]
      ext a c
      have ha := congrFun h a
      rw [mulVec, dotProduct] at ha
      rw [Matrix.mul_apply, Matrix.of_apply, ← ha, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      have hb : ((monoNorm J b : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (monoNorm_pos J b).ne'
      rw [wigner_apply, Matrix.of_apply, Complex.ofReal_div]
      field_simp
    funext a
    exact (mul_eq_zero.mp (congrFun (congrFun hA a) 0)).resolve_left
      (Complex.ofReal_ne_zero.2 (monoNorm_pos J a).ne')
  invariants_dual J hJ := by
    refine (Submodule.eq_bot_iff _).mpr fun w hw ↦ ?_
    have hA : (Matrix.of fun (_ : Fin (0 + 1)) (a : Fin (J + 1)) ↦
        w a / ((monoNorm J a : ℝ) : ℂ)) = 0 := by
      refine eq_zero_of_forall_wigner_mul_eq hJ.symm fun g ↦ ?_
      obtain ⟨k, hk⟩ := hSU g g.property
      have h := hw k⁻¹
      rw [mulVecRepresentation_apply, dualHom_apply, inv_inv, irrep_apply, hk] at h
      rw [wigner_zero, Matrix.one_mul]
      ext c b
      have hb := congrFun h b
      rw [mulVec, dotProduct] at hb
      rw [Matrix.mul_apply, Matrix.of_apply, ← hb, Finset.sum_div]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have ha : ((monoNorm J a : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (monoNorm_pos J a).ne'
      rw [wigner_apply, Matrix.of_apply, Complex.ofReal_div, transpose_apply]
      field_simp
    funext a
    exact (div_eq_zero_iff.mp (congrFun (congrFun hA 0) a)).resolve_right
      (Complex.ofReal_ne_zero.2 (monoNorm_pos J a).ne')

end SU2Irreps

namespace SU2Lattice

namespace Untruncated

open SU2Irreps

/-! ### The electric energy of one link -/

/-- The electric energy `(g²/2) j(j+1)` of spin `j = k/2`, as a real number. -/
def realCasimir (g2 : ℝ) (k : ℕ) : ℝ :=
  g2 / 2 * ((k : ℝ) / 2 * ((k : ℝ) / 2 + 1))

theorem casimir_eq_realCasimir (g2 : ℝ) :
    casimir (g2 : ℂ) = fun k ↦ ((realCasimir g2 k : ℝ) : ℂ) := by
  funext k
  simp [casimir, realCasimir]

theorem realCasimir_zero (g2 : ℝ) : realCasimir g2 0 = 0 := by
  simp [realCasimir]

/-- The least positive electric energy of a link is that of spin `½`. -/
theorem le_realCasimir {g2 : ℝ} (hg : 0 ≤ g2) {k : ℕ} (hk : k ≠ 0) :
    g2 / 2 * (3 / 4) ≤ realCasimir g2 k := by
  have h1 : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
  exact mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)

variable {G : Type*} [Group G] (D : G →* Matrix (Fin 2) (Fin 2) ℂ) (hD : ∀ g, (D g).det = 1)
  {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] (Λ : Lattice V E)

/-- **The pure `SU(2)` gauge theory** on the lattice `Λ`, with all spins on every link. -/
abbrev pureTheory := RepBasis.pureSystem (normCoupling D hD) Λ

/-- **The electric Hamiltonian** `H_E = (g²/2) Σ_e j_e(j_e + 1)` of the pure theory. Source:
arXiv:1503.02312v2, lines 1075–1081. -/
abbrev pureElectric (g2 : ℂ) :
    Module.End ℂ (RepBasis.PureSpace (fun k : ℕ ↦ Fin (k + 1)) V E) :=
  (pureTheory D hD Λ).electric fun _ ↦ RepBasis.electric (casimir g2)

variable (V E) in
/-- **The strong-coupling vacuum** `|Ω⟩` of the pure theory: the singlet on every link. Source:
arXiv:1503.02312v2, lines 1095–1104. -/
abbrev pureVacuum : RepBasis.PureSpace (fun k : ℕ ↦ Fin (k + 1)) V E :=
  RepBasis.vacuum (fun k : ℕ ↦ Fin (k + 1)) V E 0

/-! ### The Wilson loops on the vacuum -/

omit [Fintype V] in
theorem pure_electric_vacuum (g2 : ℂ) : pureElectric D hD Λ g2 (pureVacuum V E) = 0 :=
  RepBasis.electric_vacuum _ Λ (casimir_zero g2)

omit [Fintype V] [Fintype E] in
theorem pure_fluxFree_vacuum (s : Finset E) :
    (pureTheory D hD Λ).fluxFree
        (fun _ ↦ RepBasis.blockProj (fun k : ℕ ↦ Fin (k + 1)) 0) s (pureVacuum V E) =
      pureVacuum V E := by
  unfold GaugeSystem.fluxFree pureVacuum RepBasis.vacuum basisVec
  erw [GaugeSystem.tensor_noncommProd_linkEmb_tprod]
  congr 2
  funext e
  split_ifs
  · exact blockProj_linkVacuum
  · rfl

omit [Fintype V] in
/-- **The energy of a Wilson loop on the vacuum** is `(g²/2)(3/4)` for every link, for a closed
path that follows no link twice. Source: arXiv:1503.02312v2, lines 1131–1132. -/
theorem pure_electric_wilsonLoop_vacuum (g2 : ℂ) {x : V} (p : Λ.Path x x)
    (hp : p.links.card = p.length) :
    pureElectric D hD Λ g2 ((pureTheory D hD Λ).wilsonLoop p (pureVacuum V E)) =
      (g2 / 2 * (3 / 4) * p.length) •
        (pureTheory D hD Λ).wilsonLoop p (pureVacuum V E) := by
  have h := GaugeSystem.electric_wilsonLoop_of_card (pureTheory D hD Λ)
    (fun _ ↦ RepBasis.electric (casimir g2))
    (fun _ ↦ RepBasis.blockProj (fun k : ℕ ↦ Fin (k + 1)) 0) (g2 / 2 * (3 / 4))
    (fun _ a b ↦ electric_mul_U_mul_blockProj D hD g2 a b)
    (fun _ a b ↦ electric_mul_Urev_mul_blockProj D hD g2 a b) (fun _ ↦ electric_mul_blockProj g2)
    p hp (pureVacuum V E) 0 (by rw [pure_electric_vacuum, zero_smul])
    (pure_fluxFree_vacuum D hD Λ _)
  rwa [zero_add] at h

/-- **The vacuum is gauge invariant.** -/
theorem pureVacuum_mem_physical : pureVacuum V E ∈ (pureTheory D hD Λ).physical :=
  RepBasis.vacuum_mem_physical _ Λ fun g ↦ by rw [irrep_apply, rep_zero]

/-- **A Wilson loop on the vacuum is gauge invariant.** Source: arXiv:1503.02312v2,
lines 1131–1141. -/
theorem pure_wilsonLoop_vacuum_mem_physical {x : V} (p : Λ.Path x x) :
    (pureTheory D hD Λ).wilsonLoop p (pureVacuum V E) ∈ (pureTheory D hD Λ).physical := by
  rw [GaugeSystem.mem_physical_iff]
  intro g
  have h := (pureTheory D hD Λ).conj_gauge_wilsonLoop g p
  rw [conjAlgEquiv_apply, Units.mul_inv_eq_iff_eq_mul] at h
  have h' := LinearMap.congr_fun h (pureVacuum V E)
  rw [mul_apply_eq_comp, mul_apply_eq_comp,
    ((pureTheory D hD Λ).mem_physical_iff _).mp (pureVacuum_mem_physical D hD Λ) g] at h'
  exact h'

omit [Fintype V] [Fintype E] in
/-- **A Wilson loop on the vacuum is nonzero**, for a closed path that follows no link twice. -/
theorem pure_wilsonLoop_vacuum_ne_zero [Finite V] [Finite E] {x : V} (p : Λ.Path x x)
    (hp : p.links.card = p.length) :
    (pureTheory D hD Λ).wilsonLoop p (pureVacuum V E) ≠ 0 := by
  have := Fintype.ofFinite V
  have := Fintype.ofFinite E
  let g : V → Module.Dual ℂ (Unit →₀ ℂ) := fun _ ↦ Finsupp.lapply ()
  have hg : ∀ v, g v (Finsupp.single () 1) = 1 := fun v ↦ by simp [g]
  have hline : ∀ i, tensorFunctional g (fun _ : E ↦ linkFunctional 1)
      ((pureTheory D hD Λ).wilsonLine p i i (pureVacuum V E)) = pairWeight 0 ^ p.length := by
    intro i
    rw [pureVacuum, RepBasis.vacuum, basisVec, pureTheory, RepBasis.pureSystem,
      RepBasis.matterSystem, GaugeSystem.tensorFunctional_wilsonLine _ _ _ g _ _ p hp,
      Lattice.Path.transport_eq_pow (c := pairWeight 0 • 1) p fun e _ ↦ ?_]
    · have h1 : linkFunctional 1 (DFinsupp.single 0 1) = 1 := linkFunctional_linkVacuum 1
      simp [h1, hg, smul_pow]
    · simp only [RepBasis.Coupling.gaugeLink]
      exact ⟨(of_linkFunctional_U D hD 1).trans (by rw [Matrix.transpose_one]),
        (of_linkFunctional_Urev D hD 1).trans (by rw [eps_mul_one_mul_transpose])⟩
  intro h
  have h' := congrArg (tensorFunctional g (fun _ : E ↦ linkFunctional 1)) h
  simp only [GaugeSystem.wilsonLoop, Matrix.trace, Matrix.diag, LinearMap.sum_apply, map_sum,
    hline, Finset.sum_const, Finset.card_univ, Fintype.card_fin, map_zero, nsmul_eq_mul] at h'
  exact mul_ne_zero two_ne_zero (pow_ne_zero _ pairWeight_zero_ne_zero) (by exact_mod_cast h')

/-! ### The gap -/

omit [Fintype V] in
/-- **The vacuum is the unique state without electric energy**, for `g² > 0`. Source:
arXiv:1503.02312v2, lines 1095–1104. -/
theorem pure_electric_eq_zero_iff [Finite V] {g2 : ℝ} (hg : 0 < g2)
    {Ψ : RepBasis.PureSpace (fun k : ℕ ↦ Fin (k + 1)) V E} :
    pureElectric D hD Λ g2 Ψ = 0 ↔ ∃ a : ℂ, Ψ = a • pureVacuum V E := by
  have : Unique (Fin (0 + 1)) := (inferInstance : Unique (Fin 1))
  rw [pureElectric, casimir_eq_realCasimir]
  exact RepBasis.electric_eq_zero_iff _ Λ (realCasimir_zero g2) fun J hJ ↦
    lt_of_lt_of_le (by positivity) (le_realCasimir hg.le hJ)

/-- **The excited energies of the pure `SU(2)` theory at strong coupling**: every eigenvalue of
`H_E` with a gauge-invariant eigenvector is real, and is zero or at least `(g²/2)(3/4)` times the
length of a shortest cycle of the lattice. Source: arXiv:1503.02312v2, lines 1095–1135. -/
theorem strongCoupling_gap_girth
    (hSU : ∀ M ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ, ∃ g, D g = M) {g2 : ℝ} (hg : 0 ≤ g2)
    {Ψ : RepBasis.PureSpace (fun k : ℕ ↦ Fin (k + 1)) V E}
    (hΨ : Ψ ∈ (pureTheory D hD Λ).physical) (hne : Ψ ≠ 0) {μ : ℂ}
    (h : pureElectric D hD Λ g2 Ψ = μ • Ψ) :
    ∃ t : ℝ, μ = t ∧ (t = 0 ∨ g2 / 2 * (3 / 4) * Λ.girth ≤ t) := by
  rw [pureElectric, casimir_eq_realCasimir] at h
  exact RepBasis.exists_eigenvalue_eq_and_girth_le _ Λ (isTrivialLabel_irrep hSU)
    (by positivity) (realCasimir_zero g2) (fun J hJ ↦ le_realCasimir hg hJ) hΨ hne h

/-- **The gap of pure `SU(2)` lattice gauge theory at strong coupling**, on any finite lattice with
a cycle: the least nonzero eigenvalue of `H_E` on the gauge-invariant states is `(g²/2)(3/4)` times
the length of a shortest cycle, and it is attained by the Wilson loop of such a cycle on the
vacuum. Source: arXiv:1503.02312v2, lines 1095–1135. -/
theorem isLeast_strongCoupling_gap_girth
    (hSU : ∀ M ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ, ∃ g, D g = M) {g2 : ℝ} (hg : 0 < g2)
    {x : V} (p : Λ.Path x x) (h0 : 0 < p.length) (hp : p.links.card = p.length)
    (hgirth : p.length = Λ.girth) :
    IsLeast {t : ℝ | t ≠ 0 ∧ ∃ Ψ ∈ (pureTheory D hD Λ).physical, Ψ ≠ 0 ∧
        pureElectric D hD Λ g2 Ψ = (t : ℂ) • Ψ} (g2 / 2 * (3 / 4) * Λ.girth) := by
  constructor
  · rw [← hgirth]
    refine ⟨by positivity, _, pure_wilsonLoop_vacuum_mem_physical D hD Λ p,
      pure_wilsonLoop_vacuum_ne_zero D hD Λ p hp, ?_⟩
    rw [pure_electric_wilsonLoop_vacuum D hD Λ g2 p hp]
    push_cast
    rfl
  · rintro t ⟨ht, Ψ, hΨ, hne, h⟩
    obtain ⟨t', ht', h'⟩ := strongCoupling_gap_girth D hD Λ hSU hg.le hΨ hne h
    rw [Complex.ofReal_inj] at ht'
    subst ht'
    exact h'.resolve_left ht

/-- The gap on a lattice whose shortest cycles have four links. -/
theorem isLeast_strongCoupling_gap_of_girth_eq_four
    (hSU : ∀ M ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ, ∃ g, D g = M) {g2 : ℝ} (hg : 0 < g2)
    (h4 : Λ.girth = 4) :
    IsLeast {t : ℝ | t ≠ 0 ∧ ∃ Ψ ∈ (pureTheory D hD Λ).physical, Ψ ≠ 0 ∧
        pureElectric D hD Λ g2 Ψ = (t : ℂ) • Ψ} (4 * (g2 / 2 * (3 / 4))) := by
  obtain ⟨x, p, h0, hp, hgirth⟩ := Nat.sInf_mem (Nat.nonempty_of_pos_sInf
    (show 0 < Λ.girth by omega))
  have h := isLeast_strongCoupling_gap_girth D hD Λ hSU hg p h0 hp hgirth
  rwa [h4, Nat.cast_ofNat, mul_comm] at h

/-- **The gap on the square torus** with `L ≥ 4` is the energy `4 · (g²/2) · (3/4)` of a
plaquette. -/
theorem isLeast_strongCoupling_gap_squareTorus {L : ℕ} [NeZero L] (hL : 4 ≤ L)
    (hSU : ∀ M ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ, ∃ g, D g = M) {g2 : ℝ} (hg : 0 < g2) :
    IsLeast {t : ℝ | t ≠ 0 ∧ ∃ Ψ ∈ (pureTheory D hD (squareTorus L)).physical, Ψ ≠ 0 ∧
        pureElectric D hD (squareTorus L) g2 Ψ = (t : ℂ) • Ψ} (4 * (g2 / 2 * (3 / 4))) :=
  isLeast_strongCoupling_gap_of_girth_eq_four D hD _ hSU hg (girth_squareTorus hL)

/-- **The gap on the hypercubic torus** of any dimension `d ≥ 2` with `L ≥ 4` is the energy
`4 · (g²/2) · (3/4)` of a plaquette, uniformly in the volume. -/
theorem isLeast_strongCoupling_gap_hypercubicTorus {L d : ℕ} [NeZero L] (hL : 4 ≤ L) (hd : 2 ≤ d)
    (hSU : ∀ M ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ, ∃ g, D g = M) {g2 : ℝ} (hg : 0 < g2) :
    IsLeast {t : ℝ | t ≠ 0 ∧ ∃ Ψ ∈ (pureTheory D hD (hypercubicTorus L d)).physical, Ψ ≠ 0 ∧
        pureElectric D hD (hypercubicTorus L d) g2 Ψ = (t : ℂ) • Ψ} (4 * (g2 / 2 * (3 / 4))) :=
  isLeast_strongCoupling_gap_of_girth_eq_four D hD _ hSU hg (girth_hypercubicTorus hL hd)

/-- **The gap on the open hypercubic lattice** of any dimension `d ≥ 2` with `L ≥ 2` is the energy
`4 · (g²/2) · (3/4)` of a plaquette, uniformly in the volume. -/
theorem isLeast_strongCoupling_gap_hypercubicOpen {L d : ℕ} (hL : 2 ≤ L) (hd : 2 ≤ d)
    (hSU : ∀ M ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ, ∃ g, D g = M) {g2 : ℝ} (hg : 0 < g2) :
    IsLeast {t : ℝ | t ≠ 0 ∧ ∃ Ψ ∈ (pureTheory D hD (hypercubicOpen L d)).physical, Ψ ≠ 0 ∧
        pureElectric D hD (hypercubicOpen L d) g2 Ψ = (t : ℂ) • Ψ} (4 * (g2 / 2 * (3 / 4))) :=
  isLeast_strongCoupling_gap_of_girth_eq_four D hD _ hSU hg (girth_hypercubicOpen hL hd)

end Untruncated

end SU2Lattice

end LGT

end
