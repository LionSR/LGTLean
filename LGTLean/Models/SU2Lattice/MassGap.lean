/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.HypercubicTorusBridgeless
import LGTLean.Models.SU2Lattice.ChargeSupport
import LGTLean.Models.SU2Lattice.TruncatedMatrix

/-!
# The mass gap of `SU(2)` lattice gauge theory at strong coupling, with the magnetic term

The Kogut–Susskind Hamiltonian of `SU(2)` without dynamical matter, with the spins of the links cut
off at `j ≤ N/2`, is

  `H = (g²/2) Σ_e j_e(j_e + 1) + β Σ_p (Tr U_p + Tr U_p†)`.

On a finite lattice whose plaquettes have between one and `k` links, with every link in at most `d`
plaquettes, and for `4 e |β| (5/2)^k d (k + 1) ≤ (3/8) g²`, this file proves, with
`δ = (3/8) g² - 4 e |β| (5/2)^k d > 0`:

* the Hamiltonian has a unique ground state among the states with `j_e ≤ N/2`; it is gauge
  invariant, and every other energy is at least `δ` higher;
* every other energy with a gauge-invariant eigenstate is at least `δ` times the length of a
  shortest cycle of the lattice higher.

All energies are real. The constants depend neither on the size of the lattice nor on the spin
cutoff `N`. The lattice spacing is fixed and the coupling is strong: this is not the mass gap of the
continuum theory, which is approached at weak coupling. Static charges are treated in
`LGTLean/Models/SU2Lattice/Confinement.lean`.

**Scope restriction (finite lattice, spin cutoff):** the source works on the infinite lattice with
all spins and at order zero in the magnetic term. See
`docs/paper-gaps/zcr16_su2_mass_gap_confinement.tex`.

Source of the Hamiltonian: arXiv:1503.02312v2, `KS_Ham`, with `β = -1/(2g²)`; of the strong-coupling
picture: lines 1075–1157. The bounds with the magnetic term are ours, by the expansion of
`LGTLean/Reduction/ProductVacuum/Gap.lean`.

## Main definitions

* `LGT.SU2Lattice.Untruncated.gaugeCouplings`, `LGT.SU2Lattice.Untruncated.gaugeHamiltonian` — the
  Hamiltonian `H`, on the states of any system of static or absent matter.
* `LGT.SU2Lattice.Untruncated.IsGappedVacuum` — a gauge-invariant unique ground state with a gap.

## Main results

* `LGT.SU2Lattice.Untruncated.exists_isSymmetricDressing` — the dressing of the vacuum.
* `LGT.SU2Lattice.Untruncated.exists_isGappedVacuum` — the mass gap on a finite lattice.
-/

open ManyBody
open scoped TensorProduct Matrix ComplexOrder

noncomputable section

namespace LGT

namespace SU2Lattice

namespace Untruncated

open SU2Irreps

variable {G : Type*} [Group G] (D : G →* Matrix (Fin 2) (Fin 2) ℂ) (hD : ∀ g, (D g).det = 1)
  {V E P : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] [Fintype P]
  (Λ : Lattice V E) (N : ℕ) (plaq : P → Σ x : V, Λ.Path x x) (g2 β : ℝ)

/-! ### The Hamiltonian -/

section Hamiltonian

variable {MM : V → Type*} [∀ v, AddCommGroup (MM v)] [∀ v, Module ℂ (MM v)]
  (matter : ∀ v, Matter D (Module.End ℂ (MM v)))

/-- **The couplings of the Kogut–Susskind Hamiltonian of `SU(2)`** with the spins cut off at
`j ≤ N/2`, without mass and hopping terms: the electric energy `(g²/2) j(j+1)` on every link and
`β` for both orientations of every plaquette. Source: arXiv:1503.02312v2, `KS_Ham`, with
`β = -1/(2g²)`. -/
def gaugeCouplings :
    (GaugeSystem.tensor Λ (fun _ : E ↦ (truncatedCoupling D hD N).gaugeLink)
      matter).KogutSusskind (P ⊕ P) Empty where
  electric _ := RepBasis.electric (casimir (g2 : ℂ))
  electric_mem _ := RepBasis.electric_mem_invariants _ _
  mass _ := 0
  mass_mem _ := zero_mem _
  plaquette := Sum.elim plaq fun p ↦ ⟨(plaq p).1, (plaq p).2.reverse⟩
  plaquetteCoupling _ := (β : ℂ)
  hop := Empty.elim
  hopCoupling := Empty.elim

/-- **The Kogut–Susskind Hamiltonian of `SU(2)`** with the spins cut off at `j ≤ N/2`,
`H = (g²/2) Σ_e j_e(j_e + 1) + β Σ_p (Tr U_p + Tr U_p†)`, on the states of the links and of matter
that does not enter `H`: no matter (`LGT.RepBasis.pureSystem`) or static charges
(`LGT.SU2Lattice.Untruncated.staticSystem`). Source: arXiv:1503.02312v2, `KS_Ham`. -/
def gaugeHamiltonian : Module.End ℂ
    ((⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, RepBasis.Space fun k : ℕ ↦ Fin (k + 1))) :=
  (gaugeCouplings D hD Λ N plaq g2 β matter).interaction.hamiltonian

theorem gaugeHamiltonian_eq :
    gaugeHamiltonian D hD Λ N plaq g2 β matter =
      (GaugeSystem.tensor Λ (fun _ : E ↦ (truncatedCoupling D hD N).gaugeLink) matter).electric
          (fun _ ↦ RepBasis.electric (casimir (g2 : ℂ))) +
        ∑ p, (β : ℂ) •
          ((GaugeSystem.tensor Λ (fun _ : E ↦ (truncatedCoupling D hD N).gaugeLink)
              matter).wilsonLoop (plaq p).2 +
            (GaugeSystem.tensor Λ (fun _ : E ↦ (truncatedCoupling D hD N).gaugeLink)
              matter).wilsonLoop (plaq p).2.reverse) := by
  have h : gaugeHamiltonian D hD Λ N plaq g2 β matter =
      ∑ i, (gaugeCouplings D hD Λ N plaq g2 β matter).term i := rfl
  rw [h, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [GaugeSystem.KogutSusskind.term, gaugeCouplings, map_zero, Finset.sum_const_zero,
    zero_add, Finset.univ_eq_empty, Finset.sum_empty, add_zero, Sum.elim_inl, Sum.elim_inr,
    smul_add, Finset.sum_add_distrib]
  rfl

end Hamiltonian

/-! ### The matrix of the Hamiltonian -/

/-- The magnetic term as an interaction of matrices on the truncated configurations. -/
def magneticInteraction : Interaction (fun _ : E ↦ TruncatedLabel N) fun p ↦ (plaq p).2.links where
  term p := (β : ℂ) •
    (truncatedLoop D hD Λ N (plaq p).2 + truncatedLoop D hD Λ N (plaq p).2.reverse)
  mem p := Subalgebra.smul_mem _ (add_mem (truncatedLoop_mem_supportedOperators D hD Λ N _)
    ((plaq p).2.links_reverse ▸ truncatedLoop_mem_supportedOperators D hD Λ N _)) _

/-- The electric energy of the states of a link. -/
abbrev linkEnergy (g2 : ℝ) (_ : E) (a : TruncatedLabel N) : ℝ :=
  realCasimir g2 a.1

/-- The matrix of the Hamiltonian on the truncated configurations. -/
def hamiltonianMatrix : Matrix (Config fun _ : E ↦ TruncatedLabel N)
    (Config fun _ : E ↦ TruncatedLabel N) ℂ :=
  Matrix.diagonal (fun x ↦ (ProductVacuum.energy (linkEnergy (E := E) N g2) x : ℂ)) +
    (magneticInteraction D hD Λ N plaq β).hamiltonian

/-- **The Hamiltonian acts on the truncated states by its matrix.** -/
theorem gaugeHamiltonian_lTensor_configState {MM : V → Type*} [∀ v, AddCommGroup (MM v)]
    [∀ v, Module ℂ (MM v)] (matter : ∀ v, Matter D (Module.End ℂ (MM v)))
    (Φ : (⨂[ℂ] v, MM v) ⊗[ℂ] (Config (fun _ : E ↦ TruncatedLabel N) → ℂ)) :
    gaugeHamiltonian D hD Λ N plaq g2 β matter ((configState E N).lTensor (⨂[ℂ] v, MM v) Φ) =
      (configState E N).lTensor (⨂[ℂ] v, MM v)
        ((hamiltonianMatrix D hD Λ N plaq g2 β).mulVecLin.lTensor (⨂[ℂ] v, MM v) Φ) := by
  have hdiag : (Matrix.diagonal fun x : Config (fun _ : E ↦ TruncatedLabel N) ↦
      (ProductVacuum.energy (linkEnergy (E := E) N g2) x : ℂ)) =
      Matrix.diagonal fun y ↦ ∑ e, casimir (g2 : ℂ) (y e).1 := by
    congr 1
    funext y
    rw [ProductVacuum.energy, casimir_eq_realCasimir, Complex.ofReal_sum]
  have hmat : (hamiltonianMatrix D hD Λ N plaq g2 β).mulVecLin.lTensor (⨂[ℂ] v, MM v) =
      (Matrix.diagonal fun y : Config (fun _ : E ↦ TruncatedLabel N) ↦
        ∑ e, casimir (g2 : ℂ) (y e).1).mulVecLin.lTensor (⨂[ℂ] v, MM v) +
      ∑ p, (β : ℂ) • ((truncatedLoop D hD Λ N (plaq p).2).mulVecLin.lTensor (⨂[ℂ] v, MM v) +
        (truncatedLoop D hD Λ N (plaq p).2.reverse).mulVecLin.lTensor (⨂[ℂ] v, MM v)) := by
    let F : Matrix (Config fun _ : E ↦ TruncatedLabel N) (Config fun _ : E ↦ TruncatedLabel N) ℂ
        →ₗ[ℂ] Module.End ℂ ((⨂[ℂ] v, MM v) ⊗[ℂ] (Config (fun _ : E ↦ TruncatedLabel N) → ℂ)) :=
      LinearMap.lTensorHom (⨂[ℂ] v, MM v) ∘ₗ Matrix.mulVecBilin ℂ ℂ
    have hF : ∀ A, F A = A.mulVecLin.lTensor (⨂[ℂ] v, MM v) := fun _ ↦ rfl
    simp only [← hF]
    rw [hamiltonianMatrix, hdiag, Interaction.hamiltonian, map_add, map_sum]
    simp only [magneticInteraction, map_smul, map_add]
  rw [gaugeHamiltonian_eq, hmat, LinearMap.add_apply, LinearMap.add_apply,
    electric_lTensor_configState, LinearMap.sum_apply, LinearMap.sum_apply, map_add, map_sum]
  simp only [LinearMap.smul_apply, LinearMap.add_apply, map_smul, map_add,
    wilsonLoop_lTensor_configState]

/-- **The matrix of the Hamiltonian is Hermitian.** -/
theorem isHermitian_hamiltonianMatrix : (hamiltonianMatrix D hD Λ N plaq g2 β).IsHermitian := by
  refine Matrix.IsHermitian.add ?_ ?_
  · refine Matrix.isHermitian_diagonal_of_self_adjoint _ (funext fun x ↦ ?_)
    exact Complex.conj_ofReal _
  · rw [Matrix.IsHermitian, Interaction.hamiltonian, Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [magneticInteraction]
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, ← conjTranspose_truncatedLoop,
      Matrix.conjTranspose_conjTranspose, add_comm]
    exact congrArg (· • _) (Complex.conj_ofReal β)

/-- An eigenvalue of a Hermitian matrix is real. -/
theorem ofReal_re_of_mulVec_eq {n : Type*} [Fintype n] {A : Matrix n n ℂ} (hA : A.IsHermitian)
    {φ : n → ℂ} (hφ : φ ≠ 0) {lam : ℂ} (h : A *ᵥ φ = lam • φ) : ((lam.re : ℝ) : ℂ) = lam := by
  have h1 : star φ ⬝ᵥ (A *ᵥ φ) = lam * (star φ ⬝ᵥ φ) := by
    rw [h, dotProduct_smul, smul_eq_mul]
  have h2 : star φ ⬝ᵥ (A *ᵥ φ) = star lam * (star φ ⬝ᵥ φ) := by
    rw [Matrix.dotProduct_mulVec, ← hA.eq, ← Matrix.star_mulVec, h, star_smul, smul_dotProduct,
      smul_eq_mul]
  have h3 : star φ ⬝ᵥ φ ≠ 0 := fun h0 ↦ hφ (dotProduct_star_self_eq_zero.mp h0)
  exact Complex.conj_eq_iff_re.mp (mul_right_cancel₀ h3 (h2.symm.trans h1))

/-! ### The dressing of the vacuum -/

/-- The gap of one excited link, `(3/8) g² - 4 e |β| (5/2)^k d`. -/
def linkGap (g2 β : ℝ) (k d : ℕ) : ℝ :=
  g2 / 2 * (3 / 4) - 4 * Real.exp 1 * |β| * (5 / 2) ^ k * d

variable {g2 β} {k d : ℕ}

/-- **The magnetic term is a weak perturbation of the electric energy**, uniformly in the lattice
and in the cutoff. -/
theorem isWeakPerturbation (hg : 0 < g2) (h0 : ∀ p, (plaq p).2.length ≠ 0)
    (hk : ∀ p, (plaq p).2.length ≤ k) (hk1 : 1 ≤ k)
    (hd : ∀ e, (Finset.univ.filter fun p ↦ e ∈ (plaq p).2.links).card ≤ d)
    (hstrong : 4 * Real.exp 1 * |β| * (5 / 2) ^ k * d * (k + 1) ≤ g2 / 2 * (3 / 4)) :
    ProductVacuum.IsWeakPerturbation (zeroFlux E N) (linkEnergy N g2)
      (magneticInteraction D hD Λ N plaq β) (g2 / 2 * (3 / 4)) (2 * |β| * (5 / 2) ^ k) k d where
  energy_vacuum _ := realCasimir_zero g2
  le_energy _ _ ha := le_realCasimir hg.le fun h ↦ ha (eq_zeroFlux_iff.mpr h)
  gap_pos := by positivity
  card_support_le p := (plaq p).2.card_links_le_length.trans (hk p)
  one_le := hk1
  card_terms_le := hd
  nonneg := by positivity
  column_sum_le p y := by
    have hpow : ((5 : ℝ) / 2) ^ (plaq p).2.length ≤ (5 / 2) ^ k :=
      pow_le_pow_right₀ (by norm_num) (hk p)
    have h1 := (sum_norm_truncatedLoop_le D hD Λ N (plaq p).2 (h0 p) y).trans hpow
    have h2 := (sum_norm_truncatedLoop_le D hD Λ N (plaq p).2.reverse
      (by rw [(plaq p).2.length_reverse]; exact h0 p) y).trans
        (((plaq p).2.length_reverse ▸ hpow :))
    calc _ ≤ ∑ x, |β| * (‖truncatedLoop D hD Λ N (plaq p).2 x y‖ +
          ‖truncatedLoop D hD Λ N (plaq p).2.reverse x y‖) := by
          refine Finset.sum_le_sum fun x _ ↦ ?_
          simp only [magneticInteraction, Matrix.smul_apply, Matrix.add_apply, norm_smul,
            Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (abs_nonneg β)
      _ ≤ _ := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
          nlinarith [mul_le_mul_of_nonneg_left (add_le_add h1 h2) (abs_nonneg β)]
  weak := le_trans (le_of_eq (by ring)) hstrong

/-- **The dressing of the strong-coupling vacuum**: an invertible matrix `S` on the truncated
configurations that commutes with all gauge transformations, such that `S |0⟩` is the unique ground
state, and such that the energy of every other eigenstate `φ` is at least `δ` times the least
number of excited links in `S⁻¹ φ` above that of the ground state. -/
theorem exists_isSymmetricDressing (hg : 0 < g2) (h0 : ∀ p, (plaq p).2.length ≠ 0)
    (hk : ∀ p, (plaq p).2.length ≤ k) (hk1 : 1 ≤ k)
    (hd : ∀ e, (Finset.univ.filter fun p ↦ e ∈ (plaq p).2.links).card ≤ d)
    (hstrong : 4 * Real.exp 1 * |β| * (5 / 2) ^ k * d * (k + 1) ≤ g2 / 2 * (3 / 4)) :
    ∃ (S : (Matrix (Config fun _ : E ↦ TruncatedLabel N)
        (Config fun _ : E ↦ TruncatedLabel N) ℂ)ˣ) (E₀ : ℝ),
      ProductVacuum.IsSymmetricDressing (zeroFlux E N) (hamiltonianMatrix D hD Λ N plaq g2 β)
        (linkGap g2 β k d) (Matrix.piKronecker '' Set.range (gaugeMatrix D hD Λ N)) S E₀ := by
  obtain ⟨S, E₀, h⟩ := (isWeakPerturbation D hD Λ N plaq hg h0 hk hk1 hd
    hstrong).exists_isSymmetricDressing (Set.range (gaugeMatrix D hD Λ N))
    (by rintro _ ⟨g, rfl⟩; exact fixesVacuum_gaugeMatrix D hD Λ N g)
    (by
      rintro _ ⟨g, rfl⟩ e a b hab
      exact congrArg (fun K : Fin (N + 1) ↦ realCasimir g2 K)
        (fst_eq_of_gaugeMatrix_ne_zero D hD Λ hab))
    (by
      rintro _ ⟨g, rfl⟩
      exact Commute.sum_right _ _ _ fun p _ ↦
        ((commute_gaugeMatrix_truncatedLoop D hD Λ N g _).add_right
          (commute_gaugeMatrix_truncatedLoop D hD Λ N g _)).smul_right _)
  have hδ : g2 / 2 * (3 / 4) - 2 * Real.exp 1 * (2 * |β| * (5 / 2) ^ k) * d =
      linkGap g2 β k d := by
    rw [linkGap]
    ring
  rw [hδ] at h
  have hne : S.1 *ᵥ Pi.single (zeroFlux E N) 1 ≠ 0 := fun h' ↦ by
    have := h.apply_vacuum
    rw [h'] at this
    exact zero_ne_one this
  refine ⟨S, E₀.re, ?_⟩
  rwa [ofReal_re_of_mulVec_eq (isHermitian_hamiltonianMatrix D hD Λ N plaq g2 β) hne h.mulVec_eq]

omit [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] in
/-- The gap of an excited link is at least the fraction `k/(k + 1)` of its value at `β = 0`. -/
theorem le_linkGap (hstrong : 4 * Real.exp 1 * |β| * (5 / 2) ^ k * d * (k + 1) ≤
    g2 / 2 * (3 / 4)) : g2 / 2 * (3 / 4) * (k / (k + 1)) ≤ linkGap g2 β k d := by
  have hk : (0 : ℝ) < k + 1 := by positivity
  have h1 : 4 * Real.exp 1 * |β| * (5 / 2) ^ k * d ≤ g2 / 2 * (3 / 4) / (k + 1) := by
    rwa [le_div_iff₀ hk]
  have h2 : g2 / 2 * (3 / 4) * (k / (k + 1)) = g2 / 2 * (3 / 4) - g2 / 2 * (3 / 4) / (k + 1) := by
    field_simp
    ring
  rw [h2, linkGap]
  linarith

/-! ### Eigenstates -/

section Eigenstates

variable {D hD Λ N plaq} {δ E₀ : ℝ}
  {S : (Matrix (Config fun _ : E ↦ TruncatedLabel N) (Config fun _ : E ↦ TruncatedLabel N) ℂ)ˣ}
  {MM : V → Type*} [∀ v, AddCommGroup (MM v)] [∀ v, Module ℂ (MM v)]
  {matter : ∀ v, Matter D (Module.End ℂ (MM v))}

/-- The components along the matter of an eigenstate are eigenvectors of the matrix. -/
theorem mulVec_matterComponent {lam : ℂ}
    {Φ : (⨂[ℂ] v, MM v) ⊗[ℂ] (Config (fun _ : E ↦ TruncatedLabel N) → ℂ)}
    (h : gaugeHamiltonian D hD Λ N plaq g2 β matter
      ((configState E N).lTensor (⨂[ℂ] v, MM v) Φ) =
        lam • (configState E N).lTensor (⨂[ℂ] v, MM v) Φ) (f : (⨂[ℂ] v, MM v) →ₗ[ℂ] ℂ) :
    hamiltonianMatrix D hD Λ N plaq g2 β *ᵥ matterComponent f Φ = lam • matterComponent f Φ := by
  rw [gaugeHamiltonian_lTensor_configState, ← map_smul] at h
  have h' := lTensor_injective_of_injective (configState_injective N) h
  have h'' := congrArg (matterComponent f) h'
  rwa [matterComponent_lTensor, map_smul] at h''

/-- **The energies on the truncated states are real and at least `E₀`**, for any matter, and every
energy other than `E₀` is at least `E₀ + δ`. -/
theorem exists_eq_ofReal_of_mem_truncatedStates
    (hS : ProductVacuum.IsSymmetricDressing (zeroFlux E N) (hamiltonianMatrix D hD Λ N plaq g2 β)
      δ (Matrix.piKronecker '' Set.range (gaugeMatrix D hD Λ N)) S E₀)
    {κM : V → Type*} (bM : ∀ v, Module.Basis (κM v) ℂ (MM v))
    {Ψ : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, RepBasis.Space fun k : ℕ ↦ Fin (k + 1))}
    (hΨ : Ψ ∈ truncatedStates E MM N) (hne : Ψ ≠ 0) {lam : ℂ}
    (h : gaugeHamiltonian D hD Λ N plaq g2 β matter Ψ = lam • Ψ) :
    ∃ t : ℝ, lam = t ∧ (t = E₀ ∨ E₀ + δ ≤ t) := by
  obtain ⟨Φ, rfl⟩ := hΨ
  have hΦ : Φ ≠ 0 := fun h0 ↦ hne (by rw [h0, map_zero])
  obtain ⟨m, hm⟩ := exists_matterComponent_ne_zero (Basis.piTensorProduct bM) hΦ
  have h1 := mulVec_matterComponent h ((Basis.piTensorProduct bM).coord m)
  have hreal := ofReal_re_of_mulVec_eq (isHermitian_hamiltonianMatrix D hD Λ N plaq g2 β) hm h1
  refine ⟨lam.re, hreal.symm, ?_⟩
  by_cases hE : lam = E₀
  · exact Or.inl (by rw [hE, Complex.ofReal_re])
  · have := hS.gap 1 lam _ hm h1 hE fun x _ hx ↦ ProductVacuum.one_le_card_excited _ hx
    rw [Complex.ofReal_re, Nat.cast_one, mul_one] at this
    exact Or.inr this

/-- **Undressing a gauge-invariant eigenstate**: a gauge-invariant eigenstate `Ψ` has a nonzero
component `φ` along the matter that is an eigenvector of the matrix of `H`, and the coefficients of
`S⁻¹ φ` are coefficients of a gauge-invariant state. So the Gauss law applies to `S⁻¹ φ`. -/
theorem exists_undressed
    (hS : ProductVacuum.IsSymmetricDressing (zeroFlux E N) (hamiltonianMatrix D hD Λ N plaq g2 β)
      δ (Matrix.piKronecker '' Set.range (gaugeMatrix D hD Λ N)) S E₀)
    {κM : V → Type*} (bM : ∀ v, Module.Basis (κM v) ℂ (MM v))
    {Ψ : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, RepBasis.Space fun k : ℕ ↦ Fin (k + 1))}
    (hΨ : Ψ ∈ truncatedStates E MM N)
    (hphys : Ψ ∈ (GaugeSystem.tensor Λ (fun _ : E ↦ (truncatedCoupling D hD N).gaugeLink)
      matter).physical) (hne : Ψ ≠ 0) {lam : ℂ}
    (h : gaugeHamiltonian D hD Λ N plaq g2 β matter Ψ = lam • Ψ) :
    ∃ φ : Config (fun _ : E ↦ TruncatedLabel N) → ℂ, φ ≠ 0 ∧
      hamiltonianMatrix D hD Λ N plaq g2 β *ᵥ φ = lam • φ ∧
      ∃ Ψ' ∈ (GaugeSystem.tensor Λ (fun _ : E ↦ (truncatedCoupling D hD N).gaugeLink)
        matter).physical, ∃ m : ∀ v, κM v, ∀ y, (S⁻¹.1 *ᵥ φ) y =
          (productBasis bM fun _ : E ↦ linkBasis).repr Ψ' (m, fun e ↦ (y e).toLabel) := by
  obtain ⟨Φ, rfl⟩ := hΨ
  have hΦ : Φ ≠ 0 := fun h0 ↦ hne (by rw [h0, map_zero])
  obtain ⟨m, hm⟩ := exists_matterComponent_ne_zero (Basis.piTensorProduct bM) hΦ
  refine ⟨_, hm, mulVec_matterComponent h ((Basis.piTensorProduct bM).coord m), _,
    GaugeSystem.mem_physical_of_commute _ matter (leftRight_linkBasis D hD Λ N)
      (configState_injective N) (A := S⁻¹.1)
      (fun g ↦ hS.commute_inv ⟨_, ⟨g, rfl⟩, rfl⟩) hphys, m, fun y ↦ ?_⟩
  rw [repr_lTensor_configState, matterComponent_lTensor]
  rfl

omit [DecidableEq V] [DecidableEq E] [Fintype V] in
/-- The excited links of a truncated configuration are those with `j_e ≠ 0`. -/
theorem excited_zeroFlux (y : Config fun _ : E ↦ TruncatedLabel N) :
    ProductVacuum.excited (zeroFlux E N) y = excitedLinks 0 fun e ↦ (y e).toLabel.1 := by
  ext e
  rw [ProductVacuum.mem_excited, mem_excitedLinks, ne_eq, eq_zeroFlux_iff]

end Eigenstates

/-! ### The mass gap -/

/-- The states of the pure theory with `j_e ≤ N/2` on every link. -/
abbrev pureTruncatedStates (V E : Type*) [Finite V] [Fintype E] [DecidableEq E] (N : ℕ) :
    Submodule ℂ (RepBasis.PureSpace (fun k : ℕ ↦ Fin (k + 1)) V E) :=
  truncatedStates E (fun _ : V ↦ Unit →₀ ℂ) N

variable (g2 β) in
/-- The Hamiltonian of the pure theory. -/
abbrev pureHamiltonian : Module.End ℂ (RepBasis.PureSpace (fun k : ℕ ↦ Fin (k + 1)) V E) :=
  gaugeHamiltonian D hD Λ N plaq g2 β fun _ ↦ Matter.trivial D (Module.End ℂ (Unit →₀ ℂ))

variable (g2 β) in
/-- **A gapped vacuum** `Ω` of the pure `SU(2)` theory with the spins cut off at `j ≤ N/2`: a
gauge-invariant ground state of energy `E₀`, unique up to a scalar among the truncated states, such
that every other energy is at least `E₀ + δ`, and at least `E₀ + δ·girth(Λ)` if it has a
gauge-invariant eigenstate. -/
structure IsGappedVacuum (δ E₀ : ℝ) (Ω : RepBasis.PureSpace (fun k : ℕ ↦ Fin (k + 1)) V E) :
    Prop where
  ne_zero : Ω ≠ 0
  /-- The spins of `Ω` are at most `N/2`. -/
  mem_truncatedStates : Ω ∈ pureTruncatedStates V E N
  /-- `Ω` is gauge invariant. -/
  mem_physical : Ω ∈ (RepBasis.pureSystem (truncatedCoupling D hD N) Λ).physical
  /-- `Ω` has energy `E₀`. -/
  apply_eq : pureHamiltonian D hD Λ N plaq g2 β Ω = (E₀ : ℂ) • Ω
  /-- The ground state is unique. -/
  exists_eq_smul : ∀ Ψ ∈ pureTruncatedStates V E N,
    pureHamiltonian D hD Λ N plaq g2 β Ψ = (E₀ : ℂ) • Ψ → ∃ c : ℂ, Ψ = c • Ω
  /-- All energies are real, and those other than `E₀` are at least `E₀ + δ`. -/
  gap : ∀ Ψ ∈ pureTruncatedStates V E N, Ψ ≠ 0 → ∀ lam : ℂ,
    pureHamiltonian D hD Λ N plaq g2 β Ψ = lam • Ψ →
      ∃ t : ℝ, lam = t ∧ (t = E₀ ∨ E₀ + δ ≤ t)
  /-- **The mass gap**: the energies other than `E₀` with a gauge-invariant eigenstate are at least
  `E₀ + δ·girth(Λ)`. -/
  mass_gap : ∀ Ψ ∈ pureTruncatedStates V E N,
    Ψ ∈ (RepBasis.pureSystem (truncatedCoupling D hD N) Λ).physical → Ψ ≠ 0 → ∀ lam : ℂ,
      pureHamiltonian D hD Λ N plaq g2 β Ψ = lam • Ψ →
        ∃ t : ℝ, lam = t ∧ (t = E₀ ∨ E₀ + δ * Λ.girth ≤ t)

variable (V) in
/-- The state without matter on the vertices. -/
def noMatter : ⨂[ℂ] _ : V, (Unit →₀ ℂ) :=
  Basis.piTensorProduct (fun _ : V ↦ Finsupp.basisSingleOne (R := ℂ) (ι := Unit)) fun _ ↦ ()

variable {D hD Λ N plaq} {δ E₀ : ℝ}
  {S : (Matrix (Config fun _ : E ↦ TruncatedLabel N) (Config fun _ : E ↦ TruncatedLabel N) ℂ)ˣ}

/-- **The dressed vacuum is a gapped vacuum of the pure theory.** -/
theorem isGappedVacuum_of_isSymmetricDressing
    (hSU : ∀ M ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ, ∃ g, D g = M)
    (hS : ProductVacuum.IsSymmetricDressing (zeroFlux E N) (hamiltonianMatrix D hD Λ N plaq g2 β)
      δ (Matrix.piKronecker '' Set.range (gaugeMatrix D hD Λ N)) S E₀) :
    IsGappedVacuum D hD Λ N plaq g2 β δ E₀
      ((configState E N).lTensor _ (noMatter V ⊗ₜ[ℂ] (S.1 *ᵥ Pi.single (zeroFlux E N) 1))) := by
  let b := Basis.piTensorProduct fun _ : V ↦ Finsupp.basisSingleOne (R := ℂ) (ι := Unit)
  have hψ : S.1 *ᵥ Pi.single (zeroFlux E N) 1 ≠ 0 := fun h' ↦ by
    have := hS.apply_vacuum
    rw [h'] at this
    exact zero_ne_one this
  have hm0 : noMatter V ≠ 0 := Module.Basis.ne_zero _ _
  refine ⟨?_, ⟨_, rfl⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    rw [LinearMap.lTensor_tmul, ← TensorProduct.tmul_zero (⨂[ℂ] _ : E, _) (noMatter V)] at h
    exact hψ (configState_injective N ((tmul_right_injective_of_ne_zero hm0 h).trans
      (map_zero _).symm))
  · refine (GaugeSystem.mem_physical_iff _ _).mpr fun g ↦ ?_
    refine (GaugeSystem.gauge_lTensor_configEmb _ _ (leftRight_linkBasis D hD Λ N) g _).trans ?_
    have h1 : (PiTensorProduct.map fun v ↦ ((Matter.trivial D
        (Module.End ℂ (Unit →₀ ℂ))).charge (g v) : Module.End ℂ (Unit →₀ ℂ))) (noMatter V) =
        noMatter V := by
      rw [noMatter, Basis.piTensorProduct_apply, PiTensorProduct.map_tprod]
      rfl
    rw [TensorProduct.map_tmul, h1, Matrix.mulVecLin_apply, hS.mulVec_dressed ⟨_, ⟨g, rfl⟩, rfl⟩
      (fixesVacuum_gaugeMatrix D hD Λ N g).piKronecker_mulVec_vacuum]
  · rw [pureHamiltonian, gaugeHamiltonian_lTensor_configState, LinearMap.lTensor_tmul,
      Matrix.mulVecLin_apply, hS.mulVec_eq, TensorProduct.tmul_smul, map_smul]
  · rintro _ ⟨Φ, rfl⟩ h
    refine ⟨matterComponent (b.coord fun _ ↦ ()) Φ (zeroFlux E N), ?_⟩
    rw [← map_smul, ← TensorProduct.tmul_smul,
      ← hS.eq_smul _ (mulVec_matterComponent h (b.coord fun _ ↦ ()))]
    congr 1
    rw [← sub_eq_zero]
    by_contra hne
    obtain ⟨m, hm⟩ := exists_matterComponent_ne_zero b hne
    refine hm ?_
    obtain rfl : m = fun _ ↦ () := rfl
    have h2 : b.coord (fun _ ↦ ()) (noMatter V) = 1 := by
      simp [noMatter, b]
    rw [map_sub, matterComponent_tmul, h2, one_smul, sub_self]
  · exact fun Ψ hΨ hne lam h ↦ exists_eq_ofReal_of_mem_truncatedStates hS
      (fun _ ↦ Finsupp.basisSingleOne) hΨ hne h
  · intro Ψ hΨ hphys hne lam h
    obtain ⟨t, rfl, ht⟩ := exists_eq_ofReal_of_mem_truncatedStates hS
      (fun _ ↦ Finsupp.basisSingleOne) hΨ hne h
    refine ⟨t, rfl, or_iff_not_imp_left.mpr fun htE ↦ ?_⟩
    obtain ⟨φ, hφ, hφH, Ψ', hΨ', m, hrepr⟩ := exists_undressed hS
      (fun _ : V ↦ Finsupp.basisSingleOne (ι := Unit)) hΨ hphys hne h
    have key := hS.gap Λ.girth t φ hφ hφH (fun h' ↦ htE (Complex.ofReal_injective h'))
      fun y hy hyo ↦ by
        rw [hrepr] at hy
        rw [excited_zeroFlux]
        refine RepBasis.girth_le_card_excitedLinks_of_repr_ne_zero _ Λ blockBasis
          (isTrivialLabel_irrep hSU) hΨ' hy ?_
        by_contra! hall
        exact hyo (funext fun e ↦ eq_zeroFlux_iff.mpr (hall e))
    rwa [Complex.ofReal_re, Complex.ofReal_re] at key

variable (D hD Λ N plaq)

/-- **The mass gap of `SU(2)` lattice gauge theory at strong coupling**, with the magnetic term and
with the spins cut off at `j ≤ N/2`, on any finite lattice. If the plaquettes have at least one and
at most `k` links, every link lies in at most `d` plaquettes, and
`4 e |β| (5/2)^k d (k + 1) ≤ (3/8) g²`, the Hamiltonian
`H = (g²/2) Σ_e j_e(j_e + 1) + β Σ_p (Tr U_p + Tr U_p†)` has a unique ground state, which is gauge
invariant, and every other energy with a gauge-invariant eigenstate is higher by at least
`δ·girth(Λ)`, `δ = (3/8) g² - 4 e |β| (5/2)^k d ≥ (3/8) g² k/(k + 1)`. The bounds do not depend on
the size of the lattice or on `N`. -/
theorem exists_isGappedVacuum (hSU : ∀ M ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ, ∃ g, D g = M)
    (hg : 0 < g2) (h0 : ∀ p, (plaq p).2.length ≠ 0) (hk : ∀ p, (plaq p).2.length ≤ k)
    (hk1 : 1 ≤ k) (hd : ∀ e, (Finset.univ.filter fun p ↦ e ∈ (plaq p).2.links).card ≤ d)
    (hstrong : 4 * Real.exp 1 * |β| * (5 / 2) ^ k * d * (k + 1) ≤ g2 / 2 * (3 / 4)) :
    ∃ E₀ Ω, IsGappedVacuum D hD Λ N plaq g2 β (linkGap g2 β k d) E₀ Ω := by
  obtain ⟨S, E₀, hS⟩ := exists_isSymmetricDressing D hD Λ N plaq hg h0 hk hk1 hd hstrong
  exact ⟨E₀, _, isGappedVacuum_of_isSymmetricDressing hSU hS⟩

end Untruncated

end SU2Lattice

end LGT

end
