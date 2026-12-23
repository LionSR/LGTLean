/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.HypercubicTorusConnected
import LGTLean.Models.SU2Lattice.Confinement
import LGTLean.Models.SU2Lattice.StaticString
import LGTLean.Net.MinMaxValue

/-!
# Mass gap and confinement of `SU(2)` at strong coupling, with all spins

The Kogut–Susskind Hamiltonian of pure `SU(2)` lattice gauge theory with all spins on the links,

  `H = (g²/2) Σ_e j_e(j_e + 1) + β Σ_p (Tr U_p + Tr U_p†)`,

acts on the finitely supported wave functions, the finite linear combinations of the product states
of the orthonormal basis `|j m n⟩`. An eigenfunction need not have finite support, so the low
spectrum of `H` is expressed by its min–max values `ManyBody.minMaxValueOn`: the value at level zero
is the infimum of `⟨Ψ, H Ψ⟩` over unit vectors, and the value at level one is the second min–max
value.

On a finite lattice whose plaquettes have between one and `k` links, with every link in at most `d`
plaquettes, and for `4 e |β| (5/2)^k d (k + 1) ≤ (3/8) g²`, put
`δ = (3/8) g² - 4 e |β| (5/2)^k d > 0` and let `E₀` be the infimum of the quadratic form on the unit
vectors of all states. This file proves

* `E₀` is also the infimum on the gauge-invariant states;
* the second min–max value on the gauge-invariant states is at least `E₀ + δ·girth(Λ)`;
* the infimum on the gauge-invariant states with static charges of half-integer spin at `x` and `y`
  is at least `E₀ + δ·dist(x, y)`.

These are the bounds of `LGT.SU2Lattice.Untruncated.massGap_and_linearConfinement` with the same
constant under the same condition, without the cutoff.

**The proof.** The states of a finite-dimensional trial space have spins at most `N/2` for some `N`.
On these states the quadratic form of `H` is that of a matrix, in which the Wilson loops are
replaced by their compressions to the configurations with `j_e ≤ N/2`. For a plaquette that follows
a link twice this is not the Wilson loop of the truncated link variables, but the compressions have
the properties used for the dressing of the vacuum: support on the links of the plaquette, column
sums at most `(5/2)^k`, gauge invariance and hermiticity
(`LGT.SU2Lattice.Untruncated.IsLoopFamily`). So `LGTLean/Models/SU2Lattice/VacuumDressing.lean`
applies for every `N` with the same constants. A gauge transformation does not mix spins, so the
matrix preserves the gauge-invariant states.

The quadratic form of `H` is bounded below
(`LGT.SU2Lattice.Untruncated.neg_le_of_mem_minMaxBoundsOn`). The min–max values with charges are
taken for an inner product of the charges with an orthonormal product basis: the statement is for
every basis of the spaces of the charges, in particular for one in which the representation matrices
are unitary.

The lattice spacing is fixed and the coupling is strong: this is not the mass gap of the continuum
theory.

**Scope restriction (finite lattice, min–max values):** the source works on the infinite lattice, at
order zero in the magnetic term; the spectrum of the self-adjoint operator defined by `H` is
expressed by min–max values. See `docs/paper-gaps/zcr16_su2_mass_gap_confinement.tex`.

Source of the Hamiltonian: arXiv:1503.02312v2, `KS_Ham`, with `β = -1/(2g²)`; of the strong-coupling
picture: lines 1075–1157. The bounds with the magnetic term are ours.

## Main definitions

* `LGT.SU2Lattice.Untruncated.vacuumEnergy` — the infimum `E₀` of the spectrum of the pure theory.

## Main results

* `LGT.SU2Lattice.Untruncated.neg_le_of_mem_minMaxBoundsOn` — `H` is bounded below.
* `LGT.SU2Lattice.Untruncated.minMaxValueOn_physical_zero_eq`,
  `LGT.SU2Lattice.Untruncated.add_girth_le_minMaxValueOn`,
  `LGT.SU2Lattice.Untruncated.add_dist_le_minMaxValueOn_static` — the three statements.
* `LGT.SU2Lattice.Untruncated.hypercubic_untruncated`,
  `LGT.SU2Lattice.Untruncated.hypercubic_untruncated_kogutSusskind` — on the hypercubic torus, for a
  general plaquette coupling and for `β = -1/(2g²)`.
-/

open ManyBody
open scoped TensorProduct Matrix

noncomputable section

namespace LGT

namespace SU2Lattice

namespace Untruncated

open SU2Irreps

variable {G : Type*} [Group G] {D : G →* Matrix (Fin 2) (Fin 2) ℂ} (hD : ∀ g, (D g).det = 1)
  {V E P : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] [Fintype P]
  {Λ : Lattice V E} (N : ℕ) (plaq : P → Σ x : V, Λ.Path x x) (g2 β : ℝ)

/-! ### The compression to the states with `j_e ≤ N/2` -/

/-- The matrices of the compressions of the Wilson loops with all spins form a loop family. -/
theorem isLoopFamily_normCoupling :
    IsLoopFamily D hD Λ N fun _ p ↦ loopMatrix D Λ (normCoupling D hD) N p :=
  isLoopFamily_loopMatrix D hD Λ N (isColumnBounded_normCoupling_U hD)
    (isColumnBounded_normCoupling_Urev hD) (isAdjointPair_normCoupling_U D hD)

/-- **The matrix of the compression of the Hamiltonian with all spins** to the configurations with
`j_e ≤ N/2`. -/
abbrev compressedHamiltonian : ConfigMatrix E N :=
  loopHamiltonian (fun _ p ↦ loopMatrix D Λ (normCoupling D hD) N p) plaq g2 β

section Matter

variable {MM : V → Type*} [∀ v, AddCommGroup (MM v)] [∀ v, Module ℂ (MM v)]
  (matter : ∀ v, Matter D (Module.End ℂ (MM v)))
  {κM : V → Type*} (bM : ∀ v, Module.Basis (κM v) ℂ (MM v))

omit [DecidableEq V] [Fintype V] in
/-- The coefficients of the state of a function on the configurations are the function. -/
theorem lTensor_configCoord_configState
    (Φ : (⨂[ℂ] v, MM v) ⊗[ℂ] (Config (fun _ : E ↦ TruncatedLabel N) → ℂ)) :
    (configCoord (fun _ : E ↦ linkBasis) fun _ ↦ TruncatedLabel.toLabel).lTensor (⨂[ℂ] v, MM v)
      ((configState E N).lTensor (⨂[ℂ] v, MM v) Φ) = Φ := by
  have h : (configCoord (fun _ : E ↦ linkBasis) fun _ ↦ TruncatedLabel.toLabel) ∘ₗ
      configState E N = LinearMap.id := LinearMap.ext fun f ↦
    configCoord_configEmb (fun _ : E ↦ linkBasis) (fun _ ↦ TruncatedLabel.toLabel_injective) f
  exact (LinearMap.lTensor_comp_apply _ _ _ Φ).symm.trans
    (by rw [h, LinearMap.lTensor_id, LinearMap.id_apply])

/-- The compression of the Hamiltonian is its matrix. -/
theorem configCoord_gaugeHamiltonian
    (Φ : (⨂[ℂ] v, MM v) ⊗[ℂ] (Config (fun _ : E ↦ TruncatedLabel N) → ℂ)) :
    (configCoord (fun _ : E ↦ linkBasis) fun _ ↦ TruncatedLabel.toLabel).lTensor (⨂[ℂ] v, MM v)
        (gaugeHamiltonian (normCoupling D hD) Λ plaq g2 β matter
          ((configState E N).lTensor (⨂[ℂ] v, MM v) Φ)) =
      (compressedHamiltonian hD N plaq g2 β).mulVecLin.lTensor (⨂[ℂ] v, MM v) Φ := by
  rw [gaugeHamiltonian_eq, lTensor_loopHamiltonian, LinearMap.add_apply, LinearMap.add_apply,
    electric_lTensor_configState, LinearMap.sum_apply, LinearMap.sum_apply, map_add, map_sum,
    lTensor_configCoord_configState]
  simp only [LinearMap.smul_apply, LinearMap.add_apply, map_smul, map_add,
    configCoord_wilsonLoop_lTensor_configState]

/-- The orthonormal basis of the states with `j_e ≤ N/2`. -/
abbrev compressedBasis : Module.Basis ((∀ v, κM v) × Config fun _ : E ↦ TruncatedLabel N) ℂ
    ((⨂[ℂ] v, MM v) ⊗[ℂ] (Config (fun _ : E ↦ TruncatedLabel N) → ℂ)) :=
  (Basis.piTensorProduct bM).tensorProduct (Pi.basisFun ℂ _)

/-- **The quadratic form of the Hamiltonian on the states with `j_e ≤ N/2`** is that of its
matrix. -/
theorem basisInner_gaugeHamiltonian
    (Φ Φ' : (⨂[ℂ] v, MM v) ⊗[ℂ] (Config (fun _ : E ↦ TruncatedLabel N) → ℂ)) :
    basisInner (productBasis bM fun _ : E ↦ linkBasis)
        ((configState E N).lTensor (⨂[ℂ] v, MM v) Φ)
        (gaugeHamiltonian (normCoupling D hD) Λ plaq g2 β matter
          ((configState E N).lTensor (⨂[ℂ] v, MM v) Φ')) =
      basisInner (compressedBasis N bM) Φ
        ((compressedHamiltonian hD N plaq g2 β).mulVecLin.lTensor (⨂[ℂ] v, MM v) Φ') := by
  rw [← configCoord_gaugeHamiltonian]
  exact basisInner_lTensor_configEmb (fun _ : E ↦ linkBasis) (Basis.piTensorProduct bM) Φ _

omit [DecidableEq V] in
/-- The states with `j_e ≤ N/2` are embedded isometrically. -/
theorem basisInner_lTensor_configState
    (Φ Φ' : (⨂[ℂ] v, MM v) ⊗[ℂ] (Config (fun _ : E ↦ TruncatedLabel N) → ℂ)) :
    basisInner (productBasis bM fun _ : E ↦ linkBasis)
        ((configState E N).lTensor (⨂[ℂ] v, MM v) Φ)
        ((configState E N).lTensor (⨂[ℂ] v, MM v) Φ') = basisInner (compressedBasis N bM) Φ Φ' := by
  exact (basisInner_lTensor_configEmb (fun _ : E ↦ linkBasis) (Basis.piTensorProduct bM) Φ
    _).trans (congrArg _ (lTensor_configCoord_configState N Φ'))

omit [DecidableEq V] in
/-- The matrix of the Hamiltonian is symmetric for the inner product. -/
theorem isAdjointPair_lTensor_mulVecLin {H : ConfigMatrix E N} (hH : H.IsHermitian) :
    IsAdjointPair (compressedBasis N bM) (H.mulVecLin.lTensor (⨂[ℂ] v, MM v))
      (H.mulVecLin.lTensor (⨂[ℂ] v, MM v)) := by
  classical
  rw [isAdjointPair_iff]
  rintro ⟨m, y⟩ ⟨m', y'⟩
  rw [Module.Basis.tensorProduct_apply', Module.Basis.tensorProduct_apply',
    LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, Module.Basis.tensorProduct_repr_tmul_apply,
    Module.Basis.tensorProduct_repr_tmul_apply, Module.Basis.repr_self, Module.Basis.repr_self,
    Finsupp.single_apply, Finsupp.single_apply]
  simp only [Pi.basisFun_repr, Pi.basisFun_apply, Matrix.mulVecLin_apply, Matrix.mulVec_single_one,
    Matrix.col_apply, smul_eq_mul]
  have h := congrFun (congrFun hH.eq y) y'
  rw [Matrix.conjTranspose_apply] at h
  by_cases hm : m = m'
  · simp [hm, ← h]
  · simp [hm, Ne.symm hm]

omit [DecidableEq V] [Fintype V] in
/-- **A finite-dimensional space of states has spins at most `N/2` for some `N`.** -/
theorem exists_le_truncatedStates
    (W : Submodule ℂ ((⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, RepBasis.Space fun k : ℕ ↦ Fin (k + 1))))
    [Finite V] [Module.Finite ℂ W] : ∃ N, W ≤ truncatedStates E MM N := by
  classical
  obtain ⟨t, ht⟩ := Module.Finite.iff_fg.mp ‹Module.Finite ℂ W›
  let bM := fun v ↦ Module.Free.chooseBasis ℂ (MM v)
  let B := productBasis bM fun _ : E ↦ linkBasis
  refine ⟨t.sup fun Ψ ↦ (B.repr Ψ).support.sup fun p ↦ Finset.univ.sup fun e ↦ (p.2 e).1, ?_⟩
  rw [← ht, Submodule.span_le]
  intro Ψ hΨ
  refine (mem_truncatedStates_iff bM).mpr fun m k h e ↦ ?_
  refine le_trans ?_ (Finset.le_sup (f := fun Ψ ↦ (B.repr Ψ).support.sup
    fun p ↦ Finset.univ.sup fun e ↦ (p.2 e).1) hΨ)
  refine le_trans ?_ (Finset.le_sup (f := fun p ↦ Finset.univ.sup fun e ↦ (p.2 e).1)
    (Finsupp.mem_support_iff.mpr h : (m, k) ∈ (B.repr Ψ).support))
  exact Finset.le_sup (f := fun e ↦ (k e).1) (Finset.mem_univ e)

variable {N plaq g2 β matter bM} in
/-- **Eigenvectors from a Rayleigh bound**: a Rayleigh bound `e` of the Hamiltonian with all spins
at level `n`, on a subspace `L` that is invariant under the matrices of the Hamiltonian, gives for
some cutoff `N` a number `n + 1` of independent eigenvectors in `L` of the matrix, with real
eigenvalues at most `e`. -/
theorem exists_eigenvectors_of_mem_minMaxBoundsOn [∀ v, Finite (κM v)]
    {L : Submodule ℂ ((⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, RepBasis.Space fun k : ℕ ↦ Fin (k + 1)))}
    (hL : ∀ N Φ, (configState E N).lTensor (⨂[ℂ] v, MM v) Φ ∈ L →
      (configState E N).lTensor (⨂[ℂ] v, MM v)
        ((compressedHamiltonian hD N plaq g2 β).mulVecLin.lTensor (⨂[ℂ] v, MM v) Φ) ∈ L)
    {n : ℕ} {e : ℝ} (he : e ∈ minMaxBoundsOn (productBasis bM fun _ : E ↦ linkBasis)
      (gaugeHamiltonian (normCoupling D hD) Λ plaq g2 β matter) L n) :
    ∃ (N : ℕ) (Φ : Fin (n + 1) →
        (⨂[ℂ] v, MM v) ⊗[ℂ] (Config (fun _ : E ↦ TruncatedLabel N) → ℂ)),
      LinearIndependent ℂ Φ ∧ ∀ i, (configState E N).lTensor (⨂[ℂ] v, MM v) (Φ i) ∈ L ∧
        ∃ t : ℝ, (compressedHamiltonian hD N plaq g2 β).mulVecLin.lTensor (⨂[ℂ] v, MM v) (Φ i) =
          (t : ℂ) • Φ i ∧ t ≤ e := by
  obtain ⟨W, hWL, hW, hb⟩ := he
  have : Module.Finite ℂ W := Module.finite_of_finrank_pos (by omega)
  obtain ⟨N, hN⟩ := exists_le_truncatedStates W
  have h := mem_minMaxBoundsOn_of_le_range
    (lTensor_injective_of_injective (configState_injective N))
    (basisInner_lTensor_configState N bM) (basisInner_gaugeHamiltonian hD N plaq g2 β matter bM)
    hWL hW hN hb
  exact ⟨N, ManyBody.exists_eigenvectors_of_mem_minMaxBoundsOn (isAdjointPair_lTensor_mulVecLin N bM
    ((isLoopFamily_normCoupling hD N).isHermitian plaq g2 β)) (fun Φ ↦ hL N Φ) h⟩

variable {plaq g2 β matter bM} {k : ℕ}

/-- **The Hamiltonian with all spins is bounded below** by `-2 |β| (5/2)^k` for every plaquette, for
any matter. -/
theorem neg_le_of_mem_minMaxBoundsOn [∀ v, Finite (κM v)] (hg : 0 ≤ g2)
    (h0 : ∀ p, (plaq p).2.length ≠ 0) (hk : ∀ p, (plaq p).2.length ≤ k)
    {L : Submodule ℂ ((⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, RepBasis.Space fun k : ℕ ↦ Fin (k + 1)))}
    {n : ℕ} {e : ℝ} (he : e ∈ minMaxBoundsOn (productBasis bM fun _ : E ↦ linkBasis)
      (gaugeHamiltonian (normCoupling D hD) Λ plaq g2 β matter) L n) :
    -(2 * |β| * (5 / 2) ^ k * Fintype.card P) ≤ e := by
  obtain ⟨N, Φ, hΦ, h⟩ := exists_eigenvectors_of_mem_minMaxBoundsOn hD
    (fun _ _ _ ↦ Submodule.mem_top) (minMaxBoundsOn_mono le_top he)
  obtain ⟨-, t, ht, hte⟩ := h 0
  obtain ⟨m, hm⟩ := exists_matterComponent_ne_zero (Module.Free.chooseBasis ℂ _) (hΦ.ne_zero 0)
  exact ((isLoopFamily_normCoupling hD N).neg_le_of_mulVec_eq hg h0 hk hm
    (mulVec_matterComponent ht _)).trans hte

theorem bddBelow_minMaxBoundsOn [∀ v, Finite (κM v)] (hg : 0 ≤ g2)
    (h0 : ∀ p, (plaq p).2.length ≠ 0) (hk : ∀ p, (plaq p).2.length ≤ k)
    (L : Submodule ℂ ((⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, RepBasis.Space fun k : ℕ ↦ Fin (k + 1))))
    (n : ℕ) : BddBelow (minMaxBoundsOn (productBasis bM fun _ : E ↦ linkBasis)
      (gaugeHamiltonian (normCoupling D hD) Λ plaq g2 β matter) L n) :=
  ⟨_, fun _ he ↦ neg_le_of_mem_minMaxBoundsOn hD hg h0 hk he⟩

/-- The matrix of the Hamiltonian preserves the gauge-invariant states. -/
theorem compressedHamiltonian_mem_physical (N : ℕ)
    (Φ : (⨂[ℂ] v, MM v) ⊗[ℂ] (Config (fun _ : E ↦ TruncatedLabel N) → ℂ))
    (hΦ : (configState E N).lTensor (⨂[ℂ] v, MM v) Φ ∈
      (GaugeSystem.tensor Λ (fun _ : E ↦ (normCoupling D hD).gaugeLink) matter).physical) :
    (configState E N).lTensor (⨂[ℂ] v, MM v)
        ((compressedHamiltonian hD N plaq g2 β).mulVecLin.lTensor (⨂[ℂ] v, MM v) Φ) ∈
      (GaugeSystem.tensor Λ (fun _ : E ↦ (normCoupling D hD).gaugeLink) matter).physical :=
  GaugeSystem.mem_physical_of_commute _ matter
    (leftRight_linkBasis_coupling D hD Λ N (normCoupling D hD)) (configState_injective N)
    ((isLoopFamily_normCoupling hD N).commute_loopHamiltonian plaq g2 β) hΦ

end Matter

/-! ### The pure theory -/

variable {plaq} {k d : ℕ}

variable (plaq) in
/-- **The vacuum energy** `E₀`: the infimum of the quadratic form of the pure Hamiltonian with all
spins on the unit vectors among the finitely supported wave functions. -/
def vacuumEnergy : ℝ :=
  minMaxValueOn (pureBasis V E) (pureHamiltonian (normCoupling D hD) Λ plaq g2 β) ⊤ 0

variable {g2 β}

section Dressing

variable {N} {δ E₁ : ℝ} {S : (ConfigMatrix E N)ˣ}

/-- The energy of the dressed vacuum at a cutoff `N` is a Rayleigh bound on the gauge-invariant
states. -/
theorem IsGaugeDressing.mem_minMaxBoundsOn_physical
    (hS : IsGaugeDressing D hD Λ N (compressedHamiltonian hD N plaq g2 β) δ S E₁) :
    E₁ ∈ minMaxBoundsOn (pureBasis V E) (pureHamiltonian (normCoupling D hD) Λ plaq g2 β)
      (pureTheory D hD Λ).physical 0 := by
  refine mem_minMaxBoundsOn_zero (hS.dressed_mem_physical _) (fun h ↦ ?_) ?_
  · rw [LinearMap.lTensor_tmul, ← TensorProduct.tmul_zero (⨂[ℂ] _ : E, _) (noMatter V)] at h
    exact hS.dressed_ne_zero (configState_injective N
      ((tmul_right_injective_of_ne_zero noMatter_ne_zero h).trans (map_zero _).symm))
  · refine (basisInner_gaugeHamiltonian hD N plaq g2 β _
      (fun _ : V ↦ Finsupp.basisSingleOne (ι := Unit)) _ _).trans ?_
    rw [LinearMap.lTensor_tmul, Matrix.mulVecLin_apply, hS.mulVec_eq, TensorProduct.tmul_smul,
      map_smul, smul_eq_mul]
    exact congrArg (_ * ·) (basisInner_lTensor_configState N
      (fun _ : V ↦ Finsupp.basisSingleOne (ι := Unit)) _ _).symm

end Dressing

variable (hg : 0 < g2) (h0 : ∀ p, (plaq p).2.length ≠ 0) (hk : ∀ p, (plaq p).2.length ≤ k)
  (hk1 : 1 ≤ k) (hd : ∀ e, (Finset.univ.filter fun p ↦ e ∈ (plaq p).2.links).card ≤ d)
  (hstrong : 4 * Real.exp 1 * |β| * (5 / 2) ^ k * d * (k + 1) ≤ g2 / 2 * (3 / 4))

include hg h0 hk hk1 hd hstrong

/-- At every cutoff the vacuum has a dressing whose energy is at least the vacuum energy with all
spins. -/
theorem exists_isGaugeDressing_compressedHamiltonian (N : ℕ) :
    ∃ S E₁, IsGaugeDressing D hD Λ N (compressedHamiltonian hD N plaq g2 β) (linkGap g2 β k d) S
      E₁ ∧ vacuumEnergy hD plaq g2 β ≤ E₁ := by
  obtain ⟨S, E₁, hS⟩ := (isLoopFamily_normCoupling hD N).exists_isGaugeDressing hg h0 hk hk1 hd
    hstrong
  exact ⟨S, E₁, hS, csInf_le (bddBelow_minMaxBoundsOn hD hg.le h0 hk _ _)
    (minMaxBoundsOn_mono le_top hS.mem_minMaxBoundsOn_physical)⟩

/-- **The vacuum energy is attained on the gauge-invariant states**: the infimum of the spectrum on
all states is the infimum on the gauge-invariant states. -/
theorem minMaxValueOn_physical_zero_eq :
    minMaxValueOn (pureBasis V E) (pureHamiltonian (normCoupling D hD) Λ plaq g2 β)
      (pureTheory D hD Λ).physical 0 = vacuumEnergy hD plaq g2 β := by
  have hbdd := fun L ↦ bddBelow_minMaxBoundsOn (matter := fun _ : V ↦ Matter.trivial D _)
    (bM := fun _ ↦ Finsupp.basisSingleOne (ι := Unit)) hD hg.le h0 hk (β := β) L 0
  obtain ⟨S, E₁, hS, -⟩ := exists_isGaugeDressing_compressedHamiltonian hD hg h0 hk hk1 hd
    hstrong 0
  have hmem := hS.mem_minMaxBoundsOn_physical
  refine le_antisymm (le_csInf ⟨_, minMaxBoundsOn_mono le_top hmem⟩ fun e he ↦ ?_)
    (csInf_le_csInf (hbdd _) ⟨_, hmem⟩ (minMaxBoundsOn_mono le_top))
  obtain ⟨N, Φ, hΦ, h⟩ := exists_eigenvectors_of_mem_minMaxBoundsOn hD
    (fun _ _ _ ↦ Submodule.mem_top) he
  obtain ⟨-, t, ht, hte⟩ := h 0
  obtain ⟨S, E₁, hS, -⟩ := exists_isGaugeDressing_compressedHamiltonian hD hg h0 hk hk1 hd
    hstrong N
  have hδ : 0 ≤ linkGap g2 β k d :=
    (by positivity : 0 ≤ g2 / 2 * (3 / 4) * ((k : ℝ) / (k + 1))).trans (le_linkGap hstrong)
  refine (csInf_le (hbdd _) hS.mem_minMaxBoundsOn_physical).trans (le_trans ?_ hte)
  rcases hS.eq_or_add_le (hΦ.ne_zero 0) ht with rfl | h'
  · exact le_rfl
  · linarith

/-- **The mass gap with all spins, for the Rayleigh bounds**: the largest Rayleigh quotient on a
two-dimensional space of gauge-invariant states is at least `E₀ + δ·girth(Λ)`. -/
theorem add_girth_le_of_mem_minMaxBoundsOn
    (hSU : ∀ M ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ, ∃ g, D g = M) {e : ℝ}
    (he : e ∈ minMaxBoundsOn (pureBasis V E) (pureHamiltonian (normCoupling D hD) Λ plaq g2 β)
      (pureTheory D hD Λ).physical 1) :
    vacuumEnergy hD plaq g2 β + linkGap g2 β k d * Λ.girth ≤ e := by
  obtain ⟨N, Φ, hΦ, h⟩ := exists_eigenvectors_of_mem_minMaxBoundsOn hD
    (fun N Φ ↦ compressedHamiltonian_mem_physical hD N Φ) he
  obtain ⟨S, E₁, hS, hE⟩ := exists_isGaugeDressing_compressedHamiltonian hD hg h0 hk hk1 hd
    hstrong N
  have key : ∀ i, vacuumEnergy hD plaq g2 β + linkGap g2 β k d * Λ.girth ≤ e ∨
      (compressedHamiltonian hD N plaq g2 β).mulVecLin.lTensor _ (Φ i) = (E₁ : ℂ) • Φ i := by
    intro i
    obtain ⟨hphys, t, ht, hte⟩ := h i
    rcases hS.eq_or_girth_le _ hSU hphys (hΦ.ne_zero i) ht with rfl | h'
    · exact Or.inr ht
    · exact Or.inl (by linarith)
  rcases key 0 with h1 | h1
  · exact h1
  rcases key 1 with h2 | h2
  · exact h2
  obtain ⟨a, ha⟩ := hS.exists_eq_smul h1
  obtain ⟨b, hb⟩ := hS.exists_eq_smul h2
  have h3 := (LinearIndependent.pair_iff.mp (?_ : LinearIndependent ℂ ![Φ 0, Φ 1])) b (-a) (by
    rw [ha, hb, smul_smul, smul_smul, ← add_smul]
    ring_nf
    exact zero_smul _ _)
  · exact absurd (by rw [hb, h3.1, zero_smul]) (hΦ.ne_zero 1)
  · convert hΦ using 1
    funext i
    fin_cases i <;> rfl

/-- **The mass gap with all spins**: on a finite lattice with a cycle `p`, a closed path of positive
length that follows no link twice, the second min–max value of the Hamiltonian on the
gauge-invariant states is at least `E₀ + δ·girth(Λ)`. -/
theorem add_girth_le_minMaxValueOn
    (hSU : ∀ M ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ, ∃ g, D g = M) {x : V} (p : Λ.Path x x)
    (hp : p.links.card = p.length) (hp0 : p.length ≠ 0) :
    vacuumEnergy hD plaq g2 β + linkGap g2 β k d * Λ.girth ≤
      minMaxValueOn (pureBasis V E) (pureHamiltonian (normCoupling D hD) Λ plaq g2 β)
        (pureTheory D hD Λ).physical 1 := by
  refine le_csInf ?_ fun e he ↦
    add_girth_le_of_mem_minMaxBoundsOn hD hg h0 hk hk1 hd hstrong hSU he
  -- the vacuum and the Wilson loop of `p` on it are eigenvectors of the electric term
  have hloop := pure_wilsonLoop_vacuum_ne_zero D hD Λ p hp
  have hvac : pureVacuum V E ≠ 0 := fun h ↦ hloop (by rw [h, map_zero])
  have hind : LinearIndependent ℂ
      ![pureVacuum V E, (pureTheory D hD Λ).wilsonLoop p (pureVacuum V E)] := by
    refine (LinearIndependent.pair_iff' hvac).mpr fun a ha ↦ hloop ?_
    have h1 := pure_electric_wilsonLoop_vacuum D hD Λ (1 : ℂ) p hp
    rw [← ha, map_smul, pure_electric_vacuum, smul_zero, ha] at h1
    refine (smul_eq_zero.mp h1.symm).resolve_left ?_
    exact mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr hp0)
  refine minMaxBoundsOn_nonempty (W := Submodule.span ℂ (Set.range
    ![pureVacuum V E, (pureTheory D hD Λ).wilsonLoop p (pureVacuum V E)])) ?_ ?_
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact pureVacuum_mem_physical D hD Λ
    · exact pure_wilsonLoop_vacuum_mem_physical D hD Λ p
  · rw [finrank_span_eq_card hind, Fintype.card_fin]

/-! ### Static charges -/

/-- **Linear confinement with all spins, for the Rayleigh bounds**: with a static charge of
half-integer spin at `x` and charges of integer spin at the vertices other than `x` and `y`, every
Rayleigh quotient of a gauge-invariant state is at least `E₀ + δ R`, if every path from `x` to `y`
has at least `R` links. -/
theorem add_dist_le_of_mem_minMaxBoundsOn_static
    (hSU : ∀ M ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ, ∃ g, D g = M) {q : V → ℕ} {x y : V}
    (hx : Odd (q x)) (hv : ∀ v, v ≠ x → v ≠ y → Even (q v)) {R : ℕ}
    (hR : ∀ p : Λ.Path x y, R ≤ p.length) {κM : V → Type*} [∀ v, Finite (κM v)]
    (bM : ∀ v, Module.Basis (κM v) ℂ (Fin (q v + 1) → ℂ)) {n : ℕ} {e : ℝ}
    (he : e ∈ minMaxBoundsOn (productBasis bM fun _ : E ↦ linkBasis)
      (staticHamiltonian Λ plaq g2 β (normCoupling D hD) q)
      (staticSystem D (normCoupling D hD) Λ q).physical n) :
    vacuumEnergy hD plaq g2 β + linkGap g2 β k d * R ≤ e := by
  obtain ⟨z, hz⟩ := exists_eq_neg_one hSU
  obtain ⟨N, Φ, hΦ, h⟩ := exists_eigenvectors_of_mem_minMaxBoundsOn hD
    (fun N Φ ↦ compressedHamiltonian_mem_physical hD N Φ) he
  obtain ⟨S, E₁, hS, hE⟩ := exists_isGaugeDressing_compressedHamiltonian hD hg h0 hk hk1 hd
    hstrong N
  obtain ⟨hphys, t, ht, hte⟩ := h 0
  have := hS.dist_le _ ((by positivity : 0 ≤ g2 / 2 * (3 / 4) * ((k : ℝ) / (k + 1))).trans
    (le_linkGap hstrong)) hz hx hv hR hphys (hΦ.ne_zero 0) ht
  linarith

/-- **Linear confinement with all spins**: the infimum of the spectrum on the gauge-invariant states
with a static charge of half-integer spin at `x` and charges of integer spin at the vertices other
than `x` and `y` is at least `E₀ + δ R`, if every path from `x` to `y` has at least `R` links and
there is a nonzero gauge-invariant state. The inner product is that of any basis of the spaces of
the charges. -/
theorem add_dist_le_minMaxValueOn_static
    (hSU : ∀ M ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ, ∃ g, D g = M) {q : V → ℕ} {x y : V}
    (hx : Odd (q x)) (hv : ∀ v, v ≠ x → v ≠ y → Even (q v)) {R : ℕ}
    (hR : ∀ p : Λ.Path x y, R ≤ p.length) {κM : V → Type*} [∀ v, Finite (κM v)]
    (bM : ∀ v, Module.Basis (κM v) ℂ (Fin (q v + 1) → ℂ))
    (hne : (staticSystem D (normCoupling D hD) Λ q).physical ≠ ⊥) :
    vacuumEnergy hD plaq g2 β + linkGap g2 β k d * R ≤
      minMaxValueOn (productBasis bM fun _ : E ↦ linkBasis)
        (staticHamiltonian Λ plaq g2 β (normCoupling D hD) q)
        (staticSystem D (normCoupling D hD) Λ q).physical 0 := by
  obtain ⟨Ψ, hΨ, hΨ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  exact le_csInf (minMaxBoundsOn_nonempty ((Submodule.span_singleton_le_iff_mem _ _).mpr hΨ)
    (finrank_span_singleton hΨ0)) fun e he ↦
      add_dist_le_of_mem_minMaxBoundsOn_static hD hg h0 hk hk1 hd hstrong hSU hx hv hR bM he

/-! ### The hypercubic torus -/

omit hg h0 hk hk1 hd hstrong

section Hypercubic

variable {L n : ℕ} [NeZero L]

/-- **Mass gap and linear confinement of `SU(2)` lattice gauge theory with all spins on the
hypercubic torus** `(ℤ_L)^n` with `L ≥ 4`, `n ≥ 2`, uniformly in `L`. For
`(3125/2) e |β| (n - 1) ≤ (3/8) g²` put `δ = (3/8) g² - (625/2) e |β| (n - 1)`, and let `E₀` be the
infimum of `⟨Ψ, H Ψ⟩` over the unit vectors of all finitely supported wave functions, for
`H = (g²/2) Σ_e j_e(j_e + 1) + β Σ_p (Tr U_p + Tr U_p†)`. Then `δ ≥ (4/5)(3/8) g² > 0` and

1. `E₀` is the infimum on the gauge-invariant states;
2. the second min–max value on the gauge-invariant states is at least `E₀ + 4 δ`;
3. the infimum on the gauge-invariant states with static charges of half-integer spin at `x` and
   integer spin away from `x` and `y` is at least `E₀ + δ R`, if there is such a state and every
   path from `x` to `y` has at least `R` links;
4. this holds for the charges `½` at `x ≠ y`, for which there is such a state.

The statements 3 and 4 hold for every inner product of the charges with an orthonormal product
basis. The lattice spacing is fixed; this is not a statement about the continuum theory. -/
theorem hypercubic_untruncated (hL : 4 ≤ L) (hn : 2 ≤ n)
    (hSU : ∀ M ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ, ∃ g, D g = M) (hg : 0 < g2)
    (hstrong : 3125 / 2 * Real.exp 1 * |β| * (n - 1 : ℕ) ≤ 3 / 8 * g2) :
    let Λ := hypercubicTorus L n
    let plaq := hypercubicSquares L n
    let δ := 3 / 8 * g2 - 625 / 2 * Real.exp 1 * |β| * (n - 1 : ℕ)
    let b := pureBasis (Fin n → ZMod L) ((Fin n → ZMod L) × Fin n)
    let H := pureHamiltonian (normCoupling D hD) Λ plaq g2 β
    let E₀ := minMaxValueOn b H ⊤ 0
    let static := fun q (bM : ∀ v, Module.Basis (Fin (q v + 1)) ℂ (Fin (q v + 1) → ℂ)) ↦
      minMaxValueOn (productBasis bM fun _ ↦ linkBasis)
        (staticHamiltonian Λ plaq g2 β (normCoupling D hD) q)
        (staticSystem D (normCoupling D hD) Λ q).physical 0
    4 / 5 * (3 / 8 * g2) ≤ δ ∧
      minMaxValueOn b H (pureTheory D hD Λ).physical 0 = E₀ ∧
      E₀ + 4 * δ ≤ minMaxValueOn b H (pureTheory D hD Λ).physical 1 ∧
      (∀ (q : (Fin n → ZMod L) → ℕ) (x y : Fin n → ZMod L), Odd (q x) →
        (∀ v, v ≠ x → v ≠ y → Even (q v)) →
        (staticSystem D (normCoupling D hD) Λ q).physical ≠ ⊥ →
        ∀ R : ℕ, (∀ p : Λ.Path x y, R ≤ p.length) → ∀ bM, E₀ + δ * R ≤ static q bM) ∧
      ∀ x y : Fin n → ZMod L, x ≠ y →
        ∀ R : ℕ, (∀ p : Λ.Path x y, R ≤ p.length) → ∀ bM,
          E₀ + δ * R ≤ static (pairCharge x y) bM := by
  intro Λ plaq δ b H E₀ static
  have : Fact (1 < L) := ⟨by omega⟩
  have hlen : ∀ p, (hypercubicSquares L n p).2.length = 4 := fun p ↦ by
    simp [hypercubicSquares, hypercubicPlaquette, Lattice.Path.length]
  have hδ : linkGap g2 β 4 (2 * (n - 1)) = δ := by
    simp only [linkGap, δ]
    push_cast
    ring
  have h0 : ∀ p, (hypercubicSquares L n p).2.length ≠ 0 := fun p ↦ by rw [hlen]; norm_num
  have hk := fun p ↦ (hlen p).le
  have hd := card_filter_mem_links_hypercubicSquares_le (L := L) (d := n)
  have hs : 4 * Real.exp 1 * |β| * (5 / 2) ^ 4 * (2 * (n - 1) : ℕ) * ((4 : ℕ) + 1) ≤
      g2 / 2 * (3 / 4) := by push_cast; linarith
  have hconf : ∀ (q : (Fin n → ZMod L) → ℕ) (x y : Fin n → ZMod L), Odd (q x) →
      (∀ v, v ≠ x → v ≠ y → Even (q v)) →
      (staticSystem D (normCoupling D hD) Λ q).physical ≠ ⊥ →
      ∀ R : ℕ, (∀ p : Λ.Path x y, R ≤ p.length) → ∀ bM, E₀ + δ * R ≤ static q bM := by
    intro q x y hx hv hne R hR bM
    rw [← hδ]
    exact add_dist_le_minMaxValueOn_static hD hg h0 hk (by norm_num) hd hs hSU hx hv hR bM hne
  refine ⟨by simp only [δ]; linarith,
    minMaxValueOn_physical_zero_eq hD hg h0 hk (by norm_num) hd hs, ?_, hconf, ?_⟩
  · let p : (Fin n → ZMod L) × {μν : Fin n × Fin n // μν.1 < μν.2} :=
      (0, ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), Fin.mk_lt_mk.mpr one_pos⟩)
    have h := add_girth_le_minMaxValueOn hD hg h0 hk (by norm_num) hd hs hSU
      (hypercubicSquares L n p).2 ((card_links_hypercubicSquares p).trans (hlen p).symm) (h0 p)
    rwa [hδ, girth_hypercubicTorus hL hn, Nat.cast_ofNat, mul_comm δ] at h
  · intro x y hxy
    exact hconf _ x y odd_pairCharge (fun v ↦ even_pairCharge)
      (physical_staticSystem_pair_ne_bot D hD hxy (hypercubicTorus_connected x y))

/-- **The coupling of Kogut and Susskind**: `LGT.SU2Lattice.Untruncated.hypercubic_untruncated` for
`β = -1/(2g²)`. For `g⁴ ≥ (6250/3) e (n - 1)` the constant is
`δ = (3/8) g² - (625/4) e (n - 1)/g² ≥ (4/5)(3/8) g²`. Source of the Hamiltonian:
arXiv:1503.02312v2, `KS_Ham`. -/
theorem hypercubic_untruncated_kogutSusskind (hL : 4 ≤ L) (hn : 2 ≤ n)
    (hSU : ∀ M ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ, ∃ g, D g = M) {g : ℝ} (hg : g ≠ 0)
    (hstrong : 6250 / 3 * Real.exp 1 * (n - 1 : ℕ) ≤ g ^ 4) :
    let Λ := hypercubicTorus L n
    let plaq := hypercubicSquares L n
    let β := -(1 / (2 * g ^ 2))
    let δ := 3 / 8 * g ^ 2 - 625 / 4 * Real.exp 1 * (n - 1 : ℕ) / g ^ 2
    let b := pureBasis (Fin n → ZMod L) ((Fin n → ZMod L) × Fin n)
    let H := pureHamiltonian (normCoupling D hD) Λ plaq (g ^ 2) β
    let E₀ := minMaxValueOn b H ⊤ 0
    4 / 5 * (3 / 8 * g ^ 2) ≤ δ ∧
      minMaxValueOn b H (pureTheory D hD Λ).physical 0 = E₀ ∧
      E₀ + 4 * δ ≤ minMaxValueOn b H (pureTheory D hD Λ).physical 1 ∧
      ∀ x y : Fin n → ZMod L, x ≠ y → ∀ R : ℕ, (∀ p : Λ.Path x y, R ≤ p.length) →
        ∀ bM : ∀ v, Module.Basis (Fin (pairCharge x y v + 1)) ℂ (Fin (pairCharge x y v + 1) → ℂ),
          E₀ + δ * R ≤ minMaxValueOn (productBasis bM fun _ ↦ linkBasis)
            (staticHamiltonian Λ plaq (g ^ 2) β (normCoupling D hD) (pairCharge x y))
            (staticSystem D (normCoupling D hD) Λ (pairCharge x y)).physical 0 := by
  intro Λ plaq β δ b H E₀
  obtain ⟨h1, h2⟩ := strongCoupling_kogutSusskind n hg hstrong
  have h := hypercubic_untruncated hD hL hn hSU (by positivity : 0 < g ^ 2) h1
  simp only [h2] at h
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2⟩

end Hypercubic

end Untruncated

end SU2Lattice

end LGT

end
