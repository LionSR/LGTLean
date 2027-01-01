/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.StringTensionUpper
import LGTLean.Realization.RepresentativeFunctionsCutoff
import LGTLean.Reduction.GaugeDressing
import LGTLean.Reduction.ProductVacuum.OperatorNorm

/-!
# The Yang–Mills Hamiltonian compressed to a cutoff of the links

Let `F` be a gauge-invariant cutoff of the link space `L²(G)` of a compact matrix group and `b` an
adapted orthonormal eigenbasis of the electric energy, `F` being the span of the vectors `b k`,
`k ∈ s` (`LGT.RepFunctions.IsAdaptedBasis`). The configurations `y : E → s` label an orthonormal
basis of `F^{⊗E}`. The compression of

  `H = Σ_e a_e E_e² + Σ_p (β_p Tr U_p + β̄_p Tr U_p†)`

to `M ⊗ F^{⊗E}`, with `M` the space of static matter, is `1 ⊗ H_s` for a matrix `H_s` on the
configurations (`LGT.YangMills.cutoffHamiltonian`). It is the sum of the diagonal matrix of the
electric energy and of matrices supported on the links of a plaquette. Since the entries of the
parallel transport are contractions, the operator norm of the term of a plaquette is at most
`2 N |β_p|`, whatever the cutoff (`LGT.YangMills.norm_cutoffInteraction_le`). The bound on the
column sums that is used for `SU(2)` in the representation basis is not needed.

Let `c > 0` be a lower bound on the nonzero eigenvalues of `E²`, let `Δ ≤ a_e c` for every link and
`2 N |β_p| ≤ v` for every plaquette, let the plaquettes have at most `k` links and let every link
lie in at most `d` plaquettes. If `2 e 2^{k/2} v d (k + 1) ≤ Δ`
(`LGT.YangMills.IsStrongCoupling`), the vacuum of `H_s` has a dressing that commutes with the
gauge transformations (`LGT.YangMills.exists_isSymmetricDressing_cutoff`), with the constant
`δ = Δ - 2 e 2^{k/2} v d` (`LGT.YangMills.linkGap`) for every excited link. Neither the
condition nor `δ` depends on the cutoff or on the size of the lattice.

Sources: arXiv:1503.02312v2, `eq:KS_Ham` (line 699) for the Hamiltonian and lines 1095–1157 for
the strong-coupling limit. The statements with the magnetic term are ours. The lattice is finite and
its spacing is fixed.

## Main definitions

* `LGT.YangMills.couplingHamiltonian` — the Hamiltonian with a coupling for every link and
  every plaquette.
* `LGT.YangMills.cutoffLoop`, `LGT.YangMills.cutoffHamiltonian` — the compressions.
* `LGT.YangMills.IsStrongCoupling`, `LGT.YangMills.linkGap` — the condition of strong coupling and
  the constant `δ`.
* `LGT.YangMills.cutoffGauge` — a gauge transformation on the states of a link.
-/

open Matrix ManyBody MeasureTheory
open scoped TensorProduct Matrix.Norms.L2Operator

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LGT

namespace YangMills

open RepFunctions

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {V E : Type*} [DecidableEq E] [Fintype E] (Λ : Lattice V E)
  {κ : Type*} [DecidableEq κ] (b : Module.Basis κ ℂ (Space D)) (s : Finset κ)

/-! ### The compressions -/

/-- The matrices on the configurations of the basis states `b k`, `k ∈ s`, of the links. -/
abbrev CutoffMatrix (E : Type*) (s : Finset κ) : Type _ :=
  Matrix (Config fun _ : E ↦ s) (Config fun _ : E ↦ s) ℂ

variable (E) in
/-- The state of a function on the configurations of the cutoff. -/
abbrev cutoffState : (Config (fun _ : E ↦ s) → ℂ) →ₗ[ℂ] ⨂[ℂ] _ : E, Space D :=
  configEmb fun _ a ↦ b a

/-- The compression of an entry of the Wilson line, as a matrix on the configurations. -/
def cutoffLine {x y : V} (p : Λ.Path x y) (i j : n) : CutoffMatrix E s :=
  LinearMap.toMatrix' (configCoord (fun _ : E ↦ b) (fun _ ↦ Subtype.val) ∘ₗ
    linkLine (fun _ ↦ gaugeLink D) p i j ∘ₗ cutoffState E b s)

/-- The compression of a Wilson loop, as a matrix on the configurations. -/
def cutoffLoop {x : V} (p : Λ.Path x x) : CutoffMatrix E s :=
  ∑ i, cutoffLine Λ b s p i i

theorem cutoffLine_mulVec {x y : V} (p : Λ.Path x y) (i j : n)
    (f : Config (fun _ : E ↦ s) → ℂ) : cutoffLine Λ b s p i j *ᵥ f =
      configCoord (fun _ : E ↦ b) (fun _ ↦ Subtype.val)
        (linkLine (fun _ ↦ gaugeLink D) p i j (cutoffState E b s f)) :=
  LinearMap.toMatrix'_mulVec _ _

theorem cutoffLoop_mulVec {x : V} (p : Λ.Path x x) (f : Config (fun _ : E ↦ s) → ℂ) :
    configCoord (fun _ : E ↦ b) (fun _ ↦ Subtype.val)
        ((linkLine (fun _ ↦ gaugeLink D) p).trace (cutoffState E b s f)) =
      cutoffLoop Λ b s p *ᵥ f := by
  simp only [cutoffLoop, Matrix.sum_mulVec, cutoffLine_mulVec, Matrix.trace, Matrix.diag,
    LinearMap.sum_apply, map_sum]

section Matter

variable [DecidableEq V]

private theorem lTensor_finsetSum {M N N' ι : Type*} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] [AddCommGroup N'] [Module ℂ N'] (s : Finset ι)
    (f : ι → N →ₗ[ℂ] N') : (∑ i ∈ s, f i).lTensor M = ∑ i ∈ s, (f i).lTensor M :=
  map_sum (LinearMap.lTensorHom M) f s

variable {MM : V → Type*} [∀ v, AddCommGroup (MM v)] [∀ v, Module ℂ (MM v)]
  (matter : ∀ v, Matter D (Module.End ℂ (MM v))) {κM : V → Type*}
  (bM : ∀ v, Module.Basis (κM v) ℂ (MM v))

/-- The compression of an entry of a Wilson line is its matrix, for any matter. -/
theorem configCoord_wilsonLine [Finite V] {x y : V} (p : Λ.Path x y) (i j : n)
    (Φ : (⨂[ℂ] v, MM v) ⊗[ℂ] (Config (fun _ : E ↦ s) → ℂ)) :
    (configCoord (fun _ : E ↦ b) fun _ ↦ Subtype.val).lTensor (⨂[ℂ] v, MM v)
        ((system Λ matter).wilsonLine p i j ((cutoffState E b s).lTensor (⨂[ℂ] v, MM v) Φ)) =
      (cutoffLine Λ b s p i j).mulVecLin.lTensor (⨂[ℂ] v, MM v) Φ := by
  have h : (system Λ matter).wilsonLine p i j =
      (linkLine (fun _ ↦ gaugeLink D) p i j).lTensor (⨂[ℂ] v, MM v) := by
    rw [system, GaugeSystem.tensor_wilsonLine]
    rfl
  rw [h, ← LinearMap.comp_apply, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp,
    ← LinearMap.lTensor_comp]
  congr 2
  exact LinearMap.ext fun f ↦ (cutoffLine_mulVec Λ b s p i j f).symm

/-- The compression of a Wilson loop is its matrix, for any matter. -/
theorem configCoord_wilsonLoop [Finite V] {x : V} (p : Λ.Path x x)
    (Φ : (⨂[ℂ] v, MM v) ⊗[ℂ] (Config (fun _ : E ↦ s) → ℂ)) :
    (configCoord (fun _ : E ↦ b) fun _ ↦ Subtype.val).lTensor (⨂[ℂ] v, MM v)
        ((system Λ matter).wilsonLoop p ((cutoffState E b s).lTensor (⨂[ℂ] v, MM v) Φ)) =
      (cutoffLoop Λ b s p).mulVecLin.lTensor (⨂[ℂ] v, MM v) Φ := by
  have h : (cutoffLoop Λ b s p).mulVecLin = ∑ i, (cutoffLine Λ b s p i i).mulVecLin :=
    LinearMap.ext fun f ↦ by simp [cutoffLoop]
  rw [h, lTensor_finsetSum]
  simp only [GaugeSystem.wilsonLoop, Matrix.trace, Matrix.diag,
    LinearMap.sum_apply, map_sum, configCoord_wilsonLine]

/-- The matrix elements of the compression of a Wilson loop, in any state of any matter. -/
theorem cutoffLoop_apply [Finite V] {x : V} (p : Λ.Path x x) (m : ∀ v, κM v)
    (z y : Config fun _ : E ↦ s) :
    cutoffLoop Λ b s p z y = (productBasis bM fun _ : E ↦ b).repr ((system Λ matter).wilsonLoop p
      (productBasis bM (fun _ ↦ b) (m, fun e ↦ (y e : κ)))) (m, fun e ↦ (z e : κ)) := by
  have h := configCoord_wilsonLoop Λ b s matter p
    (Basis.piTensorProduct bM m ⊗ₜ[ℂ] Pi.single y 1)
  rw [LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, configEmb_single] at h
  have h' := congrArg (fun Φ ↦ ((Basis.piTensorProduct bM).tensorProduct
    (Pi.basisFun ℂ (Config fun _ : E ↦ s))).repr Φ (m, z)) h
  rw [repr_lTensor_configCoord, Module.Basis.tensorProduct_repr_tmul_apply] at h'
  simp only [Module.Basis.repr_self, Finsupp.single_eq_same, Pi.basisFun_repr, smul_eq_mul,
    mul_one, Matrix.mulVecLin_apply, Matrix.mulVec_single_one, Matrix.col_apply] at h'
  rw [← h', productBasis_apply, Basis.piTensorProduct_apply]
  rfl

end Matter

/-- **The compression of a Wilson loop acts on the links of its path only.** -/
theorem cutoffLoop_mem_supportedOperators [Finite V] {x : V} (p : Λ.Path x x) :
    cutoffLoop Λ b s p ∈ supportedOperators (fun _ : E ↦ s) p.links := by
  classical
  have h := fun z y ↦ cutoffLoop_apply Λ b s (noMatter V D) (noMatterBasis V) p (fun _ ↦ ()) z y
  rw [mem_supportedOperators_iff]
  constructor
  · rintro z y ⟨e, he, hne⟩
    rw [h]
    exact GaugeSystem.repr_wilsonLoop_eq_zero _ _ p he fun h ↦ hne (Subtype.ext h).symm
  · intro z y z' y' hz hy h1 h2
    rw [h, h]
    exact GaugeSystem.repr_wilsonLoop_congr _ _ p _ _
      (fun e he ↦ congrArg Subtype.val (hy e he)) (fun e he ↦ congrArg Subtype.val (hz e he))
      (fun e he ↦ congrArg Subtype.val (h1 e he).symm)
      (fun e he ↦ congrArg Subtype.val (h2 e he).symm)

/-! ### The electric energy and the Hamiltonian -/

/-- **The Yang–Mills Hamiltonian with static matter and arbitrary couplings**,
`H = Σ_e a_e E_e² + Σ_p (β_p Tr U_p + β̄_p Tr U_p†)`. The Kogut–Susskind Hamiltonian has
`a_e = g²/2` and `β_p = -1/(2g²)` (`LGT.YangMills.staticHamiltonian_eq_couplingHamiltonian`). -/
def couplingHamiltonian [DecidableEq V] {MM : V → Type*} [∀ v, AddCommGroup (MM v)]
    [∀ v, Module ℂ (MM v)] (matter : ∀ v, Matter D (Module.End ℂ (MM v))) {ι : Type*} [Fintype ι]
    (T : ι → lieAlgebra D) (a : E → ℝ) {P : Type*} [Fintype P] (β : P → ℂ)
    (plaq : P → Σ x : V, Λ.Path x x) :
    Module.End ℂ ((⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) :=
  (system Λ matter).electric (fun e ↦ (a e : ℂ) • casimir T) +
    ∑ p, (β p • (system Λ matter).wilsonLoop (plaq p).2 +
      star (β p) • (system Λ matter).wilsonLoop (plaq p).2.reverse)

theorem staticHamiltonian_eq_couplingHamiltonian [DecidableEq V] {MM : V → Type*}
    [∀ v, AddCommGroup (MM v)] [∀ v, Module ℂ (MM v)]
    (matter : ∀ v, Matter D (Module.End ℂ (MM v))) {ι : Type*} [Fintype ι]
    (T : ι → lieAlgebra D) (g2 : ℝ) {P : Type*} [Fintype P] (plaq : P → Σ x : V, Λ.Path x x) :
    staticHamiltonian Λ matter T g2 plaq =
      couplingHamiltonian Λ matter T (fun _ ↦ g2 / 2) (fun _ ↦ -(1 / (2 * (g2 : ℂ)))) plaq := by
  have hc : star (-(1 / (2 * (g2 : ℂ)))) = -(1 / (2 * (g2 : ℂ))) := by simp
  simp only [staticHamiltonian, couplingHamiltonian, hc, Finset.smul_sum, smul_add]
  push_cast
  rfl

/-- The electric energy of the states of a link. -/
abbrev cutoffEnergy (ev : κ → ℝ) (a : E → ℝ) (e : E) (j : s) : ℝ :=
  a e * ev j

variable {P : Type*} [Fintype P]

/-- The magnetic term as an interaction of matrices on the configurations. -/
def cutoffInteraction [Finite V] (plaq : P → Σ x : V, Λ.Path x x) (β : P → ℂ) :
    Interaction (fun _ : E ↦ s) fun p ↦ (plaq p).2.links where
  term p := β p • cutoffLoop Λ b s (plaq p).2 +
    star (β p) • cutoffLoop Λ b s (plaq p).2.reverse
  mem p := add_mem (Subalgebra.smul_mem _ (cutoffLoop_mem_supportedOperators Λ b s _) _)
    (Subalgebra.smul_mem _ ((plaq p).2.links_reverse ▸
      cutoffLoop_mem_supportedOperators Λ b s (plaq p).2.reverse) _)

/-- **The matrix of the compression of the Hamiltonian** to a cutoff of the links. -/
def cutoffHamiltonian [Finite V] (ev : κ → ℝ) (a : E → ℝ)
    (plaq : P → Σ x : V, Λ.Path x x) (β : P → ℂ) : CutoffMatrix E s :=
  Matrix.diagonal (fun y ↦ (ProductVacuum.energy (cutoffEnergy s ev a) y : ℂ)) +
    (cutoffInteraction Λ b s plaq β).hamiltonian

section Matter

variable [DecidableEq V]

variable {MM : V → Type*} [∀ v, AddCommGroup (MM v)] [∀ v, Module ℂ (MM v)]
  (matter : ∀ v, Matter D (Module.End ℂ (MM v)))
  {ι : Type*} [Fintype ι] {T : ι → lieAlgebra D} {b} {ev : κ → ℝ}

omit [DecidableEq κ] in
/-- The electric energy acts on the states of the cutoff by a diagonal matrix. -/
theorem electric_lTensor_cutoffState [Finite V] [DecidableEq κ]
    (hev : ∀ k, casimir T (b k) = (ev k : ℂ) • b k) (a : E → ℝ)
    (Φ : (⨂[ℂ] v, MM v) ⊗[ℂ] (Config (fun _ : E ↦ s) → ℂ)) :
    (system Λ matter).electric (fun e ↦ (a e : ℂ) • casimir T)
        ((cutoffState E b s).lTensor (⨂[ℂ] v, MM v) Φ) =
      (cutoffState E b s).lTensor (⨂[ℂ] v, MM v) ((Matrix.diagonal fun y ↦
        (ProductVacuum.energy (cutoffEnergy s ev a) y : ℂ)).mulVecLin.lTensor _ Φ) := by
  let bM := fun v ↦ Module.Free.chooseBasis ℂ (MM v)
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply]
  congr 1
  refine ((Basis.piTensorProduct bM).tensorProduct (Pi.basisFun ℂ (Config fun _ : E ↦ s))).ext
    fun ⟨m, y⟩ ↦ ?_
  have h := electric_link_productBasis bM Λ matter hev a (m, fun e ↦ (y e : κ))
  rw [productBasis_apply] at h
  simp only [LinearMap.comp_apply, Module.Basis.tensorProduct_apply', LinearMap.lTensor_tmul,
    Pi.basisFun_apply, configEmb_single, Basis.piTensorProduct_apply, Matrix.mulVecLin_apply,
    Matrix.diagonal_mulVec_single, mul_one]
  rw [h, show (Pi.single y ((ProductVacuum.energy (cutoffEnergy s ev a) y : ℝ) : ℂ) :
    Config (fun _ : E ↦ s) → ℂ) = ((ProductVacuum.energy (cutoffEnergy s ev a) y : ℝ) :
      ℂ) • Pi.single y 1 by rw [← Pi.single_smul, smul_eq_mul, mul_one], map_smul,
    configEmb_single, TensorProduct.tmul_smul]
  rfl

/-- **The compression of the Hamiltonian is its matrix**, for any matter. -/
theorem configCoord_couplingHamiltonian [Finite V] (hev : ∀ k, casimir T (b k) = (ev k : ℂ) • b k)
    (a : E → ℝ) (plaq : P → Σ x : V, Λ.Path x x) (β : P → ℂ)
    (Φ : (⨂[ℂ] v, MM v) ⊗[ℂ] (Config (fun _ : E ↦ s) → ℂ)) :
    (configCoord (fun _ : E ↦ b) fun _ ↦ Subtype.val).lTensor (⨂[ℂ] v, MM v)
        (couplingHamiltonian Λ matter T a β plaq ((cutoffState E b s).lTensor (⨂[ℂ] v, MM v) Φ)) =
      (cutoffHamiltonian Λ b s ev a plaq β).mulVecLin.lTensor (⨂[ℂ] v, MM v) Φ := by
  have h : (cutoffHamiltonian Λ b s ev a plaq β).mulVecLin = (Matrix.diagonal fun y ↦
        (ProductVacuum.energy (cutoffEnergy s ev a) y : ℂ)).mulVecLin +
      ∑ p, (β p • (cutoffLoop Λ b s (plaq p).2).mulVecLin +
        star (β p) • (cutoffLoop Λ b s (plaq p).2.reverse).mulVecLin) := by
    refine LinearMap.ext fun f ↦ ?_
    simp only [cutoffHamiltonian, Interaction.hamiltonian, cutoffInteraction,
      Matrix.mulVecLin_apply, Matrix.add_mulVec, Matrix.sum_mulVec, Matrix.smul_mulVec,
      LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply]
  rw [h, couplingHamiltonian, LinearMap.add_apply, map_add,
    electric_lTensor_cutoffState Λ s matter hev,
    lTensor_configCoord_configEmb _ fun _ ↦ Subtype.val_injective]
  simp only [LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.add_apply, map_smul, map_sum,
    map_add, configCoord_wilsonLoop, LinearMap.lTensor_add, LinearMap.lTensor_smul,
    lTensor_finsetSum]

end Matter

/-! ### The norm of the compressions -/

section Norm

variable [Finite V] [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] (μ : Measure G) [IsFiniteMeasure μ]
  (hD : Continuous D) (hU : ∀ g, D g ∈ unitaryGroup n ℂ) {b}
  (hb : ∀ f f', haarInner μ hD hU f f' = basisInner b f f')

include hb

/-- **The entries of the parallel transport are contractions**, on every cutoff. -/
theorem norm_cutoffLine_le {x y : V} (p : Λ.Path x y) (i j : n) :
    ‖cutoffLine Λ b s p i j‖ ≤ 1 := by
  classical
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ ?_
  obtain ⟨f, rfl⟩ := (WithLp.equiv 2 _).symm.surjective f
  change ‖WithLp.toLp 2 (cutoffLine Λ b s p i j *ᵥ f)‖ ≤ 1 * ‖WithLp.toLp 2 f‖
  rw [one_mul]
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  let m₀ := Basis.piTensorProduct (noMatterBasis V) fun _ ↦ ()
  let J := (cutoffState E b s).lTensor (⨂[ℂ] _ : V, ℂ)
  have hJ : (basisInner (productBasis (noMatterBasis V) fun _ : E ↦ b) (J (m₀ ⊗ₜ f))
      (J (m₀ ⊗ₜ f))).re = ‖WithLp.toLp 2 f‖ ^ 2 := by
    refine (congrArg Complex.re (basisInner_lTensor_configEmb_configEmb (fun _ : E ↦ b)
      (fun _ ↦ Subtype.val_injective) (Basis.piTensorProduct (noMatterBasis V)) _ _)).trans ?_
    rw [basisInner_eq_sum _ (Finset.subset_univ _), Fintype.sum_prod_type, Fintype.sum_unique,
      EuclideanSpace.norm_sq_eq, Complex.re_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    simp only [Module.Basis.tensorProduct_repr_tmul_apply, m₀, Module.Basis.repr_self,
      Pi.basisFun_repr, smul_eq_mul]
    rw [Finsupp.single_apply, ite_eq_left (Subsingleton.elim _ _), mul_one, mul_comm]
    change (f y * (starRingEnd ℂ) (f y)).re = _
    rw [Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  have h1 : ∀ y, (cutoffLine Λ b s p i j *ᵥ f) y = (productBasis (noMatterBasis V)
      fun _ : E ↦ b).repr ((system Λ (noMatter V D)).wilsonLine p i j (J (m₀ ⊗ₜ f)))
        (fun _ ↦ (), fun e ↦ (y e : κ)) := fun y ↦ by
    refine Eq.trans ?_ (repr_lTensor_configCoord (fun _ : E ↦ b)
      (Basis.piTensorProduct (noMatterBasis V)) _ (fun _ ↦ ()) y)
    rw [configCoord_wilsonLine, LinearMap.lTensor_tmul, Module.Basis.tensorProduct_repr_tmul_apply]
    simp only [m₀, Module.Basis.repr_self, Finsupp.single_eq_same, smul_eq_mul, mul_one,
      Pi.basisFun_repr, Matrix.mulVecLin_apply]
  have hinj : Function.Injective fun y : Config (fun _ : E ↦ s) ↦
      ((fun _ ↦ (), fun e ↦ (y e : κ)) : (V → Unit) × (E → κ)) := fun y y' h ↦
    funext fun e ↦ Subtype.ext (congrFun (Prod.ext_iff.1 h).2 e)
  rw [EuclideanSpace.norm_sq_eq]
  calc _ = ∑ q ∈ Finset.univ.map ⟨_, hinj⟩, ‖(productBasis (noMatterBasis V)
        fun _ : E ↦ b).repr ((system Λ (noMatter V D)).wilsonLine p i j (J (m₀ ⊗ₜ f))) q‖ ^ 2 := by
        rw [Finset.sum_map]
        exact Finset.sum_congr rfl fun y _ ↦ congrArg (‖·‖ ^ 2) (h1 y)
    _ ≤ _ := sum_norm_repr_sq_le _ _
    _ ≤ _ := basisInner_wilsonLine_le Λ μ hD hU (noMatter V D) (noMatterBasis V) hb p i j _
    _ = _ := hJ

/-- **The Wilson loop has norm at most `N`**, on every cutoff. -/
theorem norm_cutoffLoop_le {x : V} (p : Λ.Path x x) :
    ‖cutoffLoop Λ b s p‖ ≤ Fintype.card n := by
  refine (norm_sum_le_of_le _ fun i _ ↦ norm_cutoffLine_le Λ s μ hD hU hb p i i).trans_eq ?_
  simp

omit [Fintype P] in
/-- The norm of the magnetic term of a plaquette is at most `2 N |β_p|`, on every cutoff. -/
theorem norm_cutoffInteraction_le (plaq : P → Σ x : V, Λ.Path x x) (β : P → ℂ) (p : P) :
    ‖(cutoffInteraction Λ b s plaq β).term p‖ ≤ 2 * ‖β p‖ * Fintype.card n := by
  calc _ ≤ ‖β p‖ * Fintype.card n + ‖star (β p)‖ * Fintype.card n := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;> refine (norm_smul_le _ _).trans ?_ <;>
          gcongr <;> exact norm_cutoffLoop_le Λ s μ hD hU hb _
    _ = _ := by rw [norm_star]; ring

/-- The compression of the loop of the reversed path is the adjoint. -/
theorem conjTranspose_cutoffLoop {x : V} (p : Λ.Path x x) :
    (cutoffLoop Λ b s p)ᴴ = cutoffLoop Λ b s p.reverse := by
  classical
  have h := isAdjoint_iff.mp (isAdjoint_wilsonLoop (E := E) (noMatterBasis V) μ hD hU Λ
    (noMatter V D) hb p)
  ext z y
  rw [Matrix.conjTranspose_apply,
    cutoffLoop_apply Λ b s (noMatter V D) (noMatterBasis V) _ (fun _ ↦ ()),
    cutoffLoop_apply Λ b s (noMatter V D) (noMatterBasis V) _ (fun _ ↦ ())]
  exact h _ _

/-- **The compression of the Hamiltonian is Hermitian.** -/
theorem isHermitian_cutoffHamiltonian (ev : κ → ℝ) (a : E → ℝ)
    (plaq : P → Σ x : V, Λ.Path x x) (β : P → ℂ) :
    (cutoffHamiltonian Λ b s ev a plaq β).IsHermitian := by
  refine Matrix.IsHermitian.add (Matrix.isHermitian_diagonal_of_self_adjoint _
    (funext fun _ ↦ Complex.conj_ofReal _)) ?_
  rw [Matrix.IsHermitian, Interaction.hamiltonian, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp only [cutoffInteraction]
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul, star_star,
    ← conjTranspose_cutoffLoop Λ s μ hD hU hb, Matrix.conjTranspose_conjTranspose, add_comm]

/-- **The compression of the Hamiltonian is bounded below** by `-Σ_p 2 N |β_p|`, on every cutoff,
for nonnegative electric energies. -/
theorem neg_le_of_cutoffHamiltonian_mulVec_eq {ev : κ → ℝ} (hev : ∀ k, 0 ≤ ev k) {a : E → ℝ}
    (ha : ∀ e, 0 ≤ a e) (plaq : P → Σ x : V, Λ.Path x x) (β : P → ℂ)
    {φ : Config (fun _ : E ↦ s) → ℂ} (hφ : φ ≠ 0) {t : ℝ}
    (h : cutoffHamiltonian Λ b s ev a plaq β *ᵥ φ = (t : ℂ) • φ) :
    -(∑ p, 2 * ‖β p‖ * Fintype.card n) ≤ t := by
  set C : ℝ := ∑ p, 2 * ‖β p‖ * Fintype.card n
  set B : CutoffMatrix E s := (cutoffInteraction Λ b s plaq β).hamiltonian
  have hB : ‖B‖ ≤ C := norm_sum_le_of_le _ fun p _ ↦
    norm_cutoffInteraction_le Λ s μ hD hU hb plaq β p
  set ε := ProductVacuum.energy (cutoffEnergy (E := E) s ev a)
  have hε : ∀ y, 0 ≤ ε y := fun y ↦ Finset.sum_nonneg fun e _ ↦ mul_nonneg (ha e) (hev _)
  have hBφ : ∀ y, (B *ᵥ φ) y = ((t - ε y : ℝ) : ℂ) * φ y := fun y ↦ by
    have h1 := congrFun h y
    rw [cutoffHamiltonian, Matrix.add_mulVec, Pi.add_apply, Matrix.mulVec_diagonal, Pi.smul_apply,
      smul_eq_mul] at h1
    push_cast
    linear_combination h1
  by_contra! hlt
  have hpos : 0 < ‖WithLp.toLp 2 φ‖ := norm_pos_iff.2 fun h0 ↦ hφ (by simpa using h0)
  have h1 : ‖WithLp.toLp 2 (B *ᵥ φ)‖ ≤ C * ‖WithLp.toLp 2 φ‖ :=
    (Matrix.l2_opNorm_mulVec B (WithLp.toLp 2 φ)).trans
      (mul_le_mul_of_nonneg_right hB (norm_nonneg _))
  have hC : 0 ≤ C := (norm_nonneg _).trans hB
  have h2 : (-t * ‖WithLp.toLp 2 φ‖) ^ 2 ≤ ‖WithLp.toLp 2 (B *ᵥ φ)‖ ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ ↦ ?_
    change (-t) ^ 2 * ‖φ y‖ ^ 2 ≤ ‖(B *ᵥ φ) y‖ ^ 2
    rw [hBφ, norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    nlinarith [hε y]
  have h3 := (pow_le_pow_iff_left₀ (by nlinarith) (norm_nonneg _) two_ne_zero).1 h2
  nlinarith

end Norm

/-! ### Strong coupling -/

/-- **The condition of strong coupling** for the Hamiltonian
`Σ_e a_e E_e² + Σ_p (β_p Tr U_p + β̄_p Tr U_p†)` with a gap `c` of `E²` and `N × N` link matrices:
the least energy of an excited link is at least `Δ > 0`, the term of a plaquette is bounded by `v`,
a plaquette has at most `k` links, a link lies in at most `d` plaquettes, and
`2 e 2^{k/2} v d (k + 1) ≤ Δ`. The number of links and of plaquettes does not enter. -/
structure IsStrongCoupling (N : ℕ) (a : E → ℝ) (plaq : P → Σ x : V, Λ.Path x x) (β : P → ℂ)
    (c Δ v : ℝ) (k d : ℕ) : Prop where
  pos : 0 < Δ
  le_link : ∀ e, Δ ≤ a e * c
  nonneg : 0 ≤ v
  plaquette_le : ∀ p, 2 * ‖β p‖ * N ≤ v
  one_le : 1 ≤ k
  length_le : ∀ p, (plaq p).2.length ≤ k
  card_le : ∀ e, (Finset.univ.filter fun p ↦ e ∈ (plaq p).2.links).card ≤ d
  weak : 2 * Real.exp 1 * (√2 ^ k * v) * d * (k + 1) ≤ Δ

/-- **The energy of an excited link**, `δ = Δ - 2 e 2^{k/2} v d`. -/
def linkGap (Δ v : ℝ) (k d : ℕ) : ℝ :=
  Δ - 2 * Real.exp 1 * (√2 ^ k * v) * d

/-- The magnetic error per occupied link in the dressed spectral enclosure. -/
def dressingError (v : ℝ) (k d : ℕ) : ℝ :=
  2 * Real.exp 1 * (√2 ^ k * v) * d

theorem linkGap_eq_sub (Δ v : ℝ) (k d : ℕ) :
    linkGap Δ v k d = Δ - dressingError v k d := rfl

section

variable {Λ}

omit [Fintype E] in
/-- At strong coupling `δ ≥ Δ k/(k + 1)`. -/
theorem IsStrongCoupling.le_linkGap {N : ℕ} {a : E → ℝ} {plaq : P → Σ x : V, Λ.Path x x}
    {β : P → ℂ} {c Δ v : ℝ} {k d : ℕ} (hs : IsStrongCoupling Λ N a plaq β c Δ v k d) :
    Δ * (k / (k + 1)) ≤ linkGap Δ v k d := by
  have hk : (0 : ℝ) < k + 1 := by positivity
  have h1 := (le_div_iff₀ hk).2 hs.weak
  have h2 : Δ * (k / (k + 1)) = Δ - Δ / (k + 1) := by
    field_simp
    ring
  rw [h2, linkGap]
  linarith

omit [Fintype E] in
theorem IsStrongCoupling.linkGap_nonneg {N : ℕ} {a : E → ℝ} {plaq : P → Σ x : V, Λ.Path x x}
    {β : P → ℂ} {c Δ v : ℝ} {k d : ℕ} (hs : IsStrongCoupling Λ N a plaq β c Δ v k d) :
    0 ≤ linkGap Δ v k d :=
  (mul_nonneg hs.pos.le (by positivity)).trans (hs.le_linkGap)

end

/-! ### Gauge transformations -/

/-- **A gauge transformation on the states of a link**: the matrix of `L(g_x) R(g_y)` for the link
`e` from `x` to `y`. -/
def cutoffGauge (g : V → G) (e : E) : Matrix s s ℂ :=
  Matrix.of fun a' a ↦ b.repr (((gaugeLink D).leftRight (g (Λ.src e), g (Λ.dst e)) :
    Module.End ℂ (Space D)) (b a)) a'

variable {b s} in
omit [DecidableEq E] in
/-- The links in a state other than the vacuum are the excited links. -/
theorem excited_eq_excitedLinks {ev : κ → ℝ} {o : s} (ho : ∀ k, ev k = 0 ↔ k = o)
    (y : Config fun _ : E ↦ s) :
    ProductVacuum.excited (fun _ : E ↦ o) y = excitedLinks E ev fun e ↦ (y e : κ) := by
  ext e
  rw [ProductVacuum.mem_excited, mem_excitedLinks, ne_eq, ne_eq, ho, Subtype.ext_iff]

section Gauge

variable [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] {μ : Measure G} [IsFiniteMeasure μ]
  {hD : Continuous D} {hU : ∀ g, D g ∈ unitaryGroup n ℂ} {b} {s}
  {ι : Type*} [Fintype ι] {T : ι → lieAlgebra D} {F : Submodule ℂ (Space D)} {ev : κ → ℝ}
  (h : IsAdaptedBasis μ hD hU T F b ev s) (hF : IsCutoff F)

include h hF

omit [DecidableEq E] [Fintype E] [DecidableEq κ] in
/-- The translations of a link act on the cutoff by the matrix of the gauge transformation. -/
theorem leftRight_eq_sum_cutoffGauge (g : V → G) (e : E) (a : s) :
    ((gaugeLink D).leftRight (g (Λ.src e), g (Λ.dst e)) : Module.End ℂ (Space D)) (b a) =
      ∑ a', cutoffGauge Λ b s g e a' a • b a' :=
  h.eq_sum (hF.leftRight_mem _ (h.basis_mem a))

/-- **The compressions of the Wilson loops are gauge invariant.** -/
theorem commute_cutoffGauge_cutoffLoop [Finite V] [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant]
    (g : V → G) {x : V} (p : Λ.Path x x) :
    Commute (Matrix.piKronecker (cutoffGauge Λ b s g)) (cutoffLoop Λ b s p) :=
  commute_piKronecker_of_configCoord (fun _ ↦ gaugeLink D) (fun _ ↦ b)
    (fun _ ↦ Subtype.val_injective) g (leftRight_eq_sum_cutoffGauge Λ h hF g)
    (fun _ _ hk j ↦ h.repr_leftRight_eq_zero hF _ (fun hs ↦ hk ⟨⟨_, hs⟩, rfl⟩) j)
    p (cutoffLoop_mulVec Λ b s p)

omit hF [DecidableEq E] [Fintype E] [DecidableEq κ] in
/-- The gauge transformations preserve the electric energy of a link. -/
theorem ev_eq_of_cutoffGauge_ne_zero [DecidableEq ι] (hT : IsColourBasis T) {g : V → G} {e : E}
    {a a' : s} (h0 : cutoffGauge Λ b s g e a' a ≠ 0) : ev a' = ev a :=
  (eq_of_repr_ne_zero b (((gaugeLink D).commute_leftRight_of_mem_invariants
    (casimir_mem_invariants hT) _)) h.casimir_eq h0).symm

omit hF [DecidableEq E] [Fintype E] in
/-- **The gauge transformations fix the state without flux** and preserve the excited states. -/
theorem fixesVacuum_cutoffGauge [DecidableEq ι] (hT : IsColourBasis T)
    (hev0 : ∀ k, ev k = 0 → ∃ c, b k = algebraMap ℂ (Space D) c) {o : s}
    (ho : ∀ k, ev k = 0 ↔ k = o) (g : V → G) :
    ProductVacuum.FixesVacuum (fun _ : E ↦ o) (cutoffGauge Λ b s g) := by
  have h1 : ∀ e (a : s), cutoffGauge Λ b s g e a o = if a = o then 1 else 0 := fun e a ↦ by
    obtain ⟨c, hc⟩ := hev0 o ((ho o).2 rfl)
    have h2 : ((gaugeLink D).leftRight (g (Λ.src e), g (Λ.dst e)) : Module.End ℂ (Space D)) (b o) =
        b o := by rw [hc]; exact RepFunctions.ext fun _ ↦ rfl
    rw [cutoffGauge, Matrix.of_apply, h2, Module.Basis.repr_self, Finsupp.single_apply]
    exact if_congr ⟨fun h ↦ Subtype.ext h.symm, fun h ↦ (congrArg _ h).symm⟩ rfl rfl
  refine ⟨h1, fun e a ↦ ?_⟩
  split_ifs with ha
  · rw [ha, h1, ite_eq_left rfl]
  · by_contra h0
    exact ha (Subtype.ext ((ho a).1 ((ev_eq_of_cutoffGauge_ne_zero Λ h hT h0).symm.trans
      ((ho o).2 rfl))))

/-- **The compression of the Hamiltonian is gauge invariant.** -/
theorem commute_cutoffGauge_cutoffHamiltonian [Finite V] [μ.IsMulLeftInvariant]
    [μ.IsMulRightInvariant] [DecidableEq ι] (hT : IsColourBasis T) (a : E → ℝ)
    (plaq : P → Σ x : V, Λ.Path x x) (β : P → ℂ) (g : V → G) :
    Commute (Matrix.piKronecker (cutoffGauge Λ b s g)) (cutoffHamiltonian Λ b s ev a plaq β) := by
  refine Commute.add_right (Matrix.ext fun z y ↦ ?_) (Commute.sum_right _ _ _ fun p _ ↦
    ((commute_cutoffGauge_cutoffLoop Λ h hF g _).smul_right _).add_right
      ((commute_cutoffGauge_cutoffLoop Λ h hF g _).smul_right _))
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm]
  by_cases h0 : Matrix.piKronecker (cutoffGauge Λ b s g) z y = 0
  · rw [h0, mul_zero, mul_zero]
  · rw [Matrix.piKronecker_apply] at h0
    congr 2
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    exact congrArg (a e * ·) (ev_eq_of_cutoffGauge_ne_zero Λ h hT
      (Finset.prod_ne_zero_iff.mp h0 e (Finset.mem_univ e))).symm

/-! ### The dressing of the vacuum -/

/-- Choose the gauge-invariant dressing together with the underlying cluster solution.
This permits estimates of individual transitions after undressing a physical state. -/
theorem exists_isSymmetricDressing_cutoff_and_cluster [Finite V]
    [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant]
    [DecidableEq ι] (hT : IsColourBasis T) {c : ℝ} (hc : HasLinkGap T c) {o : s}
    (ho : ∀ k, ev k = 0 ↔ k = o) (hev0 : ∀ k, ev k = 0 ↔ ∃ r, b k = algebraMap ℂ (Space D) r)
    {a : E → ℝ} {plaq : P → Σ x : V, Λ.Path x x} {β : P → ℂ} {Δ v : ℝ} {k d : ℕ}
    (hs : IsStrongCoupling Λ (Fintype.card n) a plaq β c Δ v k d) :
    ∃ S, ∃ E₀ : ℝ, ProductVacuum.IsSymmetricDressing (fun _ : E ↦ o)
      (cutoffHamiltonian Λ b s ev a plaq β) (linkGap Δ v k d)
      (Matrix.piKronecker '' Set.range (cutoffGauge Λ b s)) S (E₀ : ℂ) ∧
      ProductVacuum.HasClusterDressing (fun _ : E ↦ o) 2 (cutoffEnergy s ev a)
        (fun p ↦ (plaq p).2.links) (cutoffInteraction Λ b s plaq β).term Δ (√2 ^ k * v) k d
        S (E₀ : ℂ) := by
  have hweak : ProductVacuum.IsWeakPerturbationL2 (fun _ : E ↦ o) (cutoffEnergy s ev a)
      (cutoffInteraction Λ b s plaq β) Δ v k d :=
    { energy_vacuum := fun e ↦ by
        change a e * ev o = 0
        rw [(ho o).2 rfl, mul_zero]
      le_energy := fun e j hj ↦ (hs.le_link e).trans (mul_le_mul_of_nonneg_left
        ((hc.le_of_apply_eq _ _ (h.casimir_eq j)).resolve_left
          fun h0 ↦ hj (Subtype.ext ((ho j).1 ((hev0 j).2 h0))))
        (pos_of_mul_pos_left (hs.pos.trans_le (hs.le_link e)) hc.pos.le).le)
      gap_pos := hs.pos
      card_support_le := fun p ↦ (plaq p).2.card_links_le_length.trans (hs.length_le p)
      one_le := hs.one_le
      card_terms_le := hs.card_le
      nonneg := mul_nonneg (by positivity) hs.nonneg
      weak := hs.weak
      norm_le := fun p ↦ (norm_cutoffInteraction_le Λ s μ hD hU h.haarInner_eq plaq β p).trans
        (hs.plaquette_le p) }
  obtain ⟨S, E₀, hS, he⟩ := hweak.isWeakPerturbationIn.exists_isSymmetricDressing_and_cluster
    (Set.range (cutoffGauge Λ b s))
    (by rintro _ ⟨g, rfl⟩; exact fixesVacuum_cutoffGauge Λ h hT (fun k ↦ (hev0 k).1) ho g)
    (by
      rintro _ ⟨g, rfl⟩ e j j' hjj
      exact congrArg (a e * ·) (ev_eq_of_cutoffGauge_ne_zero Λ h hT hjj))
    (by
      rintro _ ⟨g, rfl⟩
      exact Commute.sum_right _ _ _ fun p _ ↦
        ((commute_cutoffGauge_cutoffLoop Λ h hF g _).smul_right _).add_right
          ((commute_cutoffGauge_cutoffLoop Λ h hF g _).smul_right _))
  refine ⟨S, E₀.re, ?_⟩
  have hne : S.val *ᵥ Pi.single (fun _ : E ↦ o) 1 ≠ 0 := fun h' ↦ by
    have := hS.apply_vacuum
    rw [h'] at this
    exact zero_ne_one this
  rw [ofReal_re_of_mulVec_eq (isHermitian_cutoffHamiltonian Λ s μ hD hU h.haarInner_eq ev a plaq β)
    hne hS.mulVec_eq]
  exact ⟨hS, he⟩

/-- **The dressing of the strong-coupling vacuum on a cutoff of the links**: an invertible matrix
`S` on the configurations that commutes with all gauge transformations, such that `S |0⟩` is the
unique ground state, and such that the energy of every other eigenvector `φ` is above that of the
ground state by at least `δ` times the least number of excited links in `S⁻¹ φ`. -/
theorem exists_isSymmetricDressing_cutoff [Finite V] [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant]
    [DecidableEq ι] (hT : IsColourBasis T) {c : ℝ} (hc : HasLinkGap T c) {o : s}
    (ho : ∀ k, ev k = 0 ↔ k = o) (hev0 : ∀ k, ev k = 0 ↔ ∃ r, b k = algebraMap ℂ (Space D) r)
    {a : E → ℝ} {plaq : P → Σ x : V, Λ.Path x x} {β : P → ℂ} {Δ v : ℝ} {k d : ℕ}
    (hs : IsStrongCoupling Λ (Fintype.card n) a plaq β c Δ v k d) :
    ∃ S, ∃ E₀ : ℝ, ProductVacuum.IsSymmetricDressing (fun _ : E ↦ o)
      (cutoffHamiltonian Λ b s ev a plaq β) (linkGap Δ v k d)
      (Matrix.piKronecker '' Set.range (cutoffGauge Λ b s)) S (E₀ : ℂ) := by
  obtain ⟨S, E₀, hS, _⟩ := exists_isSymmetricDressing_cutoff_and_cluster Λ h hF hT hc ho hev0 hs
  exact ⟨S, E₀, hS⟩

end Gauge

end YangMills

end LGT

end
