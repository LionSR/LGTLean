/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.ElectricConfinement
import LGTLean.Examples.GaugeInvariantEigenbasis
import LGTLean.Examples.MagneticDeconfinement
import LGTLean.Examples.ThermalDisorder
import LGTLean.Reduction.ThermalCharges
import QICLean.Analysis.Norm.L2OpNormReindex

/-!
# Linear confinement in a window of temperatures, with the magnetic term

The pure gauge theory of a compact group `G` of unitary `N × N` matrices on a finite lattice,
without a cutoff of the links, with

`H = Σ_e a_e E_e² + Σ_p (β_p tr U_p + h.c.)`.

Let `G` contain `ω 1` with `ω ≠ 1`, for example the centre of `SU(N)`, `N ≥ 2`, and let the electric
energy of a link have a gap. For the temperatures `T` with

`|β_p| / ε₀ ≤ T ≤ a_e / y₀` for all links `e` and plaquettes `p`,

`|Z_{xy}| ≤ C e^{-|x-y|} Z` for all vertices `x`, `y`, uniformly in the size of the lattice
(`LGT.YangMills.exists_norm_staticPartition_window_le`). Here `Z = ∫ Z(g) dg`,
`Z_{xy} = ∫ tr g_x (tr g_y)* Z(g) dg` and `Z(g) = Tr (e^{-H/T} Γ(g))`. The constants depend on `N`,
the gap, the spectrum of a link, and on the number of links and plaquettes at a vertex. The phases
of the couplings `β_p` are arbitrary. So the free energy of a static quark and antiquark grows at
least linearly with their distance.

*Proof.* At `x` put matter that is empty or has the charge of a quark, at `y` matter that is empty
or has the charge of an antiquark. The states with a charge at `x` and none at `y` do not
contribute, by the symmetry of the centre. So the correlation of "charge at `x`" and "no charge at
`y`" is `- Z_{xy} Z / (Z + Z_{xy})²`. It decays exponentially by the expansion at temperatures above
the magnetic and below the electric energies (`LGTLean/Reduction/ThermalCharges.lean`), and
`|Z_{xy}| ≤ N² Z` since `Z(g) ≥ 0` (`LGT.YangMills.IsPureThermal.loopPartition_nonneg`). The
expansion is for finitely many states of a link with constants that do not depend on their number;
the law `Z(g)` is the uniform limit (`LGT.YangMills.IsPureThermal.exists_linkBox`).

**Scope.** The window is empty unless `|β_p| y₀ ≤ ε₀ a_e`, that is, for a small magnetic term. Below
it, for `T → 0` at fixed `β ≠ 0`, nothing is proved here.
-/

open ManyBody Matrix MeasureTheory LGT.RepFunctions
open scoped Matrix.Norms.L2Operator InnerProductSpace lp TensorProduct ComplexOrder

noncomputable section

universe uκ

namespace LGT

namespace YangMills

/-! ### The matter with a charge -/

section Matter

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The states of a charge or of no charge. -/
abbrev ChargeStates (n : Type*) [Fintype n] : Type uκ := ULift.{uκ} (Unit ⊕ Fin (Fintype.card n))

/-- The labels of the states. -/
def chargeStatesEquiv (n : Type*) [Fintype n] : ChargeStates.{uκ} n ≃ Unit ⊕ n :=
  Equiv.ulift.trans (Equiv.sumCongr (Equiv.refl _) (Fintype.equivFin n).symm)

/-- The matrix `c ⊕ U` on the states without and with a charge. -/
def blockMatrix (c : ℂ) (U : Matrix n n ℂ) :
    Matrix (ChargeStates.{uκ} n) (ChargeStates.{uκ} n) ℂ :=
  (fromBlocks (c • 1) 0 0 U).submatrix (chargeStatesEquiv n) (chargeStatesEquiv n)

omit [DecidableEq n] in
theorem blockMatrix_mul (c c' : ℂ) (U U' : Matrix n n ℂ) :
    blockMatrix.{uκ} c U * blockMatrix c' U' = blockMatrix (c * c') (U * U') := by
  rw [blockMatrix, blockMatrix, submatrix_mul_equiv, fromBlocks_multiply]
  simp [blockMatrix, smul_smul, mul_comm]

omit [DecidableEq n] in
theorem trace_blockMatrix (c : ℂ) (U : Matrix n n ℂ) :
    (blockMatrix.{uκ} c U).trace = c + U.trace := by
  have h1 : (blockMatrix.{uκ} c U).trace =
      (fromBlocks (c • 1 : Matrix Unit Unit ℂ) 0 0 U).trace :=
    Fintype.sum_equiv (chargeStatesEquiv n) _ _ fun _ ↦ rfl
  rw [h1, trace_fromBlocks]
  simp

theorem blockMatrix_one : blockMatrix.{uκ} 1 (1 : Matrix n n ℂ) = 1 := by
  rw [blockMatrix, one_smul, fromBlocks_one, submatrix_one_equiv]

omit [DecidableEq n] in
theorem conjTranspose_blockMatrix (c : ℂ) (U : Matrix n n ℂ) :
    (blockMatrix.{uκ} c U)ᴴ = blockMatrix (star c) Uᴴ := by
  rw [blockMatrix, conjTranspose_submatrix, fromBlocks_conjTranspose]
  simp [blockMatrix]

/-- A matrix whose square is a projection is a contraction. -/
theorem norm_le_one_of_projection {X : Type*} [Fintype X] [DecidableEq X] {M P : Matrix X X ℂ}
    (hM : Mᴴ * M = P) (hP : Pᴴ * P = P) : ‖M‖ ≤ 1 := by
  have h1 : ∀ {A B : Matrix X X ℂ}, Aᴴ * A = B → ‖A‖ * ‖A‖ = ‖B‖ := fun {A B} h ↦ by
    rw [← h, ← star_eq_conjTranspose, CStarRing.norm_star_mul_self]
  have h2 := h1 hM
  have h3 := h1 hP
  have h4 : ‖P‖ ≤ 1 := by
    rcases (norm_nonneg P).eq_or_lt with h0 | h0
    · rw [← h0]; exact zero_le_one
    · exact (mul_right_cancel₀ h0.ne' (h3.trans (one_mul _).symm)).le
  nlinarith [norm_nonneg M]

theorem norm_blockMatrix_unitary {U : Matrix n n ℂ} (hU : Uᴴ * U = 1) :
    ‖blockMatrix.{uκ} 1 U‖ ≤ 1 :=
  norm_le_one_of_projection (P := 1) (by
    rw [conjTranspose_blockMatrix, blockMatrix_mul, hU, star_one, one_mul, blockMatrix_one])
    (by rw [conjTranspose_one, one_mul])

theorem norm_blockMatrix_one_zero : ‖blockMatrix.{uκ} 1 (0 : Matrix n n ℂ)‖ ≤ 1 := by
  have h1 : (blockMatrix.{uκ} 1 (0 : Matrix n n ℂ))ᴴ * blockMatrix 1 0 = blockMatrix 1 0 := by
    rw [conjTranspose_blockMatrix, blockMatrix_mul, star_one, one_mul, mul_zero]
  exact norm_le_one_of_projection h1 h1

theorem norm_blockMatrix_zero_one : ‖blockMatrix.{uκ} 0 (1 : Matrix n n ℂ)‖ ≤ 1 := by
  have h1 : (blockMatrix.{uκ} 0 (1 : Matrix n n ℂ))ᴴ * blockMatrix 0 1 = blockMatrix 0 1 := by
    rw [conjTranspose_blockMatrix, blockMatrix_mul, star_zero, mul_zero, conjTranspose_one,
      mul_one]
  exact norm_le_one_of_projection h1 h1

omit [DecidableEq n] in
theorem continuous_blockMatrix {X : Type*} [TopologicalSpace X] (c : ℂ) {f : X → Matrix n n ℂ}
    (hf : Continuous f) : Continuous fun x ↦ blockMatrix.{uκ} c (f x) :=
  (continuous_const.matrix_fromBlocks continuous_const continuous_const hf).matrix_submatrix _ _

end Matter

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] {μ : Measure G} [IsProbabilityMeasure μ]
  [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] {n : Type*} [Fintype n] [DecidableEq n]
  {D : G →* Matrix n n ℂ} {hD : Continuous D} {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ}
  {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → lieAlgebra D} {κ : Type uκ}
  {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {c₀ : ℝ}

/-! ### The links below a cutoff -/

section Link

variable (hb : IsLinkBasis μ hD hU T b ev o c₀) (hT : IsColourBasis T) (r : ℝ)
  [Fintype {k // ev k ≤ r}]

include hb

omit [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] [DecidableEq ι] in
theorem norm_boxMatrix_le {A : Module.End ℂ (Space D)}
    (hA : ∀ f f', haarInner μ hD hU (A f) (A f') = haarInner μ hD hU f f') [DecidableEq κ] :
    ‖boxMatrix b (ev · ≤ r) A‖ ≤ 1 := by
  have h1 : IsL2Bounded b A 1 := fun f ↦ by
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_toL2, norm_sq_toL2,
      ← hb.haarInner_eq, ← hb.haarInner_eq, hA]
  have h2 : boxMatrix b (ev · ≤ r) A =
      compressMatrix (Function.Embedding.subtype _) (extendL2 b A) := by
    ext k l
    rw [compressMatrix_apply, boxMatrix_apply, ← toL2_basis_eq_ketL2 (b := b), extendL2_toL2 h1,
      toL2_apply]
    rfl
  rw [h2]
  exact (norm_compressMatrix_le _ _).trans (norm_extendL2_le zero_le_one h1)

omit [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] in
include hT in
theorem boxMatrix_leftHom_mul_rightHom (g g' : G) :
    boxMatrix b (ev · ≤ r) (leftHom D g * rightHom D g') =
      boxMatrix b (ev · ≤ r) (leftHom D g) * boxMatrix b (ev · ≤ r) (rightHom D g') :=
  boxMatrix_mul_of_commute_right hb.casimir_eq _ (commute_casimir_rightHom T g')

include hT in
theorem commute_boxMatrix (g g' : G) : Commute (boxMatrix b (ev · ≤ r) (leftHom D g))
    (boxMatrix b (ev · ≤ r) (rightHom D g')) := by
  rw [Commute, SemiconjBy, ← boxMatrix_leftHom_mul_rightHom hb hT,
    ← boxMatrix_mul_of_commute_left hb.casimir_eq (commute_casimir_rightHom T g') _,
    (commute_leftHom_rightHom g g').eq]

omit [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] [DecidableEq ι] in
/-- The translations fix the constant function. -/
theorem translation_vacuum (x y : G) : (leftHom D x * rightHom D y) (b o) = b o := by
  obtain ⟨r, hr⟩ := hb.vacuum
  rw [hr]
  exact RepFunctions.ext fun u ↦ rfl

omit [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] [DecidableEq ι] in
theorem boxMatrix_mul_vacuum [DecidableEq κ] (hr : ev o ≤ r) {A : Module.End ℂ (Space D)}
    (hA : A (b o) = b o) : boxMatrix b (ev · ≤ r) A *
      diagonal (fun x : {k // ev k ≤ r} ↦ if x = ⟨o, hr⟩ then (1 : ℂ) else 0) =
        diagonal fun x ↦ if x = ⟨o, hr⟩ then 1 else 0 := by
  ext k l
  rw [mul_diagonal, diagonal_apply, boxMatrix_apply]
  by_cases hl : l = ⟨o, hr⟩
  · subst hl
    rw [ite_eq_left rfl, mul_one, hA, b.repr_self, Finsupp.single_apply]
    by_cases hk : k = ⟨o, hr⟩
    · subst hk
      simp
    · have h1 : o ≠ k := fun h ↦ hk (Subtype.ext h.symm)
      rw [ite_eq_right (Ne.symm h1), ite_eq_right hk]
  · rw [ite_eq_right hl, mul_zero]
    split_ifs with h1 h2
    · exact absurd (h1 ▸ h2) hl
    all_goals rfl

omit hb [Fintype {k // ev k ≤ r}] in
include hD in
theorem continuous_boxMatrix : (Continuous fun g ↦ boxMatrix b (ev · ≤ r) (leftHom D g)) ∧
    Continuous fun g ↦ boxMatrix b (ev · ≤ r) (rightHom D g) := by
  constructor
  · refine continuous_matrix fun k l ↦ ?_
    have h1 : Continuous fun (g : G) (i : Bool) ↦ cond i g 1 :=
      continuous_pi fun i ↦ by
        cases i
        exacts [continuous_const, continuous_id]
    refine ((continuous_repr_leftHom_mul_rightHom (b := b) (hD := hD) true false (b l) k).comp
      h1).congr fun g ↦ ?_
    change b.repr ((leftHom D g * rightHom D 1) (b l)) k = b.repr (leftHom D g (b l)) k
    rw [map_one, mul_one]
  · refine continuous_matrix fun k l ↦ ?_
    have h1 : Continuous fun (g : G) (i : Bool) ↦ cond i g 1 :=
      continuous_pi fun i ↦ by
        cases i
        exacts [continuous_const, continuous_id]
    refine ((continuous_repr_leftHom_mul_rightHom (b := b) (hD := hD) false true (b l) k).comp
      h1).congr fun g ↦ ?_
    change b.repr ((leftHom D 1 * rightHom D g) (b l)) k = b.repr (rightHom D g (b l)) k
    rw [map_one, one_mul]

include hT in
/-- The Gibbs weights of the excited states of a link. -/
theorem exists_sum_excited_le :
    ∃ M : ℝ, 0 < M ∧ ∀ s, 1 ≤ s → ∀ F : Finset κ, o ∉ F →
      ∑ k ∈ F, Real.exp (-(s * ev k)) ≤ M * Real.exp (-(s * c₀)) := by
  have hs1 := summable_exp_ev hb hT one_pos
  set M := ∑' k, Real.exp (-(1 * ev k)) with hM
  have hM0 : 0 < M := hs1.tsum_pos (fun _ ↦ (Real.exp_pos _).le) o (Real.exp_pos _)
  refine ⟨Real.exp c₀ * M, by positivity, fun s hs F hF ↦ ?_⟩
  have h1 : ∀ k ∈ F, Real.exp (-(s * ev k)) ≤
      Real.exp (-((s - 1) * c₀)) * Real.exp (-(1 * ev k)) := fun k hk ↦ by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    nlinarith [mul_le_mul_of_nonneg_left (hb.le_ev k fun h ↦ hF (h ▸ hk)) (sub_nonneg.2 hs)]
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (hs1.sum_le_tsum F fun _ _ ↦ (Real.exp_pos _).le)
    (Real.exp_pos _).le).trans_eq ?_
  rw [← hM, show -((s - 1) * c₀) = c₀ + -(s * c₀) by ring, Real.exp_add]
  ring

end Link

/-! ### The mean of a charged function -/

section Centre

/-- A function that is multiplied by `ω ≠ 1` under a translation has the mean zero. -/
theorem integral_eq_zero_of_translation {X : Type*} [MeasurableSpace X] {ρ : Measure X} {t : X → X}
    (ht : MeasurePreserving t ρ ρ) {f : X → ℂ} (hf : AEStronglyMeasurable f ρ) {ω : ℂ} (hω : ω ≠ 1)
    (h : ∀ x, f (t x) = ω * f x) : ∫ x, f x ∂ρ = 0 := by
  have h1 : ∫ x, f (t x) ∂ρ = ∫ x, f x ∂ρ := by
    rw [← integral_map ht.measurable.aemeasurable (by rwa [ht.map_eq]), ht.map_eq]
  simp only [h] at h1
  rw [integral_const_mul] at h1
  have h2 : (ω - 1) * ∫ x, f x ∂ρ = 0 := by rw [sub_mul, h1, one_mul, sub_self]
  exact (mul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 hω)

end Centre

/-! ### The matter with a charge at `x` and an opposite charge at `y` -/

section Charges

variable {V : Type*} [DecidableEq V]

variable (D) in
/-- The representation of the charge at `x`, the conjugate one at `y`, and no charge elsewhere. -/
def pairBlock (x y v : V) (g : G) : Matrix (ChargeStates.{uκ} n) (ChargeStates.{uκ} n) ℂ :=
  if v = x then blockMatrix 1 (D g) else if v = y then blockMatrix 1 (D g)ᴴᵀ else blockMatrix 1 0

omit [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G] in
include hD in
theorem continuous_pairBlock (x y v : V) : Continuous (pairBlock.{uκ} D x y v) := by
  unfold pairBlock
  refine continuous_if_const _ (fun _ ↦ continuous_blockMatrix 1 hD) fun _ ↦
    continuous_if_const _ (fun _ ↦ continuous_blockMatrix 1
      hD.matrix_conjTranspose.matrix_transpose) fun _ ↦ continuous_const

omit [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G]
  [TopologicalSpace G] in
include hU in
theorem norm_pairBlock_le (x y v : V) (g : G) : ‖pairBlock.{uκ} D x y v g‖ ≤ 1 := by
  have h1 : (D g)ᴴ * D g = 1 := Matrix.mem_unitaryGroup_iff'.1 (hU g)
  unfold pairBlock
  split_ifs
  · exact norm_blockMatrix_unitary h1
  · refine norm_blockMatrix_unitary ?_
    have h2 : ((D g)ᴴᵀ)ᴴ = (D g)ᵀ := by
      ext i j
      simp
    rw [h2, ← transpose_mul, h1, transpose_one]
  · exact norm_blockMatrix_one_zero

omit [DecidableEq n] in
theorem trace_conj (A : Matrix n n ℂ) : Aᴴᵀ.trace = star A.trace := by
  rw [trace_transpose, trace_conjTranspose]

variable (hω : ∃ (z₀ : G) (ω : ℂ), ω ≠ 1 ∧ D z₀ = ω • 1)

omit [μ.IsOpenPosMeasure] in
omit [IsProbabilityMeasure μ] in
include hD hω in
theorem integral_trace_eq_zero : ∫ g, (D g).trace ∂μ = 0 := by
  obtain ⟨z₀, ω, hω, hz₀⟩ := hω
  refine integral_eq_zero_of_translation (measurePreserving_mul_left μ z₀)
    hD.matrix_trace.aestronglyMeasurable_of_compactSpace hω fun g ↦ ?_
  rw [map_mul, hz₀, smul_mul, one_mul, trace_smul, smul_eq_mul]

omit [μ.IsOpenPosMeasure] in
include hD hω in
theorem integral_trace_pairBlock (x y v : V) :
    ∫ g, (pairBlock.{uκ} D x y v g).trace ∂μ = 1 := by
  have h0 := integral_trace_eq_zero (μ := μ) (hD := hD) hω
  have hi : Integrable (fun g ↦ (D g).trace) μ :=
    hD.matrix_trace.integrable_of_hasCompactSupport (.of_compactSpace _)
  unfold pairBlock
  split_ifs
  · simp only [trace_blockMatrix]
    rw [integral_add (integrable_const _) hi, h0]
    simp
  · simp only [trace_blockMatrix, trace_conj]
    have h1 : ∫ g, star (D g).trace ∂μ = 0 := by
      have h2 := integral_conj (μ := μ) (f := fun g ↦ (D g).trace)
      rw [h0, map_zero] at h2
      exact h2
    rw [integral_add (f := fun _ ↦ (1 : ℂ)) (g := fun g ↦ star (D g).trace)
      (integrable_const _) (hD.matrix_trace.star.integrable_of_hasCompactSupport
      (.of_compactSpace _)), h1]
    simp
  · simp [trace_blockMatrix]

end Charges

/-! ### The lattice below a cutoff -/

section Box

variable {V E P : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype P]
  [DecidableEq P] [DecidableEq κ] {Λ : Lattice V E} {plaq : P → Σ x : V, Λ.Path x x} {a : E → ℝ}
  {β : P → ℂ} {β₀ : ℝ}

/-- The matrix of a local operator is local. -/
theorem compressMatrix_linkBox_mem {r : ℝ} [Fintype {k // ev k ≤ r}] {A : Finset E}
    {O : ConfigL2 E κ →L[ℂ] ConfigL2 E κ} (hO : O ∈ (configNet E κ).region A) :
    compressMatrix (linkBox E ev r) O ∈ supportedOperators (fun _ : E ↦ {k // ev k ≤ r}) A := by
  rw [mem_configNet_region_iff] at hO
  refine mem_supportedOperators_iff.2 ⟨fun x y ⟨e, he, hne⟩ ↦
    hO.1 _ _ ⟨e, he, fun h ↦ hne (Subtype.ext h)⟩, fun x y x' y' h1 h2 h3 h4 ↦
      hO.2 _ _ _ _ (fun e he ↦ congrArg Subtype.val (h1 e he))
        (fun e he ↦ congrArg Subtype.val (h2 e he)) (fun e he ↦ congrArg Subtype.val (h3 e he))
          fun e he ↦ congrArg Subtype.val (h4 e he)⟩

variable (hb : IsLinkBasis μ hD hU T b ev o c₀) (hT : IsColourBasis T)
  (hω : ∃ (z₀ : G) (ω : ℂ), ω ≠ 1 ∧ D z₀ = ω • 1)

omit [Fintype V] [Fintype P] [DecidableEq P] in
include hT hω in
/-- **The links below a cutoff with two charges** satisfy the assumptions of
`LGTLean/Reduction/ThermalCharges.lean`. -/
theorem isChargedLinks_linkBox {r : ℝ} [Fintype {k // ev k ≤ r}] (hr : ev o ≤ r)
    (hlen : ∀ p, (plaq p).2.links.Nonempty) (hβ₀ : 0 ≤ β₀) {ε : ℝ}
    (hex : ∀ e, ∀ F : Finset κ, o ∉ F → ∑ k ∈ F, Real.exp (-(β₀ * (a e * ev k))) ≤ ε)
    (hε : ε ≤ 1) (x y : V) :
    IsChargedLinks μ (fun g ↦ boxMatrix b (ev · ≤ r) (leftHom D g))
      (fun g ↦ boxMatrix b (ev · ≤ r) (rightHom D g)) (⟨o, hr⟩ : {k // ev k ≤ r})
      (pairBlock.{uκ} D x y) (fun e k ↦ a e * ev k)
      (fun p ↦ compressMatrix (linkBox E ev r) (hb.magneticOperator (β p) (plaq p).2.steps))
      (fun p ↦ (plaq p).2.links) β₀ ε where
  continuous_left := (continuous_boxMatrix (hD := hD) r).1
  continuous_right := (continuous_boxMatrix (hD := hD) r).2
  continuous_matter := continuous_pairBlock (hD := hD) x y
  commute := commute_boxMatrix hb hT r
  norm_left g := norm_boxMatrix_le hb r (haarInner_leftHom μ hD hU g)
  norm_right g := by
    have := isMulRightInvariant_of_compactSpace μ
    exact norm_boxMatrix_le hb r (haarInner_rightHom μ hD hU g)
  norm_matter := norm_pairBlock_le (hU := hU) x y
  left_vacuum g := boxMatrix_mul_vacuum hb r hr (by
    have h1 := translation_vacuum hb g 1
    rwa [map_one, mul_one] at h1)
  right_vacuum g := boxMatrix_mul_vacuum hb r hr (by
    have h1 := translation_vacuum hb 1 g
    rwa [map_one, one_mul] at h1)
  integral_matter := integral_trace_pairBlock (hD := hD) hω x y
  term_mem p := compressMatrix_linkBox_mem (hb.magneticOperator_mem
    (fun t ht ↦ (plaq p).2.mem_links_of_mem_steps ht) _)
  isHermitian_term p := by
    rw [Matrix.IsHermitian, conjTranspose_compressMatrix,
      (hb.isSelfAdjoint_magneticOperator _ _).adjoint_eq]
  nonempty_term := hlen
  beta_nonneg := hβ₀
  vacuum_energy e := by simp [hb.ev_vacuum]
  excited_le e := by
    have h1 := hex e ((Finset.univ.erase (⟨o, hr⟩ : {k // ev k ≤ r})).map
      (Function.Embedding.subtype _)) (by simp)
    rwa [Finset.sum_map] at h1
  excited_le_one := hε

end Box

/-! ### The limit of the cutoff -/

section Limit

variable {V E P η : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype P]
  [DecidableEq κ] {Λ : Lattice V E} {plaq : P → Σ x : V, Λ.Path x x} {a : E → ℝ}
  {β : P → ℂ} {β₀ : ℝ} {ψ : η → ConfigL2 E κ} {lam p : η → ℝ} {z : ℝ}
  {hb : IsLinkBasis μ hD hU T b ev o c₀} (hT : IsColourBasis T)

include hT in
/-- **The law of the loops is a uniform limit of those below a cutoff.** -/
theorem IsPureThermal.exists_linkBox (h : IsPureThermal hb Λ plaq a β β₀ ψ lam p z)
    (ha : ∀ e, 0 ≤ a e) (hβ₀ : 0 < β₀) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (r : ℝ) (_ : Fintype {k // ev k ≤ r}) (w : ℂ), ev o ≤ r ∧ ∀ g,
      ‖(z : ℂ)⁻¹ * loopPartition b Λ β₀ ψ lam g - w⁻¹ * linkTrace Λ.src Λ.dst
        (fun g ↦ boxMatrix b (ev · ≤ r) (leftHom D g))
        (fun g ↦ boxMatrix b (ev · ≤ r) (rightHom D g)) (fun e k ↦ a e * ev k)
        (fun p ↦ compressMatrix (linkBox E ev r) (hb.magneticOperator (β p) (plaq p).2.steps))
        β₀ g‖ ≤ δ := by
  have hev := hb.ev_nonneg_of_isColourBasis hT
  set S := ∑ i, hb.magneticOperator (β i) (plaq i).2.steps with hS
  have hSs : IsSelfAdjoint S := isSelfAdjoint_sum _ fun _ _ ↦ hb.isSelfAdjoint_magneticOperator _ _
  have hf : Filter.Tendsto (fun t : ℝ ↦ 2 * √(2 * t + β₀ * ‖S‖ * √t)) (nhdsWithin 0 (Set.Ioi 0))
      (nhds 0) := by
    have h1 : Continuous fun t : ℝ ↦ 2 * √(2 * t + β₀ * ‖S‖ * √t) := by fun_prop
    have h2 := h1.tendsto 0
    simp only [mul_zero, Real.sqrt_zero, add_zero] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  obtain ⟨t, ⟨ht0, ht1⟩, htδ⟩ : ∃ t : ℝ, (0 < t ∧ t < 1) ∧ 2 * √(2 * t + β₀ * ‖S‖ * √t) ≤ δ :=
    ((show ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), t ∈ Set.Ioo (0 : ℝ) 1 from
      Ioo_mem_nhdsGT zero_lt_one).and (hf.eventually (ge_mem_nhds hδ))).exists
  obtain ⟨F, hF⟩ := h.thermal.exists_finset_weight_le ht0
  set r : ℝ := ∑ x ∈ F, ∑ e, ev (x e) with hr
  let _ : Fintype {k // ev k ≤ r} := (hb.finite r).fintype
  have hr0 : ev o ≤ r := by
    rw [hb.ev_vacuum]
    exact Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun e _ ↦ hev _
  have hj : ∀ x ∈ F, (∃ k, ψ k x ≠ 0) → x ∈ Set.range (linkBox E ev r) := fun x hx _ ↦ by
    refine ⟨fun e ↦ ⟨x e, ?_⟩, rfl⟩
    exact (Finset.single_le_sum (f := fun e ↦ ev (x e)) (fun _ _ ↦ hev _)
      (Finset.mem_univ e)).trans (Finset.single_le_sum
        (f := fun x : E → κ ↦ ∑ e, ev (x e))
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hev _) hx)
  set H := diagonal (fun x ↦ ((∑ e, a e * ev (linkBox E ev r x e) : ℝ) : ℂ)) +
    compressMatrix (linkBox E ev r) S with hH
  have hHh : H.IsHermitian := by
    refine IsHermitian.add (isHermitian_diagonal_of_self_adjoint _
      (funext fun _ ↦ Complex.conj_ofReal _)) ?_
    rw [Matrix.IsHermitian, conjTranspose_compressMatrix, hSs.adjoint_eq]
  obtain ⟨-, h2⟩ := h.thermal.norm_expectation_sub_trace_le
    (fun x ↦ Finset.sum_nonneg fun e _ ↦ mul_nonneg (ha e) (hev _)) hSs hβ₀ (linkBox E ev r) hH hHh
    (P := 1) isHermitian_one (Matrix.one_mul _) (Commute.one_left _) (fun k ↦ Matrix.one_mulVec _)
    (fun f _ ↦ h.complete _) ht0 ht1 (hF _ hj)
  refine ⟨r, inferInstance, (NormedSpace.exp (-(β₀ • H))).trace, hr0, fun g ↦ ?_⟩
  have h3 : HasSum (fun k ↦ (p k : ℂ) * ⟪ψ k, linksGaugeL2 b Λ g (ψ k)⟫_ℂ)
      ((z : ℂ)⁻¹ * loopPartition b Λ β₀ ψ lam g) := by
    refine ((h.thermal.summable_twistedPartition _).hasSum.mul_left (z : ℂ)⁻¹).congr_fun fun k ↦ ?_
    rw [h.thermal.weight_eq]
    push_cast
    ring
  have h4 := h2 _ h3
  have h5 : ‖linksGaugeL2 b Λ g‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ by
      rw [one_mul]
      exact norm_linksGaugeL2_apply_le (hb := hb) g f
  have h6 : (compressMatrix (linkBox E ev r) (linksGaugeL2 b Λ g)) = piKronecker fun e ↦
      boxMatrix b (ev · ≤ r) (leftHom D (g (Λ.src e))) *
        boxMatrix b (ev · ≤ r) (rightHom D (g (Λ.dst e))) := by
    ext x y
    rw [compressMatrix_apply, linksGaugeL2_ketL2 hb, piKronecker_apply]
    refine Finset.prod_congr rfl fun e _ ↦ ?_
    rw [← boxMatrix_leftHom_mul_rightHom hb hT r]
    rfl
  rw [one_mul, smul_mul, trace_smul, smul_eq_mul, trace_mul_comm, h6] at h4
  have h7 : compressMatrix (linkBox E ev r) S = ∑ i, compressMatrix (linkBox E ev r)
      (hb.magneticOperator (β i) (plaq i).2.steps) := compressMatrix_sum _ _ _
  rw [hH, h7] at h4 ⊢
  refine h4.trans (le_trans ?_ htδ)
  calc _ ≤ 2 * 1 * √(2 * t + β₀ * ‖S‖ * √t) := by gcongr
    _ = _ := by ring

omit [DecidableEq κ] in
omit [μ.IsOpenPosMeasure] [DecidableEq ι] in
include hb in
/-- The law of the loops is invariant under a central element at all vertices. -/
theorem loopPartition_central {z₀ : G} (hz₀ : ∀ u, z₀ * u = u * z₀) (g : V → G) :
    loopPartition b Λ β₀ ψ lam (fun v ↦ z₀ * g v) = loopPartition b Λ β₀ ψ lam g := by
  have h1 : linksGaugeL2 b Λ (fun v ↦ z₀ * g v) = linksGaugeL2 b Λ g := by
    refine ext_ketL2 fun y ↦ lp.ext (funext fun x ↦ ?_)
    rw [linksGaugeL2_ketL2 hb, linksGaugeL2_ketL2 hb]
    refine Finset.prod_congr rfl fun e _ ↦ ?_
    have h2 : leftHom D (z₀ * g (Λ.src e)) * rightHom D (z₀ * g (Λ.dst e)) =
        leftHom D (g (Λ.src e)) * rightHom D (g (Λ.dst e)) := by
      refine LinearMap.ext fun f ↦ RepFunctions.ext fun u ↦ ?_
      refine congrArg (fun v ↦ f.val v) (?_ : (z₀ * g (Λ.src e))⁻¹ * u * (z₀ * g (Λ.dst e)) =
        (g (Λ.src e))⁻¹ * u * g (Λ.dst e))
      rw [_root_.mul_inv_rev, ← mul_assoc, mul_assoc ((g (Λ.src e))⁻¹ * z₀⁻¹) u z₀, ← hz₀ u]
      group
    rw [h2]
  rw [loopPartition, loopPartition, h1]

end Limit

/-! ### The theorem -/

section Theorem

/-- An inequality between integrals passes to a uniform limit of the weights. -/
theorem norm_sub_le_of_uniform {X : Type*} [MeasurableSpace X] {ρ : Measure X}
    [IsProbabilityMeasure ρ] {ζ : X → ℂ} {Q₀ Q₁ Q₂ Q₃ : X → ℂ} {C K : ℝ}
    (hQ : ∀ Q ∈ ({Q₀, Q₁, Q₂, Q₃} : Set (X → ℂ)), (∀ x, ‖Q x‖ ≤ C) ∧
      Integrable (fun x ↦ ζ x * Q x) ρ)
    (h : ∀ δ > 0, ∃ ζ' : X → ℂ, (∀ x, ‖ζ x - ζ' x‖ ≤ δ) ∧
      (∀ Q ∈ ({Q₀, Q₁, Q₂, Q₃} : Set (X → ℂ)), Integrable (fun x ↦ ζ' x * Q x) ρ) ∧
      ‖(∫ x, ζ' x * Q₀ x ∂ρ) * (∫ x, ζ' x * Q₁ x ∂ρ) -
        (∫ x, ζ' x * Q₂ x ∂ρ) * ∫ x, ζ' x * Q₃ x ∂ρ‖ ≤ K * ‖∫ x, ζ' x * Q₁ x ∂ρ‖ ^ 2) :
    ‖(∫ x, ζ x * Q₀ x ∂ρ) * (∫ x, ζ x * Q₁ x ∂ρ) -
      (∫ x, ζ x * Q₂ x ∂ρ) * ∫ x, ζ x * Q₃ x ∂ρ‖ ≤ K * ‖∫ x, ζ x * Q₁ x ∂ρ‖ ^ 2 := by
  choose f hf1 hf2 hf3 using fun n : ℕ ↦ h (1 / ((n : ℝ) + 1)) (by positivity)
  have hlim : ∀ Q ∈ ({Q₀, Q₁, Q₂, Q₃} : Set (X → ℂ)), Filter.Tendsto
      (fun n ↦ ∫ x, f n x * Q x ∂ρ) Filter.atTop (nhds (∫ x, ζ x * Q x ∂ρ)) := fun Q hQm ↦ by
    obtain ⟨hC, hi⟩ := hQ Q hQm
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _)
      (g := fun n : ℕ ↦ 1 / ((n : ℝ) + 1) * C) (fun n ↦ ?_) ?_)
    · rw [← integral_sub (hf2 n Q hQm) hi]
      refine (norm_integral_le_of_norm_le_const (C := 1 / ((n : ℝ) + 1) * C)
        (.of_forall fun x ↦ ?_)).trans_eq (by simp)
      rw [← sub_mul, norm_mul, norm_sub_rev]
      exact mul_le_mul (hf1 n x) (hC x) (norm_nonneg _) (by positivity)
    · simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const C
  have h0 := hlim Q₀ (by simp)
  have h1 := hlim Q₁ (by simp)
  have h2 := hlim Q₂ (by simp)
  have h3 := hlim Q₃ (by simp)
  exact le_of_tendsto_of_tendsto' ((h0.mul h1).sub (h2.mul h3)).norm
    ((h1.norm.pow 2).const_mul K) hf3

variable {V E P η : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype P]
  {Λ : Lattice V E} {plaq : P → Σ x : V, Λ.Path x x} {a : E → ℝ}
  {β : P → ℂ} {β₀ : ℝ} {ψ : η → ConfigL2 E κ} {lam p : η → ℝ} {z : ℝ}
  {hb : IsLinkBasis μ hD hU T b ev o c₀}

/-- The product over the vertices of the traces of the matter. -/
def pairWeight (D : G →* Matrix n n ℂ) (x y : V)
    (B : V → Matrix (ChargeStates.{uκ} n) (ChargeStates.{uκ} n) ℂ) (g : V → G) : ℂ :=
  ∏ v, (pairBlock.{uκ} D x y v (g v) * B v).trace

omit [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G] in
include hD in
theorem continuous_pairWeight (x y : V)
    (B : V → Matrix (ChargeStates.{uκ} n) (ChargeStates.{uκ} n) ℂ) :
    Continuous (pairWeight D x y B) :=
  continuous_finsetProd _ fun v _ ↦ (((continuous_pairBlock (hD := hD) x y v).comp
    (continuous_apply v)).mul continuous_const).matrix_trace

omit [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G]
  [TopologicalSpace G] in
/-- The weights for the four choices of the matrices at `x` and `y`. -/
theorem pairWeight_eq {x y : V} (hxy : x ≠ y) (g : V → G) :
    pairWeight.{uκ} D x y 1 g = (1 + (D (g x)).trace) * (1 + star (D (g y)).trace) ∧
    pairWeight.{uκ} D x y (Function.update 1 x (blockMatrix 0 1)) g =
      (D (g x)).trace * (1 + star (D (g y)).trace) ∧
    pairWeight.{uκ} D x y (Function.update 1 y (blockMatrix 1 0)) g =
      1 + (D (g x)).trace ∧
    pairWeight.{uκ} D x y (Function.update (Function.update 1 x (blockMatrix 0 1)) y
      (blockMatrix 1 0)) g = (D (g x)).trace := by
  have hx : pairBlock.{uκ} D x y x (g x) = blockMatrix 1 (D (g x)) := ite_eq_left rfl
  have hy : pairBlock.{uκ} D x y y (g y) = blockMatrix 1 (D (g y))ᴴᵀ :=
    (ite_eq_right hxy.symm).trans (ite_eq_left rfl)
  have hv : ∀ v, v ≠ x ∧ v ≠ y → (pairBlock.{uκ} D x y v (g v) * 1).trace = 1 := fun v hv ↦ by
    rw [pairBlock, ite_eq_right hv.1, ite_eq_right hv.2, mul_one, trace_blockMatrix, trace_zero,
      add_zero]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [pairWeight, Pi.one_apply]
    rw [Fintype.prod_eq_mul x y hxy fun v h ↦ hv v h, mul_one, mul_one, hx, hy,
      trace_blockMatrix, trace_blockMatrix, trace_conj]
  · rw [pairWeight, Fintype.prod_eq_mul x y hxy fun v h ↦ by
      rw [Function.update_of_ne h.1]; exact hv v h, Function.update_self,
      Function.update_of_ne hxy.symm, Pi.one_apply, mul_one, hx, hy, blockMatrix_mul,
      trace_blockMatrix, trace_blockMatrix, trace_conj, mul_zero, mul_one, zero_add]
  · rw [pairWeight, Fintype.prod_eq_mul x y hxy fun v h ↦ by
      rw [Function.update_of_ne h.2]; exact hv v h, Function.update_self,
      Function.update_of_ne hxy, Pi.one_apply, mul_one, hx, hy, blockMatrix_mul,
      trace_blockMatrix, trace_blockMatrix, mul_zero, trace_zero, mul_one, add_zero, mul_one]
  · rw [pairWeight, Fintype.prod_eq_mul x y hxy fun v h ↦ by
      rw [Function.update_of_ne h.2, Function.update_of_ne h.1]; exact hv v h,
      Function.update_self, Function.update_of_ne hxy, Function.update_self, hx, hy,
      blockMatrix_mul, blockMatrix_mul, trace_blockMatrix, trace_blockMatrix, mul_zero,
      mul_zero, trace_zero, mul_one, mul_one, zero_add, add_zero, mul_one]

/-- **The inequality for two charges**, without a cutoff. -/
theorem IsPureThermal.norm_staticPartition_mul_le (h : IsPureThermal hb Λ plaq a β β₀ ψ lam p z)
    (hT : IsColourBasis T) (hinj : Function.Injective D)
    (hω : ∃ (z₀ : G) (ω : ℂ), ω ≠ 1 ∧ D z₀ = ω • 1) (ha : ∀ e, 0 ≤ a e) (hβ₀ : 0 < β₀)
    (hne : ∀ p, (plaq p).2.links.Nonempty) (hlen : ∀ p, (plaq p).2.links.card ≤ 4)
    {J ε : ℝ} {n₁ n₂ : ℕ} (hJ0 : 0 ≤ J)
    (hJ : ∀ p, ‖hb.magneticOperator (β p) (plaq p).2.steps‖ ≤ J)
    (hn₁ : ∀ w, (Finset.univ.filter fun p ↦
      w ∈ (plaq p).2.links.biUnion fun e ↦ {Λ.src e, Λ.dst e}).card ≤ n₁)
    (hn₂ : ∀ w, (Finset.univ.filter fun e ↦ Λ.src e = w ∨ Λ.dst e = w).card ≤ n₂)
    (hex : ∀ e, ∀ F : Finset κ, o ∉ F → ∑ k ∈ F, Real.exp (-(β₀ * (a e * ev k))) ≤ ε)
    (hε0 : 0 ≤ ε) (hε : ε ≤ 1)
    (h₁ : n₁ * ((Real.exp (β₀ * J) - 1) *
      (2 ^ 4 * (((Fintype.card n + 1 : ℕ) : ℝ) ^ 8 * Real.exp 32))) ≤ 1 / 64)
    (h₂ : (n₂ + 1) * (ε * (((Fintype.card n + 1 : ℕ) : ℝ) ^ 2 * Real.exp 8)) ≤ 1 / 64)
    {x y : V} (hxy : x ≠ y) {ℓ : V → ℕ} (hℓy : ℓ y = 0)
    (hℓ : ∀ e, ℓ (Λ.src e) ≤ ℓ (Λ.dst e) + 1 ∧ ℓ (Λ.dst e) ≤ ℓ (Λ.src e) + 1) :
    ‖staticPartition μ b Λ β₀ ψ lam x y *
        ∫ g, loopPartition b Λ β₀ ψ lam g ∂Measure.pi fun _ : V ↦ μ‖ ≤
      covarianceConst ((Fintype.card n + 1 : ℕ) : ℝ) 1 1 1 1 * Real.exp (-(ℓ x : ℝ)) *
        ‖(∫ g, loopPartition b Λ β₀ ψ lam g ∂Measure.pi fun _ : V ↦ μ) +
          staticPartition μ b Λ β₀ ψ lam x y‖ ^ 2 := by
  classical
  have := secondCountableTopology hD hinj
  have hcardm : Fintype.card (ChargeStates.{uκ} n) = Fintype.card n + 1 := by
    rw [Fintype.card_ulift, Fintype.card_sum, Fintype.card_unit, Fintype.card_fin, add_comm]
  have hz : (z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h.thermal.pos.ne'
  have hZc := h.continuous_loopPartition
  set π := Measure.pi fun _ : V ↦ μ with hπ
  set ζ : (V → G) → ℂ := fun g ↦ (z : ℂ)⁻¹ * loopPartition b Λ β₀ ψ lam g with hζ
  have hζc : Continuous ζ := continuous_const.mul hZc
  have hint : ∀ {f : (V → G) → ℂ}, Continuous f → Integrable f π := fun hf ↦
    hf.integrable_of_hasCompactSupport (.of_compactSpace _)
  set B₀ : Matrix (ChargeStates.{uκ} n) (ChargeStates.{uκ} n) ℂ := blockMatrix 0 1 with hB₀
  set B₁ : Matrix (ChargeStates.{uκ} n) (ChargeStates.{uκ} n) ℂ := blockMatrix 1 0 with hB₁
  have hQc : ∀ B, Continuous (pairWeight.{uκ} D x y B) := continuous_pairWeight (hD := hD) x y
  set W := pairWeight.{uκ} D x y with hWdef
  set 𝒬 : Set ((V → G) → ℂ) := {W (Function.update (Function.update 1 x B₀) y B₁), W 1,
    W (Function.update 1 x B₀), W (Function.update 1 y B₁)} with h𝒬
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ Q ∈ 𝒬, ∀ g, ‖Q g‖ ≤ C := by
    have h1 : ∀ B, ∃ C, ∀ g, ‖pairWeight.{uκ} D x y B g‖ ≤ C := fun B ↦ by
      obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn (hQc B).continuousOn
      exact ⟨C, fun g ↦ hC g (Set.mem_univ g)⟩
    choose C hC using h1
    refine ⟨C (Function.update (Function.update 1 x B₀) y B₁) ⊔ C 1 ⊔
      C (Function.update 1 x B₀) ⊔ C (Function.update 1 y B₁), fun Q hQ g ↦ ?_⟩
    rcases hQ with rfl | rfl | rfl | rfl
    · exact (hC _ g).trans (le_sup_left.trans (le_sup_left.trans le_sup_left))
    · exact (hC _ g).trans (le_sup_right.trans (le_sup_left.trans le_sup_left))
    · exact (hC _ g).trans (le_sup_right.trans le_sup_left)
    · exact (hC _ g).trans le_sup_right
  have hQc' : ∀ Q ∈ 𝒬, Continuous Q := fun Q hQ ↦ by
    rcases hQ with rfl | rfl | rfl | rfl <;> exact hQc _
  -- the inequality below a cutoff, and its limit
  have key := norm_sub_le_of_uniform (ρ := π) (ζ := ζ) (C := C)
    (K := covarianceConst ((Fintype.card n + 1 : ℕ) : ℝ) 1 1 1 1 * Real.exp (-(ℓ x : ℝ)))
    (fun Q hQ ↦ ⟨hC Q hQ, hint (hζc.mul (hQc' Q hQ))⟩) fun δ hδ ↦ by
      obtain ⟨r, _, w, hr, hw⟩ := h.exists_linkBox hT ha hβ₀ hδ
      have H := isChargedLinks_linkBox (β := β) hb hT hω hr hne hβ₀.le hex hε x y
      have hLc := H.continuous_linkTrace (src := Λ.src) (dst := Λ.dst)
      refine ⟨_, hw, fun Q hQ ↦ hint ((continuous_const.mul hLc).mul (hQc' Q hQ)), ?_⟩
      have h3 := (H.norm_covariance_le (src := Λ.src) (dst := Λ.dst) (B₀ := B₀) (B₁ := B₁)
        (d := ℓ) (ℓ := ℓ x) hlen hJ0
        (fun p ↦ (norm_compressMatrix_le _ _).trans (hJ p)) hn₁ hn₂ hε0 (by rwa [hcardm])
        (by rwa [hcardm]) hxy norm_blockMatrix_zero_one norm_blockMatrix_one_zero hℓ
        (fun p ↦ by
          have h4 := isGapless_path hℓ (plaq p).2
          rwa [Finset.insert_eq_of_mem (mem_ends_of_links_nonempty (plaq p).2 (hne p))] at h4)
        hℓy le_rfl).2
      rw [hcardm] at h3
      simp only [mul_assoc, integral_const_mul]
      have h5 : ∀ A B C D : ℂ, w⁻¹ * (A * (w⁻¹ * B)) - w⁻¹ * (C * (w⁻¹ * D)) =
          w⁻¹ ^ 2 * (A * B - C * D) := fun A B C D ↦ by ring
      rw [h5, norm_mul, norm_mul, mul_pow, norm_pow]
      refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans_eq ?_
      have h6 : ∀ a b c d : ℝ, a * (b * c * d) = b * (c * (a * d)) := fun a b c d ↦ by ring
      exact h6 _ _ _ _
  -- the four integrals
  obtain ⟨z₀, ω, hω1, hz₀⟩ := hω
  have hcen : ∀ u, z₀ * u = u * z₀ := fun u ↦ hinj (by
    rw [map_mul, map_mul, hz₀, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one])
  have hmp : MeasurePreserving (fun (g : V → G) v ↦ z₀ * g v) π π :=
    measurePreserving_pi _ _ fun _ ↦ measurePreserving_mul_left μ z₀
  have hζz : ∀ g : V → G, ζ (fun v ↦ z₀ * g v) = ζ g := fun g ↦ by
    simp only [hζ, loopPartition_central (hb := hb) hcen]
  have htr : ∀ v : V, Continuous fun g : V → G ↦ (D (g v)).trace := fun v ↦
    (hD.comp (continuous_apply v)).matrix_trace
  have hz₀t : ∀ g, (D (z₀ * g)).trace = ω * (D g).trace := fun g ↦ by
    rw [map_mul, hz₀, smul_mul, one_mul, trace_smul, smul_eq_mul]
  have h01 : ∫ g, ζ g * (D (g x)).trace ∂π = 0 :=
    integral_eq_zero_of_translation hmp (hζc.mul (htr x)).aestronglyMeasurable_of_compactSpace hω1
      fun g ↦ by rw [hζz, hz₀t]; ring
  have h02 : ∫ g, ζ g * star (D (g y)).trace ∂π = 0 :=
    integral_eq_zero_of_translation (ω := star ω) hmp
      (hζc.mul (htr y).star).aestronglyMeasurable_of_compactSpace
      (fun h ↦ hω1 (star_injective (h.trans (star_one ℂ).symm))) fun g ↦ by
        rw [hζz, hz₀t, star_mul']; ring
  have hA : ∫ g, ζ g ∂π = (z : ℂ)⁻¹ * ∫ g, loopPartition b Λ β₀ ψ lam g ∂π :=
    integral_const_mul _ _
  have hS : ∫ g, ζ g * ((D (g x)).trace * star (D (g y)).trace) ∂π =
      (z : ℂ)⁻¹ * staticPartition μ b Λ β₀ ψ lam x y := by
    rw [staticPartition, ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun g ↦ by simp only [hζ]; ring)
  have i1 : Integrable (fun g ↦ ζ g) π := hint hζc
  have i2 : Integrable (fun g ↦ ζ g * (D (g x)).trace) π := hint (hζc.mul (htr x))
  have i3 : Integrable (fun g ↦ ζ g * star (D (g y)).trace) π := hint (hζc.mul (htr y).star)
  have i4 : Integrable (fun g ↦ ζ g * ((D (g x)).trace * star (D (g y)).trace)) π :=
    hint (hζc.mul ((htr x).mul (htr y).star))
  have hw := fun g ↦ pairWeight_eq.{uκ} (D := D) hxy g
  have e1 : ∫ g, ζ g * pairWeight.{uκ} D x y 1 g ∂π = (z : ℂ)⁻¹ *
      ((∫ g, loopPartition b Λ β₀ ψ lam g ∂π) + staticPartition μ b Λ β₀ ψ lam x y) := by
    have h5 : ∀ g, ζ g * pairWeight.{uκ} D x y 1 g = (ζ g + ζ g * (D (g x)).trace) +
        (ζ g * star (D (g y)).trace + ζ g * ((D (g x)).trace * star (D (g y)).trace)) := fun g ↦ by
      rw [(hw g).1]; ring
    simp only [h5]
    have i5 : Integrable (fun g ↦ ζ g + ζ g * (D (g x)).trace) π := i1.add i2
    have i6 : Integrable (fun g ↦ ζ g * star (D (g y)).trace +
        ζ g * ((D (g x)).trace * star (D (g y)).trace)) π := i3.add i4
    rw [integral_add i5 i6, integral_add i1 i2, integral_add i3 i4, h01, h02, hA,
      hS]
    ring
  have e2 : ∫ g, ζ g * pairWeight.{uκ} D x y (Function.update 1 x B₀) g ∂π =
      (z : ℂ)⁻¹ * staticPartition μ b Λ β₀ ψ lam x y := by
    have h5 : ∀ g, ζ g * pairWeight.{uκ} D x y (Function.update 1 x B₀) g =
        ζ g * (D (g x)).trace + ζ g * ((D (g x)).trace * star (D (g y)).trace) := fun g ↦ by
      rw [(hw g).2.1]; ring
    simp only [h5]
    rw [integral_add i2 i4, h01, hS, zero_add]
  have e3 : ∫ g, ζ g * pairWeight.{uκ} D x y (Function.update 1 y B₁) g ∂π =
      (z : ℂ)⁻¹ * ∫ g, loopPartition b Λ β₀ ψ lam g ∂π := by
    have h5 : ∀ g, ζ g * pairWeight.{uκ} D x y (Function.update 1 y B₁) g =
        ζ g + ζ g * (D (g x)).trace := fun g ↦ by
      rw [(hw g).2.2.1]; ring
    simp only [h5]
    rw [integral_add i1 i2, h01, hA, add_zero]
  have e4 : ∫ g, ζ g * pairWeight.{uκ} D x y
      (Function.update (Function.update 1 x B₀) y B₁) g ∂π = 0 := by
    refine (integral_congr_ae (.of_forall fun g ↦ ?_)).trans h01
    rw [(hw g).2.2.2]
  rw [e1, e2, e3, e4, zero_mul, zero_sub, norm_neg] at key
  have hz' : 0 < ‖(z : ℂ)⁻¹‖ ^ 2 := pow_pos (norm_pos_iff.2 (inv_ne_zero hz)) 2
  refine le_of_mul_le_mul_left ?_ hz'
  calc _ = ‖(z : ℂ)⁻¹ * staticPartition μ b Λ β₀ ψ lam x y *
        ((z : ℂ)⁻¹ * ∫ g, loopPartition b Λ β₀ ψ lam g ∂π)‖ := by
        rw [← norm_pow, ← norm_mul]
        congr 1
        ring
    _ ≤ _ := key
    _ = _ := by
        rw [norm_mul, mul_pow]
        ring

/-- **Linear confinement in a window of temperatures, with the magnetic term.** Let `G` be a compact
group of unitary `N × N` matrices, `N ≥ 1`, that contains `ω 1` for a number `ω ≠ 1`, with a gap
`c₀ > 0` of the electric energy of a link. For every `k` there are `C, ε₀, y₀ > 0` such that the
following holds for

`H = Σ_e a_e E_e² + Σ_p (β_p tr U_p + h.c.)`

on every finite lattice with at most `k` links and at most `k` plaquettes at a vertex, plaquettes of
at most four steps and couplings `β_p` of any phases, without a cutoff of the links. Let
`a_e / T ≥ y₀` for all links and `|β_p| / T ≤ ε₀` for all plaquettes, `T = 1/β₀`. Then `Z > 0`, and

`|Z_{xy}| ≤ C e^{-ℓ(x)} Z`

for all vertices `x`, `y` and every `ℓ` with `ℓ(y) = 0` that changes by at most one along a link,
such as the distance to `y`. -/
theorem exists_norm_staticPartition_window_le [Nonempty n]
    (hb : IsLinkBasis μ hD hU T b ev o c₀) (hT : IsColourBasis T) (hinj : Function.Injective D)
    (hc : 0 < c₀) (hω : ∃ (z₀ : G) (ω : ℂ), ω ≠ 1 ∧ D z₀ = ω • 1) (k : ℕ) :
    ∃ C ε₀ y₀ : ℝ, 0 < C ∧ 0 < ε₀ ∧ 0 < y₀ ∧ ∀ {V E P η : Type*} [Fintype V] [DecidableEq V]
      [Fintype E] [DecidableEq E] [Fintype P] {Λ : Lattice V E} {plaq : P → Σ x : V, Λ.Path x x}
      {a : E → ℝ} {β : P → ℂ} {β₀ : ℝ} {ψ : η → ConfigL2 E κ} {lam p : η → ℝ} {z : ℝ},
      (∀ v, (Finset.univ.filter fun e ↦ Λ.src e = v ∨ Λ.dst e = v).card ≤ k) →
      (∀ v, (Finset.univ.filter fun p ↦
        v ∈ (plaq p).2.links.biUnion fun e ↦ {Λ.src e, Λ.dst e}).card ≤ k) →
      (∀ p, (plaq p).2.links.Nonempty) → (∀ p, (plaq p).2.steps.length ≤ 4) →
      IsPureThermal hb Λ plaq a β β₀ ψ lam p z → 0 < β₀ → (∀ e, y₀ ≤ β₀ * a e) →
      (∀ p, β₀ * ‖β p‖ ≤ ε₀) →
        0 < (∫ g, loopPartition b Λ β₀ ψ lam g ∂Measure.pi fun _ : V ↦ μ).re ∧
        ∀ (x y : V) (ℓ : V → ℕ), ℓ y = 0 →
          (∀ e, ℓ (Λ.src e) ≤ ℓ (Λ.dst e) + 1 ∧ ℓ (Λ.dst e) ≤ ℓ (Λ.src e) + 1) →
          ‖staticPartition μ b Λ β₀ ψ lam x y‖ ≤ C * Real.exp (-(ℓ x : ℝ)) *
            (∫ g, loopPartition b Λ β₀ ψ lam g ∂Measure.pi fun _ : V ↦ μ).re := by
  classical
  have := secondCountableTopology hD hinj
  obtain ⟨M, hM, hMs⟩ := exists_sum_excited_le hb hT
  set N : ℝ := (Fintype.card n : ℝ) with hN
  have hN1 : 1 ≤ N := Nat.one_le_cast.2 (Fintype.card_pos (α := n))
  set q : ℝ := ((Fintype.card n + 1 : ℕ) : ℝ) with hq
  have hq1 : 1 ≤ q := by
    rw [hq]
    push_cast
    linarith
  set X : ℝ := 2 ^ 4 * (q ^ 8 * Real.exp 32) with hX
  have hX0 : 1 ≤ X := by
    have h1 : 1 ≤ q ^ 8 := one_le_pow₀ hq1
    have h2 : 1 ≤ Real.exp 32 := Real.one_le_exp (by norm_num)
    nlinarith [one_le_mul_of_one_le_of_one_le h1 h2]
  set Y : ℝ := q ^ 2 * Real.exp 8 with hY
  have hY0 : 1 ≤ Y := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hq1)
    (Real.one_le_exp (by norm_num))
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  set θ : ℝ := (128 * (k + 1) * X)⁻¹ with hθ
  have hθ0 : 0 < θ := by positivity
  have hθX : 128 * (k + 1) * X * θ = 1 := mul_inv_cancel₀ (by positivity)
  have hθ1 : θ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith [mul_nonneg hk (zero_le_one.trans hX0)])
  set ε : ℝ := (64 * (k + 1) * Y)⁻¹ with hε
  have hε0 : 0 < ε := by positivity
  have hεY : 64 * (k + 1) * Y * ε = 1 := mul_inv_cancel₀ (by positivity)
  have hε1 : ε ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith [mul_nonneg hk (zero_le_one.trans hY0)])
  set K : ℝ := covarianceConst q 1 1 1 1 with hK
  have hK0 : 0 < K := by
    rw [hK, covarianceConst, sourceCost]
    positivity
  refine ⟨K * (1 + N ^ 2) ^ 2 + N ^ 2, θ / (2 * N ^ 5), max 1 (M / (ε * c₀)), by positivity,
    by positivity, by positivity, fun {V E P η} _ _ _ _ _ {Λ plaq a β β₀ ψ lam p z} hdeg hdegp hne
      hlen h hβ₀ hae hβ ↦ ?_⟩
  have ha : ∀ e, 0 < a e := fun e ↦ by
    have h1 := (zero_lt_one.trans_le (le_max_left 1 (M / (ε * c₀)))).trans_le (hae e)
    exact pos_of_mul_pos_right h1 hβ₀.le
  obtain ⟨hZ0, hZim⟩ := h.integral_loopPartition_pos hT hc ha
  refine ⟨hZ0, fun x y ℓ hℓy hℓ ↦ ?_⟩
  set π := Measure.pi fun _ : V ↦ μ with hπ
  set A := ∫ g, loopPartition b Λ β₀ ψ lam g ∂π with hA
  set B := staticPartition μ b Λ β₀ ψ lam x y with hB
  have hAre : A = (A.re : ℂ) := Complex.ext rfl hZim
  have hAn : ‖A‖ = A.re := by
    rw [hAre, Complex.norm_real, Complex.ofReal_re, Real.norm_of_nonneg hZ0.le]
  -- the trivial bound
  have hpos : ∀ g, 0 ≤ loopPartition b Λ β₀ ψ lam g := fun g ↦
    h.loopPartition_nonneg hinj hT (fun e ↦ (ha e).le) hβ₀ g
  have hBA : ‖B‖ ≤ N ^ 2 * A.re := by
    have htr : ∀ u, ‖(D u).trace‖ ≤ N := fun u ↦ by
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦
        entry_norm_bound_of_unitary (hU u) i i).trans ?_)
      simp [hN]
    have h1 : A.re = ∫ g, (loopPartition b Λ β₀ ψ lam g).re ∂π :=
      (integral_re (h.continuous_loopPartition.integrable_of_hasCompactSupport
        (.of_compactSpace _))).symm
    rw [h1, ← integral_const_mul]
    refine norm_integral_le_of_norm_le
      (((Complex.continuous_re.comp h.continuous_loopPartition).const_mul
        (N ^ 2)).integrable_of_hasCompactSupport (.of_compactSpace _)) (.of_forall fun g ↦ ?_)
    have h2 : ‖loopPartition b Λ β₀ ψ lam g‖ = (loopPartition b Λ β₀ ψ lam g).re := by
      obtain ⟨h3, h4⟩ := Complex.le_def.1 (hpos g)
      rw [show loopPartition b Λ β₀ ψ lam g = ((loopPartition b Λ β₀ ψ lam g).re : ℂ) from
        Complex.ext rfl h4.symm, Complex.norm_real, Complex.ofReal_re, Real.norm_of_nonneg h3]
    rw [norm_mul, norm_mul, norm_star, h2, sq]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (htr _) (htr _) (norm_nonneg _)
      (zero_le_one.trans hN1)) (Complex.le_def.1 (hpos g)).1
  by_cases hxy : x = y
  · have h0 : ℓ x = 0 := by rw [hxy, hℓy]
    rw [h0, Nat.cast_zero, neg_zero, Real.exp_zero, mul_one]
    have h1 : 0 ≤ K * (1 + N ^ 2) ^ 2 * A.re := by positivity
    calc _ ≤ N ^ 2 * A.re := hBA
      _ ≤ _ := by linarith
  -- the inequality for two charges
  have hJ : ∀ p, ‖hb.magneticOperator (β p) (plaq p).2.steps‖ ≤ θ / β₀ := fun p ↦ by
    refine (hb.norm_magneticOperator_le _ _).trans ?_
    have h1 : N ^ ((plaq p).2.steps.length + 1) ≤ N ^ 5 :=
      pow_le_pow_right₀ hN1 (Nat.add_le_add_right (hlen p) 1)
    have h2 := hβ p
    rw [le_div_iff₀ (by positivity)] at h2
    rw [le_div_iff₀ hβ₀]
    calc _ ≤ 2 * ‖β p‖ * N ^ 5 * β₀ := by gcongr
      _ = β₀ * ‖β p‖ * (2 * N ^ 5) := by ring
      _ ≤ θ := h2
  have hex : ∀ e, ∀ F : Finset κ, o ∉ F →
      ∑ k ∈ F, Real.exp (-(β₀ * (a e * ev k))) ≤ ε := fun e F hF ↦ by
    have h1 : 1 ≤ β₀ * a e := (le_max_left _ _).trans (hae e)
    have h2 : M / (ε * c₀) ≤ β₀ * a e := (le_max_right _ _).trans (hae e)
    rw [div_le_iff₀ (by positivity)] at h2
    simp only [← mul_assoc]
    refine (hMs _ h1 F hF).trans ?_
    have h3 : 0 < β₀ * a e * c₀ := by positivity
    have h4 := Real.add_one_le_exp (β₀ * a e * c₀)
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    nlinarith
  have h1 : (k : ℝ) * ((Real.exp (β₀ * (θ / β₀)) - 1) * X) ≤ 1 / 64 := by
    rw [mul_div_cancel₀ _ hβ₀.ne']
    have h3 := Real.abs_exp_sub_one_le (x := θ) (by rwa [abs_of_pos hθ0])
    rw [abs_of_pos hθ0] at h3
    have h4 := (le_abs_self _).trans h3
    calc _ ≤ (k : ℝ) * ((2 * θ) * X) := by gcongr
      _ ≤ (k + 1) * ((2 * θ) * X) := by gcongr; linarith
      _ = 1 / 64 := by linarith
  have h2 : ((k : ℝ) + 1) * (ε * Y) ≤ 1 / 64 := le_of_eq (by linarith)
  have key := h.norm_staticPartition_mul_le hT hinj hω (fun e ↦ (ha e).le) hβ₀ hne
    (fun p ↦ by
      rw [Lattice.Path.links_eq_toFinset_linkList]
      refine (List.toFinset_card_le _).trans ?_
      rw [Lattice.Path.length_linkList, ← Lattice.Path.length_steps]
      exact hlen p) (by positivity) hJ hdegp hdeg hex hε0.le hε1 h1 h2 hxy hℓy hℓ
  rw [norm_mul, hAn] at key
  have h3 : ‖A + B‖ ≤ (1 + N ^ 2) * A.re := by
    refine (norm_add_le _ _).trans ?_
    rw [hAn]
    linarith
  have h4 : ‖B‖ * A.re ≤ K * Real.exp (-(ℓ x : ℝ)) * (1 + N ^ 2) ^ 2 * A.re * A.re := by
    calc _ ≤ K * Real.exp (-(ℓ x : ℝ)) * ‖A + B‖ ^ 2 := key
      _ ≤ K * Real.exp (-(ℓ x : ℝ)) * ((1 + N ^ 2) * A.re) ^ 2 := by gcongr
      _ = _ := by ring
  refine (le_of_mul_le_mul_right h4 hZ0).trans ?_
  have h5 : 0 ≤ N ^ 2 * Real.exp (-(ℓ x : ℝ)) * A.re := by positivity
  linarith

end Theorem

end YangMills

end LGT

end
