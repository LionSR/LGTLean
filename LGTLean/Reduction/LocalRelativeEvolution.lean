/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.RelativeFlow
import LGTLean.Reduction.FilteredHeights
import LGTLean.Reduction.FilteredOrderParameter
import LGTLean.Reduction.PenaltyHeightGrowth
import QICLean.Analysis.Real.StretchedExponentialSummability

/-!
# The relative evolution of a Hamiltonian and the Hamiltonian with a local term

Let `H_F = d + ∑_{k ∈ F} h_k` with a real function `d` that may be unbounded and is on-site, and
with bounded local terms `h_k`, and let `h` be a bounded self-adjoint operator on the sites `Y`. The
operators

`K_F = ∫ f(t) e^{itc} e^{itH_F} e^{-it(H_F + h)} dt` (`LGT.localIntertwiner`)

map the ground state of `H + h` to a low state of `H`, if `F` contains all terms and `H` has a gap
(`ManyBody.UnitaryFlow.relativeFilter_apply_of_mem_graph`,
`ManyBody.UnitaryFlow.filterVec_mem_of_gap`).

* `LGT.localIntertwiner_mem_region`: `K_F` is an operator on `Y` and the supports of the terms of
  `F`.
* `LGT.norm_localIntertwiner_sub_le`: **`K_F` is nearly local**, `‖K_F - K_B‖ ≤ C e^{-c R^α}` for
  the terms `B` that are reached from `Y` in fewer than `R` steps. The constants do not depend on
  `d`.
* `LGT.LocalCutoff.norm_exp_height_relative_le`: the relative evolution increases the exponential
  moment `‖e^{s f_e} ψ‖` of the height of a site by at most the factor `e^{v |t|}`, with `v`
  independent of `F`.
* `LGT.LocalCutoff.potentialEnergy_localIntertwiner_sub_le`: **the mean energy of a site in
  `(K_F - θ K_{F'}) ψ`, `|θ| ≤ 1`, is at most a constant times a bound of the norm of this
  operator**, for energies that grow at most like a power of the height. The number of states of a
  site is not bounded.

The file mentions no gauge theory and belongs in QICLean.
-/

open Filter ManyBody MeasureTheory SpectralFilter Topology
open scoped lp ENNReal

noncomputable section

namespace LGT

open FluxTail UniformTrotter LocalCutoff

/-! ### Locality -/

section Local

variable {X V K : Type*} {d : X → ℝ} {𝔄 : LocalNet ℂ V (ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ))} {S : K → Finset V}
  {Φ : 𝔄.Interaction S} {h : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} {Y Z : Finset V}
  (hΦ : ∀ k, IsSelfAdjoint (Φ.term k)) (hh : IsSelfAdjoint h)

variable (d) in
/-- The unitary group of `H_F = d + ∑_{k ∈ F} h_k`. -/
abbrev flowOn (F : Finset K) : UnitaryFlow ℓ²(X, ℂ) :=
  diagonalAddFlow d (LocalNet.Interaction.isSelfAdjoint_hamiltonianOn hΦ F)

variable (d) in
/-- The unitary group of `H_F + h`. -/
abbrev flowOnAdd (F : Finset K) : UnitaryFlow ℓ²(X, ℂ) :=
  (flowOn d hΦ F).perturb h (isSymmetric_of_isSelfAdjoint hh)

variable (d) in
/-- **The local intertwiner** `∫ f(t) e^{itc} e^{itH_F} e^{-it(H_F + h)} dt`. -/
def localIntertwiner {f : ℝ → ℝ} (hf : Integrable f) (c : ℝ) (F : Finset K) :
    ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ) :=
  (flowOn d hΦ F).relativeFilter (flowOnAdd d hΦ hh F) hf c

variable {f : ℝ → ℝ} (hf : Integrable f) (c : ℝ)

theorem norm_localIntertwiner_le (F : Finset K) :
    ‖localIntertwiner d hΦ hh hf c F‖ ≤ ∫ t, |f t| :=
  UnitaryFlow.norm_relativeFilter_le _ _ hf c

/-- **The local intertwiner is local**, if the region algebras are commutants. -/
theorem localIntertwiner_mem_region (h𝔄 : 𝔄.IsCommutantNet) (hd : IsOnSite 𝔄 d) {F : Finset K}
    (hF : ∀ k ∈ F, S k ⊆ Z) (hYZ : Y ⊆ Z) (hhY : h ∈ 𝔄.region Y) :
    localIntertwiner d hΦ hh hf c F ∈ 𝔄.region Z :=
  h𝔄.mem_of_commute fun C hC ↦ UnitaryFlow.commute_relativeFilter _ _ hf c fun t ↦
    UnitaryFlow.commute_relative _ _ (fun s ↦ by
      rw [conj_perturb_eq_heisenberg]
      exact hC _ (localDynamics_mem_region hΦ h𝔄 hd hF hYZ hhY s)) t

/-- **The symmetries**: an operator that commutes with `h`, with the terms of `F` and with the
phases of `d` commutes with the local intertwiner. -/
theorem commute_localIntertwiner {C : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} {F : Finset K}
    (hd : ∀ s, Commute C (phase d s)) (hC : ∀ k ∈ F, Commute C (Φ.term k)) (hCh : Commute C h) :
    Commute C (localIntertwiner d hΦ hh hf c F) :=
  UnitaryFlow.commute_relativeFilter _ _ hf c fun t ↦
    UnitaryFlow.commute_relative _ _ (fun s ↦ by
      rw [conj_perturb_eq_heisenberg]
      exact semiconjBy_heisenberg _ hd (Commute.sum_right _ _ _ hC) hCh s) t

/-- The velocity of the relative evolution. -/
def relativeSpeed (n q : ℕ) (J b : ℝ) : ℝ := filterSpeed n q J + b + 1

theorem relativeSpeed_pos {J b : ℝ} (hJ : 0 ≤ J) (hb : 0 ≤ b) (n q : ℕ) :
    0 < relativeSpeed n q J b := by
  have := filterSpeed_pos hJ n q
  unfold relativeSpeed
  positivity

variable [DecidableEq V] [DecidableEq K] [IsLocallyFinite S]

/-- The relative evolutions with the terms of `F` and with those in a ball. -/
theorem norm_relative_sub_ball_le_min {n q : ℕ} {J : ℝ} (hU : Φ.IsUniform n q J)
    (hd : IsOnSite 𝔄 d) (hhY : h ∈ 𝔄.region Y) {b : ℝ} (hb : ‖h‖ ≤ b) {R : ℕ} {F : Finset K}
    (hF : ball S Y R ⊆ F) (t : ℝ) :
    ‖(flowOn d hU.isSelfAdjoint_term F).relative (flowOnAdd d hU.isSelfAdjoint_term hh F) t -
      (flowOn d hU.isSelfAdjoint_term (ball S Y R)).relative
        (flowOnAdd d hU.isSelfAdjoint_term hh (ball S Y R)) t‖ ≤
      min 2 (b * (2 * (Y.card * n)) * Real.exp (relativeSpeed n q J b * |t| - 1 * R)) := by
  have hb0 : 0 ≤ b := (norm_nonneg h).trans hb
  have ht := abs_nonneg t
  refine le_min ?_ ?_
  · refine (norm_sub_le _ _).trans ?_
    have h1 := UnitaryFlow.norm_relative_le (flowOn d hU.isSelfAdjoint_term F)
      (flowOnAdd d hU.isSelfAdjoint_term hh F) t
    have h2 := UnitaryFlow.norm_relative_le (flowOn d hU.isSelfAdjoint_term (ball S Y R))
      (flowOnAdd d hU.isSelfAdjoint_term hh (ball S Y R)) t
    linarith
  · have hv := filterSpeed_pos hU.bound_nonneg n q
    set δ := b * (2 * (Y.card * n) * Real.exp (filterSpeed n q J * |t| - 1 * R)) with hδ
    have hδ0 : 0 ≤ δ := by positivity
    refine (UnitaryFlow.norm_relative_sub_le _ _ _ hδ0 t fun s hs ↦ ?_).trans ?_
    · rw [conj_perturb_eq_heisenberg, conj_perturb_eq_heisenberg]
      refine (norm_localDynamics_sub_ball_le_min hU hd hhY hF s).trans ?_
      refine mul_le_mul hb ((min_le_right _ _).trans ?_) (by positivity) hb0
      gcongr
    · have h1 : |t| ≤ Real.exp |t| := by linarith [Real.add_one_le_exp |t|]
      have h2 : Real.exp (‖h‖ * |t|) ≤ Real.exp (b * |t|) := by gcongr
      calc δ * |t| * Real.exp (‖h‖ * |t|) ≤ δ * Real.exp |t| * Real.exp (b * |t|) := by gcongr
        _ = b * (2 * (Y.card * n)) * (Real.exp (filterSpeed n q J * |t| - 1 * R) *
            Real.exp |t| * Real.exp (b * |t|)) := by rw [hδ]; ring
        _ = _ := by
            rw [← Real.exp_add, ← Real.exp_add, relativeSpeed]
            congr 2
            ring

/-- **The local intertwiners converge**: with the terms of `F` and with those that are reached from
`Y` in fewer than `R` steps they differ by at most `C e^{-c R^α}`. The constants depend on the
filter, `|Y|`, `n`, `q`, `J` and `‖h‖`, and not on `d` or the number of terms. -/
theorem norm_localIntertwiner_sub_le {n q : ℕ} {J : ℝ} (hU : Φ.IsUniform n q J)
    (hd : IsOnSite 𝔄 d) (hhY : h ∈ 𝔄.region Y) {b : ℝ} (hb : ‖h‖ ≤ b) {R : ℕ} {F : Finset K}
    (hF : ball S Y R ⊆ F) {p : ℕ} (hp : 1 ≤ p) {s : ℝ} (hs : 0 < s) (c : ℝ) :
    ‖localIntertwiner d hU.isSelfAdjoint_term hh (integrable_spectralKernel hp hs) c F -
        localIntertwiner d hU.isSelfAdjoint_term hh (integrable_spectralKernel hp hs) c
          (ball S Y R)‖ ≤
      filterLocalityConst p s (b * (2 * (Y.card * n))) 1 *
        Real.exp (-(filterLocalityRate p s (relativeSpeed n q J b) 1 *
          (R : ℝ) ^ kernelExponent p)) := by
  have hb0 : 0 ≤ b := (norm_nonneg h).trans hb
  have hC : 0 ≤ b * (2 * ((Y.card : ℝ) * n)) := by positivity
  exact (UnitaryFlow.norm_relativeFilter_sub_le _ _ _ c _ _
    (norm_relative_sub_ball_le_min hh hU hd hhY hb hF)
      (integrable_abs_spectralKernel_mul_min hp hs hC _ 1 R)).trans
        (integral_abs_spectralKernel_mul_le hp hs hC (relativeSpeed_pos hU.bound_nonneg hb0 n q)
          one_pos (Nat.cast_nonneg R))

end Local

/-! ### The heights -/

namespace LocalCutoff

variable {𝔼 κ K : Type*} [Fintype 𝔼] [DecidableEq 𝔼] [Fintype K] [DecidableEq K]
  {𝔄 : LocalNet ℂ 𝔼 (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)} {S : K → Finset 𝔼} {Φ : 𝔄.Interaction S}
  {d : (𝔼 → κ) → ℝ} {f : κ → ℕ} {τ : ℝ} {n : ℕ} {h : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
  {Z : Finset 𝔼} {M₀ : ℕ} {c : ℝ}

/-- **A bounded term that acts on the configurations with small heights only**, up to a constant
`c`, and does not change the states of the sites outside of `Z`. -/
structure IsHeightPenalty (h : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (f : κ → ℕ) (Z : Finset 𝔼)
    (M₀ : ℕ) (c : ℝ) : Prop where
  /-- The operator is self-adjoint. -/
  isSelfAdjoint : IsSelfAdjoint h
  /-- The states outside of `Z` do not change. -/
  apply_eq_zero : ∀ {x y : 𝔼 → κ}, (∃ e ∉ Z, x e ≠ y e) → h (ketL2 y) x = 0
  /-- It preserves the space of the small heights. -/
  cut_comm : ∀ ψ, cut {k : 𝔼 → κ | ∀ e ∈ Z, f (k e) ≤ M₀} (h ψ) =
    h (cut {k | ∀ e ∈ Z, f (k e) ≤ M₀} ψ)
  /-- It is a constant on the others. -/
  apply_cut_compl : ∀ ψ, h (cut {k : 𝔼 → κ | ∀ e ∈ Z, f (k e) ≤ M₀}ᶜ ψ) =
    (c : ℂ) • cut {k | ∀ e ∈ Z, f (k e) ≤ M₀}ᶜ ψ

/-- Some of the terms of an interaction. -/
theorem IsHeightInteraction.ite (hT : IsHeightInteraction Φ.term S f τ n) (hτ : 0 ≤ τ)
    (F : Finset K) : IsHeightInteraction (fun k ↦ if k ∈ F then Φ.term k else 0) S f τ n where
  apply_eq_zero k x y hxy := by
    split_ifs
    · exact hT.apply_eq_zero k hxy
    · rfl
  isSelfAdjoint k := by
    split_ifs
    · exact hT.isSelfAdjoint k
    · exact IsSelfAdjoint.zero _
  norm_le k := by
    split_ifs
    · exact hT.norm_le k
    · rwa [norm_zero]
  card_le := hT.card_le
  raises k e N ψ := by
    split_ifs
    · exact hT.raises k e N ψ
    · exact map_zero _

/-- The growth rate of the exponential moments under the relative evolution. -/
def relativeHeightSpeed (n : ℕ) (τ s b : ℝ) (M₀ : ℕ) : ℝ :=
  2 * n * τ * Real.sinh s + (2 * n * τ * Real.sinh s + Real.exp (s * M₀) * b) + 1

theorem relativeHeightSpeed_pos {s b : ℝ} (hτ : 0 ≤ τ) (hs : 0 < s) (hb : 0 ≤ b) (n M₀ : ℕ) :
    0 < relativeHeightSpeed n τ s b M₀ := by
  have := Real.sinh_nonneg_iff.2 hs.le
  unfold relativeHeightSpeed
  positivity

/-- **The relative evolution increases the exponential moment of a height by at most `e^{v|t|}`.**
The rate `v` does not depend on the set of terms. -/
theorem norm_exp_height_relative_le (hT : IsHeightInteraction Φ.term S f τ n) (hτ : 0 ≤ τ)
    (hh : IsHeightPenalty h f Z M₀ c) {b : ℝ} (hb : ‖h‖ ≤ b) (F : Finset K) (e : 𝔼) {s : ℝ}
    (hs : 0 < s) (N : ℕ) (ψ : ConfigL2 𝔼 κ) (t : ℝ) :
    ‖mulOp (heightWeight f e s N) _ (abs_heightWeight_le f e hs.le N)
      ((flowOn d hT.isSelfAdjoint F).relative (flowOnAdd d hT.isSelfAdjoint hh.isSelfAdjoint F)
        t ψ)‖ ≤ Real.exp (relativeHeightSpeed n τ s b M₀ * |t|) *
          ‖mulOp (heightWeight f e s N) _ (abs_heightWeight_le f e hs.le N) ψ‖ := by
  have hsum : ∑ k, (if k ∈ F then Φ.term k else 0) = Φ.hamiltonianOn F := by
    rw [Finset.sum_ite_mem, Finset.univ_inter]
    rfl
  have hTF := LocalNet.Interaction.isSelfAdjoint_hamiltonianOn hT.isSelfAdjoint F
  have hsa : IsSelfAdjoint (∑ k, (if k ∈ F then Φ.term k else 0)) := hsum ▸ hTF
  have hsa' : IsSelfAdjoint (∑ k, (if k ∈ F then Φ.term k else 0) + h) := hsa.add hh.isSelfAdjoint
  -- the two evolutions
  have h1 : ∀ t ψ, flowOn d hT.isSelfAdjoint F t ψ = propagator d hsa t ψ := fun t ψ ↦ by
    rw [propagator_congr rfl hsum hsa hTF]
    exact (propagator_eq_perturb d hTF (isSymmetric_of_isSelfAdjoint hTF) t ψ).symm
  have h2 : ∀ t ψ, flowOnAdd d hT.isSelfAdjoint hh.isSelfAdjoint F t ψ =
      propagator d hsa' t ψ := fun t ψ ↦ by
    have hTFh : IsSelfAdjoint (Φ.hamiltonianOn F + h) := hTF.add hh.isSelfAdjoint
    rw [propagator_congr rfl (by rw [hsum]) hsa' hTFh,
      propagator_eq_perturb d hTFh (isSymmetric_of_isSelfAdjoint hTFh),
      UnitaryFlow.perturb_add _ (isSymmetric_of_isSelfAdjoint hTF)
        (isSymmetric_of_isSelfAdjoint hh.isSelfAdjoint)]
  have h3 := norm_exp_height_propagator_le (d := d) (hT.ite hτ F) hτ hsa e hs N
    (propagator d hsa' t ψ) (-t)
  have h4 := norm_exp_height_propagator_add_le (d := d) (hT.ite hτ F) hτ hh.isSelfAdjoint
    hh.apply_eq_zero hh.cut_comm hh.apply_cut_compl hsa' e hs N ψ t
  rw [UnitaryFlow.relative_apply, h1, h2]
  refine h3.trans ((mul_le_mul_of_nonneg_left h4 (Real.exp_pos _).le).trans ?_)
  rw [← mul_assoc, ← Real.exp_add, abs_neg]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (norm_nonneg _)
  rw [← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg t)
  have h5 := mul_le_mul_of_nonneg_left hb (Real.exp_pos (s * M₀)).le
  rw [relativeHeightSpeed]
  linarith

/-- The constant in `LGT.LocalCutoff.potentialEnergy_localIntertwiner_sub_le`. -/
def intertwinerEnergyConst (p a : ℕ) (w s c₀ C v b : ℝ) : ℝ :=
  c₀ * (b + ∑' M : ℕ, (2 + (M : ℝ)) ^ a * (filterLocalityConst p w (2 * C) s *
    Real.exp (-(filterLocalityRate p w v s * ((M + 1 : ℕ) : ℝ) ^ kernelExponent p))))

/-- The sum in the constant converges. -/
theorem summable_intertwinerEnergy {p : ℕ} (hp : 1 ≤ p) (a : ℕ) {w s v : ℝ} (hw : 0 < w)
    (hs : 0 < s) (hv : 0 < v) (C : ℝ) :
    Summable fun M : ℕ ↦ (2 + (M : ℝ)) ^ a * (C *
      Real.exp (-(filterLocalityRate p w v s * ((M + 1 : ℕ) : ℝ) ^ kernelExponent p))) := by
  have h1 := (Real.summable_nat_pow_mul_exp_neg_mul_rpow a (filterLocalityRate_pos hp hw hv hs)
    (kernelExponent_pos hp)).comp_injective (add_left_injective 1)
  refine (h1.mul_left C).congr fun M ↦ ?_
  simp only [Function.comp_apply]
  push_cast
  rw [neg_mul]
  ring_nf

/-- **The mean energy of a site after a difference of two local intertwiners** is at most a constant
times a bound `d₀ ≤ b₀` of the norm of the difference. With `θ = 0` this is a bound for a single
intertwiner. -/
theorem potentialEnergy_localIntertwiner_sub_le (hT : IsHeightInteraction Φ.term S f τ n)
    (hτ : 0 ≤ τ) (hh : IsHeightPenalty h f Z M₀ c) {b : ℝ} (hb : ‖h‖ ≤ b) (F F' : Finset K) (e : 𝔼)
    {s : ℝ} (hs : 0 < s) {χ : ConfigL2 𝔼 κ} (hχ : ‖χ‖ = 1) {C : ℝ}
    (hχe : ∀ N, ‖mulOp (heightWeight f e s N) _ (abs_heightWeight_le f e hs.le N) χ‖ ≤ C)
    {u : κ → ℝ} {c₀ : ℝ} (hc₀ : 0 ≤ c₀) {a : ℕ} (hu : ∀ l, u l ≤ c₀ * (1 + f l) ^ a) {p : ℕ}
    (hp : 1 ≤ p) {w : ℝ} (hw : 0 < w) (c' : ℝ) {θ : ℂ} (hθ : ‖θ‖ ≤ 1) {d₀ b₀ : ℝ} (hd₀b : d₀ ≤ b₀)
    {D : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
    (hD : D = localIntertwiner d hT.isSelfAdjoint hh.isSelfAdjoint
        (integrable_spectralKernel hp hw) c' F -
      θ • localIntertwiner d hT.isSelfAdjoint hh.isSelfAdjoint (integrable_spectralKernel hp hw) c'
        F') (hd₀ : ‖D‖ ≤ d₀) :
    potentialEnergy (fun k : 𝔼 → κ ↦ u (k e)) (D χ) ≤
      ENNReal.ofReal (intertwinerEnergyConst p a w s c₀ C (relativeHeightSpeed n τ s b M₀) b₀ *
        d₀) := by
  have hb0 : 0 ≤ b := (norm_nonneg h).trans hb
  have hd0 : 0 ≤ d₀ := (norm_nonneg _).trans hd₀
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hχe 0)
  set v := relativeHeightSpeed n τ s b M₀ with hv
  have hv0 : 0 < v := relativeHeightSpeed_pos hτ hs hb0 n M₀
  let r (F : Finset K) (t : ℝ) : ConfigL2 𝔼 κ :=
    (flowOn d hT.isSelfAdjoint F).relative (flowOnAdd d hT.isSelfAdjoint hh.isSelfAdjoint F) t χ
  let y (t : ℝ) : ConfigL2 𝔼 κ := Complex.exp (t * c' * Complex.I) • (r F t - θ • r F' t)
  have hphase : ∀ t : ℝ, ‖Complex.exp (t * c' * Complex.I)‖ = 1 := fun t ↦ by
    rw [← Complex.ofReal_mul]
    exact Complex.norm_exp_ofReal_mul_I _
  have hx : D χ = ∫ t, (spectralKernel p w t : ℂ) • y t := by
    have hint : ∀ F, Integrable fun t : ℝ ↦
        ((spectralKernel p w t : ℂ) * Complex.exp (t * c' * Complex.I)) • r F t := fun F ↦
      UnitaryFlow.integrable_relative _ _ (integrable_spectralKernel hp hw) c' χ
    rw [hD, sub_apply, smul_apply, localIntertwiner, localIntertwiner,
      UnitaryFlow.relativeFilter_apply, UnitaryFlow.relativeFilter_apply, ← integral_smul]
    refine (integral_sub (hint F) ((hint F').smul θ)).symm.trans
      (integral_congr_ae (.of_forall fun t ↦ ?_))
    simp only [y, Pi.smul_apply]
    module
  have hxd : ‖∫ t, (spectralKernel p w t : ℂ) • y t‖ ≤ d₀ := by
    rw [← hx]
    refine (D.le_of_opNorm_le hd₀ χ).trans_eq ?_
    rw [hχ, mul_one]
  have hyc : Continuous y := (by fun_prop : Continuous fun t : ℝ ↦
    Complex.exp (t * c' * Complex.I)).smul ((UnitaryFlow.continuous_relative _ _ χ).sub
      ((UnitaryFlow.continuous_relative _ _ χ).const_smul θ))
  have hy2 : ∀ t, ‖y t‖ ≤ 2 := fun t ↦ by
    simp only [y]
    rw [norm_smul, hphase, one_mul]
    refine (norm_sub_le _ _).trans ?_
    simp only [r]
    rw [norm_smul, UnitaryFlow.norm_relative_apply, UnitaryFlow.norm_relative_apply, hχ]
    linarith
  have hyw : ∀ N t, ‖mulOp (heightWeight f e s N) _ (abs_heightWeight_le f e hs.le N) (y t)‖ ≤
      2 * C * Real.exp (v * |t|) := fun N t ↦ by
    simp only [y]
    rw [map_smul, map_sub, map_smul, norm_smul, hphase, one_mul]
    have h1 : ∀ F, ‖mulOp (heightWeight f e s N) _ (abs_heightWeight_le f e hs.le N) (r F t)‖ ≤
        Real.exp (v * |t|) * C := fun F ↦
      (norm_exp_height_relative_le hT hτ hh hb F e hs N χ t).trans
        (mul_le_mul_of_nonneg_left (hχe N) (Real.exp_pos _).le)
    refine (norm_sub_le _ _).trans ((add_le_add (h1 F) ((norm_smul_le _ _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) hθ).trans (h1 F')))).trans (le_of_eq (by ring)))
  have htail := norm_sq_cut_height_integral_le (e := e) (f := f) hp hw hs hyc hy2
    (by positivity : 0 ≤ 2 * C) hv0 hyw hxd
  have hP : 0 ≤ filterLocalityConst p w (2 * C) s :=
    nonneg_of_mul_nonneg_left ((norm_nonneg _).trans
      (norm_cut_height_integral_le (e := e) (f := f) hp hw hs hyc hy2 (by positivity) hv0 hyw 0))
        (Real.exp_pos _)
  rw [hx]
  refine (potentialEnergy_le_of_tails hc₀ hu htail).trans ?_
  have hsum := summable_intertwinerEnergy hp a hw hs hv0 (filterLocalityConst p w (2 * C) s)
  have h2 : ∀ M : ℕ, (2 + (M : ℝ)) ^ a * (d₀ * (filterLocalityConst p w (2 * C) s *
      Real.exp (-(filterLocalityRate p w v s * ((M + 1 : ℕ) : ℝ) ^ kernelExponent p)))) =
      d₀ * ((2 + (M : ℝ)) ^ a * (filterLocalityConst p w (2 * C) s *
        Real.exp (-(filterLocalityRate p w v s * ((M + 1 : ℕ) : ℝ) ^ kernelExponent p)))) :=
    fun M ↦ by ring
  simp only [h2]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun M ↦ by positivity) (hsum.mul_left d₀), tsum_mul_left,
    ← ENNReal.ofReal_add (sq_nonneg _) (mul_nonneg hd0 (tsum_nonneg fun M ↦ by positivity)),
    ← ENNReal.ofReal_mul hc₀]
  refine ENNReal.ofReal_le_ofReal ?_
  have h3 : ‖∫ t, (spectralKernel p w t : ℂ) • y t‖ ^ 2 ≤ d₀ * b₀ :=
    (pow_le_pow_left₀ (norm_nonneg _) hxd 2).trans (by
      rw [sq]
      exact mul_le_mul_of_nonneg_left hd₀b hd0)
  rw [intertwinerEnergyConst]
  calc _ ≤ c₀ * (d₀ * b₀ + d₀ * ∑' M : ℕ, (2 + (M : ℝ)) ^ a * (filterLocalityConst p w (2 * C) s *
        Real.exp (-(filterLocalityRate p w v s * ((M + 1 : ℕ) : ℝ) ^ kernelExponent p)))) := by
        gcongr
    _ = _ := by ring

end LocalCutoff

end LGT

end
