/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.HypercubicDistanceSum
import LGTLean.Models.YangMills.GlueballStates
import LGTLean.Reduction.BandCovariance
import LGTLean.Reduction.ProjectedStates

/-!
# A basis of the band of glueballs that is covariant under translations

In the setting of `LGT.YangMills.exists_glueball_basis` let the couplings of the plaquettes be
invariant under the translations of the torus. Then the basis of the band can be chosen covariant:
a translation by `v` maps `Φ_{x, q}` to `λ_v Φ_{x + v, q}`, where `λ_v` is the eigenvalue of the
ground state, `|λ_v| = 1`. The hopping matrix is invariant, `t_{i + v, j + v} = t_{ij}`, and decays
exponentially, uniformly in the volume (`LGT.YangMills.exists_covariant_glueball_basis`). In the
expansion through second order, the change to this basis contributes a commutator with the
first order matrix `A`. On each eigenspace of `A` the compression of this commutator is zero.
The cubic remainder still decays exponentially. These properties are collected in
`LGT.YangMills.IsLinkBasis.IsCovariantBand`.

*Proof.* The states `tr U_p Ω` that the plaquettes create from the ground state `Ω` are permuted by
the translations. Their projections on the band are close to the basis of
`LGT.YangMills.exists_glueball_frame`, and `LGT.exists_covariant_band_basis` applies.
-/

open Finset Matrix ManyBody MeasureTheory LGT.CompactGroup LGT.FluxTail LGT.PatternGap
  LGT.RepFunctions
open scoped InnerProductSpace lp

noncomputable section

namespace LGT

namespace YangMills

open MatterSites

/-! ### Translations of the torus -/

section Translation

variable {L D : ℕ}

/-- The translation of the links by `v`. -/
def torusLinkShift (v : Fin D → ZMod L) : Equiv.Perm ((Fin D → ZMod L) × Fin D) :=
  Equiv.prodCongr (Equiv.addRight v) (Equiv.refl _)

/-- The translation of the plaquettes by `v`. -/
def plaquetteShift (v : Fin D → ZMod L) : Equiv.Perm (PlaquetteIndex L D) :=
  Equiv.prodCongr (Equiv.addRight v) (Equiv.refl _)

theorem src_torusLinkShift (v : Fin D → ZMod L) (e : (Fin D → ZMod L) × Fin D) :
    (hypercubicTorus L D).src (torusLinkShift v e) =
      Equiv.addRight v ((hypercubicTorus L D).src e) :=
  rfl

theorem dst_torusLinkShift (v : Fin D → ZMod L) (e : (Fin D → ZMod L) × Fin D) :
    (hypercubicTorus L D).dst (torusLinkShift v e) =
      Equiv.addRight v ((hypercubicTorus L D).dst e) :=
  add_right_comm _ _ _

theorem steps_plaquetteShift (v : Fin D → ZMod L) (p : PlaquetteIndex L D) :
    (hypercubicSquares L D (plaquetteShift v p)).2.steps =
      (hypercubicSquares L D p).2.steps.map (Prod.map (torusLinkShift v) id) := by
  simp [hypercubicSquares, hypercubicPlaquette, Lattice.Path.steps, plaquetteShift, torusLinkShift,
    add_right_comm]

theorem orientedSteps_plaquetteShift (v : Fin D → ZMod L) (p : PlaquetteIndex L D) (r : Bool) :
    orientedSteps (plaquetteShift v p) r =
      (orientedSteps p r).map (Prod.map (torusLinkShift v) id) := by
  rw [orientedSteps, orientedSteps, steps_plaquetteShift]
  split_ifs
  · exact reverseSteps_map _ _
  · rfl

end Translation

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D₀ : G →* Matrix n n ℂ}
  [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] {μ : Measure G} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
  {hD : Continuous D₀} {hU : ∀ g, D₀ g ∈ Matrix.unitaryGroup n ℂ}
  {ι' : Type*} [Fintype ι'] {T : ι' → lieAlgebra D₀}
  {ι : Type*} {d : ι → Type*} [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] {R : IrrepFamily G d}
  {b : Module.Basis (Σ J, d J × d J) ℂ (Space D₀)} {C ℓ : ι → ℝ} {o : Σ J, d J × d J} {c : ℝ}
  {M : ℕ}

omit [μ.IsMulLeftInvariant] [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] in
/-- **The translations commute with the Hamiltonian**, if the couplings are invariant. -/
theorem IsLinkBasis.relabelL2_energy (hb : IsLinkBasis μ hD hU T b (fun x ↦ C x.1) o c) {L D : ℕ}
    [NeZero L] {β : {μν : Fin D × Fin D // μν.1 < μν.2} → ℂ} {a : ℝ} (v : Fin D → ZMod L)
    (ψ z : ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J))
    (hz : ∀ x, z x = ((∑ e, a * C (x e).1 : ℝ) : ℂ) * ψ x +
      (∑ p : PlaquetteIndex L D,
        hb.magneticOperator (β p.2) (hypercubicSquares L D p).2.steps) ψ x)
    (x : (Fin D → ZMod L) × Fin D → Σ J, d J × d J) :
    relabelL2 (torusLinkShift v) z x =
      ((∑ e, a * C (x e).1 : ℝ) : ℂ) * relabelL2 (torusLinkShift v) ψ x +
        (∑ p : PlaquetteIndex L D, hb.magneticOperator (β p.2) (hypercubicSquares L D p).2.steps)
          (relabelL2 (torusLinkShift v) ψ) x := by
  have h1 : relabelL2 (torusLinkShift v) ((∑ p : PlaquetteIndex L D,
      hb.magneticOperator (β p.2) (hypercubicSquares L D p).2.steps) ψ) =
        (∑ p : PlaquetteIndex L D, hb.magneticOperator (β p.2) (hypercubicSquares L D p).2.steps)
          (relabelL2 (torusLinkShift v) ψ) := by
    rw [_root_.sum_apply, _root_.sum_apply, map_sum, ← Equiv.sum_comp (plaquetteShift v)
      fun p : PlaquetteIndex L D ↦ hb.magneticOperator (β p.2) (hypercubicSquares L D p).2.steps
        (relabelL2 (torusLinkShift v) ψ)]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have h2 := DFunLike.congr_fun (hb.relabelL2_magneticOperator (torusLinkShift v) (β p.2)
      (hypercubicSquares L D p).2.steps) ψ
    rw [steps_plaquetteShift]
    exact h2
  rw [← h1, relabelL2_apply, relabelL2_apply, relabelL2_apply, hz]
  congr 3
  exact Equiv.sum_comp (torusLinkShift v) fun e ↦ a * C (x e).1

omit [μ.IsMulLeftInvariant] in
/-- An estimate for `z tr U_p + h.c.` with `z = 1` and `z = i` gives one for `tr U_p` and
`tr U_p†`. -/
theorem IsLinkBasis.norm_inner_loopOperator_sub_le {κ : Type*} {b : Module.Basis κ ℂ (Space D₀)}
    {ev : κ → ℝ} {o : κ} {c : ℝ} (hb : IsLinkBasis μ hD hU T b ev o c) {L D : ℕ}
    (p : PlaquetteIndex L D) (r : Bool) {φ φ' Ω Ω' : ConfigL2 ((Fin D → ZMod L) × Fin D) κ} {ζ : ℂ}
    {η : ℝ}
    (h1 : ‖⟪φ, hb.magneticOperator 1 (hypercubicSquares L D p).2.steps Ω⟫_ℂ -
      ζ * ⟪φ', hb.magneticOperator 1 (hypercubicSquares L D p).2.steps Ω'⟫_ℂ‖ ≤ η)
    (h2 : ‖⟪φ, hb.magneticOperator Complex.I (hypercubicSquares L D p).2.steps Ω⟫_ℂ -
      ζ * ⟪φ', hb.magneticOperator Complex.I (hypercubicSquares L D p).2.steps Ω'⟫_ℂ‖ ≤ η) :
    ‖⟪φ, hb.loopOperator (orientedSteps p r) Ω⟫_ℂ -
      ζ * ⟪φ', hb.loopOperator (orientedSteps p r) Ω'⟫_ℂ‖ ≤ η := by
  have h3 : ∀ φ χ : ConfigL2 ((Fin D → ZMod L) × Fin D) κ,
      ⟪φ, hb.loopOperator (orientedSteps p r) χ⟫_ℂ = 1 / 2 *
        (⟪φ, hb.magneticOperator 1 (hypercubicSquares L D p).2.steps χ⟫_ℂ +
          (if r then Complex.I else -Complex.I) *
            ⟪φ, hb.magneticOperator Complex.I (hypercubicSquares L D p).2.steps χ⟫_ℂ) :=
      fun φ χ ↦ by
    rw [hb.loopOperator_orientedSteps, _root_.smul_apply, _root_.add_apply, _root_.smul_apply,
      inner_smul_right, inner_add_right, inner_smul_right]
  have hI : ‖(if r then Complex.I else -Complex.I : ℂ)‖ = 1 := by split_ifs <;> simp
  have h6 : ∀ (x₁ x₂ y₁ y₂ e : ℂ), 1 / 2 * (x₁ + e * x₂) - ζ * (1 / 2 * (y₁ + e * y₂)) =
      1 / 2 * ((x₁ - ζ * y₁) + e * (x₂ - ζ * y₂)) := fun _ _ _ _ _ ↦ by ring
  have h7 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  rw [h3, h3, h6, norm_mul, h7]
  refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add h1
    ((norm_mul_le _ _).trans (mul_le_mul hI.le h2 (norm_nonneg _) zero_le_one))))
      (by norm_num)).trans (le_of_eq ?_)
  ring

/-- The bound of the sums of `e^{-dist / 4}` over the points and an index with `m` values. -/
def plaquetteSum (D m : ℕ) : ℝ := m * distanceSum D (1 / 4) + 1

theorem one_le_plaquetteSum (D m : ℕ) : 1 ≤ plaquetteSum D m := by
  have hds : 0 ≤ distanceSum D (1 / 4) := tsum_nonneg fun r ↦ by positivity
  rw [plaquetteSum]
  exact le_add_of_nonneg_left (by positivity)

theorem sum_exp_dist_plaquette_le {L D : ℕ} [NeZero L] [Fact (1 < L)] {Q : Type*} [Fintype Q]
    (x : Fin D → ZMod L) : ∑ j : (Fin D → ZMod L) × Q,
      Real.exp (-(1 / 2 / 2 * ((hypercubicNeighbours L D).dist x j.1 : ℝ))) ≤
        plaquetteSum D (Fintype.card Q) := by
  have h1 : ∑ j : (Fin D → ZMod L) × Q,
      Real.exp (-(1 / 2 / 2 * ((hypercubicNeighbours L D).dist x j.1 : ℝ))) =
      Fintype.card Q * ∑ y, Real.exp (-(1 / 4 * ((hypercubicNeighbours L D).dist x y : ℝ))) := by
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← Finset.mul_sum]
    norm_num
  rw [h1, plaquetteSum]
  exact (mul_le_mul_of_nonneg_left (sum_exp_neg_dist_le (by norm_num) x)
    (by positivity)).trans (le_add_of_nonneg_right zero_le_one)

/-- The energies of the band are between that of the ground state and those above. -/
private theorem energy_order {a c g κ e e₀ : ℝ} (ha : 0 < a) (hc : 0 < c) (hg : 0 < g)
    (h2 : κ * (8 * c + g) ≤ g / 2)
    (h3 : |e - e₀ - 4 * a * c| ≤ κ * (4 * a * c)) :
    e ≠ e₀ ∧ e < e₀ + (1 - κ) * (a * (4 * c + g)) := by
  have hac : 0 < 4 * a * c := by positivity
  have h4 : a * (κ * (8 * c + g)) ≤ a * (g / 2) := mul_le_mul_of_nonneg_left h2 ha.le
  have h5 : 0 < a * g := by positivity
  obtain ⟨h6, h7⟩ := abs_le.1 h3
  refine ⟨fun h ↦ ?_, by nlinarith⟩
  rw [h] at h6
  nlinarith

/-- The translations of the torus preserve the gauge-invariant states. -/
theorem relabelL2_torusLinkShift_mem {κ : Type*} {b : Module.Basis κ ℂ (Space D₀)}
    {ev : κ → ℝ} {o : κ} {c : ℝ} (hb : IsLinkBasis μ hD hU T b ev o c) {L D : ℕ} [NeZero L]
    (v : Fin D → ZMod L) {ψ : ConfigL2 ((Fin D → ZMod L) × Fin D) κ}
    (hψ : ψ ∈ invariantLinks b (hypercubicTorus L D)) :
    relabelL2 (torusLinkShift v) ψ ∈ invariantLinks b (hypercubicTorus L D) :=
  relabelL2_mem_invariantLinks (V := Fin D → ZMod L) (Λ := hypercubicTorus L D) hb
    (torusLinkShift v) (σ := Equiv.addRight v) (src_torusLinkShift v) (dst_torusLinkShift v) hψ

omit [μ.IsMulLeftInvariant] in
/-- The translations on the states that a Wilson loop creates from an eigenvector of them. -/
theorem IsLinkBasis.relabelL2_loopOperator_shift {κ : Type*}
    {b : Module.Basis κ ℂ (Space D₀)} {ev : κ → ℝ} {o : κ} {c : ℝ}
    (hb : IsLinkBasis μ hD hU T b ev o c) {L D : ℕ} [NeZero L] (v : Fin D → ZMod L)
    (p : PlaquetteIndex L D) (r : Bool) {Ω : ConfigL2 ((Fin D → ZMod L) × Fin D) κ} {z : ℂ}
    (hΩ : relabelL2 (torusLinkShift v) Ω = z • Ω) :
    relabelL2 (torusLinkShift v) (hb.loopOperator (orientedSteps p r) Ω) =
      z • hb.loopOperator (orientedSteps (plaquetteShift v p) r) Ω := by
  have h1 := DFunLike.congr_fun (hb.relabelL2_loopOperator (torusLinkShift v)
    (orientedSteps p r)) Ω
  rw [← orientedSteps_plaquetteShift] at h1
  change relabelL2 (torusLinkShift v) (hb.loopOperator (orientedSteps p r) Ω) =
    hb.loopOperator (orientedSteps (plaquetteShift v p) r) (relabelL2 (torusLinkShift v) Ω) at h1
  rw [h1, hΩ, map_smul]

omit [μ.IsMulLeftInvariant] in
/-- The matrix elements between a state `φ` and the states that the Wilson loops create from the
ground state, from those of the magnetic energies. -/
private theorem IsLinkBasis.norm_inner_created_sub_le {κ : Type*} {b : Module.Basis κ ℂ (Space D₀)}
    {ev : κ → ℝ} {o : κ} {c : ℝ} (hb : IsLinkBasis μ hD hU T b ev o c) {L D : ℕ} [NeZero L]
    {Q : Type*} [DecidableEq Q] {dir : Q → Directions D} {ori : Q → Bool}
    (hw : Orthonormal ℂ fun i : (Fin D → ZMod L) × Q ↦
      hb.loopOperator (orientedSteps (i.1, dir i.2) (ori i.2)) (ketL2 fun _ ↦ o))
    {φ Ω : ConfigL2 ((Fin D → ZMod L) × Fin D) κ} {ζ : ℂ} {η : ℝ} {j : (Fin D → ZMod L) × Q}
    (hcr : ∀ (p : PlaquetteIndex L D) (z : ℂ), ‖z‖ ≤ 1 →
      ‖⟪φ, hb.magneticOperator z (hypercubicSquares L D p).2.steps Ω⟫_ℂ -
          ζ * ⟪hb.loopOperator (orientedSteps (j.1, dir j.2) (ori j.2)) (ketL2 fun _ ↦ o),
            hb.magneticOperator z (hypercubicSquares L D p).2.steps (ketL2 fun _ ↦ o)⟫_ℂ‖ ≤
        η * Real.exp (-((hypercubicNeighbours L D).dist p.1 j.1 / 2)))
    (i : (Fin D → ZMod L) × Q) :
    ‖⟪φ, hb.loopOperator (orientedSteps (i.1, dir i.2) (ori i.2)) Ω⟫_ℂ - if j = i then ζ else 0‖ ≤
      η * Real.exp (-(1 / 2 * ((hypercubicNeighbours L D).dist j.1 i.1 : ℝ))) := by
  have h4 : (if j = i then ζ else 0) = ζ * ⟪hb.loopOperator (orientedSteps (j.1, dir j.2) (ori j.2))
      (ketL2 fun _ ↦ o),
        hb.loopOperator (orientedSteps (i.1, dir i.2) (ori i.2)) (ketL2 fun _ ↦ o)⟫_ℂ := by
    have h5 := orthonormal_iff_ite.1 hw j i
    rcases eq_or_ne j i with h | h
    · rw [ite_eq_left h] at h5 ⊢
      rw [h5, mul_one]
    · rw [ite_eq_right h] at h5 ⊢
      rw [h5, mul_zero]
  rw [h4]
  refine (hb.norm_inner_loopOperator_sub_le (i.1, dir i.2) (ori i.2)
    (hcr (i.1, dir i.2) 1 (by rw [norm_one]))
    (hcr (i.1, dir i.2) Complex.I (by rw [Complex.norm_I]))).trans (le_of_eq ?_)
  rw [SimpleGraph.dist_comm, div_eq_inv_mul ((hypercubicNeighbours L D).dist j.1 i.1 : ℝ) 2,
    one_div]

/-- The basis change contributes a commutator with the first order matrix. -/
private theorem second_order_transfer {I : Type*} [Fintype I] {a θ K K₁ K₂ N : ℝ}
    (ha : 0 < a) (hθ : 0 < θ) (hθa : θ ≤ a) (hK₁ : 0 < K₁) (hK₂ : 0 < K₂)
    (hN : 1 ≤ N) {ζ : ℂ} (hζ : 1 / 2 ≤ ‖ζ‖)
    {ρ : I → I → ℝ} (hρ : ∀ i j, 0 ≤ ρ i j) {t t' e z : I → I → ℂ}
    {B V : Matrix I I ℂ}
    (h₁ : ∀ i j, ‖t i j - e i j - z i j‖ ≤ K₁ * (θ ^ 3 / a ^ 2) * Real.exp (-(ρ i j / 2)))
    (h₂ : ∀ i j, ‖z i j - B i j‖ ≤ K₂ * (θ ^ 2 / a) * Real.exp (-(ρ i j / 2)))
    (h₃ : ∀ M : ℝ, 0 ≤ M → (∀ i j, ‖t i j - e i j - B i j‖ ≤ M * Real.exp (-(ρ i j / 2))) →
      ∀ i j, ‖t' i j - t i j - (B * V - V * B) i j‖ ≤
        (6 * (N * (K₁ * (θ / a) / ‖ζ‖)) * (2 * (N * (K₁ * θ)) * (6 * (N * (K₁ * (θ / a) / ‖ζ‖)))) +
          2 * (N * M) * (6 * (N * (K₁ * (θ / a) / ‖ζ‖)))) * Real.exp (-(1 / 2 / 2 * ρ i j)))
    (hK : K₁ + 288 * (N * K₁) ^ 3 + 24 * (N * (K₁ + K₂)) * (N * K₁) ≤ K) (i j : I) :
    ‖t' i j - e i j - z i j - (B * V - V * B) i j‖ ≤
      K * (θ ^ 3 / a ^ 2) * Real.exp (-(ρ i j / 4)) := by
  have h0 : 0 ≤ θ ^ 3 / a ^ 2 := by positivity
  have h4 : θ ^ 3 / a ^ 2 ≤ θ ^ 2 / a := by
    have h5 : θ ^ 3 / a ^ 2 = θ ^ 2 / a * (θ / a) := by field_simp
    rw [h5]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one ha).2 hθa)
  have h5 : ∀ i j, ‖t i j - e i j - B i j‖ ≤
      (K₁ + K₂) * (θ ^ 2 / a) * Real.exp (-(ρ i j / 2)) := fun i j ↦ by
    rw [show t i j - e i j - B i j =
      (t i j - e i j - z i j) + (z i j - B i j) by ring]
    refine (norm_add_le _ _).trans ((add_le_add (h₁ i j) (h₂ i j)).trans ?_)
    have h7 : K₁ * (θ ^ 3 / a ^ 2) * Real.exp (-(ρ i j / 2)) ≤
        K₁ * (θ ^ 2 / a) * Real.exp (-(ρ i j / 2)) := by gcongr
    linarith
  have h6 := h₃ _ (by positivity) h5 i j
  rw [show 1 / 2 / 2 * ρ i j = ρ i j / 4 by ring] at h6
  have h7 : 6 * (N * (K₁ * (θ / a) / ‖ζ‖)) ≤ 12 * (N * K₁) * (θ / a) := by
    have h8 : K₁ * (θ / a) / ‖ζ‖ ≤ 2 * (K₁ * (θ / a)) := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith [show 0 ≤ K₁ * (θ / a) by positivity]
    calc _ ≤ 6 * (N * (2 * (K₁ * (θ / a)))) := by gcongr
      _ = _ := by ring
  have h8 : ‖t' i j - t i j - (B * V - V * B) i j‖ ≤
      (288 * (N * K₁) ^ 3 + 24 * (N * (K₁ + K₂)) * (N * K₁)) * (θ ^ 3 / a ^ 2) *
        Real.exp (-(ρ i j / 4)) := by
    refine h6.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
    calc _ ≤ 12 * (N * K₁) * (θ / a) * (2 * (N * (K₁ * θ)) * (12 * (N * K₁) * (θ / a))) +
          2 * (N * ((K₁ + K₂) * (θ ^ 2 / a))) * (12 * (N * K₁) * (θ / a)) := by gcongr
      _ = _ := by ring
  have h9 : Real.exp (-(ρ i j / 2)) ≤ Real.exp (-(ρ i j / 4)) :=
    Real.exp_le_exp.2 (by linarith [hρ i j])
  rw [show t' i j - e i j - z i j - (B * V - V * B) i j =
    (t' i j - t i j - (B * V - V * B) i j) + (t i j - e i j - z i j) by ring]
  refine (norm_add_le _ _).trans ((add_le_add h8 (h₁ i j)).trans ?_)
  calc _ ≤ (288 * (N * K₁) ^ 3 + 24 * (N * (K₁ + K₂)) * (N * K₁)) * (θ ^ 3 / a ^ 2) *
        Real.exp (-(ρ i j / 4)) + K₁ * (θ ^ 3 / a ^ 2) * Real.exp (-(ρ i j / 4)) := by gcongr
    _ = (K₁ + 288 * (N * K₁) ^ 3 + 24 * (N * (K₁ + K₂)) * (N * K₁)) *
        (θ ^ 3 / a ^ 2) * Real.exp (-(ρ i j / 4)) := by ring
    _ ≤ _ := by gcongr

/-- The first order of a matrix in a new basis that is close to the old one. -/
private theorem first_order_transfer {a θ K₁ K₂ M ρ : ℝ} (ha : 0 < a) (hθ : 0 < θ) (hθa : θ ≤ a)
    (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (hρ : 0 ≤ ρ) {t t' e z f : ℂ}
    (h₁ : ‖t' - t‖ ≤ M * (θ ^ 2 / a) * Real.exp (-(ρ / 4)))
    (h₂ : ‖t - e - z‖ ≤ K₁ * (θ ^ 3 / a ^ 2) * Real.exp (-(ρ / 2)))
    (h₃ : ‖z - f‖ ≤ K₂ * (θ ^ 2 / a) * Real.exp (-(ρ / 2))) :
    ‖t' - e - f‖ ≤ (K₁ + K₂ + M) * (θ ^ 2 / a) * Real.exp (-(ρ / 4)) := by
  have h4 : θ ^ 3 / a ^ 2 ≤ θ ^ 2 / a := by
    have h5 : θ ^ 3 / a ^ 2 = θ ^ 2 / a * (θ / a) := by field_simp
    rw [h5]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one ha).2 hθa)
  have h5 : Real.exp (-(ρ / 2)) ≤ Real.exp (-(ρ / 4)) := Real.exp_le_exp.2 (by linarith)
  have h6 : t' - e - f = (t' - t) + (t - e - z) + (z - f) := by ring
  have h7 : K₁ * (θ ^ 3 / a ^ 2) * Real.exp (-(ρ / 2)) ≤
      K₁ * (θ ^ 2 / a) * Real.exp (-(ρ / 4)) := by gcongr
  have h8 : K₂ * (θ ^ 2 / a) * Real.exp (-(ρ / 2)) ≤
      K₂ * (θ ^ 2 / a) * Real.exp (-(ρ / 4)) := by gcongr
  rw [h6]
  refine ((norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)).trans ?_
  linarith

open Classical in
/-- `LGT.exists_covariant_band_basis` for states that are labelled by the points and an index
`q`, with the distance of the points, and with the second order of the matrix. -/
private theorem exists_covariant_plaquette_basis {X : Type*} {d : X → ℝ}
    {B : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} {L D : ℕ} [NeZero L] [Fact (1 < L)] {Q : Type*} [Fintype Q]
    {Φ gs : (Fin D → ZMod L) × Q → ℓ²(X, ℂ)}
    {t : Matrix ((Fin D → ZMod L) × Q) ((Fin D → ZMod L) × Q) ℂ} {e ζ : ℂ} {K₁ K₂ a θ : ℝ}
    {Sh : (Fin D → ZMod L) → ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} {lam : (Fin D → ZMod L) → ℂ}
    (hΦ : Orthonormal ℂ Φ) (ht : t.IsHermitian)
    (hHΦ : ∀ j x, (d x : ℂ) * Φ j x + B (Φ j) x = ∑ i, t i j * Φ i x)
    (htε : ∀ i j, ‖t i j - if i = j then e else 0‖ ≤
      K₁ * θ * Real.exp (-((hypercubicNeighbours L D).dist i.1 j.1 / 2)))
    (hS : ∀ v a b, ⟪Sh v a, Sh v b⟫_ℂ = ⟪a, b⟫_ℂ)
    (hSW : ∀ v, ∀ a ∈ Submodule.span ℂ (Set.range Φ),
      Sh v a ∈ Submodule.span ℂ (Set.range Φ))
    (hSH : ∀ v (a z : ℓ²(X, ℂ)), (∀ x, z x = d x * a x + B a x) →
      ∀ x, Sh v z x = d x * Sh v a x + B (Sh v a) x)
    (hlam : ∀ v, ‖lam v‖ = 1)
    (hSg : ∀ v x q, Sh v (gs (x, q)) = lam v • gs (x + v, q)) (hζ : 1 / 2 ≤ ‖ζ‖)
    (hgs : ∀ i j, ‖⟪Φ j, gs i⟫_ℂ - if j = i then ζ else 0‖ ≤ K₁ * (θ / a) *
      Real.exp (-(1 / 2 * ((hypercubicNeighbours L D).dist j.1 i.1 : ℝ))))
    (hsm : plaquetteSum D (Fintype.card Q) * (K₁ * (θ / a)) ≤ 1 / 80) (ha : 0 < a) (hθ : 0 < θ)
    (hθa : θ ≤ a) (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) :
    ∃ (Φ' : (Fin D → ZMod L) × Q → ℓ²(X, ℂ))
      (t' : Matrix ((Fin D → ZMod L) × Q) ((Fin D → ZMod L) × Q) ℂ), Orthonormal ℂ Φ' ∧
      Submodule.span ℂ (Set.range Φ') = Submodule.span ℂ (Set.range Φ) ∧ t'.IsHermitian ∧
      (∀ j x, (d x : ℂ) * Φ' j x + B (Φ' j) x = ∑ i, t' i j * Φ' i x) ∧
      (∀ i j, ‖t' i j - if i = j then e else 0‖ ≤
        2 * (plaquetteSum D (Fintype.card Q) * (K₁ * θ)) *
          Real.exp (-((hypercubicNeighbours L D).dist i.1 j.1 / 4))) ∧
      (∀ v x q, Sh v (Φ' (x, q)) = lam v • Φ' (x + v, q)) ∧
      (∀ v x q y q', t' (x + v, q) (y + v, q') = t' (x, q) (y, q')) ∧
      (∀ i j, ‖t' i j - t i j‖ ≤ 28 * (plaquetteSum D (Fintype.card Q) * K₁ *
        (plaquetteSum D (Fintype.card Q) * K₁)) * (θ ^ 2 / a) *
          Real.exp (-((hypercubicNeighbours L D).dist i.1 j.1 / 4))) ∧
      (∃ V : Matrix ((Fin D → ZMod L) × Q) ((Fin D → ZMod L) × Q) ℂ,
        ∀ (z : (Fin D → ZMod L) × Q → (Fin D → ZMod L) × Q → ℂ)
          (F : Matrix ((Fin D → ZMod L) × Q) ((Fin D → ZMod L) × Q) ℂ),
        (∀ i j, ‖t i j - (if i = j then e else 0) - z i j‖ ≤ K₁ * (θ ^ 3 / a ^ 2) *
          Real.exp (-((hypercubicNeighbours L D).dist i.1 j.1 / 2))) →
        (∀ i j, ‖z i j - F i j‖ ≤ K₂ * (θ ^ 2 / a) *
          Real.exp (-((hypercubicNeighbours L D).dist i.1 j.1 / 2))) →
        ∀ i j, ‖t' i j - (if i = j then e else 0) - z i j - (F * V - V * F) i j‖ ≤
          (K₁ + 288 * (plaquetteSum D (Fintype.card Q) * K₁) ^ 3 +
            24 * (plaquetteSum D (Fintype.card Q) * (K₁ + K₂)) *
              (plaquetteSum D (Fintype.card Q) * K₁)) * (θ ^ 3 / a ^ 2) *
              Real.exp (-((hypercubicNeighbours L D).dist i.1 j.1 / 4))) ∧
      (∀ (V : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) (π : Equiv.Perm ((Fin D → ZMod L) × Q)) (z : ℂ),
        IsEnergySymmetry d B (Submodule.span ℂ (Set.range Φ)) V → ‖z‖ = 1 →
          (∀ i, V (gs i) = z • gs (π i)) →
            (∀ i, V (Φ' i) = z • Φ' (π i)) ∧ ∀ i j, t' (π i) (π j) = t' i j) ∧
      ∀ (C : ℓ²(X, ℂ) →ₗ⋆[ℂ] ℓ²(X, ℂ)) (z : ℂ), (∀ a b, ⟪C a, C b⟫_ℂ = ⟪b, a⟫_ℂ) →
        (∀ a, C (C a) = a) →
        (∀ a ∈ Submodule.span ℂ (Set.range Φ), C a ∈ Submodule.span ℂ (Set.range Φ)) →
        (∀ a y : ℓ²(X, ℂ), (∀ x, y x = d x * a x + B a x) →
          ∀ x, C y x = d x * C a x + B (C a) x) →
        ‖z‖ = 1 → (∀ i, C (gs i) = z • gs i) → ∀ i j, (t' i j).im = 0 := by
  set N : ℝ := plaquetteSum D (Fintype.card Q) with hN
  have hN1 : 1 ≤ N := one_le_plaquetteSum _ _
  set ρ : (Fin D → ZMod L) × Q → (Fin D → ZMod L) × Q → ℝ := fun i j ↦
    ((hypercubicNeighbours L D).dist i.1 j.1 : ℝ) with hρ
  have hhalf : ∀ y : ℝ, y / 2 = 1 / 2 * y := fun y ↦ by ring
  have hζ0 : ζ ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le (by norm_num) hζ)
  obtain ⟨Φ', t', h1, h2, h3, h4, h5, h6, h7, h8, ⟨V, hV⟩, hsym, hreal⟩ :=
    exists_covariant_band_basis
    (d := d) (T := B) (ρ := ρ) (κ := 1 / 2) (N := N) (ε := e) (K := K₁ * θ) (S := Sh)
    (π := fun v ↦ Equiv.prodCongr (Equiv.addRight v) (Equiv.refl _)) (lam := lam) (g := gs)
    (η := K₁ * (θ / a))
    (fun i ↦ by simp only [hρ, SimpleGraph.dist_self, Nat.cast_zero])
    (fun i j ↦ Nat.cast_nonneg _)
    (fun i j ↦ by simp only [hρ, SimpleGraph.dist_comm])
    (fun i j k ↦ by
      have h1 := (reachable_hypercubicNeighbours i.1 j.1).dist_triangle_left k.1
      simp only [hρ]
      exact_mod_cast h1)
    (by norm_num) (by positivity) (fun i ↦ sum_exp_dist_plaquette_le (Q := Q) i.1) hΦ ht hHΦ
    (by positivity) (fun i j ↦ by
      have h1 := htε i j
      rwa [hhalf] at h1) hS hSW hSH hlam (fun v i ↦ hSg v i.1 i.2) hζ0 (by positivity) hgs
    (by linarith)
  refine ⟨Φ', t', h1, h2, h3, h4, fun i j ↦ ?_, fun v x q ↦ h6 v (x, q),
    fun v x q y q' ↦ h7 v (x, q) (y, q'), fun i j ↦ ?_, ⟨V, fun z F hz hz' i j ↦
      second_order_transfer ha hθ hθa hK₁ hK₂ hN1 hζ (ρ := ρ) (fun i j ↦ Nat.cast_nonneg _)
        (e := fun i j ↦ if i = j then e else 0) hz hz' (fun K' hK' h i j ↦
          hV F K' hK' (fun i j ↦ by
            have h9 := h i j
            rwa [hhalf] at h9) i j) le_rfl i j⟩, hsym, hreal⟩
  · have h9 := h5 i j
    have h10 : 1 / 2 / 2 * ρ i j = ρ i j / 4 := by ring
    rwa [h10] at h9
  · have h9 := h8 (K₁ * θ) (by positivity) (fun i j ↦ by
      have h1 := htε i j
      rwa [hhalf] at h1) i j
    have h10 : 1 / 2 / 2 * ρ i j = ρ i j / 4 := by ring
    rw [h10] at h9
    refine h9.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
    have h11 : K₁ * (θ / a) / ‖ζ‖ ≤ 2 * (K₁ * (θ / a)) := by
      rw [div_le_iff₀ (lt_of_lt_of_le (by norm_num) hζ)]
      have : 0 ≤ K₁ * (θ / a) := by positivity
      nlinarith
    calc _ ≤ 14 * (N * (2 * (K₁ * (θ / a))) * (N * (K₁ * θ))) := by gcongr
      _ = _ := by field_simp; ring

/-- All energies of the band lie below the gap. -/
private theorem energy_lt {m : ℕ} {E : Fin (m + 1) → ℝ} {a c g x : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hg : 0 < g) (hx : x < 1) (hsm : x * (8 * c + g) ≤ g / 2)
    (hE : ∀ k, k ≠ 0 → |E k - E 0 - 4 * a * c| ≤ x * (4 * a * c)) (k : Fin (m + 1)) :
    E k < E 0 + (1 - x) * (a * (4 * c + g)) := by
  by_cases hk : k = 0
  · have h8 : 0 < (1 - x) * (a * (4 * c + g)) := mul_pos (by linarith) (by positivity)
    rw [hk]
    linarith
  · exact (energy_order ha hc hg hsm (hE k hk)).2

open Classical in
/-- The projections of vectors that are localized at the plaquettes. -/
private theorem hasLocalizedProjections_plaquettes {X : Type*} {d : X → ℝ}
    {T : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} {L D : ℕ} [NeZero L] [Fact (1 < L)] {Q : Type*} [Fintype Q]
    {Φ gs : (Fin D → ZMod L) × Q → ℓ²(X, ℂ)}
    {t : Matrix ((Fin D → ZMod L) × Q) ((Fin D → ZMod L) × Q) ℂ} {ε ζ : ℂ} {K₁ a θ : ℝ}
    (hΦ : Orthonormal ℂ Φ)
    (hHΦ : ∀ j x, (d x : ℂ) * Φ j x + T (Φ j) x = ∑ i, t i j * Φ i x)
    (htε : ∀ i j, ‖t i j - if i = j then ε else 0‖ ≤
      K₁ * θ * Real.exp (-((hypercubicNeighbours L D).dist i.1 j.1 / 2)))
    (hζ : 1 / 2 ≤ ‖ζ‖) (hζ' : ‖ζ‖ ≤ 1)
    (hgs : ∀ i j, ‖⟪Φ j, gs i⟫_ℂ - if j = i then ζ else 0‖ ≤ K₁ * (θ / a) *
      Real.exp (-(1 / 2 * ((hypercubicNeighbours L D).dist j.1 i.1 : ℝ))))
    (hsm : plaquetteSum D (Fintype.card Q) * (K₁ * (θ / a)) ≤ 1 / 80) (hK₁ : 0 < K₁) (ha : 0 < a)
    (hθ : 0 < θ) :
    HasLocalizedProjections d T
      (fun i j : (Fin D → ZMod L) × Q ↦ ((hypercubicNeighbours L D).dist i.1 j.1 : ℝ))
      (1 / 2 / 2) (Submodule.span ℂ (Set.range Φ)) gs ε (3 * K₁ * (θ / a)) (3 * K₁ * θ) := by
  have h := hasLocalizedProjections (d := d) (T := T) (κ := 1 / 2)
    (N := plaquetteSum D (Fintype.card Q)) (η := K₁ * (θ / a)) (K := K₁ * θ)
    (ρ := fun i j : (Fin D → ZMod L) × Q ↦ ((hypercubicNeighbours L D).dist i.1 j.1 : ℝ))
    (fun i j ↦ Nat.cast_nonneg _) (fun i j ↦ by simp only [SimpleGraph.dist_comm])
    (fun i j k ↦ by
      have h1 := (reachable_hypercubicNeighbours i.1 j.1).dist_triangle_left k.1
      exact_mod_cast h1)
    (by norm_num) (fun i ↦ sum_exp_dist_plaquette_le (Q := Q) i.1) hΦ hHΦ (by positivity)
    (fun i j ↦ by
      have h1 := htε i j
      rwa [show ((hypercubicNeighbours L D).dist i.1 j.1 : ℝ) / 2 =
        1 / 2 * ((hypercubicNeighbours L D).dist i.1 j.1 : ℝ) by ring] at h1)
    hζ hζ' (by positivity) hgs (by linarith)
  rwa [← mul_assoc, ← mul_assoc] at h

section Band

variable {κ : Type*} {b : Module.Basis κ ℂ (Space D₀)} {ev : κ → ℝ} {o : κ} {c : ℝ}
  (hb : IsLinkBasis μ hD hU T b ev o c) {D L : ℕ} [NeZero L] {Q : Type*} [Fintype Q]

open Classical in
/-- **The band of one glueball** on the torus of period `L`, for the Hamiltonian
`H = a Σ_e E_e² + Σ_p (β_p tr U_p + h.c.)` with couplings that depend on the directions of a
plaquette only. The index `q ∈ Q` has the pair of directions `dir q` and the orientation `ori q`,
and `c` is the electric energy of the defining representation. There are the ground state `Ψ_0` and
the states `Ψ_1, …, Ψ_m` of one glueball with their energies `E`, an orthonormal basis `Φ_{x, q}` of
the span of these states, and the matrix `t` of `H` in this basis. The number `θ` bounds the
couplings, and `K` and `g` are the constants of the estimates. -/
structure IsLinkBasis.IsCovariantBand (dir : Q → Directions D) (ori : Q → Bool)
    (β : Directions D → ℂ) (a θ K g : ℝ) {m : ℕ}
    (Ψ : Fin (m + 1) → ConfigL2 ((Fin D → ZMod L) × Fin D) κ) (E : Fin (m + 1) → ℝ)
    (Φ : (Fin D → ZMod L) × Q → ConfigL2 ((Fin D → ZMod L) × Fin D) κ)
    (t : Matrix ((Fin D → ZMod L) × Q) ((Fin D → ZMod L) × Q) ℂ) (lam : (Fin D → ZMod L) → ℂ) :
    Prop where
  /-- The states `Ψ_k` are gauge invariant. -/
  mem_invariantLinks : ∀ k, Ψ k ∈ invariantLinks b (hypercubicTorus L D)
  /-- The states `Ψ_k` are orthonormal. -/
  orthonormal : Orthonormal ℂ Ψ
  /-- `H Ψ_k = E_k Ψ_k`. -/
  eigen : ∀ k x, ((∑ e, a * ev (x e) : ℝ) : ℂ) * Ψ k x + (∑ p : PlaquetteIndex L D,
    hb.magneticOperator (β p.2) (hypercubicSquares L D p).2.steps) (Ψ k) x = E k * Ψ k x
  /-- The energies of one glueball are `E_0 + 4 a c` up to the first order. -/
  energy : ∀ k, k ≠ 0 → |E k - E 0 - 4 * a * c| ≤ K * θ
  /-- The other gauge-invariant states have at least the energy
  `E_0 + (1 - K θ / a) a (4 c + g)`. -/
  gap : ∀ w ∈ invariantLinks b (hypercubicTorus L D),
    ∀ z : ConfigL2 ((Fin D → ZMod L) × Fin D) κ,
      (∀ x, z x = ((∑ e, a * ev (x e) : ℝ) : ℂ) * w x + (∑ p : PlaquetteIndex L D,
        hb.magneticOperator (β p.2) (hypercubicSquares L D p).2.steps) w x) →
      (∀ k, ⟪Ψ k, w⟫_ℂ = 0) →
        (E 0 + (1 - K * (θ / a)) * (a * (4 * c + g))) * ‖w‖ ^ 2 ≤ (⟪w, z⟫_ℂ).re
  /-- The states `Φ_i` are orthonormal. -/
  basis_orthonormal : Orthonormal ℂ Φ
  /-- The states `Φ_i` span the states of one glueball. -/
  span_eq : Submodule.span ℂ (Set.range Φ) =
    Submodule.span ℂ (Set.range fun k : Fin m ↦ Ψ k.succ)
  /-- `H Φ_j = Σ_i t_{ij} Φ_i`. -/
  basis_eigen : ∀ j x, ((∑ e, a * ev (x e) : ℝ) : ℂ) * Φ j x + (∑ p : PlaquetteIndex L D,
    hb.magneticOperator (β p.2) (hypercubicSquares L D p).2.steps) (Φ j) x = ∑ i, t i j * Φ i x
  /-- The matrix `t` is Hermitian. -/
  isHermitian : t.IsHermitian
  /-- The matrix `t` is `E_0 + 4 a c` up to the first order, and decays exponentially. -/
  norm_sub_le : ∀ i j, ‖t i j - if i = j then ((E 0 + 4 * a * c : ℝ) : ℂ) else 0‖ ≤
    K * θ * Real.exp (-((hypercubicNeighbours L D).dist i.1 j.1 / 4))
  /-- The factors `λ_v` are phases. -/
  norm_phase : ∀ v, ‖lam v‖ = 1
  /-- The translation by `v` multiplies the ground state by `λ_v`. -/
  shift_vacuum : ∀ v, relabelL2 (torusLinkShift v) (Ψ 0) = lam v • Ψ 0
  /-- The translation by `v` maps `Φ_{x, q}` to `λ_v Φ_{x + v, q}`. -/
  shift_basis : ∀ v x q, relabelL2 (torusLinkShift v) (Φ (x, q)) = lam v • Φ (x + v, q)
  /-- The matrix `t` is invariant under translations. -/
  shift_matrix : ∀ v x q y q', t (x + v, q) (y + v, q') = t (x, q) (y, q')
  /-- **The first order**: `t` has the matrix elements of the magnetic energy between the states
  `tr U_p 1`, up to the second order. -/
  first_order : ∀ i j, ‖t i j - (if i = j then ((E 0 + 4 * a * c : ℝ) : ℂ) else 0) -
      firstForm (∑ p : PlaquetteIndex L D,
        hb.magneticOperator (β p.2) (hypercubicSquares L D p).2.steps) (fun _ ↦ o)
          (hb.loopOperator (orientedSteps (i.1, dir i.2) (ori i.2)) (ketL2 fun _ ↦ o))
          (hb.loopOperator (orientedSteps (j.1, dir j.2) (ori j.2)) (ketL2 fun _ ↦ o))‖ ≤
    K * (θ ^ 2 / a) * Real.exp (-((hypercubicNeighbours L D).dist i.1 j.1 / 4))
  /-- **The second order in a covariant basis.** The change of basis adds a commutator
  with the first order matrix `A`. In particular its compression to any single eigenspace
  of `A` vanishes. The error of order three decays with the distance. -/
  second_order_commutator : ∀ A : Matrix ((Fin D → ZMod L) × Q) ((Fin D → ZMod L) × Q) ℂ,
    (∀ i j, A i j =
      firstForm (∑ p : PlaquetteIndex L D,
        hb.magneticOperator (β p.2) (hypercubicSquares L D p).2.steps) (fun _ ↦ o)
          (hb.loopOperator (orientedSteps (i.1, dir i.2) (ori i.2)) (ketL2 fun _ ↦ o))
          (hb.loopOperator (orientedSteps (j.1, dir j.2) (ori j.2)) (ketL2 fun _ ↦ o))) →
    ∃ V : Matrix ((Fin D → ZMod L) × Q) ((Fin D → ZMod L) × Q) ℂ,
    ∀ i j, ‖t i j - (if i = j then ((E 0 + 4 * a * c : ℝ) : ℂ) else 0) -
        secondForm (fun x ↦ ∑ e, a * ev (x e)) (a * (4 * c)) (∑ p : PlaquetteIndex L D,
          hb.magneticOperator (β p.2) (hypercubicSquares L D p).2.steps) (fun _ ↦ o)
            (hb.loopOperator (orientedSteps (i.1, dir i.2) (ori i.2)) (ketL2 fun _ ↦ o))
            (hb.loopOperator (orientedSteps (j.1, dir j.2) (ori j.2)) (ketL2 fun _ ↦ o)) -
        (A * V - V * A) i j‖ ≤
      K * (θ ^ 3 / a ^ 2) * Real.exp (-((hypercubicNeighbours L D).dist i.1 j.1 / 4))
  /-- **The symmetries**: if a symmetry of the Hamiltonian permutes the operators `tr U_p` by `π`,
  then it permutes the states `Φ_i` by `π`, up to its phase `z` on the ground state, and `t` is
  invariant under `π`. -/
  symmetry : ∀ (V : ConfigL2 ((Fin D → ZMod L) × Fin D) κ →L[ℂ]
        ConfigL2 ((Fin D → ZMod L) × Fin D) κ) (π : Equiv.Perm ((Fin D → ZMod L) × Q)),
    IsEnergySymmetry (fun x ↦ ∑ e, a * ev (x e)) (∑ p : PlaquetteIndex L D,
      hb.magneticOperator (β p.2) (hypercubicSquares L D p).2.steps)
      (invariantLinks b (hypercubicTorus L D)) V →
    (∀ i w, V (hb.loopOperator (orientedSteps (i.1, dir i.2) (ori i.2)) w) =
      hb.loopOperator (orientedSteps ((π i).1, dir (π i).2) (ori (π i).2)) (V w)) →
    ∃ z : ℂ, ‖z‖ = 1 ∧ V (Ψ 0) = z • Ψ 0 ∧ (∀ i, V (Φ i) = z • Φ (π i)) ∧
      ∀ i j, t (π i) (π j) = t i j
  /-- **The reality**: `t` is real, if there is an antiunitary operator `J` with `J² = 1` that
  preserves the gauge-invariant states and commutes with `H` and with the operators `tr U_p`. -/
  im_eq_zero_of_conj : ∀ J : ConfigL2 ((Fin D → ZMod L) × Fin D) κ →ₗ⋆[ℂ]
      ConfigL2 ((Fin D → ZMod L) × Fin D) κ,
    (∀ u w, ⟪J u, J w⟫_ℂ = ⟪w, u⟫_ℂ) → (∀ w, J (J w) = w) →
    (∀ w ∈ invariantLinks b (hypercubicTorus L D),
      J w ∈ invariantLinks b (hypercubicTorus L D)) →
    (∀ w z : ConfigL2 ((Fin D → ZMod L) × Fin D) κ,
      (∀ x, z x = ((∑ e, a * ev (x e) : ℝ) : ℂ) * w x + (∑ p : PlaquetteIndex L D,
        hb.magneticOperator (β p.2) (hypercubicSquares L D p).2.steps) w x) →
      ∀ x, J z x = ((∑ e, a * ev (x e) : ℝ) : ℂ) * J w x + (∑ p : PlaquetteIndex L D,
        hb.magneticOperator (β p.2) (hypercubicSquares L D p).2.steps) (J w) x) →
    (∀ (x : Fin D → ZMod L) q w,
      J (hb.loopOperator (orientedSteps (x, dir q) (ori q)) w) =
        hb.loopOperator (orientedSteps (x, dir q) (ori q)) (J w)) →
    ∀ i j, (t i j).im = 0
  /-- The projections of the created states `tr U_p Ψ_0` on the band are localized, with scalar
  products and matrix elements of `H - E_0 - 4 a c` that decay like `e^{-dist / 4}`. -/
  projections : HasLocalizedProjections (fun x ↦ ∑ e, a * ev (x e))
    (∑ p : PlaquetteIndex L D, hb.magneticOperator (β p.2) (hypercubicSquares L D p).2.steps)
    (fun i j : (Fin D → ZMod L) × Q ↦ ((hypercubicNeighbours L D).dist i.1 j.1 : ℝ)) (1 / 4)
    (Submodule.span ℂ (Set.range Φ))
    (fun i ↦ hb.loopOperator (orientedSteps (i.1, dir i.2) (ori i.2)) (Ψ 0))
    ((E 0 + 4 * a * c : ℝ) : ℂ) (K * (θ / a)) (K * θ)

variable {hb}

omit [μ.IsMulLeftInvariant] in
open Classical in
/-- If the magnetic energy has zero matrix elements within the electric band and
zero expectation in the electric vacuum, the commutator term vanishes. -/
theorem IsLinkBasis.IsCovariantBand.second_order {dir : Q → Directions D} {ori : Q → Bool}
    {β : Directions D → ℂ} {a θ K g : ℝ} {m : ℕ}
    {Ψ : Fin (m + 1) → ConfigL2 ((Fin D → ZMod L) × Fin D) κ} {E : Fin (m + 1) → ℝ}
    {Φ : (Fin D → ZMod L) × Q → ConfigL2 ((Fin D → ZMod L) × Fin D) κ}
    {t : Matrix ((Fin D → ZMod L) × Q) ((Fin D → ZMod L) × Q) ℂ} {lam : (Fin D → ZMod L) → ℂ}
    (h : hb.IsCovariantBand dir ori β a θ K g Ψ E Φ t lam) :
    (∀ i j : (Fin D → ZMod L) × Q,
      ⟪hb.loopOperator (orientedSteps (i.1, dir i.2) (ori i.2)) (ketL2 fun _ ↦ o),
        (∑ p : PlaquetteIndex L D, hb.magneticOperator (β p.2) (hypercubicSquares L D p).2.steps)
          (hb.loopOperator (orientedSteps (j.1, dir j.2) (ori j.2)) (ketL2 fun _ ↦ o))⟫_ℂ = 0) →
    ⟪(ketL2 fun _ ↦ o : ConfigL2 ((Fin D → ZMod L) × Fin D) κ),
      (∑ p : PlaquetteIndex L D, hb.magneticOperator (β p.2) (hypercubicSquares L D p).2.steps)
        (ketL2 fun _ ↦ o)⟫_ℂ = 0 →
    ∀ i j, ‖t i j - (if i = j then ((E 0 + 4 * a * c : ℝ) : ℂ) else 0) -
        secondForm (fun x ↦ ∑ e, a * ev (x e)) (a * (4 * c)) (∑ p : PlaquetteIndex L D,
          hb.magneticOperator (β p.2) (hypercubicSquares L D p).2.steps) (fun _ ↦ o)
            (hb.loopOperator (orientedSteps (i.1, dir i.2) (ori i.2)) (ketL2 fun _ ↦ o))
            (hb.loopOperator (orientedSteps (j.1, dir j.2) (ori j.2)) (ketL2 fun _ ↦ o))‖ ≤
      K * (θ ^ 3 / a ^ 2) * Real.exp (-((hypercubicNeighbours L D).dist i.1 j.1 / 4)) := by
  intro hf hz
  obtain ⟨V, hV⟩ := h.second_order_commutator 0 (fun i j ↦ by
    simp only [Matrix.zero_apply, firstForm, hf, hz, zero_mul, sub_zero])
  simpa only [zero_mul, mul_zero, sub_zero, Matrix.zero_apply] using hV

end Band

open Classical in
/-- **A basis of the band of glueballs that is covariant under translations.** The setting is that
of `LGT.YangMills.exists_glueball_basis`. Let the defining representation have the least energy `c`.
Let `q ∈ Q` label the plaquettes at a point with an orientation, as many as there are pairs of
directions and members of `{A, A'}`, and let the states `tr U_p 1` have norm one, and be orthogonal
for different orientations of one plaquette. There are `x₀, K > 0` that depend on the group and on
the dimension `D` only, such that for `L ≥ 5` and `0 < θ ≤ x₀ a`, `|β_{μν}| ≤ θ`, the band of one
glueball has the properties listed in `LGT.YangMills.IsLinkBasis.IsCovariantBand`. -/
theorem exists_covariant_glueball_basis [Nonempty n] (hc : 0 < c) (hR : IsIrrepBasis R b)
    (hb : IsLinkBasis μ hD hU T b (fun x ↦ C x.1) o c) (hℓ : IsIrrepLabel b C ℓ o.1 c M)
    (hO : IsTrivialIrrep R o.1) (hfin : ∀ r, {k : Σ J, d J × d J | C k.1 ≤ r}.Finite)
    {A A' : ι} (hA : IsConjugate R A A') {g : ℝ} (hg0 : 0 < g) (hg : g ≤ c)
    (hgap : ∀ J, C J < c + g → J = o.1 ∨ J = A ∨ J = A') (hCA : C A = c) (hCA' : C A' = c)
    (hCT : ∑ e, (T e).val * (T e).val = (c : ℂ) • 1) (D : ℕ)
    {Q : Type*} [Fintype Q] {dir : Q → Directions D} {ori : Q → Bool}
    (hQ : Fintype.card Q = Fintype.card (Directions D) * ({A, A'} : Finset ι).card)
    (hn : ∀ (L : ℕ) [NeZero L], 5 ≤ L → ∀ (x : Fin D → ZMod L) q,
      ‖hb.loopOperator (orientedSteps (x, dir q) (ori q)) (ketL2 fun _ ↦ o)‖ = 1)
    (horth : ∀ (L : ℕ) [NeZero L], 5 ≤ L → ∀ (x : Fin D → ZMod L) q q', q ≠ q' →
      dir q = dir q' → ⟪hb.loopOperator (orientedSteps (x, dir q) (ori q)) (ketL2 fun _ ↦ o),
        hb.loopOperator (orientedSteps (x, dir q') (ori q')) (ketL2 fun _ ↦ o)⟫_ℂ = 0) :
    ∃ x₀ K : ℝ, 0 < x₀ ∧ 0 < K ∧ ∀ {L : ℕ} [NeZero L] {β : Directions D → ℂ} {a θ : ℝ}
      {m : ℕ}, 5 ≤ L → 0 < a → 0 < θ → θ ≤ x₀ * a → (∀ q, ‖β q‖ ≤ θ) →
      m = Fintype.card ((Fin D → ZMod L) × Q) →
      ∃ (Ψ : Fin (m + 1) → ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J))
        (E : Fin (m + 1) → ℝ)
        (Φ : (Fin D → ZMod L) × Q → ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J))
        (t : Matrix ((Fin D → ZMod L) × Q) ((Fin D → ZMod L) × Q) ℂ)
        (lam : (Fin D → ZMod L) → ℂ), hb.IsCovariantBand dir ori β a θ K g Ψ E Φ t lam := by
  obtain ⟨x₁, K₁, hx₁, hK₁, H⟩ :=
    exists_glueball_frame hc hR hb hℓ hO hfin hA hg0 hg hgap hCA hCA' D
  obtain ⟨K₂, hK₂, H₂⟩ :=
    exists_secondForm_sub_bound hc hR hb hℓ hO hfin hA hg0 hg hgap hCA hCA' D
  -- the sum of the exponentials
  set N : ℝ := plaquetteSum D (Fintype.card Q) with hN
  have hN1 : 1 ≤ N := one_le_plaquetteSum _ _
  set K₃ : ℝ := K₁ + 288 * (N * K₁) ^ 3 + 24 * (N * (K₁ + K₂)) * (N * K₁) with hK₃
  set K : ℝ := 2 * (N * K₁) + K₂ + K₃ + 4 * c * K₁ + 28 * (N * K₁ * (N * K₁)) with hK
  have hcK : 0 < 4 * c * K₁ := by positivity
  have hrot : 0 ≤ 28 * (N * K₁ * (N * K₁)) := by positivity
  have hK₁₃ : K₁ ≤ K₃ := by
    rw [hK₃]
    exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))
  have hKK : K₁ ≤ K := hK₁₃.trans (by linarith [show 0 ≤ 2 * (N * K₁) by positivity])
  refine ⟨min (min x₁ 1) (min (1 / (80 * N * K₁)) (g / (2 * K₁ * (8 * c + g)))), K, by positivity,
    by positivity, ?_⟩
  intro L _ β a θ m hL ha hθ hθx hβ hm
  have hm' : m = Fintype.card (PlaquetteIndex L D) * ({A, A'} : Finset ι).card := by
    rw [hm, Fintype.card_prod, Fintype.card_prod, hQ, mul_assoc]
  have : Fact (1 < L) := ⟨by omega⟩
  have hθ₁ : θ ≤ x₁ * a := hθx.trans (mul_le_mul_of_nonneg_right
    ((min_le_left _ _).trans (min_le_left _ _)) ha.le)
  have hθa1 : θ ≤ a := (hθx.trans (mul_le_mul_of_nonneg_right
    ((min_le_left _ _).trans (min_le_right _ _)) ha.le)).trans_eq (one_mul a)
  have hθa : 0 < θ / a := by positivity
  have hθa' : θ / a ≤ min (1 / (80 * N * K₁)) (g / (2 * K₁ * (8 * c + g))) :=
    ((div_le_iff₀ ha).2 hθx).trans (min_le_right _ _)
  have hsm₁ : N * (K₁ * (θ / a)) ≤ 1 / 80 := by
    have h1 := (le_div_iff₀ (by positivity)).1 (hθa'.trans (min_le_left _ _))
    linarith
  have hsm₂ : K₁ * (θ / a) * (8 * c + g) ≤ g / 2 := by
    have h1 := (le_div_iff₀ (by positivity)).1 (hθa'.trans (min_le_right _ _))
    linarith
  obtain ⟨hwF, hw, hQw, hwx, hwc⟩ := plaquetteState_basis (L := L) (D := D)
    (dir := dir) (ori := ori) hL hc hR hb hO
    hA hg0 hg hgap hCA hCA' hCT ha hQ (hn L hL) (horth L hL)
  obtain ⟨Ψ, E, Φ, t, hΨF, hΨ, hΨE, hEk, hγ, -, hΦ, hspan, hHΦ, ht, htε, ht2, ζ, hζ, hζ', hcr⟩ :=
    H (β := fun p ↦ β p.2) hL ha hθ hθ₁ (fun p ↦ hβ p.2) hm' (pl := fun i ↦ (i.1, dir i.2))
      hm.symm hwF hw hQw hwx hwc
  set F := invariantLinks b (hypercubicTorus L D) with hF
  set B := ∑ p : PlaquetteIndex L D,
    hb.magneticOperator (β p.2) (hypercubicSquares L D p).2.steps with hB
  set Sh : (Fin D → ZMod L) → ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J) →L[ℂ]
    ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J) := fun v ↦ relabelL2 (torusLinkShift v)
    with hSh
  -- the energies
  have hKs : K₁ * (θ / a) ≤ 1 / 80 := (le_mul_of_one_le_left (by positivity) hN1).trans hsm₁
  have hE0 : ∀ k, k ≠ 0 → E k ≠ E 0 := fun k hk ↦
    (energy_order ha hc hg0 hsm₂ (hEk k hk)).1
  have hEγ : ∀ k, E k < E 0 + (1 - K₁ * (θ / a)) * (a * (4 * c + g)) :=
    energy_lt ha hc hg0 (by linarith) hsm₂ hEk
  have hTs : IsSelfAdjoint B := isSelfAdjoint_sum _ fun p _ ↦ hb.isSelfAdjoint_magneticOperator _ _
  have hShS : ∀ v, IsEnergySymmetry (fun x ↦ ∑ e, a * C (x e).1) B F (Sh v) := fun v ↦
    ⟨inner_relabelL2 _, fun w hw ↦ relabelL2_torusLinkShift_mem hb v hw,
      fun w z hz ↦ hb.relabelL2_energy (β := β) (a := a) v w z hz⟩
  choose lam hlam1 hShΨ hShW using fun v ↦
    (hShS v).exists_phase hTs hΨF hΨ hΨE hγ hE0 hEγ
  -- the created states
  let gs : (Fin D → ZMod L) × Q → ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J) :=
    fun i ↦ hb.loopOperator (orientedSteps (i.1, dir i.2) (ori i.2)) (Ψ 0)
  have hSgs : ∀ v x q, Sh v (gs (x, q)) = lam v • gs (x + v, q) := fun v x q ↦
    hb.relabelL2_loopOperator_shift v (x, dir q) (ori q) (hShΨ v)
  have hgs : ∀ i j, ‖⟪Φ j, gs i⟫_ℂ - if j = i then ζ else 0‖ ≤ K₁ * (θ / a) *
      Real.exp (-(1 / 2 * ((hypercubicNeighbours L D).dist j.1 i.1 : ℝ))) := fun i j ↦
    hb.norm_inner_created_sub_le hw (fun p z hz ↦ hcr p z hz j) i
  obtain ⟨Φ', t', h1, h2, h3, h4, h5, h6, h7, h7', h8', hsym, hreal⟩ :=
    exists_covariant_plaquette_basis
    (d := fun x : (Fin D → ZMod L) × Fin D → Σ J, d J × d J ↦ ∑ e, a * C (x e).1) (B := B)
    (e := ((E 0 + 4 * a * c : ℝ) : ℂ)) (K₁ := K₁) (K₂ := K₂) (θ := θ) (a := a) (Sh := Sh)
    (lam := lam) (gs := gs) (ζ := ζ) hΦ ht hHΦ (fun i j ↦ by convert htε i j)
    (fun v a b ↦ inner_relabelL2 _ _ _)
    (fun v a ha ↦ by
      rw [hspan] at ha ⊢
      exact (hShW v).mem a ha) (fun v ↦ (hShS v).energy) hlam1 hSgs hζ
    (fun i j ↦ by convert hgs i j) hsm₁ ha hθ hθa1 hK₁ hK₂
  have h8 : 0 < a * (4 * c + g) := by positivity
  have h9 : 2 * (N * (K₁ * θ)) ≤ K * θ := by
    rw [hK]
    linarith [show 0 ≤ K₃ * θ by positivity, show 0 ≤ K₂ * θ by positivity,
      show 0 ≤ 4 * c * K₁ * θ by positivity, show 0 ≤ 28 * (N * K₁ * (N * K₁)) * θ by positivity]
  have h10 : K₃ ≤ K := by linarith [show 0 ≤ 2 * (N * K₁) by positivity,
    show 0 ≤ 28 * (N * K₁ * (N * K₁)) by positivity]
  have h13 : K₁ + K₂ + 28 * (N * K₁ * (N * K₁)) ≤ K := by
    linarith [show 0 ≤ N * K₁ by positivity]
  have hH₂ := fun i j ↦ H₂ (β := fun p ↦ β p.2) hL ha hθ (fun p ↦ hβ p.2) hm'
    (pl := fun i ↦ (i.1, dir i.2)) hm.symm hwF hw hQw hwx hwc i j
  refine ⟨Ψ, E, Φ', t', lam, hΨF, hΨ, hΨE, fun k hk ↦ (hEk k hk).trans ?_,
    fun w hw z hz hwΨ ↦ (mul_le_mul_of_nonneg_right (by gcongr) (sq_nonneg _)).trans
      (hγ w hw z hz hwΨ), h1, h2.trans hspan, h4, h3, fun i j ↦ ?_, hlam1, hShΨ, h6, h7,
    fun i j ↦ ?_, fun A₀ hA₀ ↦ ?_, fun V π hV hVW ↦ ?_, fun J hJ hJJ hJF hJH hJW ↦ ?_, ?_⟩
  · have h11 : K₁ * (θ / a) * (4 * a * c) = 4 * c * K₁ * θ := by field_simp
    rw [h11]
    exact mul_le_mul_of_nonneg_right (by linarith [show 0 ≤ 2 * (N * K₁) + K₂ + K₃ by positivity])
      hθ.le
  · have h11 := (h5 i j).trans (mul_le_mul_of_nonneg_right h9 (Real.exp_pos _).le)
    convert h11
  · -- the first order
    set w : (Fin D → ZMod L) × Q → ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J) :=
      fun i ↦ hb.loopOperator (orientedSteps (i.1, dir i.2) (ori i.2)) (ketL2 fun _ ↦ o) with hw'
    have h11 := h7' i j
    have h12 : ‖t i j - (if i = j then ((E 0 + 4 * a * c : ℝ) : ℂ) else 0) -
        secondForm (fun x ↦ ∑ e, a * C (x e).1) (a * (4 * c)) B (fun _ ↦ o) (w i) (w j)‖ ≤
        K₁ * (θ ^ 3 / a ^ 2) *
          Real.exp (-(((hypercubicNeighbours L D).dist i.1 j.1 : ℝ) / 2)) := by
      convert ht2 i j
    exact (first_order_transfer ha hθ hθa1 hK₁ hK₂ (Nat.cast_nonneg _) h11 h12 (hH₂ i j)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h13 (by positivity))
        (Real.exp_pos _).le)
  · obtain ⟨V, hV⟩ := h8'
    refine ⟨V, fun i j ↦ ?_⟩
    have h11 := (hV _ A₀ (fun i j ↦ by convert ht2 i j)
      (fun i j ↦ by rw [hA₀]; exact hH₂ i j) i j).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h10 (by positivity))
        (Real.exp_pos _).le)
    convert h11
  · obtain ⟨z, hz, hV0, hVΨ⟩ := hV.exists_phase hTs hΨF hΨ hΨE hγ hE0 hEγ
    refine ⟨z, hz, hV0, hsym V π z (by rwa [hspan]) hz fun i ↦ ?_⟩
    change V (hb.loopOperator _ (Ψ 0)) = z • hb.loopOperator _ (Ψ 0)
    rw [hVW, hV0, map_smul]
  · obtain ⟨z, hz, hJ0, hJΨ⟩ : ∃ z : ℂ, ‖z‖ = 1 ∧ J (Ψ 0) = z • Ψ 0 ∧
        ∀ w ∈ Submodule.span ℂ (Set.range fun i : Fin m ↦ Ψ i.succ),
          J w ∈ Submodule.span ℂ (Set.range fun i : Fin m ↦ Ψ i.succ) := by
      rw [← hB] at hJH
      clear_value Sh B
      exact exists_phase_conj_of_gap (d := fun x : (Fin D → ZMod L) × Fin D → Σ J, d J × d J ↦
        ∑ e, a * C (x e).1) hTs hΨF hΨ hΨE hγ hE0 hEγ hJ hJF hJH
    refine hreal J z hJ hJJ (fun w hw ↦ ?_) hJH hz fun i ↦ ?_
    · rw [hspan] at hw ⊢
      exact hJΨ w hw
    · change J (hb.loopOperator _ (Ψ 0)) = z • hb.loopOperator _ (Ψ 0)
      rw [hJW, hJ0, map_smul]
  · rw [h2]
    have h11 := hasLocalizedProjections_plaquettes (Q := Q)
      (d := fun x : (Fin D → ZMod L) × Fin D → Σ J, d J × d J ↦ ∑ e, a * C (x e).1) (T := B)
      (ε := ((E 0 + 4 * a * c : ℝ) : ℂ)) hΦ hHΦ (fun i j ↦ by convert htε i j) hζ hζ'
      (fun i j ↦ by convert hgs i j) hsm₁ hK₁ ha hθ
    have h12 : 3 * K₁ ≤ K := by
      linarith [le_mul_of_one_le_left hK₁.le hN1]
    rw [show (1 / 4 : ℝ) = 1 / 2 / 2 by norm_num]
    convert h11.mono (mul_le_mul_of_nonneg_right h12 hθa.le)
      (mul_le_mul_of_nonneg_right h12 hθ.le)

end YangMills

end LGT

end
