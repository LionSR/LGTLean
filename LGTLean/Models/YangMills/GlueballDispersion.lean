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
a translation by `v` maps `Φ_{p, s}` to `λ_v Φ_{p + v, s}`, where `λ_v` is the eigenvalue of the
ground state, `|λ_v| = 1`. The hopping matrix is invariant, `t_{i + v, j + v} = t_{ij}`, and decays
exponentially, uniformly in the volume (`LGT.YangMills.exists_covariant_glueball_basis`).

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

/-- The bound of the sums of `e^{-dist / 4}` over the plaquettes and the orientations. -/
def plaquetteSum (D s : ℕ) : ℝ :=
  Fintype.card {μν : Fin D × Fin D // μν.1 < μν.2} * s * distanceSum D (1 / 4) + 1

theorem one_le_plaquetteSum (D s : ℕ) : 1 ≤ plaquetteSum D s := by
  have hds : 0 ≤ distanceSum D (1 / 4) := tsum_nonneg fun r ↦ by positivity
  rw [plaquetteSum]
  exact le_add_of_nonneg_left (by positivity)

theorem sum_exp_dist_plaquette_le {L D : ℕ} [NeZero L] [Fact (1 < L)] {S : Type*} [Fintype S]
    (x : Fin D → ZMod L) : ∑ j : PlaquetteIndex L D × S,
      Real.exp (-(1 / 2 / 2 * ((hypercubicNeighbours L D).dist x j.1.1 : ℝ))) ≤
        plaquetteSum D (Fintype.card S) := by
  have h1 : ∑ j : PlaquetteIndex L D × S,
      Real.exp (-(1 / 2 / 2 * ((hypercubicNeighbours L D).dist x j.1.1 : ℝ))) =
      Fintype.card {μν : Fin D × Fin D // μν.1 < μν.2} * Fintype.card S *
        ∑ y, Real.exp (-(1 / 4 * ((hypercubicNeighbours L D).dist x y : ℝ))) := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    norm_num
    ring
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

/-- The matrix elements between a state `φ` and the states that the Wilson loops create from the
ground state, from those of the magnetic energies. -/
private theorem IsLinkBasis.norm_inner_created_sub_le {κ : Type*} {b : Module.Basis κ ℂ (Space D₀)}
    {ev : κ → ℝ} {o : κ} {c : ℝ} (hb : IsLinkBasis μ hD hU T b ev o c) {L D : ℕ} [NeZero L]
    {S : Type*} [DecidableEq S] {r : S → Bool} (hw : Orthonormal ℂ fun i : PlaquetteIndex L D × S ↦
      hb.loopOperator (orientedSteps i.1 (r i.2)) (ketL2 fun _ ↦ o))
    {φ Ω : ConfigL2 ((Fin D → ZMod L) × Fin D) κ} {ζ : ℂ} {η : ℝ} {j : PlaquetteIndex L D × S}
    (hcr : ∀ (p : PlaquetteIndex L D) (z : ℂ), ‖z‖ ≤ 1 →
      ‖⟪φ, hb.magneticOperator z (hypercubicSquares L D p).2.steps Ω⟫_ℂ -
          ζ * ⟪hb.loopOperator (orientedSteps j.1 (r j.2)) (ketL2 fun _ ↦ o),
            hb.magneticOperator z (hypercubicSquares L D p).2.steps (ketL2 fun _ ↦ o)⟫_ℂ‖ ≤
        η * Real.exp (-((hypercubicNeighbours L D).dist p.1 j.1.1 / 2)))
    (i : PlaquetteIndex L D × S) :
    ‖⟪φ, hb.loopOperator (orientedSteps i.1 (r i.2)) Ω⟫_ℂ - if j = i then ζ else 0‖ ≤
      η * Real.exp (-(1 / 2 * ((hypercubicNeighbours L D).dist j.1.1 i.1.1 : ℝ))) := by
  have h4 : (if j = i then ζ else 0) = ζ * ⟪hb.loopOperator (orientedSteps j.1 (r j.2))
      (ketL2 fun _ ↦ o), hb.loopOperator (orientedSteps i.1 (r i.2)) (ketL2 fun _ ↦ o)⟫_ℂ := by
    have h5 := orthonormal_iff_ite.1 hw j i
    rcases eq_or_ne j i with h | h
    · rw [ite_eq_left h] at h5 ⊢
      rw [h5, mul_one]
    · rw [ite_eq_right h] at h5 ⊢
      rw [h5, mul_zero]
  rw [h4]
  refine (hb.norm_inner_loopOperator_sub_le i.1 (r i.2) (hcr i.1 1 (by rw [norm_one]))
    (hcr i.1 Complex.I (by rw [Complex.norm_I]))).trans (le_of_eq ?_)
  rw [SimpleGraph.dist_comm, div_eq_inv_mul ((hypercubicNeighbours L D).dist j.1.1 i.1.1 : ℝ) 2,
    one_div]

/-- The second order of a matrix does not change in a new basis that is close to the old one, up to
the third order. -/
private theorem second_order_transfer {I : Type*} {a θ K K₁ K₂ N : ℝ} (ha : 0 < a) (hθ : 0 < θ)
    (hθa : θ ≤ a) (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (hN : 1 ≤ N) {ζ : ℂ} (hζ : 1 / 2 ≤ ‖ζ‖)
    {ρ : I → I → ℝ} (hρ : ∀ i j, 0 ≤ ρ i j) {t t' e z : I → I → ℂ}
    (h₁ : ∀ i j, ‖t i j - e i j - z i j‖ ≤ K₁ * (θ ^ 3 / a ^ 2) * Real.exp (-(ρ i j / 2)))
    (h₂ : ∀ i j, ‖z i j‖ ≤ K₂ * (θ ^ 2 / a) * Real.exp (-(ρ i j / 2)))
    (h₃ : ∀ K' : ℝ, 0 ≤ K' → (∀ i j, ‖t i j - e i j‖ ≤ K' * Real.exp (-(ρ i j / 2))) →
      ∀ i j, ‖t' i j - t i j‖ ≤
        14 * (N * (K₁ * (θ / a) / ‖ζ‖) * (N * K')) * Real.exp (-(1 / 2 / 2 * ρ i j)))
    (hK : K₁ + 28 * (N * K₁ * (N * (K₁ + K₂))) ≤ K) (i j : I) :
    ‖t' i j - e i j - z i j‖ ≤ K * (θ ^ 3 / a ^ 2) * Real.exp (-(ρ i j / 4)) := by
  have h0 : 0 ≤ θ ^ 3 / a ^ 2 := by positivity
  have h4 : θ ^ 3 / a ^ 2 ≤ θ ^ 2 / a := by
    have h5 : θ ^ 3 / a ^ 2 = θ ^ 2 / a * (θ / a) := by field_simp
    rw [h5]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one ha).2 hθa)
  have h5 : ∀ i j, ‖t i j - e i j‖ ≤ (K₁ + K₂) * (θ ^ 2 / a) * Real.exp (-(ρ i j / 2)) :=
    fun i j ↦ by
      have h6 : t i j - e i j = (t i j - e i j - z i j) + z i j := by ring
      rw [h6]
      refine (norm_add_le _ _).trans ((add_le_add (h₁ i j) (h₂ i j)).trans ?_)
      have h7 : K₁ * (θ ^ 3 / a ^ 2) * Real.exp (-(ρ i j / 2)) ≤
          K₁ * (θ ^ 2 / a) * Real.exp (-(ρ i j / 2)) := by gcongr
      linarith
  have h6 := h₃ _ (by positivity) h5 i j
  have h7 : 1 / 2 / 2 * ρ i j = ρ i j / 4 := by ring
  rw [h7] at h6
  have h8 : 14 * (N * (K₁ * (θ / a) / ‖ζ‖) * (N * ((K₁ + K₂) * (θ ^ 2 / a)))) ≤
      28 * (N * K₁ * (N * (K₁ + K₂))) * (θ ^ 3 / a ^ 2) := by
    have h9 : K₁ * (θ / a) / ‖ζ‖ ≤ 2 * (K₁ * (θ / a)) := by
      rw [div_le_iff₀ (by linarith)]
      have : 0 ≤ K₁ * (θ / a) := by positivity
      nlinarith
    calc _ ≤ 14 * (N * (2 * (K₁ * (θ / a))) * (N * ((K₁ + K₂) * (θ ^ 2 / a)))) := by gcongr
      _ = _ := by field_simp; ring
  have h9 : Real.exp (-(ρ i j / 2)) ≤ Real.exp (-(ρ i j / 4)) :=
    Real.exp_le_exp.2 (by linarith [hρ i j])
  have h10 : t' i j - e i j - z i j = (t' i j - t i j) + (t i j - e i j - z i j) := by ring
  rw [h10]
  calc _ ≤ 28 * (N * K₁ * (N * (K₁ + K₂))) * (θ ^ 3 / a ^ 2) * Real.exp (-(ρ i j / 4)) +
        K₁ * (θ ^ 3 / a ^ 2) * Real.exp (-(ρ i j / 4)) := by
        refine (norm_add_le _ _).trans (add_le_add (h6.trans
          (mul_le_mul_of_nonneg_right h8 (Real.exp_pos _).le)) ((h₁ i j).trans ?_))
        gcongr
    _ = (K₁ + 28 * (N * K₁ * (N * (K₁ + K₂)))) * (θ ^ 3 / a ^ 2) *
        Real.exp (-(ρ i j / 4)) := by ring
    _ ≤ _ := by gcongr

open Classical in
/-- `LGT.exists_covariant_band_basis` for states that are labelled by the plaquettes and an index
`s`, with the distance of the base points, and with the second order of the matrix. -/
private theorem exists_covariant_plaquette_basis {X : Type*} {d : X → ℝ}
    {B : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} {L D : ℕ} [NeZero L] [Fact (1 < L)] {S : Type*} [Fintype S]
    {Φ gs : PlaquetteIndex L D × S → ℓ²(X, ℂ)}
    {t : Matrix (PlaquetteIndex L D × S) (PlaquetteIndex L D × S) ℂ} {e ζ : ℂ} {K₁ K₂ a θ : ℝ}
    {Sh : (Fin D → ZMod L) → ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} {lam : (Fin D → ZMod L) → ℂ}
    (hΦ : Orthonormal ℂ Φ) (ht : t.IsHermitian)
    (hHΦ : ∀ j x, (d x : ℂ) * Φ j x + B (Φ j) x = ∑ i, t i j * Φ i x)
    (htε : ∀ i j, ‖t i j - if i = j then e else 0‖ ≤
      K₁ * θ * Real.exp (-((hypercubicNeighbours L D).dist i.1.1 j.1.1 / 2)))
    (hS : ∀ v a b, ⟪Sh v a, Sh v b⟫_ℂ = ⟪a, b⟫_ℂ)
    (hSW : ∀ v, ∀ a ∈ Submodule.span ℂ (Set.range Φ),
      Sh v a ∈ Submodule.span ℂ (Set.range Φ))
    (hSH : ∀ v (a z : ℓ²(X, ℂ)), (∀ x, z x = d x * a x + B a x) →
      ∀ x, Sh v z x = d x * Sh v a x + B (Sh v a) x)
    (hlam : ∀ v, ‖lam v‖ = 1)
    (hSg : ∀ v p s, Sh v (gs (p, s)) = lam v • gs (plaquetteShift v p, s)) (hζ : 1 / 2 ≤ ‖ζ‖)
    (hgs : ∀ i j, ‖⟪Φ j, gs i⟫_ℂ - if j = i then ζ else 0‖ ≤ K₁ * (θ / a) *
      Real.exp (-(1 / 2 * ((hypercubicNeighbours L D).dist j.1.1 i.1.1 : ℝ))))
    (hsm : plaquetteSum D (Fintype.card S) * (K₁ * (θ / a)) ≤ 1 / 80) (ha : 0 < a) (hθ : 0 < θ)
    (hθa : θ ≤ a) (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) :
    ∃ (Φ' : PlaquetteIndex L D × S → ℓ²(X, ℂ))
      (t' : Matrix (PlaquetteIndex L D × S) (PlaquetteIndex L D × S) ℂ), Orthonormal ℂ Φ' ∧
      Submodule.span ℂ (Set.range Φ') = Submodule.span ℂ (Set.range Φ) ∧ t'.IsHermitian ∧
      (∀ j x, (d x : ℂ) * Φ' j x + B (Φ' j) x = ∑ i, t' i j * Φ' i x) ∧
      (∀ i j, ‖t' i j - if i = j then e else 0‖ ≤
        2 * (plaquetteSum D (Fintype.card S) * (K₁ * θ)) *
          Real.exp (-((hypercubicNeighbours L D).dist i.1.1 j.1.1 / 4))) ∧
      (∀ v p s, Sh v (Φ' (p, s)) = lam v • Φ' (plaquetteShift v p, s)) ∧
      (∀ v p s q s', t' (plaquetteShift v p, s) (plaquetteShift v q, s') = t' (p, s) (q, s')) ∧
      (∀ z : PlaquetteIndex L D × S → PlaquetteIndex L D × S → ℂ,
        (∀ i j, ‖t i j - (if i = j then e else 0) - z i j‖ ≤ K₁ * (θ ^ 3 / a ^ 2) *
          Real.exp (-((hypercubicNeighbours L D).dist i.1.1 j.1.1 / 2))) →
        (∀ i j, ‖z i j‖ ≤ K₂ * (θ ^ 2 / a) *
          Real.exp (-((hypercubicNeighbours L D).dist i.1.1 j.1.1 / 2))) →
        ∀ i j, ‖t' i j - (if i = j then e else 0) - z i j‖ ≤
          (K₁ + 28 * (plaquetteSum D (Fintype.card S) * K₁ *
            (plaquetteSum D (Fintype.card S) * (K₁ + K₂)))) * (θ ^ 3 / a ^ 2) *
              Real.exp (-((hypercubicNeighbours L D).dist i.1.1 j.1.1 / 4))) ∧
      (∀ (V : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) (π : Equiv.Perm (PlaquetteIndex L D × S)) (z : ℂ),
        IsEnergySymmetry d B (Submodule.span ℂ (Set.range Φ)) V → ‖z‖ = 1 →
          (∀ i, V (gs i) = z • gs (π i)) → ∀ i j, t' (π i) (π j) = t' i j) ∧
      ∀ (C : ℓ²(X, ℂ) →ₗ⋆[ℂ] ℓ²(X, ℂ)) (z : ℂ), (∀ a b, ⟪C a, C b⟫_ℂ = ⟪b, a⟫_ℂ) →
        (∀ a, C (C a) = a) →
        (∀ a ∈ Submodule.span ℂ (Set.range Φ), C a ∈ Submodule.span ℂ (Set.range Φ)) →
        (∀ a y : ℓ²(X, ℂ), (∀ x, y x = d x * a x + B a x) →
          ∀ x, C y x = d x * C a x + B (C a) x) →
        ‖z‖ = 1 → (∀ i, C (gs i) = z • gs i) → ∀ i j, (t' i j).im = 0 := by
  set N : ℝ := plaquetteSum D (Fintype.card S) with hN
  have hN1 : 1 ≤ N := one_le_plaquetteSum _ _
  set ρ : PlaquetteIndex L D × S → PlaquetteIndex L D × S → ℝ := fun i j ↦
    ((hypercubicNeighbours L D).dist i.1.1 j.1.1 : ℝ) with hρ
  have hhalf : ∀ y : ℝ, y / 2 = 1 / 2 * y := fun y ↦ by ring
  have hζ0 : ζ ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le (by norm_num) hζ)
  obtain ⟨Φ', t', h1, h2, h3, h4, h5, h6, h7, h8, hsym, hreal⟩ := exists_covariant_band_basis
    (d := d) (T := B) (ρ := ρ) (κ := 1 / 2) (N := N) (ε := e) (K := K₁ * θ) (S := Sh)
    (π := fun v ↦ Equiv.prodCongr (plaquetteShift v) (Equiv.refl _)) (lam := lam) (g := gs)
    (η := K₁ * (θ / a))
    (fun i ↦ by simp only [hρ, SimpleGraph.dist_self, Nat.cast_zero])
    (fun i j ↦ Nat.cast_nonneg _)
    (fun i j ↦ by simp only [hρ, SimpleGraph.dist_comm])
    (fun i j k ↦ by
      have h1 := (reachable_hypercubicNeighbours i.1.1 j.1.1).dist_triangle_left k.1.1
      simp only [hρ]
      exact_mod_cast h1)
    (by norm_num) (by positivity) (fun i ↦ sum_exp_dist_plaquette_le (S := S) i.1.1) hΦ ht hHΦ
    (by positivity) (fun i j ↦ by
      have h1 := htε i j
      rwa [hhalf] at h1) hS hSW hSH hlam (fun v i ↦ hSg v i.1 i.2) hζ0 (by positivity) hgs
    (by linarith)
  refine ⟨Φ', t', h1, h2, h3, h4, fun i j ↦ ?_, fun v p s ↦ h6 v (p, s),
    fun v p s q s' ↦ h7 v (p, s) (q, s'), fun z hz hz' i j ↦
      second_order_transfer ha hθ hθa hK₁ hK₂ hN1 hζ (ρ := ρ) (fun i j ↦ Nat.cast_nonneg _)
        (e := fun i j ↦ if i = j then e else 0) hz hz' (fun K' hK' h i j ↦
          h8 K' hK' (fun i j ↦ by
            have h9 := h i j
            rwa [hhalf] at h9) i j) le_rfl i j, hsym, hreal⟩
  have h9 := h5 i j
  have h10 : 1 / 2 / 2 * ρ i j = ρ i j / 4 := by ring
  rwa [h10] at h9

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
    {T : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} {L D : ℕ} [NeZero L] [Fact (1 < L)] {S : Type*} [Fintype S]
    {Φ gs : PlaquetteIndex L D × S → ℓ²(X, ℂ)}
    {t : Matrix (PlaquetteIndex L D × S) (PlaquetteIndex L D × S) ℂ} {ε ζ : ℂ} {K₁ a θ : ℝ}
    (hΦ : Orthonormal ℂ Φ)
    (hHΦ : ∀ j x, (d x : ℂ) * Φ j x + T (Φ j) x = ∑ i, t i j * Φ i x)
    (htε : ∀ i j, ‖t i j - if i = j then ε else 0‖ ≤
      K₁ * θ * Real.exp (-((hypercubicNeighbours L D).dist i.1.1 j.1.1 / 2)))
    (hζ : 1 / 2 ≤ ‖ζ‖) (hζ' : ‖ζ‖ ≤ 1)
    (hgs : ∀ i j, ‖⟪Φ j, gs i⟫_ℂ - if j = i then ζ else 0‖ ≤ K₁ * (θ / a) *
      Real.exp (-(1 / 2 * ((hypercubicNeighbours L D).dist j.1.1 i.1.1 : ℝ))))
    (hsm : plaquetteSum D (Fintype.card S) * (K₁ * (θ / a)) ≤ 1 / 80) (hK₁ : 0 < K₁) (ha : 0 < a)
    (hθ : 0 < θ) :
    HasLocalizedProjections d T
      (fun i j : PlaquetteIndex L D × S ↦ ((hypercubicNeighbours L D).dist i.1.1 j.1.1 : ℝ))
      (1 / 2 / 2) (Submodule.span ℂ (Set.range Φ)) gs ε (3 * K₁ * (θ / a)) (3 * K₁ * θ) := by
  have h := hasLocalizedProjections (d := d) (T := T) (κ := 1 / 2)
    (N := plaquetteSum D (Fintype.card S)) (η := K₁ * (θ / a)) (K := K₁ * θ)
    (ρ := fun i j : PlaquetteIndex L D × S ↦ ((hypercubicNeighbours L D).dist i.1.1 j.1.1 : ℝ))
    (fun i j ↦ Nat.cast_nonneg _) (fun i j ↦ by simp only [SimpleGraph.dist_comm])
    (fun i j k ↦ by
      have h1 := (reachable_hypercubicNeighbours i.1.1 j.1.1).dist_triangle_left k.1.1
      exact_mod_cast h1)
    (by norm_num) (fun i ↦ sum_exp_dist_plaquette_le (S := S) i.1.1) hΦ hHΦ (by positivity)
    (fun i j ↦ by
      have h1 := htε i j
      rwa [show ((hypercubicNeighbours L D).dist i.1.1 j.1.1 : ℝ) / 2 =
        1 / 2 * ((hypercubicNeighbours L D).dist i.1.1 j.1.1 : ℝ) by ring] at h1)
    hζ hζ' (by positivity) hgs (by linarith)
  rwa [← mul_assoc, ← mul_assoc] at h

open Classical in
/-- **A basis of the band of glueballs that is covariant under translations.** The setting is that
of `LGT.YangMills.exists_glueball_basis`. Let the defining representation have the least energy `c`,
and let the coupling `β_{μν}` of a plaquette depend on its directions only. Let `S` be a set of
orientations with as many members as `{A, A'}`, and let the states `tr U_p 1` of the plaquettes
with these orientations have norm one, and be orthogonal for different orientations of one
plaquette. There are `x₀, K > 0` that depend on the group and on the dimension `D` only, such that
for `L ≥ 5` and `0 < θ ≤ x₀ a`, `|β_{μν}| ≤ θ`, there are eigenvectors `Ψ_0, …, Ψ_m` as in
`LGT.YangMills.exists_glueball_basis`, an orthonormal basis `Φ_{p, s}` of the span of
`Ψ_1, …, Ψ_m` and a Hermitian matrix `t` with

* `H Φ_j = Σ_i t_{ij} Φ_i` and `|t_{ij} - (E_0 + 4 a c) δ_{ij}| ≤ K θ e^{-dist(i, j) / 4}`;
* the translation by `v` maps `Ψ_0` to `λ_v Ψ_0` and `Φ_{p, s}` to `λ_v Φ_{p + v, s}`, `|λ_v| = 1`;
* `t_{(p + v, s), (q + v, s')} = t_{(p, s), (q, s')}`;
* if the magnetic energy has no matrix elements between the states `tr U_p 1`, and the value zero in
  the state `1` without flux, then `t_{ij} - (E_0 + 4 a c) δ_{ij}` is the second order of
  perturbation theory `LGT.PatternGap.secondForm` for these states, up to
  `K (θ³ / a²) e^{-dist(i, j) / 4}`;
* if there is an antiunitary operator `J` with `J² = 1` that preserves the gauge-invariant states
  and commutes with `H` and with the operators `tr U_p` of the orientations in `S`, then `t` is
  real;
* the projections of the created states `tr U_p Ψ_0` on the band have scalar products, and matrix
  elements of `H - E_0 - 4 a c`, that decay like `e^{-dist / 4}` (`LGT.HasLocalizedProjections`). -/
theorem exists_covariant_glueball_basis [Nonempty n] (hc : 0 < c) (hR : IsIrrepBasis R b)
    (hb : IsLinkBasis μ hD hU T b (fun x ↦ C x.1) o c) (hℓ : IsIrrepLabel b C ℓ o.1 c M)
    (hO : IsTrivialIrrep R o.1) (hfin : ∀ r, {k : Σ J, d J × d J | C k.1 ≤ r}.Finite)
    {A A' : ι} (hA : IsConjugate R A A') {g : ℝ} (hg0 : 0 < g) (hg : g ≤ c)
    (hgap : ∀ J, C J < c + g → J = o.1 ∨ J = A ∨ J = A') (hCA : C A = c) (hCA' : C A' = c)
    (hCT : ∑ e, (T e).val * (T e).val = (c : ℂ) • 1) (D : ℕ)
    {S : Type*} [Fintype S] {r : S → Bool}
    (hS : Fintype.card S = ({A, A'} : Finset ι).card)
    (hn : ∀ (L : ℕ) [NeZero L], 5 ≤ L → ∀ (p : PlaquetteIndex L D) s,
      ‖hb.loopOperator (orientedSteps p (r s)) (ketL2 fun _ ↦ o)‖ = 1)
    (horth : ∀ (L : ℕ) [NeZero L], 5 ≤ L → ∀ (p : PlaquetteIndex L D) s s', s ≠ s' →
      ⟪hb.loopOperator (orientedSteps p (r s)) (ketL2 fun _ ↦ o),
        hb.loopOperator (orientedSteps p (r s')) (ketL2 fun _ ↦ o)⟫_ℂ = 0) :
    ∃ x₀ K : ℝ, 0 < x₀ ∧ 0 < K ∧ ∀ {L : ℕ} [NeZero L]
      {β : {μν : Fin D × Fin D // μν.1 < μν.2} → ℂ} {a θ : ℝ}
      {m : ℕ}, 5 ≤ L → 0 < a → 0 < θ → θ ≤ x₀ * a → (∀ q, ‖β q‖ ≤ θ) →
      m = Fintype.card (PlaquetteIndex L D) * ({A, A'} : Finset ι).card →
      ∃ (Ψ : Fin (m + 1) → ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J))
        (E : Fin (m + 1) → ℝ)
        (Φ : PlaquetteIndex L D × S → ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J))
        (t : Matrix (PlaquetteIndex L D × S) (PlaquetteIndex L D × S) ℂ)
        (lam : (Fin D → ZMod L) → ℂ),
        (∀ k, Ψ k ∈ invariantLinks b (hypercubicTorus L D)) ∧ Orthonormal ℂ Ψ ∧
        (∀ k x, ((∑ e, a * C (x e).1 : ℝ) : ℂ) * Ψ k x +
          (∑ p : PlaquetteIndex L D, hb.magneticOperator (β p.2) (hypercubicSquares L D p).2.steps)
            (Ψ k) x = E k * Ψ k x) ∧
        (∀ k, k ≠ 0 → |E k - E 0 - 4 * a * c| ≤ K * (θ / a) * (4 * a * c)) ∧
        (∀ w ∈ invariantLinks b (hypercubicTorus L D),
          ∀ z : ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J),
          (∀ x, z x = ((∑ e, a * C (x e).1 : ℝ) : ℂ) * w x +
            (∑ p : PlaquetteIndex L D,
              hb.magneticOperator (β p.2) (hypercubicSquares L D p).2.steps) w x) →
          (∀ k, ⟪Ψ k, w⟫_ℂ = 0) →
            (E 0 + (1 - K * (θ / a)) * (a * (4 * c + g))) * ‖w‖ ^ 2 ≤ (⟪w, z⟫_ℂ).re) ∧
        Orthonormal ℂ Φ ∧
        Submodule.span ℂ (Set.range Φ) =
          Submodule.span ℂ (Set.range fun k : Fin m ↦ Ψ k.succ) ∧
        (∀ j x, ((∑ e, a * C (x e).1 : ℝ) : ℂ) * Φ j x +
          (∑ p : PlaquetteIndex L D, hb.magneticOperator (β p.2) (hypercubicSquares L D p).2.steps)
            (Φ j) x = ∑ i, t i j * Φ i x) ∧ t.IsHermitian ∧
        (∀ i j, ‖t i j - if i = j then ((E 0 + 4 * a * c : ℝ) : ℂ) else 0‖ ≤
          K * θ * Real.exp (-((hypercubicNeighbours L D).dist i.1.1 j.1.1 / 4))) ∧
        (∀ v, ‖lam v‖ = 1) ∧ (∀ v, relabelL2 (torusLinkShift v) (Ψ 0) = lam v • Ψ 0) ∧
        (∀ v p s, relabelL2 (torusLinkShift v) (Φ (p, s)) =
          lam v • Φ (plaquetteShift v p, s)) ∧
        (∀ v p s q s', t (plaquetteShift v p, s) (plaquetteShift v q, s') = t (p, s) (q, s')) ∧
        ((∀ i j : PlaquetteIndex L D × S,
            ⟪hb.loopOperator (orientedSteps i.1 (r i.2)) (ketL2 fun _ ↦ o),
              (∑ p : PlaquetteIndex L D,
                hb.magneticOperator (β p.2) (hypercubicSquares L D p).2.steps)
                  (hb.loopOperator (orientedSteps j.1 (r j.2)) (ketL2 fun _ ↦ o))⟫_ℂ = 0) →
          ⟪(ketL2 fun _ ↦ o : ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J)),
            (∑ p : PlaquetteIndex L D,
              hb.magneticOperator (β p.2) (hypercubicSquares L D p).2.steps)
                (ketL2 fun _ ↦ o)⟫_ℂ = 0 →
          ∀ i j, ‖t i j - (if i = j then ((E 0 + 4 * a * c : ℝ) : ℂ) else 0) -
              secondForm (fun x ↦ ∑ e, a * C (x e).1) (a * (4 * c))
                (∑ p : PlaquetteIndex L D,
                  hb.magneticOperator (β p.2) (hypercubicSquares L D p).2.steps) (fun _ ↦ o)
                (hb.loopOperator (orientedSteps i.1 (r i.2)) (ketL2 fun _ ↦ o))
                (hb.loopOperator (orientedSteps j.1 (r j.2)) (ketL2 fun _ ↦ o))‖ ≤
            K * (θ ^ 3 / a ^ 2) *
              Real.exp (-((hypercubicNeighbours L D).dist i.1.1 j.1.1 / 4))) ∧
        (∀ (V : ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J) →L[ℂ]
            ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J))
          (π : Equiv.Perm (PlaquetteIndex L D × S)),
          IsEnergySymmetry (fun x ↦ ∑ e, a * C (x e).1) (∑ p : PlaquetteIndex L D,
            hb.magneticOperator (β p.2) (hypercubicSquares L D p).2.steps)
            (invariantLinks b (hypercubicTorus L D)) V →
          (∀ i w, V (hb.loopOperator (orientedSteps i.1 (r i.2)) w) =
            hb.loopOperator (orientedSteps (π i).1 (r (π i).2)) (V w)) →
          ∀ i j, t (π i) (π j) = t i j) ∧
        (∀ J : ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J) →ₗ⋆[ℂ]
            ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J),
          (∀ u w, ⟪J u, J w⟫_ℂ = ⟪w, u⟫_ℂ) → (∀ w, J (J w) = w) →
          (∀ w ∈ invariantLinks b (hypercubicTorus L D),
            J w ∈ invariantLinks b (hypercubicTorus L D)) →
          (∀ w z : ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J),
            (∀ x, z x = ((∑ e, a * C (x e).1 : ℝ) : ℂ) * w x + (∑ p : PlaquetteIndex L D,
              hb.magneticOperator (β p.2) (hypercubicSquares L D p).2.steps) w x) →
            ∀ x, J z x = ((∑ e, a * C (x e).1 : ℝ) : ℂ) * J w x + (∑ p : PlaquetteIndex L D,
              hb.magneticOperator (β p.2) (hypercubicSquares L D p).2.steps) (J w) x) →
          (∀ (p : PlaquetteIndex L D) s w, J (hb.loopOperator (orientedSteps p (r s)) w) =
            hb.loopOperator (orientedSteps p (r s)) (J w)) →
          ∀ i j, (t i j).im = 0) ∧
        HasLocalizedProjections (fun x ↦ ∑ e, a * C (x e).1)
          (∑ p : PlaquetteIndex L D, hb.magneticOperator (β p.2) (hypercubicSquares L D p).2.steps)
          (fun i j : PlaquetteIndex L D × S ↦ ((hypercubicNeighbours L D).dist i.1.1 j.1.1 : ℝ))
          (1 / 2 / 2) (Submodule.span ℂ (Set.range Φ))
          (fun i ↦ hb.loopOperator (orientedSteps i.1 (r i.2)) (Ψ 0)) ((E 0 + 4 * a * c : ℝ) : ℂ)
          (K * (θ / a)) (K * θ) := by
  obtain ⟨x₁, K₁, hx₁, hK₁, H⟩ :=
    exists_glueball_frame hc hR hb hℓ hO hfin hA hg0 hg hgap hCA hCA' D
  obtain ⟨K₂, hK₂, H₂⟩ :=
    exists_secondForm_bound hc hR hb hℓ hO hfin hA hg0 hg hgap hCA hCA' D
  -- the sum of the exponentials
  set N : ℝ := plaquetteSum D (Fintype.card S) with hN
  have hN1 : 1 ≤ N := one_le_plaquetteSum _ _
  set K₃ : ℝ := K₁ + 28 * (N * K₁ * (N * (K₁ + K₂))) with hK₃
  set K : ℝ := 2 * (N * K₁) + K₃ with hK
  have hKK : K₁ ≤ K := by nlinarith [show 0 ≤ K₃ by positivity]
  refine ⟨min (min x₁ 1) (min (1 / (80 * N * K₁)) (g / (2 * K₁ * (8 * c + g)))), K, by positivity,
    by positivity, ?_⟩
  intro L _ β a θ m hL ha hθ hθx hβ hm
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
  obtain ⟨hwF, hw, hQw, hwx, hwc⟩ := plaquetteState_basis (L := L) (D := D) (r := r) hL hc hR hb hO
    hA hg0 hg hgap hCA hCA' hCT ha hS (hn L hL) (horth L hL)
  obtain ⟨Ψ, E, Φ, t, hΨF, hΨ, hΨE, hEk, hγ, -, hΦ, hspan, hHΦ, ht, htε, ht2, ζ, hζ, hζ', hcr⟩ :=
    H (β := fun p ↦ β p.2) hL ha hθ hθ₁ (fun p ↦ hβ p.2) hm (pl := Prod.fst)
      (by rw [hm, Fintype.card_prod, hS]) hwF hw hQw hwx hwc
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
  let gs : PlaquetteIndex L D × S → ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J) :=
    fun i ↦ hb.loopOperator (orientedSteps i.1 (r i.2)) (Ψ 0)
  have hSgs : ∀ v p s, Sh v (gs (p, s)) = lam v • gs (plaquetteShift v p, s) := fun v p s ↦
    hb.relabelL2_loopOperator_shift v p (r s) (hShΨ v)
  have hgs : ∀ i j, ‖⟪Φ j, gs i⟫_ℂ - if j = i then ζ else 0‖ ≤ K₁ * (θ / a) *
      Real.exp (-(1 / 2 * ((hypercubicNeighbours L D).dist j.1.1 i.1.1 : ℝ))) := fun i j ↦
    hb.norm_inner_created_sub_le hw (fun p z hz ↦ hcr p z hz j) i
  obtain ⟨Φ', t', h1, h2, h3, h4, h5, h6, h7, h8', hsym, hreal⟩ := exists_covariant_plaquette_basis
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
    linarith [show 0 ≤ K₃ * θ by positivity]
  have h10 : K₃ ≤ K := le_add_of_nonneg_left (by positivity)
  refine ⟨Ψ, E, Φ', t', lam, hΨF, hΨ, hΨE, fun k hk ↦ (hEk k hk).trans (by gcongr),
    fun w hw z hz hwΨ ↦ (mul_le_mul_of_nonneg_right (by gcongr) (sq_nonneg _)).trans
      (hγ w hw z hz hwΨ), h1, h2.trans hspan, h4, h3, fun i j ↦ ?_, hlam1, hShΨ, h6, h7,
    fun hz₁ hz₂ i j ↦ ?_, fun V π hV hVW ↦ ?_, fun J hJ hJJ hJF hJH hJW ↦ ?_, ?_⟩
  · have h11 := (h5 i j).trans (mul_le_mul_of_nonneg_right h9 (Real.exp_pos _).le)
    convert h11
  · have hf := H₂ (β := fun p ↦ β p.2) hL ha hθ (fun p ↦ hβ p.2) hm (pl := Prod.fst)
      (by rw [hm, Fintype.card_prod, hS]) hwF hw hQw hwx hwc hz₁ hz₂
    have h11 := (h8' _ (fun i j ↦ by convert ht2 i j) hf i j).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h10 (by positivity))
        (Real.exp_pos _).le)
    convert h11
  · obtain ⟨z, hz, hV0, hVΨ⟩ := hV.exists_phase hTs hΨF hΨ hΨE hγ hE0 hEγ
    refine hsym V π z (by rwa [hspan]) hz fun i ↦ ?_
    change V (hb.loopOperator _ (Ψ 0)) = z • hb.loopOperator _ (Ψ 0)
    rw [hVW, hV0, map_smul]
  · obtain ⟨z, hz, hJ0, hJΨ⟩ : ∃ z : ℂ, ‖z‖ = 1 ∧ J (Ψ 0) = z • Ψ 0 ∧
        ∀ w ∈ Submodule.span ℂ (Set.range fun i : Fin m ↦ Ψ i.succ),
          J w ∈ Submodule.span ℂ (Set.range fun i : Fin m ↦ Ψ i.succ) := by
      clear_value Sh B
      exact exists_phase_conj_of_gap (d := fun x : (Fin D → ZMod L) × Fin D → Σ J, d J × d J ↦
        ∑ e, a * C (x e).1) hTs hΨF hΨ hΨE hγ hE0 hEγ hJ hJF hJH
    refine hreal J z hJ hJJ (fun w hw ↦ ?_) hJH hz fun i ↦ ?_
    · rw [hspan] at hw ⊢
      exact hJΨ w hw
    · change J (hb.loopOperator _ (Ψ 0)) = z • hb.loopOperator _ (Ψ 0)
      rw [hJW, hJ0, map_smul]
  · rw [h2]
    have h11 := hasLocalizedProjections_plaquettes (S := S)
      (d := fun x : (Fin D → ZMod L) × Fin D → Σ J, d J × d J ↦ ∑ e, a * C (x e).1) (T := B)
      (ε := ((E 0 + 4 * a * c : ℝ) : ℂ)) hΦ hHΦ (fun i j ↦ by convert htε i j) hζ hζ'
      (fun i j ↦ by convert hgs i j) hsm₁ hK₁ ha hθ
    have h12 : 3 * K₁ ≤ K := by
      rw [hK, hK₃]
      have : K₁ ≤ N * K₁ := le_mul_of_one_le_left hK₁.le hN1
      have : 0 ≤ 28 * (N * K₁ * (N * (K₁ + K₂))) := by positivity
      linarith
    convert h11.mono (mul_le_mul_of_nonneg_right h12 hθa.le)
      (mul_le_mul_of_nonneg_right h12 hθ.le)

end YangMills

end LGT

end
