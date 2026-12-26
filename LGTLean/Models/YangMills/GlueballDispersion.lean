/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.HypercubicDistanceSum
import LGTLean.Models.YangMills.GlueballStates
import LGTLean.Reduction.BandCovariance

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
* `t_{(p + v, s), (q + v, s')} = t_{(p, s), (q, s')}`. -/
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
        ∀ v p s q s', t (plaquetteShift v p, s) (plaquetteShift v q, s') = t (p, s) (q, s') := by
  obtain ⟨x₁, K₁, hx₁, hK₁, H⟩ :=
    exists_glueball_frame hc hR hb hℓ hO hfin hA hg0 hg hgap hCA hCA' D
  -- the sum of the exponentials
  set N : ℝ := plaquetteSum D (Fintype.card S) with hN
  have hN1 : 1 ≤ N := one_le_plaquetteSum _ _
  set K : ℝ := 2 * (N * K₁) with hK
  have hKK : K₁ ≤ K := by
    rw [hK]
    nlinarith
  refine ⟨min x₁ (min (1 / (80 * N * K₁)) (g / (2 * K₁ * (8 * c + g)))), K, by positivity,
    by positivity, ?_⟩
  intro L _ β a θ m hL ha hθ hθx hβ hm
  have : Fact (1 < L) := ⟨by omega⟩
  have hθ₁ : θ ≤ x₁ * a := hθx.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) ha.le)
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
  obtain ⟨Ψ, E, Φ, t, hΨF, hΨ, hΨE, hEk, hγ, -, hΦ, hspan, hHΦ, ht, htε, ζ, hζ, -, hcr⟩ :=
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
  have hEγ : ∀ k, E k < E 0 + (1 - K₁ * (θ / a)) * (a * (4 * c + g)) := fun k ↦ by
    by_cases hk : k = 0
    · have h8 : 0 < (1 - K₁ * (θ / a)) * (a * (4 * c + g)) :=
        mul_pos (by linarith) (by positivity)
      rw [hk]
      linarith
    · exact (energy_order ha hc hg0 hsm₂ (hEk k hk)).2
  have hShH : ∀ (v : Fin D → ZMod L)
      (ψ z : ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J)),
      (∀ x, z x = ((∑ e, a * C (x e).1 : ℝ) : ℂ) * ψ x + B ψ x) →
        ∀ x, Sh v z x = ((∑ e, a * C (x e).1 : ℝ) : ℂ) * Sh v ψ x + B (Sh v ψ) x :=
    fun v ψ z hz ↦ hb.relabelL2_energy (β := β) (a := a) v ψ z hz
  have hTs : IsSelfAdjoint B := isSelfAdjoint_sum _ fun p _ ↦ hb.isSelfAdjoint_magneticOperator _ _
  have hShF : ∀ v, ∀ ψ ∈ F, Sh v ψ ∈ F := fun v ψ hψ ↦ relabelL2_torusLinkShift_mem hb v hψ
  have hShn : ∀ v ψ, ‖Sh v ψ‖ = ‖ψ‖ := fun v ψ ↦ norm_relabelL2 _ _
  obtain ⟨lam, hlam1, hShΨ, hShW⟩ : ∃ lam : (Fin D → ZMod L) → ℂ, (∀ v, ‖lam v‖ = 1) ∧
      (∀ v, Sh v (Ψ 0) = lam v • Ψ 0) ∧
      ∀ v, ∀ ψ ∈ Submodule.span ℂ (Set.range fun i : Fin m ↦ Ψ i.succ),
        Sh v ψ ∈ Submodule.span ℂ (Set.range fun i : Fin m ↦ Ψ i.succ) := by
    clear_value Sh B
    exact exists_phase_of_gap (d := fun x : (Fin D → ZMod L) × Fin D → Σ J, d J × d J ↦
      ∑ e, a * C (x e).1) hTs hΨF hΨ hΨE hγ hE0 hEγ hShn
      hShF hShH
  -- the created states
  let gs : PlaquetteIndex L D × S → ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J) :=
    fun i ↦ hb.loopOperator (orientedSteps i.1 (r i.2)) (Ψ 0)
  let π : (Fin D → ZMod L) → Equiv.Perm (PlaquetteIndex L D × S) := fun v ↦
    Equiv.prodCongr (plaquetteShift v) (Equiv.refl _)
  have hSgs : ∀ v i, Sh v (gs i) = lam v • gs (π v i) := fun v i ↦ by
    have h1 := DFunLike.congr_fun (hb.relabelL2_loopOperator (torusLinkShift v)
      (orientedSteps i.1 (r i.2))) (Ψ 0)
    rw [← orientedSteps_plaquetteShift] at h1
    change Sh v (hb.loopOperator (orientedSteps i.1 (r i.2)) (Ψ 0)) =
      hb.loopOperator (orientedSteps (plaquetteShift v i.1) (r i.2)) (Sh v (Ψ 0)) at h1
    change Sh v (hb.loopOperator (orientedSteps i.1 (r i.2)) (Ψ 0)) = _
    rw [h1, hShΨ, map_smul]
    rfl
  have hgs : ∀ i j, ‖⟪Φ j, gs i⟫_ℂ - if j = i then ζ else 0‖ ≤ K₁ * (θ / a) *
      Real.exp (-(1 / 2 * ((hypercubicNeighbours L D).dist j.1.1 i.1.1 : ℝ))) := fun i j ↦ by
    have h4 : (if j = i then ζ else 0) = ζ * ⟪hb.loopOperator (orientedSteps j.1 (r j.2))
        (ketL2 fun _ ↦ o), hb.loopOperator (orientedSteps i.1 (r i.2)) (ketL2 fun _ ↦ o)⟫_ℂ := by
      have h5 := orthonormal_iff_ite.1 hw j i
      rcases eq_or_ne j i with h | h
      · rw [ite_eq_left h] at h5 ⊢
        rw [h5, mul_one]
      · rw [ite_eq_right h] at h5 ⊢
        rw [h5, mul_zero]
    rw [h4]
    refine (hb.norm_inner_loopOperator_sub_le i.1 (r i.2) (hcr i.1 1 (by rw [norm_one]) j)
      (hcr i.1 Complex.I (by rw [Complex.norm_I]) j)).trans (le_of_eq ?_)
    rw [SimpleGraph.dist_comm, div_eq_inv_mul ((hypercubicNeighbours L D).dist j.1.1 i.1.1 : ℝ) 2,
      one_div]
  -- the metric
  set ρ : PlaquetteIndex L D × S → PlaquetteIndex L D × S → ℝ := fun i j ↦
    ((hypercubicNeighbours L D).dist i.1.1 j.1.1 : ℝ) with hρ
  have hsum : ∀ i, ∑ j, Real.exp (-(1 / 2 / 2 * ρ i j)) ≤ N := fun i ↦
    sum_exp_dist_plaquette_le (S := S) i.1.1
  have hhalf : ∀ y : ℝ, y / 2 = 1 / 2 * y := fun y ↦ by ring
  have hζ0 : ζ ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le (by norm_num) hζ)
  obtain ⟨Φ', t', h1, h2, h3, h4, h5, h6, h7⟩ := exists_covariant_band_basis
    (d := fun x : (Fin D → ZMod L) × Fin D → Σ J, d J × d J ↦ ∑ e, a * C (x e).1) (T := B)
    (ρ := ρ) (κ := 1 / 2) (N := N)
    (ε := ((E 0 + 4 * a * c : ℝ) : ℂ)) (K := K₁ * θ) (S := Sh) (π := π) (lam := lam) (g := gs)
    (η := K₁ * (θ / a))
    (fun i ↦ by simp only [hρ, SimpleGraph.dist_self, Nat.cast_zero])
    (fun i j ↦ Nat.cast_nonneg _)
    (fun i j ↦ by simp only [hρ, SimpleGraph.dist_comm])
    (fun i j k ↦ by
      have h1 := (reachable_hypercubicNeighbours i.1.1 j.1.1).dist_triangle_left k.1.1
      simp only [hρ]
      exact_mod_cast h1)
    (by norm_num) (by positivity) hsum hΦ ht hHΦ (by positivity)
    (fun i j ↦ by
      have h1 := htε i j
      rw [hhalf] at h1
      convert h1)
    (fun v a b ↦ inner_relabelL2 _ _ _)
    (fun v a ha ↦ by
      rw [hspan] at ha ⊢
      exact hShW v a ha)
    (fun v ψ z hz ↦ hShH v ψ z hz) hlam1 hSgs hζ0 (by positivity)
    (fun i j ↦ by convert hgs i j) (by linarith)
  refine ⟨Ψ, E, Φ', t', lam, hΨF, hΨ, hΨE, fun k hk ↦ (hEk k hk).trans ?_,
    fun w hw z hz hwΨ ↦ (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)).trans (hγ w hw z hz hwΨ),
    h1, h2.trans hspan, h4, h3, fun i j ↦ ?_, hlam1, hShΨ, fun v p s ↦ h6 v (p, s),
    fun v p s q s' ↦ h7 v (p, s) (q, s')⟩
  · gcongr
  · have h8 : 0 < a * (4 * c + g) := by positivity
    gcongr
  · have h8 := h5 i j
    have h9 : 2 * (N * (K₁ * θ)) = K * θ := by rw [hK]; ring
    have h10 : 1 / 2 / 2 * ρ i j = ρ i j / 4 := by ring
    rw [h9, h10] at h8
    convert h8

end YangMills

end LGT

end
