/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.HypercubicNeighbours
import LGTLean.Models.YangMills.GlueballLevels
import LGTLean.Models.YangMills.PureGaugeBand
import LGTLean.Reduction.BandSpan

/-!
# The band of glueballs as the space of one particle

In the setting of `LGT.YangMills.electric_levels_torus` consider the Hamiltonian
`H = a Σ_e E_e² + Σ_p (β_p tr U_p + h.c.)`, `|β_p| ≤ θ`, on the gauge-invariant states of the
hypercubic torus of period `L ≥ 5`, without a cutoff of the links. For `θ ≤ x₀ a` the spectral
subspace of the lowest band above the ground state has an orthonormal basis `Φ_i`, labelled by the
plaquettes with a member of `{A, A'}`, in which `H` is a hopping matrix:

`H Φ_j = Σ_i t_{ij} Φ_i`, `|t_{ij} - (E_0 + 4 a c) δ_{ij}| ≤ K θ e^{-dist(i, j) / 2}`

(`LGT.YangMills.exists_glueball_basis`). The constants do not depend on `L`. The distance is that of
the base points of the plaquettes in the maximum norm on the torus, the distance in the graph
`LGT.hypercubicNeighbours`.
-/

open Finset Matrix ManyBody MeasureTheory LGT.CompactGroup LGT.FluxTail LGT.PatternGap
  LGT.RepFunctions
open scoped InnerProductSpace lp

noncomputable section

namespace LGT

namespace YangMills

open MatterSites

/-- The links of a plaquette are connected, for the neighbours of the vertices of the torus. -/
theorem links_mem_connectedLinks_hypercubicSquares {L D : ℕ} [Fact (1 < L)]
    (p : PlaquetteIndex L D) :
    (hypercubicSquares L D p).2.links ∈
      connectedLinks (hypercubicTorus L D) (hypercubicNeighbours L D) := by
  change IsConnectedIn _ (Finset.image _ (hypercubicPlaquette p.1 p.2.val.1 p.2.val.2).links)
  have h1 := (isConnectedIn_pair (hypercubicNeighbours_adj_single p.1 p.2.val.1)).union
    (isConnectedIn_pair (hypercubicNeighbours_adj_single p.1 p.2.val.2)) (by simp)
  convert h1 using 1
  rw [links_hypercubicPlaquette]
  ext y
  simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton, Finset.mem_union,
    exists_eq_or_imp, exists_eq_left]
  tauto

/-- A connected set of links that contains two plaquettes has more links than the distance of their
base points. -/
theorem dist_lt_coverSize_links {L D : ℕ} [NeZero L] (p q : PlaquetteIndex L D) :
    ((hypercubicNeighbours L D).dist p.1 q.1 : ℝ) + 1 ≤
      (coverSize (connectedLinks (hypercubicTorus L D) (hypercubicNeighbours L D))
        ((hypercubicSquares L D p).2.links ∪ (hypercubicSquares L D q).2.links) : ℝ) := by
  have hmem : ∀ p : PlaquetteIndex L D, (p.1, p.2.val.1) ∈ (hypercubicSquares L D p).2.links :=
    fun p ↦ by
      change _ ∈ (hypercubicPlaquette p.1 p.2.val.1 p.2.val.2).links
      rw [links_hypercubicPlaquette]
      exact Finset.mem_insert_self _ _
  have h7 := dist_lt_coverSize (Λ := hypercubicTorus L D) (Γ := hypercubicNeighbours L D) (by
    rw [Fintype.card_prod, Fintype.card_fin]
    exact Nat.le_mul_of_pos_right _ (Fin.pos p.2.val.1))
    (Finset.mem_union_left _ (hmem p)) (Finset.mem_union_right _ (hmem q))
  have h8 : (hypercubicNeighbours L D).dist p.1 q.1 + 1 ≤ _ := h7
  exact_mod_cast h8

/-- **The covering number of two plaquettes grows with their distance**: a connected set of links
that contains two plaquettes has more links than the distance of their base points. -/
theorem exp_coverSize_le {L D : ℕ} [NeZero L] [Fact (1 < L)] (p q : PlaquetteIndex L D) :
    Real.exp (-(((coverSize (connectedLinks (hypercubicTorus L D) (hypercubicNeighbours L D))
      ((hypercubicSquares L D p).2.links ∪ (hypercubicSquares L D q).2.links) : ℝ) -
        coverSize (connectedLinks (hypercubicTorus L D) (hypercubicNeighbours L D))
          (hypercubicSquares L D p).2.links) / 2)) ≤
      Real.exp (3 / 2) * Real.exp (-((hypercubicNeighbours L D).dist p.1 q.1 / 2)) := by
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h3 : (coverSize (connectedLinks (hypercubicTorus L D) (hypercubicNeighbours L D))
      (hypercubicSquares L D p).2.links : ℝ) ≤ 4 := by
    have h5 := coverSize_le (links_mem_connectedLinks_hypercubicSquares p)
      (Finset.Subset.refl _)
    rw [card_links_hypercubicSquares] at h5
    exact_mod_cast h5
  have h6 := dist_lt_coverSize_links p q
  linarith

/-- A state with the electric energy `4 a c` that lives on the state without flux and on the
configurations with a larger energy vanishes. -/
theorem eq_zero_of_bandCut_eq {E ι : Type*} [Fintype E] {d : ι → Type*} {C : ι → ℝ}
    {o : Σ J, d J × d J} (hCo : C o.1 = 0) {a c g : ℝ} (hc : 0 < c) (hg0 : 0 < g) (ha : 0 < a)
    {w : ConfigL2 E (Σ J, d J × d J)}
    (hQw : bandCut (fun x ↦ ∑ e, a * C (x e).1) (a * (4 * c)) w = w)
    (hw : ∀ x, w x ≠ 0 → (x = fun _ ↦ o) ∨ a * (4 * c + g) ≤ ∑ e, a * C (x e).1) : w = 0 :=
  lp.ext (funext fun x ↦ by
    by_contra h0
    have h1 : ∑ e, a * C (x e).1 = a * (4 * c) := by
      by_contra h
      rw [← hQw, bandCut_apply, ite_eq_right h] at h0
      exact h0 rfl
    rcases hw x h0 with h | h
    · rw [h] at h1
      simp only [hCo, mul_zero, Finset.sum_const_zero] at h1
      have : 0 < a * (4 * c) := by positivity
      linarith
    · rw [h1] at h
      nlinarith)

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D₀ : G →* Matrix n n ℂ}
  [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] {μ : Measure G} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
  {hD : Continuous D₀} {hU : ∀ g, D₀ g ∈ Matrix.unitaryGroup n ℂ}
  {ι' : Type*} [Fintype ι'] {T : ι' → lieAlgebra D₀}
  {ι : Type*} {d : ι → Type*} [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] {R : IrrepFamily G d}
  {b : Module.Basis (Σ J, d J × d J) ℂ (Space D₀)} {C ℓ : ι → ℝ} {o : Σ J, d J × d J} {c : ℝ}
  {M : ℕ}

open Classical in
/-- **The band of glueballs in a given frame.** The setting is that of
`LGT.YangMills.exists_glueball_basis`. Let `u_i` be orthonormal gauge-invariant states with the
electric energy `4 a c`, supported on configurations with flux exactly on the links of a plaquette
`p_i`, and complete among these states, and let `m` be their number. Then there are eigenvectors
`Ψ_k` and states `Φ_i` as in `LGT.YangMills.exists_glueball_basis`. The matrix element
`t_{ij} - (E_0 + 4 a c) δ_{ij}` is the second order of perturbation theory
`LGT.PatternGap.secondForm` for `u_i` and `u_j`, up to `K (θ³ / a²) e^{-dist(i, j) / 2}`. Moreover,
there is a number `ζ`, `1/2 ≤ |ζ| ≤ 1`, with

`|⟨Φ_i, B Ψ_0⟩ - ζ ⟨u_i, B 1⟩| ≤ K (θ / a) e^{-dist(p, p_i) / 2}`

for the operators `B = z tr U_p + h.c.`, `|z| ≤ 1`, of the plaquettes, where `1` is the state
without flux. -/
theorem exists_glueball_frame [Nonempty n] (hc : 0 < c) (hR : IsIrrepBasis R b)
    (hb : IsLinkBasis μ hD hU T b (fun x ↦ C x.1) o c) (hℓ : IsIrrepLabel b C ℓ o.1 c M)
    (hO : IsTrivialIrrep R o.1) (hfin : ∀ r, {k : Σ J, d J × d J | C k.1 ≤ r}.Finite)
    {A A' : ι} (hA : IsConjugate R A A') {g : ℝ} (hg0 : 0 < g) (hg : g ≤ c)
    (hgap : ∀ J, C J < c + g → J = o.1 ∨ J = A ∨ J = A') (hCA : C A = c) (hCA' : C A' = c)
    (D : ℕ) :
    ∃ x₀ K : ℝ, 0 < x₀ ∧ 0 < K ∧ ∀ {L : ℕ} [NeZero L] {β : PlaquetteIndex L D → ℂ} {a θ : ℝ}
      {m : ℕ}, 5 ≤ L → 0 < a → 0 < θ → θ ≤ x₀ * a → (∀ p, ‖β p‖ ≤ θ) →
      m = Fintype.card (PlaquetteIndex L D) * ({A, A'} : Finset ι).card →
      ∀ {I : Type*} [Fintype I] {pl : I → PlaquetteIndex L D}
        {u : I → ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J)}, Fintype.card I = m →
      (∀ i, u i ∈ invariantLinks b (hypercubicTorus L D)) → Orthonormal ℂ u →
      (∀ i, bandCut (fun x ↦ ∑ e, a * C (x e).1) (a * (4 * c)) (u i) = u i) →
      (∀ i x, u i x ≠ 0 →
        excitedSites (fun _ ↦ o) x = (hypercubicSquares L D (pl i)).2.links) →
      (∀ w ∈ invariantLinks b (hypercubicTorus L D),
        bandCut (fun x ↦ ∑ e, a * C (x e).1) (a * (4 * c)) w = w → (∀ i, ⟪u i, w⟫_ℂ = 0) → w = 0) →
      ∃ (Ψ : Fin (m + 1) → ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J))
        (E : Fin (m + 1) → ℝ)
        (Φ : I →
          ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J))
        (t : Matrix I I ℂ),
        (∀ k, Ψ k ∈ invariantLinks b (hypercubicTorus L D)) ∧ Orthonormal ℂ Ψ ∧
        (∀ k x, ((∑ e, a * C (x e).1 : ℝ) : ℂ) * Ψ k x +
          (∑ p, hb.magneticOperator (β p) (hypercubicSquares L D p).2.steps) (Ψ k) x =
            E k * Ψ k x) ∧
        (∀ k, k ≠ 0 → |E k - E 0 - 4 * a * c| ≤ K * (θ / a) * (4 * a * c)) ∧
        (∀ w ∈ invariantLinks b (hypercubicTorus L D),
          ∀ z : ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J),
          (∀ x, z x = ((∑ e, a * C (x e).1 : ℝ) : ℂ) * w x +
            (∑ p, hb.magneticOperator (β p) (hypercubicSquares L D p).2.steps) w x) →
          (∀ k, ⟪Ψ k, w⟫_ℂ = 0) →
            (E 0 + (1 - K * (θ / a)) * (a * (4 * c + g))) * ‖w‖ ^ 2 ≤ (⟪w, z⟫_ℂ).re) ∧
        (∀ i, Φ i ∈ invariantLinks b (hypercubicTorus L D)) ∧ Orthonormal ℂ Φ ∧
        Submodule.span ℂ (Set.range Φ) =
          Submodule.span ℂ (Set.range fun k : Fin m ↦ Ψ k.succ) ∧
        (∀ j x, ((∑ e, a * C (x e).1 : ℝ) : ℂ) * Φ j x +
          (∑ p, hb.magneticOperator (β p) (hypercubicSquares L D p).2.steps) (Φ j) x =
            ∑ i, t i j * Φ i x) ∧ t.IsHermitian ∧
        (∀ i j, ‖t i j - if i = j then ((E 0 + 4 * a * c : ℝ) : ℂ) else 0‖ ≤
          K * θ * Real.exp (-((hypercubicNeighbours L D).dist (pl i).1 (pl j).1 / 2))) ∧
        (∀ i j, ‖t i j - (if i = j then ((E 0 + 4 * a * c : ℝ) : ℂ) else 0) -
            secondForm (fun x ↦ ∑ e, a * C (x e).1) (a * (4 * c))
              (∑ p, hb.magneticOperator (β p) (hypercubicSquares L D p).2.steps) (fun _ ↦ o)
                (u i) (u j)‖ ≤
          K * (θ ^ 3 / a ^ 2) *
            Real.exp (-((hypercubicNeighbours L D).dist (pl i).1 (pl j).1 / 2))) ∧
        ∃ ζ : ℂ, 1 / 2 ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ 1 ∧ ∀ (p : PlaquetteIndex L D) (z : ℂ), ‖z‖ ≤ 1 → ∀ i,
          ‖⟪Φ i, hb.magneticOperator z (hypercubicSquares L D p).2.steps (Ψ 0)⟫_ℂ -
              ζ * ⟪u i, hb.magneticOperator z (hypercubicSquares L D p).2.steps
                (ketL2 fun _ ↦ o)⟫_ℂ‖ ≤
            K * (θ / a) * Real.exp (-((hypercubicNeighbours L D).dist p.1 (pl i).1 / 2)) := by
  obtain ⟨x₁, K₁, hx₁, hK₁, hKx₁, H₁⟩ := exists_levels_pureGauge hc hR hb hℓ hO.subsingleton
    (2 * (D - 1))
  obtain ⟨x₂, K₂, hx₂, hK₂, H₂⟩ := exists_band_pureGauge hc hR hb hℓ hO.subsingleton hfin
    (2 * (D - 1)) (y := 4 * c) (by positivity)
  set S : ℝ := 2 * K₂ + K₁ * (4 * c + g) with hS
  have hS0 : 0 < S := by positivity
  set K : ℝ := K₁ + K₂ * (Real.exp (3 / 2) + 1) with hK
  refine ⟨min (min x₁ x₂) (min (g / (2 * S)) 1), K, by positivity, by positivity, ?_⟩
  intro L _ β a θ m hL ha hθ hθx hβ hm I _ pl u hIm huF hu hQu hexc huc
  have : Fact (1 < L) := ⟨by omega⟩
  have hθ₁ : θ ≤ x₁ * a := hθx.trans (mul_le_mul_of_nonneg_right
    ((min_le_left _ _).trans (min_le_left _ _)) ha.le)
  have hθ₂ : θ ≤ x₂ * a := hθx.trans (mul_le_mul_of_nonneg_right
    ((min_le_left _ _).trans (min_le_right _ _)) ha.le)
  have hθS : S * θ < a * g := by
    have h1 : θ ≤ g / (2 * S) * a :=
      hθx.trans (mul_le_mul_of_nonneg_right
        ((min_le_right _ _).trans (min_le_left _ _)) ha.le)
    have h2 : S * θ ≤ a * g / 2 := by
      calc S * θ ≤ S * (g / (2 * S) * a) := mul_le_mul_of_nonneg_left h1 hS0.le
        _ = a * g / 2 := by field_simp
    have : 0 < a * g := by positivity
    linarith
  have h4 : ∀ p, (hypercubicSquares L D p).2.steps.length = 4 := fun p ↦ by
    simp [hypercubicSquares, hypercubicPlaquette, Lattice.Path.steps]
  have hq : ∀ e, (Finset.univ.filter fun p ↦ e ∈ (hypercubicSquares L D p).2.links).card ≤
      2 * (D - 1) := fun e ↦ card_filter_mem_links_hypercubicSquares_le e
  have hTs : IsSelfAdjoint (∑ p, hb.magneticOperator (β p) (hypercubicSquares L D p).2.steps) :=
    isSelfAdjoint_sum _ fun p _ ↦ hb.isSelfAdjoint_magneticOperator _ _
  -- the levels
  obtain ⟨hne, h0, hband, habove⟩ :=
    electric_levels_torus hL hb hR hO hA hc hg hgap hg0 hCA hCA' ha hm
  obtain ⟨Ψ, hΨK, hΨ, hΨE, hΨg⟩ := exists_eigenvectors_pureGauge hc.le hR hb
    (hypercubicSquares L D) β ha (m := m + 1) fun j hj ↦ hne j (Nat.lt_succ_iff.1 hj)
  set Λ := hypercubicTorus L D with hΛ
  set F := invariantLinks b Λ with hF
  set dE : ((Fin D → ZMod L) × Fin D → Σ J, d J × d J) → ℝ := fun x ↦ ∑ e, a * C (x e).1 with hdE
  set B := ∑ p, hb.magneticOperator (β p) (hypercubicSquares L D p).2.steps with hB
  set E : Fin (m + 1) → ℝ := fun k ↦ level F dE B k with hE
  have hθa : 0 ≤ θ / a := by positivity
  have hθa1 : θ / a ≤ 1 := (div_le_one ha).2 ((hθx.trans (mul_le_mul_of_nonneg_right
    ((min_le_right _ _).trans (min_le_right _ _)) ha.le)).trans_eq (one_mul a))
  have hKθ : K₁ * (θ / a) ≤ 1 / 4 :=
    (mul_le_mul_of_nonneg_left ((div_le_iff₀ ha).2 hθ₁) hK₁).trans hKx₁
  have hK₁K : K₁ * (θ / a) ≤ K * (θ / a) := by
    refine mul_le_mul_of_nonneg_right ?_ hθa
    rw [hK]
    exact le_add_of_nonneg_right (by positivity)
  have hEk : ∀ k : Fin (m + 1), k ≠ 0 →
      |E k - E 0 - 4 * a * c| ≤ K₁ * (θ / a) * (4 * a * c) := fun k hk ↦ by
    have h1 : 1 ≤ (k : ℕ) := Nat.one_le_iff_ne_zero.2 fun h ↦ hk (Fin.ext h)
    have h2 : (k : ℕ) ≤ m := Nat.lt_succ_iff.1 k.isLt
    have h3 := H₁ h4 hq ha hθ.le hθ₁ hβ k (hne k h2)
    rw [hband k h1 h2] at h3
    exact h3
  have hγ : ∀ w ∈ F, ∀ z : ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J),
      (∀ x, z x = dE x * w x + B w x) → (∀ k, ⟪Ψ k, w⟫_ℂ = 0) →
        (E 0 + (1 - K₁ * (θ / a)) * (a * (4 * c + g))) * ‖w‖ ^ 2 ≤ (⟪w, z⟫_ℂ).re := by
    intro w hw z hz hwΨ
    by_cases hw0 : w = 0
    · rw [hw0]; simp
    have h1 := levelBounds_nonempty_of_eigen hΨK hΨ hΨE hw hw0 hwΨ hz
    have h2 := (abs_le.1 (H₁ h4 hq ha hθ.le hθ₁ hβ (m + 1) h1)).1
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) (hΨg w hw hwΨ z hz)
    have h3 := mul_le_mul_of_nonneg_left (habove h1) (by linarith : 0 ≤ 1 - K₁ * (θ / a))
    change level _ _ _ 0 + _ ≤ _
    linarith
  -- the unperturbed states and the frame
  obtain ⟨Z, k, E₁, hZ, -, hk, -, hZF, hkF, hH, hE₁₃, hkn, hkd, hks, hcr⟩ := H₂
    (Γ := hypercubicNeighbours L D) h4 hq links_mem_connectedLinks_hypercubicSquares ha hθ hθ₂ hβ
  set Q := bandCut dE (a * (4 * c)) with hQ
  obtain ⟨hΦ, ht, hHΦ⟩ := exists_hopping_matrix hTs hZ hk hH hkF huF hu hQu huc
  -- the span
  have hΦcard : Module.finrank ℂ (Submodule.span ℂ (Set.range fun i ↦ Z (u i))) = m := by
    rw [finrank_span_eq_card hΦ.linearIndependent, hIm]
  have : FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun i ↦ Z (u i))) :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  have hE₁ : |level F dE B 0 - E₁| ≤ K₂ * θ := by
    refine hE₁₃.trans (mul_le_mul_of_nonneg_left ?_ hK₂.le)
    have h1 : θ ^ 3 / a ^ 2 = (θ / a) ^ 2 * θ := by field_simp
    rw [h1]
    exact mul_le_of_le_one_left hθ.le (pow_le_one₀ hθa hθa1)
  have hE₁' := abs_le.1 hE₁
  have hθ0 : E 0 = level F dE B 0 := rfl
  have hKθS : 2 * (K₂ * θ) + K₁ * (θ / a) * (a * (4 * c + g)) = S * θ := by
    rw [hS]
    field_simp
  have hspan := eq_span_of_gap (E := E) (ε := E₁ + a * (4 * c)) (r := K₂ * θ) hTs hΨK hΨ hΨE hγ
    (Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact hZF _ (huF i))) hΦcard
    (fun v hv ↦ exists_energy_of_mem_span hTs hZ hk hH hkF huF hu hQu huc hkn hv) (by positivity)
    (by
      have h1 : 0 ≤ K₁ * (θ / a) * (a * (4 * c + g)) := by positivity
      have h2 : a * g ≤ a * (4 * c) := mul_le_mul_of_nonneg_left (by linarith) ha.le
      linarith)
    (by
      have h1 : (1 - K₁ * (θ / a)) * (a * (4 * c + g)) =
          a * (4 * c) + a * g - K₁ * (θ / a) * (a * (4 * c + g)) := by ring
      rw [h1]
      linarith)
  -- the diagonal elements
  have hdiag : ∀ i j, ⟪u i, k (u j)⟫_ℂ - (if i = j then ((E 0 + 4 * a * c : ℝ) : ℂ) else 0) =
      ⟪u i, (k - ((E₁ + a * (4 * c) : ℝ) : ℂ) • Q) (u j)⟫_ℂ +
        if i = j then ((E₁ - E 0 : ℝ) : ℂ) else 0 := fun i j ↦ by
    change ⟪u i, k (u j)⟫_ℂ - _ = ⟪u i, k (u j) - ((E₁ + a * (4 * c) : ℝ) : ℂ) • Q (u j)⟫_ℂ + _
    rw [hQu, inner_sub_right, inner_smul_right, orthonormal_iff_ite.1 hu i j]
    split_ifs
    · push_cast
      ring
    · ring
  refine ⟨Ψ, E, fun i ↦ Z (u i), _, hΨK, hΨ, hΨE,
    fun k hk ↦ (hEk k hk).trans (mul_le_mul_of_nonneg_right hK₁K (by positivity)),
    fun w hw z hz hwΨ ↦ (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)).trans (hγ w hw z hz hwΨ),
    fun i ↦ hZF _ (huF i), hΦ, hspan, hHΦ, ht, fun i j ↦ ?_, fun i j ↦ ?_, ?_⟩
  · have h1 : 0 < a * (4 * c + g) := by positivity
    gcongr
  · -- the decay
    have h1 := hkd _ _ (u i) (u j) (hexc i) (hexc j)
    rw [hu.1, hu.1, mul_one, mul_one] at h1
    set δ : ℝ := ((hypercubicNeighbours L D).dist (pl i).1 (pl j).1 : ℝ) with hδ
    have h2 := exp_coverSize_le (pl i) (pl j)
    rw [← hδ] at h2
    have h3 := hdiag i j
    have h5 : ‖(if i = j then ((E₁ - E 0 : ℝ) : ℂ) else 0)‖ ≤ K₂ * θ * Real.exp (-(δ / 2)) := by
      split_ifs with hij
      · have h6 : δ = 0 := by rw [hδ, hij, SimpleGraph.dist_self, Nat.cast_zero]
        rw [h6, zero_div, neg_zero, Real.exp_zero, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_sub_comm]
        exact hE₁
      · rw [norm_zero]
        positivity
    change ‖⟪u i, k (u j)⟫_ℂ - _‖ ≤ _
    rw [h3]
    refine (norm_add_le _ _).trans ((add_le_add (h1.trans
      (mul_le_mul_of_nonneg_left h2 (by positivity))) h5).trans ?_)
    have h6 : K * θ * Real.exp (-(δ / 2)) = K₁ * θ * Real.exp (-(δ / 2)) +
        (K₂ * θ * (Real.exp (3 / 2) * Real.exp (-(δ / 2))) + K₂ * θ * Real.exp (-(δ / 2))) := by
      rw [hK]
      ring
    rw [h6]
    exact le_add_of_nonneg_left (by positivity)
  · -- the second order
    have hud : ∀ i x, u i x ≠ 0 → dE x = a * (4 * c) := fun i x hx ↦ by
      by_contra h
      refine hx ?_
      rw [← hQu i, hQ, bandCut_apply, ite_eq_right h]
    have h1 := hks _ _ (u i) (u j) (fun x hx ↦ ⟨hud i x hx, hexc i x hx⟩)
      fun x hx ↦ ⟨hud j x hx, hexc j x hx⟩
    rw [hu.1, hu.1, mul_one, mul_one] at h1
    set δ : ℝ := ((hypercubicNeighbours L D).dist (pl i).1 (pl j).1 : ℝ) with hδ
    have h2 := exp_coverSize_le (pl i) (pl j)
    rw [← hδ] at h2
    have h0 : 0 ≤ θ ^ 3 / a ^ 2 := by positivity
    have h5 : ‖(if i = j then ((E₁ - E 0 : ℝ) : ℂ) else 0)‖ ≤
        K₂ * (θ ^ 3 / a ^ 2) * Real.exp (-(δ / 2)) := by
      split_ifs with hij
      · have h6 : δ = 0 := by rw [hδ, hij, SimpleGraph.dist_self, Nat.cast_zero]
        rw [h6, zero_div, neg_zero, Real.exp_zero, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_sub_comm]
        exact hE₁₃
      · rw [norm_zero]
        positivity
    change ‖⟪u i, k (u j)⟫_ℂ - _ - _‖ ≤ _
    rw [hdiag, add_sub_right_comm]
    refine (norm_add_le _ _).trans ((add_le_add (h1.trans
      (mul_le_mul_of_nonneg_left h2 (by positivity))) h5).trans ?_)
    have h6 : K * (θ ^ 3 / a ^ 2) * Real.exp (-(δ / 2)) =
        K₁ * (θ ^ 3 / a ^ 2) * Real.exp (-(δ / 2)) +
          (K₂ * (θ ^ 3 / a ^ 2) * (Real.exp (3 / 2) * Real.exp (-(δ / 2))) +
            K₂ * (θ ^ 3 / a ^ 2) * Real.exp (-(δ / 2))) := by
      rw [hK]
      ring
    rw [h6]
    exact le_add_of_nonneg_left (by positivity)
  · -- the created states
    obtain ⟨ζ, hζ, hζ', H'⟩ := hcr (Ψ 0) (hΨ.1 0) (hΨE 0)
    refine ⟨ζ, hζ, hζ', fun p z hz i ↦ (H' p z hz _ (u i) (hQu i) (hexc i)).trans ?_⟩
    rw [hu.1, mul_one]
    have h1 := dist_lt_coverSize_links p (pl i)
    have h2 : K₂ ≤ K := by
      rw [hK]
      have h3 : 1 ≤ Real.exp (3 / 2) + 1 := le_add_of_nonneg_left (Real.exp_pos _).le
      nlinarith
    refine mul_le_mul (mul_le_mul_of_nonneg_right h2 hθa) (Real.exp_le_exp.2 ?_)
      (Real.exp_pos _).le (by positivity)
    linarith

/-- The magnetic energy is linear in the coupling, over the real numbers. -/
theorem IsLinkBasis.magneticOperator_ofReal_mul {κ : Type*} {b : Module.Basis κ ℂ (Space D₀)}
    {ev : κ → ℝ} {o : κ} {c : ℝ} (hb : IsLinkBasis μ hD hU T b ev o c) {E : Type*} [DecidableEq E]
    (s : ℝ) (β : ℂ) (l : List (E × Bool)) :
    hb.magneticOperator ((s : ℂ) * β) l = (s : ℂ) • hb.magneticOperator β l := by
  rw [IsLinkBasis.magneticOperator, IsLinkBasis.magneticOperator, star_mul', Complex.star_def,
    Complex.conj_ofReal, smul_add, smul_smul, smul_smul]

open Classical in
/-- **The size of the second order.** In the setting of `LGT.YangMills.exists_glueball_frame` the
second order of perturbation theory for `u_i` and `u_j`, without the first order
`LGT.PatternGap.firstForm`, is at most `K (θ² / a) e^{-dist(i, j) / 2}`. No smallness of `θ / a` is
needed, since it is quadratic in the couplings. -/
theorem exists_secondForm_sub_bound [Nonempty n] (hc : 0 < c) (hR : IsIrrepBasis R b)
    (hb : IsLinkBasis μ hD hU T b (fun x ↦ C x.1) o c) (hℓ : IsIrrepLabel b C ℓ o.1 c M)
    (hO : IsTrivialIrrep R o.1) (hfin : ∀ r, {k : Σ J, d J × d J | C k.1 ≤ r}.Finite)
    {A A' : ι} (hA : IsConjugate R A A') {g : ℝ} (hg0 : 0 < g) (hg : g ≤ c)
    (hgap : ∀ J, C J < c + g → J = o.1 ∨ J = A ∨ J = A') (hCA : C A = c) (hCA' : C A' = c)
    (D : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ {L : ℕ} [NeZero L] {β : PlaquetteIndex L D → ℂ} {a θ : ℝ}
      {m : ℕ}, 5 ≤ L → 0 < a → 0 < θ → (∀ p, ‖β p‖ ≤ θ) →
      m = Fintype.card (PlaquetteIndex L D) * ({A, A'} : Finset ι).card →
      ∀ {I : Type*} [Fintype I] {pl : I → PlaquetteIndex L D}
        {u : I → ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J)}, Fintype.card I = m →
      (∀ i, u i ∈ invariantLinks b (hypercubicTorus L D)) → Orthonormal ℂ u →
      (∀ i, bandCut (fun x ↦ ∑ e, a * C (x e).1) (a * (4 * c)) (u i) = u i) →
      (∀ i x, u i x ≠ 0 →
        excitedSites (fun _ ↦ o) x = (hypercubicSquares L D (pl i)).2.links) →
      (∀ w ∈ invariantLinks b (hypercubicTorus L D),
        bandCut (fun x ↦ ∑ e, a * C (x e).1) (a * (4 * c)) w = w → (∀ i, ⟪u i, w⟫_ℂ = 0) → w = 0) →
      ∀ i j, ‖secondForm (fun x ↦ ∑ e, a * C (x e).1) (a * (4 * c))
          (∑ p, hb.magneticOperator (β p) (hypercubicSquares L D p).2.steps) (fun _ ↦ o)
            (u i) (u j) -
          firstForm (∑ p, hb.magneticOperator (β p) (hypercubicSquares L D p).2.steps) (fun _ ↦ o)
            (u i) (u j)‖ ≤
        K * (θ ^ 2 / a) * Real.exp (-((hypercubicNeighbours L D).dist (pl i).1 (pl j).1 / 2)) := by
  obtain ⟨x₁, K₁, hx₁, hK₁, H⟩ :=
    exists_glueball_frame hc hR hb hℓ hO hfin hA hg0 hg hgap hCA hCA' D
  refine ⟨K₁ * (x₁ + x₁ ^ 3) / x₁ ^ 2, by positivity, ?_⟩
  intro L _ β a θ m hL ha hθ hβ hm I _ pl u hIm huF hu hQu hexc huc i j
  -- the couplings that are as large as allowed
  set s : ℝ := x₁ * a / θ with hs
  have hs0 : 0 < s := by positivity
  set e := Real.exp (-((hypercubicNeighbours L D).dist (pl i).1 (pl j).1 / 2)) with he
  set z := secondForm (fun x ↦ ∑ e, a * C (x e).1) (a * (4 * c))
    (∑ p, hb.magneticOperator (β p) (hypercubicSquares L D p).2.steps) (fun _ ↦ o) (u i) (u j)
  set f := firstForm (∑ p, hb.magneticOperator (β p) (hypercubicSquares L D p).2.steps)
    (fun _ ↦ o) (u i) (u j)
  -- the estimate for both signs
  have key : ∀ s' : ℝ, |s'| = s → ‖(s' : ℂ) * f + (s' : ℂ) ^ 2 * (z - f)‖ ≤
      K₁ * (x₁ * a) * e + K₁ * ((x₁ * a) ^ 3 / a ^ 2) * e := fun s' hs' ↦ by
    obtain ⟨-, E, -, t, -, -, -, -, -, -, -, -, -, -, ht, ht2, -⟩ :=
      H (β := fun p ↦ (s' : ℂ) * β p) (θ := x₁ * a) hL ha (by positivity) le_rfl (fun p ↦ by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hs']
        calc s * ‖β p‖ ≤ s * θ := mul_le_mul_of_nonneg_left (hβ p) hs0.le
          _ = x₁ * a := by rw [hs]; field_simp) hm hIm huF hu hQu hexc huc
    have hB : ∑ p, hb.magneticOperator ((s' : ℂ) * β p) (hypercubicSquares L D p).2.steps =
        (s' : ℂ) • ∑ p, hb.magneticOperator (β p) (hypercubicSquares L D p).2.steps := by
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun p _ ↦ hb.magneticOperator_ofReal_mul _ _ _
    have h3 := ht i j
    have h4 := ht2 i j
    rw [hB, secondForm_smul] at h4
    refine le_trans (le_trans (le_of_eq ?_) (norm_sub_le _ _)) (add_le_add h3 h4)
    rw [sub_sub_cancel]
  have h1 := key s (abs_of_pos hs0)
  have h2 := key (-s) (by rw [abs_neg, abs_of_pos hs0])
  have h5 : ‖(2 : ℂ) * ((s : ℂ) ^ 2 * (z - f))‖ ≤
      2 * (K₁ * (x₁ * a) * e + K₁ * ((x₁ * a) ^ 3 / a ^ 2) * e) := by
    refine (le_of_eq (congrArg norm ?_)).trans ((norm_add_le _ _).trans
      ((add_le_add h1 h2).trans (le_of_eq (two_mul _).symm)))
    push_cast
    ring
  rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hs0.le,
    Complex.norm_ofNat] at h5
  have h6 : ‖z - f‖ ≤ (K₁ * (x₁ * a) * e + K₁ * ((x₁ * a) ^ 3 / a ^ 2) * e) / s ^ 2 := by
    rw [le_div_iff₀ (by positivity), mul_comm]
    linarith
  refine h6.trans (le_of_eq ?_)
  rw [hs]
  field_simp

open Classical in
/-- **The band of glueballs as the space of one particle.** Let `b` be an orthonormal basis of
matrix elements of the irreducible representations of the compact group with the electric energies
`C(J)`, finitely many below every bound, let the least energy `c > 0` of a nontrivial representation
belong to `A` and its complex conjugate `A'` only, and let the others have at least `c + g`,
`0 < g ≤ c`. There are `x₀, K > 0` that depend on the group and on the dimension `D` only, with the
following property. On the hypercubic torus of period `L ≥ 5` let `0 < a`,
`|β_p| ≤ θ ≤ x₀ a`, `0 < θ`, and let `m` be the number of the plaquettes times that of `{A, A'}`.
Then there are orthonormal gauge-invariant eigenvectors `Ψ_0, …, Ψ_m` of
`H = a Σ_e E_e² + Σ_p (β_p tr U_p + h.c.)` with eigenvalues `E_0, …, E_m`, and orthonormal
gauge-invariant states `Φ_i`, labelled by the pairs of a plaquette and a member of `{A, A'}`, with a
Hermitian matrix `t`, such that

* `|E_k - E_0 - 4 a c| ≤ K (θ / a) 4 a c` for `k ≥ 1`;
* the energy of the gauge-invariant states orthogonal to all `Ψ_k` is at least
  `E_0 + (1 - K θ / a) a (4 c + g)`;
* the `Φ_i` span the same space as `Ψ_1, …, Ψ_m`;
* `H Φ_j = Σ_i t_{ij} Φ_i`;
* `|t_{ij} - (E_0 + 4 a c) δ_{ij}| ≤ K θ e^{-dist(i, j) / 2}`, with the distance of the base points
  of the plaquettes in the maximum norm on the torus. -/
theorem exists_glueball_basis [Nonempty n] (hc : 0 < c) (hR : IsIrrepBasis R b)
    (hb : IsLinkBasis μ hD hU T b (fun x ↦ C x.1) o c) (hℓ : IsIrrepLabel b C ℓ o.1 c M)
    (hO : IsTrivialIrrep R o.1) (hfin : ∀ r, {k : Σ J, d J × d J | C k.1 ≤ r}.Finite)
    {A A' : ι} (hA : IsConjugate R A A') {g : ℝ} (hg0 : 0 < g) (hg : g ≤ c)
    (hgap : ∀ J, C J < c + g → J = o.1 ∨ J = A ∨ J = A') (hCA : C A = c) (hCA' : C A' = c)
    (D : ℕ) :
    ∃ x₀ K : ℝ, 0 < x₀ ∧ 0 < K ∧ ∀ {L : ℕ} [NeZero L] {β : PlaquetteIndex L D → ℂ} {a θ : ℝ}
      {m : ℕ}, 5 ≤ L → 0 < a → 0 < θ → θ ≤ x₀ * a → (∀ p, ‖β p‖ ≤ θ) →
      m = Fintype.card (PlaquetteIndex L D) * ({A, A'} : Finset ι).card →
      ∃ (Ψ : Fin (m + 1) → ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J))
        (E : Fin (m + 1) → ℝ)
        (Φ : PlaquetteIndex L D × ({A, A'} : Finset ι) →
          ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J))
        (t : Matrix (PlaquetteIndex L D × ({A, A'} : Finset ι))
          (PlaquetteIndex L D × ({A, A'} : Finset ι)) ℂ),
        (∀ k, Ψ k ∈ invariantLinks b (hypercubicTorus L D)) ∧ Orthonormal ℂ Ψ ∧
        (∀ k x, ((∑ e, a * C (x e).1 : ℝ) : ℂ) * Ψ k x +
          (∑ p, hb.magneticOperator (β p) (hypercubicSquares L D p).2.steps) (Ψ k) x =
            E k * Ψ k x) ∧
        (∀ k, k ≠ 0 → |E k - E 0 - 4 * a * c| ≤ K * (θ / a) * (4 * a * c)) ∧
        (∀ w ∈ invariantLinks b (hypercubicTorus L D),
          ∀ z : ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J),
          (∀ x, z x = ((∑ e, a * C (x e).1 : ℝ) : ℂ) * w x +
            (∑ p, hb.magneticOperator (β p) (hypercubicSquares L D p).2.steps) w x) →
          (∀ k, ⟪Ψ k, w⟫_ℂ = 0) →
            (E 0 + (1 - K * (θ / a)) * (a * (4 * c + g))) * ‖w‖ ^ 2 ≤ (⟪w, z⟫_ℂ).re) ∧
        (∀ i, Φ i ∈ invariantLinks b (hypercubicTorus L D)) ∧ Orthonormal ℂ Φ ∧
        Submodule.span ℂ (Set.range Φ) =
          Submodule.span ℂ (Set.range fun k : Fin m ↦ Ψ k.succ) ∧
        (∀ j x, ((∑ e, a * C (x e).1 : ℝ) : ℂ) * Φ j x +
          (∑ p, hb.magneticOperator (β p) (hypercubicSquares L D p).2.steps) (Φ j) x =
            ∑ i, t i j * Φ i x) ∧ t.IsHermitian ∧
        ∀ i j, ‖t i j - if i = j then ((E 0 + 4 * a * c : ℝ) : ℂ) else 0‖ ≤
          K * θ * Real.exp (-((hypercubicNeighbours L D).dist i.1.1 j.1.1 / 2)) := by
  obtain ⟨x₀, K, hx₀, hK, H⟩ := exists_glueball_frame hc hR hb hℓ hO hfin hA hg0 hg hgap hCA hCA' D
  refine ⟨x₀, K, hx₀, hK, ?_⟩
  intro L _ β a θ m hL ha hθ hθx hβ hm
  obtain ⟨u, huF, hu, hux, huw⟩ :=
    exists_plaquette_states (L := L) (D := D) hL hb hR hO hA hc hg hgap hCA hCA' ha
  obtain ⟨Ψ, E, Φ, t, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, -, -⟩ :=
    H hL ha hθ hθx hβ hm (pl := Prod.fst) (u := u)
      (by rw [hm, Fintype.card_prod, Fintype.card_coe]) huF hu
      (fun i ↦ lp.ext (funext fun x ↦ by
        rw [bandCut_apply]
        split_ifs with h
        · rfl
        · by_contra h0
          exact h ((hux i x (Ne.symm h0)).1.trans (by ring))))
      (fun i x hx ↦ Finset.ext fun e ↦ by rw [mem_excitedSites, (hux i x hx).2 e])
      fun w hw hQw hwu ↦ eq_zero_of_bandCut_eq hb.ev_vacuum hc hg0 ha hQw (huw w hw hwu)
  exact ⟨Ψ, E, Φ, t, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, fun i j ↦ by convert h11 i j⟩

end YangMills

end LGT

end
