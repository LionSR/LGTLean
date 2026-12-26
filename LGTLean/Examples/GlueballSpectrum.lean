/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.GlueballInfiniteDispersion
import LGTLean.Models.YangMills.GaugeInvariantLoops
import LGTLean.Net.ApproximateEigenvector
import LGTLean.Reduction.WavePacket

/-!
# The glueball in the spectrum of the Hamiltonian of the infinite lattice

For `SU(2)` in two dimensions at strong coupling let `F(k)` be the dispersion relation of the
glueball in infinite volume (`LGTLean/Examples/GlueballInfiniteDispersion.lean`), and let `H` be the
Hamiltonian of the infinite lattice, the generator of the dynamics in the Hilbert space of the
vacuum `Ω`. The gauge-invariant sector is the closed span of the vectors `X Ω` with gauge-invariant
quasi-local operators `X`. For every real momentum `k` the energy `F(k)` is in the spectrum of the
restriction of `H` to this sector
(`LGT.YangMills.IsLinkBasis.IsInfiniteDispersion.mem_spectrumSet_gaugeInvariantFlow`), and so in the
spectrum of `H` (`LGT.YangMills.IsLinkBasis.IsInfiniteDispersion.mem_spectrumSet`).
`LGT.YangMills.exists_glueball_dispersion_infinite` collects the results.

*Proof.* Let `g_x` be the projection on the band of the state `tr U_p Ψ_0`, `p` the plaquette at
`x`, on a torus. The wave packet `w = ∑_x e^{i k₀ · x} g_x` over a box with `N²` points has a norm
of at least `N / 3`, and `‖(H - E_0 - F(k₀)) w‖² ≤ B (ε N² + 4 C N)` with constants that do not
depend on the period of the torus, since the energies of the band are close to `F(k)` and `F` is
continuous (`LGT.norm_wavePacket_sq_le`). For large `N` this is an approximate eigenvector. The box
is fixed, so `w` is approximated by a local operator on the ground state, uniformly in the period,
and the Hamiltonian of the infinite lattice has an approximate eigenvector as well
(`LGT.YangMills.exists_mem_graph_of_projections`).

*Gauge invariance.* `g_x` is a limit of functions of `H` applied to `tr U_p Ψ_0`. The vector `tr U_p
Ω` is in the gauge-invariant sector, which the resolvents of `H` preserve, so the approximate
eigenvector can be chosen in the sector (`LGT.exists_mem_graph_of_limitFamilies`).

It is not proved here that `H` has no other spectrum near the values of `F` in the sector, or that
there is a one-particle subspace on which `H` is the multiplication by `F`.
-/

open Filter Matrix ManyBody MeasureTheory Topology LGT.CompactGroup LGT.FluxTail LGT.PatternGap
  LGT.ProductVacuum LGT.RepFunctions
open scoped InnerProductSpace lp TensorProduct

noncomputable section

namespace LGT

namespace YangMills

open MatterSites

section Band

variable [MeasurableSpace (specialUnitaryGroup (Fin 2) ℂ)]
  [BorelSpace (specialUnitaryGroup (Fin 2) ℂ)] {μ : Measure (specialUnitaryGroup (Fin 2) ℂ)}
  [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] {ι' : Type*} [Fintype ι']
  {T : ι' → lieAlgebra (specialUnitaryHom (Fin 2))} {κ : Type*}
  {b : Module.Basis κ ℂ (Space (specialUnitaryHom (Fin 2)))} {ev : κ → ℝ} {o : κ} {c : ℝ}
  {hb : IsLinkBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup T b ev o c}
  {β : ℂ} {a θ K g : ℝ} {L : ℕ} [NeZero L] {m : ℕ}
  {Ψ : Fin (m + 1) → ConfigL2 ((Fin 2 → ZMod L) × Fin 2) κ} {E : Fin (m + 1) → ℝ}
  {Φ : PlaquetteIndex L 2 → ConfigL2 ((Fin 2 → ZMod L) × Fin 2) κ}
  {t : Matrix (PlaquetteIndex L 2) (PlaquetteIndex L 2) ℂ} {lam : (Fin 2 → ZMod L) → ℂ}
  {g' y : PlaquetteIndex L 2 → ConfigL2 ((Fin 2 → ZMod L) × Fin 2) κ}

omit [MeasurableSpace (specialUnitaryGroup (Fin 2) ℂ)]
  [BorelSpace (specialUnitaryGroup (Fin 2) ℂ)] in
/-- The norms of the combinations of the projections, from their scalar products. -/
theorem norm_sum_projections_sq_mem [Fact (1 < L)] {ζ : ℂ} {η : ℝ} (hη : 0 ≤ η)
    (hζ : 1 / 2 ≤ ‖ζ‖) (hn : ∀ p, ‖g' p‖ ≤ 2) (hηN : η * distanceSum 2 (1 / 8) ≤ 1 / 8)
    (h1 : ∀ p q : PlaquetteIndex L 2,
      ‖⟪g' p, g' q⟫_ℂ - if p = q then ((‖ζ‖ ^ 2 : ℝ) : ℂ) else 0‖ ≤
        η * Real.exp (-(1 / 4 * (hypercubicNeighbours L 2).dist p.1 q.1)))
    (v : Fin 2 → ZMod L) (φ : (Fin 2 → ZMod L) → ℂ) :
    1 / 8 * ∑ x, ‖φ x‖ ^ 2 ≤ ‖∑ x, φ x • g' (x + v, squareDirections)‖ ^ 2 ∧
      ‖∑ x, φ x • g' (x + v, squareDirections)‖ ^ 2 ≤ (5 + η) * ∑ x, ‖φ x‖ ^ 2 := by
  classical
  have h2 := abs_norm_sum_sq_sub_le (g := fun x ↦ g' (x + v, squareDirections))
    (z := ‖ζ‖ ^ 2) (N := 1 / 8)
    (k := fun x x' ↦ η * Real.exp (-(1 / 8 * (hypercubicNeighbours L 2).dist x x')))
    (fun x x' ↦ by
      have h3 := h1 (x + v, squareDirections) (x' + v, squareDirections)
      simp only [Prod.mk.injEq, and_true, add_left_inj, dist_hypercubicNeighbours_add] at h3
      refine h3.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hη)
      have : (0 : ℝ) ≤ (hypercubicNeighbours L 2).dist x x' := Nat.cast_nonneg _
      linarith)
    (fun x x' ↦ by rw [SimpleGraph.dist_comm]) (fun x ↦ by
      rw [← Finset.mul_sum]
      exact (mul_le_mul_of_nonneg_left (sum_exp_neg_dist_le (by norm_num) x) hη).trans hηN) φ
  have h4 : ‖ζ‖ ^ 2 ≤ 4 + η := by
    have h5 := h1 (0, squareDirections) (0, squareDirections)
    rw [ite_eq_left rfl, SimpleGraph.dist_self, Nat.cast_zero, mul_zero, neg_zero, Real.exp_zero,
      mul_one, norm_sub_rev] at h5
    have h6 := norm_le_norm_add_norm_sub' ((‖ζ‖ ^ 2 : ℝ) : ℂ)
      ⟪g' (0, squareDirections), g' (0, squareDirections)⟫_ℂ
    have h7 := (norm_inner_le_norm (𝕜 := ℂ) (g' (0, squareDirections))
      (g' (0, squareDirections))).trans
        (mul_le_mul (hn _) (hn _) (norm_nonneg _) zero_le_two)
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h6
    linarith
  have h8 : 0 ≤ ∑ x, ‖φ x‖ ^ 2 := by positivity
  have h9 : 1 / 4 ≤ ‖ζ‖ ^ 2 := by nlinarith
  obtain ⟨h10, h11⟩ := abs_le.1 h2
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right h9 h8]
  · nlinarith [mul_le_mul_of_nonneg_right h4 h8]

/-- **A wave packet of glueballs on the torus**, with an error that does not depend on the
period. -/
theorem IsLinkBasis.IsGlueballBand.norm_packet_sq_le
    (h : hb.IsGlueballBand (fun _ ↦ β) a θ K g Ψ E Φ t lam)
    (hg' : ∀ p, g' p ∈ Submodule.span ℂ (Set.range Φ))
    (hgo : ∀ p, ∀ w ∈ Submodule.span ℂ (Set.range Φ),
      ⟪w, hb.loopOperator (orientedSteps p false) (Ψ 0) - g' p⟫_ℂ = 0)
    (hgy : ∀ p k, y p k = ((∑ e, a * ev (k e) : ℝ) : ℂ) * g' p k +
      (∑ p : PlaquetteIndex L 2,
        hb.magneticOperator β (hypercubicSquares L 2 p).2.steps) (g' p) k -
          ((E 0 + 3 * a : ℝ) : ℂ) * g' p k) (v : Fin 2 → ZMod L) {B : ℝ}
    (hB : ∀ φ : (Fin 2 → ZMod L) → ℂ,
      ‖∑ x, φ x • g' (x + v, squareDirections)‖ ^ 2 ≤ B * ∑ x, ‖φ x‖ ^ 2) (hB0 : 0 ≤ B)
    {k₀ : Fin 2 → ℝ} {z : ℂ} {ε C : ℝ} (hC : 0 ≤ C)
    (he : ∀ k : Fin 2 → ℝ, IsTorusMomentum L (fun μ ↦ k μ) →
      ‖glueballEnergy t (fun μ ↦ k μ) - ((E 0 + 3 * a : ℝ) : ℂ) - z‖ ^ 2 ≤
        ε + C * ∑ μ, ‖Complex.exp (Complex.I * k μ) - Complex.exp (Complex.I * k₀ μ)‖ ^ 2)
    {N : ℕ} (hN : N < L) :
    ‖∑ x, boxPacket N (fun μ ↦ Complex.exp (Complex.I * k₀ μ)) x •
      (y (x + v, squareDirections) - z • g' (x + v, squareDirections))‖ ^ 2 ≤
        B * (ε * N ^ 2 + C * (4 * N)) := by
  classical
  have hω : ∀ μ, ‖Complex.exp (Complex.I * k₀ μ)‖ = 1 := fun μ ↦ by
    rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  have hmom : ∀ χ : AddChar (Fin 2 → ZMod L) ℂ, ∃ k : Fin 2 → ℝ,
      ∀ μ, χ (Pi.single μ 1) = Complex.exp (Complex.I * k μ) := fun χ ↦ by
    refine ⟨fun μ ↦ (χ (Pi.single μ 1)).arg, fun μ ↦ ?_⟩
    have h1 := Complex.norm_mul_exp_arg_mul_I (χ (Pi.single μ 1))
    rw [AddChar.norm_apply, Complex.ofReal_one, one_mul, mul_comm] at h1
    exact h1.symm
  choose k hk using hmom
  have hsh : ∀ (χ : AddChar (Fin 2 → ZMod L) ℂ)
      (f : PlaquetteIndex L 2 → ConfigL2 ((Fin 2 → ZMod L) × Fin 2) κ),
      ∑ x, χ x • f (x + v, squareDirections) = χ (-v) • ∑ x, χ x • f (x, squareDirections) :=
    fun χ f ↦ by
      rw [← Equiv.sum_comp (Equiv.addRight v) fun x ↦ χ x • f (x, squareDirections),
        Finset.smul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Equiv.coe_addRight, smul_smul, ← AddChar.map_add_eq_mul]
      congr 2
      change x = -v + (x + v)
      rw [add_comm x v, neg_add_cancel_left]
  have h1 := norm_wavePacket_sq_le (g := fun x ↦ g' (x + v, squareDirections))
    (y := fun x ↦ y (x + v, squareDirections)) (B := B)
    (e := fun χ ↦ glueballEnergy t (fun μ ↦ k χ μ) - ((E 0 + 3 * a : ℝ) : ℂ))
    (fun w x x' ↦ by
      rw [add_right_comm x w v, add_right_comm x' w v]
      exact h.inner_projection_shift hg' hgo w (x + v) (x' + v)) hB
    (fun χ ↦ by
      rw [hsh, hsh, h.sum_smul_eq hg' hgo hgy (hk χ), smul_comm]) (z := z) (ε := ε) (C := C)
    (v := fun μ : Fin 2 ↦ Pi.single μ 1) (ω := fun μ ↦ Complex.exp (Complex.I * k₀ μ))
    (fun χ ↦ by simpa only [hk χ] using he (k χ) ⟨χ, hk χ⟩)
    (boxPacket N fun μ ↦ Complex.exp (Complex.I * k₀ μ))
  refine h1.trans (mul_le_mul_of_nonneg_left (add_le_add (le_of_eq ?_)
    (mul_le_mul_of_nonneg_left ?_ hC)) hB0)
  · rw [sum_norm_boxPacket_sq hN.le hω]
  · refine (Finset.sum_le_sum fun μ _ ↦ sum_norm_boxPacket_sub_sq_le hN hω μ).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
    linarith

omit [MeasurableSpace (specialUnitaryGroup (Fin 2) ℂ)]
  [BorelSpace (specialUnitaryGroup (Fin 2) ℂ)] in
/-- The square of a sum of a small number and of a number with a given bound. -/
private theorem norm_add_sq_le {p q : ℂ} {δ ε S : ℝ} (hp : ‖p‖ ≤ δ) (hδ : δ ^ 2 ≤ ε / 4)
    (hq : ‖q‖ ^ 2 ≤ ε / 4 + S) : ‖p + q‖ ^ 2 ≤ ε + 2 * S := by
  have h4 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le p q) 2
  have h5 := pow_le_pow_left₀ (norm_nonneg _) hp 2
  nlinarith [sq_nonneg (‖p‖ - ‖q‖)]

/-- **The norms of a wave packet and of its image** under `H - E_0 - F(k₀)`, as sums with `N²`
terms, on a torus whose dispersion relation is close to `F`. -/
theorem IsLinkBasis.IsGlueballBand.packet_bounds (hL : 5 ≤ L)
    (h : hb.IsGlueballBand (fun _ ↦ β) a θ K g Ψ E Φ t lam)
    (hg' : ∀ p, g' p ∈ Submodule.span ℂ (Set.range Φ))
    (hgo : ∀ p, ∀ w ∈ Submodule.span ℂ (Set.range Φ),
      ⟪w, hb.loopOperator (orientedSteps p false) (Ψ 0) - g' p⟫_ℂ = 0)
    (hgy : ∀ p k, y p k = ((∑ e, a * ev (k e) : ℝ) : ℂ) * g' p k +
      (∑ p : PlaquetteIndex L 2,
        hb.magneticOperator β (hypercubicSquares L 2 p).2.steps) (g' p) k -
          ((E 0 + 3 * a : ℝ) : ℂ) * g' p k) {ζ : ℂ} {η : ℝ} (hη : 0 ≤ η) (hζ : 1 / 2 ≤ ‖ζ‖)
    (hηN : η * distanceSum 2 (1 / 8) ≤ 1 / 8)
    (h1 : ∀ p q : PlaquetteIndex L 2,
      ‖⟪g' p, g' q⟫_ℂ - if p = q then ((‖ζ‖ ^ 2 : ℝ) : ℂ) else 0‖ ≤
        η * Real.exp (-(1 / 4 * (hypercubicNeighbours L 2).dist p.1 q.1)))
    {F : (Fin 2 → ℝ) → ℂ} {k₀ : Fin 2 → ℝ} {z δ ε₂ C₁ κ' : ℝ} (hz : F k₀ = z) (hC₁ : 0 ≤ C₁)
    (hδ : δ ^ 2 ≤ ε₂ / 4)
    (hF : ∀ k, ‖F k - F k₀‖ ^ 2 ≤ ε₂ / 4 +
      C₁ * ∑ μ, ‖Complex.exp (Complex.I * k μ) - Complex.exp (Complex.I * k₀ μ)‖ ^ 2)
    (hlim : ∀ k : Fin 2 → ℝ, IsTorusMomentum L (fun μ ↦ k μ) →
      ‖glueballEnergy t (fun μ ↦ k μ) - (E 0 : ℂ) - F k‖ ≤ δ) {N : ℕ} (hN : N < L)
    (hκ : 0 ≤ κ') (hNκ : (5 + η) * (ε₂ * N ^ 2 + 2 * C₁ * (4 * N)) ≤ (κ' * N) ^ 2) :
    (N : ℝ) / 3 ≤ ‖∑ x : Fin 2 → Fin N, (∏ μ, Complex.exp (Complex.I * k₀ μ) ^ (x μ).val) •
        g' (torusPoint L fun μ ↦ ((x μ).val : ℤ), squareDirections)‖ ∧
      ‖∑ x : Fin 2 → Fin N, (∏ μ, Complex.exp (Complex.I * k₀ μ) ^ (x μ).val) •
        (y (torusPoint L fun μ ↦ ((x μ).val : ℤ), squareDirections) - ((z - 3 * a : ℝ) : ℂ) •
          g' (torusPoint L fun μ ↦ ((x μ).val : ℤ), squareDirections))‖ ≤ κ' * N := by
  have : Fact (1 < L) := ⟨by omega⟩
  have hω : ∀ μ, ‖Complex.exp (Complex.I * k₀ μ)‖ = 1 := fun μ ↦ by
    rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  have hbd := norm_sum_projections_sq_mem (g' := g') hη hζ
    (IsLinkBasis.norm_projection_le (hb := hb) (h.orthonormal.norm_eq_one 0) hg' hgo) hηN h1
    (torusPoint L 0)
  have hpt : ∀ x : Fin 2 → Fin N, (fun μ ↦ ((x μ).val : ZMod L)) + torusPoint L 0 =
      torusPoint L fun μ ↦ ((x μ).val : ℤ) := fun x ↦ by
    funext μ
    simp [torusPoint, sub_eq_add_neg]
  have hsum : ∀ f : (Fin 2 → ZMod L) → ConfigL2 ((Fin 2 → ZMod L) × Fin 2) κ,
      ∑ x : Fin 2 → Fin N, (∏ μ, Complex.exp (Complex.I * k₀ μ) ^ (x μ).val) •
          f (torusPoint L fun μ ↦ ((x μ).val : ℤ)) =
        ∑ x, boxPacket N (fun μ ↦ Complex.exp (Complex.I * k₀ μ)) x •
          f (x + torusPoint L 0) := fun f ↦ by
    rw [sum_boxPacket_smul hN.le fun x ↦ f (x + torusPoint L 0)]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [hpt]
  constructor
  · rw [hsum fun x ↦ g' (x, squareDirections)]
    have h2 := (hbd (boxPacket N fun μ ↦ Complex.exp (Complex.I * k₀ μ))).1
    rw [sum_norm_boxPacket_sq hN.le hω] at h2
    refine (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).1 (le_trans ?_ h2)
    linarith [sq_nonneg (N : ℝ), show ((N : ℝ) / 3) ^ 2 = 1 / 9 * (N : ℝ) ^ 2 by ring]
  · rw [hsum fun x ↦ y (x, squareDirections) - ((z - 3 * a : ℝ) : ℂ) • g' (x, squareDirections)]
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
    refine (h.norm_packet_sq_le hg' hgo hgy (torusPoint L 0) (fun φ ↦ (hbd φ).2) (by positivity)
      (k₀ := k₀) (ε := ε₂) (C := 2 * C₁) (by positivity) (fun k hk ↦ ?_) hN).trans hNκ
    have h2 : glueballEnergy t (fun μ ↦ k μ) - ((E 0 + 3 * a : ℝ) : ℂ) - ((z - 3 * a : ℝ) : ℂ) =
        (glueballEnergy t (fun μ ↦ k μ) - (E 0 : ℂ) - F k) + (F k - F k₀) := by
      rw [hz]
      push_cast
      ring
    rw [h2, mul_assoc]
    exact norm_add_sq_le (hlim k hk) hδ (hF k)

end Band

/-- The constants of a wave packet: an energy resolution `ε₂` and a side length `N`. -/
private theorem exists_packet_constants {κ B : ℝ} (hκ : 0 < κ) (hB : 0 < B) : ∃ ε₂ > 0,
    ∀ C : ℝ, 0 ≤ C → ∃ N : ℕ, 0 < N ∧ B * (ε₂ * N ^ 2 + C * (4 * N)) ≤ (κ * N) ^ 2 := by
  refine ⟨κ ^ 2 / (2 * B), by positivity, fun C hC ↦ ⟨⌈8 * B * C / κ ^ 2⌉₊ + 1, Nat.succ_pos _, ?_⟩⟩
  set N : ℕ := ⌈8 * B * C / κ ^ 2⌉₊ + 1 with hN
  have h1 : 8 * B * C / κ ^ 2 ≤ N := by
    refine (Nat.le_ceil _).trans ?_
    rw [hN]
    push_cast
    linarith
  rw [div_le_iff₀ (by positivity)] at h1
  have h2 : B * (κ ^ 2 / (2 * B) * N ^ 2) = κ ^ 2 * N ^ 2 / 2 := by
    field_simp
  have h3 := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α := ℝ) N)
  rw [mul_add, h2]
  nlinarith

private theorem packet_arithmetic {κ ε N u w : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1 / 6)
    (hκ2 : κ ≤ ε / 12) (hN : 0 ≤ N) (hu : N / 3 - κ * N ≤ u) (hw : w ≤ κ * N + κ * N) :
    N / 6 ≤ u ∧ w ≤ ε * u := by
  have h1 : N / 6 ≤ u := by linarith [mul_le_mul_of_nonneg_right hκ1 hN]
  refine ⟨h1, ?_⟩
  have h2 := mul_le_mul_of_nonneg_left (show N ≤ 6 * u by linarith) hκ
  have h3 := mul_le_mul_of_nonneg_right hκ2 (show 0 ≤ u by linarith)
  linarith

section Limit

variable [MeasurableSpace (specialUnitaryGroup (Fin 2) ℂ)]
  [BorelSpace (specialUnitaryGroup (Fin 2) ℂ)] {μ : Measure (specialUnitaryGroup (Fin 2) ℂ)}
  [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] {ι' : Type*} [Fintype ι'] [DecidableEq ι']
  {T : ι' → lieAlgebra (specialUnitaryHom (Fin 2))} {c : ℝ} {β : ℂ} {a θ K g ρ : ℝ}
  {ι : Type*} {d : ι → Type*} [∀ J, Fintype (d J)]
  [∀ J, DecidableEq (d J)] {R : IrrepFamily (specialUnitaryGroup (Fin 2) ℂ) d}
  {b : Module.Basis (Σ J, d J × d J) ℂ (Space (specialUnitaryHom (Fin 2)))} {C : ι → ℝ}
  {o : Σ J, d J × d J}
  {hb : IsLinkBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup T b
    (fun k ↦ C k.1) o c}

/-- **Approximate eigenvectors of the infinite system** for the energy `F(k)` at a real momentum
`k`. They belong to every closed subspace `M` of the Hilbert space of the vacuum `Ω` that is invariant
under the dynamics and contains the vectors `tr U_p Ω`. -/
theorem IsLinkBasis.IsInfiniteDispersion.exists_approximate_eigenvector {K' : ℝ}
    {F : (Fin 2 → ℂ) → ℂ}
    (hF : hb.IsInfiniteDispersion β a θ K g K' F) (hR : IsIrrepBasis R b) (hT : IsColourBasis T)
    (hs : IsUniformStrongCoupling (Fintype.card (Fin 2)) 2 c a β ρ) (hg : 0 < g) (hK : 0 ≤ K)
    (hθ : 0 ≤ θ) (hsm : K * (θ / a) * (3 + g) ≤ g / 2) (hsm' : 4 * (K * θ) ≤ bandGap a g)
    (hN : K * (θ / a) * distanceSum 2 (1 / 8) ≤ 1 / 8)
    (hband : ∀ (L : ℕ) [NeZero L], 5 ≤ L → ∃ (m : ℕ)
      (Ψ : Fin (m + 1) → ConfigL2 ((Fin 2 → ZMod L) × Fin 2) (Σ J, d J × d J))
      (E : Fin (m + 1) → ℝ)
      (Φ : PlaquetteIndex L 2 → ConfigL2 ((Fin 2 → ZMod L) × Fin 2) (Σ J, d J × d J))
      (t : Matrix (PlaquetteIndex L 2) (PlaquetteIndex L 2) ℂ) (lam : (Fin 2 → ZMod L) → ℂ),
      hb.IsGlueballBand (fun _ ↦ β) a θ K g Ψ E Φ t lam) (k₀ : Fin 2 → ℝ)
    {M : Submodule ℂ (hb.infiniteVolumeFunctional hs).GNS} [CompleteSpace M]
    (hM : (hb.vacuumFlow hs).Preserves M)
    (hMl : ∀ x q, hb.localVacuumVector hs (hb.localPlaquette x q) ∈ M) {ε : ℝ} (hε : 0 < ε) :
    ∃ u w, (u, w) ∈ (hb.vacuumFlow hs).generator.graph ∧ u ∈ M ∧ u ≠ 0 ∧
      ‖w - (F fun μ ↦ k₀ μ) • u‖ ≤ ε * ‖u‖ := by
  classical
  have ha := hs.electric_pos
  have hη : 0 ≤ K * (θ / a) := by positivity
  choose m Ψ E Φ t lam h using fun i : ℕ ↦ hband (i + 5) (by omega)
  choose ζ g' y hζ hg' hy hgo hgy hS hH using fun i ↦ (h i).projections
  have hP : Tendsto (fun i : ℕ ↦ i + 5) atTop atTop := tendsto_add_atTop_nat 5
  set z : ℝ := (F fun μ ↦ k₀ μ).re with hz
  have hFz : (F fun μ ↦ k₀ μ) = z :=
    (Complex.conj_eq_iff_re.1 (Complex.conj_eq_iff_im.2 (hF.im_eq_zero k₀))).symm
  set B : ℝ := 5 + K * (θ / a) with hB
  have hB0 : 0 < B := by positivity
  set κ : ℝ := min (1 / 6) (ε / 12) with hκ
  have hκ0 : 0 < κ := lt_min (by norm_num) (by positivity)
  obtain ⟨ε₂, hε₂, hpk⟩ := exists_packet_constants hκ0 hB0
  -- the dispersion relation near `k₀`
  have hcont : ContinuousAt (fun k : Fin 2 → ℝ ↦ F fun μ ↦ k μ) k₀ := by
    have h3 : Continuous fun (k : Fin 2 → ℝ) (μ : Fin 2) ↦ (k μ : ℂ) := by fun_prop
    exact (hF.differentiableOn.continuousOn.continuousAt ((isOpen_momentumStrip _).mem_nhds
      (ofReal_mem_momentumStrip k₀))).comp (f := fun (k : Fin 2 → ℝ) (μ : Fin 2) ↦ (k μ : ℂ))
        h3.continuousAt
  obtain ⟨C₁, hC₁, hF₁⟩ := exists_norm_sub_sq_le hcont
    (fun k n ↦ by
      rw [← hF.periodic (fun μ ↦ (k μ : ℂ)) n]
      congr 1
      funext μ
      push_cast
      ring) (M := K' * θ + 3 * a) (fun k ↦ by
      have h1 := norm_le_norm_add_norm_sub' (F fun μ ↦ k μ) ((3 * a : ℝ) : ℂ)
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h1
      linarith [hF.norm_sub_le _ (ofReal_mem_momentumStrip k)]) (ε := ε₂ / 4) (by positivity)
  obtain ⟨N, hN0, hNκ⟩ := hpk (2 * C₁) (by positivity)
  have hN0' : (0 : ℝ) < N := Nat.cast_pos.2 hN0
  set δ : ℝ := min 1 (ε₂ / 4) with hδ
  have hδ0 : 0 < δ := lt_min one_pos (by positivity)
  have hδ2 : δ ^ 2 ≤ ε₂ / 4 := by
    have h1 : δ ≤ 1 := min_le_left _ _
    have h2 : δ ≤ ε₂ / 4 := min_le_right _ _
    nlinarith
  obtain ⟨L₀, hL₀⟩ := hF.limit δ hδ0
  have key := fun (i : ℕ) (hi : N + L₀ ≤ i) ↦ (h i).packet_bounds (by omega) (hg' i) (hgo i)
    (hgy i) hη (hζ i) hN (hS i) (F := fun k ↦ F fun μ ↦ k μ) hFz hC₁ hδ2 hF₁
    (fun k hk ↦ hL₀ (by omega) (by omega) (h i) _ (ofReal_mem_momentumStrip k) hk)
    (N := N) (by omega) hκ0.le hNκ
  obtain ⟨u, w, huw, huM, hu, hw⟩ := exists_mem_graph_of_projections hR hT hP
    (fun i ↦ by omega) h hs hg hK hθ hsm hsm' hg' hy hgo hgy hM hMl (J := Fin 2 → Fin N)
    (fun x μ ↦ ((x μ).val : ℤ))
    (fun _ ↦ squareDirections) (fun x ↦ ∏ μ, Complex.exp (Complex.I * k₀ μ) ^ (x μ).val) z
    (A := N / 3) (B := κ * N) (ε := κ * N)
    ((eventually_ge_atTop (N + L₀)).mono fun i hi ↦ (key i hi).1)
    ((eventually_ge_atTop (N + L₀)).mono fun i hi ↦ (key i hi).2) (by positivity)
  obtain ⟨h1, h2⟩ := packet_arithmetic hκ0.le (min_le_left _ _) (min_le_right _ _) hN0'.le hu hw
  refine ⟨u, w + (z : ℂ) • u, UnitaryFlow.mem_generator_graph_of_rotate z huw, huM, fun h0 ↦ ?_, ?_⟩
  · rw [h0, norm_zero] at h1
    linarith
  · rw [hFz, add_sub_cancel_right]
    exact h2

/-- **The dispersion relation belongs to the spectrum of the infinite system**: for every real
momentum `k` the energy `F(k)` is in the spectrum of the generator of the dynamics in the Hilbert
space of the vacuum of the infinite lattice. -/
theorem IsLinkBasis.IsInfiniteDispersion.mem_spectrumSet {K' : ℝ} {F : (Fin 2 → ℂ) → ℂ}
    (hF : hb.IsInfiniteDispersion β a θ K g K' F) (hR : IsIrrepBasis R b) (hT : IsColourBasis T)
    (hs : IsUniformStrongCoupling (Fintype.card (Fin 2)) 2 c a β ρ) (hg : 0 < g) (hK : 0 ≤ K)
    (hθ : 0 ≤ θ) (hsm : K * (θ / a) * (3 + g) ≤ g / 2) (hsm' : 4 * (K * θ) ≤ bandGap a g)
    (hN : K * (θ / a) * distanceSum 2 (1 / 8) ≤ 1 / 8)
    (hband : ∀ (L : ℕ) [NeZero L], 5 ≤ L → ∃ (m : ℕ)
      (Ψ : Fin (m + 1) → ConfigL2 ((Fin 2 → ZMod L) × Fin 2) (Σ J, d J × d J))
      (E : Fin (m + 1) → ℝ)
      (Φ : PlaquetteIndex L 2 → ConfigL2 ((Fin 2 → ZMod L) × Fin 2) (Σ J, d J × d J))
      (t : Matrix (PlaquetteIndex L 2) (PlaquetteIndex L 2) ℂ) (lam : (Fin 2 → ZMod L) → ℂ),
      hb.IsGlueballBand (fun _ ↦ β) a θ K g Ψ E Φ t lam) (k₀ : Fin 2 → ℝ) :
    (F fun μ ↦ k₀ μ) ∈ spectrumSet (hb.vacuumFlow hs).generator := by
  have hc : CompleteSpace (⊤ : Submodule ℂ (hb.infiniteVolumeFunctional hs).GNS) :=
    isClosed_univ.completeSpace_coe
  refine mem_spectrumSet_of_approx (hb.vacuumFlow hs).isSelfAdjoint_generator.isClosed
    fun ε hε ↦ ?_
  obtain ⟨u, w, h1, -, h2, h3⟩ := hF.exists_approximate_eigenvector hR hT hs hg hK hθ hsm hsm' hN
    hband k₀ (M := ⊤) (fun _ _ _ ↦ trivial) (fun _ _ ↦ trivial) hε
  exact ⟨u, w, h1, h2, h3⟩

/-- **The glueball is an excitation in the gauge-invariant sector of the infinite system**: for
every real momentum `k` the energy `F(k)` is in the spectrum of the Hamiltonian restricted to the
closed span of the vectors `X Ω` with gauge-invariant quasi-local operators `X`. -/
theorem IsLinkBasis.IsInfiniteDispersion.mem_spectrumSet_gaugeInvariantFlow {K' : ℝ}
    {F : (Fin 2 → ℂ) → ℂ}
    (hF : hb.IsInfiniteDispersion β a θ K g K' F) (hR : IsIrrepBasis R b) (hT : IsColourBasis T)
    (hs : IsUniformStrongCoupling (Fintype.card (Fin 2)) 2 c a β ρ) (hg : 0 < g) (hK : 0 ≤ K)
    (hθ : 0 ≤ θ) (hsm : K * (θ / a) * (3 + g) ≤ g / 2) (hsm' : 4 * (K * θ) ≤ bandGap a g)
    (hN : K * (θ / a) * distanceSum 2 (1 / 8) ≤ 1 / 8)
    (hband : ∀ (L : ℕ) [NeZero L], 5 ≤ L → ∃ (m : ℕ)
      (Ψ : Fin (m + 1) → ConfigL2 ((Fin 2 → ZMod L) × Fin 2) (Σ J, d J × d J))
      (E : Fin (m + 1) → ℝ)
      (Φ : PlaquetteIndex L 2 → ConfigL2 ((Fin 2 → ZMod L) × Fin 2) (Σ J, d J × d J))
      (t : Matrix (PlaquetteIndex L 2) (PlaquetteIndex L 2) ℂ) (lam : (Fin 2 → ZMod L) → ℂ),
      hb.IsGlueballBand (fun _ ↦ β) a θ K g Ψ E Φ t lam) (k₀ : Fin 2 → ℝ) :
    (F fun μ ↦ k₀ μ) ∈ spectrumSet (hb.gaugeInvariantFlow hT hs).generator := by
  have hM := hb.preserves_gaugeInvariantSector hT hs
  refine mem_spectrumSet_of_approx (hb.gaugeInvariantFlow hT hs).isSelfAdjoint_generator.isClosed
    fun ε hε ↦ ?_
  obtain ⟨u, w, h1, hu, h2, h3⟩ := hF.exists_approximate_eigenvector hR hT hs hg hK hθ hsm hsm' hN
    hband k₀ hM
    (fun x q ↦ hb.plaquette_mem_gaugeInvariantSector hs x q.property _ rfl) hε
  have hw := hM.snd_mem_of_mem_graph (Submodule.isClosed_topologicalClosure _) h1 hu
  exact ⟨⟨u, hu⟩, ⟨w, hw⟩, (UnitaryFlow.mem_generator_graph_restrict hM).2 h1,
    fun h ↦ h2 (congrArg Subtype.val h), h3⟩

end Limit

/-- **The dispersion relation of the glueball of `SU(2)` in two dimensions in infinite volume.**
There are an orthonormal basis `b` of the functions of a link and constants `x₀, K, K', g > 0` with
the following property. Let `0 < a`, `0 < θ ≤ x₀ a` and `|β| ≤ θ`, and let
`H_L = a Σ_e E_e² + Σ_p (β tr U_p + h.c.)` on the torus of period `L ≥ 5` and dimension two.

* On every such torus the states of one glueball form a band
  (`LGT.YangMills.IsLinkBasis.IsGlueballBand`), with the energies `ε_L(k)` at the momenta `k` of the
  torus (`LGT.YangMills.IsLinkBasis.IsSquareDispersion`).
* There is one function `F` such that `ε_L(k) - E_0(L) - F(k)` tends to zero for `L → ∞`, uniformly
  in the momenta `k` of the torus, along all `L` and for every choice of the basis of the band. It
  is holomorphic for `|Im k_1| + |Im k_2| < 1 / 16`, real for real `k`, and has the periods `2 π`.
* `|F(k) - 3 a| ≤ K' θ ≤ a`, and with `h = (2 Re β)² / (21 a)`,
  `|F(k) - F(0) - 2 h (2 - cos k_1 - cos k_2)| ≤ K' (θ³ / a²) (2 - cos k_1 - cos k_2)` for real `k`.
* If `21 K' θ³ < 8 a (Re β)²`, then the minimum of `F` over the real momenta lies at `k = 0`, and
  nowhere else modulo `2 π`.
* **For every real `k` the energy `F(k)` is in the spectrum of the Hamiltonian of the infinite
  lattice in the gauge-invariant sector**, the closed span of the vectors `X Ω`, `Ω` the vacuum, for
  gauge-invariant quasi-local operators `X`. The energy of the vacuum is zero, and it is separated
  from the rest of this spectrum by a gap
  (`LGT.YangMills.IsLinkBasis.isGappedOperator_gaugeInvariantSector`). -/
theorem exists_glueball_dispersion_infinite [MeasurableSpace (specialUnitaryGroup (Fin 2) ℂ)]
    [BorelSpace (specialUnitaryGroup (Fin 2) ℂ)]
    (μ : Measure (specialUnitaryGroup (Fin 2) ℂ)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    {ι : Type*} {d : ι → Type*} [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)]
    (R : IrrepFamily (specialUnitaryGroup (Fin 2) ℂ) d) {κ : Type*} [Fintype κ] [DecidableEq κ]
    {T : κ → lieAlgebra (specialUnitaryHom (Fin 2))} (hT : IsColourBasis T) :
    ∃ (b : Module.Basis (Σ J, d J × d J) ℂ (Space (specialUnitaryHom (Fin 2)))) (C : ι → ℝ)
      (o : Σ J, d J × d J) (hb : IsLinkBasis μ continuous_specialUnitaryHom
        specialUnitaryHom_mem_unitaryGroup T b (fun k ↦ C k.1) o (fundamentalCasimir (Fin 2))),
      IsIrrepBasis R b ∧ ∃ x₀ K K' g : ℝ, 0 < x₀ ∧ 0 < K ∧ 0 < K' ∧ 0 < g ∧
      ∀ {β : ℂ} {a θ : ℝ}, 0 < a → 0 < θ → θ ≤ x₀ * a → ‖β‖ ≤ θ →
        (∀ (L : ℕ) [NeZero L], 5 ≤ L →
          ∃ (Ψ : Fin (Fintype.card (PlaquetteIndex L 2) + 1) →
              ConfigL2 ((Fin 2 → ZMod L) × Fin 2) (Σ J, d J × d J))
            (E : Fin (Fintype.card (PlaquetteIndex L 2) + 1) → ℝ)
            (Φ : PlaquetteIndex L 2 → ConfigL2 ((Fin 2 → ZMod L) × Fin 2) (Σ J, d J × d J))
            (t : Matrix (PlaquetteIndex L 2) (PlaquetteIndex L 2) ℂ) (lam : (Fin 2 → ZMod L) → ℂ),
            hb.IsGlueballBand (fun _ ↦ β) a θ K g Ψ E Φ t lam ∧
            hb.IsSquareDispersion β a θ K' E Φ t) ∧
        ∃ F : (Fin 2 → ℂ) → ℂ, hb.IsInfiniteDispersion β a θ K g K' F ∧ K' * θ ≤ a ∧
          (21 * K' * θ ^ 3 < 8 * a * β.re ^ 2 → ∀ k : Fin 2 → ℝ,
            (F 0).re ≤ (F fun μ ↦ k μ).re ∧
              ((F fun μ ↦ k μ).re = (F 0).re → ∀ μ, Real.cos (k μ) = 1)) ∧
          ∃ hs : IsUniformStrongCoupling (Fintype.card (Fin 2)) 2 (fundamentalCasimir (Fin 2)) a β
              (1 / 2), ∀ k : Fin 2 → ℝ,
            (F fun μ ↦ k μ) ∈ spectrumSet (hb.gaugeInvariantFlow hT hs).generator := by
  obtain ⟨b, C, o, hb, hR, x₀, K, g, hx₀, hK, hg, H⟩ := exists_glueball_hopping μ R hT 2
  have hD : 0 < distanceSum 2 (1 / 8) :=
    (summable_distanceSum 2 (by norm_num)).tsum_pos (fun r ↦ by positivity) 0 (by simp)
  have hK' : 0 < dispersionConstant K := by
    rw [dispersionConstant]
    positivity
  have hgap : 0 < min 3 (g / 2) := lt_min three_pos (half_pos hg)
  set x₁ := min x₀ (min (3 / (2560 * Real.exp 1)) (min (g / (2 * K * (3 + g)))
    (min (min 3 (g / 2) / (4 * K)) (1 / dispersionConstant K)))) with hx₁
  have hx₁' : 0 < x₁ := by
    refine lt_min hx₀ (lt_min ?_ (lt_min ?_ (lt_min ?_ ?_))) <;> positivity
  refine ⟨b, C, o, hb, hR, x₁, K, dispersionConstant K, g, hx₁', hK, hK', hg, ?_⟩
  intro β a θ ha hθ hθx hβ
  have hx : θ / a ≤ x₁ := (div_le_iff₀ ha).2 hθx
  have hx0 : 0 ≤ θ / a := by positivity
  have hθa : θ = θ / a * a := by field_simp
  have e0 : x₁ ≤ x₀ := min_le_left _ _
  have r1 := min_le_right x₀ (min (3 / (2560 * Real.exp 1)) (min (g / (2 * K * (3 + g)))
    (min (min 3 (g / 2) / (4 * K)) (1 / dispersionConstant K))))
  have e1 := (hx.trans r1).trans (min_le_left _ _)
  have r2 := (hx.trans r1).trans (min_le_right _ _)
  have e2 := r2.trans (min_le_left _ _)
  have r3 := r2.trans (min_le_right _ _)
  have e3 := r3.trans (min_le_left _ _)
  have e4 := r3.trans (min_le_right _ _)
  rw [le_div_iff₀ (by positivity)] at e1 e2 e3 e4
  have hs : IsUniformStrongCoupling (Fintype.card (Fin 2)) 2 (fundamentalCasimir (Fin 2)) a β
      (1 / 2) := by
    refine ⟨by norm_num, by norm_num, ?_, ha, ?_⟩
    · rw [fundamentalCasimir_two]; norm_num
    · rw [fundamentalCasimir_two, Fintype.card_fin]
      have h1 : 160 * Real.exp 1 * ((2 : ℕ) : ℝ) * ((2 - 1 : ℕ) : ℝ) * ‖β‖ ≤
          320 * Real.exp 1 * θ := by
        have h2 := mul_le_mul_of_nonneg_left hβ (by positivity : 0 ≤ 320 * Real.exp 1)
        refine (le_of_eq ?_).trans h2
        rw [show ((2 - 1 : ℕ) : ℝ) = 1 by norm_num, show ((2 : ℕ) : ℝ) = 2 by norm_num]
        ring
      refine h1.trans ?_
      have h3 := mul_le_mul_of_nonneg_right e1 ha.le
      rw [hθa]
      linarith
  have hband : ∀ (L : ℕ) [NeZero L], 5 ≤ L → _ := fun L _ hL ↦
    H (β := fun _ ↦ β) hL ha hθ (hθx.trans (mul_le_mul_of_nonneg_right e0 ha.le)) (fun _ ↦ hβ)
      rfl
  refine ⟨fun L _ hL ↦ ?_, ?_⟩
  · obtain ⟨Ψ, E, Φ, t, lam, h⟩ := hband L hL
    exact ⟨Ψ, E, Φ, t, lam, h, h.isSquareDispersion hL hK.le hθ.le ha⟩
  · have m1 : K * (θ / a) * (3 + g) ≤ g / 2 := by linarith
    have m2 : 4 * (K * θ) ≤ bandGap a g := by
      have h3 := mul_le_mul_of_nonneg_right e3 ha.le
      rw [bandGap, hθa]
      linarith
    have m3 : K * (θ / a) * distanceSum 2 (1 / 8) ≤ 1 / 8 := by
      rw [dispersionConstant] at e4
      nlinarith [mul_nonneg (mul_nonneg hK.le hx0) hD.le]
    obtain ⟨F, hF⟩ := hb.exists_isInfiniteDispersion (K := K) (g := g) (θ := θ) hR hT hs hg hK.le
      hθ.le m1 m2 m3 (fun L _ hL ↦ ⟨_, hband L hL⟩)
    refine ⟨F, hF, ?_, hF.minimum ha, hs,
      hF.mem_spectrumSet_gaugeInvariantFlow hR hT hs hg hK.le hθ.le m1 m2 m3
        fun L _ hL ↦ ⟨_, hband L hL⟩⟩
    have h3 := mul_le_mul_of_nonneg_right e4 ha.le
    rw [hθa]
    linarith

end YangMills

end LGT

end
