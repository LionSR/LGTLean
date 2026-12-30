/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CompactQEDHypercubicLimit
import LGTLean.Examples.CompactQEDStrongCoupling
import LGTLean.Examples.CompactQEDStrongCouplingGap
import LGTLean.Gauge.Lattices.HypercubicCube
import LGTLean.Gauge.Lattices.HypercubicOpenSquareCount
import LGTLean.Reduction.FluxTruncation

/-!
# Truncating the electric flux: local observables, uniformly in the volume

Consider pure compact QED on the cube `{0, …, L - 1}^d`, `d ≥ 2`, with open boundary conditions,

`H = (g²/2) Σ_e l_e² - (1/(2g²)) Σ_p (U_p + U_p†)`,

with integer fluxes `l_e`, and the Hamiltonian `H_M` for the fluxes `|l_e| ≤ M`: the matrix of `H`
between the configurations with these fluxes, so that the parts of the plaquette operators that
lead to a flux `|l_e| > M` are absent. Let `g⁴ > 48 e (d - 1)`, `e` Euler's number.

**Theorem** (`LGT.CompactQED.exists_norm_fluxBox_sub_le`). There is a number `C`, that depends on
`d` and `g` only, such that for all `L` and `M`, the ground states `Ω` of `H` and `Φ` of `H_M`, and
every bounded operator `A` localized on a set `Y` of links

`|⟨Φ, A Φ⟩ - ⟨Ω, A Ω⟩| ≤ C |Y| ‖A‖ x^M/M!`,  `x = 2 (d - 1)^{1/2}/g² < e^{-1}`.

The error does not depend on the volume. For the accuracy `ε ‖A‖` on all sets of at most `n` links a
truncation `M ≥ log(C n/ε)` is enough (`LGT.CompactQED.exists_norm_fluxBox_sub_le_of_log_le`), and
in particular for all `ε > 0` and `n` there is an `M₀` that works for all `M ≥ M₀` and all `L`
(`LGT.CompactQED.exists_forall_norm_fluxBox_sub_le`). Both ground states exist and are unique up to
a phase, with gaps of at least `g²/2 - 4 e (d - 1)/g²` (`LGT.CompactQED.exists_isCubeGroundState`,
`LGT.CompactQED.exists_isGapped_fluxBoxHamiltonian`); nothing is assumed besides the condition on
`g`. The operators localized on `Y` are those that commute with all functions of the fluxes, and all
changes of the fluxes, of the links outside `Y`.

**`ℤ_N`** (`LGT.ZNLimit.exists_norm_fluxBox_sub_le`). For the `ℤ_N` theory with the electric energy
`λ (1 - cos(2π l/N))`, `λ = g² N²/(4π²)`, the same holds for `g⁴ > 12 π² e (d - 1)` with
`x = π (d - 1)^{1/2}/g²` and `|l|` the distance from zero in `ℤ_N`, with a number `C` that does not
depend on `N` either. The bound for both theories follows from one for all abelian groups of fluxes
with an electric energy that grows with the flux
(`LGT.CompactQED.exists_norm_vectorFunctional_boxIncl_sub_le`).

The proof is that of `LGTLean/Reduction/FluxTruncation.lean`. Here the sum over the plaquettes of
the exponential of the distance from `Y` is bounded by embedding the cube in `ℤ^d`
(`LGT.CompactQED.exists_steps_hypercubicOpen`).

*Limits.* The theorem is one at strong coupling. The condition on `g` ensures that all Hamiltonians
between `H_M` and `H` have a gap independent of the volume; it is not optimal, and neither is `C`.
Nothing is said about weak coupling or about a continuum limit, and no bound of `‖Φ - Ω‖`
independent of the volume is claimed. A truncation that grows with the logarithm of the volume is
known for the whole state (arXiv:2110.06942), whose outlook asks for a bound for local observables;
the statement here, for the ground state, its proof and its constants are the library's own.

The Hamiltonian is that of arXiv:1503.02312, `eq:abKS` (line 726), and that of `ℤ_N` is that of
`LGTLean/Models/PureFlux/ZNLimit.lean`.

## Main definitions

* `LGT.CompactQED.fluxBoxHamiltonian`, `LGT.ZNLimit.fluxBoxHamiltonianZN` — the Hamiltonians for the
  fluxes `|l_e| ≤ M`.
* `LGT.CompactQED.IsCubeGroundState`, `LGT.CompactQED.IsFluxBoxGroundState` — the ground states
  without and with truncation.

## Main results

* `LGT.CompactQED.exists_steps_hypercubicOpen` — the squares of a cube around a set of links.
* `LGT.CompactQED.exists_norm_fluxBox_sub_le`,
  `LGT.CompactQED.exists_norm_fluxBox_sub_le_of_log_le`,
  `LGT.CompactQED.exists_forall_norm_fluxBox_sub_le` — **truncating the flux of compact QED changes
  local mean values by an amount independent of the volume**.
* `LGT.ZNLimit.exists_norm_fluxBox_sub_le` — the same for `ℤ_N`, uniformly in `N`.
-/

open Filter Finset ManyBody Matrix Topology
open scoped ComplexOrder lp

noncomputable section

namespace LGT

open FluxTail

/-! ### Sums over the plaquettes of a cube -/

namespace CompactQED

variable {d L : ℕ}

/-- The link of a square of the cube from its base point in its first direction. -/
theorem exists_cubeLink_eq_base (p : HypercubicOpenSquare L d) :
    ∃ e : HypercubicOpenLink L d, cubeLink e = ((cubeSquare p).1, (cubeSquare p).2.1.1) ∧
      (hypercubicOpenSquare p).2.flow e ≠ 0 := by
  have h1 := mem_support_hypercubicSquare (cubeSquare p)
  rw [Finsupp.mem_support_iff, Lattice.Path.coe_finsuppFlow] at h1
  by_cases h2 : ((cubeSquare p).1, (cubeSquare p).2.1.1) ∈
      Set.range (cubeLink : HypercubicOpenLink L d ↪ _)
  · obtain ⟨e, he⟩ := h2
    exact ⟨e, he, by rwa [← flow_cubeSquare, he]⟩
  · exact absurd (flow_cubeSquare_of_notMem p h2) h1

/-- Two links of a square of the cube have distance at most one. -/
theorem linkDist_cubeLink_le_one {p : HypercubicOpenSquare L d} {e e' : HypercubicOpenLink L d}
    (he : (hypercubicOpenSquare p).2.flow e ≠ 0) (he' : (hypercubicOpenSquare p).2.flow e' ≠ 0) :
    linkDist (cubeLink e) (cubeLink e') ≤ 1 := by
  refine linkDist_le_one (cubeSquare p) ?_ ?_ <;>
    rw [Finsupp.mem_support_iff, Lattice.Path.coe_finsuppFlow]
  · exact (flow_cubeSquare p e).trans_ne he
  · exact (flow_cubeSquare p e').trans_ne he'

/-- `Σ_q e^{-κ |x_q|}` over the plaquettes `q` of `ℤ^d` with the base points `x_q`. -/
def plaquetteSum (d : ℕ) (κ : ℝ) : ℝ :=
  ∑' q : (Fin d → ZMod 0) × {μν : Fin d × Fin d // μν.1 < μν.2}, Real.exp (-(κ * coordNorm q.1))

private theorem summable_plaquetteSum {κ : ℝ} (hκ : 0 < κ) :
    Summable fun q : (Fin d → ZMod 0) × {μν : Fin d × Fin d // μν.1 < μν.2} ↦
      Real.exp (-(κ * coordNorm q.1)) :=
  ((summable_exp_coordNorm hκ).mul_of_nonneg
    (Summable.of_finite (f := fun _ : {μν : Fin d × Fin d // μν.1 < μν.2} ↦ (1 : ℝ)))
      (fun _ ↦ Real.exp_nonneg _) fun _ ↦ zero_le_one).congr fun _ ↦ mul_one _

/-- The sum is not negative. -/
theorem plaquetteSum_nonneg (d : ℕ) (κ : ℝ) : 0 ≤ plaquetteSum d κ :=
  tsum_nonneg fun _ ↦ Real.exp_nonneg _

/-- The sum over the squares of a cube of an exponential of the distance from a link is bounded
independently of the size of the cube. -/
theorem sum_exp_linkDist_le {κ : ℝ} (hκ : 0 < κ) (y : (Fin d → ZMod 0) × Fin d) :
    ∑ p : HypercubicOpenSquare L d,
      Real.exp (-(κ * linkDist ((cubeSquare p).1, (cubeSquare p).2.1.1) y)) ≤ plaquetteSum d κ := by
  classical
  let f : HypercubicOpenSquare L d ↪ (Fin d → ZMod 0) × {μν : Fin d × Fin d // μν.1 < μν.2} :=
    cubeSquare.trans ((Equiv.subRight y.1).prodCongr (Equiv.refl _)).toEmbedding
  calc _ = ∑ q ∈ univ.map f, Real.exp (-(κ * coordNorm q.1)) := by
        rw [sum_map]
        rfl
    _ ≤ _ := (summable_plaquetteSum hκ).sum_le_tsum _ fun _ _ ↦ Real.exp_nonneg _

/-- **The squares of a cube around a set of links.** Let `S_p` be a set of links of the square `p`.
There are numbers `r(p)` such that `p` is not reached from the nonempty set `Y` of links in fewer
than `r(p)` steps through overlapping sets `S_p`, and `Σ_p e^{-κ r(p)}` is at most `|Y|` times a
number that depends on `d` and `κ` only. -/
theorem exists_steps_hypercubicOpen {κ : ℝ} (hκ : 0 < κ)
    {S : HypercubicOpenSquare L d → Finset (HypercubicOpenLink L d)}
    (hS : ∀ p, ∀ e ∈ S p, (hypercubicOpenSquare p).2.flow e ≠ 0)
    {Y : Finset (HypercubicOpenLink L d)} (hY : Y.Nonempty) :
    ∃ r : HypercubicOpenSquare L d → ℕ, (∀ p, p ∉ ball S Y (r p)) ∧
      ∑ p, Real.exp (-(r p * κ)) ≤ Real.exp (2 * κ) * plaquetteSum d κ * Y.card := by
  classical
  set b : HypercubicOpenSquare L d → (Fin d → ZMod 0) × Fin d :=
    fun p ↦ ((cubeSquare p).1, (cubeSquare p).2.1.1) with hb
  -- the distance from `Y`
  have h1 : ∀ p, ∃ y ∈ Y, ∀ y' ∈ Y, linkDist (b p) (cubeLink y) ≤ linkDist (b p) (cubeLink y') :=
    fun p ↦ Y.exists_min_image _ hY
  choose y hyY hy using h1
  refine ⟨fun p ↦ linkDist (b p) (cubeLink (y p)) - 2, fun p hp ↦ ?_, ?_⟩
  · have hne : (S p).Nonempty := by
      obtain ⟨r, -, h2⟩ := mem_ball.1 hp
      cases r with
      | zero => exact (not_disjoint_iff.1 (mem_reach_zero.1 h2)).imp fun _ h ↦ h.1
      | succ r =>
        obtain ⟨j, -, h3⟩ := mem_reach_succ.1 h2
        exact (not_disjoint_iff.1 (mem_near.1 h3)).imp fun _ h ↦ h.2
    obtain ⟨v, hv⟩ := hne
    obtain ⟨y', hy', h2⟩ := exists_le_of_mem_ball
      (δ := fun e e' ↦ linkDist (cubeLink e) (cubeLink e')) (c := 1)
      (fun _ _ _ ↦ linkDist_triangle _ _ _)
      (fun p e he e' he' ↦ linkDist_cubeLink_le_one (hS p e he) (hS p e' he')) hp hv
    obtain ⟨e, he, he0⟩ := exists_cubeLink_eq_base p
    have h3 := linkDist_cubeLink_le_one he0 (hS p v hv)
    have h4 := linkDist_triangle (cubeLink e) (cubeLink v) (cubeLink y')
    have h5 := hy p y' hy'
    rw [he] at h3 h4
    obtain ⟨r, hr, -⟩ := mem_ball.1 hp
    simp only [hb] at h5 hr h2
    omega
  · calc ∑ p, Real.exp (-(((linkDist (b p) (cubeLink (y p)) - 2 : ℕ) : ℝ) * κ))
        ≤ ∑ p, ∑ y' ∈ Y, Real.exp (2 * κ) *
            Real.exp (-(κ * linkDist (b p) (cubeLink y'))) := sum_le_sum fun p _ ↦ by
          refine le_trans ?_ (single_le_sum (f := fun y' ↦ Real.exp (2 * κ) *
            Real.exp (-(κ * linkDist (b p) (cubeLink y')))) (fun _ _ ↦ by positivity) (hyY p))
          rw [← Real.exp_add]
          refine Real.exp_le_exp.2 ?_
          have h2 : (linkDist (b p) (cubeLink (y p)) : ℝ) ≤
              ((linkDist (b p) (cubeLink (y p)) - 2 : ℕ) : ℝ) + 2 := by
            exact_mod_cast (by omega : linkDist (b p) (cubeLink (y p)) ≤
              linkDist (b p) (cubeLink (y p)) - 2 + 2)
          nlinarith
      _ = ∑ y' ∈ Y, Real.exp (2 * κ) * ∑ p : HypercubicOpenSquare L d,
            Real.exp (-(κ * linkDist (b p) (cubeLink y'))) := by
          rw [sum_comm]
          exact sum_congr rfl fun _ _ ↦ (mul_sum _ _ _).symm
      _ ≤ ∑ _y' ∈ Y, Real.exp (2 * κ) * plaquetteSum d κ := sum_le_sum fun y' _ ↦
          mul_le_mul_of_nonneg_left (sum_exp_linkDist_le hκ _) (Real.exp_nonneg _)
      _ = _ := by rw [sum_const, nsmul_eq_mul, mul_comm]

/-- No term is reached from the empty region. -/
theorem ball_empty {K V : Type*} [DecidableEq K] (S : K → Finset V) [IsLocallyFinite S] (r : ℕ) :
    ball S ∅ r = ∅ := by
  have h : ∀ r, reach S ∅ r = ∅ := fun r ↦ by
    induction r with
    | zero =>
      exact eq_empty_of_forall_notMem fun k hk ↦ mem_reach_zero.1 hk (disjoint_empty_right _)
    | succ r ih => rw [reach, ih, biUnion_empty]
  exact eq_empty_of_forall_notMem fun k hk ↦ by
    obtain ⟨r', -, h1⟩ := mem_ball.1 hk
    rw [h] at h1
    exact notMem_empty _ h1

/-! ### Abelian gauge theories on a cube -/

/-- A lower bound of a Hermitian matrix as a bound of its mean values. -/
theorem mul_norm_sq_le_of_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ}
    {E : ℝ} (hH : (H - (E : ℂ) • 1).PosSemidef) (v : EuclideanSpace ℂ ι) :
    E * ‖v‖ ^ 2 ≤ (inner ℂ v (toEuclideanLin H v)).re := by
  have h1 := (isPositive_toEuclideanLin_iff.2 hH).re_inner_nonneg_right v
  have h2 : toEuclideanLin (H - (E : ℂ) • 1) v = toEuclideanLin H v - (E : ℂ) • v := by
    rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply]
    simp [toLpLin_one]
  rw [h2, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, map_sub] at h1
  have h3 : RCLike.re ((E : ℂ) * ((‖v‖ : ℂ)) ^ 2) = E * ‖v‖ ^ 2 := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul]
    exact Complex.ofReal_re _
  have h4 : RCLike.re (inner ℂ v (toEuclideanLin H v)) =
    (inner ℂ v (toEuclideanLin H v)).re := rfl
  simp only [Complex.coe_algebraMap, h3, h4] at h1
  linarith

/-- **Truncating the flux of an abelian gauge theory on a cube.** Let `d ≥ 2`, `c ≥ 0` and
`48 e (d - 1) c < Δ`. There is a number `C`, that depends on `d`, `c` and `Δ` only, with the
following property. Let the fluxes have values in a countable commutative group `G`, let
`φ(b) ≥ Δ |b|` be the electric energy of a link, `|·|` a size as in `LGT.FluxTail.IsFluxEnergy`, and
let `φ(b) ≥ f(j) > 0` for `|b| ≥ j ≥ 1`. Let `H = Σ_e φ(l_e) - c Σ_p (T_{w_p} + T_{w_p}†)` on the
cube `{0, …, L - 1}^d`, where `w_p` vanishes off the links of the square `p` and has size at most
one on them. Let the finite set `R ∋ 0` contain all `b` with `|b| ≤ M`. Let `Ω` be the ground state
of `H` and `Φ` a normalized eigenvector with the least eigenvalue of the matrix of `H` between the
configurations with values in `R`. For every bounded operator `A` localized on a set `Y` of links

`|⟨Φ, A Φ⟩ - ⟨Ω, A Ω⟩| ≤ C |Y| ‖A‖ (Π_{j=1}^M 4 (d - 1) c/f(j))^{1/2}`. -/
theorem exists_norm_vectorFunctional_boxIncl_sub_le (hd : 2 ≤ d) {c Δ : ℝ} (hc : 0 ≤ c)
    (hΔ : 0 < Δ) (hsmall : 48 * Real.exp 1 * (d - 1 : ℕ) * c < Δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (G : Type) [AddCommGroup G] [Countable G] [DecidableEq G] (φ : G → ℝ)
      (N : G → ℕ) (f : ℕ → ℝ), IsFluxEnergy φ N Δ → (∀ j, 0 < f (j + 1)) →
      (∀ j b, j + 1 ≤ N b → f (j + 1) ≤ φ b) → ∀ (L : ℕ)
      (𝓗 : HopData (HypercubicOpenLink L d → G) (HypercubicOpenSquare L d))
      (w : HypercubicOpenSquare L d → HypercubicOpenLink L d → G), IsFluxSystem 𝓗 φ c w →
      Tendsto 𝓗.diag cofinite atTop →
      (∀ p e, (hypercubicOpenSquare p).2.flow e = 0 → w p e = 0) → (∀ p e, N (w p e) ≤ 1) →
      ∀ (M : ℕ) (R : Finset G), 0 ∈ R → (∀ b, N b ≤ M → b ∈ R) →
      ∀ (Ω : ℓ²(HypercubicOpenLink L d → G, ℂ)) (E₀ Δ' : ℝ), 𝓗.IsGappedGroundState Ω E₀ Δ' →
      0 < Δ' → ∀ (Φ : EuclideanSpace ℂ (HypercubicOpenLink L d → R)) (E₁ : ℝ), ‖Φ‖ = 1 →
      Φ ∈ groundSpace (boxMatrix (registerEmb _ R) 𝓗.diag (hoppingPart 𝓗)) E₁ →
      (boxMatrix (registerEmb _ R) 𝓗.diag (hoppingPart 𝓗) - (E₁ : ℂ) • 1).PosSemidef →
      ∀ (Y : Finset (HypercubicOpenLink L d))
        (A : ℓ²(HypercubicOpenLink L d → G, ℂ) →L[ℂ] ℓ²(HypercubicOpenLink L d → G, ℂ)),
        A ∈ (linkNet (HypercubicOpenLink L d) G).region Y →
        ‖vectorFunctional (boxIncl (registerEmb _ R) Φ) A - vectorFunctional Ω A‖ ≤
          C * Y.card * ‖A‖ * √(∏ j ∈ range M, 4 * (d - 1 : ℕ) * c / f (j + 1)) := by
  classical
  have hsmall' : 4 * ((4 : ℕ) + 2) * Real.exp 1 * (2 * (d - 1) : ℕ) * c < Δ := by
    push_cast at hsmall ⊢
    linarith
  set κ := truncationRate (Δ - 4 * Real.exp 1 * (2 * (d - 1) : ℕ) * c) c (2 * (d - 1)) 4 / 2
    with hκd
  have hκ : 0 < κ := half_pos (truncationRate_pos
    (four_mul_exp_mul_lt hc (by omega : 0 < 2 * (d - 1)) hsmall').2 _ _ _)
  refine ⟨2 * (Real.exp (2 * κ) * plaquetteSum d κ + 1), by
    have := plaquetteSum_nonneg d κ
    positivity, ?_⟩
  intro G _ _ _ φ N f hN hf0 hf L 𝓗 w h hdiag hw0 hw1 M R hR0 hR Ω E₀ Δ' hΩ hΔ' Φ E₁ hΦ1 hΦ hE₁ Y A
    hA
  have hw : ∀ p e, w p e ≠ 0 → (hypercubicOpenSquare p).2.flow e ≠ 0 := fun p e ↦ mt (hw0 p e)
  have hNw : ∀ p e b, N b ≤ N (b + w p e) + 1 ∧ N (b + w p e) ≤ N b + 1 := fun p e b ↦ by
    have h2 := hN.size_add_le b (w p e)
    have h3 := hN.size_add_le (b + w p e) (-w p e)
    rw [add_neg_cancel_right, hN.size_neg] at h3
    have h4 := hw1 p e
    omega
  have key := fun r ↦ h.norm_vectorFunctional_boxIncl_sub_le (n := 2 * (d - 1)) (k₀ := 4) hdiag hc
    hN.map_zero (fun b hb ↦ hN.le_of_ne hΔ hb) hΔ (by norm_num)
    (fun p ↦ (card_le_card (monotone_filter_right _ fun e _ ↦ hw p e)).trans
      (card_filter_flow_square_le p)) (by omega)
    (fun e ↦ (card_le_card (monotone_filter_right _ fun p _ ↦ hw p e)).trans
      (card_filter_flow_hypercubicOpenSquare_le e)) hsmall' (N := N) hNw hf0 hf hR0 hR
    hΩ.isGappedGroundState hΔ' hΦ1 (mem_groundSpace_iff.1 hΦ)
    (mul_norm_sq_le_of_posSemidef hE₁) hA (r := r)
  have hP : ∏ j ∈ range M, 2 * ((2 * (d - 1) : ℕ) : ℝ) * c / f (j + 1) =
      ∏ j ∈ range M, 4 * ((d - 1 : ℕ) : ℝ) * c / f (j + 1) :=
    prod_congr rfl fun j _ ↦ by push_cast; ring
  simp only [mul_div_assoc _ _ (2 : ℝ), ← hκd, hP] at key
  set P := √(∏ j ∈ range M, 4 * ((d - 1 : ℕ) : ℝ) * c / f (j + 1)) with hPd
  rcases Y.eq_empty_or_nonempty with rfl | hY
  · -- an operator localized on no link has the same mean value in all states
    have h1 : Tendsto (fun r : ℕ ↦ 2 * ‖A‖ * P * ∑ _p : HypercubicOpenSquare L d,
        Real.exp (-(r * κ))) atTop (𝓝 (2 * ‖A‖ * P * ∑ _p : HypercubicOpenSquare L d, 0)) := by
      refine (tendsto_finsetSum _ fun _ _ ↦ ?_).const_mul _
      exact Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_mul_const hκ)
    rw [sum_const_zero, mul_zero] at h1
    rw [card_empty, Nat.cast_zero, mul_zero, zero_mul, zero_mul]
    exact ge_of_tendsto' h1 fun r ↦ key (fun _ ↦ r) fun p ↦ by simp [ball_empty]
  · obtain ⟨r, hr, h1⟩ := exists_steps_hypercubicOpen hκ
      (S := fun p ↦ univ.filter fun e ↦ w p e ≠ 0) (fun p e he ↦ hw p e (mem_filter.1 he).2) hY
    refine (key r hr).trans ((mul_le_mul_of_nonneg_left h1 (by positivity)).trans ?_)
    have h2 : 0 ≤ ‖A‖ * P * Y.card := by positivity
    nlinarith

/-- `(Π_{j=1}^M (x/j)²)^{1/2} = x^M/M!`. -/
theorem sqrt_prod_sq_div {x : ℝ} (hx : 0 ≤ x) (M : ℕ) :
    √(∏ j ∈ range M, (x / ((j + 1 : ℕ) : ℝ)) ^ 2) = x ^ M / M.factorial := by
  rw [prod_pow, Real.sqrt_sq (prod_nonneg fun _ _ ↦ by positivity), prod_div_distrib, prod_const,
    card_range, ← Nat.cast_prod, prod_range_add_one_eq_factorial]

/-! ### Compact QED -/

variable {M : ℕ} {g : ℝ}

/-- **The Hamiltonian of compact QED for the fluxes `|l_e| ≤ M`** on the cube `{0, …, L - 1}^d`: the
matrix of the Hamiltonian between the configurations with these fluxes. The parts of the plaquette
operators that lead out of this set are absent. -/
def fluxBoxHamiltonian (d L M : ℕ) (g : ℝ) :
    Matrix (HypercubicOpenLink L d → Icc (-(M : ℤ)) M) (HypercubicOpenLink L d → Icc (-(M : ℤ)) M)
      ℂ :=
  boxMatrix (registerEmb _ _) (hopData (hypercubicOpen L d) hypercubicOpenSquare g).diag
    (hoppingPart (hopData (hypercubicOpen L d) hypercubicOpenSquare g))

/-- `Ω` is **the ground state of compact QED on the cube `{0, …, L - 1}^d`** without truncation:
normalized, and with a gap above it. It is unique up to a phase. -/
def IsCubeGroundState (d L : ℕ) (g : ℝ) (Ω : ℓ²(HypercubicOpenLink L d → ℤ, ℂ)) : Prop :=
  ∃ E₀ Δ : ℝ, 0 < Δ ∧
    (hopData (hypercubicOpen L d) hypercubicOpenSquare g).IsGappedGroundState Ω E₀ Δ

/-- `Φ` is **a ground state of compact QED for the fluxes `|l_e| ≤ M`** on the cube: a normalized
eigenvector with the least eigenvalue. -/
def IsFluxBoxGroundState (d L M : ℕ) (g : ℝ)
    (Φ : EuclideanSpace ℂ (HypercubicOpenLink L d → Icc (-(M : ℤ)) M)) : Prop :=
  ‖Φ‖ = 1 ∧ ∃ E₁ : ℝ, Φ ∈ groundSpace (fluxBoxHamiltonian d L M g) E₁ ∧
    (fluxBoxHamiltonian d L M g - (E₁ : ℂ) • 1).PosSemidef

/-- The unique ground state of a matrix with a gap is a ground state in the sense of
`LGT.CompactQED.IsFluxBoxGroundState`. -/
theorem isFluxBoxGroundState_of_isGapped {E₁ Δ : ℝ}
    {Φ : EuclideanSpace ℂ (HypercubicOpenLink L d → Icc (-(M : ℤ)) M)} (hΦ : ‖Φ‖ = 1)
    (hΔ : 0 ≤ Δ) (h1 : IsGapped (fluxBoxHamiltonian d L M g) E₁ Δ)
    (h2 : groundSpace (fluxBoxHamiltonian d L M g) E₁ = Submodule.span ℂ {Φ}) :
    IsFluxBoxGroundState d L M g Φ :=
  ⟨hΦ, E₁, h2 ▸ Submodule.mem_span_singleton_self Φ,
    h1.posSemidef_sub_ground (isHermitian_boxMatrix (isSelfAdjoint_hoppingPart _)) hΔ⟩

/-- The coupling does not vanish at strong coupling. -/
theorem ne_zero_of_strong_cube {a : ℝ} (ha : 0 < a) (hd : 2 ≤ d)
    (hg : a * (d - 1 : ℕ) < g ^ 4) : g ≠ 0 := by
  rintro rfl
  have h1 : (0 : ℝ) < (d - 1 : ℕ) := by exact_mod_cast (by omega : 0 < d - 1)
  have h2 := mul_pos ha h1
  norm_num at hg
  linarith

/-- The gap of compact QED on a cube at strong coupling is positive. -/
theorem gap_pos_of_strong (hd : 2 ≤ d) (hg : 48 * Real.exp 1 * (d - 1 : ℕ) < g ^ 4) :
    0 < g ^ 2 / 2 - 4 * Real.exp 1 * (d - 1 : ℕ) / g ^ 2 := by
  have hg0 := ne_zero_of_strong_cube (by positivity) hd hg
  have hg2 : 0 < g ^ 2 := by positivity
  have h1 : 0 ≤ Real.exp 1 * (d - 1 : ℕ) := by positivity
  rw [sub_pos, div_lt_div_iff₀ hg2 two_pos]
  linarith [show g ^ 2 * g ^ 2 = g ^ 4 by ring]

/-- **The untruncated ground state exists** at strong coupling, on every cube. -/
theorem exists_isCubeGroundState (hd : 2 ≤ d) (hg : 48 * Real.exp 1 * (d - 1 : ℕ) < g ^ 4) (L : ℕ) :
    ∃ Ω, IsCubeGroundState d L g Ω := by
  have h0 : 0 ≤ Real.exp 1 * (d - 1 : ℕ) := by positivity
  obtain ⟨Ω, E₀, h, -⟩ := exists_isGappedGroundState (hypercubicOpen L d) hypercubicOpenSquare
    (ne_zero_of_strong_cube (by positivity) hd hg) (k := 4) (d := 2 * (d - 1)) (by norm_num)
    (fun p ↦ (hypercubicOpenSquare p).2.card_links_le_length.trans
      (length_hypercubicOpenSquare p).le)
    card_filter_mem_links_hypercubicOpenSquare_le (by push_cast; linarith)
  refine ⟨Ω, E₀, _, gap_pos_of_strong hd hg, ?_⟩
  convert h using 2
  push_cast
  ring

/-- The electric term at strong coupling dominates the plaquette operators. -/
private theorem strong_cube (hg0 : g ≠ 0) (hg : 48 * Real.exp 1 * (d - 1 : ℕ) < g ^ 4) :
    48 * Real.exp 1 * (d - 1 : ℕ) * ((g ^ 2)⁻¹ / 2) < g ^ 2 / 2 := by
  have hg2 : 0 < g ^ 2 := by positivity
  rw [show 48 * Real.exp 1 * (d - 1 : ℕ) * ((g ^ 2)⁻¹ / 2) =
    48 * Real.exp 1 * (d - 1 : ℕ) / (2 * g ^ 2) by field_simp, div_lt_div_iff₀ (by positivity)
      two_pos]
  linarith [show g ^ 2 * (2 * g ^ 2) = 2 * g ^ 4 by ring]

/-- **The ground state for the fluxes `|l_e| ≤ M` is unique, with a gap of at least
`g²/2 - 4 e (d - 1)/g²`** at strong coupling, on every cube and for every `M`. -/
theorem exists_isGapped_fluxBoxHamiltonian (hd : 2 ≤ d)
    (hg : 48 * Real.exp 1 * (d - 1 : ℕ) < g ^ 4) (L M : ℕ) :
    ∃ (E₁ : ℝ) (Φ : EuclideanSpace ℂ (HypercubicOpenLink L d → Icc (-(M : ℤ)) M)), ‖Φ‖ = 1 ∧
      IsGapped (fluxBoxHamiltonian d L M g) E₁
        (g ^ 2 / 2 - 4 * Real.exp 1 * (d - 1 : ℕ) / g ^ 2) ∧
      groundSpace (fluxBoxHamiltonian d L M g) E₁ = Submodule.span ℂ {Φ} := by
  classical
  have hg0 := ne_zero_of_strong_cube (by positivity) hd hg
  have hg2 : 0 < g ^ 2 := by positivity
  have hN := isFluxEnergy g
  obtain ⟨E₁, Φ, h1, h2, h3, -⟩ := (isFluxSystem (Λ := hypercubicOpen L d)
    (plaq := hypercubicOpenSquare) (g := g)).exists_isGapped_boxMatrix (n := 2 * (d - 1)) (k₀ := 4)
    (R := Icc (-(M : ℤ)) M) (tendsto_diag_cofinite hg0) (by positivity) hN.map_zero
    (fun b hb ↦ hN.le_of_ne (by positivity) hb) (by positivity) (by norm_num)
    card_filter_flow_square_le (by omega) card_filter_flow_hypercubicOpenSquare_le
    (by
      have := strong_cube hg0 hg
      push_cast at this ⊢
      linarith) (by simp)
  refine ⟨E₁, Φ, h1, ?_, h3⟩
  convert h2 using 1
  · rfl
  · push_cast
    ring

/-- **Truncating the flux changes the mean values of local observables by an amount independent of
the volume.** Let `d ≥ 2` and `g⁴ > 48 e (d - 1)`. There is a number `C`, that depends on `d` and
`g` only, with the following property. Let `Ω` be the ground state of compact QED on the cube
`{0, …, L - 1}^d`, with no truncation of the fluxes, and `Φ` the ground state for the fluxes
`|l_e| ≤ M`. For every set `Y` of links and every bounded operator `A` localized on `Y`

`|⟨Φ, A Φ⟩ - ⟨Ω, A Ω⟩| ≤ C |Y| ‖A‖ x^M/M!`,  `x = 2 (d - 1)^{1/2}/g²`,

for all `L` and `M`. -/
theorem exists_norm_fluxBox_sub_le (hd : 2 ≤ d) (hg : 48 * Real.exp 1 * (d - 1 : ℕ) < g ^ 4) :
    ∃ C : ℝ, 0 < C ∧ ∀ (L M : ℕ) (Ω : ℓ²(HypercubicOpenLink L d → ℤ, ℂ)),
      IsCubeGroundState d L g Ω →
      ∀ Φ : EuclideanSpace ℂ (HypercubicOpenLink L d → Icc (-(M : ℤ)) M),
      IsFluxBoxGroundState d L M g Φ → ∀ (Y : Finset (HypercubicOpenLink L d))
        (A : ℓ²(HypercubicOpenLink L d → ℤ, ℂ) →L[ℂ] ℓ²(HypercubicOpenLink L d → ℤ, ℂ)),
        A ∈ (linkNet (HypercubicOpenLink L d) ℤ).region Y →
        ‖vectorFunctional (boxIncl (registerEmb _ _) Φ) A - vectorFunctional Ω A‖ ≤
          C * Y.card * ‖A‖ * ((2 * √(d - 1 : ℕ) / g ^ 2) ^ M / M.factorial) := by
  classical
  have hg0 := ne_zero_of_strong_cube (by positivity) hd hg
  have hg2 : 0 < g ^ 2 := by positivity
  obtain ⟨C, hC, h⟩ := exists_norm_vectorFunctional_boxIncl_sub_le hd (c := (g ^ 2)⁻¹ / 2)
    (Δ := g ^ 2 / 2) (by positivity) (by positivity) (strong_cube hg0 hg)
  refine ⟨C, hC, fun L M Ω ⟨E₀, Δ', hΔ', hΩ⟩ Φ ⟨hΦ1, E₁, hΦ, hE₁⟩ Y A hA ↦ ?_⟩
  refine (h ℤ _ Int.natAbs (fun j ↦ g ^ 2 / 2 * (j : ℝ) ^ 2) (isFluxEnergy g)
    (fun j ↦ by positivity) (fun j b hb ↦ ?_) L _ _ isFluxSystem (tendsto_diag_cofinite hg0)
    (fun p e he ↦ he) (fun p e ↦ ?_) M (Icc (-(M : ℤ)) M) (by simp) (fun b hb ↦ ?_) Ω E₀ Δ' hΩ hΔ'
    Φ E₁ hΦ1 hΦ hE₁ Y A hA).trans_eq ?_
  · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [show (b : ℝ) ^ 2 = (b.natAbs : ℝ) ^ 2 by rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.2 hb) 2
  · have h1 : |(hypercubicOpenSquare p).2.flow e| ≤ 1 := abs_flow_hypercubicOpenPlaquette_le p.1 e
    have h2 := abs_le.1 h1
    omega
  · rw [mem_Icc]
    omega
  · rw [← sqrt_prod_sq_div (by positivity)]
    congr 3
    funext j
    rw [div_pow, div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    field_simp
    ring

/-- `x^M/M! ≤ e^{-M}` for `0 ≤ x ≤ e^{-1}`. -/
theorem pow_div_factorial_le_exp {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ Real.exp (-1)) (M : ℕ) :
    x ^ M / M.factorial ≤ Real.exp (-M) := by
  refine (div_le_self (pow_nonneg hx0 M) (by exact_mod_cast M.factorial_pos)).trans ?_
  refine (pow_le_pow_left₀ hx0 hx M).trans_eq ?_
  rw [← Real.exp_natCast_mul, mul_neg_one]

/-- **The truncation needed for local observables is logarithmic in the accuracy and does not depend
on the volume.** Let `d ≥ 2` and `g⁴ > 48 e (d - 1)`. There is a number `C`, that depends on `d` and
`g` only, such that for every `ε > 0`, every `n` and every `M ≥ log(C n/ε)`

`|⟨Φ, A Φ⟩ - ⟨Ω, A Ω⟩| ≤ ε ‖A‖`

for all bounded operators `A` on at most `n` links, on the cubes `{0, …, L - 1}^d` of all sizes `L`,
where `Ω` is the ground state of compact QED without truncation and `Φ` that for the fluxes
`|l_e| ≤ M`. -/
theorem exists_norm_fluxBox_sub_le_of_log_le (hd : 2 ≤ d)
    (hg : 48 * Real.exp 1 * (d - 1 : ℕ) < g ^ 4) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∀ n M : ℕ, Real.log (C * n / ε) ≤ M →
      ∀ (L : ℕ) (Ω : ℓ²(HypercubicOpenLink L d → ℤ, ℂ)), IsCubeGroundState d L g Ω →
      ∀ Φ : EuclideanSpace ℂ (HypercubicOpenLink L d → Icc (-(M : ℤ)) M),
      IsFluxBoxGroundState d L M g Φ → ∀ Y : Finset (HypercubicOpenLink L d), Y.card ≤ n →
        ∀ A : ℓ²(HypercubicOpenLink L d → ℤ, ℂ) →L[ℂ] ℓ²(HypercubicOpenLink L d → ℤ, ℂ),
        A ∈ (linkNet (HypercubicOpenLink L d) ℤ).region Y →
        ‖vectorFunctional (boxIncl (registerEmb _ _) Φ) A - vectorFunctional Ω A‖ ≤ ε * ‖A‖ := by
  have hg0 := ne_zero_of_strong_cube (by positivity) hd hg
  have hg2 : 0 < g ^ 2 := by positivity
  obtain ⟨C, hC, h⟩ := exists_norm_fluxBox_sub_le hd hg
  -- the ratio
  have hx : 2 * √(d - 1 : ℕ) / g ^ 2 ≤ Real.exp (-1) := by
    have h1 : (2 * √((d - 1 : ℕ) : ℝ) * Real.exp 1) ^ 2 ≤ (g ^ 2) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      have h2 : Real.exp 1 ≤ 12 := by linarith [Real.exp_one_lt_d9]
      have h3 : 0 ≤ Real.exp 1 * (d - 1 : ℕ) := by positivity
      nlinarith [mul_le_mul_of_nonneg_left h2 h3]
    rw [div_le_iff₀ hg2, Real.exp_neg, ← div_eq_inv_mul, le_div_iff₀ (Real.exp_pos 1)]
    exact abs_le_of_sq_le_sq' h1 hg2.le |>.2
  refine ⟨C, hC, fun ε hε n M hM L Ω hΩ Φ hΦ Y hY A hA ↦ (h L M Ω hΩ Φ hΦ Y A hA).trans ?_⟩
  have h1 := pow_div_factorial_le_exp (by positivity) hx M
  have h2 : C * n * Real.exp (-M) ≤ ε := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simpa using hε.le
    · have h3 : (0 : ℝ) < n := Nat.cast_pos.2 hn
      have h4 := (Real.log_le_iff_le_exp (by positivity)).1 hM
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
      rwa [div_le_iff₀ hε, mul_comm (Real.exp _)] at h4
  calc _ ≤ C * n * ‖A‖ * Real.exp (-M) := by gcongr
    _ = C * n * Real.exp (-M) * ‖A‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h2 (norm_nonneg A)

/-- **For every accuracy there is a truncation of the flux that works in all volumes.** Let `d ≥ 2`
and `g⁴ > 48 e (d - 1)`. For every `ε > 0` and `n` there is an `M₀` such that for all `M ≥ M₀`, on
the cubes `{0, …, L - 1}^d` of all sizes `L`, the mean values of every bounded operator `A` on at
most `n` links in the ground state for the fluxes `|l_e| ≤ M` and in the ground state without
truncation differ by at most `ε ‖A‖`. -/
theorem exists_forall_norm_fluxBox_sub_le (hd : 2 ≤ d)
    (hg : 48 * Real.exp 1 * (d - 1 : ℕ) < g ^ 4) {ε : ℝ} (hε : 0 < ε) (n : ℕ) :
    ∃ M₀ : ℕ, ∀ M ≥ M₀,
      ∀ (L : ℕ) (Ω : ℓ²(HypercubicOpenLink L d → ℤ, ℂ)), IsCubeGroundState d L g Ω →
      ∀ Φ : EuclideanSpace ℂ (HypercubicOpenLink L d → Icc (-(M : ℤ)) M),
      IsFluxBoxGroundState d L M g Φ → ∀ Y : Finset (HypercubicOpenLink L d), Y.card ≤ n →
        ∀ A : ℓ²(HypercubicOpenLink L d → ℤ, ℂ) →L[ℂ] ℓ²(HypercubicOpenLink L d → ℤ, ℂ),
        A ∈ (linkNet (HypercubicOpenLink L d) ℤ).region Y →
        ‖vectorFunctional (boxIncl (registerEmb _ _) Φ) A - vectorFunctional Ω A‖ ≤ ε * ‖A‖ := by
  obtain ⟨C, -, h⟩ := exists_norm_fluxBox_sub_le_of_log_le hd hg
  obtain ⟨M₀, hM₀⟩ := exists_nat_ge (Real.log (C * n / ε))
  exact ⟨M₀, fun M hM ↦ h ε hε n M (hM₀.trans (Nat.cast_le.2 hM))⟩

end CompactQED

/-! ### `ℤ_N` gauge theory -/

namespace ZNLimit

open CompactQED Real

variable {d : ℕ} {g : ℝ}

/-- The elements of `ℤ_N` with a distance of at most `M` from zero. -/
abbrev fluxRegisterZN (N M : ℕ) [NeZero N] : Finset (ZMod N) :=
  univ.filter fun b ↦ b.valMinAbs.natAbs ≤ M

/-- **The Hamiltonian of `ℤ_N` gauge theory for the fluxes `|l_e| ≤ M`** on the cube
`{0, …, L - 1}^d`, `|l|` the distance from zero in `ℤ_N`. -/
def fluxBoxHamiltonianZN (d L M N : ℕ) [NeZero N] (g : ℝ) :
    Matrix (HypercubicOpenLink L d → fluxRegisterZN N M)
      (HypercubicOpenLink L d → fluxRegisterZN N M) ℂ :=
  boxMatrix (registerEmb _ _) (hopDataZN (hypercubicOpen L d) hypercubicOpenSquare N g).diag
    (hoppingPart (hopDataZN (hypercubicOpen L d) hypercubicOpenSquare N g))

/-- **Truncating the flux of `ℤ_N` gauge theory changes the mean values of local observables by an
amount independent of the volume and of `N`.** Let `d ≥ 2` and `g⁴ > 12 π² e (d - 1)`. There is a
number `C`, that depends on `d` and `g` only, such that for all `N ≥ 1`, all `L` and `M`, the ground
state `Ω` of the `ℤ_N` theory on the cube `{0, …, L - 1}^d`, every normalized eigenvector `Φ` with
the least eigenvalue of the Hamiltonian for the fluxes `|l_e| ≤ M`, and every operator `A` localized
on a set `Y` of links

`|⟨Φ, A Φ⟩ - ⟨Ω, A Ω⟩| ≤ C |Y| ‖A‖ x^M/M!`,  `x = π (d - 1)^{1/2}/g²`. -/
theorem exists_norm_fluxBox_sub_le (hd : 2 ≤ d)
    (hg : 12 * π ^ 2 * exp 1 * (d - 1 : ℕ) < g ^ 4) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N] (L M : ℕ) (Ω : ℓ²(HypercubicOpenLink L d → ZMod N, ℂ))
      (E₀ Δ : ℝ),
      (hopDataZN (hypercubicOpen L d) hypercubicOpenSquare N g).IsGappedGroundState Ω E₀ Δ →
      0 < Δ → ∀ (Φ : EuclideanSpace ℂ (HypercubicOpenLink L d → fluxRegisterZN N M)) (E₁ : ℝ),
      ‖Φ‖ = 1 →
      Φ ∈ groundSpace (fluxBoxHamiltonianZN d L M N g) E₁ →
      (fluxBoxHamiltonianZN d L M N g - (E₁ : ℂ) • 1).PosSemidef →
      ∀ (Y : Finset (HypercubicOpenLink L d))
        (A : ℓ²(HypercubicOpenLink L d → ZMod N, ℂ) →L[ℂ] ℓ²(HypercubicOpenLink L d → ZMod N, ℂ)),
        A ∈ (linkNet (HypercubicOpenLink L d) (ZMod N)).region Y →
        ‖vectorFunctional (boxIncl (registerEmb _ _) Φ) A - vectorFunctional Ω A‖ ≤
          C * Y.card * ‖A‖ * ((π * √(d - 1 : ℕ) / g ^ 2) ^ M / M.factorial) := by
  classical
  have hg0 := ne_zero_of_strong_cube (by positivity) hd hg
  have hg2 : 0 < g ^ 2 := by positivity
  have hπ : 0 < π ^ 2 := by positivity
  obtain ⟨C, hC, h⟩ := exists_norm_vectorFunctional_boxIncl_sub_le hd (c := (g ^ 2)⁻¹ / 2)
    (Δ := 2 * g ^ 2 / π ^ 2) (by positivity) (by positivity) (by
      rw [show 48 * exp 1 * (d - 1 : ℕ) * ((g ^ 2)⁻¹ / 2) =
        48 * exp 1 * (d - 1 : ℕ) / (2 * g ^ 2) by field_simp, div_lt_div_iff₀ (by positivity) hπ]
      linarith [show 2 * g ^ 2 * (2 * g ^ 2) = 4 * g ^ 4 by ring])
  refine ⟨C, hC, fun N _ L M Ω E₀ Δ hΩ hΔ Φ E₁ hΦ1 hΦ hE₁ Y A hA ↦ ?_⟩
  refine (h (ZMod N) _ (fun z ↦ z.valMinAbs.natAbs) (fun j ↦ 2 * g ^ 2 / π ^ 2 * (j : ℝ) ^ 2)
    (isFluxEnergy N g) (fun j ↦ by positivity) (fun j b hb ↦ ?_) L _ _ (isFluxSystem N)
    (by rw [cofinite_eq_bot]; exact tendsto_bot) (fun p e he ↦ ?_) (fun p e ↦ ?_) M
    (fluxRegisterZN N M) (by simp) (fun b hb ↦ by simpa using hb)
    Ω E₀ Δ hΩ hΔ Φ E₁ hΦ1 hΦ hE₁ Y A hA).trans_eq ?_
  · refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) (le_coupling_mul_one_sub_cos g b)
    rw [show (b.valMinAbs : ℝ) ^ 2 = (b.valMinAbs.natAbs : ℝ) ^ 2 by
      rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.2 hb) 2
  · rw [reduce_apply, he, Int.cast_zero]
  · have h1 : |(hypercubicOpenSquare p).2.flow e| ≤ 1 := abs_flow_hypercubicOpenPlaquette_le p.1 e
    have h2 := ZMod.natAbs_min_of_le_div_two N
      (reduce _ N (hypercubicOpenSquare p).2.flow e).valMinAbs ((hypercubicOpenSquare p).2.flow e)
      (by rw [ZMod.coe_valMinAbs, reduce_apply]) (ZMod.natAbs_valMinAbs_le _)
    have h3 := abs_le.1 h1
    omega
  · rw [← sqrt_prod_sq_div (by positivity)]
    congr 3
    funext j
    rw [div_pow, div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    field_simp
    ring

end ZNLimit

end LGT
