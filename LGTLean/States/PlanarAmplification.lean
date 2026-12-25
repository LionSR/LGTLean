/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.States.AmplificationPadding
import LGTLean.States.AmplificationScales
import LGTLean.States.PlanarConstraints

/-!
# The amplification for a planar Hamiltonian without a cutoff

Let `Ω` be a normalized ground state, with a gap `Δ` on all states, of a planar Hamiltonian
(`LGT.LocalCutoff.IsPlanarHamiltonian`) with links in a finite connected region `Λ`. **The
normalized restriction of `Ω` to every large box satisfies the amplification bound of the area law**
(`LGT.LocalCutoff.exists_amplification`), for every set of sites of `Λ`, with a threshold that
depends on the bounds of the Hamiltonian, on `Δ` and on the input constant only.

*Proof.* Let `T` be a region at the scale `n` and `c` a point of `T`. The ground state `Φ_n` of the
Hamiltonian with the heights cut off at `⌈log (n + d(e, c))⌉` has the same mutual information as `Ω`
up to `n^{-101}`, for regions within distance `n` of `c`
(`LGT.LocalCutoff.exists_abs_regionEntropy_posHeight_sub_le`). It has positive constraints with a
gap that does not depend on `n`, at the power `2 · 10⁶`. A site near the region has a power of
`log n` of them, the logarithm of the number of its states is a power of `log n`, and the number of
the constraints of a site grows at most as the square of the distance. The spectrum of `Φ_n` at the
cuts is concentrated, and `LGT.AreaLawInterface.exists_amplificationAt` applies.

**The gap is a hypothesis.** The statements mention no gauge theory.
-/

open Filter ManyBody Matrix LGT.FluxTail LGT.BoxEntropy LGT.AreaLawInterface LGT.ProductTerms
open LGT.BootstrapScales
open TNLean.PEPS TNLean.PEPS.AreaLaw
open scoped lp Topology ComplexOrder MatrixOrder

noncomputable section

namespace LGT

namespace LocalCutoff

/-! ### Distances and heights -/

section Region

variable {Λ : Finset (ℤ × ℤ)}

/-- The extension of a finite region in the maximum distance. -/
def extent (Λ : Finset (ℤ × ℤ)) : ℕ := Λ.sup fun x ↦ Λ.sup fun y ↦ supDist x y

theorem supDist_le_extent (x y : ↥Λ) : supDist x.val y.val ≤ extent Λ :=
  (Finset.le_sup (f := fun y ↦ supDist x.val y) y.property).trans
    (Finset.le_sup (f := fun x ↦ Λ.sup fun y ↦ supDist x y) x.property)

/-- The distance of two sites in the plane is at most their distance in the graph. -/
theorem supDist_le_dist {x y : ↥Λ} (h : (planeDomainGraph Λ).Reachable x y) :
    supDist x.val y.val ≤ (planeDomainGraph Λ).dist x y := by
  obtain ⟨p, hp⟩ := h.exists_walk_length_eq_dist
  exact supDist_le_of_walk p hp.le

/-- The height that is sufficient for all scales at which a region can be clear in `Λ`. -/
def sufficientHeight (Λ : Finset (ℤ × ℤ)) : ℕ :=
  ⌈Real.log (2 * ((extent Λ : ℝ) + 1) ^ 2 + extent Λ)⌉₊

/-- For the scales `n < (L + 1)²`, `L` the extension of `Λ`, and the points of `Λ`, the heights at
the scales `n` and `2 n` are at most `sufficientHeight Λ`. -/
theorem posHeight_le_sufficientHeight {𝔼 : Type*} {pos : 𝔼 → ↥Λ} {n m : ℕ} (hm1 : 1 ≤ m)
    (hm : m ≤ 2 * n) (hn : n < (extent Λ + 1) ^ 2) (v : ↥Λ) (e : 𝔼) :
    posHeight pos m v.val e ≤ sufficientHeight Λ := by
  refine Nat.ceil_mono (Real.log_le_log ?_ ?_)
  · have : (1 : ℝ) ≤ m := by exact_mod_cast hm1
    positivity
  · have h1 := supDist_le_extent (pos e) v
    have h2 : m + supDist (pos e).val v.val ≤ 2 * (extent Λ + 1) ^ 2 + extent Λ := by omega
    exact_mod_cast h2

/-- At the scales `n ≥ (L + 1)²` a width `n^s`, `s ≥ 1/2`, is larger than `L`. -/
theorem add_one_le_rpow {L n : ℕ} (hn : (L + 1) ^ 2 ≤ n) {s : ℝ} (hs : 1 / 2 ≤ s) :
    (L : ℝ) + 1 ≤ (n : ℝ) ^ s := by
  have hn1 : (1 : ℝ) ≤ n := by
    have : 1 ≤ (L + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
    exact_mod_cast this.trans hn
  calc (L : ℝ) + 1 = (((L : ℝ) + 1) ^ 2) ^ (1 / 2 : ℝ) := by
        rw [← Real.sqrt_eq_rpow, Real.sqrt_sq (by positivity)]
    _ ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by gcongr; exact_mod_cast hn
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hn1 hs

/-- At the scales `n ≥ (L + 1)²` there is nothing to prove: the neighborhood of the collar is the
whole region. -/
theorem collar_eq_univ_of_le (hΛ : (planeDomainGraph Λ).Preconnected) {A : Finset ↥Λ}
    {T : Finset (ℤ × ℤ)} {n : ℕ} (hn : (extent Λ + 1) ^ 2 ≤ n) (hT : (target A T).Nonempty)
    (hclear : IsClear A T n) : collar A T n = Finset.univ := by
  obtain ⟨x, hx⟩ := hT
  obtain ⟨hxA, hxT⟩ := Finset.mem_filter.1 hx
  -- `A` has no boundary
  have hA : A = Finset.univ := by
    rcases (edgeBoundary (planeDomainGraph Λ) A).eq_empty_or_nonempty with h0 | hne
    · exact (eq_empty_or_eq_univ_of_edgeBoundary hΛ h0).resolve_left fun h ↦ by simp [h] at hxA
    · obtain ⟨y, hy, z, hz, h1⟩ := exists_lt_supDist_of_isClear hne ⟨x, hx⟩ hclear
      have h2 : ((supDist y z : ℤ) : ℝ) ≤ extent Λ := by
        exact_mod_cast supDist_le_extent ⟨y, hy⟩ ⟨z, hz⟩
      have h3 := add_one_le_rpow hn (s := (Exponents.beta : ℝ))
        (by norm_num [Exponents.beta, Exponents.boxError])
      linarith
  have hw : extent Λ ≤ width n := Nat.le_floor (by
    have := add_one_le_rpow hn (s := 1 - (Exponents.amplificationEpsilon : ℝ))
      (by norm_num [Exponents.amplificationEpsilon])
    linarith)
  refine Finset.eq_univ_of_forall fun y ↦ Finset.mem_filter.2 ⟨by simp [hA], ?_⟩
  have h1 := (supDist_le_extent x y).trans hw
  rw [mem_ambientDilation_iff]
  refine ⟨x.val, hxT, ?_⟩
  simp only [supDist] at h1
  omega

theorem width_le {n : ℕ} (hn : 1 ≤ n) : width n ≤ n := by
  refine Nat.floor_le_of_le ?_
  calc (n : ℝ) ^ (1 - (Exponents.amplificationEpsilon : ℝ)) ≤ (n : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn)
          (by norm_num [Exponents.amplificationEpsilon])
    _ = n := Real.rpow_one _

/-- A site near the collar of a region of diameter `n` is within distance `2 n + r` of every point
of the region. -/
theorem supDist_le_of_mem_graphNeighborhood_collar {A : Finset ↥Λ} {T : Finset (ℤ × ℤ)} {n : ℕ}
    (hn : 1 ≤ n) (hdiam : ∀ x ∈ T, ∀ y ∈ T, supDist x y ≤ n) {c : ℤ × ℤ} (hc : c ∈ T) {r : ℕ}
    {v : ↥Λ} (hv : v ∈ graphNeighborhood (planeDomainGraph Λ) (collar A T n) r) :
    supDist v.val c ≤ 2 * n + r := by
  obtain ⟨t, ht, htu⟩ := exists_supDist_le_of_mem_graphNeighborhood ⟨c, hc⟩
    (fun x hx ↦ (Finset.mem_filter.1 hx).2) hv
  have h1 : supDist t v.val ≤ width n + r := by exact_mod_cast htu
  have h2 := supDist_triangle v.val t c
  have h3 := hdiam t ht c hc
  have h4 := width_le hn
  rw [supDist_comm] at h1
  omega

end Region

/-- A smaller gap: `γ (1 - |Ψ⟩⟨Ψ|) ≤ γ' (1 - |Ψ⟩⟨Ψ|)` for `γ ≤ γ'`. -/
theorem smul_groundComplement_mono {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ψ : EuclideanSpace ℂ ι} (hΨ : ‖Ψ‖ = 1) {γ γ' : ℝ} (h : γ ≤ γ') :
    (γ : ℂ) • (1 - vecMulVec (WithLp.ofLp Ψ) (star (WithLp.ofLp Ψ))) ≤
      (γ' : ℂ) • (1 - vecMulVec (WithLp.ofLp Ψ) (star (WithLp.ofLp Ψ))) := by
  have hP : IsStarProjection (vecMulVec (WithLp.ofLp Ψ) (star (WithLp.ofLp Ψ))) :=
    Entropy.blankOuterProduct_isStarProjection _ (by simpa using hΨ)
  exact smul_le_smul_of_nonneg_right (by exact_mod_cast h) hP.one_sub.nonneg

/-- A square is at most a constant times a stretched exponential. -/
theorem mul_add_one_sq_le {θ α d m : ℝ} (hθ : 0 < θ) (hα : 0 < α) (hd : 0 ≤ d) (hm : 0 ≤ m) :
    m * (d + 1) ^ 2 ≤ polyStretchedExpBound θ α * m * Real.exp (θ * d ^ α) := by
  have h := one_add_sq_mul_exp_neg_rpow_le_polyStretchedExpBound hθ hα hd
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)] at h
  calc m * (d + 1) ^ 2 = m * (1 + d) ^ 2 := by ring
    _ ≤ m * (polyStretchedExpBound θ α * Real.exp (θ * d ^ α)) := mul_le_mul_of_nonneg_left h hm
    _ = _ := by ring

theorem polyLog_log : PolyLog atTop (fun n : ℕ ↦ n) fun n : ℕ ↦ Real.log n :=
  ⟨1, 1, zero_le_one, Eventually.of_forall fun n ↦ by
    rw [abs_of_nonneg (Real.log_natCast_nonneg n)]; simp⟩

/-! ### The number of states of a site -/

/-- A bound of the logarithm of the number of states of a site near a region of size `n`. -/
def PlanarBounds.dimBound (D : PlanarBounds) (n : ℕ) : ℝ :=
  D.b * (D.logStates * (4 + Real.log n) ^ D.a)

theorem PlanarBounds.dimBound_nonneg (D : PlanarBounds) (n : ℕ) : 0 ≤ D.dimBound n := by
  have h1 := D.logStates_nonneg
  have h2 := Real.log_natCast_nonneg n
  unfold PlanarBounds.dimBound
  positivity

theorem PlanarBounds.polyLog_dimBound (D : PlanarBounds) :
    PolyLog atTop (fun n : ℕ ↦ n) D.dimBound := by
  have hN : Tendsto (fun n : ℕ ↦ n) atTop atTop := tendsto_id
  exact (PolyLog.const hN _).mul ((PolyLog.const hN _).mul
    (((PolyLog.const hN 4).add hN polyLog_log).pow hN D.a))

/-- The bound of the dimensions in the form of the tail at a cut. -/
def PlanarBounds.tailBound (D : PlanarBounds) (n : ℕ) : ℝ :=
  ((2 * (D.supportCard * D.degree) : ℕ) + 1) * (1 + D.supportCard * D.dimBound n)

theorem PlanarBounds.polyLog_tailBound (D : PlanarBounds) :
    PolyLog atTop (fun n : ℕ ↦ n) D.tailBound := by
  have hN : Tendsto (fun n : ℕ ↦ n) atTop atTop := tendsto_id
  exact (PolyLog.const hN _).mul ((PolyLog.const hN 1).add hN
    ((PolyLog.const hN _).mul D.polyLog_dimBound))

theorem PlanarBounds.mul_sq_le_tailBound (D : PlanarBounds) (n b : ℕ) :
    ((2 * (D.supportCard * D.degree) : ℕ) : ℝ) * b * (1 + D.supportCard * D.dimBound n) ^ 2 ≤
      216 * b * (1 + 4 * D.tailBound n) ^ 2 := by
  have h1 := D.dimBound_nonneg n
  set K : ℝ := ((2 * (D.supportCard * D.degree) : ℕ) : ℝ) with hK
  have hK0 : 0 ≤ K := Nat.cast_nonneg _
  set x := 1 + D.supportCard * D.dimBound n with hx
  have hx0 : 0 ≤ x := by positivity
  have h2 : D.tailBound n = (K + 1) * x := rfl
  rw [h2]
  have h3 : K * x ^ 2 ≤ 216 * (1 + 4 * ((K + 1) * x)) ^ 2 := by
    have h4 : 0 ≤ (K + 1) * x := by positivity
    calc K * x ^ 2 ≤ (K + 1) ^ 2 * x ^ 2 := by gcongr; nlinarith
      _ = ((K + 1) * x) ^ 2 := by ring
      _ ≤ 216 * (1 + 4 * ((K + 1) * x)) ^ 2 := by nlinarith
  calc _ = b * (K * x ^ 2) := by ring
    _ ≤ b * (216 * (1 + 4 * ((K + 1) * x)) ^ 2) := by gcongr
    _ = _ := by ring

section Planar

variable {𝔼 κ : Type*} {P : Type} [Fintype 𝔼] [DecidableEq 𝔼] [Fintype P]
  {D : PlanarBounds} {Λ : Finset (ℤ × ℤ)} {pos : 𝔼 → ↥Λ} {T : P → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
  {S : P → Finset 𝔼} {f : κ → ℕ} {u : 𝔼 → κ → ℝ} {o : κ}

namespace IsPlanarHamiltonian

variable (h : IsPlanarHamiltonian D pos T S f u o)
include h

theorem states_mono [Nonempty 𝔼] {M M' : ℕ} (hM : M ≤ M') : states f M ⊆ states f M' :=
  fun _ hl ↦ h.mem_states.2 ((h.mem_states.1 hl).trans hM)

/-- **The number of states of a site** within distance `4 n` of the point `c`, for the heights
`⌈log (n + d(e, c))⌉`: its logarithm is at most a power of `log n`. -/
theorem log_groupDim_posHeight_le [Nonempty 𝔼] {n : ℕ} (hn : 1 ≤ n) {c : ℤ × ℤ} {v : ↥Λ}
    (hv : supDist v.val c ≤ 4 * n) :
    Real.log (groupDim (fun e ↦ states f (posHeight pos n c e)) pos v) ≤ D.dimBound n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : ∀ e ∈ Finset.univ.filter (fun e ↦ pos e = v),
      Real.log (Fintype.card (states f (posHeight pos n c e))) ≤
        D.logStates * (4 + Real.log n) ^ D.a := fun e he ↦ by
    obtain rfl := (Finset.mem_filter.1 he).2
    rw [Fintype.card_coe]
    refine (h.log_card_le_pow e fun l hl ↦ h.mem_states.1 hl).trans ?_
    have h2 : Real.log (n + (supDist (pos e).val c : ℝ)) ≤ 2 + Real.log n := by
      have h3 : (n : ℝ) + (supDist (pos e).val c : ℝ) ≤ Real.exp 2 * n := by
        have h4 : (supDist (pos e).val c : ℝ) ≤ 4 * n := by exact_mod_cast hv
        have h5 : (5 : ℝ) ≤ Real.exp 2 := by
          have h6 := Real.exp_one_gt_d9
          have h7 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
          nlinarith
        nlinarith
      calc _ ≤ Real.log (Real.exp 2 * n) := Real.log_le_log (by positivity) h3
        _ = _ := by rw [Real.log_mul (Real.exp_pos 2).ne' hn0.ne', Real.log_exp]
    have h3 : 0 ≤ Real.log (n + (supDist (pos e).val c : ℝ)) := Real.log_nonneg (by
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      linarith [(Nat.cast_nonneg (supDist (pos e).val c) : (0 : ℝ) ≤ _)])
    have h4 : 1 + (posHeight pos n c e : ℝ) ≤ 4 + Real.log n := by
      have := Nat.ceil_lt_add_one h3
      rw [posHeight]
      linarith
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h4 _) D.logStates_nonneg
  refine (log_groupDim_le v).trans ((Finset.sum_le_card_nsmul _ _ _ h1).trans ?_)
  rw [nsmul_eq_mul, PlanarBounds.dimBound]
  have h2 := D.logStates_nonneg
  have h3 := Real.log_natCast_nonneg n
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h.card_pos_le v) (by positivity)

/-- The sites of a term that crosses a cut are within distance `R` of the cut region. -/
theorem exists_supDist_le_of_mem_crossingTerms {Z : Finset ↥Λ} {p : P}
    (hp : p ∈ crossingTerms (termPositions pos S) Z) {v : ↥Λ} (hv : v ∈ termPositions pos S p) :
    ∃ y ∈ Z, supDist v.val y.val ≤ D.R := by
  obtain ⟨⟨y, hy, hyZ⟩, -⟩ := mem_crossingTerms.1 hp
  have h1 := h.edist_termPositions_le p v hv y hy
  obtain ⟨w, hw⟩ := SimpleGraph.exists_walk_of_edist_ne_top
    (ne_top_of_le_ne_top (ENat.natCast_ne_top D.R) h1)
  exact ⟨y, hyZ, supDist_le_of_walk w (by
    rw [← hw] at h1
    exact_mod_cast h1)⟩

end IsPlanarHamiltonian

end Planar

/-! ### The amplification -/

/-- **The amplification for a planar Hamiltonian without a cutoff.** For all bounds `D`, every
`Δ > 0` and every `C₀` there is `N` with the following property. Let `Ω` be a normalized ground
state with a gap `Δ` on all states of a planar Hamiltonian with the bounds `D`, on links in any
finite connected region `Λ`. Let `s'` be a box that contains all states with heights of at most
`sufficientHeight Λ`, with a weight of at most `1/4` outside. Then the normalized restriction of `Ω`
to `s'`, on the sites of `Λ`, satisfies for every set `A` of sites the amplification bound with the
input constant `C₀`, the constant `1` and the threshold `N`.

**The gap is a hypothesis.** -/
theorem exists_amplification (D : PlanarBounds) {Δ : ℝ} (hΔ : 0 < Δ) (C₀ : ℝ) :
    ∃ N : ℕ, ∀ {𝔼 κ : Type*} {P : Type} [Fintype 𝔼] [DecidableEq 𝔼] [DecidableEq κ] [Fintype P]
      {Λ : Finset (ℤ × ℤ)} {pos : 𝔼 → ↥Λ} {T : P → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
      {S : P → Finset 𝔼} {f : κ → ℕ} {u : 𝔼 → κ → ℝ} {o : κ} {Ω : ConfigL2 𝔼 κ} {E₀ : ℝ},
      Nonempty 𝔼 → (planeDomainGraph Λ).Preconnected → (∀ p, (S p).Nonempty) →
      IsPlanarHamiltonian D pos T S f u o →
      FluxTail.IsGappedGroundState (fun k ↦ ∑ e, u e (k e)) (∑ p, T p) Ω E₀ Δ →
      ∀ s' : 𝔼 → Finset κ, (∀ e, states f (sufficientHeight Λ) ⊆ s' e) →
        ‖cut (Set.range (boxConfig s'))ᶜ Ω‖ ≤ 1 / 2 →
      ∀ A : Finset ↥Λ, Amplification (groupVector pos (boxState Ω s')) A C₀ 1 N := by
  classical
  obtain ⟨n₀, HT⟩ := exists_abs_regionEntropy_posHeight_sub_le D hΔ 101
  set J := D.strength
  have hJ0 : 0 < J := D.strength_pos
  have hΔ2 : 0 < Δ / 2 := half_pos hΔ
  have hp : 1 ≤ constraintPower := by norm_num [constraintPower]
  have hα : 0 < constraintExponent := by rw [constraintExponent_eq]; norm_num
  have hα1 : constraintExponent ≤ 1 := by rw [constraintExponent_eq]; norm_num
  -- the constants of the constraints
  set G₀ := Δ / 2 / SpectralFilter.positiveNormalization constraintPower (Δ / 2 / 2) J
  set G := min G₀ 1
  have hG : 0 < G :=
    lt_min (div_pos hΔ2 (SpectralFilter.positiveNormalization_pos _ _ _)) one_pos
  set C := SpectralFilter.positiveConstraintLocalityConst constraintPower (Δ / 2) J
    (localizationPrefactor D.R 2 2) (1 / 2)
  have hC : 0 ≤ C := SpectralFilter.positiveConstraintLocalityConst_nonneg _ _ _ _ _
  set c₁ := SpectralFilter.positiveConstraintLocalityRate constraintPower (Δ / 2)
    (localizationVelocity D.R D.supportCard (D.degree * J)) (1 / 2)
  have hc₁ : 0 < c₁ := SpectralFilter.positiveConstraintLocalityRate_pos hp hΔ2
    (localizationVelocity_pos _ _ _) one_half_pos
  obtain ⟨a, v₁, γ, ha, hv₁, hγ, hAmp⟩ := exists_amplificationAt hC hc₁ hα hα1
  -- the data at the scale `n`
  set B := D.countConst 3
  have hB1 : 1 ≤ B := one_le_two.trans (D.two_le_countConst (by norm_num))
  set θ := min (c₁ / 2) (c₁ / (4 * (2 : ℝ) ^ constraintExponent)) / 2 with hθ
  have hθ0 : 0 < θ := by positivity
  set Q := polyStretchedExpBound θ constraintExponent
  have hQ1 : 1 ≤ Q := one_le_polyStretchedExpBound hθ0 _
  have hN : Tendsto (fun n : ℕ ↦ n) atTop atTop := tendsto_id
  let μ : ℕ → ℝ := fun n ↦ B * (1 + Real.log n) ^ D.a
  let ν : ℕ → ℝ := fun n ↦ Q * (B * (1 + Real.log n) ^ D.a)
  let d : ℕ → ℝ := D.dimBound
  have hμ : PolyLog atTop (fun n : ℕ ↦ n) μ :=
    (PolyLog.const hN B).mul (((PolyLog.const hN 1).add hN polyLog_log).pow hN D.a)
  have hν : PolyLog atTop (fun n : ℕ ↦ n) ν := (PolyLog.const hN Q).mul hμ
  have hd : PolyLog atTop (fun n : ℕ ↦ n) d := D.polyLog_dimBound
  have hμ1 (n) : 1 ≤ μ n := one_le_mul_of_one_le_of_one_le hB1
    (one_le_pow₀ (by linarith [Real.log_natCast_nonneg n]))
  have hν1 (n) : 1 ≤ ν n := one_le_mul_of_one_le_of_one_le hQ1 (hμ1 n)
  have hμ0 (n) : 0 ≤ μ n := zero_le_one.trans (hμ1 n)
  have hν0 (n) : 0 ≤ ν n := zero_le_one.trans (hν1 n)
  have hd0 (n) : 0 ≤ d n := D.dimBound_nonneg n
  set C₀' := max C₀ 0 + 1
  have hC₀' : 0 ≤ C₀' := by positivity
  have hϑ : 0 ≤ J / (Δ / 2) := by positivity
  obtain ⟨N, hNall⟩ := eventually_atTop.1 (((exists_time_radius hG hc₁ ha hv₁ hγ hC₀' hμ0 hν0 hμ hν
    101).and (eventually_tail_le hϑ D.polyLog_tailBound (2 * (4 * (101 + 2))))).and
      ((((PolyLog.const hN 25).add hN ((PolyLog.const hN 240).mul hd)).eventually_le_rpow hN
        one_pos).and (eventually_ge_atTop (max n₀ (max 2 D.R)))))
  refine ⟨N, fun {𝔼 κ P} _ _ _ _ {Λ pos T' S' f u o Ω E₀} hne hΛ hS h hΩ s' hs' hcut A n hn T hdiam
    hT hclear hcard hX hY hS₀ hI ↦ ?_⟩
  obtain ⟨⟨hscale, htail⟩, hout, hn01⟩ := hNall n hn
  have hn2 : 2 ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn01)
  have hnR' : D.R ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn01)
  have hn1 : 1 ≤ n := by omega
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn0 : (0 : ℝ) < n := by linarith
  -- the large scales
  rcases le_or_gt ((extent Λ + 1) ^ 2) n with hbig | hsmall
  · refine ⟨0, by rw [Nat.cast_zero, one_mul]; positivity, fun Z _ J' hJ' ↦ ?_⟩
    rw [collar_eq_univ_of_le hΛ hbig hT hclear] at hJ'
    have hJ0 : J' = ∅ := Finset.eq_empty_of_forall_notMem fun y hy ↦
      Finset.disjoint_left.1 hJ' hy (subset_graphNeighborhood (Finset.mem_univ y))
    rw [hJ0, regionMutualInformation, Finset.union_empty, regionEntropy_empty _ _
      ((norm_groupVector _).trans (norm_boxState hΩ.norm_eq_one hcut))]
    have : (0 : ℝ) ≤ 1 * ((n : ℝ) ^ 100)⁻¹ := by positivity
    linarith
  -- a point of `T` and the truncated ground state
  obtain ⟨x₀, hx₀⟩ := hT
  obtain ⟨hx₀A, hx₀T⟩ := Finset.mem_filter.1 hx₀
  set c := x₀.val with hc
  set s : 𝔼 → Finset κ := fun e ↦ states f (posHeight pos n c e) with hs
  obtain ⟨E, Φ, hΦ, hgap, hspan, -, Htr⟩ := HT n ((le_max_left _ _).trans hn01) hne h hΩ c
  have hss' : ∀ e, s e ⊆ s' e := fun e ↦
    (h.states_mono (posHeight_le_sufficientHeight hn1 (by omega) hsmall x₀ e)).trans (hs' e)
  obtain ⟨ι, _, an, K, hK, hKgap, hKtail, hKcount⟩ := h.exists_constraints_of_isGapped hS hΔ2 hp
    (by norm_num : (0 : ℝ) ≤ 3) hn1 c (s := s) (fun e l hl ↦ h.mem_states.1 hl) hΦ hgap hspan
  set Ψ : EuclideanSpace ℂ (SiteConfig pos s) := groupVector pos Φ with hΨ
  have hΨ1 : ‖Ψ‖ = 1 := (norm_groupVector _).trans hΦ
  let F : ConstraintFamily (q := groupDim (fun e ↦ s e) pos) Ψ ι G C c₁ constraintExponent :=
    { anchor := an
      term := K
      nonneg := fun i ↦ (hK i).1
      le_one := fun i ↦ (hK i).2.1
      mulVec_eq_zero := fun i ↦ (hK i).2.2
      gap := (smul_groundComplement_mono hΨ1 (min_le_left _ _)).trans hKgap
      tail := hKtail }
  set X := target A T with hXdef
  set S₀ := collar A T n with hS₀def
  -- distances
  have hXc : ∀ v ∈ X, supDist v.val c ≤ n := fun v hv ↦
    hdiam _ (Finset.mem_filter.1 hv).2 _ hx₀T
  have hnear (r : ℕ) (v) (hv : v ∈ graphNeighborhood (planeDomainGraph Λ) S₀ r) :
      supDist v.val c ≤ 2 * n + r :=
    supDist_le_of_mem_graphNeighborhood_collar hn1 hdiam hx₀T hv
  have hS₀c : ∀ v ∈ S₀, supDist v.val c ≤ 2 * n := fun v hv ↦ by
    simpa using hnear 0 v (subset_graphNeighborhood hv)
  have hXS : X ⊆ S₀ := fun x hx ↦ by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hx
    exact Finset.mem_filter.2 ⟨h1, mem_ambientDilation_iff.2 ⟨x.val, h2, by omega, by omega,
      by omega, by omega⟩⟩
  have hdim (v) (hv : supDist v.val c ≤ 4 * n) : Real.log (groupDim (fun e ↦ s e) pos v) ≤ d n :=
    h.log_groupDim_posHeight_le hn1 hv
  -- the transfer of the mutual information
  have Htr' (Z J' : Finset ↥Λ) (hZ : Z ⊆ X) (hZJ : Disjoint Z J') :
      |regionMutualInformation (groupVector pos (boxState Ω s')) Z J' -
        regionMutualInformation Ψ Z J'| ≤ ((n : ℝ) ^ 101)⁻¹ := by
    rw [regionMutualInformation_groupVector, hΨ, regionMutualInformation_groupVector]
    exact (Htr (sitesOver pos Z) (fun e he ↦ hXc _ (hZ (mem_sitesOver.1 he))) s' hss').2 _
      (sitesOver_disjoint hZJ)
  have hpow : ((n : ℝ) ^ 101)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hnR)
  have hdisj : Disjoint X S₀ᶜ := Finset.disjoint_left.2 fun x hx hx' ↦
    Finset.mem_compl.1 hx' (hXS hx)
  set I := regionMutualInformation Ψ X S₀ᶜ with hIdef
  have hI0 : 0 ≤ I := regionMutualInformation_nonneg _ Ψ hΨ1 _ _ hdisj
  have hIle : I ≤ C₀' * (n : ℝ) ^ (1 - (Exponents.amplificationEpsilon : ℝ)) := by
    have h1 := (abs_le.1 (Htr' X S₀ᶜ subset_rfl hdisj)).1
    have h2 : (1 : ℝ) ≤ (n : ℝ) ^ (1 - (Exponents.amplificationEpsilon : ℝ)) :=
      Real.one_le_rpow hnR (by norm_num [Exponents.amplificationEpsilon])
    have h3 : C₀ * (n : ℝ) ^ (1 - (Exponents.amplificationEpsilon : ℝ)) ≤
        max C₀ 0 * (n : ℝ) ^ (1 - (Exponents.amplificationEpsilon : ℝ)) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
    simp only [C₀', add_mul, one_mul]
    linarith
  obtain ⟨t, r, ht, hr, b1, b2, b3⟩ := hscale I hI0 hIle S₀.card hcard
  have hrn : r ≤ n := by
    have : (r : ℝ) ≤ n := hr.trans (by
      calc (n : ℝ) ^ (Exponents.radiusExponent : ℝ) ≤ (n : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hnR (by
              norm_num [Exponents.radiusExponent, Exponents.alpha, Exponents.amplificationPower,
                Exponents.amplificationEpsilon])
        _ = n := Real.rpow_one _)
    exact_mod_cast this
  refine ⟨r, by rwa [one_mul], fun X' hX' J' hJ' ↦ ?_⟩
  -- the number of constraints
  have hcount (x) (y : ℝ) (hy : 0 ≤ y) (hx : (supDist x.val c : ℝ) ≤ 3 * n + y) :
      (F.count x : ℝ) ≤ μ n * (y + 1) ^ 2 := by
    have h1 := hKcount x y hy hx
    exact le_trans (le_of_eq (by rw [ConstraintFamily.count])) h1
  have hmain := hAmp _ _ ι G Ψ hΨ1 F X S₀ hXS 101 n r t ((n : ℝ) ^ ((3 : ℝ) / 5)) (μ n) (ν n)
    (10 * d n) hn2 (min_le_right _ _) ht (by positivity) (hμ1 n)
    (hν1 n) ?_ ?_ ?_ ?_ b1 b2 b3 X' hX' J' hJ'
  · -- back to `Ω`
    have hdisj' : Disjoint X' J' := (hJ'.mono_right
      ((hX'.trans hXS).trans subset_graphNeighborhood)).symm
    have h1 := (abs_le.1 (Htr' X' J' hX' hdisj')).2
    have h2 : 25 + 240 * d n ≤ n := by simpa using (le_abs_self _).trans hout
    have h3 : ((n : ℝ) ^ 100)⁻¹ = n * ((n : ℝ) ^ 101)⁻¹ := by
      rw [pow_succ]
      field_simp
    have h4 : 0 ≤ ((n : ℝ) ^ 101)⁻¹ := by positivity
    rw [one_mul, h3]
    nlinarith [mul_le_mul_of_nonneg_right h2 h4]
  · -- the dimension of the target
    calc ∑ v ∈ X, Real.log (groupDim (fun e ↦ s e) pos v) ≤ X.card • d n :=
          Finset.sum_le_card_nsmul _ _ _ fun v hv ↦ hdim v ((hXc v hv).trans (by omega))
      _ ≤ 10 * d n * (n : ℝ) ^ 2 := by
          have h1 : (X.card : ℝ) ≤ 10 * (n : ℝ) ^ 2 := by
            exact_mod_cast (Finset.card_le_card hXS).trans hcard
          rw [nsmul_eq_mul]
          nlinarith [mul_le_mul_of_nonneg_right h1 (hd0 n)]
  · -- near the region
    intro x hx
    have h1 : supDist x.val c ≤ 3 * n := (hnear r x hx).trans (by omega)
    simpa using hcount x 0 le_rfl (by rw [add_zero]; exact_mod_cast h1)
  · -- far from the region
    intro x y hy hreach
    set z := ((planeDomainGraph Λ).dist x y : ℝ)
    have hz : 0 ≤ z := Nat.cast_nonneg _
    have h1 : supDist x.val c ≤ 3 * n + (planeDomainGraph Λ).dist x y := by
      have h2 := supDist_triangle x.val y.val c
      have h3 := supDist_le_dist hreach
      have h4 := hS₀c y hy
      omega
    refine (hcount x z hz (by simp only [z]; exact_mod_cast h1)).trans ?_
    exact mul_add_one_sq_le hθ0 hα hz (hμ0 n)
  · -- the tails at the three cuts
    intro Z hZ
    have hZS : Z ⊆ S₀ := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hZ
      rcases hZ with rfl | rfl | rfl
      exacts [hXS, Finset.sdiff_subset, subset_rfl]
    have hZb : (edgeBoundary (planeDomainGraph Λ) Z).card ≤ 8 * n := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hZ
      rcases hZ with rfl | rfl | rfl
      exacts [hX, hY, hS₀]
    refine (h.surprisalTail_groupVector_le s hΔ2 hΦ hgap hspan Z (hd0 n) (fun p hp v hv ↦ ?_)
      (by positivity)).trans (le_trans ?_ (htail _ hZb))
    · obtain ⟨y, hyZ, h2⟩ := h.exists_supDist_le_of_mem_crossingTerms hp hv
      have h3 := hS₀c y (hZS hyZ)
      have h4 := supDist_triangle v.val y.val c
      exact hdim v (by omega)
    · have h5 := D.mul_sq_le_tailBound n (edgeBoundary (planeDomainGraph Λ) Z).card
      have h6 : 0 < (1 + J / (Δ / 2)) * (1 + ((2 * (D.supportCard * D.degree) : ℕ) : ℝ) *
          (edgeBoundary (planeDomainGraph Λ) Z).card * (1 + D.supportCard * d n) ^ 2) := by
        positivity
      gcongr

end LocalCutoff

end LGT

end
