/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CompactQEDChargePenalty
import LGTLean.Examples.StrongCouplingAreaLawUntruncated
import LGTLean.Net.ProductTerms.RestrictEntropy
import LGTLean.Reduction.GroundStateBox
import LGTLean.States.PEPS.SubvolumeGauge

/-!
# A sub-volume law for compact QED in 2+1 dimensions without a cutoff, at any coupling with a gap

Compact QED on the `L × L` square lattice acts on the square-summable functions of the integer
fluxes of the links, with no truncation. Let `Ω` be its ground state among the states without static
charges, those that obey the Gauss law, and let the energy have a gap `Δ` above it among these
states. Then the entropy of the outgoing links of the vertices of a square of side `r` is at most
`C r^(1 + e₀)`, with `e₀ < 1`, where `C` and `e₀` depend on the coupling `g ≠ 0` and on `Δ` only,
not on `L` (`LGT.CompactQED.exists_entropy_restrictVector_le_rpow`). The coupling need not be
strong, and nothing is assumed about the states with charges.

The entropy of a density operator on an infinite-dimensional space is not defined in this library.
The statement is made for every finite section: let `Ω_K` be the restriction of `Ω` to the
configurations with fluxes in a finite set `K`, and `p = ‖Ω_K‖²`. Then `p` times the entropy of
`Ω_K / ‖Ω_K‖` is at most `C r^(1 + e₀)`. As `K` grows, `p` tends to one. The entropy is that of the
tensor product of the spaces of the links.

*Proof.* A penalty for static charges that is a sum of few products of phases makes `Ω` the ground
state on all fluxes, with the same gap (`LGT.CompactQED.isGappedGroundState_penalized`). The
Hamiltonian with the penalty, cut to the fluxes `|l_e| ≤ M`, keeps the gap `Δ / 2` for large `M`,
and its ground state tends to `Ω` (`LGT.FluxTail.exists_isGapped_boxMatrix`). The sub-volume law
`LGT.PlanarLinks.exists_regionEntropy_le_rpow_abelian` holds with constants that do not depend on
`M`. A local restriction does not increase the entropy in the weighted form
(`LGT.SiteEntropy.entropy_submatrix_le`), and for a fixed set `K` the entropy is continuous.

**Scope restriction (sub-volume law):** this is not an area law, since `1 + e₀ > 1`. The gap,
uniform in the size of the lattice, is a hypothesis. See `docs/paper-gaps/area_law_subvolume.tex`
and
`docs/conjectures/area_law_2d.md`.

## Main results

* `LGT.CompactQED.configMatrix_penalized_eq_boxMatrix` — the truncated Hamiltonian.
* `LGT.CompactQED.exists_entropy_restrictVector_le_rpow` — **the sub-volume law**.
-/

open ManyBody Matrix LGT.FluxTail LGT.ZNLimit LGT.AbelianFlux LGT.StrongCoupling LGT.PlanarLinks
open LGT.SiteEntropy Filter Topology
open LGT.ProductVacuum (cutMatrix L1)
open scoped lp InnerProductSpace ComplexOrder

noncomputable section

namespace LGT

namespace CompactQED

section Box

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] (Λ : Lattice V E)
  {P : Type*} [Fintype P] (plaq : P → Σ x : V, Λ.Path x x) (g : ℝ)

/-- The Hamiltonian with the fluxes cut off at a finite set `K`, as the matrix of the untruncated
Hamiltonian on a box. -/
theorem configMatrix_hamiltonianKS_eq_boxMatrix (K : Finset ℤ) :
    configMatrix K (hamiltonianKS Λ plaq g) =
      boxMatrix (windowEmb E K) (hopData Λ plaq g).diag (hoppingPart (hopData Λ plaq g)) := by
  classical
  ext i j
  set ψ : ℓ²(E → ℤ, ℂ) := boxIncl (windowEmb E K) (EuclideanSpace.single j 1) with hψ
  have h1 : (ψ : (E → ℤ) → ℂ) = Finsupp.single (windowEmb E K j) (1 : ℂ) := by
    funext l
    by_cases hl : l ∈ Set.range (windowEmb E K)
    · obtain ⟨k, rfl⟩ := hl
      rw [hψ, boxIncl_apply_self, Finsupp.single_apply]
      simp [Pi.single_apply, eq_comm]
    · rw [hψ, boxIncl_apply_of_notMem _ _ hl, Finsupp.single_eq_of_ne]
      rintro rfl
      exact hl ⟨j, rfl⟩
  have h2 : configMatrix K (hamiltonianKS Λ plaq g) i j =
      hamiltonianKS Λ plaq g (Finsupp.single (windowEmb E K j) 1) (windowEmb E K i) := rfl
  rw [h2, hamiltonianKS_apply, ← h1, act_eq, boxMatrix, Matrix.add_apply, of_apply, ← hψ]
  congr 1
  rw [h1, diagonal_apply, Finsupp.single_apply]
  by_cases hij : i = j
  · subst hij
    simp
  · have h3 : windowEmb E K j ≠ windowEmb E K i := fun h ↦ hij ((windowEmb E K).injective h).symm
    simp [hij, h3]

/-- The Hamiltonian with the penalty for static charges and the fluxes cut off at a finite set `K`,
as the matrix of the untruncated Hamiltonian on a box. -/
theorem configMatrix_penalized_eq_boxMatrix (lam : ℝ) (k : ℕ) (K : Finset ℤ) :
    configMatrix K (hamiltonianKS Λ plaq g +
        diagEnd fun l ↦ ((chargePenalty Λ lam k l : ℝ) : ℂ)) =
      boxMatrix (windowEmb E K) (penalized Λ plaq g lam k).diag
        (hoppingPart (penalized Λ plaq g lam k)) := by
  classical
  have h1 : configMatrix K (hamiltonianKS Λ plaq g +
        diagEnd fun l ↦ ((chargePenalty Λ lam k l : ℝ) : ℂ)) =
      configMatrix K (hamiltonianKS Λ plaq g) +
        diagonal fun i ↦ ((chargePenalty Λ lam k (windowEmb E K i) : ℝ) : ℂ) := by
    ext i j
    rw [Matrix.add_apply, configMatrix, configMatrix, of_apply, of_apply, LinearMap.add_apply,
      Finsupp.add_apply, diagEnd_apply, diagonal_apply, Finsupp.single_apply]
    congr 1
    by_cases hij : i = j
    · subst hij
      simp
      rfl
    · have h3 : (fun e ↦ ((j e : ℤ))) ≠ fun e ↦ ((i e : ℤ)) := fun h ↦
        hij ((windowEmb E K).injective h).symm
      rw [ite_eq_right h3, ite_eq_right hij, mul_zero]
  rw [h1, configMatrix_hamiltonianKS_eq_boxMatrix, boxMatrix, boxMatrix, add_right_comm]
  congr 1
  rw [diagonal_add]
  congr 1
  funext i
  simp only [penalized]
  push_cast
  rfl

omit [DecidableEq E] in
/-- The weight outside the fluxes `|l_e| ≤ M` tends to zero. -/
theorem tendsto_norm_cut_window (Ω : ℓ²(E → ℤ, ℂ)) :
    Tendsto (fun M : ℕ ↦ ‖cut (Set.range (windowEmb E (Finset.Icc (-(M : ℤ)) M)))ᶜ Ω‖) atTop
      (𝓝 0) := by
  classical
  have h1 : ∀ B : Set (E → ℤ), ‖cut Bᶜ Ω‖ ^ 2 = ‖Ω‖ ^ 2 - ‖cut B Ω‖ ^ 2 := fun B ↦ by
    have hs := FluxTail.summable_norm_sq Ω
    rw [norm_cut_sq, norm_cut_sq, ← FluxTail.tsum_norm_sq, eq_sub_iff_add_eq,
      ← (hs.indicator _).tsum_add (hs.indicator _)]
    refine tsum_congr fun x ↦ ?_
    by_cases hx : x ∈ B <;> simp [hx]
  have h2 : ∀ M : ℕ, ‖cut (Set.range (windowEmb E (Finset.Icc (-(M : ℤ)) M))) Ω‖ =
      ‖WithLp.toLp 2 (WithLp.ofLp (restrictVector (Finset.Icc (-(M : ℤ)) M) Ω))‖ := fun M ↦ by
    rw [← boxIncl_boxRestr, LinearIsometry.norm_map]
    rfl
  have h3 := (tendsto_norm_restrictVector Ω).pow 2
  have h4 : Tendsto (fun M : ℕ ↦
      ‖cut (Set.range (windowEmb E (Finset.Icc (-(M : ℤ)) M)))ᶜ Ω‖ ^ 2) atTop (𝓝 0) := by
    simp only [h1, h2]
    have h5 := h3.const_sub (‖Ω‖ ^ 2)
    rw [sub_self] at h5
    exact h5
  have h5 := (Real.continuous_sqrt.tendsto _).comp h4
  simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using h5

end Box

/-! ### The weighted entropy of a finite section -/

section Sections

variable {E : Type*} [Fintype E] [DecidableEq E] {B : Finset E}

/-- The weighted entropy of a unit vector is its entropy. -/
theorem weightedEntropy_cutMatrix_of_norm_eq_one {X : E → Type*} [∀ e, Fintype (X e)]
    [∀ e, DecidableEq (X e)] {χ : EuclideanSpace ℂ (Config X)} (hχ : ‖χ‖ = 1) :
    weightedEntropy (cutMatrix B (WithLp.toLp 1 (WithLp.ofLp χ))) = regionEntropy χ B := by
  have h := ProductVacuum.regionState_eq_cutMatrix (A := B) χ
  have h1 : (cutMatrix B (WithLp.toLp 1 (WithLp.ofLp χ)) *
      (cutMatrix B (WithLp.toLp 1 (WithLp.ofLp χ)))ᴴ).trace.re = 1 := by
    rw [← h, trace_regionState_eq_one hχ, Complex.one_re]
  rw [weightedEntropy, h1, Real.negMulLog_one, sub_zero, regionEntropy]
  exact (vonNeumannEntropy_congr h _ _).symm

/-- The restriction to fewer fluxes does not increase the weighted entropy. -/
theorem weightedEntropy_restrictVector_boxIncl_le {K K' : Finset ℤ} (hK : K ⊆ K')
    (χ : EuclideanSpace ℂ (Config fun _ : E ↦ K')) :
    weightedEntropy (cutMatrix B (restrictVector K (boxIncl (windowEmb E K') χ))) ≤
      weightedEntropy (cutMatrix B (WithLp.toLp 1 (WithLp.ofLp χ))) := by
  have h : cutMatrix B (restrictVector K (boxIncl (windowEmb E K') χ)) =
      (cutMatrix B (WithLp.toLp 1 (WithLp.ofLp χ))).submatrix (fun a e ↦ ⟨a e, hK (a e).property⟩)
        fun a e ↦ ⟨a e, hK (a e).property⟩ := by
    ext a b
    rw [Matrix.submatrix_apply, cutMatrix, cutMatrix, Matrix.of_apply, Matrix.of_apply,
      restrictVector_apply]
    refine Eq.trans ?_ (boxIncl_apply_self (windowEmb E K') χ _)
    refine congrArg (fun x ↦ (boxIncl (windowEmb E K') χ : ℓ²(E → ℤ, ℂ)) x) (funext fun e ↦ ?_)
    change ((cutEquiv (fun _ : E ↦ K) B).symm (a, b) e : ℤ) =
      ((cutEquiv (fun _ : E ↦ K') B).symm (fun e ↦ ⟨a e, hK (a e).property⟩,
        fun e ↦ ⟨b e, hK (b e).property⟩) e : ℤ)
    by_cases he : e ∈ B <;> simp [he]
  rw [h]
  refine entropy_submatrix_le _ ?_ ?_ <;>
  · intro a a' haa
    funext e
    have := congrArg Subtype.val (congrFun haa e)
    exact Subtype.ext this

/-- On vectors of norm at most one the weighted entropy is continuous. -/
theorem continuousOn_weightedEntropy_cutMatrix {X : E → Type*} [∀ e, Fintype (X e)]
    [∀ e, DecidableEq (X e)] :
    ContinuousOn (fun v : L1 (Config X) ↦ weightedEntropy (cutMatrix B v))
      {v | ‖WithLp.toLp 2 (WithLp.ofLp v)‖ ≤ 1} := by
  have hc : Continuous fun v : L1 (Config X) ↦ cutMatrix B v * (cutMatrix B v)ᴴ := by
    have h1 : Continuous fun v : L1 (Config X) ↦ cutMatrix B v :=
      continuous_matrix fun a b ↦
        (continuous_apply ((cutEquiv X B).symm (a, b))).comp (PiLp.continuous_ofLp 1 _)
    exact h1.matrix_mul h1.matrix_conjTranspose
  have htr : ∀ v : L1 (Config X), (cutMatrix B v * (cutMatrix B v)ᴴ).trace.re =
      ‖WithLp.toLp 2 (WithLp.ofLp v)‖ ^ 2 := fun v ↦ by
    have h := ProductVacuum.regionState_eq_cutMatrix (A := B) (WithLp.toLp 2 (WithLp.ofLp v))
    have h2 := congrArg (fun M ↦ (Matrix.trace M).re) h
    simp only [trace_regionState, Complex.ofReal_re] at h2
    exact h2.symm
  refine ContinuousOn.sub (Matrix.continuousOn_vonNeumannEntropy
    (fun v ↦ isHermitian_mul_conjTranspose_self (cutMatrix B v)) hc.continuousOn
    fun v hv i ↦ ?_) ?_
  · have hpos := posSemidef_self_mul_conjTranspose (cutMatrix B v)
    refine ⟨hpos.eigenvalues_nonneg i, ?_⟩
    have h1 := hpos.isHermitian.trace_eq_sum_eigenvalues
    have h2 : ∑ i, hpos.isHermitian.eigenvalues i ≤ 1 := by
      have h3 := congrArg Complex.re h1
      rw [htr] at h3
      simp only [Complex.re_sum, Complex.coe_algebraMap, Complex.ofReal_re] at h3
      rw [← h3]
      exact pow_le_one₀ (norm_nonneg _) hv
    exact (Finset.single_le_sum (fun j _ ↦ hpos.eigenvalues_nonneg j) (Finset.mem_univ i)).trans h2
  · exact (Real.continuous_negMulLog.comp
      (Complex.continuous_re.comp (continuous_id.matrix_trace.comp hc))).continuousOn

/-- **A bound of the entropy passes to a limit**, on every finite section: if the unit vector `Ω` is
approximated by unit vectors of finitely many fluxes of entropy at most `c`, then the weighted
entropy of its restriction to the fluxes in `K` is at most `c`. -/
theorem weightedEntropy_restrictVector_le_of_approx {Ω : ℓ²(E → ℤ, ℂ)} (hΩ : ‖Ω‖ = 1)
    {K : Finset ℤ} {c : ℝ}
    (h : ∀ δ : ℝ, 0 < δ → ∃ (K' : Finset ℤ) (Φ : EuclideanSpace ℂ (Config fun _ : E ↦ K')),
      K ⊆ K' ∧ ‖Φ‖ = 1 ∧ regionEntropy Φ B ≤ c ∧ ‖Ω - boxIncl (windowEmb E K') Φ‖ < δ) :
    weightedEntropy (cutMatrix B (restrictVector K Ω)) ≤ c := by
  have hcr : Continuous fun v : ℓ²(E → ℤ, ℂ) ↦ restrictVector K v := by
    refine (PiLp.continuous_toLp 1 _).comp (continuous_pi fun y ↦ ?_)
    exact (lp.evalCLM ℂ (fun _ : E → ℤ ↦ ℂ) 2 (windowEmb E K y)).continuous
  have hcont : ContinuousOn (fun v : ℓ²(E → ℤ, ℂ) ↦
      weightedEntropy (cutMatrix B (restrictVector K v))) {v | ‖v‖ ≤ 1} := by
    have hmaps : Set.MapsTo (fun v : ℓ²(E → ℤ, ℂ) ↦ restrictVector K v) {v | ‖v‖ ≤ 1}
        {v : L1 (Config fun _ : E ↦ K) | ‖WithLp.toLp 2 (WithLp.ofLp v)‖ ≤ 1} := fun v hv ↦ by
      have h1 : WithLp.toLp 2 (WithLp.ofLp (restrictVector K v)) = boxRestr (windowEmb E K) v := rfl
      rw [Set.mem_ofPred_eq, h1]
      exact (norm_boxRestr_le (windowEmb E K) v).trans hv
    exact (continuousOn_weightedEntropy_cutMatrix (B := B) (X := fun _ : E ↦ K)).comp
      hcr.continuousOn hmaps
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.1
    (hcont Ω (show ‖Ω‖ ≤ 1 from hΩ.le)) ε hε
  obtain ⟨K', Φ, hK, hΦ, hS, hd⟩ := h δ hδ
  have h4 := hball (x := boxIncl (windowEmb E K') Φ)
    (show ‖_‖ ≤ (1 : ℝ) by rw [LinearIsometry.norm_map, hΦ])
    (by rw [dist_comm, dist_eq_norm]; exact hd)
  rw [Real.dist_eq] at h4
  have h5 := (weightedEntropy_restrictVector_boxIncl_le (B := B) hK Φ).trans
    ((weightedEntropy_cutMatrix_of_norm_eq_one hΦ).trans_le hS)
  have h6 := (abs_lt.1 h4).1
  linarith

/-- The weighted entropy of a finite section is its weight times the entropy of the normalized
section. -/
theorem sq_mul_regionEntropy_eq {X : E → Type*} [∀ e, Fintype (X e)] [∀ e, DecidableEq (X e)]
    (v : L1 (Config X)) {n : ℝ} (hn : 0 < n) (hv : n = ‖WithLp.toLp 2 (WithLp.ofLp v)‖) :
    n ^ 2 * regionEntropy (((n⁻¹ : ℝ) : ℂ) • WithLp.toLp 2 (WithLp.ofLp v)) B =
      weightedEntropy (cutMatrix B v) := by
  set χ := ((n⁻¹ : ℝ) : ℂ) • WithLp.toLp 2 (WithLp.ofLp v) with hχ
  have hχ1 : ‖χ‖ = 1 := by
    rw [hχ, norm_smul, Complex.norm_real, norm_inv, Real.norm_of_nonneg hn.le, ← hv,
      inv_mul_cancel₀ hn.ne']
  have h2 : cutMatrix B v = (n : ℂ) • cutMatrix B (WithLp.toLp 1 (WithLp.ofLp χ)) := by
    ext a b
    rw [Matrix.smul_apply, cutMatrix, cutMatrix, of_apply, of_apply, hχ]
    change v ((cutEquiv X B).symm (a, b)) =
      (n : ℂ) * (((n⁻¹ : ℝ) : ℂ) * v ((cutEquiv X B).symm (a, b)))
    rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hn.ne', Complex.ofReal_one, one_mul]
  have h3 := ProductVacuum.regionState_eq_cutMatrix (A := B) χ
  rw [h2, weightedEntropy_smul (by rw [← h3, trace_regionState_eq_one hχ1])]
  rw [regionEntropy, vonNeumannEntropy_congr h3 _ (isHermitian_mul_conjTranspose_self _)]

end Sections

/-! ### The sub-volume law -/

/-- The partition function of the electric energy of a link. -/
theorem exists_sum_exp_electric_le {g : ℝ} (hg : g ≠ 0) :
    ∃ Z : ℝ, ∀ A : Finset ℤ, ∑ a ∈ A, Real.exp (-(1 * (g ^ 2 / 2 * (a : ℝ) ^ 2))) ≤ Z := by
  have hb : 0 < g ^ 2 / 2 := by positivity
  have hs : Summable fun a : ℤ ↦ Real.exp (-(1 * (g ^ 2 / 2 * (a : ℝ) ^ 2))) := by
    have h1 : Summable fun n : ℕ ↦ Real.exp (-(1 * (g ^ 2 / 2 * ((n : ℤ) : ℝ) ^ 2))) := by
      refine (Real.summable_exp_nat_mul_of_ge (c := -(g ^ 2 / 2)) (by linarith)
        (f := fun n : ℕ ↦ (n : ℝ) ^ 2) fun n ↦ by
          exact_mod_cast Nat.le_self_pow two_ne_zero n).congr fun n ↦ ?_
      push_cast
      ring_nf
    exact Summable.of_nat_of_neg h1 (by simpa using h1)
  exact ⟨_, fun A ↦ hs.sum_le_tsum A fun _ _ ↦ (Real.exp_pos _).le⟩

/-- At most four links of the square lattice begin or end at a vertex. -/
theorem card_star_le {L : ℕ} (x : Fin (L + 1) × Fin (L + 1)) :
    (Finset.univ.filter fun e ↦ (squareLinks L).src e = x).card +
      (Finset.univ.filter fun e ↦ (squareLinks L).dst e = x).card ≤ 4 := by
  have h1 : (Finset.univ.filter fun e ↦ (squareLinks L).src e = x).card ≤ 2 := by
    refine Finset.card_le_card_of_injOn (t := (Finset.univ : Finset (Fin 2)))
      (fun e : Link L ↦ e.2) (fun _ _ ↦ Finset.mem_univ _) fun e he e' he' h ↦ ?_
    have h2 := (Finset.mem_filter.1 he).2.trans (Finset.mem_filter.1 he').2.symm
    simp only [squareLinks, Prod.mk.injEq, Fin.castSucc_inj] at h2
    exact Prod.ext (Prod.ext h2.1 h2.2) h
  have h2 : (Finset.univ.filter fun e ↦ (squareLinks L).dst e = x).card ≤ 2 := by
    refine Finset.card_le_card_of_injOn (t := (Finset.univ : Finset (Fin 2)))
      (fun e : Link L ↦ e.2) (fun _ _ ↦ Finset.mem_univ _) fun e he e' he' h ↦ ?_
    obtain ⟨v, b⟩ := e
    obtain ⟨v', b'⟩ := e'
    obtain rfl : b = b' := h
    have h3 := (Finset.mem_filter.1 he).2.trans (Finset.mem_filter.1 he').2.symm
    fin_cases b
    · have h4 := (squareLinks_dst_zero v).symm.trans (h3.trans (squareLinks_dst_zero v'))
      simp only [Prod.mk.injEq, Fin.castSucc_inj, Fin.succ_inj] at h4
      exact Prod.ext (Prod.ext h4.1 h4.2) rfl
    · have h4 := (squareLinks_dst_one v).symm.trans (h3.trans (squareLinks_dst_one v'))
      simp only [Prod.mk.injEq, Fin.castSucc_inj, Fin.succ_inj] at h4
      exact Prod.ext (Prod.ext h4.1 h4.2) rfl
  omega

/-- **The penalty for static charges on the square lattice.** For `g ≠ 0` and `Δ > 0` there are
`λ ≥ 0` and `k` such that, for every `L`, a ground state among the states without static charges,
with a gap `Δ` among these states, is a ground state with gap `Δ` of the Hamiltonian with the
penalty `λ ∑_v (1 - cos (2π ρ_v / k))` on all fluxes. -/
theorem exists_isGappedGroundState_penalized {g : ℝ} (hg : g ≠ 0) {Δ : ℝ} (hΔ : 0 < Δ) :
    ∃ (lam : ℝ) (k : ℕ), 0 ≤ lam ∧ ∀ (L : ℕ) (Ω : ℓ²(Link L → ℤ, ℂ)) (E₀ : ℝ),
      (hopData (squareLinks L) (plaquettes L) g).IsGappedGroundStateOn
        (fluxSector (squareLinks L) 0) Ω E₀ Δ →
      (penalized (squareLinks L) (plaquettes L) g lam k).IsGappedGroundState Ω E₀ Δ := by
  have hg2 : 0 < g ^ 2 := by positivity
  obtain ⟨k, hk⟩ := exists_nat_ge (4 * Δ / g ^ 2 + 2)
  have hk2 : (2 : ℝ) ≤ k := le_trans (le_add_of_nonneg_left (by positivity)) hk
  have hk0 : 0 < k := by
    have : (0 : ℝ) < k := by linarith
    exact_mod_cast this
  have hkΔ : ((4 : ℕ) : ℝ) * Δ ≤ g ^ 2 / 2 * (2 * k - ((4 : ℕ) : ℝ)) := by
    have h1 : 4 * Δ / g ^ 2 ≤ k - 2 := by linarith
    rw [div_le_iff₀ hg2] at h1
    push_cast
    linarith
  have hcos : 0 < 1 - Real.cos (2 * Real.pi / k) := by
    have h1 := Real.cos_lt_cos_of_nonneg_of_le_pi (x := 0) (y := 2 * Real.pi / k) le_rfl
      (by rw [div_le_iff₀ (by linarith)]; nlinarith [Real.pi_pos]) (by positivity)
    rw [Real.cos_zero] at h1
    linarith
  set lam := Δ / (1 - Real.cos (2 * Real.pi / k)) with hlam
  have hlam0 : 0 ≤ lam := by positivity
  exact ⟨lam, k, hlam0, fun L Ω E₀ hsec ↦ isGappedGroundState_penalized hg hΔ hsec hlam0 (D := 4)
    (by norm_num) hk0 card_star_le hkΔ (by rw [hlam, div_mul_cancel₀ _ hcos.ne'])⟩

/-- The phases `exp (± 2π i l / k)` of the penalty for static charges. -/
def penaltyPhase (L k : ℕ) (x : Fin (L + 1) × Fin (L + 1)) (e : Link L) (a : ℤ) : ℂ :=
  Complex.exp ((2 * Real.pi / k * (((if (squareLinks L).src e = x then a else 0) -
    if (squareLinks L).dst e = x then a else 0 : ℤ) : ℝ) : ℝ) * Complex.I)

theorem isVertexPhase_penaltyPhase (L k : ℕ) : IsVertexPhase (penaltyPhase L k) where
  norm_le x e a := (Complex.norm_exp_ofReal_mul_I _).le
  eq_one x e he a := by
    have h1 : ¬(squareLinks L).src e = x ∧ ¬(squareLinks L).dst e = x := by
      simpa [PlanarLinks.vertexStar] using he
    simp [penaltyPhase, h1.1, h1.2]
  zero x e := by simp [penaltyPhase]

theorem re_prod_penaltyPhase {L k : ℕ} (x : Fin (L + 1) × Fin (L + 1)) (l : Link L → ℤ) :
    (∏ e, penaltyPhase L k x e (l e)).re =
      Real.cos (2 * Real.pi * (squareLinks L).divergence l x / k) := by
  simp only [penaltyPhase]
  rw [← Complex.exp_sum, ← Finset.sum_mul, ← Complex.ofReal_sum, Complex.exp_ofReal_mul_I_re,
    ← Finset.mul_sum]
  congr 1
  rw [Lattice.divergence, ← Int.cast_sum, Finset.sum_sub_distrib]
  ring

/-- **A sub-volume law for compact QED in 2+1 dimensions without a cutoff.** For every coupling
`g ≠ 0` and every `Δ > 0` there are `C ≥ 0` and `e₀ ∈ (0, 1)` with the following property. Let `Ω`
be a normalized ground state of the untruncated Kogut–Susskind Hamiltonian
`(g²/2) ∑_e l_e² - (1/(2g²)) ∑_p (U_p + U_p†)` on the links of the `L × L` square lattice, for any
`L`, among the states without static charges, with a gap `Δ` among these states. For a rectangle `Q`
of side `r` and a finite set `K` of fluxes let `Ω_K` be the restriction of `Ω` to the configurations
with fluxes in `K`, not zero, and `n = ‖Ω_K‖`. Then

`n² S(Ω_K / n) ≤ C r^(1 + e₀)`,

`S` the entropy of the outgoing links of the vertices in `Q`. The weight `n²` tends to one as `K`
grows, so this bounds the entropy of `Ω`. -/
theorem exists_entropy_restrictVector_le_rpow {g : ℝ} (hg : g ≠ 0) {Δ : ℝ} (hΔ : 0 < Δ) :
    ∃ C e₀ : ℝ, 0 ≤ C ∧ 0 < e₀ ∧ e₀ < 1 ∧
      ∀ (L : ℕ) (Ω : ℓ²(Link L → ℤ, ℂ)) (E₀ : ℝ),
        (hopData (squareLinks L) (plaquettes L) g).IsGappedGroundStateOn
          (fluxSector (squareLinks L) 0) Ω E₀ Δ →
        ∀ (Q : IntRect) (K : Finset ℤ) (n : ℝ), 0 < n →
          n = ‖WithLp.toLp 2 (WithLp.ofLp (restrictVector K Ω))‖ →
          n ^ 2 * regionEntropy (((n⁻¹ : ℝ) : ℂ) •
            WithLp.toLp 2 (WithLp.ofLp (restrictVector K Ω))) (boxLinks L Q) ≤
              C * (Q.size : ℝ) ^ (1 + e₀) := by
  classical
  obtain ⟨Z, hZ⟩ := exists_sum_exp_electric_le hg
  obtain ⟨lam, k, hlam0, hpen⟩ := exists_isGappedGroundState_penalized hg hΔ
  obtain ⟨C, e₀, hC, h0, h1, H⟩ := exists_regionEntropy_le_rpow_abelian
    (f := fun a : ℤ ↦ g ^ 2 / 2 * (a : ℝ) ^ 2) (by simp) (-((g ^ 2)⁻¹ / 2)) hlam0 (half_pos hΔ)
    zero_le_one hZ
  refine ⟨C, e₀, hC, h0, h1, fun L Ω E₀ hsec Q K n hn hnK ↦ ?_⟩
  have hΩ := hpen L Ω E₀ hsec
  set 𝓗 := penalized (squareLinks L) (plaquettes L) g lam k
  set B := boxLinks L Q
  have hΩ' := hΩ.isGappedGroundState
  set τ : ℝ := ‖hoppingPart 𝓗‖
  -- the truncated ground states
  have hη := tendsto_norm_cut_window (E := Link L) Ω
  have hsmall : ∀ᶠ M : ℕ in atTop,
      ‖cut (Set.range (windowEmb (Link L) (Finset.Icc (-(M : ℤ)) M)))ᶜ Ω‖ ≤ 1 / 2 ∧
        4 * τ * ‖cut (Set.range (windowEmb (Link L) (Finset.Icc (-(M : ℤ)) M)))ᶜ Ω‖ ≤ Δ := by
    have h2 := hη.const_mul (4 * τ)
    rw [mul_zero] at h2
    exact (hη.eventually (ge_mem_nhds (by norm_num))).and (h2.eventually (ge_mem_nhds hΔ))
  have hex : ∀ᶠ M : ℕ in atTop, ∃ Φ : EuclideanSpace ℂ
      (Config fun _ : Link L ↦ (Finset.Icc (-(M : ℤ)) M : Finset ℤ)), ‖Φ‖ = 1 ∧
        regionEntropy Φ B ≤ C * (Q.size : ℝ) ^ (1 + e₀) ∧
        ‖Ω - boxIncl (windowEmb (Link L) _) Φ‖ ≤
          2 * ‖cut (Set.range (windowEmb (Link L) (Finset.Icc (-(M : ℤ)) M)))ᶜ Ω‖ *
            (1 + 2 * τ / Δ) := by
    filter_upwards [hsmall] with M hM
    obtain ⟨E, Φ, -, hΦ, hgap, hspan, hdist⟩ := exists_isGapped_boxMatrix
      (e := windowEmb (Link L) (Finset.Icc (-(M : ℤ)) M)) (isSelfAdjoint_hoppingPart 𝓗) le_rfl hΔ
      hΩ' le_rfl hM.1 hM.2
    rw [← configMatrix_penalized_eq_boxMatrix] at hgap hspan
    refine ⟨Φ, hΦ, ?_, hdist⟩
    refine H L _ (Finset.mem_Icc.2 ⟨by omega, by omega⟩) (fun p ↦ (plaquette p).flow)
      (penaltyPhase L k) _ (fun p e he ↦ (plaquette p).flow_eq_zero_of_notMem_links he)
      (isVertexPhase_penaltyPhase L k) ?_ E Φ hΦ hgap hspan Q
    refine congrArg₂ _ ?_ (congrArg _ (funext fun l ↦ ?_))
    swap
    · rw [chargePenalty, Finset.mul_sum]
      simp only [re_prod_penaltyPhase]
    rw [hamiltonianKS_eq, ← diagEnd_const_mul]
    simp only [plaquettes, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum,
      Complex.ofReal_pow, Complex.ofReal_intCast]
  have hKM : ∀ᶠ M : ℕ in atTop, K ⊆ Finset.Icc (-(M : ℤ)) M := by
    filter_upwards [eventually_ge_atTop (K.sup Int.natAbs)] with M hM a ha
    have h2 : a.natAbs ≤ M := (Finset.le_sup (f := Int.natAbs) ha).trans hM
    rw [Finset.mem_Icc]
    omega
  rw [sq_mul_regionEntropy_eq _ hn hnK]
  refine weightedEntropy_restrictVector_le_of_approx hΩ'.norm_eq_one fun δ hδ ↦ ?_
  have h2 : ∀ᶠ M : ℕ in atTop,
      2 * ‖cut (Set.range (windowEmb (Link L) (Finset.Icc (-(M : ℤ)) M)))ᶜ Ω‖ *
        (1 + 2 * τ / Δ) < δ := by
    have h3 := (hη.const_mul 2).mul_const (1 + 2 * τ / Δ)
    rw [mul_zero, zero_mul] at h3
    exact h3.eventually (gt_mem_nhds hδ)
  obtain ⟨M, ⟨Φ, hΦ, hS, hd⟩, hK, hM⟩ := (hex.and (hKM.and h2)).exists
  exact ⟨_, Φ, hK, hΦ, hS, hd.trans_lt hM⟩

end CompactQED

end LGT

end
