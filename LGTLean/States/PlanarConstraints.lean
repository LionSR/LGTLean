/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.FilteredSurprisal
import LGTLean.Net.GroupedSites
import LGTLean.Net.InvariantFilter.ProductSymmetry
import LGTLean.Net.ProductTerms.PositiveConstraints
import LGTLean.Net.ProductTerms.TruncatedConstraints
import LGTLean.Reduction.BoxCompression
import LGTLean.States.PlanarEntropy
import LGTLean.States.ScanScales
import QICLean.ManyBody.Hamiltonian.PlaneLocality

/-!
# Positive constraints for the ground state of a planar Hamiltonian with a cutoff

Let `H = Σ_e u_e(k_e) + Σ_p T_p` be a planar Hamiltonian (`LGT.LocalCutoff.IsPlanarHamiltonian`)
with links in a finite region `Λ`. With finitely many states of every link, the links at a position
together are one site of `Λ` (`ManyBody.groupEquiv`), and the Hamiltonian is a sum of on-site
energies, whose norms grow with the heights, and of terms of finite range, whose norms do not
(`LGT.LocalCutoff.sum_terms_eq_boxMatrix`). For the heights `⌈log (n + d(e, c))⌉` its ground state
is characterized by positive constraints with a gap and with tails that depend neither on `Λ` nor on
`n`. A site at distance at most `r n + d` from the point `c` anchors at most
`B (1 + log n)^a (d + 1)²` of them, with `a` the power in the bound `u_e ≤ c (1 + f)^a`
(`LGT.LocalCutoff.IsPlanarHamiltonian.exists_constraints`).

**The gap of the Hamiltonian is assumed only on the vectors that are invariant under a local
symmetry (`LGT.LocalCutoff.IsPlanarSymmetry`).** The constraints have a gap on all vectors
nevertheless: the projections onto the vectors that are not invariant under one member of the
symmetry are among them.

**The tail at a cut** (`LGT.LocalCutoff.IsPlanarHamiltonian.surprisalTail_groupVector_le`). The
logarithm of the spectrum of the reduced state on a set of sites is concentrated, with a width given
by the number of the edges at its boundary and by the number of states of the sites near the
boundary. The on-site energies do not enter.

**The gap is a hypothesis, and no area law is proved here.** The statements mention no gauge theory.

## References

* OpenAI, *A two-dimensional area law from a global spectral gap*, September 24, 2026, Lemma 3.1, as
  formalized in QICLean. The manuscript was not consulted for this file; the number is that recorded
  in QICLean.
-/

open ManyBody Matrix Entropy LGT.FluxTail LGT.ProductTerms LGT.AreaLawInterface
open TNLean.PEPS TNLean.PEPS.AreaLaw
open scoped lp Matrix.Norms.L2Operator ComplexConjugate MatrixOrder ComplexOrder

noncomputable section

namespace LGT

namespace LocalCutoff

/-! ### The numbers -/

namespace PlanarBounds

variable (D : PlanarBounds)

/-- A positive bound of the norm of a term. -/
def strength : ℝ := D.τ + 1

/-- A bound of the number of positions of a term. -/
def supportCard : ℕ := 2 * (D.R + 1) ^ 2

/-- A bound of the number of terms at a position. -/
def degree : ℕ := D.b * D.n

theorem strength_pos : 0 < D.strength := by have := D.τ_nonneg; unfold strength; linarith

/-- The constant in the number of constraints at a site within distance `r n + d` of the center of
the scale `n`. -/
def countConst (r : ℝ) : ℝ :=
  D.b * D.c * (2 + Real.log (1 + r)) ^ D.a * (3 * (D.a.factorial : ℝ)) / D.strength + 2 +
    2 * D.degree

theorem two_le_countConst {r : ℝ} (hr : 0 ≤ r) : 2 ≤ D.countConst r := by
  have h1 := D.strength_pos
  have h2 := D.c_nonneg
  have h3 : 0 ≤ Real.log (1 + r) := Real.log_nonneg (by linarith)
  have h4 : 0 ≤ D.b * D.c * (2 + Real.log (1 + r)) ^ D.a * (3 * (D.a.factorial : ℝ)) /
      D.strength := by positivity
  have h5 : (0 : ℝ) ≤ D.degree := Nat.cast_nonneg _
  unfold countConst
  linarith

/-- The gap of the constraints. -/
def constraintGap (q : ℕ) (δ : ℝ) : ℝ :=
  min (δ / SpectralFilter.positiveNormalization q (δ / 2) D.strength) 1

theorem constraintGap_pos (q : ℕ) {δ : ℝ} (hδ : 0 < δ) : 0 < D.constraintGap q δ :=
  lt_min (div_pos hδ (SpectralFilter.positiveNormalization_pos _ _ _)) one_pos

theorem constraintGap_le_one (q : ℕ) (δ : ℝ) : D.constraintGap q δ ≤ 1 := min_le_right _ _

/-- The rate of the tails of the constraints. -/
def constraintRate (q : ℕ) (δ : ℝ) : ℝ :=
  SpectralFilter.positiveConstraintLocalityRate q δ
    (localizationVelocity D.R D.supportCard (D.degree * D.strength)) (1 / 2)

theorem constraintRate_pos {q : ℕ} (hq : 1 ≤ q) {δ : ℝ} (hδ : 0 < δ) : 0 < D.constraintRate q δ :=
  SpectralFilter.positiveConstraintLocalityRate_pos hq hδ (localizationVelocity_pos _ _ _)
    one_half_pos

/-- The constant of the tails of the constraints. The second number is for the constraints of the
symmetry, which have the range `R`. -/
def constraintConst (q : ℕ) (δ : ℝ) : ℝ :=
  max (SpectralFilter.positiveConstraintLocalityConst q δ D.strength
    (localizationPrefactor D.R 2 2) (1 / 2))
    (2 * Real.exp (D.constraintRate q δ * (D.R : ℝ) ^ SpectralFilter.kernelExponent q))

theorem constraintConst_nonneg (q : ℕ) (δ : ℝ) : 0 ≤ D.constraintConst q δ :=
  le_max_of_le_right (by positivity)

end PlanarBounds

/-- A power of `1 + log x` is at most a constant times `x²`. -/
theorem one_add_log_pow_le {x : ℝ} (hx : 1 ≤ x) (a : ℕ) :
    (1 + Real.log x) ^ a ≤ 3 * (a.factorial : ℝ) * x ^ 2 := by
  have h5 := Real.pow_div_factorial_le_exp (1 + Real.log x) (by linarith [Real.log_nonneg hx]) a
  rw [div_le_iff₀ (by positivity), Real.exp_add, Real.exp_log (by linarith)] at h5
  refine h5.trans ?_
  have h6 : Real.exp 1 * x ≤ 3 * x ^ 2 := by nlinarith [Real.exp_one_lt_d9]
  calc _ ≤ 3 * x ^ 2 * (a.factorial : ℝ) := by gcongr
    _ = _ := by ring

/-- **The heights near and far from a region of size `n`**: a power of `⌈log (n + m)⌉` with
`m ≤ r n + d` is at most a constant times the power of `1 + log n` times `(d + 1)²`. -/
theorem one_add_height_pow_le {n m : ℕ} (hn : 1 ≤ n) {r d : ℝ} (hr : 0 ≤ r) (hd : 0 ≤ d)
    (hm : (m : ℝ) ≤ r * n + d) (a : ℕ) :
    (1 + (⌈Real.log (n + (m : ℝ))⌉₊ : ℝ)) ^ a ≤
      (2 + Real.log (1 + r)) ^ a * (3 * (a.factorial : ℝ)) *
        ((1 + Real.log n) ^ a * (d + 1) ^ 2) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hln : 0 ≤ Real.log n := Real.log_nonneg hn1
  have hlr : 0 ≤ Real.log (1 + r) := Real.log_nonneg (by linarith)
  have hld : 0 ≤ Real.log (1 + d) := Real.log_nonneg (by linarith)
  have h1 : Real.log (n + (m : ℝ)) ≤ Real.log n + Real.log (1 + r) + Real.log (1 + d) := by
    rw [← Real.log_mul (by positivity) (by positivity),
      ← Real.log_mul (by positivity) (by positivity)]
    refine Real.log_le_log (by positivity) ?_
    nlinarith [mul_nonneg hr hd, mul_nonneg (mul_nonneg hr hd) (by linarith : (0 : ℝ) ≤ n),
      mul_le_mul_of_nonneg_right hn1 hd]
  have h2 := Nat.ceil_lt_add_one (Real.log_nonneg (by linarith : (1 : ℝ) ≤ n + (m : ℝ)))
  have h3 : 1 + (⌈Real.log (n + (m : ℝ))⌉₊ : ℝ) ≤
      (2 + Real.log (1 + r)) * (1 + Real.log n) * (1 + Real.log (1 + d)) := by
    have e1 := mul_nonneg hlr hln
    have e2 := mul_nonneg hlr hld
    have e3 := mul_nonneg hln hld
    have e4 := mul_nonneg e1 hld
    nlinarith
  have h4 : (1 + Real.log (1 + d)) ^ a ≤ 3 * (a.factorial : ℝ) * (d + 1) ^ 2 := by
    rw [add_comm d 1]
    exact one_add_log_pow_le (by linarith) a
  calc _ ≤ ((2 + Real.log (1 + r)) * (1 + Real.log n) * (1 + Real.log (1 + d))) ^ a := by gcongr
    _ = (2 + Real.log (1 + r)) ^ a * (1 + Real.log n) ^ a * (1 + Real.log (1 + d)) ^ a := by
        rw [mul_pow, mul_pow]
    _ ≤ (2 + Real.log (1 + r)) ^ a * (1 + Real.log n) ^ a *
          (3 * (a.factorial : ℝ) * (d + 1) ^ 2) := by gcongr
    _ = _ := by ring

/-! ### The terms on the sites -/

section Terms

variable {𝔼 κ P : Type*} [Fintype 𝔼] [DecidableEq 𝔼] [DecidableEq κ] [Fintype P]
  {Λ : Finset (ℤ × ℤ)}

/-- The configurations of the sites of `Λ`, each with the states in `s` of the links there. -/
abbrev SiteConfig (pos : 𝔼 → ↥Λ) (s : 𝔼 → Finset κ) : Type :=
  Config fun v : ↥Λ ↦ Fin (groupDim (fun e ↦ s e) pos v)

/-- The energy of the links at a position. -/
def siteTerm (pos : 𝔼 → ↥Λ) (s : 𝔼 → Finset κ) (u : 𝔼 → κ → ℝ) (v : ↥Λ) :
    Matrix (SiteConfig pos s) (SiteConfig pos s) ℂ :=
  reindex (groupEquiv (fun e ↦ s e) pos) (groupEquiv (fun e ↦ s e) pos)
    (diagonal fun x ↦ ((∑ e with pos e = v, u e (x e) : ℝ) : ℂ))

/-- The positions of the links of a term. -/
def termPositions (pos : 𝔼 → ↥Λ) (S : P → Finset 𝔼) (p : P) : Finset ↥Λ := (S p).image pos

/-- **The terms `T_p` on the sites**, with the states of the links in `s`. -/
def siteInteraction {T : P → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {S : P → Finset 𝔼}
    (hT : ∀ p, T p ∈ (configNet 𝔼 κ).region (S p)) (pos : 𝔼 → ↥Λ) (s : 𝔼 → Finset κ) :
    Interaction (fun v : ↥Λ ↦ Fin (groupDim (fun e ↦ s e) pos v)) (termPositions pos S) where
  term p := reindex (groupEquiv (fun e ↦ s e) pos) (groupEquiv (fun e ↦ s e) pos)
    (compressMatrix (boxConfig s) (T p))
  mem p := reindex_groupEquiv_mem_supportedOperators
    (fun _ he ↦ Finset.mem_image_of_mem pos he) (compressMatrix_boxConfig_mem (hT p) s)

variable {pos : 𝔼 → ↥Λ} {T : P → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {S : P → Finset 𝔼}

/-- **The truncated Hamiltonian is the sum of the terms on the sites.** -/
theorem sum_terms_eq_boxMatrix (hT : ∀ p, T p ∈ (configNet 𝔼 κ).region (S p))
    (s : 𝔼 → Finset κ) (u : 𝔼 → κ → ℝ) :
    ∑ v, siteTerm pos s u v + ∑ p, (siteInteraction hT pos s).term p =
      reindex (groupEquiv (fun e ↦ s e) pos) (groupEquiv (fun e ↦ s e) pos)
        (boxMatrix (boxConfig s) (fun k ↦ ∑ e, u e (k e)) (∑ p, T p)) := by
  rw [boxMatrix_eq_add_compressMatrix]
  ext σ τ
  rw [Matrix.add_apply, Matrix.sum_apply, Matrix.sum_apply, reindex_apply, submatrix_apply,
    Matrix.add_apply]
  congr 1
  · simp only [siteTerm, reindex_apply, submatrix_apply, diagonal_apply]
    split_ifs with h
    · rw [← Complex.ofReal_sum]
      refine congrArg _ ?_
      rw [Finset.sum_fiberwise_of_maps_to (g := pos) fun _ _ ↦ Finset.mem_univ _]
      rfl
    · exact Finset.sum_const_zero
  · rw [compressMatrix_apply, sum_apply, lp.coeFn_sum, Finset.sum_apply]
    rfl

theorem siteTerm_mem (s : 𝔼 → Finset κ) (u : 𝔼 → κ → ℝ) (v : ↥Λ) :
    siteTerm pos s u v ∈ supportedOperators _ {v} := by
  refine reindex_groupEquiv_mem_supportedOperators (S := Finset.univ.filter fun e ↦ pos e = v)
    (fun e he ↦ by simpa using he) (diagonal_mem_supportedOperators fun x y h ↦ ?_)
  refine congrArg _ (Finset.sum_congr rfl fun e he ↦ ?_)
  rw [h e he]

theorem isHermitian_siteTerm (s : 𝔼 → Finset κ) (u : 𝔼 → κ → ℝ) (v : ↥Λ) :
    (siteTerm pos s u v).IsHermitian :=
  (isHermitian_diagonal_of_self_adjoint _ (funext fun _ ↦ Complex.conj_ofReal _)).submatrix _

omit [Fintype P] in
theorem isHermitian_siteInteraction (hT : ∀ p, T p ∈ (configNet 𝔼 κ).region (S p))
    (hsa : ∀ p, IsSelfAdjoint (T p)) (s : 𝔼 → Finset κ) (p : P) :
    ((siteInteraction hT pos s).term p).IsHermitian := by
  have h := isHermitian_boxMatrix (e := boxConfig s) (d := fun _ ↦ 0) (hsa p)
  rw [boxMatrix_eq_add_compressMatrix] at h
  have h1 : (compressMatrix (boxConfig s) (T p)).IsHermitian := by simpa using h
  exact h1.submatrix _

omit [Fintype P] in
theorem norm_siteInteraction_le (hT : ∀ p, T p ∈ (configNet 𝔼 κ).region (S p)) {τ : ℝ}
    (hτ : ∀ p, ‖T p‖ ≤ τ) (s : 𝔼 → Finset κ) (p : P) :
    ‖(siteInteraction hT pos s).term p‖ ≤ τ :=
  (Matrix.l2_opNorm_reindex_equiv _ _).trans_le ((norm_compressMatrix_le _ _).trans (hτ p))

end Terms

/-! ### The constraints -/

section Constraints

variable {𝔼 κ : Type*} {P : Type} [Fintype 𝔼] [DecidableEq 𝔼] [DecidableEq κ] [Fintype P]
  {D : PlanarBounds} {Λ : Finset (ℤ × ℤ)} {pos : 𝔼 → ↥Λ} {T : P → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
  {S : P → Finset 𝔼} {f : κ → ℕ} {u : 𝔼 → κ → ℝ} {o : κ}

namespace IsPlanarHamiltonian

variable (h : IsPlanarHamiltonian D pos T S f u o)
include h

omit [DecidableEq κ] in
theorem edist_termPositions_le (p : P) : ∀ x ∈ termPositions pos S p,
    ∀ y ∈ termPositions pos S p, (planeDomainGraph Λ).edist x y ≤ D.R := fun x hx y hy ↦ by
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hx
  obtain ⟨e', he', rfl⟩ := Finset.mem_image.1 hy
  exact h.edist_le p e he e' he'

omit [DecidableEq κ] in
/-- A term acts on at most `2 (R + 1)²` sites. -/
theorem card_termPositions_le (p : P) : (termPositions pos S p).card ≤ D.supportCard := by
  rcases (termPositions pos S p).eq_empty_or_nonempty with h0 | ⟨x, hx⟩
  · rw [h0]; exact Nat.zero_le _
  · have h1 : termPositions pos S p ⊆ graphBall (planeDomainGraph Λ) x D.R := fun y hy ↦
      mem_graphBall.2 (h.edist_termPositions_le p x hx y hy)
    have h2 := card_graphBall_planeDomainGraph_le x D.R
    have h3 : (graphBall (planeDomainGraph Λ) x D.R).card ≤ D.supportCard := by
      unfold PlanarBounds.supportCard; exact_mod_cast h2
    exact (Finset.card_le_card h1).trans h3

omit [DecidableEq κ] in
/-- At most `b n` terms act on a site. -/
theorem card_filter_mem_termPositions_le (v : ↥Λ)
    [DecidablePred fun p ↦ v ∈ termPositions pos S p] :
    (Finset.univ.filter fun p ↦ v ∈ termPositions pos S p).card ≤ D.degree := by
  classical
  have h1 : (Finset.univ.filter fun p ↦ v ∈ termPositions pos S p) ⊆
      (Finset.univ.filter fun e ↦ pos e = v).biUnion fun e ↦
        Finset.univ.filter fun p ↦ e ∈ S p := fun p hp ↦ by
    obtain ⟨e, he, hv⟩ := Finset.mem_image.1 (Finset.mem_filter.1 hp).2
    exact Finset.mem_biUnion.2 ⟨e, Finset.mem_filter.2 ⟨Finset.mem_univ _, hv⟩,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, he⟩⟩
  refine (Finset.card_le_card h1).trans (Finset.card_biUnion_le.trans ?_)
  refine (Finset.sum_le_card_nsmul _ _ D.n fun e _ ↦ ?_).trans ?_
  · convert h.card_le e
  · rw [smul_eq_mul]
    exact Nat.mul_le_mul_right _ (h.card_pos_le v)

theorem norm_term_le_strength (s : 𝔼 → Finset κ) (p : P) :
    ‖(siteInteraction h.mem pos s).term p‖ ≤ D.strength :=
  (norm_siteInteraction_le h.mem h.norm_le s p).trans (by unfold PlanarBounds.strength; linarith)

/-- The energy of a site is at most `b c (1 + m)^a` if the heights of its links are at most `m`. -/
theorem norm_siteTerm_le {s : 𝔼 → Finset κ} {v : ↥Λ} {m : ℕ}
    (hs : ∀ e, pos e = v → ∀ l ∈ s e, f l ≤ m) :
    ‖siteTerm pos s u v‖ ≤ D.b * D.c * (1 + m) ^ D.a := by
  have hc := D.c_nonneg
  refine (Matrix.l2_opNorm_reindex_equiv _ _).trans_le ?_
  rw [l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun x ↦ ?_
  have h0 : 0 ≤ ∑ e with pos e = v, u e (x e) := Finset.sum_nonneg fun e _ ↦ h.energy_nonneg e _
  rw [Complex.norm_real, Real.norm_of_nonneg h0]
  have h1 : ∀ e ∈ Finset.univ.filter fun e ↦ pos e = v, u e (x e) ≤ D.c * (1 + m) ^ D.a :=
    fun e he ↦ by
      have h2 : (f (x e) : ℝ) ≤ m := by
        exact_mod_cast hs e (Finset.mem_filter.1 he).2 _ (x e).property
      exact (h.energy_le e _).trans (by gcongr)
  refine (Finset.sum_le_card_nsmul _ _ _ h1).trans ?_
  rw [nsmul_eq_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h.card_pos_le v) (by positivity)

/-- The norms of the terms at a site add up to at most `b n J`. -/
theorem sum_norm_siteInteraction_le (s : 𝔼 → Finset κ) (v : ↥Λ)
    [DecidablePred fun p ↦ v ∈ termPositions pos S p] :
    ∑ p ∈ Finset.univ.filter (fun p ↦ v ∈ termPositions pos S p),
      ‖(siteInteraction h.mem pos s).term p‖ ≤ D.degree * D.strength := by
  refine (Finset.sum_le_card_nsmul _ _ D.strength fun p _ ↦ h.norm_term_le_strength s p).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h.card_filter_mem_termPositions_le v)
    D.strength_pos.le

omit [DecidableEq κ] in
/-- The number of constraints at a site: the copies of its energy, and the terms with this
anchor. -/
theorem card_filter_anchor_le (m : ↥Λ → ℕ) {a : P → ↥Λ} (ha : ∀ p, a p ∈ termPositions pos S p)
    (x : ↥Λ) : (Finset.univ.filter fun i : (Σ x, Fin (m x)) ⊕ P ↦
      Sum.elim (fun y ↦ y.1) a i = x).card ≤ m x + D.degree := by
  classical
  refine (Finset.card_le_card (t := (Finset.univ.image (Sigma.mk x)).disjSum
    (Finset.univ.filter fun p ↦ x ∈ termPositions pos S p)) fun i hi ↦ ?_).trans ?_
  · have h3 := (Finset.mem_filter.1 hi).2
    rcases i with ⟨y, m'⟩ | p
    · obtain rfl : y = x := h3
      exact Finset.inl_mem_disjSum.2 (Finset.mem_image_of_mem _ (Finset.mem_univ m'))
    · refine Finset.inr_mem_disjSum.2 (Finset.mem_filter.2 ⟨Finset.mem_univ p, ?_⟩)
      have h4 : a p = x := h3
      exact h4 ▸ ha p
  · rw [Finset.card_disjSum]
    exact add_le_add (Finset.card_image_le.trans (by simp)) (h.card_filter_mem_termPositions_le x)

section Symmetry

variable {W : Type} [Fintype W] {𝒰 : W → Set (𝔼 → Matrix κ κ ℂ)} {Sg : W → Finset 𝔼}
  (hU : IsPlanarSymmetry D pos T f u 𝒰 Sg) {M : 𝔼 → ℕ} {δ E : ℝ}
  {Φ : EuclideanSpace ℂ (Config fun e ↦ ↥(states f (M e)))}

/-- **The invariant ground state of the truncated Hamiltonian**, on the configurations of the sites,
with the gap on the invariant vectors. -/
theorem gap_terms (hΦ : IsInvariantGroundState (hU.boxSymmetry M)
    (boxMatrix (boxConfig fun e ↦ states f (M e)) (fun k ↦ ∑ e, u e (k e)) (∑ p, T p)) Φ E δ) :
    IsInvariantGroundState ((hU.boxSymmetry M).group pos)
      (∑ v, siteTerm pos (fun e ↦ states f (M e)) u v +
        ∑ p, (siteInteraction h.mem pos fun e ↦ states f (M e)).term p)
      (groupVector pos Φ) E δ := by
  rw [sum_terms_eq_boxMatrix h.mem _ u]
  exact hΦ.group pos

omit h [Fintype P] in
/-- The symmetry commutes with the on-site energies. -/
theorem _root_.LGT.LocalCutoff.IsPlanarSymmetry.commute_siteTerm (v : ↥Λ) (w : W)
    {a : Matrix (SiteConfig pos fun e ↦ states f (M e))
      (SiteConfig pos fun e ↦ states f (M e)) ℂ}
    (ha : a ∈ ((hU.boxSymmetry M).group pos).carrier w) :
    Commute (siteTerm pos (fun e ↦ states f (M e)) u v) a := by
  obtain ⟨a, ha, rfl⟩ := ha
  exact (commute_reindex_iff _).2
    (hU.commute_diagonal_energy M (Finset.univ.filter fun e ↦ pos e = v) ha).symm

/-- The symmetry commutes with the terms. -/
theorem commute_siteInteraction (p : P) (w : W)
    {a : Matrix (SiteConfig pos fun e ↦ states f (M e))
      (SiteConfig pos fun e ↦ states f (M e)) ℂ}
    (ha : a ∈ ((hU.boxSymmetry M).group pos).carrier w) :
    Commute ((siteInteraction h.mem pos fun e ↦ states f (M e)).term p) a := by
  obtain ⟨a, ha, rfl⟩ := ha
  obtain ⟨m, hm, rfl⟩ := hU.mem_boxSymmetry_carrier.1 ha
  exact (commute_reindex_iff _).2 (hU.commute_term w m hm p M).symm

omit [DecidableEq κ] in
/-- The number of members of the symmetry with the anchor `x`. -/
theorem card_filter_anchor_symmetry_le (hc : ∀ e, (Finset.univ.filter fun w ↦ e ∈ Sg w).card ≤ D.n)
    {b : W → ↥Λ} (hb : ∀ w, b w ∈ (Sg w).image pos) (x : ↥Λ) :
    (Finset.univ.filter fun w ↦ b w = x).card ≤ D.degree := by
  classical
  have h1 : (Finset.univ.filter fun w ↦ b w = x) ⊆
      (Finset.univ.filter fun e ↦ pos e = x).biUnion fun e ↦
        Finset.univ.filter fun w ↦ e ∈ Sg w := fun w hw ↦ by
    obtain ⟨e, he, hv⟩ := Finset.mem_image.1 (hb w)
    exact Finset.mem_biUnion.2 ⟨e, Finset.mem_filter.2 ⟨Finset.mem_univ _,
      hv.trans (Finset.mem_filter.1 hw).2⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, he⟩⟩
  refine (Finset.card_le_card h1).trans (Finset.card_biUnion_le.trans ?_)
  refine (Finset.sum_le_card_nsmul _ _ D.n fun e _ ↦ hc e).trans ?_
  rw [smul_eq_mul]
  exact Nat.mul_le_mul_right _ (h.card_pos_le x)

/-- **The constraints for the truncated Hamiltonian.** Let the heights of the links be at most
`⌈log (n + d(e, c))⌉`, and let `Φ` be the invariant ground state of the truncated Hamiltonian, with
a gap `δ` **on the invariant vectors**. Then there are positive constraints with a gap **on all
vectors**: those of `LGT.ProductTerms.exists_positiveConstraints_onsite_of_commute`, made from the
terms, and the projections `1 - P_w` onto the vectors that are not invariant under the member `w` of
the symmetry. The constants depend on the bounds `D`, on `δ` and on `q` only. A site at distance at
most `r n + d` from `c` anchors at most `B (1 + log n)^a (d + 1)²` of them. -/
theorem exists_constraints (hS : ∀ p, (S p).Nonempty) (hδ : 0 < δ) {q : ℕ}
    (hq : 1 ≤ q) {r : ℝ} (hr : 0 ≤ r) {n : ℕ} (hn1 : 1 ≤ n) (c : ℤ × ℤ)
    (hs : ∀ e, ∀ l ∈ states f (M e), f l ≤ posHeight pos n c e)
    (hΦ : IsInvariantGroundState (hU.boxSymmetry M)
      (boxMatrix (boxConfig fun e ↦ states f (M e)) (fun k ↦ ∑ e, u e (k e)) (∑ p, T p)) Φ E δ) :
    ∃ (ι : Type) (_ : Fintype ι) (a : ι → ↥Λ)
      (K : ι → Matrix (SiteConfig pos fun e ↦ states f (M e))
        (SiteConfig pos fun e ↦ states f (M e)) ℂ),
      let Ψ : EuclideanSpace ℂ (SiteConfig pos fun e ↦ states f (M e)) := groupVector pos Φ
      (∀ i, 0 ≤ K i ∧ K i ≤ 1 ∧ K i *ᵥ WithLp.ofLp Ψ = 0) ∧
      (D.constraintGap q δ : ℂ) •
        (1 - vecMulVec (WithLp.ofLp Ψ) (star (WithLp.ofLp Ψ))) ≤ ∑ i, K i ∧
      (∀ i (l : ℕ), ‖K i - regionExpectation (graphBall (planeDomainGraph Λ) (a i) l) (K i)‖ ≤
        D.constraintConst q δ *
          Real.exp (-(D.constraintRate q δ * (l : ℝ) ^ SpectralFilter.kernelExponent q))) ∧
      ∀ (x : ↥Λ) (d : ℝ), 0 ≤ d → (supDist x.val c : ℝ) ≤ r * n + d →
        ((Finset.univ.filter fun i ↦ a i = x).card : ℝ) ≤
          D.countConst r * (1 + Real.log n) ^ D.a * (d + 1) ^ 2 := by
  classical
  set s : 𝔼 → Finset κ := fun e ↦ states f (M e) with hsdef
  set J := D.strength with hJ
  have hJ0 : 0 < J := D.strength_pos
  set Ψ : EuclideanSpace ℂ (SiteConfig pos s) := groupVector pos Φ with hΨdef
  have hG := h.gap_terms hU hΦ
  set L := (hU.boxSymmetry M).group pos with hL
  obtain ⟨Q, hQ, hQ2, hQc, hQfix, hQrange, hQle⟩ := L.exists_projection
  have hHh : (∑ v, siteTerm pos s u v + ∑ p, (siteInteraction h.mem pos s).term p).IsHermitian :=
    (isHermitian_sum _ fun v _ ↦ isHermitian_siteTerm s u v).add
      (isHermitian_sum _ fun p _ ↦ isHermitian_siteInteraction h.mem h.isSelfAdjoint s p)
  have hgap : Entropy.HasInvariantGap L.toOnsite _ Ψ E δ := hG.gap
  -- the anchors of the terms and of the members of the symmetry
  have hne (p) : (termPositions pos S p).Nonempty := (hS p).image pos
  let a : P → ↥Λ := fun p ↦ (hne p).choose
  have ha : ∀ p, a p ∈ termPositions pos S p := fun p ↦ (hne p).choose_spec
  let b : W → ↥Λ := fun w ↦ ((hU.nonempty w).image pos).choose
  have hb : ∀ w, b w ∈ (Sg w).image pos := fun w ↦ ((hU.nonempty w).image pos).choose_spec
  obtain ⟨K, hK, -, hKgap, hKtail⟩ := exists_positiveConstraints_onsite_of_commute hq hJ0 hδ
    (G := planeDomainGraph Λ) (siteInteraction h.mem pos s)
    (isHermitian_siteInteraction h.mem h.isSelfAdjoint s) a ha (R := D.R)
    h.edist_termPositions_le (vR := D.supportCard) h.card_termPositions_le
    (b₀ := D.degree * J) (fun v ↦ h.sum_norm_siteInteraction_le s v)
    (Kg := 2) (kg := 2) (card_planeDomainGraph_sphere_le _) (h.norm_term_le_strength s)
    (siteTerm_mem s u) (isHermitian_siteTerm s u) hG.norm_eq_one (congrArg WithLp.ofLp hG.eigen)
    hQ hQ2 (congrArg WithLp.ofLp (hQfix Ψ hG.isInvariantVector))
    (fun v ↦ hQc _ fun w a ha ↦ hU.commute_siteTerm v w ha)
    (fun p ↦ hQc _ fun w a ha ↦ h.commute_siteInteraction hU p w ha)
    (hgap.posSemidef hHh hQ hQrange)
  refine ⟨((Σ x, Fin (copies (siteTerm pos s u) J x)) ⊕ P) ⊕ W, inferInstance,
    Sum.elim (Sum.elim (fun y ↦ y.1) a) b, Sum.elim K fun w ↦ 1 - L.proj w, ?_, ?_, ?_,
    fun x d hd hx ↦ ?_⟩
  · rintro (i | w)
    · exact hK i
    · refine ⟨L.one_sub_proj_nonneg w, L.one_sub_proj_le_one w, ?_⟩
      have h1 := congrArg WithLp.ofLp (LocalSymmetry.proj_apply hG.isInvariantVector w)
      change (1 - L.proj w) *ᵥ WithLp.ofLp Ψ = 0
      rw [Matrix.sub_mulVec, Matrix.one_mulVec]
      exact sub_eq_zero.2 h1.symm
  · rw [Fintype.sum_sum_type]
    exact hKgap _ hQle
  · rintro (i | w) l
    · exact (hKtail i l).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
    · -- the constraints of the symmetry are strictly local
      change ‖(1 - L.proj w) - regionExpectation (graphBall (planeDomainGraph Λ) (b w) l)
        (1 - L.proj w)‖ ≤ _
      have hc : 0 < D.constraintRate q δ := D.constraintRate_pos hq hδ
      have hα := SpectralFilter.kernelExponent_pos hq
      by_cases hl : D.R ≤ l
      · have h1 : 1 - L.proj w ∈ supportedOperators
            (fun v ↦ Fin (groupDim (fun e ↦ ↥(states f (M e))) pos v))
              (graphBall (planeDomainGraph Λ) (b w) l) := by
          refine sub_mem (one_mem _) (supportedOperators_mono (fun x hx ↦ ?_)
            (L.proj_mem_supportedOperators w))
          obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hx
          obtain ⟨e', he', hbe⟩ := Finset.mem_image.1 (hb w)
          rw [mem_graphBall, ← hbe]
          exact (hU.edist_le w e' he' e he).trans (by exact_mod_cast hl)
        rw [regionExpectation_of_mem_supportedOperators h1, sub_self, norm_zero]
        exact mul_nonneg (D.constraintConst_nonneg q δ) (Real.exp_pos _).le
      · have h1 : ‖1 - L.proj w‖ ≤ 1 := by
          rw [CStarAlgebra.norm_le_one_iff_of_nonneg _ (L.one_sub_proj_nonneg w)]
          exact L.one_sub_proj_le_one w
        have h2 : (l : ℝ) ^ SpectralFilter.kernelExponent q ≤
            (D.R : ℝ) ^ SpectralFilter.kernelExponent q :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast (not_le.1 hl).le) hα.le
        calc _ ≤ 1 + 1 := (norm_sub_le _ _).trans
              (add_le_add h1 ((norm_regionExpectation_le _).trans h1))
          _ ≤ 2 * Real.exp (D.constraintRate q δ * (D.R : ℝ) ^ SpectralFilter.kernelExponent q) *
              Real.exp (-(D.constraintRate q δ * (l : ℝ) ^ SpectralFilter.kernelExponent q)) := by
            rw [mul_assoc, ← Real.exp_add]
            have h3 : 1 ≤ Real.exp (D.constraintRate q δ *
                (D.R : ℝ) ^ SpectralFilter.kernelExponent q +
                -(D.constraintRate q δ * (l : ℝ) ^ SpectralFilter.kernelExponent q)) := by
              rw [Real.one_le_exp_iff]
              linarith [mul_le_mul_of_nonneg_left h2 hc.le]
            linarith
          _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
  -- the number of constraints at a site
  have h1 : (copies (siteTerm pos s u) J x : ℝ) ≤ ‖siteTerm pos s u x‖ / J + 2 := by
    rw [copies]
    push_cast
    linarith [Nat.ceil_lt_add_one (div_nonneg (norm_nonneg (siteTerm pos s u x)) hJ0.le)]
  have h2 : (Finset.univ.filter fun i : ((Σ x, Fin (copies (siteTerm pos s u) J x)) ⊕ P) ⊕ W ↦
      Sum.elim (Sum.elim (fun y ↦ y.1) a) b i = x).card ≤
      (copies (siteTerm pos s u) J x + D.degree) + D.degree := by
    have e1 := h.card_filter_anchor_le (copies (siteTerm pos s u) J) ha x
    have e2 := h.card_filter_anchor_symmetry_le hU.card_le hb x
    refine le_trans (Finset.card_le_card (t := (Finset.univ.filter fun i :
      (Σ x, Fin (copies (siteTerm pos s u) J x)) ⊕ P ↦ Sum.elim (fun y ↦ y.1) a i = x).disjSum
        (Finset.univ.filter fun w ↦ b w = x)) fun i hi ↦ ?_) ?_
    · have h3 := (Finset.mem_filter.1 hi).2
      rcases i with i | w
      · exact Finset.inl_mem_disjSum.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, h3⟩)
      · exact Finset.inr_mem_disjSum.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, h3⟩)
    · rw [Finset.card_disjSum]
      exact add_le_add e1 e2
  have h3 : (1 : ℝ) ≤ (1 + Real.log n) ^ D.a * (d + 1) ^ 2 :=
    one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ (by linarith [Real.log_natCast_nonneg n])) (one_le_pow₀ (by linarith))
  set Y := (1 + Real.log n) ^ D.a * (d + 1) ^ 2 with hY
  have h4 := h.norm_siteTerm_le (v := x) (s := s) (m := ⌈Real.log (n + (supDist x.val c : ℝ))⌉₊)
    fun e he l hl ↦ by have := hs e l hl; rwa [posHeight, he] at this
  have h5 := one_add_height_pow_le hn1 hr hd hx D.a
  have hbc : 0 ≤ D.b * D.c := mul_nonneg (Nat.cast_nonneg _) D.c_nonneg
  have h6 : ‖siteTerm pos s u x‖ / J ≤
      D.b * D.c * (2 + Real.log (1 + r)) ^ D.a * (3 * (D.a.factorial : ℝ)) / J * Y := by
    rw [div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right (h4.trans ?_) hJ0.le
    refine (mul_le_mul_of_nonneg_left h5 hbc).trans (le_of_eq ?_)
    ring
  have h7 : (0 : ℝ) ≤ D.degree := Nat.cast_nonneg _
  have h8 := mul_le_mul_of_nonneg_left h3 h7
  calc _ ≤ ((copies (siteTerm pos s u) J x + D.degree + D.degree : ℕ) : ℝ) := by exact_mod_cast h2
    _ ≤ D.b * D.c * (2 + Real.log (1 + r)) ^ D.a * (3 * (D.a.factorial : ℝ)) / J * Y + 2 * Y +
        2 * D.degree * Y := by push_cast; linarith
    _ = _ := by rw [PlanarBounds.countConst, hY]; ring

end Symmetry

/-! ### The terms that cross a cut -/

omit [DecidableEq κ] in
/-- **The number of terms that cross a cut** is at most a constant times the number of the edges at
the boundary. -/
theorem card_crossingTerms_le (B : Finset ↥Λ) :
    (crossingTerms (termPositions pos S) B).card ≤
      2 * (D.supportCard * D.degree) * (edgeBoundary (planeDomainGraph Λ) B).card := by
  classical
  set G := planeDomainGraph Λ
  -- the terms near a site
  let N (v : ↥Λ) : Finset P :=
    (graphBall G v D.R).biUnion fun y ↦ Finset.univ.filter fun p ↦ y ∈ termPositions pos S p
  have hN (v) : (N v).card ≤ D.supportCard * D.degree := by
    have h1 : (graphBall G v D.R).card ≤ D.supportCard := by
      have := card_graphBall_planeDomainGraph_le v D.R
      unfold PlanarBounds.supportCard
      exact_mod_cast this
    calc _ ≤ ∑ y ∈ graphBall G v D.R, (Finset.univ.filter fun p ↦ y ∈ termPositions pos S p).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _y ∈ graphBall G v D.R, D.degree :=
          Finset.sum_le_sum fun y _ ↦ h.card_filter_mem_termPositions_le y
      _ ≤ _ := by rw [Finset.sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ h1
  have hsub : crossingTerms (termPositions pos S) B ⊆
      (edgeBoundary G B).biUnion fun e ↦ e.toFinset.biUnion N := fun p hp ↦ by
    obtain ⟨⟨x, hx, hxB⟩, y, hy, hyB⟩ := mem_crossingTerms.1 hp
    obtain ⟨w, v, -, -, he, hw⟩ :=
      exists_edgeBoundary_near hxB hyB (h.edist_termPositions_le p x hx y hy)
    refine Finset.mem_biUnion.2 ⟨_, he, Finset.mem_biUnion.2 ⟨w, by simp, ?_⟩⟩
    exact Finset.mem_biUnion.2 ⟨x, mem_graphBall.2 (by rwa [SimpleGraph.edist_comm] at hw),
      Finset.mem_filter.2 ⟨Finset.mem_univ p, hx⟩⟩
  calc _ ≤ ∑ e ∈ edgeBoundary G B, (e.toFinset.biUnion N).card :=
        (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    _ ≤ ∑ _e ∈ edgeBoundary G B, 2 * (D.supportCard * D.degree) := Finset.sum_le_sum fun e _ ↦ by
        have h1 : e.toFinset.card ≤ 2 := by
          induction e with
          | _ a b =>
            rw [Sym2.toFinset_mk_eq]
            exact Finset.card_le_two
        calc _ ≤ ∑ v ∈ e.toFinset, (N v).card := Finset.card_biUnion_le
          _ ≤ ∑ _v ∈ e.toFinset, D.supportCard * D.degree := Finset.sum_le_sum fun v _ ↦ hN v
          _ ≤ _ := by rw [Finset.sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ h1
    _ = _ := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- **The tail of the surprisal at a cut** for the invariant ground state `Φ` of the truncated
Hamiltonian with a gap `δ` on the invariant vectors, on a set `B` of sites. The number `d` bounds
the logarithm of the number of states of the sites of the terms that cross the cut. -/
theorem surprisalTail_groupVector_le {W : Type} [Fintype W] {𝒰 : W → Set (𝔼 → Matrix κ κ ℂ)}
    {Sg : W → Finset 𝔼} (hU : IsPlanarSymmetry D pos T f u 𝒰 Sg) {M : 𝔼 → ℕ} {δ : ℝ} (hδ : 0 < δ)
    {E : ℝ} {Φ : EuclideanSpace ℂ (Config fun e ↦ ↥(states f (M e)))}
    (hΦ : IsInvariantGroundState (hU.boxSymmetry M)
      (boxMatrix (boxConfig fun e ↦ states f (M e)) (fun k ↦ ∑ e, u e (k e)) (∑ p, T p)) Φ E δ)
    (B : Finset ↥Λ) {d : ℝ} (hd0 : 0 ≤ d)
    (hd : ∀ p ∈ crossingTerms (termPositions pos S) B, ∀ v ∈ termPositions pos S p,
      Real.log (groupDim (fun e ↦ ↥(states f (M e))) pos v) ≤ d) {w : ℝ} (hw : 0 ≤ w) :
    Entropy.surprisalTail (regionState_isHermitian B (groupVector pos Φ)).eigenvalues
        (regionEntropy (groupVector pos Φ) B) w ≤
      2 * Real.exp (Real.exp 1 / 2) * Real.exp (-(w / (32 * √((1 + D.strength / δ) *
        (1 + (2 * (D.supportCard * D.degree) : ℕ) * (edgeBoundary (planeDomainGraph Λ) B).card *
          (1 + D.supportCard * d) ^ 2))))) := by
  classical
  set s : 𝔼 → Finset κ := fun e ↦ states f (M e) with hsdef
  have hG := h.gap_terms hU hΦ
  have hΨ := hG.norm_eq_one
  have hJ0 := D.strength_pos
  let D' : ↥Λ ⊕ P → Finset ↥Λ := Sum.elim (fun v ↦ {v}) (termPositions pos S)
  let t : ↥Λ ⊕ P → Matrix (SiteConfig pos s) (SiteConfig pos s) ℂ :=
    Sum.elim (siteTerm pos s u) (siteInteraction h.mem pos s).term
  have hsum : ∑ i, t i = ∑ v, siteTerm pos s u v + ∑ p, (siteInteraction h.mem pos s).term p :=
    Fintype.sum_sum_type _
  have hcross : ∀ i ∈ crossingTerms D' B, ∃ p ∈ crossingTerms (termPositions pos S) B,
      i = Sum.inr p := by
    rintro (v | p) hi
    · obtain ⟨⟨x, hx, hxB⟩, y, hy, hyB⟩ := mem_crossingTerms.1 hi
      obtain rfl := Finset.mem_singleton.1 hx
      obtain rfl := Finset.mem_singleton.1 hy
      exact absurd hxB hyB
    · have h := mem_crossingTerms.1 hi
      exact ⟨p, mem_crossingTerms.2 h, rfl⟩
  have h1 := CrossingTerms.surprisalTail_cut_le_of_marginalGap (h := t) (D := D') (B := B)
    (c₀ := D.strength)
    (g₀ := δ) (E₀ := E) (Ψ := groupVector pos Φ)
    (by
      rintro (v | p)
      · exact siteTerm_mem s u v
      · exact (siteInteraction h.mem pos s).mem p)
    (by
      rintro (v | p)
      · exact isHermitian_siteTerm s u v
      · exact isHermitian_siteInteraction h.mem h.isSelfAdjoint s p) hJ0
    (fun i hi ↦ by
      obtain ⟨p, -, rfl⟩ := hcross i hi
      exact h.norm_term_le_strength s p) hΨ hδ
    (by rw [hsum]; exact hG.eigen)
    (fun g ↦ by
      rw [hsum]
      exact hG.gap _ (((hG.isInvariantVector.regionState B).cfc
        (regionState_isHermitian B _) g).place_apply hG.isInvariantVector)) w
  refine (h1.trans (min_le_right _ _)).trans ?_
  -- the budget
  have hq := neZero_of_norm_eq_one hΨ
  have hpos : ∀ v, (0 : ℝ) < groupDim (fun e ↦ s e) pos v := fun v ↦ by
    exact_mod_cast Nat.pos_of_ne_zero (hq v).out
  have hbud : cutLogBudget D' (groupDim (fun e ↦ s e) pos) B ≤
      1 + (2 * (D.supportCard * D.degree) : ℕ) * (edgeBoundary (planeDomainGraph Λ) B).card *
        (1 + D.supportCard * d) ^ 2 := by
    have hterm : ∀ i ∈ crossingTerms D' B,
        Real.log (Real.exp 1 * (supportDim (groupDim (fun e ↦ s e) pos) (D' i) : ℕ)) ^ 2 ≤
          (1 + D.supportCard * d) ^ 2 := by
      intro i hi
      obtain ⟨p, hp, rfl⟩ := hcross i hi
      set Q := supportDim (groupDim (fun e ↦ s e) pos) (termPositions pos S p) with hQ
      have h2 : Real.log Q ≤ D.supportCard * d := by
        rw [hQ, supportDim, Nat.cast_prod, Real.log_prod fun v _ ↦ (hpos v).ne']
        refine (Finset.sum_le_card_nsmul _ _ d fun v hv ↦ hd p hp v hv).trans ?_
        rw [nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast h.card_termPositions_le p) hd0
      have h3 : 0 ≤ Real.log Q := Real.log_natCast_nonneg _
      have h4 : (0 : ℝ) < Q := by
        rw [hQ, supportDim, Nat.cast_prod]
        exact Finset.prod_pos fun v _ ↦ hpos v
      change Real.log (Real.exp 1 * (Q : ℕ)) ^ 2 ≤ _
      rw [Real.log_mul (Real.exp_pos 1).ne' h4.ne', Real.log_exp]
      gcongr
    have hcard : ((crossingTerms D' B).card : ℝ) ≤
        (2 * (D.supportCard * D.degree) : ℕ) * (edgeBoundary (planeDomainGraph Λ) B).card := by
      have h2 : (crossingTerms D' B).card ≤ (crossingTerms (termPositions pos S) B).card :=
        Finset.card_le_card_of_surjOn Sum.inr fun i hi ↦ by
          obtain ⟨p, hp, rfl⟩ := hcross i hi
          exact ⟨p, hp, rfl⟩
      exact_mod_cast h2.trans (h.card_crossingTerms_le B)
    change 1 + ∑ i ∈ crossingTerms D' B, _ ≤ _
    refine add_le_add le_rfl ((Finset.sum_le_card_nsmul _ _ _ hterm).trans ?_)
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hcard (sq_nonneg _)
  have hJδ : 0 ≤ 1 + D.strength / δ := by positivity
  have h0 : 0 < cutLogBudget D' (groupDim (fun e ↦ s e) pos) B :=
    zero_lt_one.trans_le (Entropy.one_le_cutLogBudget _ _)
  gcongr

end IsPlanarHamiltonian

end Constraints

end LocalCutoff

end LGT

end
