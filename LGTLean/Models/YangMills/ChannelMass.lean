/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.GapFromRegister
import LGTLean.Net.ChannelMass

/-!
# The mass in the channel of an operator from a finite register

Let `ω` be the vacuum of the untruncated Yang–Mills theory on `ℤ^d` at strong coupling, `H` its
Hamiltonian and `B` a quasi-local operator, such as a plaquette, for which `B Ω` is not a multiple
of the vacuum vector `Ω`. The mass `D_B` in the channel of `B`
(`LGT.YangMills.IsLinkBasis.channelMass`) is the largest `D` with `‖H x‖ ≥ D ‖x‖` on the closed
subspace spanned by the vectors `e^{-itH} (B Ω - ω(B) Ω)`: the lowest energy that `B` creates from
the vacuum. For the averages `h_k` of the connected correlation function of `B`
(`LGT.YangMills.IsLinkBasis.gapAverage`) let

`m_k = μ (((ω(B† B) - |ω(B)|²) / h_k)^{1/k} - 1)^{1/2}`.

* `LGT.YangMills.IsLinkBasis.massBound_antitone`, `LGT.YangMills.IsLinkBasis.channelMass_le`,
  `LGT.YangMills.IsLinkBasis.tendsto_massBound`: **the numbers `m_k` decrease to `D_B`**, and each
  is an upper bound. The overlap of `B Ω` with the lowest energies enters only the rate;
* `LGT.YangMills.IsLinkBasis.gap_le_channelMass`: every gap `D` of `H` is at most `D_B`; at strong
  coupling `(4/5) c a ≤ D_B`;
* `LGT.YangMills.IsLinkBasis.exists_register_massBound`: every `m_k`, up to any `ε > 0`, is a
  function of finitely many values of a circuit on a finite register;
* `LGT.YangMills.IsLinkBasis.exists_register_channelMass`: **so is `D_B`, up to any `ε > 0`**.

`B Ω` is not a multiple of `Ω` exactly if `ω(B† B) > |ω(B)|²`
(`LGT.YangMills.IsLinkBasis.excitation_ne_zero_iff`). For a sufficiently strong coupling this
follows from the variance of `B` in the state without electric flux
(`LGT.YangMills.IsLinkBasis.excitation_ne_zero_of_bare`), up to `24 (√2 e^{1/4})^{|A|} ‖B‖² ρ`.
For a plaquette this variance is one (`LGTLean/Models/YangMills/PlaquetteVariance.lean`).

**What is not claimed.**

* Whether `D_B` is the mass gap of the whole theory: this needs that the vectors that `B` creates
  have an overlap with the lowest excitations. Only `gap ≤ D_B` is proved.
* An efficient algorithm. The number `h_k` decreases exponentially in `k`, for example at least as
  fast as `(1 + D_B²/μ²)^{-k}`, and the errors of the register must be small against it. With a
  number of gates of the order `1/ε` the cost is exponential in `k`. The number `k` for an accuracy
  `ε` of `D_B` depends on the overlap and is not known in advance: the theorem gives its existence.
* The preparation of the ground vector of the register. Strong coupling is a hypothesis, the lattice
  spacing is fixed, and nothing is said about the continuum limit.
-/

open Filter ManyBody MeasureTheory Topology
open scoped TensorProduct Matrix InnerProductSpace lp Matrix.Norms.L2Operator

noncomputable section

namespace LGT

namespace YangMills

open ProductVacuum RepFunctions

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G]
  {ι : Type*} [Fintype ι] {ν : Measure G} [IsProbabilityMeasure ν] {hD : Continuous D}
  {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {T : ι → lieAlgebra D} {κ : Type*}
  {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {c : ℝ} {d : ℕ} {a : ℝ} {β : ℂ} {ρ : ℝ}
  {f : κ → ℕ} (hb : IsLinkBasis ν hD hU T b ev o c)
  (hs : IsUniformStrongCoupling (Fintype.card n) d c a β ρ)
  (h : IsUnitaryLink b f (linkU D) (linkUrev D))

/-- **The mass in the channel of `B`**: the lowest energy of the vector `B Ω - ω(B) Ω`. -/
def IsLinkBasis.channelMass (B : quasiLocalStarAlgebra (IntLink d) κ) : ℝ :=
  (hb.vacuumFlow hs).channelMass (hb.excitation hs B)

/-- The function `μ ((g/h)^{1/k} - 1)^{1/2}` that turns an average `h` over `k` exponential times
and the value `g` at time zero into a bound for a mass. -/
def massEstimate (μ : ℝ) (k : ℕ) (g h : ℝ) : ℝ := μ * √((g / h) ^ (1 / k : ℝ) - 1)

/-- The upper bound `m_k` for the mass in the channel of `B`. -/
def IsLinkBasis.massBound (B : quasiLocalStarAlgebra (IntLink d) κ) (μ : ℝ) (k : ℕ) : ℝ :=
  massEstimate μ k (hb.connectedCorrelation a β B 0).re (hb.gapAverage hs B μ k)

theorem IsLinkBasis.massBound_eq (B : quasiLocalStarAlgebra (IntLink d) κ) (μ : ℝ) (k : ℕ) :
    hb.massBound hs B μ k = (hb.vacuumFlow hs).massBound μ (hb.excitation hs B) k := by
  rw [massBound, massEstimate, ← hb.norm_excitation_sq hs, Complex.ofReal_re]
  rfl

variable {B : quasiLocalStarAlgebra (IntLink d) κ}

/-- `B Ω` is not a multiple of the vacuum vector exactly if `ω(B† B) > |ω(B)|²`. -/
theorem IsLinkBasis.excitation_ne_zero_iff :
    hb.excitation hs B ≠ 0 ↔ 0 < (hb.connectedCorrelation a β B 0).re := by
  rw [← hb.norm_excitation_sq hs, Complex.ofReal_re, ← norm_pos_iff]
  exact ⟨fun h ↦ pow_pos h 2, fun h ↦ (norm_nonneg _).lt_of_ne' fun h' ↦ by
    rw [h'] at h
    norm_num at h⟩

/-- **The upper bounds decrease.** -/
theorem IsLinkBasis.massBound_antitone (hB : hb.excitation hs B ≠ 0) {μ : ℝ} (hμ : 0 < μ) :
    Antitone fun k ↦ hb.massBound hs B μ (k + 1) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  rw [massBound_eq, massBound_eq]
  exact UnitaryFlow.massBound_succ_le hμ hB k.succ_ne_zero

/-- **Every `m_k` is an upper bound** for the mass in the channel of `B`. -/
theorem IsLinkBasis.channelMass_le (hB : hb.excitation hs B ≠ 0) {μ : ℝ} (hμ : 0 < μ) {k : ℕ}
    (hk : k ≠ 0) : hb.channelMass hs B ≤ hb.massBound hs B μ k := by
  rw [massBound_eq]
  exact UnitaryFlow.channelMass_le_massBound hμ hB hk

/-- **The upper bounds converge to the mass in the channel of `B`**, without an assumption on the
overlap of `B Ω` with the lowest energies. -/
theorem IsLinkBasis.tendsto_massBound (hB : hb.excitation hs B ≠ 0) {μ : ℝ} (hμ : 0 < μ) :
    Tendsto (hb.massBound hs B μ) atTop (𝓝 (hb.channelMass hs B)) := by
  rw [funext (hb.massBound_eq hs B μ)]
  exact UnitaryFlow.tendsto_massBound hμ hB

/-- **The mass gap is at most the mass in every channel.** -/
theorem IsLinkBasis.gap_le_channelMass (hB : hb.excitation hs B ≠ 0) {D' : ℝ}
    (hgap : IsGappedOperator (hb.vacuumFlow hs).generator 0 D') : D' ≤ hb.channelMass hs B :=
  UnitaryFlow.gap_le_channelMass hgap (norm_gnsVector_one _ (hb.infiniteVolumeState_one hs))
    (hb.vacuumFlow_vacuum hs) hB (hb.inner_vacuum_excitation hs B)

/-- **A lower bound for the mass in every channel** at strong coupling. -/
theorem IsLinkBasis.le_channelMass (hB : hb.excitation hs B ≠ 0) :
    4 / 5 * (c * a) ≤ hb.channelMass hs B :=
  hb.gap_le_channelMass hs hB (hb.isGappedOperator_vacuumFlow_generator hs)

theorem continuousAt_massEstimate (μ : ℝ) (k : ℕ) {g h : ℝ} (hg : 0 < g) (hh : 0 < h) :
    ContinuousAt (fun p : ℝ × ℝ ↦ massEstimate μ k p.1 p.2) (g, h) := by
  unfold massEstimate
  have h1 : ContinuousAt (fun p : ℝ × ℝ ↦ p.1 / p.2) (g, h) :=
    continuousAt_fst.div continuousAt_snd hh.ne'
  have h2 := h1.rpow_const (p := (1 / k : ℝ)) (.inl (div_pos hg hh).ne')
  exact continuousAt_const.mul (h2.sub continuousAt_const).sqrt

section Register

include h in
/-- **Every upper bound `m_k` from finitely many values of a finite register.** In the situation of
`LGT.YangMills.IsLinkBasis.exists_register_gap` let `B Ω` not be a multiple of the vacuum vector.
For every `ε > 0` there are a step `τ`, a number `N`, and a register with its ground vector `χ` such
that the number `μ ((g'/h')^{1/k} - 1)^{1/2}`, computed from the values
`h' = Σ_{i,l<N} p_i p_l C((i-l)τ)` and `g' = C(0)` of the circuit, differs from `m_k` by at most
`ε`. The accuracy of `h'` that this needs is exponentially small in `k`. -/
theorem IsLinkBasis.exists_register_massBound (hd : 0 < d) (hfo : f o = 0)
    (hfin : ∀ N, {k | f k ≤ N}.Finite) {C : ℝ} (hC : 0 ≤ C) (hev : ∀ k, ev k ≤ C * (f k : ℝ) ^ 2)
    {r j : ℕ} {S : Finset (IntLink d)} (hS : ∀ x ∈ S, linkDistance 0 x ≤ r)
    (hB : B.val ∈ (configNet (IntLink d) κ).region S) (hBj : RaisesHeights f j B.val)
    (hB0 : hb.excitation hs B ≠ 0) {μ : ℝ} (hμ : 0 < μ) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (τ : ℝ) (N L m₀ M N' : ℕ) (s : LinkCutoff o) (χ : _) (E₀ : ℝ), 0 < τ ∧ m₀ ≤ M ∧
      (∀ k, k ∈ s.val ↔ f k ≤ m₀) ∧ IsCutoffVacuum T b a β L s.val χ E₀ ∧
      ∀ [Fintype (BoxRegister d f L M)] [DecidableEq (BoxRegister d f L M)] (h' g' : ℂ),
        h' = ∑ i ∈ Finset.range N, ∑ l ∈ Finset.range N,
          (waitingWeight μ k τ i * waitingWeight μ k τ l : ℂ) *
            registerConnected f o L M (hb.boxGates d a β f L M ((i - l) * τ) N').prod
              (boxVector L s χ) B.val →
        g' = registerConnected f o L M 1 (boxVector L s χ) B.val →
        |massEstimate μ k g'.re h'.re - hb.massBound hs B μ k| ≤ ε := by
  have hg0 := (hb.excitation_ne_zero_iff hs).1 hB0
  have hh0 : 0 < hb.gapAverage hs B μ k := UnitaryFlow.averages_pos hμ hB0 k
  obtain ⟨δ, hδ, hcont⟩ := Metric.continuousAt_iff.1 (continuousAt_massEstimate μ k hg0 hh0) ε hε
  obtain ⟨τ, N, L, m₀, M, N', s, χ, E₀, hτ, hmM, hsm, hχ, hW⟩ :=
    hb.exists_register_gap hs h hd hfo hfin hC hev hS hB hBj hμ k (half_pos hδ)
  refine ⟨τ, N, L, m₀, M, N', s, χ, E₀, hτ, hmM, hsm, hχ, fun {_ _} h' g' hh' hg' ↦ ?_⟩
  obtain ⟨h1, h2, -⟩ := hW h' g' hh' hg'
  have h3 : |h'.re - hb.gapAverage hs B μ k| < δ := by
    have h4 := (Complex.abs_re_le_norm _).trans h1
    rw [Complex.sub_re, Complex.ofReal_re, abs_sub_comm] at h4
    linarith
  have h4 : |g'.re - (hb.connectedCorrelation a β B 0).re| < δ := by
    have h5 := (Complex.abs_re_le_norm _).trans h2
    rw [Complex.sub_re, abs_sub_comm] at h5
    linarith
  have h5 := hcont (x := (g'.re, h'.re)) (by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    exact max_lt h4 h3)
  rw [Real.dist_eq] at h5
  exact h5.le

include h in
/-- **The mass in the channel of `B` from finitely many values of a finite register.** At strong
coupling, for an operator `B` on finitely many links that raises the heights by a bounded amount and
for which `B Ω` is not a multiple of the vacuum vector: for every `ε > 0` there are a number `k`,
finitely many times and a finite register such that the number computed from the values of the
circuit as in `LGT.YangMills.IsLinkBasis.exists_register_massBound` differs from the mass `D_B` by
at most `ε`. The number `k` depends on the overlap of `B Ω` with the lowest energies, and is not
given by the theorem. -/
theorem IsLinkBasis.exists_register_channelMass (hd : 0 < d) (hfo : f o = 0)
    (hfin : ∀ N, {k | f k ≤ N}.Finite) {C : ℝ} (hC : 0 ≤ C) (hev : ∀ k, ev k ≤ C * (f k : ℝ) ^ 2)
    {r j : ℕ} {S : Finset (IntLink d)} (hS : ∀ x ∈ S, linkDistance 0 x ≤ r)
    (hB : B.val ∈ (configNet (IntLink d) κ).region S) (hBj : RaisesHeights f j B.val)
    (hB0 : hb.excitation hs B ≠ 0) {μ : ℝ} (hμ : 0 < μ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (k : ℕ) (τ : ℝ) (N L m₀ M N' : ℕ) (s : LinkCutoff o) (χ : _) (E₀ : ℝ), 0 < τ ∧ m₀ ≤ M ∧
      (∀ k, k ∈ s.val ↔ f k ≤ m₀) ∧ IsCutoffVacuum T b a β L s.val χ E₀ ∧
      ∀ [Fintype (BoxRegister d f L M)] [DecidableEq (BoxRegister d f L M)] (h' g' : ℂ),
        h' = ∑ i ∈ Finset.range N, ∑ l ∈ Finset.range N,
          (waitingWeight μ k τ i * waitingWeight μ k τ l : ℂ) *
            registerConnected f o L M (hb.boxGates d a β f L M ((i - l) * τ) N').prod
              (boxVector L s χ) B.val →
        g' = registerConnected f o L M 1 (boxVector L s χ) B.val →
        |massEstimate μ k g'.re h'.re - hb.channelMass hs B| ≤ ε := by
  obtain ⟨k, hk⟩ := (Metric.tendsto_atTop.1 (hb.tendsto_massBound hs hB0 hμ) (ε / 2)
    (half_pos hε)).imp fun k hk ↦ hk k le_rfl
  rw [Real.dist_eq] at hk
  obtain ⟨τ, N, L, m₀, M, N', s, χ, E₀, hτ, hmM, hsm, hχ, hW⟩ :=
    hb.exists_register_massBound hs h hd hfo hfin hC hev hS hB hBj hB0 hμ k (half_pos hε)
  refine ⟨k, τ, N, L, m₀, M, N', s, χ, E₀, hτ, hmM, hsm, hχ, fun {_ _} h' g' hh' hg' ↦ ?_⟩
  have h1 := hW h' g' hh' hg'
  refine (abs_sub_le _ (hb.massBound hs B μ k) _).trans ?_
  linarith

end Register

/-! ### Operators that create a state from the vacuum -/

section Bare

/-- The state of a box in which every link is in the state `o`. -/
private theorem boxVector_singleton {L : ℕ} {s : LinkCutoff o} (hso : ∀ k ∈ s.val, k = o)
    (χ : Config (fun _ : HypercubicOpenLink (2 * L + 1) d ↦ s.val) → ℂ) :
    boxVector L s χ = χ (fun _ ↦ ⟨o, s.property⟩) • ketL2 fun _ ↦ o := by
  classical
  have hcut : ∀ y, cutConfig (openLinkEmb (d := d) (fun _ ↦ -(L : ℤ)) (2 * L + 1)) s.val
      ⟨o, s.property⟩ y = fun _ ↦ o := fun y ↦ funext fun x ↦ by
    by_cases hx : ∃ e, openLinkEmb (fun _ ↦ -(L : ℤ)) (2 * L + 1) e = x
    · obtain ⟨e, rfl⟩ := hx
      rw [cutConfig_apply]
      exact hso _ (y e).property
    · push Not at hx
      exact cutConfig_of_notMem _ _ _ _ hx
  refine lp.ext (funext fun k ↦ ?_)
  rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, ketL2_apply]
  by_cases hk : k = fun _ ↦ o
  · subst hk
    have h1 := finiteL2_apply (cutConfig (openLinkEmb (d := d) (fun _ ↦ -(L : ℤ)) (2 * L + 1))
      s.val ⟨o, s.property⟩) χ fun _ ↦ ⟨o, s.property⟩
    rw [hcut] at h1
    simpa [boxVector] using h1
  · have h1 : boxVector L s χ k = 0 := finiteL2_apply_of_notMem _ _ fun y hy ↦
      hk (hy.symm.trans (hcut y))
    rw [h1]
    simp [hk]

private theorem norm_star_mul_self_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (X : E →L[ℂ] E) : ‖star X * X‖ ≤ ‖X‖ * ‖X‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  have h1 : ‖ContinuousLinearMap.adjoint X‖ = ‖X‖ := ContinuousLinearMap.adjoint.norm_map X
  have h2 := (ContinuousLinearMap.adjoint X).le_of_opNorm_le_of_le h1.le (X.le_opNorm x)
  rw [← mul_assoc] at h2
  exact h2

private theorem inner_star_mul_self_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (X : E →L[ℂ] E) (x : E) :
    ⟪x, (star X * X) x⟫_ℂ = ((‖X x‖ ^ 2 : ℝ) : ℂ) := by
  have h1 : ⟪x, ContinuousLinearMap.adjoint X (X x)⟫_ℂ = ⟪X x, X x⟫_ℂ :=
    ContinuousLinearMap.adjoint_inner_right X x (X x)
  refine h1.trans ((inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (X x)).trans ?_)
  exact (Complex.ofReal_pow _ 2).symm

include hb hs h in
/-- **The vacuum and the state without flux.** For an operator `O` on the links in `A`, the
expectation value in the vacuum differs from the matrix element `⟨o, O o⟩` in the configuration `o`
without electric flux by at most `8 (√2 e^{1/4})^{|A|} ‖O‖ ρ`. The state `o` is assumed to be the
only one of height zero, as for the height `⌈√(E²/C)⌉`. -/
theorem IsLinkBasis.norm_infiniteVolumeState_sub_bare_le (hf : ∀ k, f k = 0 ↔ k = o)
    (A : Finset (IntLink d)) {O : ConfigL2 (IntLink d) κ →L[ℂ] ConfigL2 (IntLink d) κ}
    (hO : O ∈ (configNet (IntLink d) κ).region A) :
    ‖infiniteVolumeState T b o a β O - ⟪ketL2 fun _ ↦ o, O (ketL2 fun _ ↦ o)⟫_ℂ‖ ≤
      8 * (√2 ^ A.card * ‖O‖ * Real.exp (A.card / 4)) * ρ := by
  classical
  set Q := 8 * (√2 ^ A.card * ‖O‖ * Real.exp (A.card / 4)) with hQ
  have hkey : ∀ m : ℕ, ‖infiniteVolumeState T b o a β O -
      ⟪ketL2 fun _ ↦ o, O (ketL2 fun _ ↦ o)⟫_ℂ‖ ≤ Q * (ρ ^ m + ρ) := fun m ↦ by
    obtain ⟨L, hL⟩ := (eventually_inBox A m).exists
    let s : LinkCutoff o := ⟨{o}, Finset.mem_singleton_self o⟩
    obtain ⟨χ, E₀, hχ, hω⟩ := IsLinkBasis.exists_isCutoffVacuum hb hs h ((hf o).2 rfl) L s (N := 0)
      fun k hk ↦ Finset.mem_singleton.2 ((hf k).1 (Nat.le_zero.1 hk))
    have h1 := hω A m hL O hO
    have h2 := boxVector_singleton (d := d) (s := s) (fun k hk ↦ Finset.mem_singleton.1 hk) χ
    set z := χ fun _ ↦ ⟨o, s.property⟩
    have h3 : ‖z‖ = 1 := by
      have h4 : ‖boxVector L s χ‖ = 1 := (norm_finiteL2 _ χ).trans hχ.norm_eq_one
      rwa [h2, norm_smul, orthonormal_ketL2.1, mul_one] at h4
    have h4 : ⟪boxVector L s χ, O (boxVector L s χ)⟫_ℂ =
        ⟪ketL2 fun _ ↦ o, O (ketL2 fun _ ↦ o)⟫_ℂ := by
      rw [h2, map_smul, inner_smul_left, inner_smul_right, ← mul_assoc, Complex.conj_mul', h3]
      simp
    rwa [h4, zero_add, pow_one] at h1
  have hlim : Tendsto (fun m : ℕ ↦ Q * (ρ ^ m + ρ)) atTop (𝓝 (Q * (0 + ρ))) :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hs.pos.le hs.lt_one).add_const ρ).const_mul Q
  rw [zero_add] at hlim
  exact ge_of_tendsto' hlim hkey

include h in
/-- **A criterion for `B Ω` not to be a multiple of the vacuum vector**, for a sufficiently strong
coupling: the variance `‖B o‖² - |⟨o, B o⟩|²` in the state without flux is larger than
`24 (√2 e^{1/4})^{|A|} ‖B‖² ρ`, for `B` on the links in `A`. -/
theorem IsLinkBasis.excitation_ne_zero_of_bare (hf : ∀ k, f k = 0 ↔ k = o)
    {A : Finset (IntLink d)} (hB : B.val ∈ (configNet (IntLink d) κ).region A)
    (hvar : 24 * (√2 ^ A.card * Real.exp (A.card / 4)) * ‖B.val‖ ^ 2 * ρ <
      ‖B.val (ketL2 fun _ ↦ o)‖ ^ 2 - ‖⟪ketL2 fun _ ↦ o, B.val (ketL2 fun _ ↦ o)⟫_ℂ‖ ^ 2) :
    hb.excitation hs B ≠ 0 := by
  classical
  rw [hb.excitation_ne_zero_iff hs]
  set Q := √2 ^ A.card * Real.exp (A.card / 4) with hQ
  set q := ‖B.val‖ with hq
  set e : ConfigL2 (IntLink d) κ := ketL2 fun _ ↦ o with he
  have he1 : ‖e‖ = 1 := orthonormal_ketL2.1 _
  have hρ := hs.pos
  have h1 := hb.norm_infiniteVolumeState_sub_bare_le hs h hf A hB
  have h2 := hb.norm_infiniteVolumeState_sub_bare_le hs h hf A
    (mul_mem (star_mem_configNet_region hB) hB)
  have hn := norm_star_mul_self_le B.val
  have h3 := inner_star_mul_self_apply B.val e
  rw [← he, h3] at h2
  have h2' : 8 * (√2 ^ A.card * ‖star B.val * B.val‖ * Real.exp (A.card / 4)) * ρ ≤
      8 * (Q * q ^ 2) * ρ := by
    calc _ ≤ 8 * (√2 ^ A.card * (q * q) * Real.exp (A.card / 4)) * ρ := by gcongr
      _ = _ := by rw [hQ]; ring
  replace h2 := h2.trans h2'
  set z := infiniteVolumeState T b o a β B.val with hz
  set z' := ⟪e, B.val e⟫_ℂ with hz'
  have hzq : ‖z‖ ≤ q := hb.norm_infiniteVolumeState_le hs B.property
  have hzq' : ‖z'‖ ≤ q := by
    refine (norm_inner_le_norm _ _).trans ?_
    have h4 := B.val.le_opNorm e
    rw [he1, mul_one] at h4
    rwa [he1, one_mul]
  have h5 : ‖z‖ ^ 2 - ‖z'‖ ^ 2 ≤ 2 * q * (8 * (Q * q) * ρ) := by
    have h6 : ‖z‖ - ‖z'‖ ≤ 8 * (Q * q) * ρ :=
      (norm_sub_norm_le _ _).trans (h1.trans_eq (by rw [hQ]; ring))
    have h7 : 0 ≤ 8 * (Q * q) * ρ := by positivity
    rw [sq_sub_sq]
    calc _ ≤ (‖z‖ + ‖z'‖) * (8 * (Q * q) * ρ) := mul_le_mul_of_nonneg_left h6 (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) h7
  have h6 : (hb.connectedCorrelation a β B 0).re =
      (infiniteVolumeState T b o a β (star B.val * B.val)).re - ‖z‖ ^ 2 := by
    rw [connectedCorrelation, hb.infiniteVolumeDynamics_zero, Complex.sub_re, Complex.ofReal_re]
  have h7 := (abs_le.1 ((Complex.abs_re_le_norm _).trans h2)).1
  rw [Complex.sub_re, Complex.ofReal_re] at h7
  rw [h6]
  nlinarith

end Bare

end YangMills

end LGT

end
