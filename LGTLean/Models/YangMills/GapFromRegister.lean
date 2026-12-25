/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.VacuumCorrelationCircuit
import LGTLean.Net.CorrelationFilter

/-!
# A bound for the mass gap from finitely many values of a finite register

Let `H` be the Hamiltonian of the untruncated Yang–Mills theory on `ℤ^d` in the Hilbert space of
its vacuum `ω` (`LGT.YangMills.IsLinkBasis.vacuumFlow`), at strong coupling, where the spectrum
above the simple eigenvalue `0` is in `[(4/5) c a, ∞)`
(`LGT.YangMills.IsLinkBasis.isGappedOperator_vacuumFlow_generator`). For a local operator `B`, a
rate `μ` and a number `n` let `h` be the average of the connected correlation function
`ω(B† τ_t(B)) - |ω(B)|²` over the difference `t` of two waiting times, each a sum of `n` independent
exponential times of rate `μ`.

* `LGT.YangMills.IsLinkBasis.gapAverage_mul_le`: if `H` has the gap `D`, then
  `h (1 + D²/μ²)^n ≤ ω(B† B) - |ω(B)|²`;
* `LGT.YangMills.IsLinkBasis.exists_register_gap`: **`h` and `ω(B† B) - |ω(B)|²` are obtained up to
  `ε` from finitely many matrix elements of a circuit on a finite register**, at the times
  `(i - k) τ`, `i, k < N`. If the values `h'` and `g'` of the register satisfy
  `g' + ε < (h' - ε) (1 + D²/μ²)^n`, then `H` has spectrum in `[(4/5) c a, D)`: this is an upper
  bound for the mass gap, with no assumption on the overlap of `B` with the lowest excitations. It
  is satisfied by some `D` as soon as `h' > ε` and `n ≥ 1`;
* the same theorem, for a **known overlap**: if `K` is an invariant subspace of energies at most `e`
  and `p` the norm squared of the component of `B Ω - ω(B) Ω` in `K`, then
  `p ≤ (1 + e²/μ²)^n (h' + ε)`. With a hypothesis on `p`, the bound `D` is close to `e` for large
  `n`.

**What does not follow.** Finitely many values of correlation functions give no lower bound for the
mass gap, since the overlap of `B` with the lowest excitations may be arbitrarily small; the lower
bound used here is the theorem on the gap at strong coupling. The step `τ` and the number `N` depend
on `B` through the modulus of continuity of its correlation function, and are not explicit. The
preparation of the ground vector of the register is not included, strong coupling is a hypothesis,
and the lattice spacing is fixed: nothing is said about the continuum limit.
-/

open ManyBody MeasureTheory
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

/-- The vector `B Ω - ω(B) Ω` in the Hilbert space of the vacuum. -/
def IsLinkBasis.excitation (B : quasiLocalStarAlgebra (IntLink d) κ) :
    (hb.infiniteVolumeFunctional hs).GNS :=
  excitationVector (hb.infiniteVolumeFunctional hs) B

/-- **The connected correlation function** `ω(B† τ_t(B)) - |ω(B)|²`. -/
def IsLinkBasis.connectedCorrelation (hb : IsLinkBasis ν hD hU T b ev o c) (a : ℝ) (β : ℂ)
    (B : quasiLocalStarAlgebra (IntLink d) κ) (t : ℝ) : ℂ :=
  infiniteVolumeState T b o a β (star B.val * (hb.infiniteVolumeDynamics d a β t B).val) -
    ((‖infiniteVolumeState T b o a β B.val‖ ^ 2 : ℝ) : ℂ)

/-- **The average of the connected correlation function** over the difference of two sums of `m`
exponential times of rate `μ`. -/
def IsLinkBasis.gapAverage (B : quasiLocalStarAlgebra (IntLink d) κ) (μ : ℝ) (m : ℕ) : ℝ :=
  ‖(hb.vacuumFlow hs).average (waitingTime μ m) (hb.excitation hs B)‖ ^ 2

theorem IsLinkBasis.inner_vacuum_excitation (B : quasiLocalStarAlgebra (IntLink d) κ) :
    ⟪gnsVector (hb.infiniteVolumeFunctional hs) 1, hb.excitation hs B⟫_ℂ = 0 :=
  inner_excitationVector_eq_zero (hb.infiniteVolumeState_one hs) B

/-- The correlation function of the vector `B Ω - ω(B) Ω`. -/
theorem IsLinkBasis.inner_excitation (B : quasiLocalStarAlgebra (IntLink d) κ) (t : ℝ) :
    ⟪hb.excitation hs B, hb.vacuumFlow hs t (hb.excitation hs B)⟫_ℂ =
      hb.connectedCorrelation a β B (-t) :=
  (hb.isStateFlow_infiniteVolumeDynamics hs).inner_excitationVector
    (hb.infiniteVolumeState_one hs) (fun t ↦ hb.infiniteVolumeState_dynamics hs t B)
      (fun t ↦ map_one (hb.infiniteVolumeDynamics d a β t)) t

theorem IsLinkBasis.norm_excitation_sq (B : quasiLocalStarAlgebra (IntLink d) κ) :
    ((‖hb.excitation hs B‖ ^ 2 : ℝ) : ℂ) = hb.connectedCorrelation a β B 0 := by
  have h1 := hb.inner_excitation hs B 0
  rw [neg_zero, UnitaryFlow.map_zero] at h1
  rw [← h1, Complex.ofReal_pow]
  exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (hb.excitation hs B)).symm

/-- **The mass gap from the average of a correlation function.** If the Hamiltonian of the infinite
lattice has the gap `D'` above the vacuum, then the average `h` of the connected correlation
function of a quasi-local operator `B` satisfies `h (1 + D'²/μ²)^m ≤ ω(B† B) - |ω(B)|²`. -/
theorem IsLinkBasis.gapAverage_mul_le {D' : ℝ}
    (hgap : IsGappedOperator (hb.vacuumFlow hs).generator 0 D') {μ : ℝ} (hμ : 0 < μ) (m : ℕ)
    (B : quasiLocalStarAlgebra (IntLink d) κ) :
    hb.gapAverage hs B μ m * (1 + D' ^ 2 / μ ^ 2) ^ m ≤ (hb.connectedCorrelation a β B 0).re := by
  rw [← hb.norm_excitation_sq hs, Complex.ofReal_re]
  exact UnitaryFlow.norm_average_sq_mul_le hgap
    (norm_gnsVector_one _ (hb.infiniteVolumeState_one hs)) (hb.vacuumFlow_vacuum hs) hμ
    (hb.inner_vacuum_excitation hs B) m

section Register

/-- The probability that a sum of `m` exponential times of rate `μ` is in `[iτ, (i+1)τ)`. -/
abbrev waitingWeight (μ : ℝ) (m : ℕ) (τ : ℝ) (i : ℕ) : ℝ :=
  UnitaryFlow.timeWeight (waitingTime μ m) τ i

/-- The value of `ω(B)` on the register. -/
abbrev registerExpectation (f : κ → ℕ) (o : κ) (L M : ℕ) [Fintype (BoxRegister d f L M)]
    [DecidableEq (BoxRegister d f L M)] (ψ : ConfigL2 (IntLink d) κ)
    (B : ConfigL2 (IntLink d) κ →L[ℂ] ConfigL2 (IntLink d) κ) : ℂ :=
  registerCorrelation f o L M 1 ψ 1 B

/-- The value of the connected correlation function on the register, for the evolution `W`. -/
def registerConnected (f : κ → ℕ) (o : κ) (L M : ℕ) [Fintype (BoxRegister d f L M)]
    [DecidableEq (BoxRegister d f L M)]
    (W : Matrix (BoxRegister d f L M) (BoxRegister d f L M) ℂ) (ψ : ConfigL2 (IntLink d) κ)
    (B : ConfigL2 (IntLink d) κ →L[ℂ] ConfigL2 (IntLink d) κ) : ℂ :=
  registerCorrelation f o L M W ψ (star B) B - ((‖registerExpectation f o L M ψ B‖ ^ 2 : ℝ) : ℂ)

/-- At time zero the circuit is the identity. -/
theorem IsLinkBasis.prod_boxGates_zero (L M : ℕ) [Fintype (BoxRegister d f L M)]
    [DecidableEq (BoxRegister d f L M)] (N : ℕ) : (hb.boxGates d a β f L M 0 N).prod = 1 := by
  refine List.prod_eq_one fun V hV ↦ ?_
  obtain ⟨l, hl, hVl⟩ := List.mem_flatten.1 hV
  rw [List.eq_of_mem_replicate hl] at hVl
  obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).1 hVl
  simp

include h in
/-- **The mass gap and finitely many values of a finite register.** Let the condition of strong
coupling hold with `ρ < 1`, let `d ≥ 1`, and let `B` be an operator on links at distance at most `r`
from the origin that raises the heights by at most `j`, for example a Wilson loop. For every rate
`μ > 0`, number `m` and accuracy `ε > 0` there are a step `τ > 0`, a number `N` of times, a box
`[-L, L]^d`, a cutoff `M` of the heights, a number `N'` of steps of the product formula and a ground
vector `χ` of the Hamiltonian on the box with heights at most `m₀`, with the following properties.
Let `C(t)` be the value of the connected correlation function of `B` that the circuit of `N'` steps
gives on the register, let `h' = Σ_{i,k<N} p_i p_k C((i-k)τ)` with the weights `p_i` of the times
`iτ`, and `g' = C(0)`.

* `h'` differs by at most `ε` from the average `h` of the connected correlation function of the
  untruncated theory on `ℤ^d`, and `g'` by at most `ε` from `ω(B† B) - |ω(B)|²`;
* if `Re g' + ε < (Re h' - ε) (1 + D'²/μ²)^m` for a number `D' > 0`, then the Hamiltonian of the
  infinite lattice has a point of its spectrum in `[(4/5) c a, D')`;
* if `K` is an invariant closed subspace on which `‖H x‖ ≤ e ‖x‖`, then the overlap
  `p = ‖P_K (B Ω - ω(B) Ω)‖²` is at most `(1 + e²/μ²)^m (Re h' + ε)`. -/
theorem IsLinkBasis.exists_register_gap (hd : 0 < d) (hfo : f o = 0)
    (hfin : ∀ N, {k | f k ≤ N}.Finite) {C : ℝ} (hC : 0 ≤ C) (hev : ∀ k, ev k ≤ C * (f k : ℝ) ^ 2)
    {r j : ℕ} {S : Finset (IntLink d)} (hS : ∀ x ∈ S, linkDistance 0 x ≤ r)
    {B : quasiLocalStarAlgebra (IntLink d) κ} (hB : B.val ∈ (configNet (IntLink d) κ).region S)
    (hBj : RaisesHeights f j B.val) {μ : ℝ} (hμ : 0 < μ) (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (τ : ℝ) (N L m₀ M N' : ℕ) (s : LinkCutoff o) (χ : _) (E₀ : ℝ), 0 < τ ∧ m₀ ≤ M ∧
      (∀ k, k ∈ s.val ↔ f k ≤ m₀) ∧ IsCutoffVacuum T b a β L s.val χ E₀ ∧
      ∀ [Fintype (BoxRegister d f L M)] [DecidableEq (BoxRegister d f L M)] (h' g' : ℂ),
        h' = ∑ i ∈ Finset.range N, ∑ k ∈ Finset.range N,
          (waitingWeight μ m τ i * waitingWeight μ m τ k : ℂ) *
            registerConnected f o L M (hb.boxGates d a β f L M ((i - k) * τ) N').prod
              (boxVector L s χ) B.val →
        g' = registerConnected f o L M 1 (boxVector L s χ) B.val →
        ‖(hb.gapAverage hs B μ m : ℂ) - h'‖ ≤ ε ∧ ‖hb.connectedCorrelation a β B 0 - g'‖ ≤ ε ∧
        (∀ D' : ℝ, 0 < D' → g'.re + ε < (h'.re - ε) * (1 + D' ^ 2 / μ ^ 2) ^ m →
          ∃ E : ℝ, (E : ℂ) ∈ spectrumSet (hb.vacuumFlow hs).generator ∧
            4 / 5 * (c * a) ≤ E ∧ E < D') ∧
        ∀ (K : Submodule ℂ (hb.infiniteVolumeFunctional hs).GNS) [K.HasOrthogonalProjection]
          (e : ℝ), (hb.vacuumFlow hs).Preserves K →
          (∀ x y, (x, y) ∈ (hb.vacuumFlow hs).generator.graph → x ∈ K → ‖y‖ ≤ e * ‖x‖) →
            ‖K.starProjection (hb.excitation hs B)‖ ^ 2 ≤
              (1 + e ^ 2 / μ ^ 2) ^ m * (h'.re + ε) := by
  have hprob := isProbabilityMeasure_waitingTime hμ m
  obtain ⟨τ, hτ, N, hquad⟩ := UnitaryFlow.exists_quadrature (V := hb.vacuumFlow hs)
    (waitingTime_Iio hμ m) (hb.excitation hs B) (by positivity : 0 < ε / 3)
  set q := ‖B.val‖ with hq
  set δ := min 1 (ε / (24 * q ^ 2 + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδq : 24 * (δ * q ^ 2) ≤ ε := by
    have h1 : δ * (24 * q ^ 2 + 1) ≤ ε := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    linarith
  obtain ⟨K₀, -, h1⟩ := hb.exists_circuit_vacuumCorrelation hs h hd hfo hfin hC hev r j
  obtain ⟨L, m₀, M, N', s, χ, E₀, -, -, hmM, hsm, hχ, hW⟩ :=
    h1 (N * τ) δ (by positivity) hδ0 hδ1
  refine ⟨τ, N, L, m₀, M, N', s, χ, E₀, hτ, hmM, hsm, hχ, fun {_ _} h' g' hh' hg' ↦ ?_⟩
  have hF := hb.isFiniteRange_plaquettePotential h β (0 : Fin d → ℤ)
  have hid : ∀ (t : ℝ), |t| ≤ N * τ → ∀ A : quasiLocalStarAlgebra (IntLink d) κ,
      A.val ∈ (configNet (IntLink d) κ).region S → RaisesHeights f j (star A.val) →
        ‖infiniteVolumeState T b o a β (A.val * (hb.infiniteVolumeDynamics d a β t B).val) -
          registerCorrelation f o L M (hb.boxGates d a β f L M t N').prod (boxVector L s χ)
            A.val B.val‖ ≤ 2 * δ * (‖A.val‖ * q) := fun t ht A hA hAj ↦ by
    have h2 := (hW t ht).2 S hS A B hA hB hAj (hb.boxGates d a β f L M t N') 0
      (norm_le_one_of_mem_registerGates hF.star_eq _ t N')
      (List.forall₂_same.2 fun V _ ↦ by rw [sub_self, norm_zero])
    rwa [mul_zero, mul_zero, add_zero] at h2
  have h0N : |(0 : ℝ)| ≤ N * τ := by rw [abs_zero]; positivity
  -- the expectation value
  set z := infiniteVolumeState T b o a β B.val with hz
  set z' := registerExpectation f o L M (boxVector L s χ) B.val with hz'
  have hzz : ‖z - z'‖ ≤ 2 * δ * q := by
    have h2 := hid 0 h0N 1 (one_mem _) (by
      change RaisesHeights f j (star (1 : ConfigL2 (IntLink d) κ →L[ℂ] ConfigL2 (IntLink d) κ))
      rw [star_one]
      exact fun Λ M ψ hψ ↦ registerSpace_mono _ Λ (Nat.le_add_right M j) hψ)
    rw [hb.prod_boxGates_zero, hb.infiniteVolumeDynamics_zero] at h2
    have h3 : ‖(1 : quasiLocalStarAlgebra (IntLink d) κ).val‖ ≤ 1 :=
      ContinuousLinearMap.norm_id_le
    have e1 : (1 : quasiLocalStarAlgebra (IntLink d) κ).val * B.val = B.val := one_mul _
    rw [e1] at h2
    refine h2.trans ?_
    calc _ ≤ 2 * δ * (1 * q) := by gcongr
      _ = _ := by rw [one_mul]
  have hzq : ‖z‖ ≤ q := hb.norm_infiniteVolumeState_le hs B.property
  have hsq : ‖((‖z‖ ^ 2 : ℝ) : ℂ) - ((‖z'‖ ^ 2 : ℝ) : ℂ)‖ ≤ 8 * (δ * q ^ 2) := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_sub_sq, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ ‖z‖ + ‖z'‖)]
    have h2 := (abs_norm_sub_norm_le z z').trans hzz
    have h3 : ‖z'‖ ≤ 3 * q := by
      have h4 := norm_sub_norm_le z' z
      rw [norm_sub_rev] at h4
      have h5 : 2 * δ * q ≤ 2 * 1 * q := by gcongr
      linarith
    calc _ ≤ (q + 3 * q) * (2 * δ * q) := by gcongr
      _ = _ := by ring
  -- the connected correlation function
  have hconn : ∀ t : ℝ, |t| ≤ N * τ → ‖hb.connectedCorrelation a β B t -
      registerConnected f o L M (hb.boxGates d a β f L M t N').prod (boxVector L s χ) B.val‖ ≤
        2 / 3 * ε := fun t ht ↦ by
    have h2 := hid t ht (star B) (star_mem_configNet_region hB) (by
      change RaisesHeights f j (star (star B.val))
      rwa [star_star])
    have e1 : (star B).val = star B.val := rfl
    rw [e1, norm_star] at h2
    rw [IsLinkBasis.connectedCorrelation, registerConnected, sub_sub_sub_comm]
    refine (norm_sub_le _ _).trans ((add_le_add h2 hsq).trans ?_)
    rw [← hq]
    nlinarith
  have hg : ‖hb.connectedCorrelation a β B 0 - g'‖ ≤ ε := by
    have h2 := hconn 0 h0N
    rw [hb.prod_boxGates_zero, ← hg'] at h2
    linarith
  have hh : ‖(hb.gapAverage hs B μ m : ℂ) - h'‖ ≤ ε := by
    have hw := fun i ↦ UnitaryFlow.timeWeight_nonneg (ν := waitingTime μ m) τ i
    have hw1 : ∑ i ∈ Finset.range N, waitingWeight μ m τ i ≤ 1 :=
      UnitaryFlow.sum_timeWeight_le hτ.le N
    refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      ((add_le_add hquad (?_ : _ ≤ 2 / 3 * ε)).trans (by linarith))
    rw [hh', ← Finset.sum_sub_distrib]
    simp only [← Finset.sum_sub_distrib, ← mul_sub]
    have h2 : ∀ i ∈ Finset.range N, ∀ k ∈ Finset.range N,
        ‖(waitingWeight μ m τ i * waitingWeight μ m τ k : ℂ) * (⟪hb.excitation hs B,
          hb.vacuumFlow hs ((k - i) * τ) (hb.excitation hs B)⟫_ℂ -
            registerConnected f o L M (hb.boxGates d a β f L M ((i - k) * τ) N').prod
              (boxVector L s χ) B.val)‖ ≤
          waitingWeight μ m τ i * waitingWeight μ m τ k * (2 / 3 * ε) := fun i hi k hk ↦ by
      have hi' : (i : ℝ) ≤ N := by exact_mod_cast (Finset.mem_range.1 hi).le
      have hk' : (k : ℝ) ≤ N := by exact_mod_cast (Finset.mem_range.1 hk).le
      have ht : |((i : ℝ) - k) * τ| ≤ N * τ := by
        rw [abs_mul, abs_of_pos hτ]
        refine mul_le_mul_of_nonneg_right (abs_le.2 ⟨?_, ?_⟩) hτ.le
        · linarith [i.cast_nonneg (α := ℝ)]
        · linarith [k.cast_nonneg (α := ℝ)]
      rw [hb.inner_excitation hs, show -(((k : ℝ) - i) * τ) = (i - k) * τ by ring, norm_mul,
        norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (hw i),
        Real.norm_of_nonneg (hw k)]
      exact mul_le_mul_of_nonneg_left (hconn _ ht) (mul_nonneg (hw i) (hw k))
    refine (norm_sum_le_of_le _ fun i hi ↦ norm_sum_le_of_le _ (h2 i hi)).trans ?_
    simp only [← Finset.sum_mul, ← Finset.mul_sum]
    have h3 : 0 ≤ ∑ i ∈ Finset.range N, waitingWeight μ m τ i :=
      Finset.sum_nonneg fun i _ ↦ hw i
    calc _ ≤ 1 * 1 * (2 / 3 * ε) := by gcongr
      _ = _ := by ring
  have hhr : |hb.gapAverage hs B μ m - h'.re| ≤ ε := by
    have h2 := (Complex.abs_re_le_norm _).trans hh
    rwa [Complex.sub_re, Complex.ofReal_re] at h2
  have hgr : |(hb.connectedCorrelation a β B 0).re - g'.re| ≤ ε := by
    have h2 := (Complex.abs_re_le_norm _).trans hg
    rwa [Complex.sub_re] at h2
  refine ⟨hh, hg, fun D' hD' hlt ↦ ?_, fun K _ e hK hKe ↦ ?_⟩
  · by_contra hcon
    push Not at hcon
    have h2 := hb.gapAverage_mul_le hs
      ((hb.isGappedOperator_vacuumFlow_generator hs).of_forall_notMem hD'
        fun E hE hE' hEs ↦ absurd (hcon E hEs hE) (not_le.2 hE')) hμ m B
    have h3 : (h'.re - ε) * (1 + D' ^ 2 / μ ^ 2) ^ m ≤
        hb.gapAverage hs B μ m * (1 + D' ^ 2 / μ ^ 2) ^ m := by
      gcongr
      linarith [(abs_le.1 hhr).1]
    linarith [(abs_le.1 hgr).2]
  · refine (UnitaryFlow.norm_starProjection_sq_le hK hKe hμ _ m).trans ?_
    gcongr
    have h2 := (abs_le.1 hhr).2
    rw [IsLinkBasis.gapAverage] at h2
    linarith

end Register

end YangMills

end LGT

end
