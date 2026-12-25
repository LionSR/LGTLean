/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.LoopHeights
import LGTLean.Models.YangMills.RegisterSize
import LGTLean.Net.RegisterCorrelationCircuit

/-!
# Real-time correlation functions of the interacting vacuum from a circuit

Let `ω` be the vacuum in infinite volume of the untruncated Yang–Mills Hamiltonian on `ℤ^d` with
`d ≥ 1` and a compact matrix group, and `τ_t` its dynamics. **Strong coupling is a hypothesis**
(`LGT.YangMills.IsUniformStrongCoupling`), and the lattice spacing is fixed. For a time `T`, an
accuracy `ε ≤ 1`, a radius `r` of the supports and a number `j` of heights, let the register consist
of the links of the box `[-L, L]^d` with heights at most `M`, with the explicit numbers
`L = LGT.YangMills.boxRadius`, `M = LGT.YangMills.registerCutoff`, and let `χ` be the ground vector
of the finite matrix of the Hamiltonian on this box with heights at most `m = boxMargin`.

* `LGT.YangMills.IsLinkBasis.exists_registerCorrelation`: for every contraction `W` that differs by
  at most `δ` from the evolution `e^{-itH_reg}` of the register,

  `|ω(A τ_t(B)) - ⟨W A† χ, B W χ⟩| ≤ (ε + 2δ) ‖A‖ ‖B‖`, `|t| ≤ T`;

* `LGT.YangMills.IsLinkBasis.exists_circuit_vacuumCorrelation`: **the circuit** of the first-order
  product formula reaches `2ε ‖A‖ ‖B‖` with `L` and `M` at most `K (1 + T + log(1/ε))^d` and at most
  `K (1 + T + log(1/ε))^{3d² + 4d + 2} / ε` gates; every gate is the exponential of one term of the
  Hamiltonian and acts on one link or on the four links of a plaquette. If the gates have errors
  `η`, the additional error is `2 𝒩 η`, `𝒩` the number of gates;
* `LGT.YangMills.IsLinkBasis.exists_noisy_vacuumCorrelation`: **an imperfect Hamiltonian**, with an
  error of at most `η` in every term, adds `2 T (2d-1) d (2L+1)^d η`;
* `LGT.YangMills.IsLinkBasis.exists_circuit_loopCorrelation`: the circuit for two Wilson loops.

The operators `A` and `B` are arbitrary bounded operators on links at distance at most `r` from the
origin, except that `A†` raises the heights by at most `j`; for Wilson loops and functions of the
electric fields this is proved in `LGTLean.Models.YangMills.LoopHeights`.

**What is not included.** The preparation of the ground vector `χ` is not treated, nor the way in
which the matrix element is measured. The constant `K` depends on the couplings, on the group, on
`d`, `r` and `j`, and is not made explicit in the last three statements; the numbers `L`, `M` and
the number of steps are explicit.
-/

open ManyBody MeasureTheory
open scoped TensorProduct Matrix InnerProductSpace lp Matrix.Norms.L2Operator

noncomputable section

namespace LGT

namespace YangMills

open ProductVacuum RepFunctions

section Register

variable {κ : Type*} {d : ℕ}

/-- The register of the links of the box `[-L, L]^d` with heights at most `M`. -/
abbrev BoxRegister (d : ℕ) (f : κ → ℕ) (L M : ℕ) : Type _ :=
  RegisterConfig (fun _ : IntLink d ↦ f) (boxLinks (fun _ ↦ -(L : ℤ)) (2 * L + 1)) M

/-- The configurations of the register, with the links outside in the state `o`. -/
abbrev boxRegisterEmb (d : ℕ) (f : κ → ℕ) (o : κ) (L M : ℕ) :
    BoxRegister d f L M ↪ (IntLink d → κ) :=
  registerEmb (fun _ ↦ f) (boxLinks (fun _ ↦ -(L : ℤ)) (2 * L + 1)) M fun _ ↦ o

/-- **The matrix element** `⟨W A† ψ, B W ψ⟩` on the register, for the components of a vector `ψ` and
the matrices of `A†` and `B`. -/
def registerCorrelation (f : κ → ℕ) (o : κ) (L M : ℕ) [Fintype (BoxRegister d f L M)]
    (W : Matrix (BoxRegister d f L M) (BoxRegister d f L M) ℂ) (ψ : ConfigL2 (IntLink d) κ)
    (A B : ConfigL2 (IntLink d) κ →L[ℂ] ConfigL2 (IntLink d) κ) : ℂ :=
  star (W *ᵥ (compressMatrix (boxRegisterEmb d f o L M) (star A) *ᵥ
      fun q ↦ ψ (boxRegisterEmb d f o L M q))) ⬝ᵥ
    (compressMatrix (boxRegisterEmb d f o L M) B *ᵥ
      (W *ᵥ fun q ↦ ψ (boxRegisterEmb d f o L M q)))

/-- The register is finite if finitely many states of a link have a height at most any given
number. -/
theorem finite_boxRegister {f : κ → ℕ} (hfin : ∀ N, {k | f k ≤ N}.Finite) (L M : ℕ) :
    Finite (BoxRegister d f L M) :=
  have : ∀ x : boxLinks (d := d) (fun _ ↦ -(L : ℤ)) (2 * L + 1),
      Finite {k // (fun _ : IntLink d ↦ f) x k ≤ M} := fun _ ↦ (hfin M).to_subtype
  Pi.finite

theorem card_boxLinks_le (L : ℕ) :
    (boxLinks (d := d) (fun _ ↦ -(L : ℤ)) (2 * L + 1)).card ≤ d * (2 * L + 1) ^ d := by
  classical
  rw [boxLinks, Finset.card_map, Finset.card_univ, card_hypercubicOpenLink]
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · gcongr
    calc _ ≤ (2 * L + 1) * (2 * L + 1) ^ (d - 1) := by gcongr; omega
      _ = _ := by rw [← pow_succ', Nat.sub_add_cancel hd]

theorem boxVector_mem_cutoffSpace {o : κ} (L : ℕ) (s : LinkCutoff o)
    (χ : Config (fun _ : HypercubicOpenLink (2 * L + 1) d ↦ s.val) → ℂ) {x : IntLink d}
    (hx : x ∉ boxLinks (fun _ ↦ -(L : ℤ)) (2 * L + 1)) :
    boxVector L s χ ∈ cutoffSpace fun k : IntLink d → κ ↦ k x = o := fun k hk ↦ by
  refine finiteL2_apply_of_notMem _ _ fun y hy ↦ hk ?_
  rw [← hy]
  exact cutConfig_of_notMem _ _ _ _ fun e he ↦ hx (mem_boxLinks.2 ⟨e, he⟩)

end Register

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G]
  {ι : Type*} [Fintype ι] {μ : Measure G} [IsProbabilityMeasure μ] {hD : Continuous D}
  {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {T : ι → lieAlgebra D} {κ : Type*}
  {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {c : ℝ} {d : ℕ} {a : ℝ} {β : ℂ} {ρ : ℝ}
  {f : κ → ℕ} (hb : IsLinkBasis μ hD hU T b ev o c)
  (hs : IsUniformStrongCoupling (Fintype.card n) d c a β ρ)
  (h : IsUnitaryLink b f (linkU D) (linkUrev D))

/-- The matrix of the Hamiltonian on the register. -/
def IsLinkBasis.boxHamiltonian (hb : IsLinkBasis μ hD hU T b ev o c) (d : ℕ) (a : ℝ) (β : ℂ)
    (f : κ → ℕ) (L M : ℕ) : Matrix (BoxRegister d f L M) (BoxRegister d f L M) ℂ :=
  registerMatrix (fun _ ↦ f) (hb.plaquettePotential (d := d) β)
    (boxLinks (fun _ ↦ -(L : ℤ)) (2 * L + 1)) M (fun _ ↦ o) fun _ k ↦ a * ev k

/-- The gates of the first-order product formula on the register. -/
def IsLinkBasis.boxGates (hb : IsLinkBasis μ hD hU T b ev o c) (d : ℕ) (a : ℝ) (β : ℂ)
    (f : κ → ℕ) (L M : ℕ) [Fintype (BoxRegister d f L M)] [DecidableEq (BoxRegister d f L M)]
    (t : ℝ) (N : ℕ) : List (Matrix (BoxRegister d f L M) (BoxRegister d f L M) ℂ) :=
  registerGates (fun _ ↦ f) (hb.plaquettePotential (d := d) β)
    (boxLinks (fun _ ↦ -(L : ℤ)) (2 * L + 1)) M (fun _ ↦ o) (fun _ k ↦ a * ev k) t N

include hb in
theorem IsLinkBasis.ev_nonneg (hc : 0 < c) (k : κ) : 0 ≤ ev k := by
  by_cases hk : k = o
  · rw [hk, hb.ev_vacuum]
  · exact hc.le.trans (hb.le_ev k hk)

include hs h in
/-- **Real-time correlation functions of the interacting vacuum on an explicit finite register.**
Let the condition of strong coupling hold with `ρ < 1`, let `d ≥ 1`, and let
`χ₀ = 4 n (d-1) |β|` be the strength of the magnetic energy. For a time `T₀`, an accuracy
`0 < ε ≤ 1`, a radius `r` and a number `j` let `L = boxRadius`, `m = boxMargin` and
`M = registerCutoff` be the numbers of `LGTLean.Models.YangMills.RegisterSize`. There is a ground
vector `χ` of the Hamiltonian on the links of the box `[-L, L]^d` with heights at most `m` such that

`|ω(A τ_t(B)) - ⟨W A† χ, B W χ⟩| ≤ (ε + 2δ) ‖A‖ ‖B‖`

for all times `|t| ≤ T₀`, all operators `A`, `B` on links at distance at most `r` from the origin
such that `A†` raises the heights by at most `j`, and all contractions `W` on the register of the
box with heights at most `M` that differ by at most `δ` from `e^{-itH_reg}`. -/
theorem IsLinkBasis.exists_registerCorrelation (hd : 0 < d) (hfo : f o = 0)
    (hfin : ∀ N, {k | f k ≤ N}.Finite) (r j : ℕ) {T₀ ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    {L m M : ℕ}
    (hL : L = boxRadius d r (magneticStrength n d ‖β‖) ρ T₀ ε)
    (hm : m = boxMargin d r (magneticStrength n d ‖β‖) ρ T₀ ε)
    (hM : M = registerCutoff d r j (magneticStrength n d ‖β‖) ρ T₀ ε) :
    ∃ (s : LinkCutoff o) (χ : _) (E₀ : ℝ), (∀ k, k ∈ s.val ↔ f k ≤ m) ∧
      IsCutoffVacuum T b a β L s.val χ E₀ ∧
      ∀ [Fintype (BoxRegister d f L M)] [DecidableEq (BoxRegister d f L M)]
        (S : Finset (IntLink d)), (∀ x ∈ S, linkDistance 0 x ≤ r) →
        ∀ A B : quasiLocalStarAlgebra (IntLink d) κ,
          A.val ∈ (configNet (IntLink d) κ).region S → B.val ∈ (configNet (IntLink d) κ).region S →
          RaisesHeights f j (star A.val) → ∀ t : ℝ, |t| ≤ T₀ →
          ∀ (W : Matrix (BoxRegister d f L M) (BoxRegister d f L M) ℂ) (δ : ℝ), ‖W‖ ≤ 1 →
            ‖NormedSpace.exp (t • (-Complex.I • hb.boxHamiltonian d a β f L M)) - W‖ ≤ δ →
            ‖infiniteVolumeState T b o a β (A.val * (hb.infiniteVolumeDynamics d a β t B).val) -
              registerCorrelation f o L M W (boxVector L s χ) A.val B.val‖ ≤
              (ε + 2 * δ) * (‖A.val‖ * ‖B.val‖) := by
  have hF := hb.isFiniteRange_plaquettePotential h β (0 : Fin d → ℤ)
  set X := magneticStrength n d ‖β‖ with hX
  have hX0 : 0 ≤ X := hF.strength_nonneg
  have hρ := hs.pos
  set ℓ := coneRadius d r X T₀ ε with hℓ
  set m' := heightMargin d r X ρ T₀ ε with hm'
  have hM' : M = m + j + m' := by rw [hM, hm]; rfl
  have hLℓ : L = ℓ + m := by rw [hL, hm]; rfl
  have hm1 : 1 ≤ m := hm ▸ one_le_boxMargin
  let s : LinkCutoff o := ⟨(hfin m).toFinset, by simp [hfo]⟩
  have hsm : ∀ k, k ∈ s.val ↔ f k ≤ m := fun k ↦ by simp [s]
  obtain ⟨χ, E₀, hχ, hχω⟩ := hb.exists_isCutoffVacuum hs h hfo L s fun k hk ↦ (hsm k).2 hk
  refine ⟨s, χ, E₀, hsm, hχ, fun {_ _} S hS A B hA hB hAj t ht W δ hW hVW ↦ ?_⟩
  subst hM'
  have hball : ∀ x ∈ hF.ball ℓ, InBox (fun _ ↦ -(L : ℤ)) (2 * L + 1) m x.1 ∧
      x ∈ boxLinks (fun _ ↦ -(L : ℤ)) (2 * L + 1) := fun x hx ↦
    mem_boxLinks_of_linkDistance_le hm1 hLℓ.ge (hF.mem_ball.1 hx)
  have hcard : (hF.ball ℓ).card ≤ d * (2 * ℓ + 1) ^ d :=
    card_le_of_linkDistance_le fun x hx ↦ hF.mem_ball.1 hx
  have hΦ1 : ‖boxVector L s χ‖ = 1 := (norm_finiteL2 _ χ).trans hχ.norm_eq_one
  have hΦN := boxVector_mem_registerSpace L s (fun k hk ↦ (hsm k).1 hk) χ
    (boxLinks (d := d) (fun _ ↦ -(L : ℤ)) (2 * L + 1))
  have hstate : ∀ O ∈ (configNet (IntLink d) κ).region (hF.ball ℓ),
      ‖infiniteVolumeState T b o a β O - ⟪boxVector L s χ, O (boxVector L s χ)⟫_ℂ‖ ≤
        8 * (√2 * Real.exp (1 / 4)) ^ (d * (2 * ℓ + 1) ^ d) * (ρ ^ m + ρ ^ (m + 1)) * ‖O‖ := by
    intro O hO
    refine (hχω _ m (fun x hx ↦ (hball x hx).1) O hO).trans ?_
    have e1 : Real.exp ((hF.ball ℓ).card / 4) = Real.exp (1 / 4) ^ (hF.ball ℓ).card := by
      rw [← Real.exp_natCast_mul]; congr 1; ring
    have h5 : (1 : ℝ) ≤ √2 * Real.exp (1 / 4) :=
      one_le_mul_of_one_le_of_one_le (Real.one_le_sqrt.2 one_le_two)
        (Real.one_le_exp (by norm_num))
    have h6 := pow_le_pow_right₀ h5 hcard
    rw [e1]
    calc _ = 8 * (√2 * Real.exp (1 / 4)) ^ (hF.ball ℓ).card * (ρ ^ m + ρ ^ (m + 1)) * ‖O‖ := by
          rw [mul_pow]; ring
      _ ≤ _ := by gcongr
  have key := hF.norm_correlation_sub_matrix_le (hb.isHeightStep_plaquettePotential h β)
    (fun _ k ↦ a * ev k) (fun X hX ↦ hb.norm_infiniteVolumeState_le hs hX)
    (fun X hX Y hY ↦ hb.infiniteVolumeState_add hs hX hY) (fun x hx ↦ (hball x hx).2) hΦ1 hΦN
    (o := fun _ ↦ o) (fun x hx ↦ boxVector_mem_cutoffSpace L s χ hx)
    (by positivity) hstate hS le_coneRadius hA (star_mem_configNet_region hA)
    (hAj _ _ _ hΦN) (B := ⟨B.val, B.property⟩) hB m' t hW hVW
  refine key.trans ?_
  rw [mul_comm (ε + 2 * δ)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hc : (boxLinks (d := d) (fun _ ↦ -(L : ℤ)) (2 * L + 1)).card ≤
      d * (2 * boxRadius d r X ρ T₀ ε + 1) ^ d := by
    rw [← hL]
    exact card_boxLinks_le L
  have h9 := sum_errors_le (r := r) hd hX0 hρ hs.lt_one hε hε1 hc ht
  rw [← hℓ, ← hm, ← hm'] at h9
  linarith

/-! ### The circuit -/

include hs h in
/-- **The circuit, with explicit numbers.** In the situation of
`LGT.YangMills.IsLinkBasis.exists_registerCorrelation` let the electric energy of a link be at most
`C` times the square of the height, and let `N = trotterSteps`. Let `G'` be a list of contractions
that differ by at most `η` from the gates of the `N` steps of the first-order product formula. Then

`|ω(A τ_t(B)) - ⟨W A† χ, B W χ⟩| ≤ (2ε + 2 𝒩 η) ‖A‖ ‖B‖`

for the product `W` of `G'`, `𝒩` the number of gates. The ideal circuit is the case `η = 0`. -/
theorem IsLinkBasis.exists_circuitCorrelation (hd : 0 < d) (hfo : f o = 0)
    (hfin : ∀ N, {k | f k ≤ N}.Finite) {C : ℝ} (hC : 0 ≤ C) (hev : ∀ k, ev k ≤ C * (f k : ℝ) ^ 2)
    (r j : ℕ) {T₀ ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {L m M N : ℕ}
    (hL : L = boxRadius d r (magneticStrength n d ‖β‖) ρ T₀ ε)
    (hm : m = boxMargin d r (magneticStrength n d ‖β‖) ρ T₀ ε)
    (hM : M = registerCutoff d r j (magneticStrength n d ‖β‖) ρ T₀ ε)
    (hN : N = trotterSteps d r j (magneticStrength n d ‖β‖) ρ (a * C) T₀ ε) :
    ∃ (s : LinkCutoff o) (χ : _) (E₀ : ℝ), (∀ k, k ∈ s.val ↔ f k ≤ m) ∧
      IsCutoffVacuum T b a β L s.val χ E₀ ∧
      ∀ [Fintype (BoxRegister d f L M)] [DecidableEq (BoxRegister d f L M)]
        (S : Finset (IntLink d)), (∀ x ∈ S, linkDistance 0 x ≤ r) →
        ∀ A B : quasiLocalStarAlgebra (IntLink d) κ,
          A.val ∈ (configNet (IntLink d) κ).region S → B.val ∈ (configNet (IntLink d) κ).region S →
          RaisesHeights f j (star A.val) → ∀ t : ℝ, |t| ≤ T₀ →
          ∀ (G' : List (Matrix (BoxRegister d f L M) (BoxRegister d f L M) ℂ)) (η : ℝ),
            (∀ V ∈ G', ‖V‖ ≤ 1) →
            List.Forall₂ (fun V V' ↦ ‖V - V'‖ ≤ η) (hb.boxGates d a β f L M t N) G' →
            ‖infiniteVolumeState T b o a β (A.val * (hb.infiniteVolumeDynamics d a β t B).val) -
              registerCorrelation f o L M G'.prod (boxVector L s χ) A.val B.val‖ ≤
              (2 * ε + 2 * ((hb.boxGates d a β f L M t N).length * η)) *
                (‖A.val‖ * ‖B.val‖) := by
  obtain ⟨s, χ, E₀, hsm, hχ, hW⟩ :=
    hb.exists_registerCorrelation hs h hd hfo hfin r j hε hε1 hL hm hM
  refine ⟨s, χ, E₀, hsm, hχ, fun {_ _} S hS A B hA hB hAj t ht G' η hG' hGη ↦ ?_⟩
  have hF := hb.isFiniteRange_plaquettePotential h β (0 : Fin d → ℤ)
  set X := magneticStrength n d ‖β‖ with hX
  have hX0 : 0 ≤ X := hF.strength_nonneg
  have ha := hs.electric_pos
  obtain ⟨hG1, hG2⟩ := norm_registerCircuit_sub_prod_le hF.star_eq (fun _ k ↦ a * ev k) t N hG' hGη
  have hN0 : 0 < N := by rw [hN]; exact Nat.lt_add_right _ one_pos
  have hw : ∀ x ∈ boxLinks (d := d) (fun _ ↦ -(L : ℤ)) (2 * L + 1), ∀ k, f k ≤ M →
      |a * ev k| ≤ a * C * (M : ℝ) ^ 2 := fun _ _ k hk ↦ by
    have h1 : (f k : ℝ) ≤ M := by exact_mod_cast hk
    rw [abs_of_nonneg (mul_nonneg ha.le (hb.ev_nonneg hs.gap_pos k)), mul_assoc]
    refine mul_le_mul_of_nonneg_left ((hev k).trans ?_) ha.le
    gcongr
  have h0 : hb.plaquettePotential (d := d) β ∅ = 0 := by
    rw [hb.plaquettePotential_eq h]
    exact (infinitePlaquettes d).potential_empty _
  have h1 := hF.norm_exp_sub_registerCircuit_le (f := fun _ ↦ f) (o := fun _ ↦ o)
    (E := fun _ k ↦ a * ev k) h0 (by positivity) hw t hN0
  refine (hW S hS A B hA hB hAj t ht G'.prod _ hG1
    ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h1 hG2))).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have hc : ((boxLinks (d := d) (fun _ ↦ -(L : ℤ)) (2 * L + 1)).card : ℝ) ≤
      linkBound d r X ρ T₀ ε := by
    rw [linkBound, ← hL]
    exact_mod_cast card_boxLinks_le L
  have h2 : 2 * (t ^ 2 * ((boxLinks (d := d) (fun _ ↦ -(L : ℤ)) (2 * L + 1)).card *
      (a * C * (M : ℝ) ^ 2 + X)) ^ 2 / (2 * N)) ≤ ε := by
    have ht2 : t ^ 2 ≤ T₀ ^ 2 := by rw [← sq_abs]; gcongr
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN0
    have h3 : T₀ ^ 2 * (linkBound d r X ρ T₀ ε * (a * C * (M : ℝ) ^ 2 + X)) ^ 2 / ε ≤ N := by
      rw [hN, trotterSteps, ← hM]
      push_cast
      exact (Nat.le_ceil _).trans (le_add_of_nonneg_left zero_le_one)
    rw [show ∀ x : ℝ, 2 * (x / (2 * N)) = x / N from fun x ↦ by field_simp, div_le_iff₀ hN']
    rw [div_le_iff₀ hε, mul_comm (N : ℝ)] at h3
    refine le_trans ?_ h3
    gcongr
  have h4 : (registerGates (fun _ ↦ f) (hb.plaquettePotential (d := d) β)
    (boxLinks (fun _ ↦ -(L : ℤ)) (2 * L + 1)) M (fun _ ↦ o) (fun _ k ↦ a * ev k) t N).length =
      (hb.boxGates d a β f L M t N).length := rfl
  rw [h4]
  linarith

include h in
/-- The circuit has at most `(2d - 1) n` gates in every step, `n` the number of links. -/
theorem IsLinkBasis.length_boxGates_le (hd : 0 < d) (L M : ℕ) [Fintype (BoxRegister d f L M)]
    [DecidableEq (BoxRegister d f L M)] (t : ℝ) (N : ℕ) :
    (hb.boxGates d a β f L M t N).length ≤ N * ((2 * d - 1) * (d * (2 * L + 1) ^ d)) := by
  rw [IsLinkBasis.boxGates, length_registerGates, hb.plaquettePotential_eq h]
  gcongr
  exact (IsRepresentationBasis.card_gates_le hd _ _).trans (by gcongr; exact card_boxLinks_le L)

include hs h in
/-- **Real-time correlation functions of the interacting vacuum from a circuit with polynomially
many gates.** At strong coupling, `ρ < 1`, and for fixed couplings, `d ≥ 1`, `r` and `j` there is a
constant `K` such that for every time `T₀ ≥ 0` and accuracy `0 < ε ≤ 1` there are

* a box `[-L, L]^d` and a cutoff `M` of the heights, both at most `K (1 + T₀ + log(1/ε))^d`;
* a ground vector `χ` of the Hamiltonian on this box with heights at most `m ≤ M`;
* a number `N` of steps such that the circuit of the first-order product formula has at most
  `K (1 + T₀ + log(1/ε))^{3d² + 4d + 2} / ε` gates, each of them the exponential of the electric
  energy of a link or of the magnetic energy of a plaquette,

and `|ω(A τ_t(B)) - ⟨W A† χ, B W χ⟩| ≤ (2ε + 2 𝒩 η) ‖A‖ ‖B‖` for `|t| ≤ T₀`, for all operators `A`,
`B` on links at distance at most `r` from the origin such that `A†` raises the heights by at most
`j`, and for every product `W` of contractions that differ by at most `η` from the `𝒩` gates of the
circuit. The preparation of `χ` is not included. -/
theorem IsLinkBasis.exists_circuit_vacuumCorrelation (hd : 0 < d) (hfo : f o = 0)
    (hfin : ∀ N, {k | f k ≤ N}.Finite) {C : ℝ} (hC : 0 ≤ C) (hev : ∀ k, ev k ≤ C * (f k : ℝ) ^ 2)
    (r j : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ T₀ ε : ℝ, 0 ≤ T₀ → 0 < ε → ε ≤ 1 →
      ∃ (L m M N : ℕ) (s : LinkCutoff o) (χ : _) (E₀ : ℝ),
        (L : ℝ) ≤ K * (1 + T₀ + Real.log (1 / ε)) ^ d ∧
        (M : ℝ) ≤ K * (1 + T₀ + Real.log (1 / ε)) ^ d ∧ m ≤ M ∧ (∀ k, k ∈ s.val ↔ f k ≤ m) ∧
        IsCutoffVacuum T b a β L s.val χ E₀ ∧
        ∀ [Fintype (BoxRegister d f L M)] [DecidableEq (BoxRegister d f L M)] (t : ℝ), |t| ≤ T₀ →
          ((hb.boxGates d a β f L M t N).length : ℝ) ≤
            K * (1 + T₀ + Real.log (1 / ε)) ^ (3 * d ^ 2 + 4 * d + 2) / ε ∧
          ∀ (S : Finset (IntLink d)), (∀ x ∈ S, linkDistance 0 x ≤ r) →
          ∀ A B : quasiLocalStarAlgebra (IntLink d) κ,
            A.val ∈ (configNet (IntLink d) κ).region S →
            B.val ∈ (configNet (IntLink d) κ).region S → RaisesHeights f j (star A.val) →
            ∀ (G' : List (Matrix (BoxRegister d f L M) (BoxRegister d f L M) ℂ)) (η : ℝ),
              (∀ V ∈ G', ‖V‖ ≤ 1) →
              List.Forall₂ (fun V V' ↦ ‖V - V'‖ ≤ η) (hb.boxGates d a β f L M t N) G' →
              ‖infiniteVolumeState T b o a β (A.val * (hb.infiniteVolumeDynamics d a β t B).val) -
                registerCorrelation f o L M G'.prod (boxVector L s χ) A.val B.val‖ ≤
                (2 * ε + 2 * ((hb.boxGates d a β f L M t N).length * η)) *
                  (‖A.val‖ * ‖B.val‖) := by
  have hX0 : 0 ≤ magneticStrength n d ‖β‖ :=
    (hb.isFiniteRange_plaquettePotential h β (0 : Fin d → ℤ)).strength_nonneg
  obtain ⟨K, hK, h1⟩ := exists_gates_le hd r j hX0 hs.pos hs.lt_one
    (mul_nonneg hs.electric_pos.le hC)
  refine ⟨K, hK, fun T₀ ε hT hε hε1 ↦ ?_⟩
  obtain ⟨hL, hM, hN⟩ := h1 T₀ ε hT hε hε1
  obtain ⟨s, χ, E₀, hsm, hχ, hW⟩ := hb.exists_circuitCorrelation hs h hd hfo hfin hC hev r j hε hε1
    rfl rfl rfl rfl
  refine ⟨_, _, _, _, s, χ, E₀, hL, hM,
    by rw [registerCutoff, add_assoc]; exact Nat.le_add_right _ _, hsm, hχ,
    fun {_ _} t ht ↦ ⟨le_trans ?_ hN, fun S hS A B hA hB hAj ↦
      hW S hS A B hA hB hAj t ht⟩⟩
  exact_mod_cast hb.length_boxGates_le h hd _ _ t _

include hs h in
/-- **Two Wilson loops.** The statement of
`LGT.YangMills.IsLinkBasis.exists_circuit_vacuumCorrelation` for the ideal circuit and the operators
`A = tr U_l`, `B = tr U_{l'}`, for all lists of steps on links at distance at most `r` from the
origin of which the first visits no link more than `j` times. Nothing is assumed about the heights
that the operators raise. -/
theorem IsLinkBasis.exists_circuit_loopCorrelation (hd : 0 < d) (hfo : f o = 0)
    (hfin : ∀ N, {k | f k ≤ N}.Finite) {C : ℝ} (hC : 0 ≤ C) (hev : ∀ k, ev k ≤ C * (f k : ℝ) ^ 2)
    (r j : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ T₀ ε : ℝ, 0 ≤ T₀ → 0 < ε → ε ≤ 1 →
      ∃ (L m M N : ℕ) (s : LinkCutoff o) (χ : _) (E₀ : ℝ),
        (L : ℝ) ≤ K * (1 + T₀ + Real.log (1 / ε)) ^ d ∧
        (M : ℝ) ≤ K * (1 + T₀ + Real.log (1 / ε)) ^ d ∧ m ≤ M ∧ (∀ k, k ∈ s.val ↔ f k ≤ m) ∧
        IsCutoffVacuum T b a β L s.val χ E₀ ∧
        ∀ [Fintype (BoxRegister d f L M)] [DecidableEq (BoxRegister d f L M)] (t : ℝ), |t| ≤ T₀ →
          ((hb.boxGates d a β f L M t N).length : ℝ) ≤
            K * (1 + T₀ + Real.log (1 / ε)) ^ (3 * d ^ 2 + 4 * d + 2) / ε ∧
          ∀ l l' : List (IntLink d × Bool), (∀ x ∈ l, linkDistance 0 x.1 ≤ r) →
            (∀ x ∈ l', linkDistance 0 x.1 ≤ r) → (∀ x, (l.map Prod.fst).count x ≤ j) →
              ‖infiniteVolumeState T b o a β (hb.loopOperator l *
                  (hb.infiniteVolumeDynamics d a β t (hb.quasiLocalLoop l')).val) -
                registerCorrelation f o L M (hb.boxGates d a β f L M t N).prod (boxVector L s χ)
                  (hb.loopOperator l) (hb.loopOperator l')‖ ≤
                2 * ε * (‖hb.loopOperator l‖ * ‖hb.loopOperator l'‖) := by
  obtain ⟨K, hK, h1⟩ := hb.exists_circuit_vacuumCorrelation hs h hd hfo hfin hC hev r j
  refine ⟨K, hK, fun T₀ ε hT hε hε1 ↦ ?_⟩
  obtain ⟨L, m, M, N, s, χ, E₀, hL, hM, hmM, hsm, hχ, hW⟩ := h1 T₀ ε hT hε hε1
  refine ⟨L, m, M, N, s, χ, E₀, hL, hM, hmM, hsm, hχ, fun {_ _} t ht ↦ ⟨(hW t ht).1,
    fun l l' hl hl' hj ↦ ?_⟩⟩
  have hF := hb.isFiniteRange_plaquettePotential h β (0 : Fin d → ℤ)
  have h2 := (hW t ht).2 ((l ++ l').map Prod.fst).toFinset (fun x hx ↦ ?_) (hb.quasiLocalLoop l)
    (hb.quasiLocalLoop l') (hb.loopOperator_mem fun x hx ↦ ?_) (hb.loopOperator_mem fun x hx ↦ ?_)
    (hb.raisesHeights_star_loopOperator h hj) (hb.boxGates d a β f L M t N) 0
    (norm_le_one_of_mem_registerGates hF.star_eq _ t N)
    (List.forall₂_same.2 fun V _ ↦ by rw [sub_self, norm_zero])
  · rwa [mul_zero, mul_zero, add_zero] at h2
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hx)
    exact (List.mem_append.1 hy).elim (hl y) (hl' y)
  · exact List.mem_toFinset.2 (List.mem_map_of_mem (List.mem_append_left _ hx))
  · exact List.mem_toFinset.2 (List.mem_map_of_mem (List.mem_append_right _ hx))

/-! ### An imperfect Hamiltonian -/

include hs h in
/-- **Local errors of the simulator.** In the situation of
`LGT.YangMills.IsLinkBasis.exists_registerCorrelation` let the simulator have the Hamiltonian
`H_reg + Σ_i Δ_i`, with an error `Δ_i` of size at most `η` for every term, the electric energy of a
link or the magnetic energy of a plaquette. The correlation functions differ from those of the
untruncated theory on `ℤ^d` by at most `(ε + 2 T₀ (2d-1) d (2L+1)^d η) ‖A‖ ‖B‖`: the local errors
enter with a power of the time and of `log(1/ε)`. -/
theorem IsLinkBasis.exists_noisy_vacuumCorrelation (hd : 0 < d) (hfo : f o = 0)
    (hfin : ∀ N, {k | f k ≤ N}.Finite) (r j : ℕ) {T₀ ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    {L m M : ℕ}
    (hL : L = boxRadius d r (magneticStrength n d ‖β‖) ρ T₀ ε)
    (hm : m = boxMargin d r (magneticStrength n d ‖β‖) ρ T₀ ε)
    (hM : M = registerCutoff d r j (magneticStrength n d ‖β‖) ρ T₀ ε) :
    ∃ (s : LinkCutoff o) (χ : _) (E₀ : ℝ), (∀ k, k ∈ s.val ↔ f k ≤ m) ∧
      IsCutoffVacuum T b a β L s.val χ E₀ ∧
      ∀ [Fintype (BoxRegister d f L M)] [DecidableEq (BoxRegister d f L M)]
        (S : Finset (IntLink d)), (∀ x ∈ S, linkDistance 0 x ≤ r) →
        ∀ A B : quasiLocalStarAlgebra (IntLink d) κ,
          A.val ∈ (configNet (IntLink d) κ).region S → B.val ∈ (configNet (IntLink d) κ).region S →
          RaisesHeights f j (star A.val) → ∀ t : ℝ, |t| ≤ T₀ →
          ∀ (Δ : boxLinks (d := d) (fun _ ↦ -(L : ℤ)) (2 * L + 1) ⊕
              activeRegions (hb.plaquettePotential (d := d) β)
                (boxLinks (fun _ ↦ -(L : ℤ)) (2 * L + 1)) →
                  Matrix (BoxRegister d f L M) (BoxRegister d f L M) ℂ) (η : ℝ), 0 ≤ η →
            (∀ i, (Δ i).IsHermitian) → (∀ i, ‖Δ i‖ ≤ η) →
            ‖infiniteVolumeState T b o a β (A.val * (hb.infiniteVolumeDynamics d a β t B).val) -
              registerCorrelation f o L M (NormedSpace.exp
                (t • (-Complex.I • (hb.boxHamiltonian d a β f L M + ∑ i, Δ i))))
                  (boxVector L s χ) A.val B.val‖ ≤
              (ε + 2 * (T₀ * ((2 * d - 1 : ℕ) * (d * (2 * L + 1) ^ d) * η))) *
                (‖A.val‖ * ‖B.val‖) := by
  obtain ⟨s, χ, E₀, hsm, hχ, hW⟩ :=
    hb.exists_registerCorrelation hs h hd hfo hfin r j hε hε1 hL hm hM
  refine ⟨s, χ, E₀, hsm, hχ, fun {_ _} S hS A B hA hB hAj t ht Δ η hη hΔ hΔη ↦ ?_⟩
  have hF := hb.isFiniteRange_plaquettePotential h β (0 : Fin d → ℤ)
  have hT : 0 ≤ T₀ := (abs_nonneg t).trans ht
  have hH : (hb.boxHamiltonian d a β f L M).IsHermitian := isHermitian_registerMatrix _ hF.star_eq
  have hS' : (∑ i, Δ i).IsHermitian :=
    isSelfAdjoint_sum Finset.univ fun i _ ↦ (hΔ i : IsSelfAdjoint (Δ i))
  have h1 : ‖∑ i, Δ i‖ ≤ (2 * d - 1 : ℕ) * (d * (2 * L + 1) ^ d) * η := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ η fun i _ ↦ hΔη i).trans ?_)
    rw [nsmul_eq_mul, Finset.card_univ]
    refine mul_le_mul_of_nonneg_right ?_ hη
    have h2 : Fintype.card (boxLinks (d := d) (fun _ ↦ -(L : ℤ)) (2 * L + 1) ⊕
        activeRegions (hb.plaquettePotential (d := d) β)
          (boxLinks (fun _ ↦ -(L : ℤ)) (2 * L + 1))) ≤ (2 * d - 1) * (d * (2 * L + 1) ^ d) := by
      rw [hb.plaquettePotential_eq h]
      exact (IsRepresentationBasis.card_gates_le hd _ _).trans
        (by gcongr; exact card_boxLinks_le L)
    exact_mod_cast h2
  refine hW S hS A B hA hB hAj t ht _ _ ?_
    ((norm_exp_sub_exp_matrix_le hH (hH.add hS') t).trans ?_)
  · have h2 := norm_exp_neg_I_smul_matrix_le (hH.add hS') t
    rwa [show (-Complex.I * t) • _ = t • (-Complex.I • _) by
      rw [← Complex.coe_smul, smul_smul, mul_comm]] at h2
  · rw [sub_add_cancel_left, norm_neg]
    gcongr

/-! ### The heights -/

/-- **The heights exist for every compact matrix group**: the height `⌈√(E²/C)⌉` with a suitable
constant `C > 0` satisfies all conditions of this file. -/
theorem IsLinkBasis.exists_height_ev_le [DecidableEq ι]
    (hb : IsLinkBasis μ hD hU T b ev o c) (hT : IsColourBasis T) : ∃ C : ℝ, 0 < C ∧
      IsUnitaryLink b (fun k ↦ casimirHeight C (ev k)) (linkU D) (linkUrev D) ∧
        casimirHeight C (ev o) = 0 ∧ (∀ N, {k | casimirHeight C (ev k) ≤ N}.Finite) ∧
          ∀ k, ev k ≤ C * (casimirHeight C (ev k) : ℝ) ^ 2 := by
  obtain ⟨C, hC, h1, h2, h3⟩ := hb.exists_height hT
  exact ⟨C, hC, h1, h2, h3, fun k ↦ (casimirHeight_le_iff hC).1 le_rfl⟩

end YangMills

end LGT

end
