/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.InfiniteVolumeDynamics
import LGTLean.Models.YangMills.PlaquettePotentialRange
import LGTLean.Models.YangMills.VacuumHeightCutoff

/-!
# Real-time correlation functions in the interacting vacuum on a finite register
-/

open Filter ManyBody MeasureTheory Topology
open scoped TensorProduct Matrix InnerProductSpace lp

noncomputable section

namespace LGT

namespace YangMills

open ProductVacuum RepFunctions

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G]
  {ι : Type*} [Fintype ι] {μ : Measure G} [IsProbabilityMeasure μ] {hD : Continuous D}
  {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {T : ι → lieAlgebra D} {κ : Type*}
  {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {c : ℝ} {d : ℕ} {a : ℝ} {β : ℂ} {ρ : ℝ}
  {f : κ → ℕ}

/-- The steps of a plaquette of the open lattice visit no link twice. -/
theorem nodup_linkList_hypercubicOpenSquares {L : ℕ}
    (p : {p : HypercubicOpenPlaquetteIndex L d // p.val.2.val.1 < p.val.2.val.2}) :
    (hypercubicOpenSquares L d p).2.linkList.Nodup := by
  have h1 := map_steps_hypercubicOpenSquares (fun _ ↦ 0) L p
  have h2 := (infinitePlaquettes d).nodup
    ((fun i ↦ (0 : ℤ) + ((p.val.val.1 i : ℕ) : ℤ)), ⟨p.val.val.2.val, p.property⟩)
  have h3 : ((hypercubicOpenSquares L d p).2.steps.map
      (Prod.map (openLinkEmb (fun _ ↦ 0) L) id)).map Prod.fst =
        (hypercubicOpenSquares L d p).2.linkList.map (openLinkEmb (fun _ ↦ 0) L) := by
    rw [Lattice.Path.linkList, List.map_map, List.map_map]
    rfl
  rw [h1] at h3
  exact List.Nodup.of_map _ (h3 ▸ h2)

variable (T b o a β) in
/-- **A ground vector of the open lattice on the box `[-L, L]^d` at the cutoff `s`** of the states
of the links: a unit eigenvector `χ` of the compression of the Hamiltonian with the lowest
eigenvalue. -/
structure IsCutoffVacuum (L : ℕ) (s : Finset κ)
    (χ : Config (fun _ : HypercubicOpenLink (2 * L + 1) d ↦ s) → ℂ) (E₀ : ℝ) : Prop where
  /-- The vector is normalized. -/
  norm_eq_one : ‖WithLp.toLp 2 χ‖ = 1
  /-- The vector is an eigenvector. -/
  mulVec_eq : (Matrix.of fun z y ↦ (pureBasis b (Fin d → Fin (2 * L + 1)) _).repr
    (pureHamiltonian T (hypercubicOpen (2 * L + 1) d) (fun _ ↦ a)
      (hypercubicOpenSquares (2 * L + 1) d) (fun _ ↦ β)
        (pureBasis b (Fin d → Fin (2 * L + 1)) _ (cutoffIndex _ s y))) (cutoffIndex _ s z)) *ᵥ χ =
          (E₀ : ℂ) • χ
  /-- The eigenvalue is the lowest one. -/
  le : ∀ φ : Config (fun _ : HypercubicOpenLink (2 * L + 1) d ↦ s) → ℂ,
    E₀ * ‖WithLp.toLp 2 φ‖ ^ 2 ≤ (star φ ⬝ᵥ
      ((Matrix.of fun z y ↦ (pureBasis b (Fin d → Fin (2 * L + 1)) _).repr
        (pureHamiltonian T (hypercubicOpen (2 * L + 1) d) (fun _ ↦ a)
          (hypercubicOpenSquares (2 * L + 1) d) (fun _ ↦ β)
            (pureBasis b (Fin d → Fin (2 * L + 1)) _ (cutoffIndex _ s y)))
              (cutoffIndex _ s z)) *ᵥ φ)).re

/-- The state of the register: a vector on the links of the box, with the links outside in the
state `o`. -/
def boxVector (L : ℕ) (s : LinkCutoff o)
    (χ : Config (fun _ : HypercubicOpenLink (2 * L + 1) d ↦ s.val) → ℂ) :
    ConfigL2 (IntLink d) κ :=
  finiteL2 (cutConfig (openLinkEmb (fun _ ↦ -(L : ℤ)) (2 * L + 1)) s.val ⟨o, s.property⟩) χ

section Equal

variable [DecidableEq κ] (hb : IsLinkBasis μ hD hU T b ev o c)
  (hs : IsUniformStrongCoupling (Fintype.card n) d c a β ρ)
  (h : IsUnitaryLink b f (linkU D) (linkUrev D)) (hfo : f o = 0)
include hb hs h hfo

/-- **The vacuum in infinite volume on a finite register.** At strong coupling there is a ground
vector `χ` of the Hamiltonian on the links of the box `[-L, L]^d` with a cutoff that keeps all
states of height at most `N`, such that for every operator `O` on links that start at a distance of
at least `m` from the boundary of the box

`|ω(O) - ⟨χ, O χ⟩| ≤ 8 (√2^{|A|} ‖O‖ e^{|A|/4}) (ρ^m + ρ^{N+1})`,

`ω` the vacuum of the untruncated theory in infinite volume. -/
theorem IsLinkBasis.exists_isCutoffVacuum (L : ℕ) (s : LinkCutoff o) {N : ℕ}
    (hN : ∀ k, f k ≤ N → k ∈ s.val) :
    ∃ χ E₀, IsCutoffVacuum T b a β L s.val χ E₀ ∧
      ∀ (A : Finset (IntLink d)) (m : ℕ), (∀ t ∈ A, InBox (fun _ ↦ -(L : ℤ)) (2 * L + 1) m t.1) →
        ∀ O ∈ (configNet (IntLink d) κ).region A,
          ‖infiniteVolumeState T b o a β O - ⟪boxVector L s χ, O (boxVector L s χ)⟫_ℂ‖ ≤
            8 * (√2 ^ A.card * ‖O‖ * Real.exp (A.card / 4)) * (ρ ^ m + ρ ^ (N + 1)) := by
  have hsc := hs.isStrongCoupling (Λ := hypercubicOpen (2 * L + 1) d)
    (plaq := hypercubicOpenSquares (2 * L + 1) d) length_hypercubicOpenSquares_le
    card_filter_mem_links_hypercubicOpenSquares_le
  obtain ⟨E₀, χ, hχ1, hχE, hχO, hχgap⟩ := hb.exists_cutoff_groundVector
    (V := Fin d → Fin (2 * L + 1)) hs.gap_pos hs.pos hs.lt_one hsc s.val s.property
  have hδ := (hb.isWeakPerturbationL2 hsc hs.gap_pos {o}
    (Finset.mem_singleton_self o)).gapConstant_pos
  refine ⟨χ, E₀, ⟨hχ1, hχE, fun φ ↦ le_trans ?_ (hχgap φ)⟩, fun A m hA O hO ↦ ?_⟩
  · have h1 : ‖star χ ⬝ᵥ φ‖ ≤ ‖WithLp.toLp 2 φ‖ := by
      have h2 := norm_inner_le_norm (𝕜 := ℂ) (WithLp.toLp 2 χ) (WithLp.toLp 2 φ)
      rw [hχ1, one_mul] at h2
      rwa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h2
    have h3 : ‖star χ ⬝ᵥ φ‖ ^ 2 ≤ ‖WithLp.toLp 2 φ‖ ^ 2 := by gcongr
    have h4 := mul_nonneg hδ.le (sub_nonneg.2 h3)
    linarith
  · obtain ⟨E₁, Ω, hΩ⟩ := hb.exists_isGroundVector (Λ := hypercubicOpen (2 * L + 1) d)
      (plaq := hypercubicOpenSquares (2 * L + 1) d) (β := fun _ ↦ β) (a := fun _ ↦ a)
      hs.gap_pos.le fun _ ↦ hs.electric_pos
    have h1 := hb.norm_vacuumState_sub_infiniteVolumeState_le hs
      (agreesOnBox_hypercubicOpen (fun _ ↦ -(L : ℤ)) (2 * L + 1)) length_hypercubicOpenSquares_le
      card_filter_mem_links_hypercubicOpenSquares_le hΩ hA hO
    have h2 := hb.norm_vacuumState_sub_vacuumExpectation_le
      (η := openLinkEmb (d := d) (fun _ ↦ -(L : ℤ)) (2 * L + 1)) hs.gap_pos hs.pos hs.lt_one hsc hΩ
      h hfo nodup_linkList_hypercubicOpenSquares s hN hO
    rw [← hχO, ← inner_finiteL2_apply] at h2
    rw [norm_sub_rev] at h1
    refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add h1 h2).trans ?_)
    have h3 : 0 ≤ √2 ^ A.card * ‖O‖ * Real.exp (A.card / 4) := by positivity
    have h4 : 0 ≤ ρ ^ (N + 1) := by have := hs.pos; positivity
    push_cast
    nlinarith [mul_nonneg h3 h4]

end Equal

/-! ### Correlation functions -/

section Correlation

theorem mem_boxLinks_of_linkDistance_le {L ℓ m : ℕ} (hm : 1 ≤ m) (hL : ℓ + m ≤ L)
    {x : IntLink d} (hx : linkDistance 0 x ≤ ℓ) :
    InBox (fun _ ↦ -(L : ℤ)) (2 * L + 1) m x.1 ∧ x ∈ boxLinks (fun _ ↦ -(L : ℤ)) (2 * L + 1) := by
  have h1 : ∀ i, (x.1 i).natAbs ≤ ℓ := fun i ↦ by
    have h2 := Finset.single_le_sum (f := fun i ↦ (x.1 i - (0 : Fin d → ℤ) i).natAbs)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    have h3 := h2.trans hx
    simpa using h3
  have h2 : InBox (fun _ ↦ -(L : ℤ)) (2 * L + 1) m x.1 := fun i ↦ by
    have := h1 i
    push_cast
    omega
  refine ⟨h2, mem_boxLinks.2 ((agreesOnBox_hypercubicOpen _ _).link _ _ (h2.mono (Nat.zero_le _))
    ?_)⟩
  have := h2 x.2
  push_cast at this ⊢
  omega

/-- The configurations of the vector of the register have small heights. -/
theorem boxVector_mem_registerSpace (L : ℕ) (s : LinkCutoff o) {N : ℕ} (hN : ∀ k ∈ s.val, f k ≤ N)
    (χ : Config (fun _ : HypercubicOpenLink (2 * L + 1) d ↦ s.val) → ℂ) (Λ : Finset (IntLink d)) :
    boxVector L s χ ∈ registerSpace (fun _ ↦ f) Λ N := fun k hk ↦ by
  refine finiteL2_apply_of_notMem _ _ fun y hy ↦ hk fun x _ ↦ ?_
  rw [← hy]
  by_cases hx : ∃ e, openLinkEmb (fun _ ↦ -(L : ℤ)) (2 * L + 1) e = x
  · obtain ⟨e, rfl⟩ := hx
    rw [cutConfig_apply]
    exact hN _ (y e).property
  · push Not at hx
    rw [cutConfig_of_notMem _ _ _ _ hx]
    exact hN _ s.property

variable [DecidableEq κ] (hb : IsLinkBasis μ hD hU T b ev o c)
  (hs : IsUniformStrongCoupling (Fintype.card n) d c a β ρ)
  (h : IsUnitaryLink b f (linkU D) (linkUrev D))

variable (d a) in
/-- **The evolution on the register** of the links of the box `[-L, L]^d` with heights at most `M`,
generated by the matrix elements of the Hamiltonian. -/
def IsLinkBasis.boxRegisterFlow (hb : IsLinkBasis μ hD hU T b ev o c) (f : κ → ℕ) (β : ℂ)
    (L M : ℕ) : UnitaryFlow (ConfigL2 (IntLink d) κ) :=
  registerFlow (fun _ ↦ f) (fun _ k ↦ a * ev k) (hb.isDecayingPotential (d := d) β).star_eq
    (boxLinks (fun _ ↦ -(L : ℤ)) (2 * L + 1)) M

include hs h in
/-- **Real-time correlation functions in the interacting vacuum, on a finite register.** Let `Φ` be
a unit vector on the links of the box `[-L, L]^d` with heights at most `N` whose expectation values
approximate those of the vacuum `ω` in infinite volume, as in
`LGT.YangMills.IsLinkBasis.exists_isCutoffVacuum`. Let `A` and `B` be operators on links at distance
at most `r` from the origin, and let `A†` raise the heights by at most `j`. For `r ≤ ℓ`, `m ≥ 1` and
`ℓ + m ≤ L`

`|ω(A τ_t(B)) - ⟨e^{-itH_reg} A† Φ, B e^{-itH_reg} Φ⟩| ≤ ‖A‖ ‖B‖ (3 δ₁ + 2 δ₂ + 8 δ₃)`,

with the register of heights at most `N + j + m'` and

* `δ₁ = ManyBody.tailError`, `2|t| e^{128 χ|t|} 4^{r+1} χ d 3^d 2^{-ℓ}`, `χ = 4 n (d-1) |β|`;
* `δ₂ = ManyBody.cutoffError |Λ| (χ|t|) m'`, `Λ` the links of the box;
* `δ₃ = (√2 e^{1/4})^{d (2ℓ+1)^d} (ρ^m + ρ^{N+1})`. -/
theorem IsLinkBasis.norm_vacuumCorrelation_sub_register_le {L N r ℓ m : ℕ}
    {Φ : ConfigL2 (IntLink d) κ} (hΦ1 : ‖Φ‖ = 1)
    (hΦN : Φ ∈ registerSpace (fun _ ↦ f) (boxLinks (fun _ ↦ -(L : ℤ)) (2 * L + 1)) N)
    (hΦ : ∀ (S : Finset (IntLink d)) (m : ℕ),
      (∀ t ∈ S, InBox (fun _ ↦ -(L : ℤ)) (2 * L + 1) m t.1) →
        ∀ O ∈ (configNet (IntLink d) κ).region S,
          ‖infiniteVolumeState T b o a β O - ⟪Φ, O Φ⟫_ℂ‖ ≤
            8 * (√2 ^ S.card * ‖O‖ * Real.exp (S.card / 4)) * (ρ ^ m + ρ ^ (N + 1)))
    (hrℓ : r ≤ ℓ) (hm : 1 ≤ m) (hL : ℓ + m ≤ L) {S : Finset (IntLink d)}
    (hS : ∀ x ∈ S, linkDistance 0 x ≤ r) {A B : quasiLocalStarAlgebra (IntLink d) κ}
    (hA : A.val ∈ (configNet (IntLink d) κ).region S)
    (hB : B.val ∈ (configNet (IntLink d) κ).region S) {j : ℕ}
    (hAj : ∀ M, ∀ ψ ∈ registerSpace (fun _ ↦ f) (boxLinks (d := d) (fun _ ↦ -(L : ℤ)) (2 * L + 1)) M,
      (star A.val) ψ ∈ registerSpace (fun _ ↦ f) (boxLinks (fun _ ↦ -(L : ℤ)) (2 * L + 1)) (M + j))
    (m' : ℕ) (t : ℝ) :
    ‖infiniteVolumeState T b o a β (A.val * (hb.infiniteVolumeDynamics d a β t B).val) -
        ⟪hb.boxRegisterFlow d a f β L (N + j + m') t ((star A.val) Φ),
          B.val (hb.boxRegisterFlow d a f β L (N + j + m') t Φ)⟫_ℂ‖ ≤
      ‖A.val‖ * ‖B.val‖ *
        (3 * tailError 2 4 (magneticStrength n d ‖β‖) (d * 3 ^ d) r ℓ t +
          2 * cutoffError (boxLinks (d := d) (fun _ ↦ -(L : ℤ)) (2 * L + 1)).card
            (magneticStrength n d ‖β‖ * |t|) m' +
          8 * (√2 * Real.exp (1 / 4)) ^ (d * (2 * ℓ + 1) ^ d) * (ρ ^ m + ρ ^ (N + 1))) := by
  classical
  have hF := hb.isFiniteRange_plaquettePotential h β (0 : Fin d → ℤ)
  have hρ := hs.pos
  set Λ := boxLinks (d := d) (fun _ ↦ -(L : ℤ)) (2 * L + 1) with hΛdef
  set Eₗ : IntLink d → κ → ℝ := fun _ k ↦ a * ev k with hEₗ
  have hball : ∀ x ∈ hF.ball ℓ, InBox (fun _ ↦ -(L : ℤ)) (2 * L + 1) m x.1 ∧ x ∈ Λ := fun x hx ↦
    mem_boxLinks_of_linkDistance_le hm hL (hF.mem_ball.1 hx)
  have hΛ : hF.ball ℓ ⊆ Λ := fun x hx ↦ (hball x hx).2
  set τB : ConfigL2 (IntLink d) κ →L[ℂ] ConfigL2 (IntLink d) κ :=
    (hb.infiniteVolumeDynamics d a β t B).val with hτB
  set Y := (onSiteFlow Eₗ hF.star_eq (hF.ball ℓ)).conj t B.val with hY
  have hSball : S ⊆ hF.ball ℓ := fun x hx ↦ hF.mem_ball.2 ((hS x hx).trans hrℓ)
  set X : (configNet (IntLink d) κ).quasiLocal := ⟨B.val, B.property⟩ with hX
  set δ := tailError 2 4 (magneticStrength n d ‖β‖) (d * 3 ^ d) r ℓ t with hδ
  -- the infinite system and the ball
  have h1 : ‖τB - Y‖ ≤ δ * ‖B.val‖ :=
    hF.norm_dynamics_sub_conj_le Eₗ subset_rfl hS hrℓ (X := X) hB t
  have hYmem : Y ∈ (configNet (IntLink d) κ).region (hF.ball ℓ) :=
    conj_onSiteFlow_mem Eₗ hF.star_eq hF.isLocal _ t ((configNet (IntLink d) κ).mono hSball hB)
  have hYn : ‖Y‖ ≤ ‖B.val‖ := by
    rw [hY, UnitaryFlow.conj, CStarRing.norm_mul_mem_unitary _ (UnitaryFlow.toCLM_mem_unitary _ _),
      CStarRing.norm_mem_unitary_mul _ (UnitaryFlow.toCLM_mem_unitary _ _)]
  have hAY : A.val * Y ∈ (configNet (IntLink d) κ).region (hF.ball ℓ) :=
    mul_mem ((configNet (IntLink d) κ).mono hSball hA) hYmem
  have hq : ∀ {O : ConfigL2 (IntLink d) κ →L[ℂ] ConfigL2 (IntLink d) κ} {S : Finset (IntLink d)},
      O ∈ (configNet (IntLink d) κ).region S → O ∈ (configNet (IntLink d) κ).quasiLocal :=
    fun hO ↦ (configNet (IntLink d) κ).region_le_quasiLocal _ hO
  -- the vacuum
  have h2 : ‖infiniteVolumeState T b o a β (A.val * τB) -
      infiniteVolumeState T b o a β (A.val * Y)‖ ≤ ‖A.val‖ * (δ * ‖B.val‖) := by
    have hτ : τB ∈ (configNet (IntLink d) κ).quasiLocal :=
      (hb.infiniteVolumeDynamics d a β t B).property
    have h3 : A.val * τB = A.val * (τB - Y) + A.val * Y := by rw [mul_sub, sub_add_cancel]
    have h4 : A.val * (τB - Y) ∈ (configNet (IntLink d) κ).quasiLocal :=
      mul_mem A.property (sub_mem hτ (hq hYmem))
    rw [h3, hb.infiniteVolumeState_add hs h4 (hq hAY), add_sub_cancel_right]
    refine (hb.norm_infiniteVolumeState_le hs h4).trans ((norm_mul_le _ _).trans ?_)
    gcongr
  have hcard : (hF.ball ℓ).card ≤ d * (2 * ℓ + 1) ^ d :=
    card_le_of_linkDistance_le fun x hx ↦ hF.mem_ball.1 hx
  have h3 := hΦ (hF.ball ℓ) m (fun x hx ↦ (hball x hx).1) _ hAY
  have h3' : 8 * (√2 ^ (hF.ball ℓ).card * ‖A.val * Y‖ * Real.exp ((hF.ball ℓ).card / 4)) *
      (ρ ^ m + ρ ^ (N + 1)) ≤ ‖A.val‖ * ‖B.val‖ *
        (8 * (√2 * Real.exp (1 / 4)) ^ (d * (2 * ℓ + 1) ^ d) * (ρ ^ m + ρ ^ (N + 1))) := by
    have e1 : Real.exp ((hF.ball ℓ).card / 4) = Real.exp (1 / 4) ^ (hF.ball ℓ).card := by
      rw [← Real.exp_natCast_mul]; congr 1; ring
    have h5 : (1 : ℝ) ≤ √2 * Real.exp (1 / 4) :=
      one_le_mul_of_one_le_of_one_le (Real.one_le_sqrt.2 one_le_two)
        (Real.one_le_exp (by norm_num))
    have h6 := pow_le_pow_right₀ h5 hcard
    have h7 : ‖A.val * Y‖ ≤ ‖A.val‖ * ‖B.val‖ := (norm_mul_le _ _).trans (by gcongr)
    rw [e1]
    calc _ = 8 * ((√2 * Real.exp (1 / 4)) ^ (hF.ball ℓ).card * ‖A.val * Y‖) *
          (ρ ^ m + ρ ^ (N + 1)) := by rw [mul_pow]; ring
      _ ≤ 8 * ((√2 * Real.exp (1 / 4)) ^ (d * (2 * ℓ + 1) ^ d) * (‖A.val‖ * ‖B.val‖)) *
          (ρ ^ m + ρ ^ (N + 1)) := by gcongr
      _ = _ := by ring
  -- back to the infinite system, in the state of the register
  have hstar : ‖star A.val‖ = ‖A.val‖ := norm_star _
  have hAΦ : ‖(star A.val) Φ‖ ≤ ‖A.val‖ := by
    refine ((star A.val).le_opNorm Φ).trans_eq ?_
    rw [hΦ1, mul_one, hstar]
  have hadj : ∀ O : ConfigL2 (IntLink d) κ →L[ℂ] ConfigL2 (IntLink d) κ,
      ⟪Φ, (A.val * O) Φ⟫_ℂ = ⟪(star A.val) Φ, O Φ⟫_ℂ := fun O ↦ by
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
    rfl
  have h4 : ‖⟪Φ, (A.val * Y) Φ⟫_ℂ - ⟪(star A.val) Φ, τB Φ⟫_ℂ‖ ≤ ‖A.val‖ * (δ * ‖B.val‖) := by
    rw [hadj, ← inner_sub_right, ← sub_apply]
    refine (norm_inner_le_norm _ _).trans (mul_le_mul hAΦ ?_ (norm_nonneg _) (norm_nonneg _))
    refine ((Y - τB).le_opNorm Φ).trans ?_
    rw [hΦ1, mul_one, norm_sub_rev]
    exact h1
  -- the register
  have h5 := hF.norm_inner_dynamics_sub_register_le_of_ball_subset
    (hb.isHeightStep_plaquettePotential h β) Eₗ hΛ hS hrℓ (X := X) hB (hAj N Φ hΦN)
    (registerSpace_mono _ Λ (Nat.le_add_right N j) hΦN) m' t
  have hδ0 : 0 ≤ δ := by
    have := hF.strength_nonneg
    rw [hδ, tailError]; positivity
  have hc0 := cutoffError_nonneg Λ.card (y := magneticStrength n d ‖β‖ * |t|)
    (mul_nonneg hF.strength_nonneg (abs_nonneg t)) m'
  have h5' : (δ + 2 * cutoffError Λ.card (magneticStrength n d ‖β‖ * |t|) m') * ‖B.val‖ *
      ‖(star A.val) Φ‖ * ‖Φ‖ ≤ ‖A.val‖ * ‖B.val‖ *
        (δ + 2 * cutoffError Λ.card (magneticStrength n d ‖β‖ * |t|) m') := by
    rw [hΦ1, mul_one]
    calc _ ≤ (δ + 2 * cutoffError Λ.card (magneticStrength n d ‖β‖ * |t|) m') * ‖B.val‖ *
          ‖A.val‖ := by gcongr
      _ = _ := by ring
  refine (norm_sub_le_norm_sub_add_norm_sub _ (infiniteVolumeState T b o a β (A.val * Y)) _).trans ?_
  refine (add_le_add h2 ((norm_sub_le_norm_sub_add_norm_sub _ ⟪Φ, (A.val * Y) Φ⟫_ℂ _).trans
    (add_le_add (h3.trans h3') ((norm_sub_le_norm_sub_add_norm_sub _
      ⟪(star A.val) Φ, τB Φ⟫_ℂ _).trans (add_le_add h4 (h5.trans h5')))))).trans (le_of_eq ?_)
  ring

end Correlation

end YangMills

end LGT

end
