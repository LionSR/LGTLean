/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.InfiniteVolumeDynamics
import LGTLean.Models.YangMills.PlaquettePotentialRange
import LGTLean.Models.YangMills.VacuumHeightCutoff
import LGTLean.Net.RegisterCorrelation

/-!
# Real-time correlation functions in the interacting vacuum on a finite register

Let `ω` be the vacuum in infinite volume of the Yang–Mills Hamiltonian
`H = a Σ_x E_x² + β Σ_p tr U_p + β̄ Σ_p tr U_p†` on `ℤ^d`, with a compact matrix group and without
a truncation of the links, and let `τ_t` be its dynamics. **Strong coupling is a hypothesis**
(`LGT.YangMills.IsUniformStrongCoupling`), and the lattice spacing is fixed. The height of a state
of a link is `⌈√(E²/C)⌉`, or any function that the link variables raise by at most
one.

* `LGT.YangMills.IsLinkBasis.exists_isCutoffVacuum`: the ground vector `χ` of the Hamiltonian on the
  links of the box `[-L, L]^d` with heights at most `N` has the local expectation values of `ω`, up
  to `8 (√2 e^{1/4})^{|A|} ‖O‖ (ρ^m + ρ^{N+1})` for an operator `O` on the links in `A`, at a
  distance `m` from the boundary.
* `LGT.YangMills.IsLinkBasis.norm_vacuumCorrelation_sub_register_le`: `ω(A τ_t(B))` differs from
  `⟨e^{-itH_reg} A† χ, B e^{-itH_reg} χ⟩`, with the evolution on the links of the box with heights
  at most `N + j + m'`, by an explicit error.
* `LGT.YangMills.IsLinkBasis.exists_register_vacuumCorrelation`: the box and the cutoffs for a given
  time and accuracy.

**The operator `A`.** Its adjoint has to raise the heights by at most a given number `j`: this holds
for Wilson loops and for functions of the electric fields. Without a condition of this kind the
claim fails uniformly in `A`: an operator of norm one may take the vacuum to states above any
cutoff. There is no such condition on `B`.

**The size.** The error of the state on the light cone of `B` has the factor
`(√2 e^{1/4})^{d (2ℓ+1)^d}`, with `ℓ = O(|t| + r + log(1/ε))`. The side of the box and the cutoff of
the state are therefore of the order `ℓ^d`, a polynomial in the time and in `log(1/ε)`.

**What is not included.** The state `χ` is the ground vector of a finite matrix; its preparation on
a quantum computer is not treated. The evolution on the register is `ManyBody.registerFlow`, the
exponential of a finite matrix.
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

variable (hb : IsLinkBasis μ hD hU T b ev o c)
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
  classical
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

variable (hb : IsLinkBasis μ hD hU T b ev o c)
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
    (hAj : ∀ M, ∀ ψ ∈ registerSpace (fun _ ↦ f)
        (boxLinks (d := d) (fun _ ↦ -(L : ℤ)) (2 * L + 1)) M,
      (star A.val) ψ ∈
        registerSpace (fun _ ↦ f) (boxLinks (fun _ ↦ -(L : ℤ)) (2 * L + 1)) (M + j))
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
  have hball : ∀ x ∈ hF.ball ℓ, InBox (fun _ ↦ -(L : ℤ)) (2 * L + 1) m x.1 ∧
      x ∈ boxLinks (fun _ ↦ -(L : ℤ)) (2 * L + 1) := fun x hx ↦
    mem_boxLinks_of_linkDistance_le hm hL (hF.mem_ball.1 hx)
  have hcard : (hF.ball ℓ).card ≤ d * (2 * ℓ + 1) ^ d :=
    card_le_of_linkDistance_le fun x hx ↦ hF.mem_ball.1 hx
  refine hF.norm_correlation_sub_register_le (hb.isHeightStep_plaquettePotential h β)
    (fun _ k ↦ a * ev k) (fun X hX ↦ hb.norm_infiniteVolumeState_le hs hX)
    (fun X hX Y hY ↦ hb.infiniteVolumeState_add hs hX hY) (fun x hx ↦ (hball x hx).2) hΦ1 hΦN
    (by positivity) (fun O hO ↦ (hΦ _ m (fun x hx ↦ (hball x hx).1) O hO).trans ?_) hS hrℓ hA
    (hAj N Φ hΦN) (B := ⟨B.val, B.property⟩) hB m' t
  have e1 : Real.exp ((hF.ball ℓ).card / 4) = Real.exp (1 / 4) ^ (hF.ball ℓ).card := by
    rw [← Real.exp_natCast_mul]; congr 1; ring
  have h5 : (1 : ℝ) ≤ √2 * Real.exp (1 / 4) :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_sqrt.2 one_le_two) (Real.one_le_exp (by norm_num))
  have h6 := pow_le_pow_right₀ h5 hcard
  rw [e1]
  calc _ = 8 * (√2 * Real.exp (1 / 4)) ^ (hF.ball ℓ).card * (ρ ^ m + ρ ^ (N + 1)) * ‖O‖ := by
        rw [mul_pow]; ring
    _ ≤ _ := by gcongr

include hs h in
/-- **A finite register for the real-time correlation functions of the interacting vacuum.** Let the
condition of strong coupling hold with `ρ < 1`, and let finitely many states of a link have a height
at most any given number. For a time `T₀`, an accuracy `ε > 0`, a size `r` of the supports and a
number `j` there are a box `[-L, L]^d`, a cutoff `N` of the state and a cutoff `M` of the register,
and a ground vector `χ` of the Hamiltonian on the links of the box with heights at most `N`, such
that

`|ω(A τ_t(B)) - ⟨e^{-itH_reg} A† χ, B e^{-itH_reg} χ⟩| ≤ ε ‖A‖ ‖B‖`

for all times `|t| ≤ T₀` and all operators `A`, `B` on links at distance at most `r` from the
origin such that `A†` raises the heights by at most `j`. Here `ω` and `τ_t` are the vacuum and the
dynamics of the untruncated theory on `ℤ^d`. The preparation of `χ` is not a part of the
statement. -/
theorem IsLinkBasis.exists_register_vacuumCorrelation (hfo : f o = 0)
    (hfin : ∀ N, {k | f k ≤ N}.Finite) (T₀ : ℝ) {ε : ℝ} (hε : 0 < ε) (r j : ℕ) :
    ∃ (L N M : ℕ) (s : LinkCutoff o) (χ : _) (E₀ : ℝ), (∀ k, k ∈ s.val ↔ f k ≤ N) ∧ N + j ≤ M ∧
      IsCutoffVacuum T b a β L s.val χ E₀ ∧
      ∀ (S : Finset (IntLink d)), (∀ x ∈ S, linkDistance 0 x ≤ r) →
        ∀ A B : quasiLocalStarAlgebra (IntLink d) κ,
          A.val ∈ (configNet (IntLink d) κ).region S → B.val ∈ (configNet (IntLink d) κ).region S →
          (∀ M, ∀ ψ ∈ registerSpace (fun _ ↦ f)
        (boxLinks (d := d) (fun _ ↦ -(L : ℤ)) (2 * L + 1)) M,
            (star A.val) ψ ∈
              registerSpace (fun _ ↦ f) (boxLinks (fun _ ↦ -(L : ℤ)) (2 * L + 1)) (M + j)) →
          ∀ t : ℝ, |t| ≤ T₀ →
            ‖infiniteVolumeState T b o a β (A.val * (hb.infiniteVolumeDynamics d a β t B).val) -
              ⟪hb.boxRegisterFlow d a f β L M t ((star A.val) (boxVector L s χ)),
                B.val (hb.boxRegisterFlow d a f β L M t (boxVector L s χ))⟫_ℂ‖ ≤
              ε * (‖A.val‖ * ‖B.val‖) := by
  have hF := hb.isFiniteRange_plaquettePotential h β (0 : Fin d → ℤ)
  set X := magneticStrength n d ‖β‖ with hX
  have hX0 : 0 ≤ X := hF.strength_nonneg
  have hρ0 := hs.pos
  -- the ball for the light cone
  have ht1 : Tendsto (fun R : ℕ ↦ 3 * tailError 2 4 X (d * 3 ^ d) r R |T₀|) atTop (𝓝 0) := by
    have h1 := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    have h2 := h1.const_mul (3 * (2 * |(|T₀|)| * Real.exp (2 * (4 ^ 2 * (4 : ℕ) * X) * |(|T₀|)|) *
      (4 ^ r * 2 ^ 2 * (X * (d * 3 ^ d)))))
    rw [mul_zero] at h2
    refine h2.congr fun R ↦ ?_
    rw [tailError]
    ring
  obtain ⟨ℓ, hℓr, hℓ⟩ := ((eventually_ge_atTop r).and
    (ht1.eventually_lt_const (by positivity : 0 < ε / 3))).exists
  -- the cutoff of the state and the distance from the boundary
  set Q := 8 * (√2 * Real.exp (1 / 4)) ^ (d * (2 * ℓ + 1) ^ d) with hQ
  have ht2 : Tendsto (fun m : ℕ ↦ Q * (ρ ^ m + ρ ^ (m + 1))) atTop (𝓝 0) := by
    have h1 := tendsto_pow_atTop_nhds_zero_of_lt_one hρ0.le hs.lt_one
    have h2 := (h1.add (h1.comp (tendsto_add_atTop_nat 1))).const_mul Q
    rw [add_zero, mul_zero] at h2
    exact h2
  obtain ⟨m, hm1, hm⟩ := ((eventually_ge_atTop 1).and
    (ht2.eventually_lt_const (by positivity : 0 < ε / 3))).exists
  set L := ℓ + m with hL
  set Λ := boxLinks (d := d) (fun _ ↦ -(L : ℤ)) (2 * L + 1) with hΛ
  -- the cutoff of the register
  obtain ⟨m', hm'⟩ := ((tendsto_cutoffError Λ.card (X * |T₀|)).eventually_lt_const
    (by positivity : 0 < ε / 6)).exists
  let s : LinkCutoff o := ⟨(hfin m).toFinset, by simp [hfo]⟩
  have hsm : ∀ k, k ∈ s.val ↔ f k ≤ m := fun k ↦ by simp [s]
  obtain ⟨χ, E₀, hχ, hχω⟩ := hb.exists_isCutoffVacuum hs h hfo L s fun k hk ↦ (hsm k).2 hk
  refine ⟨L, m, m + j + m', s, χ, E₀, hsm, Nat.le_add_right _ _, hχ,
    fun S hS A B hA hB hAj t ht ↦ ?_⟩
  have hnorm : ‖boxVector L s χ‖ = 1 := (norm_finiteL2 _ χ).trans hχ.norm_eq_one
  have key := hb.norm_vacuumCorrelation_sub_register_le hs h hnorm
    (boxVector_mem_registerSpace L s (fun k hk ↦ (hsm k).1 hk) χ _) hχω hℓr hm1 le_rfl hS hA hB hAj
    m' t
  refine key.trans ?_
  rw [mul_comm ε]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have ht' : |t| ≤ |(|T₀|)| := (ht.trans (le_abs_self _)).trans (le_abs_self _)
  have e1 : tailError 2 4 X (d * 3 ^ d) r ℓ t ≤ tailError 2 4 X (d * 3 ^ d) r ℓ |T₀| := by
    rw [tailError, tailError]
    gcongr
  have e2 : cutoffError Λ.card (X * |t|) m' ≤ cutoffError Λ.card (X * |T₀|) m' :=
    cutoffError_mono _ (by positivity)
      (mul_le_mul_of_nonneg_left (ht.trans (le_abs_self _)) hX0) m'
  linarith

/-- **The heights exist for every compact matrix group.** With a constant `C > 0` that bounds the
electric energy of the entries of the link variable, the height `⌈√(E²/C)⌉` has the properties that
`LGT.YangMills.IsLinkBasis.exists_register_vacuumCorrelation` asks for. -/
theorem IsLinkBasis.exists_height [DecidableEq ι] (hb : IsLinkBasis μ hD hU T b ev o c)
    (hT : IsColourBasis T) : ∃ C : ℝ, 0 < C ∧
      IsUnitaryLink b (fun k ↦ casimirHeight C (ev k)) (linkU D) (linkUrev D) ∧
        casimirHeight C (ev o) = 0 ∧ ∀ N, {k | casimirHeight C (ev k) ≤ N}.Finite := by
  obtain ⟨C, hC, hCD⟩ := exists_coeff_mem_casimirCutoff hb.casimir_eq
  refine ⟨C, hC, isUnitaryLink_linkU hD hU μ hT hb.haarInner_eq hC hb.casimir_eq hCD, ?_,
    finite_casimirHeight_le hD hU hT hC hb.casimir_eq⟩
  rw [hb.ev_vacuum, casimirHeight, zero_div, Real.sqrt_zero, Nat.ceil_zero]

end Correlation

end YangMills

end LGT

end
