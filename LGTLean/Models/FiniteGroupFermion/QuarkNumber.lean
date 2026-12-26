/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.FiniteGroupFermion.GaussProtectionHypercubic
import LGTLean.Net.Leakage.FirstOrderResonance
import LGTLean.Net.LocalSchriefferWolff.ChargelessStates

/-!
# A string of electric flux moves but does not break for exponentially long times

Let `G` be a finite gauge group with staggered fermions of several colours and the mass `M` on the
hypercubic torus `(ℤ_L)^d`, `d ≥ 1`,
```
H = λ_E Σ_e Π_e + M Σ_v (-1)^v N_v + Σ_□ (λ_B Tr U_□ + h.c.) + Σ_e (λ_GM ψ†_x U_e ψ_y + h.c.) .
```
In the bare vacuum the vertices of one sublattice are empty and the others are full. The quarks are
the deviations from this filling, `n_v` on one sublattice and `d_U - n_v` on the other one
(`LGT.FiniteGroupFermion.quarkNumber`), and `H` is `M` times their number plus the terms with
`M = 0`, up to a constant.

`LGT.FiniteGroupFermion.exists_dressing_quarkNumber`: **there is a gauge-invariant quasi-local
unitary `Y` such that for every state `ψ` without quarks the mean number of quarks at every vertex
in the state `Φ = Y* ψ` stays small**, of the order `J / M`, up to times that are exponentially long
in `M / λ₁`. The bounds do not depend on `L`.

**Strings.** `ψ` can be any state without quarks, for example a state with static charges at two
vertices and a string of electric flux between them, of any length. Since `Y` commutes with the
gauge transformations, `Φ` has the same static charges. It looks like `ψ` for local observables, up
to an error of the order `J / M` for each site. The string can move and the flux can fluctuate, but
it cannot be cut by the creation of quarks before the time in the theorem. A state with two quarks
at the static charges has a smaller energy, if the string is long enough. So the time scale is that
of a metastable state; this comparison of the energies is not a part of the theorem.

**The gauge group is finite.** The electric energy of a link is bounded by `ε`, which
enters the strength `J` at a vertex and with it the time scale `e^{(ln 2) M / λ₁}`. For a compact
group with a cutoff of the flux the strength contains the cutoff in the same way. Without a cutoff
the statement for all states without quarks is not expected: on a link with an electric flux of the
order `M / λ_E` a hopping term can change the electric energy by as much as the mass.

The Hamiltonian is that of arXiv:1607.08121, lines 381–425. The method is that of arXiv:1509.05386;
the statement is not in these sources.
-/

open Finset Matrix NormedSpace WithLp
open scoped Matrix.Norms.L2Operator NNReal

noncomputable section

namespace LGT

namespace FiniteGroupFermion

open ManyBody ManyBody.Potential PeriodicAverage GaugeSystem Digital FermionFock Colour

/- The equality of the vertices is decided by their linear order, as in the general statement. -/
attribute [local instance high] LinearOrder.toDecidableEq

/-! ### Matrices -/

section Matrices

variable {C : Type*} [Fintype C] [DecidableEq C]

/-- The projection on the configurations with `f = 0`. -/
private def zeroProj (f : C → ℤ) : Matrix C C ℂ :=
  Matrix.diagonal fun x ↦ if f x = 0 then 1 else 0

private theorem isStarProjection_zeroProj (f : C → ℤ) : IsStarProjection (zeroProj f) where
  isIdempotentElem := by
    rw [IsIdempotentElem, zeroProj, diagonal_mul_diagonal]
    congr 1
    funext x
    split_ifs <;> simp
  isSelfAdjoint := by
    rw [IsSelfAdjoint, zeroProj, star_eq_conjTranspose, diagonal_conjTranspose]
    congr 1
    funext x
    simp only [Pi.star_apply]
    split_ifs <;> simp

private theorem commute_zeroProj (f : C → ℤ) {X : Matrix C C ℂ} (hX : Commute (intDiagonal f) X) :
    Commute (zeroProj f) X := by
  ext x y
  have h1 := congrFun (congrFun hX.eq x) y
  rw [intDiagonal, diagonal_mul, mul_diagonal] at h1
  rw [zeroProj, diagonal_mul, mul_diagonal]
  by_cases hxy : X x y = 0
  · rw [hxy, mul_zero, zero_mul]
  · have h2 : f x = f y := by
      rw [mul_comm] at h1
      exact_mod_cast mul_left_cancel₀ hxy h1
    rw [h2, mul_comm]

/-- The mean of an observable in the state `Y* ψ`. -/
private theorem re_dotProduct_le {A Y R : Matrix C C ℂ} {ψ : C → ℂ} (hR : IsStarProjection R)
    (hRψ : R *ᵥ ψ = ψ) (hψ : ‖toLp 2 ψ‖ = 1) {K : ℝ} (hK : ‖R * (Y * A * star Y) * R‖ ≤ K) :
    (star (star Y *ᵥ ψ) ⬝ᵥ A *ᵥ (star Y *ᵥ ψ)).re ≤ K := by
  have h1 : star (star Y *ᵥ ψ) ⬝ᵥ A *ᵥ (star Y *ᵥ ψ) =
      star ψ ⬝ᵥ (R * (Y * A * star Y) * R) *ᵥ ψ := by
    have h2 : star (star Y *ᵥ ψ) = star ψ ᵥ* Y := by
      rw [star_mulVec, star_eq_conjTranspose, conjTranspose_conjTranspose]
    have h3 : star ψ ᵥ* R = star ψ := by
      have h4 := congrArg star hRψ
      rwa [star_mulVec, ← star_eq_conjTranspose, hR.isSelfAdjoint.star_eq] at h4
    rw [← mulVec_mulVec, hRψ, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec,
      dotProduct_mulVec _ R, h3, h2, ← dotProduct_mulVec]
  rw [h1]
  refine (Complex.re_le_norm _).trans ((norm_star_dotProduct_le _ _).trans ?_)
  rw [hψ, one_mul]
  refine (norm_toLp_mulVec_le _ ψ).trans ?_
  rwa [hψ, mul_one]

end Matrices

/-! ### The general lattice -/

section General

variable {V E : Type*} [Fintype V] [LinearOrder V] [Fintype E] [DecidableEq E] {G : Type*} [Group G]
  [Fintype G] [DecidableEq G] {n : Type*} [Fintype n] [DecidableEq n] {Λ : Lattice V E}
  {D : G →* Matrix n n ℂ} {AL : E → Type*} {AM : V → Type*} [∀ e, Ring (AL e)]
  [∀ e, Algebra ℂ (AL e)] [∀ v, Ring (AM v)] [∀ v, Algebra ℂ (AM v)] {M : Type*} [Fintype M]
  [DecidableEq M] {S : GaugeSystem Λ D AL AM (Matrix ((E → G) × M) ((E → G) × M) ℂ)}
  {τ : ∀ v, AM v} {Q : ∀ e, G → AL e} [Invertible (Fintype.card G : ℂ)]
  {elec : ∀ e, AL e} {helec : ∀ e, elec e ∈ (S.link e).invariants} {mass : ∀ v, AM v}
  {hmass : ∀ v, mass v ∈ (S.matter v).invariants} {P : Type*} [Fintype P]
  {plaq : P → Σ x : V, Λ.Path x x} {β : P → ℂ} {t : E → ℂ}

/-- The Kogut–Susskind structure of the Hamiltonian. -/
local notation "𝕂" =>
  KogutSusskind.linkHopping S elec helec mass hmass plaq β t fun e ↦ star (t e)

/-- **The dressing for a finite gauge group with a large mass**, on any lattice: let `N = Σ_v N_v`
with even gauge-invariant operators `N_v` of the matter at the vertices, `exp (2 π i N) = 1`. Under
`λ N + H₀` a state in the range of a projection that commutes with the commutant of `N` and is
annihilated by `N_v` keeps, after the dressing, a small mean of `N_v` for exponentially long times
(`ManyBody.exists_dressing`). -/
theorem IsFermionSystem.exists_dressing (hS : IsFermionSystem S τ Q)
    (hel : ∀ e, IsSelfAdjoint (S.linkEmb e (elec e)))
    (hma : ∀ v, IsSelfAdjoint (S.matterEmb v (mass v))) (hτm : ∀ v, Commute (τ v) (mass v))
    {ρ : P → P} (hρ : IsOrientationReversal G plaq β ρ)
    (hρv : ∀ q, (plaq (ρ q)).2.vertices = (plaq q).2.vertices)
    (hloop : ∀ e, Λ.src e ≠ Λ.dst e) {g p s : ℕ} {ε ν β₀ t₀ : ℝ≥0}
    (hg : ∀ x, #{e | x ∈ Λ.linkEnds e} ≤ g) (hp : ∀ x, #{q | x ∈ (plaq q).2.vertices} ≤ p)
    (hsz : ∀ q, #(plaq q).2.vertices ≤ s) (hε : ∀ e, ‖S.linkEmb e (elec e)‖ ≤ ε)
    (hν : ∀ v, ‖S.matterEmb v (mass v)‖ ≤ ν) (hβ : ∀ q, ‖β q‖ ≤ β₀) (ht : ∀ e, ‖t e‖ ≤ t₀)
    {Γ : SimpleGraph V} (hΓl : ∀ e, Γ.Adj (Λ.src e) (Λ.dst e))
    (hΓp : ∀ q, IsConnectedIn Γ (plaq q).2.vertices) {N : ∀ v, AM v}
    (hNτ : ∀ v, Commute (τ v) (N v)) (hNinv : ∀ v, N v ∈ (S.matter v).invariants)
    (hτinv : ∀ v, τ v ∈ (S.matter v).invariants)
    (hNs : IsSelfAdjoint (∑ v, S.matterEmb v (N v)))
    (hper : exp ((2 * Real.pi) • (Complex.I • ∑ v, S.matterEmb v (N v))) = 1) {κ₀ κ' μ lam J : ℝ}
    (hμ0 : 0 < μ) (hμ : μ < κ') (hκ : κ' < κ₀)
    (hJ : J = couplingStrength g p s 0 0 (Fintype.card n) ε ν β₀ t₀ 0 κ₀) (hJ0 : 0 < J)
    (hlam : energyScale J κ₀ κ' ≤ lam) :
    ∃ Y ∈ unitary (Matrix ((E → G) × M) ((E → G) × M) ℂ),
      (∀ g, Commute (S.gauge g).val Y) ∧
      (∀ (Z : Finset V), ∀ X ∈ hS.net.region Z,
        ‖Y * X * star Y - X‖ ≤ 4 * Real.pi * J / lam * #Z * ‖X‖) ∧
      ∀ R : Matrix ((E → G) × M) ((E → G) × M) ℂ, IsStarProjection R →
        (∀ X, Commute (∑ v, S.matterEmb v (N v)) X → Commute R X) →
        ∀ v {b : ℝ} {d : ℕ}, HasBallGrowth Γ {v} b d → S.matterEmb v (N v) * R = 0 → ∀ x : ℝ,
          ‖R * (Y * flow (lam • ∑ v, S.matterEmb v (N v) + (𝕂).fermionicHamiltonian τ) x
              (S.matterEmb v (N v)) * star Y) * R‖ ≤
            ‖S.matterEmb v (N v)‖ * (4 * Real.pi * J / lam + 8 * J * |x| *
              Real.exp (-(Real.log 2 * (lam / energyScale J κ₀ κ'))) *
                coneVolume b μ d (lrVelocity (3 * J) κ' μ * |x|)) := by
  let Tb := termBounds elec helec mass hmass plaq β t (fun _ : Empty ↦ (∅ : Finset V))
    (fun _ ↦ (0 : Matrix ((E → G) × M) ((E → G) × M) ℂ)) hS hloop hg hp hsz (b := 0) (r := 0)
    (δ := 0) (fun _ ↦ by simp) (fun j ↦ j.elim) hε hν hβ ht (fun j ↦ j.elim)
  have hstr : Tb.strength κ₀ = J := by
    rw [hJ]; exact strength_termBounds _ _ _ _ _ _ _ _ _ _ _ _ _
  have hsite : ∀ x, ∑ i with x ∈ (𝕂).vertexSupport i, Real.exp (κ₀ * #((𝕂).vertexSupport i)) *
      ‖(𝕂).fermionicTerm τ i‖ ≤ J := fun x ↦ by
    have h1 := Tb.siteStrength_le (κ := κ₀) ((hμ0.trans (hμ.trans hκ)).le) x
    rw [hstr, sum_filter, Fintype.sum_sum_type] at h1
    simp only [Sum.elim_inl, univ_eq_empty, sum_empty, add_zero] at h1
    rwa [sum_filter]
  have hstar := star_gather_linkHopping (helec := helec) (hmass := hmass) (t := t) hS hel hma hρ hρv
  have hmem := (𝕂).fermionicTerm_mem_vertexNet hS.isJWString hτm hS.isGaussLaw
  have hΓ : ∀ i, IsConnectedIn Γ ((𝕂).vertexSupport i) := by
    rintro (e | v | q | i)
    · exact isConnectedIn_pair (hΓl e)
    · exact isConnectedIn_singleton Γ v
    · exact hΓp q
    · change IsConnectedIn Γ ((𝕂).hop i).2.2.vertices
      rw [KogutSusskind.vertices_hop_linkHopping]
      exact isConnectedIn_pair (hΓl i.1)
  have hQmem : ∀ v, S.matterEmb v (N v) ∈ hS.net.region {v} := fun v ↦
    matterEmb_mem_vertexNet _ hS.isGaussLaw (mem_singleton_self v) (hNτ v)
  have hcomm : ∀ u v, Commute (S.matterEmb u (N u)) (S.matterEmb v (N v)) := fun u v ↦ by
    by_cases huv : u = v
    · subst huv; exact Commute.refl _
    · exact hS.net.commute_of_disjoint (by simpa using huv) (hQmem u) (hQmem v)
  obtain ⟨Y, hY, hYX, hYg, hYP⟩ := ManyBody.exists_dressing hNs hstar hper
    (isLocallyGenerated_sum hQmem).closure hmem hΓ hμ0 hμ hκ hJ0 hsite hlam
  refine ⟨Y, hY, fun g ↦ hYg _ (Commute.sum_right _ _ _ fun v _ ↦ ?_) fun i ↦ ?_, hYX,
    fun R hR hRN v b d hball hvR x ↦ ?_⟩
  · exact commute_of_conjAlgEquiv_apply_eq (𝕜 := ℂ)
      (S.conj_gauge_matterEmb_of_mem_invariants g v (hNinv v))
  · exact commute_of_conjAlgEquiv_apply_eq (𝕜 := ℂ) ((𝕂).conj_gauge_fermionicTerm τ hτinv g i)
  · have h1 := hYP R hR hRN hball _ (hQmem v) (Commute.sum_left _ _ _ fun u _ ↦ hcomm u v) hvR x
    rwa [card_singleton, Nat.cast_one, one_mul] at h1

end General

/-! ### The hypercubic torus -/

/-- The volume of a light cone of radius `ρ` around a vertex of `(ℤ_L)^d`: a polynomial of the
degree `d`. -/
abbrev hypercubicCone (d : ℕ) (μ ρ : ℝ) : ℝ := coneVolume (2 ^ d) μ d ρ

section Hypercubic

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {n : Type*} [Fintype n] [DecidableEq n]
  {L d : ℕ} [NeZero L] [Fact (1 < L)] [LinearOrder (Fin d → ZMod L)]
  [Invertible (Fintype.card G : ℂ)] {D : G →* Matrix n n ℂ}
  {AL : (Fin d → ZMod L) × Fin d → Type*} {AM : (Fin d → ZMod L) → Type*}
  [∀ e, Ring (AL e)] [∀ e, Algebra ℂ (AL e)] [∀ v, Ring (AM v)] [∀ v, Algebra ℂ (AM v)]
  {M : Type*} [Fintype M] [DecidableEq M]
  {S : GaugeSystem (hypercubicTorus L d) D AL AM (Matrix (((Fin d → ZMod L) × Fin d → G) × M)
    (((Fin d → ZMod L) × Fin d → G) × M) ℂ)}
  {τ : ∀ v, AM v} {Q : ∀ e, G → AL e}
  {elec : ∀ e, AL e} {helec : ∀ e, elec e ∈ (S.link e).invariants} {mass : ∀ v, AM v}
  {hmass : ∀ v, mass v ∈ (S.matter v).invariants} {t : (Fin d → ZMod L) × Fin d → ℂ}

/-- The dressing on the hypercubic torus, for any system of fermions. -/
theorem IsFermionSystem.exists_dressing_hypercubic (hS : IsFermionSystem S τ Q)
    (hel : ∀ e, IsSelfAdjoint (S.linkEmb e (elec e)))
    (hma : ∀ v, IsSelfAdjoint (S.matterEmb v (mass v))) (hτm : ∀ v, Commute (τ v) (mass v))
    (lamB : ℂ) {ε ν t₀ : ℝ≥0} (hε : ∀ e, ‖S.linkEmb e (elec e)‖ ≤ ε)
    (hν : ∀ v, ‖S.matterEmb v (mass v)‖ ≤ ν) (ht : ∀ e, ‖t e‖ ≤ t₀) {N : ∀ v, AM v}
    (hNτ : ∀ v, Commute (τ v) (N v)) (hNinv : ∀ v, N v ∈ (S.matter v).invariants)
    (hτinv : ∀ v, τ v ∈ (S.matter v).invariants)
    (hNs : IsSelfAdjoint (∑ v, S.matterEmb v (N v)))
    (hper : exp ((2 * Real.pi) • (Complex.I • ∑ v, S.matterEmb v (N v))) = 1) {κ₀ κ' μ lam J : ℝ}
    (hμ0 : 0 < μ) (hμ : μ < κ') (hκ : κ' < κ₀)
    (hJ : J = couplingStrength (2 * d) (4 * (d * d - d)) 4 0 0 (Fintype.card n) ε ν ‖lamB‖₊ t₀ 0 κ₀)
    (hJ0 : 0 < J) (hlam : energyScale J κ₀ κ' ≤ lam) :
    ∃ Y ∈ unitary (Matrix (((Fin d → ZMod L) × Fin d → G) × M)
        (((Fin d → ZMod L) × Fin d → G) × M) ℂ),
      (∀ g, Commute (S.gauge g).val Y) ∧
      (∀ (Z : Finset (Fin d → ZMod L)), ∀ X ∈ hS.net.region Z,
        ‖Y * X * star Y - X‖ ≤ 4 * Real.pi * J / lam * #Z * ‖X‖) ∧
      ∀ R : Matrix (((Fin d → ZMod L) × Fin d → G) × M) (((Fin d → ZMod L) × Fin d → G) × M) ℂ,
        IsStarProjection R → (∀ X, Commute (∑ v, S.matterEmb v (N v)) X → Commute R X) →
        ∀ v, S.matterEmb v (N v) * R = 0 → ∀ x : ℝ,
          ‖R * (Y * flow (lam • ∑ v, S.matterEmb v (N v) + KogutSusskind.fermionicHamiltonian τ
              (KogutSusskind.linkHopping S elec helec mass hmass hypercubicOrientedPlaquette
                (hypercubicCoupling lamB) t fun e ↦ star (t e))) x
              (S.matterEmb v (N v)) * star Y) * R‖ ≤
            ‖S.matterEmb v (N v)‖ * (4 * Real.pi * J / lam + 8 * J * |x| *
              Real.exp (-(Real.log 2 * (lam / energyScale J κ₀ κ'))) *
                hypercubicCone d μ (lrVelocity (3 * J) κ' μ * |x|)) := by
  have hball : ∀ v, HasBallGrowth (hypercubicNeighbours L d) {v} (2 ^ d) d := fun v ↦
    hasBallGrowth_of_graphBall fun y _ r ↦ by
      have h1 : (#(graphBall (hypercubicNeighbours L d) y r) : ℝ) ≤ (2 * r + 1) ^ d := by
        exact_mod_cast card_graphBall_hypercubicNeighbours_le y r
      refine h1.trans ?_
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by linarith) d
  obtain ⟨Y, hY, hYg, hYX, hYP⟩ := hS.exists_dressing (helec := helec) (hmass := hmass) hel hma hτm
    (isOrientationReversal_hypercubic (L := L) (d := d) G lamB)
    (fun q ↦ vertices_hypercubicPlaquette_swap q.1 q.2.val.1 q.2.val.2) hypercubic_src_ne_dst
    (fun x ↦ card_filter_mem_linkEnds_hypercubic x)
    (fun x ↦ card_filter_mem_vertices_hypercubicPlaquette x)
    (fun q ↦ card_vertices_hypercubicPlaquette_le q.1 q.2.val.1 q.2.val.2) hε hν
    (norm_hypercubicCoupling lamB) ht (Γ := hypercubicNeighbours L d)
    (fun e ↦ hypercubicNeighbours_adj_single e.1 e.2)
    (fun q ↦ isConnectedIn_hypercubicPlaquette q.1 q.2.val.1 q.2.val.2) hNτ hNinv hτinv hNs hper
    hμ0 hμ hκ hJ hJ0 hlam
  exact ⟨Y, hY, hYg, hYX, fun R hR hRN v hvR x ↦ hYP R hR hRN v (hball v) hvR x⟩

end Hypercubic

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {n : Type*} [Fintype n] [LinearOrder n]
  {L d : ℕ} [NeZero L] {D : G →* Matrix n n ℂ} (χ : (Fin d → ZMod L) → G →* ℂˣ) (hL : 2 ∣ L)

/-- **The number of quarks at a vertex** in a configuration of its fermions: the number of the
fermions on the even sublattice and the number of the holes on the odd one. -/
def quarkCount (v : Fin d → ZMod L) (s : Finset n) : ℤ :=
  if hypercubicParity hL v = 0 then s.card else Fintype.card n - s.card

omit [LinearOrder n] [NeZero L] in
theorem quarkCount_nonneg (v : Fin d → ZMod L) (s : Finset n) : 0 ≤ quarkCount hL v s := by
  rw [quarkCount]
  split_ifs
  · positivity
  · exact sub_nonneg.mpr (by exact_mod_cast card_le_univ s)

omit [LinearOrder n] [NeZero L] in
theorem quarkCount_le (v : Fin d → ZMod L) (s : Finset n) :
    quarkCount hL v s ≤ Fintype.card n := by
  rw [quarkCount]
  split_ifs
  · exact_mod_cast card_le_univ s
  · exact sub_le_self _ (by positivity)

/-- **The operator of the number of quarks at a vertex.** -/
def quarkNumber (G : Type*) [Fintype G] [DecidableEq G] (v : Fin d → ZMod L) :
    Matrix (((Fin d → ZMod L) × Fin d → G) × ((Fin d → ZMod L) → Finset n))
      (((Fin d → ZMod L) × Fin d → G) × ((Fin d → ZMod L) → Finset n)) ℂ :=
  Matrix.diagonal fun x ↦ (quarkCount hL v (x.2 v) : ℂ)

variable [LinearOrder (Fin d → ZMod L)]

variable (D) in
/-- The gauge system of the model. -/
abbrev colourSystem := GroupElement.matrixSystem (hypercubicTorus L d) fun v ↦ basisMatter D (χ v)

theorem matterEmb_quarkCount (v : Fin d → ZMod L) :
    (colourSystem D χ).matterEmb v (diagEnd fun s ↦ (quarkCount hL v s : ℂ)) =
      quarkNumber hL G v := by
  rw [GroupElement.matrixSystem_matterEmb_diagEnd]; rfl

theorem sum_quarkNumber : ∑ v : Fin d → ZMod L, quarkNumber (n := n) hL G v =
    intDiagonal fun x ↦ ∑ v : Fin d → ZMod L, quarkCount hL v (x.2 v) := by
  ext x y
  rw [Matrix.sum_apply, intDiagonal, diagonal_apply]
  split_ifs with h
  · subst h
    simp [quarkNumber]
  · simp [quarkNumber, diagonal_apply_ne _ h]

omit [LinearOrder (Fin d → ZMod L)] in
theorem quarkCount_mem_invariants (v : Fin d → ZMod L) :
    (diagEnd fun s : Finset n ↦ (quarkCount hL v s : ℂ)) ∈ (basisMatter D (χ v)).invariants := by
  have h1 : numberOp n ∈ (basisMatter D (χ v)).invariants := number_mem_basisMatter_invariants D _
  by_cases hv : hypercubicParity hL v = 0
  · have h2 : (diagEnd fun s : Finset n ↦ (quarkCount hL v s : ℂ)) = numberOp n := by
      simp only [quarkCount, hv, ite_true, Int.cast_natCast]
    rwa [h2]
  · have h2 : (diagEnd fun s : Finset n ↦ (quarkCount hL v s : ℂ)) =
        (Fintype.card n : ℂ) • 1 - numberOp n := by
      refine Finsupp.lhom_ext fun s c ↦ ?_
      simp only [quarkCount, hv, ite_false, LinearMap.sub_apply, LinearMap.smul_apply,
        Module.End.one_apply, diagEnd_single]
      ext s'
      simp only [Finsupp.sub_apply, Finsupp.smul_apply, Finsupp.single_apply]
      split_ifs <;> push_cast <;> simp <;> ring
    rw [h2]
    exact Subalgebra.sub_mem _ (Subalgebra.smul_mem _ (one_mem _) _) h1

theorem norm_quarkNumber_le (v : Fin d → ZMod L) :
    ‖quarkNumber (n := n) hL G v‖ ≤ Fintype.card n := by
  rw [quarkNumber, l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)).mpr fun x ↦ ?_
  have h1 := quarkCount_nonneg hL v (x.2 v)
  have h2 := quarkCount_le hL v (x.2 v)
  rw [Complex.norm_intCast, abs_of_nonneg (by exact_mod_cast h1)]
  exact_mod_cast h2

variable {elec : Module.End ℂ (G →₀ ℂ)} (helec : elec ∈ (GroupElement.gaugeLink D).invariants)
  (lamE lamB lamGM : ℂ)

/-- **The mass term counts the quarks**, up to a constant. -/
theorem fermionicHamiltonian_mass (M : ℝ) : ∃ c : ℂ,
    KogutSusskind.fermionicHamiltonian (fun _ ↦ parityOp n)
        (colourHypercubicModel D χ hL helec lamE lamB lamGM M) =
      M • ∑ v, quarkNumber hL G v + KogutSusskind.fermionicHamiltonian (fun _ ↦ parityOp n)
        (colourHypercubicModel D χ hL helec lamE lamB lamGM 0) + c • 1 := by
  classical
  let e : (Fin d → ZMod L) → ℂ := fun v ↦
    if hypercubicParity hL v = 0 then 0 else -(M * Fintype.card n)
  refine ⟨∑ v, e v, ?_⟩
  have h1 : ∀ v, (colourSystem D χ).matterEmb v
      (((M : ℂ) * staggeredSign (hypercubicParity hL) v) • numberOp n) =
        M • quarkNumber hL G v + e v • 1 := fun v ↦ by
    rw [map_smul, GroupElement.matrixSystem_matterEmb_diagEnd]
    ext x y
    rw [Matrix.smul_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, quarkNumber,
      diagonal_apply, diagonal_apply, Matrix.one_apply]
    split_ifs with hxy
    · simp only [staggeredSign, quarkCount, e, smul_eq_mul, Complex.real_smul]
      split_ifs <;> push_cast <;> ring
    · simp
  have h2 : ∀ v, (colourSystem D χ).matterEmb v
      (((0 : ℂ) * staggeredSign (hypercubicParity hL) v) • numberOp n) = 0 := fun v ↦ by
    rw [zero_mul, zero_smul, map_zero]
  rw [KogutSusskind.fermionicHamiltonian_eq, KogutSusskind.fermionicHamiltonian_eq]
  have h3 : ∑ v, (colourSystem D χ).matterEmb v
      ((colourHypercubicModel D χ hL helec lamE lamB lamGM M).mass v) =
        M • ∑ v, quarkNumber hL G v + (∑ v, e v) • 1 := by
    refine (sum_congr rfl fun v _ ↦ h1 v).trans ?_
    rw [sum_add_distrib, smul_sum, sum_smul]
  have h4 : ∑ v, (colourSystem D χ).matterEmb v
      ((colourHypercubicModel D χ hL helec lamE lamB lamGM 0).mass v) = 0 :=
    sum_eq_zero fun v _ ↦ h2 v
  rw [h3, h4, zero_add]
  change _ + (_ + _) = _ + (_ + _) + _
  simp only [colourHypercubicModel, KogutSusskind.linkHopping]
  abel

variable [Fact (1 < L)] [Invertible (Fintype.card G : ℂ)]

private theorem sum_matterEmb_quarkCount : ∑ v, (colourSystem (L := L) (d := d) D χ).matterEmb v
    (diagEnd fun s ↦ (quarkCount hL v s : ℂ)) =
      intDiagonal fun x ↦ ∑ v, quarkCount hL v (x.2 v) :=
  (sum_congr rfl fun v _ ↦ matterEmb_quarkCount χ hL v).trans (sum_quarkNumber hL)

private theorem isSelfAdjoint_sum_matterEmb : IsSelfAdjoint
    (∑ v, (colourSystem (L := L) (d := d) D χ).matterEmb v
      (diagEnd fun s ↦ (quarkCount hL v s : ℂ))) := by
  rw [sum_matterEmb_quarkCount]; exact isSelfAdjoint_intDiagonal _

private theorem exp_sum_matterEmb : exp ((2 * Real.pi) • (Complex.I •
    ∑ v, (colourSystem (L := L) (d := d) D χ).matterEmb v
      (diagEnd fun s ↦ (quarkCount hL v s : ℂ)))) = 1 := by
  rw [sum_matterEmb_quarkCount]; exact exp_intDiagonal _

private theorem matterEmb_zero_mass (v : Fin d → ZMod L) :
    (colourSystem (L := L) (d := d) D χ).matterEmb v
      (((0 : ℂ) * staggeredSign (hypercubicParity hL) v) • numberOp n) = 0 := by
  rw [zero_mul, zero_smul, map_zero]

private theorem isSelfAdjoint_zero_mass (v : Fin d → ZMod L) : IsSelfAdjoint
    ((colourSystem (L := L) (d := d) D χ).matterEmb v
      (((0 : ℂ) * staggeredSign (hypercubicParity hL) v) • numberOp n)) := by
  rw [matterEmb_zero_mass]; exact .zero _

private theorem norm_zero_mass_le (v : Fin d → ZMod L) :
    ‖(colourSystem (L := L) (d := d) D χ).matterEmb v
      (((0 : ℂ) * staggeredSign (hypercubicParity hL) v) • numberOp n)‖ ≤ ((0 : ℝ≥0) : ℝ) := by
  rw [matterEmb_zero_mass, norm_zero]; exact le_rfl

omit [LinearOrder (Fin d → ZMod L)] in
private theorem commute_parity_quarkCount (v : Fin d → ZMod L) :
    Commute (parityOp n) (diagEnd fun s : Finset n ↦ (quarkCount hL v s : ℂ)) := by
  change diagEnd _ * diagEnd _ = diagEnd _ * diagEnd _
  rw [diagEnd_mul, diagEnd_mul, mul_comm]

omit [LinearOrder (Fin d → ZMod L)] in
private theorem commute_parity_mass (v : Fin d → ZMod L) : Commute (parityOp n)
    (((0 : ℂ) * staggeredSign (hypercubicParity hL) v) • numberOp n) :=
  (commute_number_parity (n := n)).symm.smul_right _

private theorem isSelfAdjoint_electric (hlamE : star lamE = lamE)
    (helecH : ∀ g g' : G, elec (Finsupp.single g' 1) g = star (elec (Finsupp.single g 1) g'))
    (e : (Fin d → ZMod L) × Fin d) :
    IsSelfAdjoint ((colourSystem (L := L) (d := d) D χ).linkEmb e (lamE • elec)) := by
  rw [IsSelfAdjoint, map_smul, star_smul, hlamE]
  exact congrArg _ (GroupElement.conjTranspose_matrixSystem_linkEmb _ _ e helecH)

/-- The dressing in terms of the operators of the matter. -/
private theorem exists_dressing_aux' (hD : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ)
    (hlamE : star lamE = lamE)
    (helecH : ∀ g g' : G, elec (Finsupp.single g' 1) g = star (elec (Finsupp.single g 1) g'))
    {ε : ℝ≥0} (hε : ∀ e, ‖(colourSystem (L := L) (d := d) D χ).linkEmb e (lamE • elec)‖ ≤ ε)
    {κ₀ κ' μ M J : ℝ} (hμ0 : 0 < μ) (hμ : μ < κ') (hκ : κ' < κ₀)
    (hJ : J = couplingStrength (2 * d) (4 * (d * d - d)) 4 0 0 (Fintype.card n) ε 0 ‖lamB‖₊
      ‖lamGM‖₊ 0 κ₀) (hJ0 : 0 < J) (hM : energyScale J κ₀ κ' ≤ M) :
    ∃ Y ∈ unitary (Matrix (((Fin d → ZMod L) × Fin d → G) × ((Fin d → ZMod L) → Finset n))
        (((Fin d → ZMod L) × Fin d → G) × ((Fin d → ZMod L) → Finset n)) ℂ),
      (∀ g, Commute ((colourSystem D χ).gauge g).val Y) ∧
      (∀ (S : Finset (Fin d → ZMod L)), ∀ X ∈
        (isFermionSystem_basisMatter (hypercubicTorus L d) hD χ).net.region S,
          ‖Y * X * star Y - X‖ ≤ 4 * Real.pi * J / M * #S * ‖X‖) ∧
      ∀ R, IsStarProjection R → (∀ X, Commute
        (∑ v, ((colourSystem (L := L) (d := d) D χ).matterEmb v
        (diagEnd fun s ↦ (quarkCount hL v s : ℂ)))) X → Commute R X) →
        ∀ v, ((colourSystem (L := L) (d := d) D χ).matterEmb v
        (diagEnd fun s ↦ (quarkCount hL v s : ℂ))) * R = 0 → ∀ t : ℝ,
          ‖R * (Y * flow (M • ∑ v, ((colourSystem (L := L) (d := d) D χ).matterEmb v
        (diagEnd fun s ↦ (quarkCount hL v s : ℂ))) +
            KogutSusskind.fermionicHamiltonian (fun _ ↦ parityOp n)
              (colourHypercubicModel D χ hL helec lamE lamB lamGM 0)) t
                ((colourSystem (L := L) (d := d) D χ).matterEmb v
        (diagEnd fun s ↦ (quarkCount hL v s : ℂ))) *
                star Y) * R‖ ≤
          ‖((colourSystem (L := L) (d := d) D χ).matterEmb v
        (diagEnd fun s ↦ (quarkCount hL v s : ℂ)))‖ * (4 * Real.pi * J / M + 8 * J * |t| *
            Real.exp (-(Real.log 2 * (M / energyScale J κ₀ κ'))) *
              hypercubicCone d μ (lrVelocity (3 * J) κ' μ * |t|)) :=
  IsFermionSystem.exists_dressing_hypercubic (S := colourSystem (L := L) (d := d) D χ)
    (τ := fun _ ↦ parityOp n) (Q := linkProj) (M := (Fin d → ZMod L) → Finset n)
    (elec := fun _ ↦ lamE • elec)
    (mass := fun v ↦ ((0 : ℂ) * staggeredSign (hypercubicParity hL) v) • numberOp n)
    (t := fun _ ↦ lamGM) (ν := 0)
    (N := fun v ↦ diagEnd fun s ↦ (quarkCount hL v s : ℂ))
    (helec := fun _ ↦ Subalgebra.smul_mem _ helec lamE)
    (hmass := fun v ↦ Subalgebra.smul_mem _ (number_mem_basisMatter_invariants D _)
      ((0 : ℂ) * staggeredSign (hypercubicParity hL) v))
    (isFermionSystem_basisMatter (hypercubicTorus L d) hD χ)
    (isSelfAdjoint_electric χ lamE hlamE helecH)
    (isSelfAdjoint_zero_mass χ hL)
    (commute_parity_mass (n := n) hL) lamB hε
    (norm_zero_mass_le χ hL)
    (t₀ := ‖lamGM‖₊) (fun _ ↦ le_refl ‖lamGM‖) (commute_parity_quarkCount (n := n) hL)
    (quarkCount_mem_invariants χ hL) (fun v ↦ parity_mem_basisMatter_invariants D _)
    (isSelfAdjoint_sum_matterEmb χ hL) (exp_sum_matterEmb χ hL) hμ0 hμ hκ hJ hJ0 hM

/-- The bound of `exists_dressing_quarkNumber` as a bound of a compressed operator. -/
private theorem exists_dressing_aux (hD : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ)
    (hlamE : star lamE = lamE)
    (helecH : ∀ g g' : G, elec (Finsupp.single g' 1) g = star (elec (Finsupp.single g 1) g'))
    {ε : ℝ≥0} (hε : ∀ e, ‖(colourSystem (L := L) (d := d) D χ).linkEmb e (lamE • elec)‖ ≤ ε)
    {κ₀ κ' μ M J : ℝ} (hμ0 : 0 < μ) (hμ : μ < κ') (hκ : κ' < κ₀)
    (hJ : J = couplingStrength (2 * d) (4 * (d * d - d)) 4 0 0 (Fintype.card n) ε 0 ‖lamB‖₊
      ‖lamGM‖₊ 0 κ₀) (hJ0 : 0 < J) (hM : energyScale J κ₀ κ' ≤ M) :
    ∃ Y ∈ unitary (Matrix (((Fin d → ZMod L) × Fin d → G) × ((Fin d → ZMod L) → Finset n))
        (((Fin d → ZMod L) × Fin d → G) × ((Fin d → ZMod L) → Finset n)) ℂ),
      (∀ g, Commute ((colourSystem D χ).gauge g).val Y) ∧
      (∀ (S : Finset (Fin d → ZMod L)), ∀ X ∈
        (isFermionSystem_basisMatter (hypercubicTorus L d) hD χ).net.region S,
          ‖Y * X * star Y - X‖ ≤ 4 * Real.pi * J / M * #S * ‖X‖) ∧
      ∀ R, IsStarProjection R → (∀ X, Commute (∑ v, quarkNumber hL G v) X → Commute R X) →
        ∀ v, quarkNumber (n := n) hL G v * R = 0 → ∀ t : ℝ,
          ‖R * (Y * flow (M • ∑ v, quarkNumber hL G v +
            KogutSusskind.fermionicHamiltonian (fun _ ↦ parityOp n)
              (colourHypercubicModel D χ hL helec lamE lamB lamGM 0)) t (quarkNumber hL G v) *
                star Y) * R‖ ≤
          ‖quarkNumber (n := n) hL G v‖ * (4 * Real.pi * J / M + 8 * J * |t| *
            Real.exp (-(Real.log 2 * (M / energyScale J κ₀ κ'))) *
              hypercubicCone d μ (lrVelocity (3 * J) κ' μ * |t|)) := by
  have h1 := exists_dressing_aux' χ hL helec lamE lamB lamGM hD hlamE helecH hε hμ0 hμ hκ hJ hJ0 hM
  simp only [matterEmb_quarkCount χ hL] at h1
  exact h1

/-- **The creation of quarks is exponentially slow.** Let `G` be a finite group with a unitary
representation of dimension `d_U` on the colours, let `λ_E` be real and `Π` Hermitian with
`‖λ_E Π‖ ≤ ε`, and let `H` be the Hamiltonian with the staggered mass `M`. Let
`J = 2 d e^{2 κ₀} (ε + 2 |λ_GM| d_U) + 4 d (d - 1) e^{4 κ₀} |λ_B| d_U` be the strength of the terms
without the mass at a vertex, `0 < μ < κ' < κ₀` and `M ≥ λ₁ = 60 π e^{-κ'} J / (κ₀ - κ')`. There is
a unitary `Y` that commutes with all gauge transformations, with the following properties.

* `‖Y X Y* - X‖ ≤ (4 π J / M) |S| ‖X‖` for all local operators `X` on a set `S` of vertices.
* Let `ψ` be a unit vector without quarks: `ψ(x) = 0` for the configurations `x` with a quark at
  some vertex. Then in the state `Φ = Y* ψ` the mean number of quarks at every vertex `v` at every
  time `t` is at most

  `d_U (4 π J / M + 8 J |t| e^{-(ln 2) M / λ₁} C(v₀ |t|))`,

  where `C` is a polynomial of the degree `d` and `v₀` the Lieb–Robinson velocity for the strength
  `3 J`.

No bound contains `L` or the state `ψ`, for example the length of a string of flux in it. -/
theorem exists_dressing_quarkNumber (hD : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ)
    (hlamE : star lamE = lamE)
    (helecH : ∀ g g' : G, elec (Finsupp.single g' 1) g = star (elec (Finsupp.single g 1) g'))
    {ε : ℝ≥0} (hε : ∀ e, ‖(colourSystem (L := L) (d := d) D χ).linkEmb e (lamE • elec)‖ ≤ ε)
    {κ₀ κ' μ M J : ℝ} (hμ0 : 0 < μ) (hμ : μ < κ') (hκ : κ' < κ₀)
    (hJ : J = couplingStrength (2 * d) (4 * (d * d - d)) 4 0 0 (Fintype.card n) ε 0 ‖lamB‖₊
      ‖lamGM‖₊ 0 κ₀) (hJ0 : 0 < J) (hM : energyScale J κ₀ κ' ≤ M) :
    ∃ Y ∈ unitary (Matrix (((Fin d → ZMod L) × Fin d → G) × ((Fin d → ZMod L) → Finset n))
        (((Fin d → ZMod L) × Fin d → G) × ((Fin d → ZMod L) → Finset n)) ℂ),
      (∀ g, Commute ((colourSystem D χ).gauge g).val Y) ∧
      (∀ (S : Finset (Fin d → ZMod L)), ∀ X ∈
        (isFermionSystem_basisMatter (hypercubicTorus L d) hD χ).net.region S,
          ‖Y * X * star Y - X‖ ≤ 4 * Real.pi * J / M * #S * ‖X‖) ∧
      ∀ ψ : ((Fin d → ZMod L) × Fin d → G) × ((Fin d → ZMod L) → Finset n) → ℂ,
        ‖toLp 2 ψ‖ = 1 → (∀ x, (∃ v, quarkCount hL v (x.2 v) ≠ 0) → ψ x = 0) →
        ∀ (v : Fin d → ZMod L) (t : ℝ),
          (star (star Y *ᵥ ψ) ⬝ᵥ flow (KogutSusskind.fermionicHamiltonian (fun _ ↦ parityOp n)
            (colourHypercubicModel D χ hL helec lamE lamB lamGM M)) t (quarkNumber hL G v) *ᵥ
              (star Y *ᵥ ψ)).re ≤
          Fintype.card n * (4 * Real.pi * J / M + 8 * J * |t| *
            Real.exp (-(Real.log 2 * (M / energyScale J κ₀ κ'))) *
              hypercubicCone d μ (lrVelocity (3 * J) κ' μ * |t|)) := by
  obtain ⟨Y, hY, hYg, hYX, hYP⟩ := exists_dressing_aux χ hL helec lamE lamB lamGM hD hlamE helecH hε
    hμ0 hμ hκ hJ hJ0 hM
  refine ⟨Y, hY, hYg, hYX, fun ψ hψ hψ0 v t ↦ ?_⟩
  set f : ((Fin d → ZMod L) × Fin d → G) × ((Fin d → ZMod L) → Finset n) → ℤ := fun x ↦
    ∑ v, quarkCount hL v (x.2 v) with hf
  have hf0 : ∀ x, f x = 0 → ∀ v, quarkCount hL v (x.2 v) = 0 := fun x hx v ↦
    (sum_eq_zero_iff_of_nonneg fun v _ ↦ quarkCount_nonneg hL v (x.2 v)).mp hx v (mem_univ v)
  have hRψ : zeroProj f *ᵥ ψ = ψ := by
    funext x
    rw [zeroProj, mulVec_diagonal]
    split_ifs with hx
    · rw [one_mul]
    · rw [zero_mul, hψ0 x (by
        by_contra! h0
        exact hx (sum_eq_zero fun v _ ↦ h0 v))]
  have hvR : quarkNumber (n := n) hL G v * zeroProj f = 0 := by
    rw [quarkNumber, zeroProj, diagonal_mul_diagonal, ← diagonal_zero]
    congr 1
    funext x
    split_ifs with hx
    · rw [hf0 x hx v, Int.cast_zero, zero_mul]
    · rw [mul_zero]
  have h1 := hYP (zeroProj f) (isStarProjection_zeroProj f)
    (fun X hX ↦ commute_zeroProj f (by rwa [sum_quarkNumber] at hX)) v hvR t
  obtain ⟨c, hc⟩ := fermionicHamiltonian_mass χ hL helec lamE lamB lamGM M
  rw [hc, flow_generator_add _ ((Commute.one_right _).smul_right c)
    ((Commute.one_right _).smul_right c)]
  refine re_dotProduct_le (isStarProjection_zeroProj f) hRψ hψ (h1.trans ?_)
  refine mul_le_mul_of_nonneg_right (norm_quarkNumber_le hL v) ?_
  have h2 : 0 < M := lt_of_lt_of_le (by
    have := sub_pos.mpr hκ
    have := Real.pi_pos
    rw [energyScale]
    positivity) hM
  have h3 : 0 ≤ hypercubicCone d μ (lrVelocity (3 * J) κ' μ * |t|) := by
    have h4 : 0 ≤ lrVelocity (3 * J) κ' μ := lrVelocity_nonneg (by positivity) hμ0 hμ
    have h5 : 0 < 1 - Real.exp (-μ) := sub_pos.mpr (by
      rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith))
    rw [hypercubicCone, coneVolume]
    positivity
  have := Real.pi_pos
  positivity

end FiniteGroupFermion

end LGT
