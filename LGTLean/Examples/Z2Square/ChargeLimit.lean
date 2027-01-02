/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.Z2Square.ChargeStates

/-!
# The limit states with static charges

Consider `H = κ Σ_e (1 - X_e) - 2|β| Σ_p W_p - J Σ_v A_v` on the `L × L` torus, below the critical
point of the `ℤ₂` gauge theory. The operators `A_v`, the products of the `X_e` at a vertex,
commute with `H`, and static charges are values `A_v = s_v = ±1`. For every distribution `s₀` of
static charges on the plane, also with infinitely many charges, there is one state `ω_{s₀}` of the
quasi-local operators such that *every* sequence of lowest states on larger and larger tori, with
charges that converge to `s₀` at every vertex, converges to `ω_{s₀}`. If `s₀` and `s₀'` agree in
the box `|x_μ| ≤ m`, the values of the products of `Z_e` and `X_e` with links in the box
`|x_μ| ≤ r`, `r < m`, differ by at most `C (2 r + 3)⁴ e^{-c (m - r - 1)}`
(`LGT.Z2.exists_chargeStates`).

*Proof.* One sequence has a convergent subsequence (`ManyBody.exists_subseq_limitState`); all
others have the same limit by `LGT.Z2.exists_inner_sub_le`.

## Main definitions

* `LGT.Z2.linkProduct` — the product of operators `Z_e` and `X_e` as a quasi-local operator.
* `LGT.Z2.boxError` — the error `C (2 r + 3)⁴ e^{-c (m - r - 1)}`.

## Main results

* `LGT.Z2.exists_lowestState_box`, `LGT.Z2.exists_chargeStates`.
-/

open Filter Finset ManyBody Topology

open scoped ComplexOrder InnerProductSpace

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.Z2

open GroupElement Ising

local notation "ℤ₂" => Multiplicative (ZMod 2)
local notation "𝔼" => (ℤ × ℤ) × Bool

/-- The product `Π_{e ∈ G} Z_e Π_{e ∈ F} X_e` as a quasi-local operator. -/
def linkProduct (G F : Finset 𝔼) : quasiLocalStarAlgebra 𝔼 ℤˣ :=
  ⟨signFlip G F, LocalNet.region_le_quasiLocal _ _ (signFlip_mem_region _ _)⟩

section Torus

variable {L : ℕ} [NeZero L]

local notation "𝓗" => StateSpace (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool)

/-- A lowest state with given static charges is one for every value of the coupling `J` of the
`A_v`. -/
theorem IsLowestChargeState.of_coupling {κ b J : ℝ} {s : ZMod L × ZMod L → ℤˣ} {ψ : 𝓗}
    (h : IsLowestChargeState L κ b J s ψ) (J' : ℝ) : IsLowestChargeState L κ b J' s ψ := by
  obtain ⟨E, hE, hψ⟩ := h.energy
  have h1 : ∀ J : ℝ, twoFieldHamiltonian L κ b J (0 : ℝ) ψ =
      (couplings (L := L) κ b).interaction.hamiltonian ψ -
        ((J * ∑ v, ((s v : ℤ) : ℝ) : ℝ) : ℂ) • ψ := fun J ↦ by
    have h2 := toricCodeFieldHamiltonian_of_mem κ b J h.mem
    rw [twoFieldHamiltonian, Complex.ofReal_zero, zero_smul, LinearMap.sub_apply,
      LinearMap.zero_apply, sub_zero, h2]
    push_cast
    rfl
  refine ⟨h.mem, h.norm_eq, E + J * ∑ v, ((s v : ℤ) : ℝ) - J' * ∑ v, ((s v : ℤ) : ℝ), ?_, ?_⟩
  · rw [isLowestChargeEnergy_iff_zero, sub_add_cancel, ← isLowestChargeEnergy_iff_zero]
    exact hE
  · rw [h1] at hψ ⊢
    rw [sub_eq_iff_eq_add.1 hψ, ← add_smul, ← sub_smul]
    push_cast
    rfl

/-- **There are lowest states for all static charges with the product one**, if `b > 0` and the dual
Ising models have a simple largest eigenvalue, with a gap `c > 0` for all signs of the couplings. -/
theorem exists_isLowestChargeState {κ b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hgap : ∀ (J : (Fin 2 → ZMod L) × Fin 2 → ℤˣ) (i₀ : (Fin 2 → ZMod L) → ℤ₂),
      (∀ i, (isHermitian_twistedMatrix J κ b).eigenvalues i ≤
        (isHermitian_twistedMatrix J κ b).eigenvalues i₀) →
      ∀ i, i ≠ i₀ → (isHermitian_twistedMatrix J κ b).eigenvalues i ≤
        (isHermitian_twistedMatrix J κ b).eigenvalues i₀ - c)
    (J : ℝ) {s : ZMod L × ZMod L → ℤˣ} (hs : ∏ v, s v = 1) :
    ∃ ψ, IsLowestChargeState L κ b J s ψ := by
  have h0 : ∀ φ, twoFieldHamiltonian L κ b J (0 : ℝ) φ = toricCodeFieldHamiltonian L κ b J φ :=
    fun φ ↦ by
      rw [twoFieldHamiltonian, Complex.ofReal_zero, zero_smul, LinearMap.sub_apply,
        LinearMap.zero_apply, sub_zero]
  set T : Set ℝ := {E : ℝ | ∃ φ ∈ chargeSpace L s, φ ≠ 0 ∧
    twoFieldHamiltonian L κ b J (0 : ℝ) φ = (E : ℂ) • φ} with hT
  have hne : T.Nonempty := by
    obtain ⟨E, ψ, h1, h2, h3, -⟩ := chargeClass_gap hb hc hgap J hs 1
    exact ⟨E, ψ, (Submodule.mem_inf.1 h1).1, h2, by rw [h0, h3]⟩
  have hfin : T.Finite := by
    refine Set.Finite.of_finite_image (f := fun x : ℝ ↦ (x : ℂ))
      ((Module.End.finite_hasEigenvalue (twoFieldHamiltonian L κ b J (0 : ℝ))).subset ?_)
      Complex.ofReal_injective.injOn
    rintro _ ⟨E, ⟨φ, -, h1, h2⟩, rfl⟩
    exact Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.2 h2, h1⟩
  obtain ⟨E, hE, hmin⟩ := Set.exists_min_image T id hfin hne
  have hlow : IsLowestChargeEnergy L κ b J s E := ⟨hE, fun x hx ↦ hmin x hx⟩
  obtain ⟨ψ, h1, h2, h3⟩ := hlow.exists_state
  exact ⟨ψ, h1, h2, E, hlow, h3⟩

/-- Charges on a torus that agree with given charges on the plane in a large box. -/
theorem exists_torusCharges (s₀ : ℤ × ℤ → ℤˣ) {m : ℕ} (hL : 2 * m + 2 < L) :
    ∃ s : ZMod L × ZMod L → ℤˣ, ∏ v, s v = 1 ∧
      ∀ v ∈ boxVertices m, s ((v.1 : ZMod L), (v.2 : ZMod L)) = s₀ v := by
  set w : ZMod L × ZMod L := (((m + 1 : ℤ) : ZMod L), ((m + 1 : ℤ) : ZMod L)) with hw
  set f : ZMod L × ZMod L → ℤˣ := fun u ↦ s₀ (torusVertex L u) with hf
  refine ⟨Function.update f w (∏ v ∈ univ \ {w}, f v), ?_, fun v hv ↦ ?_⟩
  · rw [prod_update_of_mem (mem_univ w), Int.units_mul_self]
  · rw [mem_boxVertices] at hv
    have h1 : torusVertex L ((v.1 : ZMod L), (v.2 : ZMod L)) = v :=
      Prod.ext (centred_intCast L (by omega)) (centred_intCast L (by omega))
    have h2 : ((v.1 : ZMod L), (v.2 : ZMod L)) ≠ w := fun h ↦ by
      have h3 := congrArg (fun u ↦ (torusVertex L u).1) h
      have h4 : centred L ((m + 1 : ℤ) : ZMod L) = m + 1 := centred_intCast L (by omega)
      rw [h1] at h3
      have h5 : v.1 = (m : ℤ) + 1 := h3.trans h4
      omega
    rw [Function.update_of_ne h2, hf]
    dsimp only
    rw [h1]

end Torus

/-- The error `C (2 r + 3)⁴ e^{-κ (m - r - 1)}` for a box of size `m` and operators within the
distance `r < m` of its centre. -/
def boxError (C κ : ℝ) (m r : ℕ) : ℝ :=
  C * (2 * (r + 1 : ℕ) + 1) ^ 4 * Real.exp (-(κ * ((m - (r + 1) : ℕ) : ℝ)))

/-- For fixed `r` the error `boxError C κ m r` tends to zero as `m → ∞`. -/
theorem tendsto_boxError (C : ℝ) {κ : ℝ} (hκ : 0 < κ) (r : ℕ) :
    Tendsto (fun m ↦ boxError C κ m r) atTop (𝓝 0) := by
  have h1 : Tendsto (fun m : ℕ ↦ κ * ((m - (r + 1) : ℕ) : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp (tendsto_sub_atTop_nat (r + 1))).const_mul_atTop hκ
  have h2 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul
    (C * (2 * (r + 1 : ℕ) + 1) ^ 4)
  rw [mul_zero] at h2
  exact h2

/-- Expectation values that converge for the products of `Z_e` and `X_e` converge to those of a
given state. -/
theorem tendsto_of_linkProduct {ω : quasiLocalStarAlgebra 𝔼 ℤˣ →ₚ[ℂ] ℂ} (hω : ω 1 = 1)
    {u : ℕ → ConfigL2 𝔼 ℤˣ} (hu : ∀ n, ‖u n‖ = 1)
    (h : ∀ G F, Tendsto (fun n ↦ ⟪u n, signFlip G F (u n)⟫_ℂ) atTop (𝓝 (ω (linkProduct G F))))
    (X : quasiLocalStarAlgebra 𝔼 ℤˣ) :
    Tendsto (fun n ↦ ⟪u n, X.val (u n)⟫_ℂ) atTop (𝓝 (ω X)) := by
  have hloc : ∀ S₀, ∀ X : quasiLocalStarAlgebra 𝔼 ℤˣ, X.val ∈ (configNet 𝔼 ℤˣ).region S₀ →
      Tendsto (fun n ↦ ⟪u n, X.val (u n)⟫_ℂ) atTop (𝓝 (ω X)) := fun S₀ X hX ↦ by
    have key : ∀ T ∈ Submodule.span ℂ {T | ∃ G F, G ⊆ S₀ ∧ F ⊆ S₀ ∧ T = signFlip G F},
        ∀ Y : quasiLocalStarAlgebra 𝔼 ℤˣ, Y.val = T →
          Tendsto (fun n ↦ ⟪u n, T (u n)⟫_ℂ) atTop (𝓝 (ω Y)) := fun T hT ↦ by
      have hmem : ∀ T ∈ Submodule.span ℂ {T | ∃ G F, G ⊆ S₀ ∧ F ⊆ S₀ ∧ T = signFlip G F},
          T ∈ quasiLocalStarAlgebra 𝔼 ℤˣ := fun T hT ↦ by
        refine Submodule.span_induction (p := fun T _ ↦ T ∈ quasiLocalStarAlgebra 𝔼 ℤˣ) ?_
          (zero_mem _) (fun _ _ _ _ h h' ↦ add_mem h h') (fun a _ _ h ↦ SMulMemClass.smul_mem a h)
          hT
        rintro _ ⟨G, F, -, -, rfl⟩
        exact (linkProduct G F).property
      induction hT using Submodule.span_induction with
      | mem T hT =>
        obtain ⟨G, F, -, -, rfl⟩ := hT
        intro Y hY
        obtain rfl : Y = linkProduct G F := Subtype.ext hY
        exact h G F
      | zero =>
        intro Y hY
        obtain rfl : Y = 0 := Subtype.ext hY
        simp
      | add T T' hT hT' ih ih' =>
        intro Y hY
        obtain rfl : Y = ⟨T, hmem T hT⟩ + ⟨T', hmem T' hT'⟩ := Subtype.ext hY
        rw [map_add]
        refine ((ih ⟨T, hmem T hT⟩ rfl).add (ih' ⟨T', hmem T' hT'⟩ rfl)).congr fun n ↦ ?_
        rw [← inner_add_right]
        rfl
      | smul c T hT ih =>
        intro Y hY
        obtain rfl : Y = c • ⟨T, hmem T hT⟩ := Subtype.ext hY
        rw [map_smul]
        refine ((ih ⟨T, hmem T hT⟩ rfl).const_mul c).congr fun n ↦ ?_
        rw [← inner_smul_right]
        rfl
    exact key X.val (region_le_span_signFlip S₀ hX) X rfl
  obtain ⟨ω', hω', h2⟩ := exists_limitState hu fun S₀ X hX ↦ ⟨_, hloc S₀ X hX⟩
  have h3 : ω' X = ω X := by
    refine eq_of_forall_dist_le fun ε hε ↦ ?_
    obtain ⟨S₀, Y, hY, hXY⟩ := exists_local_near X (ε := ε / 2) (by positivity)
    have h4 : ω' Y = ω Y := tendsto_nhds_unique (h2 Y) (hloc S₀ Y hY)
    have h5 := norm_apply_le_of_map_one hω' (X - Y)
    have h6 := norm_apply_le_of_map_one hω (Y - X)
    rw [← norm_neg (Y - X), neg_sub] at h6
    rw [map_sub] at h5 h6
    have h7 := norm_add_le (ω' X - ω' Y) (ω Y - ω X)
    rw [h4, sub_add_sub_cancel] at h7
    rw [dist_eq_norm]
    rw [h4] at h5
    linarith
  rw [← h3]
  exact h2 X

/-- **Lowest states on large tori with given charges in a box.** -/
theorem exists_lowestState_box {a β : ℝ} (ha : 0 ≤ a) (hβ : β < 0) (h : HasFiniteCriterion a β) :
    ∃ L₁ : ℕ, ∀ (L : ℕ) [NeZero L], L₁ ≤ L → ∀ m : ℕ, 2 * m + 2 < L → ∀ s₀ : ℤ × ℤ → ℤˣ,
      ∃ (s : ZMod L × ZMod L → ℤˣ)
        (ψ : StateSpace (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool)),
        (∀ v ∈ boxVertices m, s ((v.1 : ZMod L), (v.2 : ZMod L)) = s₀ v) ∧
          IsLowestChargeState L a (-(2 * β)) 0 s ψ := by
  obtain ⟨c, L₁, hc, hgap⟩ := exists_uniform_signed_gap ha hβ h
  refine ⟨L₁, fun L _ hL m hm s₀ ↦ ?_⟩
  obtain ⟨s, hs, hs'⟩ := exists_torusCharges (L := L) s₀ hm
  obtain ⟨ψ, hψ⟩ := exists_isLowestChargeState (by linarith) hc (hgap L hL) 0 hs
  exact ⟨s, ψ, hs', hψ⟩

/-- **Every sequence of lowest states with static charges converges.** -/
theorem exists_chargeStates {a β : ℝ} (ha : 0 ≤ a) (hβ : β < 0) (h : HasFiniteCriterion a β) :
    ∃ (C κ : ℝ) (L₀ : ℕ) (ω : (ℤ × ℤ → ℤˣ) → quasiLocalStarAlgebra 𝔼 ℤˣ →ₚ[ℂ] ℂ), 0 < C ∧ 0 < κ ∧
      (∀ s₀, ω s₀ 1 = 1) ∧
      (∀ s₀ (L : ℕ → ℕ) [∀ n, NeZero (L n)] (J : ℕ → ℝ) (s : ∀ n, ZMod (L n) × ZMod (L n) → ℤˣ)
        (ψ : ∀ n, StateSpace (ZMod (L n) × ZMod (L n)) ((ZMod (L n) × ZMod (L n)) × Bool)),
        Tendsto L atTop atTop →
        (∀ v : ℤ × ℤ, ∀ᶠ n in atTop, s n ((v.1 : ZMod (L n)), (v.2 : ZMod (L n))) = s₀ v) →
        (∀ n, IsLowestChargeState (L n) a (-(2 * β)) (J n) (s n) (ψ n)) →
        ∀ X, Tendsto (fun n ↦ ⟪torusState (L n) (ψ n), X.val (torusState (L n) (ψ n))⟫_ℂ) atTop
          (𝓝 (ω s₀ X))) ∧
      (∀ (s₀ : ℤ × ℤ → ℤˣ) (m r : ℕ), r + 1 ≤ m → ∀ (L : ℕ) [NeZero L], L₀ ≤ L → 2 * m + 5 ≤ L →
        ∀ (s : ZMod L × ZMod L → ℤˣ) (ψ),
        (∀ v ∈ boxVertices m, s ((v.1 : ZMod L), (v.2 : ZMod L)) = s₀ v) →
        HasSignedMeans L a (-(2 * β)) s ψ → ∀ G F : Finset 𝔼,
          (∀ e ∈ G, e.1 ∈ boxVertices r) → (∀ e ∈ F, e.1 ∈ boxVertices r) →
            ‖⟪torusState L ψ, signFlip G F (torusState L ψ)⟫_ℂ - ω s₀ (linkProduct G F)‖ ≤
              boxError C κ m r) ∧
      ∀ m r : ℕ, r + 1 ≤ m → ∀ s₀ s₀' : ℤ × ℤ → ℤˣ, (∀ v ∈ boxVertices m, s₀ v = s₀' v) →
        ∀ G F : Finset 𝔼, (∀ e ∈ G, e.1 ∈ boxVertices r) → (∀ e ∈ F, e.1 ∈ boxVertices r) →
          ‖ω s₀ (linkProduct G F) - ω s₀' (linkProduct G F)‖ ≤ boxError C κ m r := by
  obtain ⟨C, κ, L₀, hC, hκ, H⟩ := exists_inner_sub_le_of_hasSignedMeans ha hβ h
  obtain ⟨L₁, hL₁⟩ := exists_lowestState_box ha hβ h
  -- one sequence for all charges
  set N : ℕ → ℕ := fun n ↦ max L₀ L₁ + 2 * n + 5 with hN
  have hNe : ∀ n, NeZero (N n) := fun n ↦ ⟨by simp only [hN]; omega⟩
  have hNtop : Tendsto N atTop atTop :=
    tendsto_atTop_mono (fun n ↦ by simp only [hN]; omega : ∀ n, n ≤ N n) tendsto_id
  have hseq : ∀ (s₀ : ℤ × ℤ → ℤˣ) (n : ℕ), ∃ (s : ZMod (N n) × ZMod (N n) → ℤˣ)
      (ψ : StateSpace (ZMod (N n) × ZMod (N n)) ((ZMod (N n) × ZMod (N n)) × Bool)),
      (∀ v ∈ boxVertices n, s ((v.1 : ZMod (N n)), (v.2 : ZMod (N n))) = s₀ v) ∧
        IsLowestChargeState (N n) a (-(2 * β)) 0 s ψ := fun s₀ n ↦
    hL₁ (N n) (by simp only [hN]; omega) n (by simp only [hN]; omega) s₀
  choose S Ψ hS hΨ using hseq
  choose φ hφ ω hω1 hω using fun s₀ ↦
    exists_subseq_limitState (ψ := fun n ↦ torusState (N n) (Ψ s₀ n)) fun n ↦ (hΨ s₀ n).norm_eq
  -- one torus against the limit
  have key : ∀ (s₀ : ℤ × ℤ → ℤˣ) (m r : ℕ), r + 1 ≤ m → ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
      2 * m + 5 ≤ L → ∀ (s : ZMod L × ZMod L → ℤˣ) (ψ),
      (∀ v ∈ boxVertices m, s ((v.1 : ZMod L), (v.2 : ZMod L)) = s₀ v) →
      HasSignedMeans L a (-(2 * β)) s ψ → ∀ G F : Finset 𝔼,
        (∀ e ∈ G, e.1 ∈ boxVertices r) → (∀ e ∈ F, e.1 ∈ boxVertices r) →
          ‖⟪torusState L ψ, signFlip G F (torusState L ψ)⟫_ℂ - ω s₀ (linkProduct G F)‖ ≤
            boxError C κ m r := by
    intro s₀ m r hrm L _ hL hmL s ψ hs hψ G F hG hF
    refine le_of_tendsto ((tendsto_const_nhds.sub (hω s₀ (linkProduct G F))).norm) ?_
    filter_upwards [eventually_ge_atTop m] with k hk
    have hk' : m ≤ φ s₀ k := hk.trans (hφ s₀).le_apply
    refine H L (N (φ s₀ k)) hL (by simp only [hN]; omega) m r hmL (by simp only [hN]; omega) hrm
      s (S s₀ _) (fun v hv ↦ ?_) ψ _ hψ ((hΨ s₀ _).hasSignedMeans (by linarith)) G F hG hF
    rw [hs v hv, hS s₀ _ v]
    rw [mem_boxVertices] at hv ⊢
    omega
  refine ⟨C, κ, L₀, ω, hC, hκ, hω1, ?_, key, ?_⟩
  · intro s₀ L _ J s ψ hL hs hψ X
    refine tendsto_of_linkProduct (hω1 s₀) (fun n ↦ (hψ n).norm_eq) (fun G F ↦ ?_) X
    set r := (G ∪ F).sup linkDistance with hr
    have hGF : ∀ e ∈ G ∪ F, e.1 ∈ boxVertices r := fun e he ↦ by
      have h1 := Finset.le_sup (f := linkDistance) he
      rw [linkDistance] at h1
      rw [mem_boxVertices]
      omega
    refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
    obtain ⟨m, hm, hm'⟩ := (((tendsto_boxError C hκ r).eventually_lt_const hε).and
      (eventually_ge_atTop (r + 1))).exists
    filter_upwards [hL.eventually_ge_atTop (max L₀ (2 * m + 5)),
      (Finset.eventually_all (boxVertices m)).2 fun v _ ↦ hs v] with n hn hn'
    rw [dist_eq_norm]
    exact (key s₀ m r hm' (L n) ((le_max_left _ _).trans hn) ((le_max_right _ _).trans hn)
      (s n) (ψ n) hn' ((hψ n).hasSignedMeans (by linarith)) G F
      (fun e he ↦ hGF e (mem_union_left _ he))
      fun e he ↦ hGF e (mem_union_right _ he)).trans_lt hm
  · intro m r hrm s₀ s₀' hs G F hG hF
    refine le_of_tendsto (((hω s₀ (linkProduct G F)).sub tendsto_const_nhds).norm) ?_
    filter_upwards [eventually_ge_atTop m] with k hk
    have hk' : m ≤ φ s₀ k := hk.trans (hφ s₀).le_apply
    refine key s₀' m r hrm (N (φ s₀ k)) (by simp only [hN]; omega) (by simp only [hN]; omega)
      (S s₀ _) _ (fun v hv ↦ ?_) ((hΨ s₀ _).hasSignedMeans (by linarith)) G F hG hF
    rw [← hs v hv, hS s₀ _ v]
    rw [mem_boxVertices] at hv ⊢
    omega

end LGT.Z2

end
