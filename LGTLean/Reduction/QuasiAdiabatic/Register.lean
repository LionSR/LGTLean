/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.QuasiAdiabatic.GroundCircuit
import LGTLean.Reduction.RegisterGap

/-!
# The strong-coupling vacuum and the ground state on a finite register

The flow and the circuit of `LGTLean/Reduction/QuasiAdiabatic/GroundCircuit.lean` for the
Hamiltonians `Σ_e φ(l_e) - c Σ_k (T_{w_k} + T_{-w_k})` on configurations `l : E → R` with values in
a finite set `R`, where `T_w` adds `w` to `l` and vanishes if this leads out of `R`. For the fluxes
on the links of a lattice and the boundaries `w_k` of the plaquettes this is abelian lattice gauge
theory.

* `LGT.FluxTail.exists_isGappedPathBetween_registerInteraction` — at strong coupling the
  Hamiltonians with `s c` in the place of `c` have a uniform gap, from the vacuum `l = 0` for
  `s = 0` to the unique ground state `Ω` for `s = 1`.
* `LGT.FluxTail.exists_flow_and_gateCircuit_registerInteraction` — so `Ω` is, up to a phase and an
  exponentially small error, the image of the product state `l = 0` under a quasi-local flow and
  under a circuit of local gates. The range and the depth of the circuit do not depend on the number
  of sites for a given accuracy per term.

Flow and gates commute with all functions of a quantity that the shifts conserve
(`LGT.FluxTail.sectorFunctions`). For the divergence of the flux these are the projections to given
static charges and the gauge transformations.

**Strong coupling is a hypothesis**: `4 (k₀ + 2) e n c < Δ`, where a shift acts on at most `k₀`
sites, a site belongs to at most `n` shifts, and `φ ≥ Δ` outside zero. The statements are the
library's own.
-/

open Finset Matrix ManyBody
open scoped NNReal ComplexConjugate Matrix.Norms.L2Operator

noncomputable section

namespace LGT

namespace FluxTail

variable {E G K : Type*} [Fintype E] [DecidableEq E] [AddCommGroup G] [DecidableEq G] [Fintype K]
  {R : Finset G}

/-! ### The energies and the shifts -/

variable (R) in
/-- The energy `φ_e(l_e)` of the site `e`. -/
def siteEnergyMatrix (φ : E → G → ℝ) (e : E) : Matrix (E → R) (E → R) ℂ :=
  diagonal fun l ↦ (φ e (l e) : ℂ)

variable (R) in
/-- **The shifts `Σ_k (a_k(l) T_{w_k} + h.c.)` on a register** as an interaction. -/
def hopInteraction {a : K → (E → G) → ℂ} {w : K → E → G} {p : K → Finset E}
    (ha : ∀ k x y, (∀ i ∈ p k, x i = y i) → a k x = a k y) (hw : ∀ k i, w k i ≠ 0 → i ∈ p k) :
    Interaction (fun _ : E ↦ R) p where
  term k := hopMatrix (a k) (w k)
  mem k := hopMatrix_mem_supportedOperators (ha k) (hw k)

omit [Fintype K] in
@[simp]
theorem hopInteraction_term {a : K → (E → G) → ℂ} {w : K → E → G} {p : K → Finset E}
    (ha : ∀ k x y, (∀ i ∈ p k, x i = y i) → a k x = a k y) (hw : ∀ k i, w k i ≠ 0 → i ∈ p k)
    (k : K) : (hopInteraction R ha hw).term k = hopMatrix (a k) (w k) :=
  rfl

theorem hopMatrix_real_smul (s : ℝ) (a : (E → G) → ℂ) (w : E → G) :
    hopMatrix (R := R) (fun x ↦ s * a x) w = (s : ℂ) • hopMatrix a w := by
  ext l l'
  rw [Matrix.smul_apply, hopMatrix_apply, hopMatrix_apply, smul_eq_mul, mul_add]
  refine congrArg₂ _ ?_ ?_
  · split_ifs <;> simp
  · split_ifs <;> simp

/-- **The path of Hamiltonians** `Σ_e φ_e(l_e) + s Σ_k (a_k(l) T_{w_k} + h.c.)`. -/
theorem pathHamiltonian_hopInteraction (φ : E → G → ℝ) {a : K → (E → G) → ℂ} {w : K → E → G}
    {p : K → Finset E} (ha : ∀ k x y, (∀ i ∈ p k, x i = y i) → a k x = a k y)
    (hw : ∀ k i, w k i ≠ 0 → i ∈ p k) (s : ℝ) :
    (Interaction.netEquiv (hopInteraction R ha hw)).pathHamiltonian (siteEnergyMatrix R φ) s =
      diagonal (fun l : E → R ↦ ((∑ e, φ e (l e) : ℝ) : ℂ)) +
        ∑ k, hopMatrix (fun x ↦ s * a k x) (w k) := by
  rw [LocalNet.Interaction.pathHamiltonian]
  refine congrArg₂ _ ?_ ?_
  · ext l l'
    rw [Matrix.sum_apply, diagonal_apply]
    by_cases h : l = l'
    · subst h
      rw [ite_eq_left rfl, Complex.ofReal_sum]
      exact sum_congr rfl fun e _ ↦ diagonal_apply_eq _ _
    · rw [ite_eq_right h]
      exact sum_eq_zero fun e _ ↦ diagonal_apply_ne _ h
  · simp only [hopMatrix_real_smul]
    exact smul_sum

/-! ### Conserved quantities -/

omit [AddCommGroup G] in
theorem commute_diagonal_siteEnergyMatrix (f : (E → R) → ℂ) (φ : E → G → ℝ) (e : E) :
    Commute (diagonal f) (siteEnergyMatrix R φ e) := by
  rw [siteEnergyMatrix, Commute, SemiconjBy, diagonal_mul_diagonal, diagonal_mul_diagonal]
  exact congrArg _ (funext fun l ↦ mul_comm _ _)

/-- **A shift commutes with the functions of the quantities that it conserves.** -/
theorem commute_diagonal_hopMatrix {𝒬 : Type*} {χ : (E → G) → 𝒬} {a : (E → G) → ℂ} {w : E → G}
    (hχ : ∀ x, a x ≠ 0 → χ (x + w) = χ x) (f : 𝒬 → ℂ) :
    Commute (diagonal fun l : E → R ↦ f (χ (lift l))) (hopMatrix a w) := by
  ext l l'
  rw [diagonal_mul, mul_diagonal, mul_comm]
  by_cases h : χ (lift l) = χ (lift l')
  · rw [h]
  · have h1 {x y : E → G} (hxy : χ x ≠ χ y) (h4 : y = x + w) : a x = 0 :=
      by_contra fun h5 ↦ hxy (h4 ▸ (hχ x h5).symm)
    have h2 : hopMatrix (R := R) a w l l' = 0 := by
      rw [hopMatrix_apply]
      split_ifs with h3 h4 h4
      · rw [h1 h h3, h1 (Ne.symm h) h4, _root_.map_zero, add_zero]
      · rw [h1 h h3, add_zero]
      · rw [h1 (Ne.symm h) h4, _root_.map_zero, add_zero]
      · exact add_zero 0
    rw [h2, zero_mul, zero_mul]

variable (R) in
/-- **The functions of a quantity `χ`** as diagonal matrices. For the divergence of the flux on the
links of a lattice they are the functions of the Gauss' law operators: the projections onto the
configurations with given charges, and the gauge transformations `e^{i Σ_v α_v (div l)_v}`. -/
def sectorFunctions {𝒬 : Type*} (χ : (E → G) → 𝒬) : Set (Matrix (E → R) (E → R) ℂ) :=
  Set.range fun f : 𝒬 → ℂ ↦ diagonal fun l ↦ f (χ (lift l))

/-! ### The vacuum -/

/-- **The vacuum** `l = 0`, a product state of the sites. -/
def vacuumState (E : Type*) [Fintype E] [DecidableEq E] (R : Finset G) [Fact ((0 : G) ∈ R)] :
    EuclideanSpace ℂ (E → R) :=
  EuclideanSpace.single 0 1

variable [Fact ((0 : G) ∈ R)]

theorem norm_vacuumState : ‖vacuumState E R‖ = 1 := by
  rw [vacuumState, PiLp.norm_single, norm_one]

/-- The vacuum is the ground state of an energy that is zero at `l = 0` and at least `Δ`
elsewhere. -/
theorem hasGapAbove_diagonal {f : (E → R) → ℝ} {Δ : ℝ} (hΔ : 0 < Δ) (h0 : f 0 = 0)
    (hf : ∀ l ≠ 0, Δ ≤ f l) : HasGapAbove (diagonal fun l ↦ (f l : ℂ)) 0 Δ where
  isSelfAdjoint := isHermitian_diagonal_iff.2 fun _ ↦ Complex.conj_ofReal _
  pos := hΔ
  mem_spectrum := by
    rw [← spectrum.algebraMap_mem_iff ℂ, spectrum_diagonal]
    exact ⟨0, congrArg Complex.ofReal h0⟩
  eq_or_le x hx := by
    rw [← spectrum.algebraMap_mem_iff ℂ, spectrum_diagonal] at hx
    obtain ⟨l, hl⟩ := hx
    have h1 : f l = x := Complex.ofReal_injective hl
    by_cases h2 : l = 0
    · exact .inl (by rw [← h1, h2, h0])
    · exact .inr (by rw [← h1, zero_add]; exact hf l h2)

theorem vacuumState_mem_groundSpace {f : (E → R) → ℝ} (h0 : f 0 = 0) :
    vacuumState E R ∈ groundSpace (diagonal fun l ↦ (f l : ℂ)) 0 := by
  rw [mem_groundSpace_iff, vacuumState]
  ext l
  rw [toLpLin_apply]
  simp only [mulVec_diagonal, PiLp.smul_apply]
  by_cases h : l = 0
  · simp [h, h0]
  · simp [h]

/-! ### The path -/

/-- **The gapped path from the vacuum to the ground state.** Let `φ_e(0) = 0` and `|a_k| ≤ c`, let
the shift `w_k` and its coefficient depend on at most `q` sites `p_k`, and let every site belong to
at most `n` of the `p_k`. Let `ω(χ)` be an energy of a conserved quantity `χ`, zero at `χ(0)`, such
that the energy without shifts is at least `Δ` for `l ≠ 0`. If

`H(s) = ω(χ(l)) + Σ_e φ_e(l_e) + s Σ_k (a_k(l) T_{w_k} + h.c.)`

has the gap `Δ` for `0 ≤ s ≤ 1`, this is a gapped path from the vacuum `l = 0` to the ground state
`Ω` of `H(1)`. -/
theorem isGappedPathBetween_hopInteraction [DecidableEq K] {φ : E → G → ℝ} {a : K → (E → G) → ℂ}
    {w : K → E → G} {p : K → Finset E} (ha : ∀ k x y, (∀ i ∈ p k, x i = y i) → a k x = a k y)
    (hw : ∀ k i, w k i ≠ 0 → i ∈ p k) {c Δ : ℝ} {n q : ℕ} (hc : 0 ≤ c) (hac : ∀ k x, ‖a k x‖ ≤ c)
    (hq : ∀ k, (p k).card ≤ q) (hn : ∀ i, (univ.filter fun k ↦ i ∈ p k).card ≤ n) {𝒬 : Type*}
    {χ : (E → G) → 𝒬} (hχ : ∀ k x, a k x ≠ 0 → χ (x + w k) = χ x) {ω : 𝒬 → ℝ} (hω : ω (χ 0) = 0)
    (hφ : ∀ e, φ e 0 = 0)
    (hvac : ∀ l : E → R, l ≠ 0 → Δ ≤ ω (χ (lift l)) + ∑ e, φ e (l e)) (hΔ : 0 < Δ)
    (hgap : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∃ E₀ : ℝ,
      IsGapped ((diagonal fun l : E → R ↦ (ω (χ (lift l)) : ℂ)) +
        (diagonal (fun l : E → R ↦ ((∑ e, φ e (l e) : ℝ) : ℂ)) +
          ∑ k, hopMatrix (fun x ↦ s * a k x) (w k))) E₀ Δ)
    {E₁ Δ₁ : ℝ} {Ω : EuclideanSpace ℂ (E → R)} (hΔ₁ : 0 < Δ₁) (hΩ : ‖Ω‖ = 1)
    (hgap₁ : IsGapped ((diagonal fun l : E → R ↦ (ω (χ (lift l)) : ℂ)) +
      (diagonal (fun l : E → R ↦ ((∑ e, φ e (l e) : ℝ) : ℂ)) + ∑ k, hopMatrix (a k) (w k))) E₁ Δ₁)
    (hspan : groundSpace ((diagonal fun l : E → R ↦ (ω (χ (lift l)) : ℂ)) +
      (diagonal (fun l : E → R ↦ ((∑ e, φ e (l e) : ℝ) : ℂ)) + ∑ k, hopMatrix (a k) (w k))) E₁ =
        Submodule.span ℂ {Ω}) :
    IsGappedPathBetween (hopInteraction R ha hw) (siteEnergyMatrix R φ)
      (diagonal fun l ↦ (ω (χ (lift l)) : ℂ)) n q (2 * c) Δ (vacuumState E R) Ω := by
  have hherm : ∀ a' : K → (E → G) → ℂ, ((diagonal fun l : E → R ↦ (ω (χ (lift l)) : ℂ)) +
      (diagonal (fun l : E → R ↦ ((∑ e, φ e (l e) : ℝ) : ℂ)) +
        ∑ k, hopMatrix (a' k) (w k))).IsHermitian := fun a' ↦
    (isHermitian_diagonal_iff.2 fun _ ↦ Complex.conj_ofReal _).add
      ((isHermitian_diagonal_iff.2 fun _ ↦ Complex.conj_ofReal _).add
        (isSelfAdjoint_sum _ fun k _ ↦ isHermitian_hopMatrix _ _))
  -- the ends of the path
  have h0 : (diagonal fun l : E → R ↦ (ω (χ (lift l)) : ℂ)) +
      (diagonal (fun l : E → R ↦ ((∑ e, φ e (l e) : ℝ) : ℂ)) +
        ∑ k, hopMatrix (fun x ↦ ((0 : ℝ) : ℂ) * a k x) (w k)) =
      diagonal fun l : E → R ↦ ((ω (χ (lift l)) + ∑ e, φ e (l e) : ℝ) : ℂ) := by
    rw [sum_eq_zero fun k _ ↦ by rw [hopMatrix_real_smul, Complex.ofReal_zero, zero_smul], add_zero,
      diagonal_add]
    exact congrArg _ (funext fun l ↦ (Complex.ofReal_add _ _).symm)
  have h1 : ∀ k, (fun x ↦ ((1 : ℝ) : ℂ) * a k x) = a k := fun k ↦ funext fun x ↦ by simp
  have h00 : ω (χ (lift (0 : E → R))) + ∑ e, φ e ((0 : E → R) e) = 0 := by
    rw [lift_zero, hω, zero_add]
    exact sum_eq_zero fun e _ ↦ hφ e
  choose! E' hE' using hgap
  have hgap' := fun s hs ↦ (hE' s hs).hasGapAbove (hherm fun k x ↦ s * a k x) hΔ
  refine {
    isUniform := {
      isSelfAdjoint_term := fun k ↦ isHermitian_hopMatrix _ _
      bound_nonneg := by positivity
      norm_term_le := fun k ↦ norm_hopMatrix_le hc (hac k) _
      finite_setOf_mem := fun _ ↦ Set.toFinite _
      ncard_le := fun i ↦ by
        rw [Set.ncard_eq_toFinset_card']
        exact (card_le_card fun k hk ↦ mem_filter.2 ⟨mem_univ k, Set.mem_toFinset.1 hk⟩).trans
          (hn i)
      card_le := hq }
    site_mem := fun e ↦ diagonal_mem_supportedOperators fun l l' h ↦ by
      rw [h e (mem_singleton_self e)]
    isHermitian_site := fun e ↦ isHermitian_diagonal_iff.2 fun _ ↦ Complex.conj_ofReal _
    commute_site := fun e ↦ commute_diagonal_siteEnergyMatrix _ φ e
    commute_term := fun k ↦ commute_diagonal_hopMatrix (hχ k) fun x ↦ (ω x : ℂ)
    gap := ⟨E', ?_, ?_, ?_⟩
    norm_zero := norm_vacuumState
    norm_one := hΩ }
  · intro s hs
    rw [pathHamiltonian_hopInteraction]
    exact hgap' s hs
  · have h2 := hgap' 0 ⟨le_rfl, zero_le_one⟩
    rw [pathHamiltonian_hopInteraction]
    rw [h0] at h2 ⊢
    rw [h2.eq (hasGapAbove_diagonal hΔ h00 hvac)]
    exact vacuumState_mem_groundSpace h00
  · have h2 := hgap' 1 ⟨zero_le_one, le_rfl⟩
    rw [pathHamiltonian_hopInteraction]
    simp only [h1] at h2 ⊢
    rw [h2.eq (hgap₁.hasGapAbove (hherm a) hΔ₁)]
    exact hspan

/-! ### Strong coupling -/

/-- **The strong-coupling vacuum and the ground state.** Under the hypotheses of the gap theorem
`LGT.FluxTail.exists_isGapped_registerInteraction` the Hamiltonians
`Σ_e φ(l_e) - s c Σ_k (T_{w_k} + T_{-w_k})`, `0 ≤ s ≤ 1`, are a path with the gap `Δ - 4 e n c` from
the vacuum `l = 0` to the unique ground state for `s = 1`. -/
theorem exists_isGappedPathBetween_registerInteraction [DecidableEq K] {φ : G → ℝ} {c Δ : ℝ}
    {w : K → E → G} {n k₀ : ℕ} (hc : 0 ≤ c) (hφ0 : φ 0 = 0) (hφ : ∀ b ≠ 0, Δ ≤ φ b) (hΔ : 0 < Δ)
    (hk₀ : 0 < k₀) (hk : ∀ k, (univ.filter fun e ↦ w k e ≠ 0).card ≤ k₀)
    (hn : ∀ e, (univ.filter fun k ↦ w k e ≠ 0).card ≤ n)
    (hsmall : 4 * (k₀ + 2) * Real.exp 1 * n * c < Δ) :
    ∃ (E₀ : ℝ) (Ω : EuclideanSpace ℂ (E → R)), ‖Ω‖ = 1 ∧
      IsGapped (registerInteraction R φ c w).hamiltonian E₀ (Δ - 4 * Real.exp 1 * n * c) ∧
      groundSpace (registerInteraction R φ c w).hamiltonian E₀ = Submodule.span ℂ {Ω} ∧
      IsGappedPathBetween (hopInteraction R (a := fun _ _ ↦ ((-c : ℝ) : ℂ)) (w := w)
        (p := fun k ↦ univ.filter fun e ↦ w k e ≠ 0) (fun _ _ _ _ ↦ rfl)
          fun _ e he ↦ mem_filter.2 ⟨mem_univ e, he⟩) (siteEnergyMatrix R fun _ ↦ φ) 0 n k₀ (2 * c)
        (Δ - 4 * Real.exp 1 * n * c) (vacuumState E R) Ω := by
  have hgap : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 < Δ - 4 * Real.exp 1 * n * c ∧
      ∃ (E₀ : ℝ) (Ω : EuclideanSpace ℂ (E → R)), ‖Ω‖ = 1 ∧
        IsGapped (registerInteraction R φ (s * c) w).hamiltonian E₀ (Δ - 4 * Real.exp 1 * n * c) ∧
          groundSpace (registerInteraction R φ (s * c) w).hamiltonian E₀ =
            Submodule.span ℂ {Ω} := fun s hs ↦ by
    have h1 : s * c ≤ c := mul_le_of_le_one_left hc hs.2
    have h2 : 0 ≤ s * c := mul_nonneg hs.1 hc
    have h3 := exists_isGapped_registerInteraction (R := R) (w := w) (φ := φ) (k₀ := k₀) hc hφ0 hφ
      hΔ
      hk₀ hk hn hsmall
    obtain ⟨-, E₀, Ω, h4, -, h5, h6⟩ := exists_isGapped_registerInteraction (R := R) (w := w)
      (φ := φ) (k₀ := k₀) h2 hφ0 hφ hΔ hk₀ hk hn (lt_of_le_of_lt (by gcongr) hsmall)
    exact ⟨h3.1, E₀, Ω, h4, h5.mono (by gcongr), h6⟩
  have hham : ∀ s : ℝ, (registerInteraction R φ (s * c) w).hamiltonian =
      (diagonal fun l : E → R ↦ (((fun _ : Unit ↦ (0 : ℝ)) ((fun _ ↦ ()) (lift l)) : ℝ) : ℂ)) +
        (diagonal (fun l : E → R ↦ ((∑ e, φ (l e) : ℝ) : ℂ)) +
          ∑ k, hopMatrix (fun _ ↦ (s : ℂ) * ((-c : ℝ) : ℂ)) (w k)) := fun s ↦ by
    have h1 : ((s : ℂ) * ((-c : ℝ) : ℂ)) = ((-(s * c) : ℝ) : ℂ) := by push_cast; ring
    change _ = diagonal (fun _ ↦ ((0 : ℝ) : ℂ)) + _
    rw [registerInteraction, hamiltonian_shiftInteraction, h1, Complex.ofReal_zero, diagonal_zero,
      zero_add]
  obtain ⟨hm, E₀, Ω, h1, h2, h3⟩ := hgap 1 ⟨zero_le_one, le_rfl⟩
  rw [one_mul] at h2 h3
  refine ⟨E₀, Ω, h1, h2, h3, ?_⟩
  have h4 := isGappedPathBetween_hopInteraction (R := R) (φ := fun _ : E ↦ φ)
    (a := fun (_ : K) _ ↦ ((-c : ℝ) : ℂ)) (w := w) (p := fun k ↦ univ.filter fun e ↦ w k e ≠ 0)
    (fun _ _ _ _ ↦ rfl) (fun _ e he ↦ mem_filter.2 ⟨mem_univ e, he⟩) hc
    (fun _ _ ↦ by rw [Complex.norm_real, norm_neg, Real.norm_of_nonneg hc]) hk
    (n := n) (fun e ↦ (card_le_card fun k hk ↦ mem_filter.2 ⟨mem_univ k,
      (mem_filter.1 (mem_filter.1 hk).2).2⟩).trans (hn e)) (χ := fun _ ↦ ()) (fun _ _ _ ↦ rfl)
    (ω := fun _ ↦ 0) rfl (fun _ ↦ hφ0) (Δ := Δ - 4 * Real.exp 1 * n * c) (fun l hl ↦ ?_) hm
    (fun s hs ↦ ?_) hm h1 (E₁ := E₀) ?_ ?_
  · rwa [Complex.ofReal_zero, diagonal_zero] at h4
  · obtain ⟨e, he⟩ := Function.ne_iff.1 hl
    have hφ' : ∀ b, 0 ≤ φ b := fun b ↦ by
      by_cases hb : b = 0
      · rw [hb, hφ0]
      · exact hΔ.le.trans (hφ b hb)
    rw [zero_add]
    refine le_trans ((sub_le_self _ (by positivity)).trans (hφ (l e) fun h ↦ he (Subtype.ext h)))
      (single_le_sum (f := fun e ↦ φ (l e)) (fun e _ ↦ hφ' _) (mem_univ e))
  · obtain ⟨-, E', -, -, h5, -⟩ := hgap s hs
    exact ⟨E', by rwa [hham s] at h5⟩
  · have := hham 1
    simp only [one_mul, Complex.ofReal_one] at this
    rwa [this] at h2
  · have := hham 1
    simp only [one_mul, Complex.ofReal_one] at this
    rwa [this] at h3

/-- The strong-coupling hypothesis makes the shifts small compared with the gap. -/
private theorem shift_le_gap {c Δ : ℝ} {n k₀ : ℕ} (hc : 0 ≤ c) (hn1 : 1 ≤ n) (hk₀ : 0 < k₀)
    (hsmall : 4 * (k₀ + 2) * Real.exp 1 * n * c < Δ) :
    2 * c ≤ Δ - 4 * Real.exp 1 * n * c ∧
      (2 * Real.exp 1 * (k₀ * n) ^ 2 * (2 * c)) ^ 2 ≤
        ((k₀ * n) ^ 2 : ℕ) * (Δ - 4 * Real.exp 1 * n * c) ^ 2 := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hk' : (1 : ℝ) ≤ k₀ := by exact_mod_cast hk₀
  have he : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have h1 : 4 * (k₀ + 1) * (Real.exp 1 * n * c) ≤ Δ - 4 * Real.exp 1 * n * c := by
    linarith [show 4 * (k₀ + 2) * Real.exp 1 * n * c =
      4 * (k₀ + 1) * (Real.exp 1 * n * c) + 4 * Real.exp 1 * n * c by ring]
  have h2 : c ≤ Real.exp 1 * n * c :=
    le_mul_of_one_le_left hc (one_le_mul_of_one_le_of_one_le he hn')
  have h3 : 0 ≤ Real.exp 1 * n * c := by positivity
  refine ⟨by nlinarith, ?_⟩
  have h4 : 2 * Real.exp 1 * (k₀ * n) ^ 2 * (2 * c) ≤
      (k₀ * n) * (Δ - 4 * Real.exp 1 * n * c) := by
    calc _ = (k₀ * n) * (4 * k₀ * (Real.exp 1 * n * c)) := by ring
      _ ≤ (k₀ * n) * (4 * (k₀ + 1) * (Real.exp 1 * n * c)) := by gcongr; linarith
      _ ≤ _ := by gcongr
  refine (pow_le_pow_left₀ (by positivity) h4 2).trans_eq ?_
  push_cast
  ring

/-- **The ground state at strong coupling from the vacuum by a symmetric quasi-local evolution, and
by a symmetric circuit.** Let `φ(0) = 0` and `φ ≥ Δ > 0` elsewhere, let every translation act on at
most `k₀` sites and every site belong to at most `n ≥ 1` of them, and let `4 (k₀ + 2) e n c < Δ`.
Then `H = Σ_e φ(l_e) - c Σ_k (T_{w_k} + T_{-w_k})` has a unique ground state `Ω`, with a gap of at
least `m = Δ - 4 e n c`. Let `|0⟩` be the vacuum `l = 0`, and let `χ` be a quantity that every
translation conserves.

* For every `σ ≥ 0` there are generators `K_k(s)`, `0 ≤ s ≤ 1`, Hermitian, of norm at most `2 σ c`,
  quasi-local around the support of `w_k`, and commuting with all functions of `χ`, such that the
  solution of `U' = i Σ_k K_k(s) U`, `U(0) = 1`, satisfies
  `‖U(1)|0⟩ - z Ω‖ ≤ (2 |K| c / m) e^{-m² σ² / 2}` with a phase `z`.
* Let at most `g(R)` balls of radius `R` around the supports meet a given one. For every `ℓ ≥ 1`
  there is a circuit `C` of unitary gates on balls of radius `ρ = flowRange (k₀ n)² g ℓ`, commuting
  with all functions of `χ`, of depth `g(ρ) + 1`, with `‖C|0⟩ - z Ω‖ ≤ 3 |K| e^{-ℓ}`.

Neither `ρ` nor the depth depends on the number of sites. -/
theorem exists_flow_and_gateCircuit_registerInteraction [DecidableEq K] {φ : G → ℝ} {c Δ : ℝ}
    {w : K → E → G} {n k₀ : ℕ} (hc : 0 ≤ c) (hφ0 : φ 0 = 0) (hφ : ∀ b ≠ 0, Δ ≤ φ b) (hΔ : 0 < Δ)
    (hk₀ : 0 < k₀) (hk : ∀ k, (univ.filter fun e ↦ w k e ≠ 0).card ≤ k₀) (hn1 : 1 ≤ n)
    (hn : ∀ e, (univ.filter fun k ↦ w k e ≠ 0).card ≤ n)
    (hsmall : 4 * (k₀ + 2) * Real.exp 1 * n * c < Δ) {H : Type*} [AddCommGroup H]
    (χ : (E → G) →+ H) (hχ : ∀ k, χ (w k) = 0) {S : K → Finset E}
    (hS : S = fun k ↦ univ.filter fun e ↦ w k e ≠ 0) {g : ℕ → ℕ}
    (hg : ∀ R k, (univ.filter fun l ↦ ¬Disjoint (LocalNet.ballRegion S (S k) R)
      (LocalNet.ballRegion S (S l) R)).card ≤ g R) :
    ∃ (E₀ : ℝ) (Ω : EuclideanSpace ℂ (E → R)), ‖Ω‖ = 1 ∧
      IsGapped (registerInteraction R φ c w).hamiltonian E₀ (Δ - 4 * Real.exp 1 * n * c) ∧
      groundSpace (registerInteraction R φ c w).hamiltonian E₀ = Submodule.span ℂ {Ω} ∧
      (∀ σ : ℝ≥0, ∃ (Γ : K → ℝ → Matrix (E → R) (E → R) ℂ) (U : ℝ → Matrix (E → R) (E → R) ℂ),
        IsGappedPathBetween.IsQuasiLocalGenerator S (sectorFunctions R χ) n k₀ (2 * c) σ Γ ∧
        IsPropagator (fun s ↦ ∑ k, Γ k s) U ∧
        (∀ s ∈ Set.Icc (0 : ℝ) 1, U s ∈ unitary (Matrix (E → R) (E → R) ℂ)) ∧
        (∀ B ∈ sectorFunctions R χ, ∀ s ∈ Set.Icc (0 : ℝ) 1, Commute B (U s)) ∧
        ∃ z : ℂ, ‖z‖ = 1 ∧ ‖toEuclideanLin (U 1) (vacuumState E R) - z • Ω‖ ≤
          Fintype.card K * (2 * c) / (Δ - 4 * Real.exp 1 * n * c) *
            Real.exp (-((Δ - 4 * Real.exp 1 * n * c) * σ) ^ 2 / 2)) ∧
      ∀ ℓ : ℕ, 1 ≤ ℓ → ∃ C : LocalNet.GateCircuit (matrixNet fun _ : E ↦ R) S
          (LocalNet.Interaction.flowRange ((k₀ * n) ^ 2) g ℓ),
        C.depth = g (LocalNet.Interaction.flowRange ((k₀ * n) ^ 2) g ℓ) + 1 ∧
        (∀ B ∈ sectorFunctions R χ, ∀ k, Commute B (C.gate k)) ∧
        ∃ z : ℂ, ‖z‖ = 1 ∧ ‖toEuclideanLin C.op (vacuumState E R) - z • Ω‖ ≤
          3 * Fintype.card K * Real.exp (-ℓ) := by
  subst hS
  obtain ⟨E₀, Ω, h1, h2, h3, h4⟩ := exists_isGappedPathBetween_registerInteraction (R := R) (φ := φ)
    (w := w) hc hφ0 hφ hΔ hk₀ hk hn hsmall
  obtain ⟨h5, h6⟩ := shift_le_gap hc hn1 hk₀ hsmall
  have h𝒢D : ∀ B ∈ sectorFunctions R χ, ∀ e, Commute B (siteEnergyMatrix R (fun _ ↦ φ) e) := by
    rintro _ ⟨f, rfl⟩ e
    exact commute_diagonal_siteEnergyMatrix _ _ e
  have h𝒢Φ : ∀ B ∈ sectorFunctions R χ, ∀ k,
      Commute B (hopMatrix (fun _ ↦ ((-c : ℝ) : ℂ)) (w k)) := by
    rintro _ ⟨f, rfl⟩ k
    exact commute_diagonal_hopMatrix (fun x _ ↦ by rw [map_add, hχ, add_zero]) f
  exact ⟨E₀, Ω, h1, h2, h3, h4.exists_flow h𝒢D h𝒢Φ, fun ℓ hℓ ↦
    h4.exists_gateCircuit h𝒢D h𝒢Φ h5 (Nat.one_le_pow _ _ (Nat.mul_pos hk₀ hn1)) h6 hg hℓ⟩

end FluxTail

end LGT
