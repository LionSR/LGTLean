/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.LightQuarks
import LGTLean.Examples.MassiveVacuum
import LGTLean.Models.YangMills.VertexRelabelling

/-!
# Staggered quarks of a mass that is not small, in the occupation numbers of the fermions

The theorems on quarks with masses of either sign label the states of a vertex with a negative mass
by the holes (`LGT.YangMills.MatterSites.holeMatter`), so that the vacuum has the label `∅` at every
vertex. The theorems on small masses use the occupied sets at all vertices and the energy
`LGT.YangMills.staggeredEnergy`. For `SU(N)` the two forms are related by the unitary operator that
exchanges the labels at the vertices with a negative mass
(`LGT.YangMills.MatterSites.vertexL2`).

* `LGT.YangMills.holeMatter_eq_relabelledMatter`: the matter of the first form is the relabelled
  matter of the second, if the determinants are `1`;
* `LGT.YangMills.IsLinkBasis.exists_areaLaw_large_mass`: **the gap and the area law on the square
  torus for the staggered masses `δ θ ≤ m ≤ m₁`**, `θ` the size of the hopping amplitudes, at
  strong coupling, `θ ≤ x₁ a`, in the second form. It is the theorem on light quarks
  (`LGTLean/Examples/LightQuarks.lean`).
-/

open ManyBody MeasureTheory LGT.FluxTail LGT.LocalCutoff LGT.TorusFolding
open Matrix (specialUnitaryGroup)
open scoped InnerProductSpace lp TensorProduct ENNReal

noncomputable section

namespace LGT

namespace YangMills

open RepFunctions GaugeSystem MatterLattice MatterSites

section Matter

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [LinearOrder n] {D : G →* Matrix n n ℂ}
  {V : Type*}

/-- The mass at a vertex with the staggering signs `s`. -/
def signedMass (m : ℝ) (s : V → Bool) (v : V) : ℝ := if s v then -m else m

theorem abs_signedMass {m : ℝ} (hm : 0 ≤ m) (s : V → Bool) (v : V) :
    |signedMass m s v| = m := by
  rw [signedMass]
  split_ifs
  exacts [by rw [abs_neg, abs_of_nonneg hm], abs_of_nonneg hm]

/-- **The hole form is a relabelling** of the canonical fermions, if the determinants are `1`. -/
theorem holeMatter_eq_relabelledMatter (hD : ∀ g, (D g).det = 1) (m : V → ℝ) :
    (fun v ↦ holeMatter D (m v)) =
      relabelledMatter (FermionFock.basis n) (fun v ↦ holePerm (m v))
        fun _ ↦ FermionFock.matter D := by
  funext v
  exact congrArg (Matter.map _) (FermionFock.massiveMatter_eq_matter D hD (m v))

theorem holeParity_eq_relabelledParity (m : V → ℝ) :
    (fun v ↦ holeParity n (m v)) =
      relabelledParity (FermionFock.basis n) (fun v ↦ holePerm (m v))
        fun _ ↦ FermionFock.parity :=
  rfl

/-- The energy of the holes and of the fermions. -/
theorem abs_signedMass_mul_card {m : ℝ} (hm : 0 < m) (s : V → Bool) (v : V) (S : Finset n) :
    |signedMass m s v| * ((holePerm (signedMass m s v) S).card : ℝ) =
      staggeredEnergy n m s v S := by
  rw [abs_signedMass hm.le, staggeredEnergy, signedMass]
  by_cases h : s v = true
  · have h1 : holePerm (n := n) (if s v then -m else m) S = Sᶜ := by
      rw [ite_eq_left h, holePerm, ite_eq_left (by linarith)]
      rfl
    rw [h1, ite_eq_left h, Finset.card_compl, Nat.cast_sub (Finset.card_le_univ S)]
  · have h1 : holePerm (n := n) (if s v then -m else m) S = S := by
      rw [ite_eq_right h, holePerm, ite_eq_right (by linarith)]
      rfl
    rw [h1, ite_eq_right h]

end Matter

/-- **From the hole form to the form with the occupied sets** for `SU(N)`: the ground state, the gap
on the gauge-invariant states and the entropies. -/
theorem IsLinkBasis.exists_isGappedGroundStateOn_of_hole {n : Type*} [Fintype n] [LinearOrder n]
    [MeasurableSpace (specialUnitaryGroup n ℂ)]
    [BorelSpace (specialUnitaryGroup n ℂ)] {μ : Measure (specialUnitaryGroup n ℂ)}
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {T : ι → lieAlgebra (specialUnitaryHom n)} {κ : Type*}
    {b : Module.Basis κ ℂ (Space (specialUnitaryHom n))} {ev : κ → ℝ} {o : κ} {c : ℝ}
    (hb : IsLinkBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup T b ev o c)
    (hT : IsColourBasis T) {V E P : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype P] {Λ : Lattice V E} {plaq : P → Σ x : V, Λ.Path x x} (r : V ↪ ℕ) {β : P → ℂ}
    {t : E → ℂ} {a : E → ℝ} {m : ℝ} (hm : 0 < m) {s : V → Bool}
    {Ψ : ConfigL2 (E ⊕ V) (κ × Finset n)} {E₀ Δ : ℝ}
    (h : IsGappedGroundStateOn (physicalSubspace b (FermionFock.basis n) Λ
        (fun v ↦ holeMatter (specialUnitaryHom n) (signedMass m s v)) o ∅)
      (latticeEnergy ev a fun v S ↦ |signedMass m s v| * S.card)
      (∑ p, fermionCoupling b (FermionFock.basis n) Λ
        (fun v ↦ holeMatter (specialUnitaryHom n) (signedMass m s v))
        (fun v ↦ holeParity n (signedMass m s v)) r plaq β t p) Ψ E₀ Δ) :
    ∃ Ψ₀ : ConfigL2 (E ⊕ V) (κ × Finset n),
      IsGappedGroundStateOn (physicalSubspace b (FermionFock.basis n) Λ
          (fun _ ↦ FermionFock.matter (specialUnitaryHom n)) o ∅)
        (latticeEnergy ev a (staggeredEnergy n m s)) (∑ i, quarkTerm b Λ plaq β t r i) Ψ₀ E₀ Δ ∧
      ∀ A : Finset V, fermionEntropy Λ (fockSign V n) r Ψ₀ A =
        fermionEntropy Λ (fun v (S : Finset n) ↦
          (-1) ^ ((holePerm (signedMass m s v)).symm S).card) r Ψ A := by
  have hD : ∀ g : specialUnitaryGroup n ℂ, (specialUnitaryHom n g).det = 1 := fun g ↦ g.2.2
  have hF := isFermionMatter_hole (D := specialUnitaryHom n)
    specialUnitaryHom_mem_unitaryGroup (signedMass m s)
  obtain ⟨f, hUl⟩ : ∃ f : κ → ℕ, IsUnitaryLink b f (linkU (specialUnitaryHom n))
      (linkUrev (specialUnitaryHom n)) := by
    obtain ⟨C₁, hC₁, hCD⟩ := exists_coeff_mem_casimirCutoff hb.casimir_eq
    exact ⟨_, isUnitaryLink_linkU continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup
      μ hT hb.haarInner_eq hC₁ hb.casimir_eq hCD⟩
  rw [holeMatter_eq_relabelledMatter hD, holeParity_eq_relabelledParity] at h hF
  obtain ⟨Ψ₀, rfl, h8⟩ := exists_isGappedGroundStateOn_of_relabelled
    (fun g ↦ (hb.isAdjoint_translations g).1) (fun g ↦ (hb.isAdjoint_translations g).2)
    (isFermionMatter_fock_lattice specialUnitaryHom_mem_unitaryGroup) hF hUl r h
  refine ⟨Ψ₀, ?_, fun A ↦ ?_⟩
  · have h9 : (fun v S ↦ |signedMass m s v| * ((holePerm (signedMass m s v) S).card : ℝ)) =
        staggeredEnergy n m s :=
      funext fun v ↦ funext fun S ↦ abs_signedMass_mul_card hm s v S
    rwa [h9] at h8
  · rw [fermionEntropy_vertexL2]
    simp only [Equiv.symm_apply_apply]

/-- The conditions of the theorem on light quarks in terms of `θ / a`. -/
private theorem mass_conditions {A δ c a θ : ℝ} (hA : 0 < A) (hδ : 0 < δ) (hc : 0 < c)
    (hθ : 0 < θ) (hθa : θ ≤ min (c / δ) (min (δ * c / A ^ 2) (δ ^ 4 * c / A ^ 5)) * a)
    (ha : 0 < a) :
    δ * θ ≤ a * c ∧ (A * θ) ^ 2 ≤ δ * θ * (a * c) ∧
      A * θ * (A * θ) ^ 4 ≤ (δ * θ) ^ 4 * (a * c) := by
  have h1 : θ ≤ c / δ * a := hθa.trans (by gcongr; exact min_le_left _ _)
  have h2 : θ ≤ δ * c / A ^ 2 * a :=
    hθa.trans (by gcongr; exact (min_le_right _ _).trans (min_le_left _ _))
  have h3 : θ ≤ δ ^ 4 * c / A ^ 5 * a :=
    hθa.trans (by gcongr; exact (min_le_right _ _).trans (min_le_right _ _))
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at h1 h2 h3
  refine ⟨by linarith, ?_, ?_⟩
  · calc (A * θ) ^ 2 = θ * (θ * A ^ 2) := by ring
      _ ≤ θ * (δ * c * a) := by gcongr
      _ = _ := by ring
  · calc A * θ * (A * θ) ^ 4 = θ ^ 4 * (θ * A ^ 5) := by ring
      _ ≤ θ ^ 4 * (δ ^ 4 * c * a) := by gcongr
      _ = _ := by ring

/-- The ground state in the hole form. -/
private theorem exists_groundVector_hole {n : Type*} [Fintype n] [LinearOrder n]
    [Nontrivial n] [MeasurableSpace (specialUnitaryGroup n ℂ)]
    [BorelSpace (specialUnitaryGroup n ℂ)] {μ : Measure (specialUnitaryGroup n ℂ)}
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {T : ι → lieAlgebra (specialUnitaryHom n)} {κ : Type*}
    {b : Module.Basis κ ℂ (Space (specialUnitaryHom n))} {ev : κ → ℝ} {o : κ}
    (hb : IsLinkBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup T b ev o
      (fundamentalCasimir n)) (hT : IsColourBasis T) {K a θ Δ m : ℝ} (hK : 1 ≤ K) (hΔ : 0 < Δ)
    (hθ : 0 < θ) (hMF : Δ ≤ a * fundamentalCasimir n)
    (h2 : (1024 * Real.exp 1 * Fintype.card n * K * θ) ^ 2 ≤ Δ * (a * fundamentalCasimir n))
    (h3 : 1024 * Real.exp 1 * Fintype.card n * K * θ *
      (1024 * Real.exp 1 * Fintype.card n * K * θ) ^ 4 ≤ Δ ^ 4 * (a * fundamentalCasimir n))
    {L : ℕ} [NeZero L] (hL : 2 ≤ L) {t : (ZMod L × ZMod L) × Bool → ℂ}
    {β : ZMod L × ZMod L → ℂ} {M : ZMod L × ZMod L → ℝ} (hM : ∀ v, |M v| = m) (hm : Δ ≤ m)
    (ht : ∀ e, ‖t e‖ ≤ θ) (hβ : ∀ p, ‖β p‖ ≤ K * θ) (r : ZMod L × ZMod L ↪ ℕ) :
    ∃ (Ψ : ConfigL2 ((ZMod L × ZMod L) × Bool ⊕ ZMod L × ZMod L) (κ × Finset n)) (E₀ : ℝ),
      IsGappedGroundStateOn (physicalSubspace b (FermionFock.basis n) (squareTorus L)
          (fun v ↦ holeMatter (specialUnitaryHom n) (M v)) o ∅)
        (latticeEnergy ev (fun _ ↦ a) fun v S ↦ |M v| * S.card)
        (∑ p, fermionCoupling b (FermionFock.basis n) (squareTorus L)
          (fun v ↦ holeMatter (specialUnitaryHom n) (M v))
          (fun v ↦ holeParity n (M v)) r (squareTorusPlaquettes L) β t p) Ψ E₀ (3 / 4 * Δ) := by
  classical
  have hN : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  have hK0 : 0 < K := one_pos.trans_le hK
  have hsq := isSquareLattice_squareTorus hL
  have h4 : ∀ p, (squareTorusPlaquettes L p).2.links.card = 4 := fun p ↦ by
    rw [Lattice.Path.links_eq_toFinset_linkList]
    exact (List.toFinset_card_of_nodup (hsq.nodup p)).trans rfl
  obtain ⟨ω, hω, hω1, hω2, hω3⟩ := exists_weight (x := 1024 * Real.exp 1 * Fintype.card n * θ)
    (y := 1024 * Real.exp 1 * Fintype.card n * K * θ)
    (z := 1024 * Real.exp 1 * Fintype.card n * K * θ) hΔ hMF (by positivity) (by positivity)
    (by positivity) (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hK) hθ.le)
    le_rfl h2 h3
  set w : ZMod L × ZMod L → Finset n → ℝ := fun v S ↦ |M v| * S.card
  set matter := fun v ↦ holeMatter (specialUnitaryHom n) (M v)
  set parity := fun v ↦ holeParity n (M v)
  have hF : IsFermionMatter (FermionFock.basis n) matter parity
      fun v (S : Finset n) ↦ (-1) ^ ((holePerm (M v)).symm S).card :=
    isFermionMatter_hole specialUnitaryHom_mem_unitaryGroup M
  have hMg : ∀ v g, Commute ((matter v).charge g).val
      (diagonalEnd (FermionFock.basis n) fun S ↦ (w v S : ℂ)) :=
    fun v ↦ commute_mass_hole (D := specialUnitaryHom n) (M v)
  have hvac : ∀ v g, ((matter v).charge g).val (FermionFock.basis n ∅) = FermionFock.basis n ∅ :=
    fun v ↦ charge_vacuum_hole (D := specialUnitaryHom n) (M v)
  have hmass : ∀ v, ∀ S ≠ (∅ : Finset n), Δ ≤ w v S := fun v S hS ↦ by
    have h6 : (1 : ℝ) ≤ S.card := by
      exact_mod_cast Finset.card_pos.2 (Finset.ne_empty_iff_nonempty.1 hS)
    change Δ ≤ |M v| * S.card
    rw [hM]
    exact hm.trans (le_mul_of_one_le_right (hΔ.le.trans hm) h6)
  have hm0 : ∀ v, w v ∅ = 0 := fun v ↦ by
    change |M v| * ((∅ : Finset n).card : ℝ) = 0
    rw [Finset.card_empty, Nat.cast_zero, mul_zero]
  have hinv : ∀ v : n → ℂ, (∀ g, Matrix.mulVec (specialUnitaryHom n g) v = v) → v = 0 :=
    fun _ hv ↦ eq_zero_of_invariant_specialUnitary hv
  have hC : 0 < fundamentalCasimir n := fundamentalCasimir_pos
  clear_value matter parity w
  obtain ⟨Ψ, E₀, h5⟩ := hb.exists_groundVector_lightFermions (Λ := squareTorus L)
    (plaq := squareTorusPlaquettes L) (matter := matter)
    (τ := parity) (t := t) (a := fun _ ↦ a) (M := w)
    (μ₀ := ∅) (a₀ := a) (β := β) (d := 4) hT hC hinv hF (fun p ↦ hsq.nodup p) h4
    (by norm_num) (fun s ↦ card_filter_fermionSites_squareTorus_le s) hΔ hMF (fun _ ↦ le_rfl) hMF
    hm0 hmass hMg hvac hβ ht hω hω1
    (le_trans (le_of_eq (by push_cast; ring)) hω2)
    (le_trans (le_of_eq (by push_cast; ring)) hω3) r
  exact ⟨Ψ, E₀, h5.2⟩

/-- `LGT.YangMills.IsLinkBasis.exists_areaLaw_large_mass` in the hole form. -/
private theorem areaLaw_large_mass_hole {n : Type*} [Fintype n] [LinearOrder n]
    [Nontrivial n] [MeasurableSpace (specialUnitaryGroup n ℂ)]
    [BorelSpace (specialUnitaryGroup n ℂ)] {μ : Measure (specialUnitaryGroup n ℂ)}
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {T : ι → lieAlgebra (specialUnitaryHom n)} {κ : Type*}
    {b : Module.Basis κ ℂ (Space (specialUnitaryHom n))} {ev : κ → ℝ} {o : κ}
    (hb : IsLinkBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup T b ev o
      (fundamentalCasimir n)) (hT : IsColourBasis T) (hTh : ∀ c, (T c).val.IsHermitian)
    {K δ : ℝ} (hK : 1 ≤ K) (hδ : 0 < δ) :
    ∃ x₁ : ℝ, 0 < x₁ ∧ ∀ {a θ : ℝ}, 0 < a → 0 < θ → θ ≤ x₁ * a → ∀ (m₁ : ℝ) (ℓ : ℕ),
      ∃ S : ℝ, 0 ≤ S ∧ ∀ {L : ℕ} [NeZero L], 2 ≤ L → ℓ ∣ L →
        ∀ {t : (ZMod L × ZMod L) × Bool → ℂ} {β : ZMod L × ZMod L → ℂ}
          {s : ZMod L × ZMod L → Bool} {m : ℝ} (r : ZMod L × ZMod L ↪ ℕ),
        (∀ w v, s (v + ℓ • w) = s v) → (∀ w v i, t (v + ℓ • w, i) = t (v, i)) →
        (∀ w v, β (v + ℓ • w) = β v) → δ * θ ≤ m → m ≤ m₁ → (∀ e, ‖t e‖ ≤ θ) →
        (∀ p, ‖β p‖ ≤ K * θ) →
        ∃ (Ψ : ConfigL2 ((ZMod L × ZMod L) × Bool ⊕ ZMod L × ZMod L) (κ × Finset n)) (E₀ : ℝ),
          IsGappedGroundStateOn (physicalSubspace b (FermionFock.basis n) (squareTorus L)
              (fun v ↦ holeMatter (specialUnitaryHom n) (signedMass m s v)) o ∅)
            (latticeEnergy ev (fun _ ↦ a) fun v S ↦ |signedMass m s v| * S.card)
            (∑ p, fermionCoupling b (FermionFock.basis n) (squareTorus L)
              (fun v ↦ holeMatter (specialUnitaryHom n) (signedMass m s v))
              (fun v ↦ holeParity n (signedMass m s v)) r (squareTorusPlaquettes L) β t p) Ψ E₀
            (3 / 4 * (δ * θ)) ∧
          ∀ (v : ZMod L × ZMod L) (a' b' : ℕ), 1 ≤ a' → a' ≤ L → 1 ≤ b' → b' ≤ L →
            fermionEntropy (squareTorus L) (fun v (S : Finset n) ↦
              (-1) ^ ((holePerm (signedMass m s v)).symm S).card) r Ψ
              (torusRectangle v a' b') ≤ ENNReal.ofReal (S * (a' + b')) := by
  classical
  have hC : 0 < fundamentalCasimir n := fundamentalCasimir_pos
  have hN : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  have hK0 : 0 < K := one_pos.trans_le hK
  set A : ℝ := 1024 * Real.exp 1 * Fintype.card n * K with hA
  have hA0 : 0 < A := by positivity
  refine ⟨min (fundamentalCasimir n / δ) (min (δ * fundamentalCasimir n / A ^ 2)
    (δ ^ 4 * fundamentalCasimir n / A ^ 5)), lt_min (by positivity) (lt_min (by positivity)
      (by positivity)), fun {a θ} ha hθ hθa m₁ ℓ ↦ ?_⟩
  obtain ⟨hMF, h2, h3⟩ := mass_conditions hA0 hδ hC hθ hθa ha
  have hM₀ : 0 < δ * θ := mul_pos hδ hθ
  obtain ⟨S, hS, H⟩ := hb.exists_fermionEntropy_le_torus_of_isFermionMatter hT hTh
    (FermionFock.basis n) ∅ (M₁ := m₁ * Fintype.card n) (B := K * θ) ha le_rfl (by positivity)
    (show 0 < 3 / 4 * (δ * θ) by positivity) ℓ
  refine ⟨S, hS, fun {L _} hL hℓ {t β s m} r hsp htp hβp hm hm₁ ht hβ ↦ ?_⟩
  have hm0 : 0 < m := hM₀.trans_le hm
  obtain ⟨M, hM⟩ : ∃ M : ZMod L × ZMod L → ℝ, M = signedMass m s := ⟨_, rfl⟩
  have hMabs : ∀ v, |M v| = m := fun v ↦ by rw [hM, abs_signedMass hm0.le]
  have hMp : ∀ w v, M (v + ℓ • w) = M v := fun w v ↦ by
    rw [hM, signedMass, signedMass, hsp]
  have ht' : ∀ e, ‖t e‖ ≤ K * θ := fun e ↦ (ht e).trans (le_mul_of_one_le_left hθ.le hK)
  obtain ⟨Ψ, E₀, h5⟩ := exists_groundVector_hole hb hT hK hM₀ hθ hMF h2 h3 hL hMabs hm ht hβ r
  have hMm : ∀ (v) (S : Finset n), |(|M v| * S.card)| ≤ m₁ * Fintype.card n := fun v S ↦ by
    rw [hMabs, abs_of_nonneg (by positivity)]
    exact mul_le_mul hm₁ (by exact_mod_cast Finset.card_le_univ S) (Nat.cast_nonneg _)
      (hm0.le.trans hm₁)
  rw [← hM]
  set matter := fun v ↦ holeMatter (specialUnitaryHom n) (M v)
  set parity := fun v ↦ holeParity n (M v)
  have hF : IsFermionMatter (FermionFock.basis n) matter parity
      fun v (S : Finset n) ↦ (-1) ^ ((holePerm (M v)).symm S).card :=
    isFermionMatter_hole specialUnitaryHom_mem_unitaryGroup M
  have hMg : ∀ v g, Commute ((matter v).charge g).val
      (diagonalEnd (FermionFock.basis n) fun S ↦ ((|M v| * S.card : ℝ) : ℂ)) :=
    fun v ↦ commute_mass_hole (D := specialUnitaryHom n) (M v)
  have hvac : ∀ v g, ((matter v).charge g).val (FermionFock.basis n ∅) = FermionFock.basis n ∅ :=
    fun v ↦ charge_vacuum_hole (D := specialUnitaryHom n) (M v)
  have hmat : ∀ w v, matter (v + ℓ • w) = matter v := fun w v ↦ by simp only [matter, hMp]
  have hpar : ∀ w v, parity (v + ℓ • w) = parity v := fun w v ↦ by simp only [parity, hMp]
  clear_value matter parity
  refine ⟨Ψ, E₀, h5, fun v a' b' ↦ ?_⟩
  exact H hL hℓ (χ := fun _ ↦ FermionFock.basis n ∅)
    { le_electric := fun _ ↦ le_rfl
      electric_le := fun _ ↦ le_rfl
      plaquette_le := hβ
      hopping_le := ht'
      mass_le := hMm
      unitary := hF.unitary
      mass_invariant := hMg }
    ⟨hmat, fun _ _ _ ↦ rfl, hβp, htp, fun w v ↦ by simp only [hMp]⟩
    hF hpar (fun _ ↦ (FermionFock.basis n).ne_zero _) hvac r h5 v a' b'

/-- **The gap and the area law for staggered quarks whose mass is at least a fixed fraction of the
hopping amplitude**, for `SU(N)`, `N ≥ 2`, on the square torus, with the occupied sets as labels at
all vertices. For all `K ≥ 1` and `δ > 0` there is `x₁ > 0`, and for `0 < θ ≤ x₁ a`, every bound
`m₁` and every period `ℓ` there is `S ≥ 0` with the following property. Let `L ≥ 2` be a multiple of
`ℓ`, let `|t_e| ≤ θ`, `|β_p| ≤ K θ` and the signs `s` have the period `ℓ`, and let
`δ θ ≤ m ≤ m₁`. Then there is a gauge-invariant ground state with the gap `(3/4) δ θ` on the
gauge-invariant states, whose entropy on every `a' × b'` rectangle is at most `S (a' + b')`.
`S` does not depend on `L`. -/
theorem IsLinkBasis.exists_areaLaw_large_mass {n : Type*} [Fintype n] [LinearOrder n]
    [Nontrivial n] [MeasurableSpace (specialUnitaryGroup n ℂ)]
    [BorelSpace (specialUnitaryGroup n ℂ)] {μ : Measure (specialUnitaryGroup n ℂ)}
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {T : ι → lieAlgebra (specialUnitaryHom n)} {κ : Type*}
    {b : Module.Basis κ ℂ (Space (specialUnitaryHom n))} {ev : κ → ℝ} {o : κ}
    (hb : IsLinkBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup T b ev o
      (fundamentalCasimir n)) (hT : IsColourBasis T) (hTh : ∀ c, (T c).val.IsHermitian)
    {K δ : ℝ} (hK : 1 ≤ K) (hδ : 0 < δ) :
    ∃ x₁ : ℝ, 0 < x₁ ∧ ∀ {a θ : ℝ}, 0 < a → 0 < θ → θ ≤ x₁ * a → ∀ (m₁ : ℝ) (ℓ : ℕ),
      ∃ S : ℝ, 0 ≤ S ∧ ∀ {L : ℕ} [NeZero L], 2 ≤ L → ℓ ∣ L →
        ∀ {t : (ZMod L × ZMod L) × Bool → ℂ} {β : ZMod L × ZMod L → ℂ}
          {s : ZMod L × ZMod L → Bool} {m : ℝ} (r : ZMod L × ZMod L ↪ ℕ),
        (∀ w v, s (v + ℓ • w) = s v) → (∀ w v i, t (v + ℓ • w, i) = t (v, i)) →
        (∀ w v, β (v + ℓ • w) = β v) → δ * θ ≤ m → m ≤ m₁ → (∀ e, ‖t e‖ ≤ θ) →
        (∀ p, ‖β p‖ ≤ K * θ) →
        ∃ (Ψ : ConfigL2 ((ZMod L × ZMod L) × Bool ⊕ ZMod L × ZMod L) (κ × Finset n)) (E₀ : ℝ),
          IsGappedGroundStateOn (physicalSubspace b (FermionFock.basis n) (squareTorus L)
              (fun _ ↦ FermionFock.matter (specialUnitaryHom n)) o ∅)
            (latticeEnergy ev (fun _ ↦ a) (staggeredEnergy n m s))
            (∑ i, quarkTerm b (squareTorus L) (squareTorusPlaquettes L) β t r i) Ψ E₀
            (3 / 4 * (δ * θ)) ∧
          ∀ (v : ZMod L × ZMod L) (a' b' : ℕ), 1 ≤ a' → a' ≤ L → 1 ≤ b' → b' ≤ L →
            fermionEntropy (squareTorus L) (fockSign (ZMod L × ZMod L) n) r Ψ
              (torusRectangle v a' b') ≤ ENNReal.ofReal (S * (a' + b')) := by
  obtain ⟨x₁, hx₁, H⟩ := areaLaw_large_mass_hole hb hT hTh hK hδ
  refine ⟨x₁, hx₁, fun {a θ} ha hθ hθa m₁ ℓ ↦ ?_⟩
  obtain ⟨S, hS, H⟩ := H ha hθ hθa m₁ ℓ
  refine ⟨S, hS, fun {L _} hL hℓ {t β s m} r hsp htp hβp hm hm₁ ht hβ ↦ ?_⟩
  obtain ⟨Ψ, E₀, h1, h2⟩ := H hL hℓ r hsp htp hβp hm hm₁ ht hβ
  obtain ⟨Ψ₀, h3, h4⟩ := hb.exists_isGappedGroundStateOn_of_hole hT r
    ((mul_pos hδ hθ).trans_le hm) h1
  refine ⟨Ψ₀, E₀, h3, fun v a' b' ha1 ha2 hb1 hb2 ↦ ?_⟩
  rw [h4]
  exact h2 v a' b' ha1 ha2 hb1 hb2

end YangMills

end LGT

end
