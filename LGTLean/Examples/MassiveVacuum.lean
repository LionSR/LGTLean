/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.MasslessVacua
import LGTLean.Examples.PatternElectric
import LGTLean.Examples.PatternMassTerms
import LGTLean.Reduction.VacuumPairStates

/-!
# The low states of staggered quarks with a small mass at strong coupling

Let `H = a ∑_e E_e² + m ∑_v δ_v + ∑_i t_i` be the Hamiltonian of a lattice gauge theory with one
species of staggered fermions on a finite connected lattice with two colours, where `t_i` are the
hopping terms and the plaquettes, and `δ_v` is `n_v` at the vertices of one colour and `N - n_v` at
those of the other one: up to a constant this is the staggered mass `m`.

`LGT.YangMills.IsLinkBasis.exists_lowStates_of_isQuarkModel_mass`: **for a mass `m > 0` that is
small compared with the hopping amplitude, the low states of `H` on the gauge-invariant states are
given by the two fillings of the sublattices.** All bounds are explicit and independent of the size
of the lattice, up to an error that decays exponentially with the number of the vertices. There are
two uses: one low state, whose gap is close to the least energy of a wall or of the wrong filling,
whichever is smaller; and two low states, if the energy `m N |V|` of the wrong filling is smaller
than that of a wall.

*Proof.* The flux is removed by the unitary operator of the massless theory, which changes the mass
by small local terms (`LGT.YangMills.MatterSites.exists_mass_family`). The two fillings are a vacuum
and a false vacuum of the resulting energies (`LGT.PatternGap.exists_vacuum_isGappedGroundSpaceOn`).
-/

open Filter ManyBody MeasureTheory Topology LGT.FluxTail LGT.LocalCutoff LGT.PatternGap
  LGT.ProductVacuum LGT.UniformTrotter
open scoped lp InnerProductSpace TensorProduct

noncomputable section

namespace LGT

namespace YangMills

open RepFunctions GaugeSystem

namespace MatterSites

/-! ### The symmetries that preserve the numbers of the fermions -/

section Symmetries

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [LinearOrder n] {D : G →* Matrix n n ℂ}
  {κ V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
  {b : Module.Basis κ ℂ (Space D)} {Λ : Lattice V E} {o : κ} {u : Bool → E → κ → ℝ}

/-- The identity preserves the numbers of the fermions. -/
theorem isNumberSymmetry_one :
    IsNumberSymmetry o u (1 : ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n))
    := by
  have hel : ∀ {x y : E ⊕ V → κ × Finset n}, (1 : ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ]
      ConfigL2 (E ⊕ V) (κ × Finset n)) (ketL2 y) x ≠ 0 → x = y := fun {x y} hxy ↦ by
    by_contra h0
    refine hxy ?_
    change ketL2 y x = 0
    rw [ketL2_apply, ite_eq_right h0]
  exact
    { mem_unitary := one_mem _
      electric := fun x y hxy _ _ ↦ by rw [hel hxy]
      card_eq_or := fun x y hxy ↦ .inl fun _ ↦ by rw [hel hxy]
      idle := fun x y hxy _ ↦ by rw [hel hxy]
      card_eq := fun x y hxy _ ↦ by rw [hel hxy] }

/-- **The gauge transformations and the signs of the idle factors preserve the numbers of the
fermions.** -/
theorem isNumberSymmetry_of_mem (hl : ∀ g, IsAdjoint b (leftHom D g) (leftHom D g⁻¹))
    (hr : ∀ g, IsAdjoint b (rightHom D g) (rightHom D g⁻¹))
    (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ)
    (hu : ∀ f e g, Commute (diagonalEnd b fun k ↦ (u f e k : ℂ)) (leftHom D g) ∧
      Commute (diagonalEnd b fun k ↦ (u f e k : ℂ)) (rightHom D g)) :
    ∀ U ∈ energySymmetries (n := n) b Λ o 1, IsNumberSymmetry o u U := by
  rintro _ (rfl | ⟨g, rfl⟩ | ⟨s, rfl⟩)
  · exact isNumberSymmetry_one
  · exact { isEnergySymmetry_gaugeL2 hl hr hU hu g with
      card_eq := fun x y hxy v ↦ card_eq_of_gaugeL2_ne_zero hl hr hU g hxy v }
  · refine { isEnergySymmetry_idleOp s with card_eq := fun x y hxy v ↦ ?_ }
    have h1 : x = y := by
      by_contra h0
      refine hxy ?_
      rw [idleOp_ketL2]
      change _ * ketL2 y x = 0
      rw [ketL2_apply, ite_eq_right h0, mul_zero]
    rw [h1]

/-- The operators that commute with a charge conjugation are in the larger spaces. -/
theorem symmetricSpace_le_massSpace {J Ji : ℝ} {q : V → Finset n → ℂ} {r : V ↪ ℕ}
    {C : ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n)}
    (hC : C * star C = 1) (X : Finset (E ⊕ V)) :
    letI := rankOrder r
    symmetricSpace (patternEnergy Λ o u J Ji) (patternSupport Λ)
      (vertexParity (E := E) (κ := κ) q ∅) vertexRel (linkSupports Λ) (energySymmetries b Λ o C) X ≤
        massSpace Λ o u J Ji q r (energySymmetries b Λ o 1) C X := by
  let _ := rankOrder r
  intro A hA
  by_cases hX : X ∈ linkSupports Λ
  · obtain ⟨h1, h2, h3⟩ := (mem_symmetricSpace hX).1 hA
    refine mem_exchangeSpace_of_commute hC (h3 C (Set.mem_insert _ _))
      ((mem_symmetricSpace hX).2 ⟨h1, h2, fun U hU ↦ ?_⟩)
    rcases hU with rfl | hU
    · exact Commute.one_left A
    · exact h3 U (Set.mem_insert_of_mem _ hU)
  · rw [eq_zero_of_mem_symmetricSpace hX hA]
    exact Submodule.zero_mem _

/-- The larger spaces preserve the physical states. -/
theorem massSpace_apply_mem_physicalSubspace {J Ji : ℝ} {q : V → Finset n → ℂ} {r : V ↪ ℕ}
    (hl : ∀ g, IsAdjoint b (leftHom D g) (leftHom D g⁻¹))
    (hr : ∀ g, IsAdjoint b (rightHom D g) (rightHom D g⁻¹))
    (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ)
    {C A : ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n)}
    {X : Finset (E ⊕ V)} (hA : A ∈ massSpace Λ o u J Ji q r (energySymmetries b Λ o 1) C X)
    {ψ : ConfigL2 (E ⊕ V) (κ × Finset n)}
    (hψ : ψ ∈ physicalSubspace b (FermionFock.basis n) Λ (fun _ : V ↦ FermionFock.matter D) o ∅) :
    A ψ ∈ physicalSubspace b (FermionFock.basis n) Λ (fun _ : V ↦ FermionFock.matter D) o ∅ := by
  let _ := rankOrder r
  refine apply_mem_physicalSubspace (C := 1) hl hr hU (fun U hU' ↦ ?_) hψ
  by_cases hX : X ∈ linkSupports Λ
  · exact ((mem_symmetricSpace hX).1 hA.1).2.2 U hU'
  · rw [eq_zero_of_mem_symmetricSpace hX hA.1]
    exact Commute.zero_right _

end Symmetries

end MatterSites

open MatterSites

/-- **The staggered mass** at a vertex as a function of the set of the occupied states: `m` times
the number of the fermions at the vertices of one colour, and `m` times that of the holes at the
others. -/
def staggeredEnergy {V : Type*} (n : Type*) [Fintype n] (m : ℝ) (s : V → Bool) (v : V)
    (S : Finset n) : ℝ :=
  m * if s v then (Fintype.card n : ℝ) - S.card else S.card

/-- **The low states of quarks with a small mass, with explicit bounds.** For a rate `κ₀ > 0` and
a number `d` there are `w₀ > 0` and `B ≥ 0` with `B w₀ ≤ 1 / 4` and the following property. Let `H`
be the Hamiltonian with one species of fermions and the staggered mass `m > 0`
(`LGT.YangMills.staggeredEnergy`) on a finite connected lattice with two colours, `|t_e| = θ`,
`|β_p| ≤ K θ`, and let a site be in at most `d` of the supports. Let `j = θ²/(a C)`, let
`wallConstant · θ ≤ w a` at the rate `κ₁ = κ₀ + 2 log(N + 1)`, `w ≤ 1`, and let

`σ = 1100 termConstant (θ / a) (2 d e^{3 c₁} m N) / j`, `α = w + σ + 3 σ j / (m N) ≤ w₀`,

with the rate `c₁` of `LGT.YangMills.MatterSites.wallRate`, `η = 3 (|E| + |V|) e^{-κ₀ |V| / 2} j`.

Let `z_i`, `i ∈ ι₀`, be different ones of the two values: `false` stands for the filling `s` of the
sublattices, which has the energy zero, and `true` for the opposite one, whose energy `m N |V|` is
at most `m₀`. Let `Δ₀` be a lower bound of the energy of the walls and of the mass on the other
configurations that occur in gauge-invariant states, and `(1 + B α) m₀ + 2 η < (1 - B α) Δ₀`. Then
`H` has `|ι₀|` orthonormal eigenvectors on the gauge-invariant states with energies in an interval
of the length `(1 + B α) m₀ + 2 η`, and the energy is at least `(1 - B α) Δ₀` above its lower end on
the finitely supported gauge-invariant functions that are orthogonal to them.

Let `D₀ = ((1 + B α) m₀ + 2 η) / (1 - B α)`. The electric energy of every link has an explicit bound
in all normalized states of the span of the eigenvectors; and for each of the fillings that occur,
the span contains a unit vector in which the mean of the number of the wrong fermions or holes at a
vertex, divided by `N`, is at most `D₀ / Δ₀ + B α e^{3 κ₀} (8 D₀ / (κ₀ j) + 1) + 8 τ` at every
vertex, with `τ = termConstant (θ / a)`. -/
theorem IsLinkBasis.exists_lowStates_of_isQuarkModel_mass {G : Type*} [Group G] {n : Type*}
    [Fintype n] [LinearOrder n] [Nonempty n] {D : G →* Matrix n n ℂ} {κ ι : Type*} [Fintype ι]
    [DecidableEq ι] [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G] {μ : Measure G} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    [μ.IsOpenPosMeasure] {hD : Continuous D} {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ}
    {T : ι → lieAlgebra D} (hT : IsColourBasis T) {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ}
    {o : κ} {c : ℝ} (hc : 0 < c) (hb : IsLinkBasis μ hD hU T b ev o c)
    (hdet : ∀ g, (D g).det = 1) {f : κ → ℕ} (hUl : IsUnitaryLink b f (linkU D) (linkUrev D))
    {M : ℕ} {u₀ : κ → ℝ} (hu : IsFluxLabel b ev o c M u₀) (hM : 1 ≤ M)
    (hQ : (gaugeLink D).IsFluxFree (constProj μ hD)) {κ₀ : ℝ} (hκ : 0 < κ₀) (d : ℕ) :
    ∃ w₀ B : ℝ, 0 < w₀ ∧ 0 ≤ B ∧ B * w₀ ≤ 1 / 4 ∧ ∀ {V E P : Type*} [DecidableEq V]
      [DecidableEq E] [Fintype V] [Fintype E] [Fintype P] [Nontrivial V] {Λ : Lattice V E}
      {plaq : P → Σ x : V, Λ.Path x x} {β : P → ℂ} {t : E → ℂ} {s : V → Bool}
      {u : Bool → E → κ → ℝ} {J j a C θ K Δ₀ η w σ α m κ₁ : ℝ} {k : ℕ}
      {Cj : ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n)} {ι₀ : Type*}
      [Fintype ι₀] {z : ι₀ → Bool} {m₀ : ℝ} (r : V ↪ ℕ),
      IsQuarkModel n T plaq o ev (fun _ ↦ a) u C (a * c / 4) → (∀ e k, u true e k = a * u₀ k) →
      (∀ f e g, Commute (diagonalEnd b fun k ↦ (u f e k : ℂ)) (leftHom D g) ∧
        Commute (diagonalEnd b fun k ↦ (u f e k : ℂ)) (rightHom D g)) →
      (∀ e, s (Λ.dst e) = !s (Λ.src e)) →
      (∀ A : Set V, (∀ e, Λ.src e ∈ A ↔ Λ.dst e ∈ A) → (∀ v, v ∈ A) ∨ ∀ v, v ∉ A) →
      (∀ p, (plaq p).2.steps.length = 4) → IsConjugationOp o u Cj →
      (∀ i, Commute Cj (quarkTerm b Λ plaq β t r i)) →
      0 < a → 0 < θ → (∀ e, ‖t e‖ = θ) → (∀ p, ‖β p‖ ≤ K * θ) → 1 ≤ K →
      (∀ i, (quarkSites Λ plaq i).card ≤ k) →
      (∀ s, (Finset.univ.filter fun i ↦ s ∈ quarkSites Λ plaq i).card ≤ d) →
      κ₁ = κ₀ + 2 * Real.log ((Fintype.card n + 1 : ℕ) : ℝ) →
      wallConstant (Fintype.card n) M k d c C K κ₁ * θ ≤ w * a → w ≤ 1 →
      J = Fintype.card n * θ ^ 2 / (a * C) → j = θ ^ 2 / (a * C) → j ≤ a * c / 4 → 0 < m →
      σ = 1100 * (termConstant (Fintype.card n) M k d c K κ₁ * (θ / a)) *
        (2 * d * Real.exp (wallRate (Fintype.card n) κ₁ * 3) * (m * Fintype.card n)) / j →
      α = w + σ + 3 * (σ * j / (m * Fintype.card n)) → α ≤ w₀ →
      (∀ ψ ∈ physicalSubspace b (FermionFock.basis n) Λ (fun _ : V ↦ FermionFock.matter D) o ∅,
        ∀ x, ψ x ≠ 0 → (∀ i, x ≠ pattern o fun v ↦ s v ^^ z i) →
          Δ₀ ≤ ∑ b, massEnergy Λ o u J (a * c / 4) m s b x) →
      η = 3 * Fintype.card (E ⊕ V) * Real.exp (-(κ₀ / 2 * Fintype.card V)) * j →
      Function.Injective z → 0 ≤ m₀ → (∀ i, z i = true → m * Fintype.card n * Fintype.card V ≤ m₀) →
      (1 + B * α) * m₀ + 2 * η < (1 - B * α) * Δ₀ →
      ∃ (Ψ : ι₀ → ConfigL2 (E ⊕ V) (κ × Finset n)) (En : ι₀ → ℝ) (E₀ : ℝ),
        IsGappedGroundSpaceOn
          (physicalSubspace b (FermionFock.basis n) Λ (fun _ : V ↦ FermionFock.matter D) o ∅)
          (MatterLattice.latticeEnergy ev (fun _ ↦ a) (staggeredEnergy n m s))
          (∑ i, quarkTerm b Λ plaq β t r i) Ψ En E₀ ((1 + B * α) * m₀ + 2 * η)
          ((1 - B * α) * Δ₀) ∧
        ∀ D₀ ρ τ, D₀ = ((1 + B * α) * m₀ + 2 * η) / (1 - B * α) →
          ρ = 12 * D₀ + B * α * Real.exp (κ₀ * 3) * (4 * D₀ / (κ₀ / 2) + j) →
          τ = termConstant (Fintype.card n) M k d c K κ₁ * (θ / a) →
          (∀ w ∈ Submodule.span ℂ (Set.range Ψ), ‖w‖ = 1 → ∀ e,
            Summable (fun x : E ⊕ V → κ × Finset n ↦ ev (x (.inl e)).1 * ‖w x‖ ^ 2) ∧
            a * ∑' x : E ⊕ V → κ × Finset n, ev (x (.inl e)).1 * ‖w x‖ ^ 2 ≤
              9 * ρ + 1100 * τ * Real.exp (wallRate (Fintype.card n) κ₁ * 3) *
                (3 * ρ / (wallRate (Fintype.card n) κ₁ - 4) + a * c / 4)) ∧
          ∀ i₀, ∃ w ∈ Submodule.span ℂ (Set.range Ψ), ‖w‖ = 1 ∧ ∀ v,
            ∑' x, defect (fun v ↦ s v ^^ z i₀) v x / Fintype.card n * ‖w x‖ ^ 2 ≤ D₀ / Δ₀ +
              B * α * Real.exp (κ₀ * 3) * (4 * D₀ / (κ₀ / 2 * j) + 1) + 8 * τ := by
  have hθ₀ : (0 : ℝ) < 1 / (4 * (d + 1)) := by positivity
  have hθ₁ : (1 / (4 * (d + 1)) : ℝ) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
  obtain ⟨w₀, B, hw₀, hB, hBw, H⟩ := exists_vacuum_isGappedGroundSpaceOn hκ hθ₀ hθ₁
  refine ⟨w₀, B, hw₀, hB, hBw, ?_⟩
  intro V E P _ _ _ _ _ _ Λ plaq β t s u J j a C θ K Δ₀ η w σ α m κ₁ k Cj ι₀ _ z m₀ r hm hut
    htr hs hconn hp hCj hCt ha hθ ht hβ hK hk hd hκ₁ hwall hw1 hJ hj hje hm0 hσ hα hαw hΔ hη hz
    hm₀ hzm hηΔ
  classical
  let _ := rankOrder r
  have hl := fun g ↦ (hb.isAdjoint_translations g).1
  have hr := fun g ↦ (hb.isAdjoint_translations g).2
  have hN : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  have hC := hm.flux_pos
  have hj0 : 0 < j := by rw [hj]; positivity
  have hJ0 : 0 < J := by rw [hJ]; positivity
  have hJN : J / Fintype.card n = j := by rw [hJ, hj]; field_simp
  have hE : IsPatternEnergy n o u J (a * c / 4) (a * c / 4) :=
    ⟨hm.vacuum, hm.le_electric, hJ0, hJN.trans_le hje, hJN.trans_le hje⟩
  have hev : ∀ k, 0 ≤ ev k := fun k ↦ by
    by_cases hk : k = o
    · rw [hk, hb.ev_vacuum]
    · exact hc.le.trans (hb.le_ev k hk)
  have hne : ∀ e, Λ.src e ≠ Λ.dst e := fun e h ↦ by
    have h1 := hs e
    rw [← h] at h1
    cases h2 : s (Λ.src e) <;> simp [h2] at h1
  have hL0 : 0 ≤ Real.log ((Fintype.card n + 1 : ℕ) : ℝ) := Real.log_natCast_nonneg _
  have hκ₁0 : 0 ≤ κ₁ := by rw [hκ₁]; positivity
  have hτ0 : 0 ≤ termConstant (Fintype.card n) M k d c K κ₁ * (θ / a) :=
    mul_nonneg (termConstant_nonneg _ _ _ _ _ hc (zero_le_one.trans hK)) (by positivity)
  obtain ⟨U, Q, W, v, E', hW, hWs, hWw, hUeq, hQx, hUF, hUQ, hUN, -⟩ :=
    hm.exists_wall_form_of_le (Ji := a * c / 4) hb hc hUl r hu hM hut htr hQ hne hp hCj hCt ha hθ ht
      hβ hK le_rfl hk hd hκ₁0 hw1 hwall
  rw [← hJ] at hW hQx hUF hUQ hUN
  have hw0 : 0 ≤ w := by
    have h1 : 0 ≤ wallConstant (Fintype.card n) M k d c C K κ₁ := by
      have h2 := termConstant_nonneg (Fintype.card n) M k d κ₁ hc (zero_le_one.trans hK)
      rw [wallConstant]
      positivity
    exact nonneg_of_mul_nonneg_left ((mul_nonneg h1 hθ.le).trans hwall) ha
  set F := physicalSubspace b (FermionFock.basis n) Λ (fun _ : V ↦ FermionFock.matter D) o ∅
    with hF
  set 𝒞 := symmetricSpace (patternEnergy Λ o u J (a * c / 4)) (patternSupport Λ)
    (vertexParity (E := E) (κ := κ) (fockSign V n) ∅) vertexRel (linkSupports Λ)
      (energySymmetries b Λ o Cj) with h𝒞
  set 𝒲 := energySymmetries (n := n) b Λ o 1 with h𝒲def
  have h𝒲 := isNumberSymmetry_of_mem (Λ := Λ) (o := o) hl hr hU htr
  have hCC := Unitary.mem_iff.1 hCj.mem_unitary
  have hle := fun X ↦ symmetricSpace_le_massSpace (b := b) (Λ := Λ) (o := o) (u := u) (J := J)
    (Ji := a * c / 4) (q := fockSign V n) (r := r) hCC.2 X
  have h𝒞C : ∀ X, ∀ A ∈ 𝒞 X, Commute Cj A := fun X A hA ↦ by
    by_cases hX : X ∈ linkSupports Λ
    · exact ((mem_symmetricSpace hX).1 hA).2.2 Cj (Set.mem_insert _ _)
    · rw [eq_zero_of_mem_symmetricSpace hX hA]
      exact Commute.zero_right _
  -- the links at a site
  have hdl : ∀ s : E ⊕ V, (Finset.univ.filter fun e ↦ s ∈ hopSites Λ e).card ≤ d := fun s ↦ by
    refine le_trans ?_ (hd s)
    rw [← Finset.card_map (Function.Embedding.inr : E ↪ P ⊕ E)]
    refine Finset.card_le_card fun i hi ↦ ?_
    obtain ⟨e, he, rfl⟩ := Finset.mem_map.1 hi
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    change s ∈ quarkSites Λ plaq (.inr e)
    exact Finset.mem_biUnion.2 ⟨e, by simp [quarkLinks], (Finset.mem_filter.1 he).2⟩
  -- the mass
  have hmN : 0 < m * Fintype.card n := mul_pos hm0 hN
  let gM : (E ⊕ V → κ × Finset n) → ℝ := fun x ↦ ∑ v, m * defect s v x
  have hgM : ∀ x, |gM x| ≤ ∑ _v : V, m * Fintype.card n := fun x ↦ by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ ↦ ?_)
    rw [abs_of_nonneg (mul_nonneg hm0.le (defect_nonneg v x))]
    exact mul_le_mul_of_nonneg_left (defect_le v x) hm0.le
  let Mop : ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n) :=
    mulOp gM _ hgM
  have hMop : ∀ ψ x, Mop ψ x = ((∑ v, m * defect s v x : ℝ) : ℂ) * ψ x := fun ψ x ↦
    mulOp_apply _ _ _ _ _
  have hMop' : ∀ ψ x, Mop ψ x = (gM x : ℂ) * ψ x := fun ψ x ↦ mulOp_apply _ _ _ _ _
  have hrate : 0 ≤ wallRate (Fintype.card n) κ₁ :=
    (by norm_num : (0 : ℝ) ≤ 4).trans (wallRate_nonneg _ hκ₁0)
  have hUQ' := hUQ _ (isLocalSpace_massSpace_electric (Λ := Λ) (J := J) (Ji := a * c / 4)
    (q := fockSign V n) (r := r) h𝒲 hCC.1 (a * c / 4)) hle
  have hS := hE.isSmallClass_isSmallSupport (Λ := Λ) (d := d) hs hm0 fun v ↦ hdl _
  obtain ⟨Vt, vt, hVt, hVts, hVt0, hVtg, hVtw, hUM⟩ := exists_mass_family (Λ := Λ)
    (q := fockSign V n) (r := r) (κ₀ := κ₀) hE h𝒲 hCj hs hconn (exists_link_of_connected hconn)
    hm0 le_rfl (one_mul m).symm hdl hS hrate (hUQ'.mono (by rw [wallRate, hκ₁]; linarith) le_rfl)
    ⟨fun X ↦ hle X (hW.mem X), hW.nonneg, hW.column⟩ hWs
    (fun X ↦ conj_eq_of_commute hCC.2 (h𝒞C X _ (hW.mem X))) (by rwa [← hκ₁]) (σ := σ)
    (by rw [hσ, hJN]) hMop
  rw [hJN] at hVt hVtg hVtw
  rw [← hα] at hVtw
  have hσ0 : 0 ≤ σ := by rw [hσ]; positivity
  have hα0 : 0 ≤ α := by rw [hα]; positivity
  have hη0 : 0 < η := by
    have : 0 < Fintype.card (E ⊕ V) := Fintype.card_pos_iff.2 ⟨.inr (Classical.arbitrary V)⟩
    rw [hη]; positivity
  -- the hypotheses on the physical states
  set h := massEnergy (n := n) Λ o u J (a * c / 4) m s with hh
  have hM' := (MatterLattice.isFermionMatter_fock_lattice (V := V) hU).unitary
  have hfin := MatterLattice.finite_energyBox (E := E) (V := V) (m := Finset n) hb.finite
  have hbox : ∀ M, ∀ ψ ∈ F, cut (MatterLattice.energyBox E V (Finset n) ev M) ψ ∈ F := fun M ψ hψ ↦
    MatterLattice.cut_energyBox_mem_physicalSubspace hl hr hM' hT hb.casimir_eq M hψ
  have hpos : ∀ b x, 0 ≤ h b x := by
    rintro (b | v) x
    exacts [hE.nonneg b x, mul_nonneg hm0.le (defect_nonneg v x)]
  have hsumh : ∀ x, ∑ b, h b x = ∑ b, patternEnergy Λ o u J (a * c / 4) b x + gM x := fun x ↦
    Fintype.sum_sum_type _
  have hgM0 : ∀ x, 0 ≤ gM x := fun x ↦ Finset.sum_nonneg fun v _ ↦
    mul_nonneg hm0.le (defect_nonneg v x)
  let d' : (E ⊕ V → κ × Finset n) → ℝ := fun x ↦ ∑ b, h b x + ∑ v, ev (x (.inr v)).1
  have hd' : Tendsto d' cofinite atTop := by
    refine tendsto_atTop_mono (fun x ↦ ?_) (tendsto_idleEnergy (E := E) (V := V) (m := Finset n)
      (a := fun _ ↦ a) (M := fun _ _ ↦ 0) (M₁ := 0) ha (fun _ ↦ le_rfl) (by simp) hev hb.finite)
    refine add_le_add_left ?_ _
    rw [hsumh]
    refine le_trans ?_ (le_add_of_nonneg_right (hgM0 x))
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type, MatterLattice.latticeEnergy]
    simp only [Finset.sum_const_zero, add_zero]
    refine le_trans (Finset.sum_le_sum fun e _ ↦ ?_) (le_add_of_nonneg_right
      (Finset.sum_nonneg fun s _ ↦ hE.nonneg _ x))
    rw [Fintype.sum_bool, ← hm.add_eq]
    change _ ≤ u true e _ + (u false e _ + J * wallEnergy _ _ _)
    have h5 := mul_nonneg hE.pos.le (wallEnergy_nonneg
      (x (.inr (Λ.src e))).2.card_le_univ (x (.inr (Λ.dst e))).2.card_le_univ)
    linarith
  have hphase : ∀ s, ∀ ψ ∈ F, phase (fun x ↦ ∑ b, h b x) s ψ ∈ F := by
    refine fun s' ψ hψ ↦ mul_mem_physicalSubspace (phase_apply _ s') (fun g x y hxy ↦ ?_) hψ
    rw [Finset.sum_congr rfl fun b' _ ↦ (h𝒲 _ (.inr (.inl ⟨g, rfl⟩))).massEnergy_eq b' hxy]
  have hdd : ∀ x ∈ {x : E ⊕ V → κ × Finset n | ∀ v, (x (.inr v)).1 = o}, d' x = ∑ b, h b x := by
    intro x hx
    have h1 : ∑ v, ev (x (.inr v)).1 = 0 :=
      Finset.sum_eq_zero fun v _ ↦ by rw [hx v, hb.ev_vacuum]
    change _ + _ = _
    rw [h1, add_zero]
  have hgap : ∀ χ ∈ F, (∀ i, χ (pattern o fun v ↦ s v ^^ z i) = 0) →
      Summable (fun x ↦ (∑ b, h b x) * ‖χ x‖ ^ 2) →
      Δ₀ * ‖χ‖ ^ 2 ≤ ∑' x, (∑ b, h b x) * ‖χ x‖ ^ 2 := by
    intro χ hχF hχ hsum
    rw [← tsum_norm_sq, ← tsum_mul_left]
    refine ((FluxTail.summable_norm_sq χ).mul_left Δ₀).tsum_le_tsum (fun x ↦ ?_) hsum
    by_cases h0 : χ x = 0
    · rw [h0, norm_zero, zero_pow two_ne_zero, mul_zero, mul_zero]
    · exact mul_le_mul_of_nonneg_right (hΔ χ hχF x h0 fun i h1 ↦ h0 (h1 ▸ hχ i)) (sq_nonneg _)
  have hinj : Function.Injective fun i ↦
      (pattern o fun v ↦ s v ^^ z i : E ⊕ V → κ × Finset n) := by
    intro i i' hii
    refine hz ?_
    obtain ⟨v⟩ : Nonempty V := inferInstance
    have h1 := congrArg Prod.snd (congrFun hii (.inr v))
    have h2 := (fill_inj (n := n)).1 h1
    revert h2
    cases s v <;> cases z i <;> cases z i' <;> simp
  have henergy : ∀ i, ∑ b', h b' (pattern o fun v ↦ s v ^^ z i) ≤ m₀ := fun i ↦ by
    rw [hsumh, Finset.sum_eq_zero fun b' _ ↦
      hE.pattern_eq_zero (fun e ↦ by rw [hs, Bool.not_xor]) b', zero_add]
    cases hzi : z i
    · simp only [Bool.xor_false]
      refine (le_of_eq (Finset.sum_eq_zero fun v _ ↦ ?_)).trans hm₀
      rw [defect_pattern, mul_zero]
    · simp only [Bool.xor_true]
      refine (le_of_eq ?_).trans (hzm i hzi)
      change ∑ v, m * defect s v _ = _
      simp only [defect_pattern_not, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring
  obtain ⟨Ψ, En, E₀, U₂, hΨ, hQ₂, hU₂, hU₂F, hen⟩ := H (ι := ι₀)
    (p := fun i ↦ pattern o fun v ↦ s v ^^ z i) (F := F)
    (d' := d') (S := {x | ∀ v, (x (.inr v)).1 = o}) (η := η)
    (D := MatterLattice.energyBox E V (Finset n) ev) (m := m₀) (Δ₀ := Δ₀) hj0 hmN Fintype.card_pos
    massSupport_nonempty (hE.isVacuumSpace (q := fockSign V n) (r := r) h𝒲 hCj hs hconn hm0)
    (by
      have h1 := hE.isVacuumPair (Λ := Λ) hs hm0 le_rfl (d := d) (fun v ↦ hdl _) hS
      rwa [hJN, one_mul] at h1)
    (by
      have h1 := hCj.isExchange (Λ := Λ) (q := fockSign V n) (r := r) (𝒲 := 𝒲)
        (Sm := IsSmallSupport n J m) hE hs hm0 zero_le_one
      rwa [one_mul] at h1) hVt hVts hVt0 hVtg hVtw hα0 hαw hη0
    (.inl (le_of_eq (by rw [hη]; ring))) hinj hm₀
    (by simpa only [massWeight_one, one_mul] using henergy) isClosed_physicalSubspace
    (fun _ ↦ ketL2_pattern_mem_physicalSubspace hl hr hU hdet hb.vacuum _)
    (fun X A hA ψ hψ ↦ massSpace_apply_mem_physicalSubspace hl hr hU hA hψ)
    (by simpa only [massWeight_one, one_mul] using hphase) hd'
    (by simpa only [massWeight_one, one_mul] using hdd)
    (fun ψ hψ x hx ↦ apply_eq_zero_of_idle _ _ hψ hx) hfin
    MatterLattice.monotone_energyBox (MatterLattice.exists_mem_energyBox hev)
    (by simpa only [massWeight_one, one_mul] using hgap) hηΔ
  simp only [massWeight_one, one_mul] at hΨ hen
  -- `U` and its inverse preserve the physical states
  have h𝒞F : ∀ X, ∀ O ∈ 𝒞 X, ∀ ψ ∈ F, O ψ ∈ F := fun X O hO ψ hψ ↦
    massSpace_apply_mem_physicalSubspace hl hr hU (hle X hO) hψ
  have hUF1 : ∀ ψ ∈ F, U ψ ∈ F := hUF F isClosed_physicalSubspace h𝒞F
  have hspace := isPatternSpace_electric (Λ := Λ) (J := J) (Ji := a * c / 4)
    (isEnergySymmetry_of_mem (Λ := Λ) hl hr hU htr hCj) (a * c / 4) (fockSign V n) r
  have hUF2 : ∀ ψ ∈ F, star U ψ ∈ F := fun ψ hψ ↦
    star_mem_of_forall_mem isClosed_physicalSubspace
      (hUF Fᗮ F.isClosed_orthogonal fun X O hO ψ hψ ↦ by
        rw [Submodule.mem_orthogonal]
        intro φ hφ
        have h2 := (Submodule.mem_orthogonal _ _).1 hψ _
          (h𝒞F X _ (hspace.star_mem X O hO) φ hφ)
        rwa [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left] at h2) hψ
  -- the original Hamiltonian
  have hUeq' : IsEquivalent (fun x ↦ ∑ b, patternEnergy Λ o u 0 (a * c / 4) b x) U
      (Mop + ∑ i, quarkTerm b Λ plaq β t r i) (Mop + ∑ X, Vt X + Q) := by
    refine cast (congrArg _ ?_) (hUeq.add Mop)
    rw [← add_assoc, hUM]
  have h1 := (hΨ.of_diagonal_add (d := fun x ↦ ∑ b, patternEnergy Λ o u 0 (a * c / 4) b x)
    (Q := Mop + ∑ X, Vt X + Q) (E' := E') fun ψ x ↦ by
      change Mop ψ x + (∑ X, Vt X) ψ x + Q ψ x = _
      rw [hQx, hMop', hsumh]
      push_cast
      ring).of_isEquivalent hUeq' hUF1 hUF2 hfin MatterLattice.monotone_energyBox
        (MatterLattice.exists_mem_energyBox hev) hbox
  have h2 := h1.of_diagonal_add
    (d := fun x ↦ ∑ b, patternEnergy Λ o u 0 (a * c / 4) b x + gM x)
    (Q := ∑ i, quarkTerm b Λ plaq β t r i) (E' := 0) fun ψ x ↦ by
      change _ = _ + (Mop ψ x + (∑ i, quarkTerm b Λ plaq β t r i) ψ x)
      rw [hMop']
      push_cast
      ring
  have h3 := h2.congr_diagonal
    (d' := MatterLattice.latticeEnergy ev (fun _ ↦ a) (staggeredEnergy n m s)) fun ψ hψ x hx ↦ by
      have h4 : ∀ s, patternEnergy Λ o u 0 (a * c / 4) (.inr s) x = 0 := fun s ↦
        ite_eq_left (by_contra fun h0 ↦ hx (hψ.2 x s h0))
      rw [Fintype.sum_sum_type, Finset.sum_eq_zero (s := (Finset.univ : Finset (E ⊕ V)))
        (fun s _ ↦ h4 s), add_zero, Fintype.sum_prod_type, MatterLattice.latticeEnergy]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun e _ ↦ ?_)
        (Finset.sum_congr rfl fun v _ ↦ by rw [defect, staggeredEnergy])
      rw [Fintype.sum_bool, ← hm.add_eq]
      change u true e _ + (u false e _ + 0 * _) = _
      ring
  refine ⟨_, _, _, h3, fun D₀ ρ τ hD₀ hρ hτ ↦ ?_⟩
  have hBα : 0 < 1 - B * α := by linarith [mul_le_mul_of_nonneg_left hαw hB]
  have hBα0 : 0 ≤ B * α := mul_nonneg hB hα0
  have hp0 : 0 < (1 + B * α) * m₀ + 2 * η := by positivity
  have hD₀0 : 0 ≤ D₀ := by rw [hD₀]; positivity
  have hρ0 : 0 ≤ ρ := by rw [hρ]; positivity
  have hΔ₀ : 0 < Δ₀ := pos_of_mul_pos_right (hp0.trans hηΔ) hBα.le
  rw [← hτ] at hτ0 hUN hUQ
  have hlowen : ∀ χ ∈ Submodule.span ℂ (Set.range Ψ), ‖χ‖ = 1 →
      Summable (fun x ↦ (∑ b, h b x) * ‖U₂ χ x‖ ^ 2) ∧
        ∑' x, (∑ b, h b x) * ‖U₂ χ x‖ ^ 2 ≤ D₀ := fun χ hχ hχ1 ↦ by
    obtain ⟨hsum, hle₀⟩ := hen χ hχ
    rw [hχ1, one_pow, mul_one] at hle₀
    rw [hD₀]
    exact ⟨hsum, (le_div_iff₀' hBα).2 hle₀⟩
  have hUu := Unitary.mem_iff.1 hUeq.mem_unitary
  have hUnorm := norm_star_apply (U := U) hUu.2
  have hSF : Submodule.span ℂ (Set.range Ψ) ≤ F :=
    Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact hΨ.mem i)
  refine ⟨fun φ hφ hφ1 e ↦ ?_, fun i₀ ↦ ?_⟩
  · rw [span_range_apply] at hφ
    obtain ⟨χ, hχ, rfl⟩ := hφ
    have hχ1 : ‖χ‖ = 1 := (hUnorm χ).symm.trans hφ1
    obtain ⟨hsum, hle₀⟩ := hlowen χ hχ hχ1
    have hrate' : 0 < wallRate (Fintype.card n) κ₁ - 4 := by
      rw [wallRate]
      have : 0 < κ₁ := by rw [hκ₁]; positivity
      linarith
    refine tsum_electric_le (J := J) hJ0.le hm.pos.le hm.pos hm.nonneg
      (fun e k ↦ hm.add_eq e k) ha hev hrate hrate' (by positivity)
      (hUQ.isQuasiLocal hspace.toIsLocalSpace)
      (fun X O hO D' g hD' ↦ hspace.diagonal_mul X O hO D' g hD')
      (one_mem_symmetricSpace_hopSites e) hχ1 hρ0 fun b' ↦ ?_
    have h5 := hE.tsum_patternEnergy_le (q := fockSign V n) (r := r) h𝒲 hCj hs hconn hm0 hκ.le
      (half_pos hκ) hBα0 hU₂ (by rw [hJN]; exact hQ₂) hχ1 hsum hle₀ b'
    rw [hJN, ← hρ] at h5
    exact h5
  · obtain ⟨χ, hχ, hχ1, hχ0⟩ := exists_unit_mem_span hΨ.orthonormal U₂
      (fun i ↦ (pattern o fun v ↦ s v ^^ z i : E ⊕ V → κ × Finset n)) i₀
    obtain ⟨hsum, hle₀⟩ := hlowen χ hχ hχ1
    refine ⟨star U χ, ?_, (hUnorm χ).trans hχ1, fun v₀ ↦ ?_⟩
    · rw [span_range_apply]
      exact ⟨χ, hχ, rfl⟩
    have h5 := hE.tsum_defect_le (q := fockSign V n) (r := r) h𝒲 hCj hs hconn hm0 hκ.le
      (half_pos hκ) hBα0 (by positivity) hU₂ (by rw [hJN]; exact hQ₂) hUeq.mem_unitary hUN hχ1 hsum
      hle₀ hΔ₀ (z i₀) (fun x hx hxp ↦ hΔ _ (hU₂F _ (hSF hχ)) x hx fun i' ↦ by
        by_cases hi : i' = i₀
        · rw [hi]; exact hxp
        · rintro rfl
          exact hx (hχ0 i' hi)) v₀
    rw [hJN] at h5
    exact h5

end YangMills

end LGT

end
