/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.MassiveVacuum
import LGTLean.Reduction.FalseVacuumTerms
import LGTLean.Reduction.SubspaceGroundEnergy

/-!
# The false vacuum of staggered quarks with a small mass at strong coupling

Let `H` be the Hamiltonian of a lattice gauge theory with one species of staggered fermions of a
small mass `m > 0` at strong coupling, on a finite connected lattice with two colours. The filling
of the sublattices that the mass does not prefer has an energy of the order of `m N |V|` above the
ground state, which is large in a large volume.

`LGT.YangMills.IsLinkBasis.exists_falseVacuum_of_isQuarkModel_mass`: **there is a gauge-invariant
state `Φ` with the wrong filling at every vertex that is an eigenvector of `H` up to local terms
which are exponentially small in the number of the sites of the largest small sets**. These are the
regions in which the energy of the walls outweighs the mass
(`LGT.YangMills.MatterSites.IsSmallClass`). The norm of the
sum of these terms grows with the volume, but their commutator with a local operator does not.
-/

open Filter ManyBody MeasureTheory Topology LGT.FluxTail LGT.LocalCutoff LGT.PatternGap
  LGT.ProductVacuum LGT.UniformTrotter
open scoped lp InnerProductSpace TensorProduct

noncomputable section

namespace LGT

namespace YangMills

open MatterSites RepFunctions GaugeSystem

/-- The equation of the state in the original frame. -/
private theorem eigen_transport {X : Type*} {d₀ g e : X → ℝ} {χ : ℓ²(X, ℂ)}
    {U Mop T V Q R : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} {E₂ E' : ℝ}
    (hU : IsEquivalent d₀ U (Mop + T) (Mop + V + Q)) (hM : ∀ ψ x, Mop ψ x = (g x : ℂ) * ψ x)
    (hQ : ∀ ψ x, Q ψ x = ((e x - d₀ x + E' : ℝ) : ℂ) * ψ x)
    (h : ∀ x, ((e x + g x : ℝ) : ℂ) * χ x + V χ x = E₂ * χ x + R χ x) (x : X) :
    ((d₀ x + g x : ℝ) : ℂ) * star U χ x + T (star U χ) x =
      ((E₂ + E' : ℝ) : ℂ) * star U χ x + star U (R χ) x := by
  have h1 := hU.star_apply (χ := χ) (ξ := (E₂ : ℂ) • χ + R χ - V χ - Q χ + (E' : ℂ) • χ - Mop χ)
    (fun y ↦ by
      have h2 := h y
      change (E₂ : ℂ) * χ y + R χ y - V χ y - Q χ y + (E' : ℂ) * χ y - Mop χ y = _
      rw [hQ, hM]
      push_cast at h2 ⊢
      linear_combination -h2) x
  have h4 : (E₂ : ℂ) • χ + R χ - V χ - Q χ + (E' : ℂ) • χ - Mop χ + (Mop + V + Q) χ =
      ((E₂ + E' : ℝ) : ℂ) • χ + R χ := by
    change _ + (Mop χ + V χ + Q χ) = _
    push_cast
    rw [add_smul]
    abel
  rw [h4, map_add, map_smul] at h1
  change _ + (Mop (star U χ) x + T (star U χ) x) =
    ((E₂ + E' : ℝ) : ℂ) * star U χ x + star U (R χ) x at h1
  rw [hM] at h1
  rw [← h1]
  push_cast
  ring

/-- The mean of a function in a configuration. -/
private theorem hasSum_mul_ketL2 {X : Type*} (p : X) (g : X → ℝ) :
    HasSum (fun x ↦ g x * ‖(ketL2 p : ℓ²(X, ℂ)) x‖ ^ 2) (g p) := by
  classical
  have h1 := hasSum_single (f := fun x ↦ g x * ‖(ketL2 p : ℓ²(X, ℂ)) x‖ ^ 2) p fun x hx ↦ by
    rw [ketL2_apply, ite_eq_right hx, norm_zero, zero_pow two_ne_zero, mul_zero]
  simpa [ketL2_apply] using h1

/-- The energies of the false vacuum. -/
private theorem massEnergy_pattern_not_le {n κ V E : Type*} [Fintype n] [Nonempty n]
    [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] {Λ : Lattice V E} {o : κ}
    {u : Bool → E → κ → ℝ} {J Ji Je m : ℝ} {s : V → Bool} (hE : IsPatternEnergy n o u J Ji Je)
    (hs : ∀ e, s (Λ.dst e) = !s (Λ.src e)) (hm : 0 ≤ m) (b' : (E × Bool ⊕ (E ⊕ V)) ⊕ V) :
    massEnergy (n := n) Λ o u J Ji m s b' (pattern o fun v ↦ !s v) ≤ m * Fintype.card n := by
  rcases b' with b' | v₀
  · exact (hE.massLabel_pattern_not_inl hs b').trans_le (by positivity)
  · change m * defect s v₀ _ ≤ _
    rw [defect_pattern_not]

/-- The commutator with the terms in the original frame. -/
private theorem norm_commutator_transport {V E κ : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    [DecidableEq E] {n : Type*} [Fintype n]
    {𝒞 𝒞₁ : Finset (E ⊕ V) →
      Submodule ℂ (ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n))}
    {U U₂ : ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n)}
    {G : Finset (E ⊕ V) → ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n)}
    {c r₁ r₂ γ : ℝ} (hU : HasLocalInverse 𝒞₁ c 4 r₁ U)
    (h𝒞 : IsLocalSpace (B := Empty) noEnergy noSupport 𝒞) (hle : ∀ X, 𝒞₁ X ≤ 𝒞 X) (hc : 5 ≤ c)
    (hU₂ : ∀ ρ : ℝ, 40 / 4 ≤ ρ → ρ ≤ 20 → IsNormLocal 𝒞 ρ (ρ - 40 / 4) r₂ (star U₂)) (hr₂ : 0 ≤ r₂)
    (hγ : 0 ≤ γ) (hG : ∀ X, G X ∈ 𝒞 X) (hGs : ∀ X, IsSelfAdjoint (G X))
    (hGw : HasWeight 15 (fun X ↦ ‖G X‖) γ) {Z : Finset (E ⊕ V)}
    {A : ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n)}
    (hA : ∀ X, ¬(X ∩ Z).Nonempty → ∀ O ∈ 𝒞 X, Commute O A) :
    ‖star U * star U₂ * (∑ X, G X) * star (star U * star U₂) * A -
        A * (star U * star U₂ * (∑ X, G X) * star (star U * star U₂))‖ ≤
      2 * ((1 + (r₂ + r₁ * (1 + r₂))) * γ) * Z.card * ‖A‖ := by
  have h1 := hU₂ 15 (by norm_num) (by norm_num)
  rw [show (15 : ℝ) - 40 / 4 = 5 by norm_num] at h1
  have h2 := hU _ h𝒞 hle 5 (by norm_num) hc
  rw [show (5 : ℝ) - 4 = 1 by norm_num] at h2
  have h3 : IsNormLocal 𝒞 15 1 (r₂ + r₁ * (1 + r₂)) (star U * star U₂) :=
    IsQuasiLocal.mul h2 h1 (by norm_num) (by norm_num) hr₂
  exact h3.norm_commutator_le (by norm_num) zero_le_one hγ hG hGs hGw hA

/-- The two transformations and the false vacuum in the second frame. -/
private theorem IsLinkBasis.exists_falseVacuum_frames {G : Type*} [Group G] {n : Type*}
    [Fintype n] [LinearOrder n] [Nonempty n] {D : G →* Matrix n n ℂ} {κ ι : Type*} [Fintype ι]
    [DecidableEq ι] [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G] {μ : Measure G} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    [μ.IsOpenPosMeasure] {hD : Continuous D} {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ}
    {T : ι → lieAlgebra D} (hT : IsColourBasis T) {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ}
    {o : κ} {c : ℝ} (hc : 0 < c) (hb : IsLinkBasis μ hD hU T b ev o c)
    (hdet : ∀ g, (D g).det = 1) {f : κ → ℕ} (hUl : IsUnitaryLink b f (linkU D) (linkUrev D))
    {M : ℕ} {u₀ : κ → ℝ} (hu : IsFluxLabel b ev o c M u₀) (hM : 1 ≤ M)
    (hQ : (gaugeLink D).IsFluxFree (constProj μ hD)) (d : ℕ) :
    ∃ w₀ B : ℝ, 0 < w₀ ∧ 0 ≤ B ∧ ∀ {V E P : Type*} [DecidableEq V]
      [DecidableEq E] [Fintype V] [Fintype E] [Fintype P] [Nontrivial V] {Λ : Lattice V E}
      {plaq : P → Σ x : V, Λ.Path x x} {β : P → ℂ} {t : E → ℂ} {s : V → Bool}
      {u : Bool → E → κ → ℝ} {J j a C θ K η w σ α m g m' κ₁ : ℝ} {k ν : ℕ}
      {Sm : Finset (E ⊕ V) → Prop}
      {Cj : ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n)} (r : V ↪ ℕ),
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
      κ₁ = 40 + 2 * Real.log ((Fintype.card n + 1 : ℕ) : ℝ) →
      wallConstant (Fintype.card n) M k d c C K κ₁ * θ ≤ w * a → w ≤ 1 →
      J = Fintype.card n * θ ^ 2 / (a * C) → j = θ ^ 2 / (a * C) → j ≤ a * c / 4 → 0 < m →
      σ = 1100 * (termConstant (Fintype.card n) M k d c K κ₁ * (θ / a)) *
        (2 * d * Real.exp (wallRate (Fintype.card n) κ₁ * 3) * (m * Fintype.card n)) / j →
      α = w + σ + 3 * (σ * j / (m * Fintype.card n)) → α ≤ w₀ →
      m * Fintype.card n ≤ j → 1 ≤ g → 0 < m' → m = g * m' →
      IsSmallClass Λ o u J (a * c / 4) s n (1 / (4 * (d + 1))) g m' Sm →
      (∀ X, Sm X → ∃ v : V, (.inr v : E ⊕ V) ∉ X) →
      (∀ X : Finset (E ⊕ V), X.card < ν → Sm X) → 0 < η →
      letI := rankOrder r
      letI 𝒞 := symmetricSpace (patternEnergy Λ o u J (a * c / 4)) (patternSupport Λ)
          (vertexParity (E := E) (κ := κ) (fockSign V n) ∅) vertexRel (linkSupports Λ)
            (energySymmetries b Λ o Cj)
      letI 𝒟 := massSpace Λ o u J (a * c / 4) (fockSign V n) r (energySymmetries b Λ o 1) Cj
      letI F := physicalSubspace b (FermionFock.basis n) Λ (fun _ : V ↦ FermionFock.matter D) o ∅
      letI τ := termConstant (Fintype.card n) M k d c K κ₁ * (θ / a)
      ∃ (U U₂ Mop VT Q W₂ : ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n))
        (G : Finset (E ⊕ V) →
          ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n)) (E₂ E' : ℝ),
        (IsEquivalent (fun x ↦ ∑ b, patternEnergy Λ o u 0 (a * c / 4) b x) U
          (Mop + ∑ i, quarkTerm b Λ plaq β t r i) (Mop + VT + Q) ∧
        (∀ ψ x, Mop ψ x = ((∑ v, m * defect s v x : ℝ) : ℂ) * ψ x) ∧
        (∀ ψ x, Q ψ x = ((∑ b, patternEnergy Λ o u J (a * c / 4) b x -
          ∑ b, patternEnergy Λ o u 0 (a * c / 4) b x + E' : ℝ) : ℂ) * ψ x) ∧
        (∀ ψ ∈ F, star U ψ ∈ F) ∧
        IsQuasiLocalAbove (patternEnergy Λ o u 0 (a * c / 4)) (patternSupport Λ) (a * c / 4) 𝒞
          (wallRate (Fintype.card n) κ₁) (wallRate (Fintype.card n) κ₁ - 4) (1100 * τ) U ∧
        IsNearlyLocal 𝒞 (8 * τ) U ∧
        HasLocalInverse 𝒞 (wallRate (Fintype.card n) κ₁ - 4) 4 (1100 * τ) U) ∧
        U₂ ∈ unitary (ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n)) ∧
        (∀ ψ ∈ F, star U₂ ψ ∈ F) ∧ (∀ X, G X ∈ 𝒟 X) ∧ (∀ X, IsSelfAdjoint (G X)) ∧
        HasWeight 15 (fun X ↦ ‖G X‖) (B * α * j * Real.exp (-(5 * ν))) ∧ ‖W₂‖ ≤ η ∧
        (∀ x, (∑ b, massEnergy Λ o u J (a * c / 4) m s b x : ℝ) *
            star U₂ (ketL2 (pattern o fun v ↦ !s v)) x +
            VT (star U₂ (ketL2 (pattern o fun v ↦ !s v))) x =
          E₂ * star U₂ (ketL2 (pattern o fun v ↦ !s v)) x +
            (star U₂ * (∑ X, G X + W₂) * U₂) (star U₂ (ketL2 (pattern o fun v ↦ !s v))) x) ∧
        IsQuasiLocal (massEnergy Λ o u J (a * c / 4) m' s) (massSupport Λ) j 𝒟 40 20 (B * α) U₂ ∧
        (∀ ρ : ℝ, 40 / 4 ≤ ρ → ρ ≤ 20 → IsNormLocal 𝒟 ρ (ρ - 40 / 4) (B * α) (star U₂)) ∧
        0 ≤ α ∧ 0 ≤ τ ∧ (∀ X, 𝒞 X ≤ 𝒟 X) := by
  have hκ : (0 : ℝ) < 40 := by norm_num
  have hθ₀ : (0 : ℝ) < 1 / (4 * (d + 1)) := by positivity
  have hθ₁ : (1 / (4 * (d + 1)) : ℝ) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
  obtain ⟨w₀, B, hw₀, hB, H⟩ := exists_falseVacuum hκ hθ₀ hθ₁
  refine ⟨w₀, B, hw₀, hB, ?_⟩
  intro V E P _ _ _ _ _ _ Λ plaq β t s u J j a C θ K η w σ α m g m' κ₁ k ν Sm Cj r hm hut
    htr hs hconn hp hCj hCt ha hθ ht hβ hK hk hd hκ₁ hwall hw1 hJ hj hje hm0 hσ hα hαw hmj hg hm'
    hgm hS hSV hν hη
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
  obtain ⟨U, Q, W, v, E', hW, hWs, hWw, hUeq, hQx, hUF, hUQ, hUN, -, hUI⟩ :=
    hm.exists_wall_form_of_le (Ji := a * c / 4) hb hc hUl r hu hM hut htr hQ hne hp hCj hCt ha hθ ht
      hβ hK le_rfl hk hd hκ₁0 hw1 hwall
  rw [← hJ] at hW hQx hUF hUQ hUN hUI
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
  obtain ⟨Vt, vt, hVt, hVts, hVt0, hVtg, hVtw, hUM⟩ := exists_mass_family (Λ := Λ)
    (q := fockSign V n) (r := r) (κ₀ := 40) hE h𝒲 hCj hs hconn (exists_link_of_connected hconn)
    hm' hg hgm hdl hS hrate (hUQ'.mono (by rw [wallRate, hκ₁]; linarith) le_rfl)
    ⟨fun X ↦ hle X (hW.mem X), hW.nonneg, hW.column⟩ hWs
    (fun X ↦ conj_eq_of_commute hCC.2 (h𝒞C X _ (hW.mem X))) (by rwa [← hκ₁]) (σ := σ)
    (by rw [hσ, hJN]) hMop
  rw [hJN] at hVt hVtg hVtw
  rw [← hα] at hVtw
  have hσ0 : 0 ≤ σ := by rw [hσ]; positivity
  have hα0 : 0 ≤ α := by rw [hα]; positivity
  -- the false vacuum in the second frame
  have hm'm : m' ≤ m := by rw [hgm]; exact le_mul_of_one_le_left hm'.le hg
  have hg0 : 0 ≤ g := zero_le_one.trans hg
  obtain ⟨U₂, W₂, E₂, G, hU₂, hU₂F, hG, hGs, hGw, hW₂, heq, hQ₂, hN₂⟩ := H
    (n₀ := Fintype.card (E ⊕ V) + 1) (n := ν) (η := η) hj0 hmN (Nat.succ_pos _)
    massSupport_nonempty (hE.isVacuumSpace_of_isSmallClass (q := fockSign V n) (r := r) h𝒲 hCj hs
      hconn hm' hg0 hS fun X hX _ ↦ hSV X hX)
    (by
      have h1 := hE.isVacuumPair (Λ := Λ) hs hm' hg (d := d) (fun v ↦ hdl _) hS
      rwa [hJN, ← hgm] at h1)
    (by
      have h1 := hCj.isExchange (Λ := Λ) (q := fockSign V n) (r := r) (𝒲 := 𝒲) (Sm := Sm) hE hs
        hm' hg0
      rwa [← hgm] at h1) hVt hVts hVt0 hVtg hVtw hα0 hαw hη
    (.inr fun X hX _ ↦ absurd (Finset.card_le_univ X) (Nat.not_le.2 hX))
    (fun X ↦ by
      rw [hE.labelEnergy_pattern_not hs hm'.le]
      have h1 : ((supportVertices X).card : ℝ) ≤ X.card := by
        exact_mod_cast card_supportVertices_le X
      exact mul_le_mul ((mul_le_mul_of_nonneg_right hm'm hN.le).trans hmj) h1 (Nat.cast_nonneg _)
        hj0.le)
    hν
  simp only [massWeight_mul, ← hgm] at heq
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
  have hvac := hE.isVacuumSpace (Λ := Λ) (q := fockSign V n) (r := r) h𝒲 hCj hs hconn hm'
  rw [show (40 : ℝ) / 2 = 20 by norm_num] at hQ₂ hN₂
  rw [show 3 * (40 : ℝ) / 8 = 15 by norm_num, show (40 : ℝ) / 8 = 5 by norm_num] at hGw
  have hUeq' : IsEquivalent (fun x ↦ ∑ b, patternEnergy Λ o u 0 (a * c / 4) b x) U
      (Mop + ∑ i, quarkTerm b Λ plaq β t r i) (Mop + ∑ X, Vt X + Q) := by
    refine cast (congrArg _ ?_) (hUeq.add Mop)
    rw [← add_assoc, hUM]
  exact ⟨U, U₂, Mop, _, Q, W₂, G, E₂, E', ⟨hUeq', hMop, hQx, hUF2, hUQ, hUN, hUI⟩, hU₂,
    star_apply_mem_of_forall hvac.star_mem hU₂F isClosed_physicalSubspace
      fun X A hA ψ hψ ↦ massSpace_apply_mem_physicalSubspace hl hr hU hA hψ,
    hG, hGs, hGw, hW₂, heq, hQ₂, hN₂, hα0, hτ0, hle⟩

/-- **The false vacuum of quarks with a small mass**, with explicit bounds. The Hamiltonian, the
lattice and the sizes are as in `LGT.YangMills.IsLinkBasis.exists_lowStates_of_isQuarkModel_mass`
for the rate `κ₀ = 40`. Let `j` be the energy of a wall and let `m N ≤ j`. Let `Sm` be small sets in
the sense of `LGT.YangMills.MatterSites.IsSmallClass`, which do not contain all vertices, and let
all sets with fewer than `ν` sites be small. For every `η > 0` there are a gauge-invariant unit
vector `Φ`, a number `E₀`, a self-adjoint operator `D` and an operator `W` with `‖W‖ ≤ η` such that

* `H Φ = E₀ Φ + (D + W) Φ`;
* `‖[D, A]‖ ≤ 2 (1 + r) B α j e^{-5 ν} |Z| ‖A‖` for every operator `A` that commutes with the local
  gauge-invariant operators of all sets that do not meet `Z`, where
  `r = B α + 1100 τ (1 + B α)`;
* the mean of the number of the fermions or holes at a vertex that the filling opposite to `s` does
  not have, divided by `N`, is at most `B α e^{120} (4 m N / (20 j) + 1) + 8 τ`;
* the electric energy of every link has an explicit bound that does not depend on the lattice. -/
theorem IsLinkBasis.exists_falseVacuum_of_isQuarkModel_mass {G : Type*} [Group G] {n : Type*}
    [Fintype n] [LinearOrder n] [Nonempty n] {D : G →* Matrix n n ℂ} {κ ι : Type*} [Fintype ι]
    [DecidableEq ι] [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G] {μ : Measure G} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    [μ.IsOpenPosMeasure] {hD : Continuous D} {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ}
    {T : ι → lieAlgebra D} (hT : IsColourBasis T) {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ}
    {o : κ} {c : ℝ} (hc : 0 < c) (hb : IsLinkBasis μ hD hU T b ev o c)
    (hdet : ∀ g, (D g).det = 1) {f : κ → ℕ} (hUl : IsUnitaryLink b f (linkU D) (linkUrev D))
    {M : ℕ} {u₀ : κ → ℝ} (hu : IsFluxLabel b ev o c M u₀) (hM : 1 ≤ M)
    (hQ : (gaugeLink D).IsFluxFree (constProj μ hD)) (d : ℕ) :
    ∃ w₀ B : ℝ, 0 < w₀ ∧ 0 ≤ B ∧ ∀ {V E P : Type*} [DecidableEq V]
      [DecidableEq E] [Fintype V] [Fintype E] [Fintype P] [Nontrivial V] {Λ : Lattice V E}
      {plaq : P → Σ x : V, Λ.Path x x} {β : P → ℂ} {t : E → ℂ} {s : V → Bool}
      {u : Bool → E → κ → ℝ} {J j a C θ K η w σ α m g m' κ₁ : ℝ} {k ν : ℕ}
      {Sm : Finset (E ⊕ V) → Prop}
      {Cj : ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n)} (r : V ↪ ℕ),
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
      κ₁ = 40 + 2 * Real.log ((Fintype.card n + 1 : ℕ) : ℝ) →
      wallConstant (Fintype.card n) M k d c C K κ₁ * θ ≤ w * a → w ≤ 1 →
      J = Fintype.card n * θ ^ 2 / (a * C) → j = θ ^ 2 / (a * C) → j ≤ a * c / 4 → 0 < m →
      σ = 1100 * (termConstant (Fintype.card n) M k d c K κ₁ * (θ / a)) *
        (2 * d * Real.exp (wallRate (Fintype.card n) κ₁ * 3) * (m * Fintype.card n)) / j →
      α = w + σ + 3 * (σ * j / (m * Fintype.card n)) → α ≤ w₀ →
      m * Fintype.card n ≤ j → 1 ≤ g → 0 < m' → m = g * m' →
      IsSmallClass Λ o u J (a * c / 4) s n (1 / (4 * (d + 1))) g m' Sm →
      (∀ X, Sm X → ∃ v : V, (.inr v : E ⊕ V) ∉ X) →
      (∀ X : Finset (E ⊕ V), X.card < ν → Sm X) → 0 < η →
      ∀ ρ τ, ρ = 12 * (m * Fintype.card n) +
          B * α * Real.exp (40 * 3) * (4 * (m * Fintype.card n) / 20 + j) →
        τ = termConstant (Fintype.card n) M k d c K κ₁ * (θ / a) →
      ∃ (Φ : ConfigL2 (E ⊕ V) (κ × Finset n))
        (D' W : ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n)) (E₀ : ℝ),
        Φ ∈ physicalSubspace b (FermionFock.basis n) Λ (fun _ : V ↦ FermionFock.matter D) o ∅ ∧
        ‖Φ‖ = 1 ∧ IsSelfAdjoint D' ∧ ‖W‖ ≤ η ∧
        (∀ x, MatterLattice.latticeEnergy ev (fun _ ↦ a) (staggeredEnergy n m s) x * Φ x +
          (∑ i, quarkTerm b Λ plaq β t r i) Φ x = E₀ * Φ x + (D' + W) Φ x) ∧
        (∀ (Z : Finset (E ⊕ V))
          (A : ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n)),
          (∀ X, ¬(X ∩ Z).Nonempty → ∀ O ∈ massSpace Λ o u J (a * c / 4) (fockSign V n) r
            (energySymmetries b Λ o 1) Cj X, Commute O A) →
          ‖D' * A - A * D'‖ ≤ 2 * ((1 + (B * α + 1100 * τ * (1 + B * α))) *
            (B * α * j * Real.exp (-(5 * ν)))) * Z.card * ‖A‖) ∧
        (∀ v, ∑' x, defect (fun v ↦ !s v) v x / Fintype.card n * ‖Φ x‖ ^ 2 ≤
          B * α * Real.exp (40 * 3) * (4 * (m * Fintype.card n) / (20 * j) + 1) + 8 * τ) ∧
        ∀ e, Summable (fun x : E ⊕ V → κ × Finset n ↦ ev (x (.inl e)).1 * ‖Φ x‖ ^ 2) ∧
          a * ∑' x : E ⊕ V → κ × Finset n, ev (x (.inl e)).1 * ‖Φ x‖ ^ 2 ≤
            9 * ρ + 1100 * τ * Real.exp (wallRate (Fintype.card n) κ₁ * 3) *
              (3 * ρ / (wallRate (Fintype.card n) κ₁ - 4) + a * c / 4) := by
  obtain ⟨w₀, B, hw₀, hB, H⟩ := hb.exists_falseVacuum_frames hT hc hdet hUl hu hM hQ d
  refine ⟨w₀, B, hw₀, hB, ?_⟩
  intro V E P _ _ _ _ _ _ Λ plaq β t s u J j a C θ K η w σ α m g m' κ₁ k ν Sm Cj r hm hut
    htr hs hconn hp hCj hCt ha hθ ht hβ hK hk hd hκ₁ hwall hw1 hJ hj hje hm0 hσ hα hαw hmj hg hm'
    hgm hS hSV hν hη
    ρ τ hρ hτ
  obtain ⟨U, U₂, Mop, VT, Q, W₂, G, E₂, E', ⟨hUeq, hMop, hQx, hUF2, hUQ, hUN, hUI⟩, hU₂, hU₂F, hG,
    hGs, hGw, hW₂, heq, hQ₂, hN₂, hα0, hτ0, hle⟩ := H r hm hut htr hs hconn hp hCj hCt ha hθ ht hβ
      hK hk hd hκ₁ hwall hw1 hJ hj hje hm0 hσ hα hαw hmj hg hm'
    hgm hS hSV hν hη
  classical
  let _ := rankOrder r
  rw [← hτ] at hτ0 hUN hUQ hUI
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
  have hL0 : 0 ≤ Real.log ((Fintype.card n + 1 : ℕ) : ℝ) := Real.log_natCast_nonneg _
  have hκ : (0 : ℝ) < 40 := by norm_num
  have hmN : 0 < m * Fintype.card n := mul_pos hm0 hN
  have h𝒲 := isNumberSymmetry_of_mem (Λ := Λ) (o := o) hl hr hU htr
  have hBα0 : 0 ≤ B * α := mul_nonneg hB hα0
  have hρ0 : 0 ≤ ρ := by rw [hρ]; positivity
  have hrate' : 0 < wallRate (Fintype.card n) κ₁ - 4 := by
    rw [wallRate]
    have : 0 < κ₁ := by rw [hκ₁]; positivity
    linarith
  have hrate : 0 ≤ wallRate (Fintype.card n) κ₁ := by linarith
  have hspace := isPatternSpace_electric (Λ := Λ) (J := J) (Ji := a * c / 4)
    (isEnergySymmetry_of_mem (Λ := Λ) hl hr hU htr hCj) (a * c / 4) (fockSign V n) r
  have hvac := hE.isVacuumSpace (Λ := Λ) (q := fockSign V n) (r := r) h𝒲 hCj hs hconn hm0
  set p : E ⊕ V → κ × Finset n := pattern o fun v ↦ !s v with hpdef
  set χ := star U₂ (ketL2 p) with hχ
  have hUu := Unitary.mem_iff.1 hUeq.mem_unitary
  have hUnorm := norm_star_apply (U := U) hUu.2
  have hU₂u := Unitary.mem_iff.1 hU₂
  have hU₂χ : U₂ χ = ketL2 p := DFunLike.congr_fun hU₂u.2 (ketL2 p)
  have hχ1 : ‖χ‖ = 1 := (norm_star_apply (U := U₂) hU₂u.2 _).trans (orthonormal_ketL2.1 p)
  have hχF := hU₂F _ (ketL2_pattern_mem_physicalSubspace (Λ := Λ) hl hr hU hdet hb.vacuum
    fun v ↦ !s v)
  have hΦF := hUF2 χ hχF
  -- the energies in the configuration `p`
  have hm'm : m' ≤ m := by rw [hgm]; exact le_mul_of_one_le_left hm'.le hg
  have hpen := fun b' ↦ (massEnergy_pattern_not_le (n := n) (Λ := Λ) hE hs hm'.le b').trans
    (mul_le_mul_of_nonneg_right hm'm hN.le)
  have hket := fun g ↦ hasSum_mul_ketL2 p g
  have hbs : ∀ b', Summable fun x ↦ massEnergy Λ o u J (a * c / 4) m' s b' x * ‖U₂ χ x‖ ^ 2 :=
    fun b' ↦ by rw [hU₂χ]; exact (hket _).summable
  have hbD : ∀ b', ∑' x, massEnergy Λ o u J (a * c / 4) m' s b' x * ‖U₂ χ x‖ ^ 2 ≤
      m * Fintype.card n := fun b' ↦ by
    rw [hU₂χ, (hket _).tsum_eq]; exact hpen b'
  -- the operators in the original frame
  set VV := star U * star U₂ with hVV
  have hVVs : star VV = U₂ * U := by rw [hVV, star_mul, star_star, star_star]
  have hVVu : VV ∈ unitary (ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ]
      ConfigL2 (E ⊕ V) (κ × Finset n)) :=
    mul_mem (Unitary.star_mem hUeq.mem_unitary) (Unitary.star_mem hU₂)
  refine ⟨star U χ, VV * (∑ X, G X) * star VV, VV * W₂ * star VV, E₂ + E', hΦF,
    (hUnorm χ).trans hχ1, ?_, (norm_unitary_conj_le hVVu W₂).trans hW₂, ?_, fun Z A hA ↦ ?_,
    fun v₀ ↦ ?_, fun e ↦ ?_⟩
  · have h1 : IsSelfAdjoint (∑ X, G X) := isSelfAdjoint_sum _ fun X _ ↦ hGs X
    exact h1.conjugate VV
  · -- the equation
    set R₂ := star U₂ * (∑ X, G X + W₂) * U₂ with hR₂
    intro x
    have h1 := eigen_transport (R := R₂) hUeq hMop hQx (fun y ↦ by
      have h3 : ∑ b', massEnergy Λ o u J (a * c / 4) m s b' y =
        ∑ b', patternEnergy Λ o u J (a * c / 4) b' y + ∑ v, m * defect s v y :=
          Fintype.sum_sum_type _
      rw [← h3]
      exact heq y) x
    have h5 : (VV * (∑ X, G X) * star VV + VV * W₂ * star VV) (star U χ) = star U (R₂ χ) := by
      have h6 : VV * (∑ X, G X) * star VV + VV * W₂ * star VV = star U * R₂ * U := by
        rw [hVVs, hVV, hR₂]; noncomm_ring
      rw [h6]
      change star U (R₂ (U (star U χ))) = _
      rw [show U (star U χ) = χ from DFunLike.congr_fun hUu.2 χ]
    rw [h5, ← h1]
    congr 1
    by_cases hx : star U χ x = 0
    · rw [hx, mul_zero, mul_zero]
    · congr 1
      refine congrArg _ ?_
      have h4 : ∀ s, patternEnergy Λ o u 0 (a * c / 4) (.inr s) x = 0 := fun s ↦
        ite_eq_left (by_contra fun h0 ↦ hx (hΦF.2 x s h0))
      rw [Fintype.sum_sum_type, Finset.sum_eq_zero (s := (Finset.univ : Finset (E ⊕ V)))
        (fun s _ ↦ h4 s), add_zero, Fintype.sum_prod_type, MatterLattice.latticeEnergy]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun e _ ↦ ?_)
        (Finset.sum_congr rfl fun v _ ↦ by rw [defect, staggeredEnergy])
      rw [Fintype.sum_bool, ← hm.add_eq]
      change _ = u true e _ + (u false e _ + 0 * _)
      ring
  · -- the commutators
    exact norm_commutator_transport hUI hvac.toIsLocalSpace.noEnergy hle
      (by rw [wallRate, hκ₁]; linarith) hN₂ hBα0 (by positivity) hG hGs hGw hA
  · -- the filling
    have h5 := hE.tsum_defect_le_of_local (q := fockSign V n) (r := r) (M₀ := 0) h𝒲 hCj hs hconn hm'
      hκ.le (by norm_num : (0 : ℝ) < 20) hBα0 (by positivity) hU₂ (by rw [hJN]; exact hQ₂)
      hUeq.mem_unitary hUN hχ1 hmN.le hbs hbD true v₀ (by
        rw [hU₂χ, (hket _).tsum_eq]
        simp only [Bool.xor_true]
        rw [hpdef, defect_pattern, zero_div])
    rw [hJN, zero_add] at h5
    simpa only [Bool.xor_true] using h5
  · -- the electric energy
    refine tsum_electric_le (J := J) hJ0.le hm.pos.le hm.pos hm.nonneg
      (fun e k ↦ hm.add_eq e k) ha hev hrate hrate' (by positivity)
      (hUQ.isQuasiLocal hspace.toIsLocalSpace)
      (fun X O hO D' g hD' ↦ hspace.diagonal_mul X O hO D' g hD')
      (one_mem_symmetricSpace_hopSites e) hχ1 hρ0 fun b' ↦ ?_
    have h5 := hE.tsum_patternEnergy_le_of_local (q := fockSign V n) (r := r) h𝒲 hCj hs hconn hm'
      hκ.le (by norm_num : (0 : ℝ) < 20) hBα0 hU₂ (by rw [hJN]; exact hQ₂) hχ1 hmN.le hbs hbD b'
    rw [hJN, ← hρ] at h5
    exact h5

end YangMills

end LGT

end
