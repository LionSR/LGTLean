/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.PatternWalls

/-!
# Massless quarks at strong coupling: a condition that does not depend on the volume

The explicit bounds of `LGTLean/Examples/PatternWalls.lean` for equal electric couplings `a₀` and
equal hopping amplitudes `|t_e| = θ`, with `|β_p| ≤ K θ`: if

`wallConstant N M k d c C K κ₀ · θ ≤ η a₀`, `0 < η ≤ 1`,

then the local terms after the two steps have the size `η` at the exponential rate `κ₀`, relative to
the energy `J/N = θ²/(a₀ C)` of a wall
(`LGT.YangMills.MatterSites.IsQuarkModel.exists_wall_form_of_le`). The constant contains

* the number `N` of colours and the number `M` of labels that a link variable reaches,
* the number `k` of sites of a support and the number `d` of supports at a site,
* the gap `c` and the flux energy `C` of a link,

and not the size of the lattice.
-/

open ManyBody MeasureTheory LGT.FluxTail LGT.LocalCutoff LGT.PatternGap LGT.ProductVacuum
open scoped lp TensorProduct

noncomputable section

namespace LGT

namespace YangMills

namespace MatterSites

open RepFunctions GaugeSystem

/-- The exponential rate at the start. -/
def wallRate (N : ℕ) (κ₀ : ℝ) : ℝ := κ₀ + 4 + 2 * Real.log ((N + 1 : ℕ) : ℝ)

/-- The size of the terms is `termConstant · θ / a₀`. -/
def termConstant (N M k d : ℕ) (c K κ₀ : ℝ) : ℝ :=
  d * Real.exp (wallRate N κ₀ * k) *
    ((((M + 1) ^ 4 : ℕ) : ℝ) ^ (3 * k) * (2 * N * K) * (4 / c))

/-- The constant of the condition of strong coupling. -/
def wallConstant (N M k d : ℕ) (c C K κ₀ : ℝ) : ℝ :=
  2200 * termConstant N M k d c K κ₀ + 7 * termConstant N M k d c K κ₀ +
    5 * 1100 ^ 2 * termConstant N M k d c K κ₀ ^ 3 * (c * C / 4) +
      d * Real.exp (wallRate N κ₀ * k) * ((N + 2 * K ^ 2) / C) * (4 / c) + 1

theorem wallRate_nonneg (N : ℕ) {κ₀ : ℝ} (h : 0 ≤ κ₀) : 4 ≤ wallRate N κ₀ := by
  have h1 : 0 ≤ Real.log ((N + 1 : ℕ) : ℝ) := Real.log_natCast_nonneg _
  rw [wallRate]
  linarith

theorem termConstant_nonneg (N M k d : ℕ) {c K : ℝ} (κ₀ : ℝ) (hc : 0 < c) (hK : 0 ≤ K) :
    0 ≤ termConstant N M k d c K κ₀ := by
  rw [termConstant]
  positivity

/-- The arithmetic of the condition. -/
theorem size_le_of_wallConstant {N M k d : ℕ} {c C K κ₀ a₀ θ η : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hK : 0 ≤ K) (ha : 0 < a₀) (hθ : 0 < θ) (hη1 : η ≤ 1)
    (h : wallConstant N M k d c C K κ₀ * θ ≤ η * a₀) :
    1100 * (termConstant N M k d c K κ₀ * (θ / a₀)) / 1 ≤ 1 / 2 ∧
      7 * (termConstant N M k d c K κ₀ * (θ / a₀)) +
          5 * ((1100 * (termConstant N M k d c K κ₀ * (θ / a₀)) / 1) ^ 2 *
            (termConstant N M k d c K κ₀ * (θ / a₀))) * (a₀ * c / 4) / (θ ^ 2 / (a₀ * C)) +
        d * Real.exp (wallRate N κ₀ * k) * ((N + 2 * K ^ 2) * θ ^ 2 / (a₀ * C)) / (a₀ * c / 4) ≤
          η := by
  have hA := termConstant_nonneg N M k d κ₀ hc hK
  set A := termConstant N M k d c K κ₀
  set x := θ / a₀ with hx
  have hx0 : 0 < x := div_pos hθ ha
  set F := d * Real.exp (wallRate N κ₀ * k) * ((N + 2 * K ^ 2) / C) * (4 / c) with hF
  have hF0 : 0 ≤ F := by positivity
  have hS0 : 0 ≤ 5 * 1100 ^ 2 * A ^ 3 * (c * C / 4) := by positivity
  have hW : (2200 * A + 7 * A + 5 * 1100 ^ 2 * A ^ 3 * (c * C / 4) + F + 1) * x ≤ η := by
    rw [hx, ← mul_div_assoc, div_le_iff₀ ha]
    exact h
  have hx1 : x ≤ 1 := by
    nlinarith [mul_nonneg hA hx0.le, mul_nonneg hS0 hx0.le, mul_nonneg hF0 hx0.le]
  have hθx : θ = x * a₀ := (div_mul_cancel₀ θ ha.ne').symm
  have h1 : 5 * ((1100 * (A * x) / 1) ^ 2 * (A * x)) * (a₀ * c / 4) / (θ ^ 2 / (a₀ * C)) =
      5 * 1100 ^ 2 * A ^ 3 * (c * C / 4) * x := by
    rw [hθx]
    field_simp
  have h2 : d * Real.exp (wallRate N κ₀ * k) * ((N + 2 * K ^ 2) * θ ^ 2 / (a₀ * C)) /
      (a₀ * c / 4) = F * x ^ 2 := by
    rw [hθx, hF]
    field_simp
  rw [h1, h2]
  constructor
  · nlinarith [mul_nonneg hA hx0.le, mul_nonneg hS0 hx0.le, mul_nonneg hF0 hx0.le]
  · nlinarith [mul_nonneg hA hx0.le, mul_nonneg hF0 hx0.le,
      mul_le_mul_of_nonneg_left hx1 (mul_nonneg hF0 hx0.le)]

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [LinearOrder n] {D : G →* Matrix n n ℂ}
  {κ V E P : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] [Fintype P]
  [Nonempty n] {b : Module.Basis κ ℂ (Space D)} {Λ : Lattice V E} {o : κ}
  {plaq : P → Σ x : V, Λ.Path x x} {β : P → ℂ} {t : E → ℂ} {f : κ → ℕ} {Ji : ℝ}
  [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] {ι : Type*} [Fintype ι] {μ : Measure G}
  [IsProbabilityMeasure μ] {hD : Continuous D} {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ}
  {T : ι → lieAlgebra D} {ev : κ → ℝ} {c C a₀ θ K η κ₀ : ℝ} {u : Bool → E → κ → ℝ}
  {M k d : ℕ} {u₀ : κ → ℝ}
  {Cj : ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n)}

/-- **From the flux to the walls, uniformly in the volume.** Let all electric couplings be `a₀`, let
`|t_e| = θ > 0` and `|β_p| ≤ K θ`, and let `wallConstant N M k d c C K κ₀ · θ ≤ η a₀` with `η ≤ 1`.
Then the unitary operator `U` transforms `H` to `Σ_e (a₀ E_e² + J w_e) + E' + Σ_X V_X`, `J =
N θ²/(a₀ C)`, where the local terms `V_X` in the spaces of the two patterns have the size `η` at
the rate `κ₀` relative to `J/N`. -/
theorem IsQuarkModel.exists_wall_form_of_le
    (hm : IsQuarkModel n T plaq o ev (fun _ ↦ a₀) u C (a₀ * c / 4))
    [μ.IsMulLeftInvariant] (hb : IsLinkBasis μ hD hU T b ev o c) (hc : 0 < c)
    (hUl : IsUnitaryLink b f (linkU D) (linkUrev D)) (r : V ↪ ℕ)
    (hu : IsFluxLabel b ev o c M u₀) (hM : 1 ≤ M) (hut : ∀ e k, u true e k = a₀ * u₀ k)
    (htr : ∀ f e g, Commute (diagonalEnd b fun k ↦ (u f e k : ℂ)) (leftHom D g) ∧
      Commute (diagonalEnd b fun k ↦ (u f e k : ℂ)) (rightHom D g))
    (hQ : (gaugeLink D).IsFluxFree (constProj μ hD)) (hne : ∀ e, Λ.src e ≠ Λ.dst e)
    (hp : ∀ p, (plaq p).2.steps.length = 4) (hCj : IsConjugationOp o u Cj)
    (hCt : ∀ i, Commute Cj (quarkTerm b Λ plaq β t r i))
    (ha : 0 < a₀) (hθ : 0 < θ) (ht : ∀ e, ‖t e‖ = θ) (hβ : ∀ p, ‖β p‖ ≤ K * θ) (hK : 1 ≤ K)
    (hJi : a₀ * c / 4 ≤ Ji) (hk : ∀ i, (quarkSites Λ plaq i).card ≤ k)
    (hd : ∀ s, (Finset.univ.filter fun i ↦ s ∈ quarkSites Λ plaq i).card ≤ d)
    (hκ₀ : 0 ≤ κ₀) (hη1 : η ≤ 1)
    (hη : wallConstant (Fintype.card n) M k d c C K κ₀ * θ ≤ η * a₀) :
    letI := rankOrder r
    letI J := Fintype.card n * θ ^ 2 / (a₀ * C)
    letI 𝒞 := symmetricSpace (patternEnergy Λ o u J Ji) (patternSupport Λ)
      (vertexParity (E := E) (κ := κ) (fockSign V n) ∅) vertexRel (linkSupports Λ)
        (energySymmetries b Λ o Cj)
    ∃ (U Q : ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n))
      (W : Finset (E ⊕ V) → ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n))
      (v : Finset (E ⊕ V) → ℝ) (E' : ℝ),
      IsBoundedFamily (patternEnergy Λ o u J Ji) (patternSupport Λ) (J / Fintype.card n) 𝒞 W v ∧
      (∀ X, IsSelfAdjoint (W X)) ∧ HasWeight κ₀ v η ∧
      IsEquivalent (fun x ↦ ∑ b, patternEnergy Λ o u 0 Ji b x) U (∑ i, quarkTerm b Λ plaq β t r i)
        (∑ X, W X + Q) ∧
      (∀ ψ x, Q ψ x = ((∑ b, patternEnergy Λ o u J Ji b x - ∑ b, patternEnergy Λ o u 0 Ji b x +
        E' : ℝ) : ℂ) * ψ x) ∧
      (∀ (F : Submodule ℂ (ConfigL2 (E ⊕ V) (κ × Finset n))),
        IsClosed (F : Set (ConfigL2 (E ⊕ V) (κ × Finset n))) →
        (∀ X, ∀ O ∈ 𝒞 X, ∀ ψ ∈ F, O ψ ∈ F) → ∀ ψ ∈ F, U ψ ∈ F) ∧
      IsQuasiLocalAbove (patternEnergy Λ o u 0 Ji) (patternSupport Λ) (a₀ * c / 4) 𝒞
        (wallRate (Fintype.card n) κ₀) (wallRate (Fintype.card n) κ₀ - 4)
        (1100 * (termConstant (Fintype.card n) M k d c K κ₀ * (θ / a₀))) U ∧
      IsNearlyLocal 𝒞 (8 * (termConstant (Fintype.card n) M k d c K κ₀ * (θ / a₀))) U ∧
      HasConjBound 𝒞 (wallRate (Fintype.card n) κ₀ - 4)
        (4 * (termConstant (Fintype.card n) M k d c K κ₀ * (θ / a₀))) U ∧
      HasLocalInverse 𝒞 (wallRate (Fintype.card n) κ₀ - 4) 4
        (1100 * (termConstant (Fintype.card n) M k d c K κ₀ * (θ / a₀))) U := by
  have hN : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  have hC := hm.flux_pos
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  obtain ⟨h1, h2⟩ := size_le_of_wallConstant hc hC hK0 ha hθ hη1 hη
  have haC : 0 < a₀ * C := mul_pos ha hC
  -- the second order of one term
  have hσ : ∀ i (x : E ⊕ V → κ × Finset n),
      |quarkSq (Λ := Λ) β t i x / quarkEnergy Λ plaq C (fun _ ↦ a₀) i| ≤
        (Fintype.card n + 2 * K ^ 2) * θ ^ 2 / (a₀ * C) := fun i x ↦ by
    have hε : a₀ * C ≤ quarkEnergy Λ plaq C (fun _ ↦ a₀) i := by
      obtain ⟨e, he⟩ : ∃ e, (.inl e : E ⊕ V) ∈ fermionSites (Λ := Λ) plaq i := by
        rcases i with p | e
        · obtain ⟨e, he⟩ := Finset.card_pos.1 (two_pos.trans_le (hm.two_le p))
          exact ⟨e, Finset.mem_map_of_mem _ he⟩
        · exact ⟨e, show (.inl e : E ⊕ V) ∈ hopSites Λ e from inl_mem_hopSites.2 rfl⟩
      exact Finset.single_le_sum (f := fun _ ↦ a₀ * C) (fun _ _ ↦ haC.le)
        (Finset.mem_filter.2 ⟨Finset.mem_univ e, he⟩)
    have hsq : 0 ≤ quarkSq (Λ := Λ) β t i x ∧
        quarkSq (Λ := Λ) β t i x ≤ (Fintype.card n + 2 * K ^ 2) * θ ^ 2 := by
      rcases i with p | e
      · change 0 ≤ 2 * ‖β p‖ ^ 2 ∧ 2 * ‖β p‖ ^ 2 ≤ _
        have h3 := pow_le_pow_left₀ (norm_nonneg _) (hβ p) 2
        exact ⟨by positivity, by nlinarith [mul_nonneg hN.le (sq_nonneg θ)]⟩
      · change 0 ≤ ‖t e‖ ^ 2 * _ * (1 - wallEnergy _ _ _) ∧
          ‖t e‖ ^ 2 * _ * (1 - wallEnergy _ _ _) ≤ _
        have h3 := wallEnergy_nonneg (Finset.card_le_univ (x (.inr (Λ.src e))).2)
          (Finset.card_le_univ (x (.inr (Λ.dst e))).2)
        have h4 := wallEnergy_le_one (Finset.card_le_univ (x (.inr (Λ.src e))).2)
          (Finset.card_le_univ (x (.inr (Λ.dst e))).2)
        rw [ht]
        have h5 : 0 ≤ θ ^ 2 * Fintype.card n := by positivity
        exact ⟨mul_nonneg h5 (by linarith), by
          nlinarith [mul_nonneg h5 h3, mul_nonneg (sq_nonneg K) (sq_nonneg θ)]⟩
    rw [abs_of_nonneg (div_nonneg hsq.1 (haC.le.trans hε))]
    exact div_le_div₀ (hsq.1.trans hsq.2) hsq.2 haC hε
  have hJN : Fintype.card n * θ ^ 2 / (a₀ * C) / Fintype.card n = θ ^ 2 / (a₀ * C) := by
    field_simp
  obtain ⟨U, Q, W, v, E', hW, hWs, hWw, hUe, hQd, hinv, hql, hnl⟩ :=
    hm.exists_wall_form (J := Fintype.card n * θ ^ 2 / (a₀ * C)) (θ := K * θ) (δ := 1)
      (c₀ := wallRate (Fintype.card n) κ₀)
      (A := termConstant (Fintype.card n) M k d c K κ₀ * (θ / a₀))
      hb hUl r hu hM hut htr hQ hne hp hCj hCt hβ
      (fun e ↦ (ht e).trans_le (le_mul_of_one_le_left hθ.le hK)) (by positivity) (by positivity)
      (fun e ↦ by rw [ht]; ring) hJi (by positivity) hσ hk hd
      (by rw [termConstant]; field_simp) one_pos h1
      (by linarith [wallRate_nonneg (Fintype.card n) hκ₀])
  rw [hJN] at hWw
  refine ⟨U, Q, W, v, E', hW, hWs, ?_, hUe, hQd, hinv, by simpa using hql, hnl.1,
    by simpa using hnl.2.1, by simpa using hnl.2.2⟩
  have h3 : wallRate (Fintype.card n) κ₀ - 4 * 1 -
      2 * Real.log ((Fintype.card n + 1 : ℕ) : ℝ) = κ₀ := by
    rw [wallRate]; ring
  rw [h3] at hWw
  exact hWw.mono hW.nonneg le_rfl h2

end MatterSites

end YangMills

end LGT

end
