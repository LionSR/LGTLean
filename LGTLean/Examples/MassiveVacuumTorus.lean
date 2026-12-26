/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.MassiveVacuum
import LGTLean.Examples.MasslessVacuaTorus

/-!
# `SU(N)` with staggered quarks of a small mass on the torus

The Hamiltonian is that of Kogut and Susskind for `SU(N)`, `N ≥ 3`, with one species of staggered
fermions, without a truncation, on the torus `(ℤ/L)^D` with even `L`: the electric energy
`a ∑_e E_e²`, hopping terms with `|t_e| = θ`, plaquette terms with `|β_p| ≤ K θ`, and the staggered
mass `m`, written as `m n_v` at the vertices of one colour and `m (N - n_v)` at the others. Let
`j = θ²/(a C_F)`. The theorems hold for all `0 < m ≤ x₀ θ` and `θ ≤ x₀ a`, where `x₀` depends on
`N`, `D`, `K` and the precision `ε` only.

* **There is one ground state on the gauge-invariant states, with a gap of at least
  `(1 - ε) min (2 D N j) (m N L^D)`,** if `12 (D + 1) e^{-L^D/2} j ≤ ε m N`. For a fixed mass and a
  large torus the gap is `(1 - ε) 2 D N j`; it does not close with the mass.
* **If `m N L^D ≤ (1 - ε) 2 D N j`, there are two orthonormal eigenvectors with energies within
  `(1 + ε) m N L^D + 6 (D + 1) L^D e^{-L^D/2} j`, and all other energies are at least
  `(1 - ε) 2 D N j` above.**
* For `L ≥ L₀` at least one of the two conditions holds for every mass.

These are the parts of `LGT.YangMills.exists_lowStates_torus_mass`. If both conditions hold, the
second state of the second statement is an excited state.

The scale of the mass is `θ` and not `j`: masses that are large compared with the energy `j` of a
wall are included, but not masses of the order of `θ`.
-/

open Filter ManyBody Matrix MeasureTheory Topology LGT.FluxTail LGT.LocalCutoff LGT.PatternGap
  LGT.ProductVacuum
open scoped lp InnerProductSpace TensorProduct

noncomputable section

namespace LGT

namespace FluxTail

/-- A smaller gap. -/
theorem IsGappedGroundStateOn.of_le {X : Type*} {d : X → ℝ} {T : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)}
    {K : Submodule ℂ ℓ²(X, ℂ)} {Ω : ℓ²(X, ℂ)} {E₀ Δ Δ' : ℝ}
    (h : IsGappedGroundStateOn K d T Ω E₀ Δ) (hΔ : Δ' ≤ Δ) :
    IsGappedGroundStateOn K d T Ω E₀ Δ' where
  mem := h.mem
  norm_eq_one := h.norm_eq_one
  eigen := h.eigen
  gap y hy hfin h0 := (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)).trans
    (h.gap y hy hfin h0)

end FluxTail

namespace YangMills

open MatterSites RepFunctions GaugeSystem

/-- The constants of the theorem below. -/
private theorem exists_mass_constants {B w₀ W S N C Δ₁ ε : ℝ} (hB : 0 ≤ B) (hw₀ : 0 < w₀)
    (hW0 : 0 < W) (hS0 : 0 ≤ S) (hN0 : 0 < N) (hC : 0 < C) (hΔ₁ : 1 ≤ Δ₁) (hε : 0 < ε) :
    ∃ e₀ x₀ : ℝ, 0 < e₀ ∧ e₀ ≤ 1 ∧ 0 < x₀ ∧ ∀ {a θ m j : ℝ}, 0 < a → 0 < θ → θ ≤ x₀ * a → 0 < m →
      m ≤ x₀ * θ → j = θ ^ 2 / (a * C) → W * θ ≤ e₀ * a ∧ 0 < j ∧ Δ₁ * j ≤ a * C / 4 ∧
        ∀ σ, σ = S * (θ / a * (m * N) / j) → 0 ≤ e₀ + σ + 3 * (σ * j / (m * N)) ∧
          e₀ + σ + 3 * (σ * j / (m * N)) ≤ w₀ ∧ B * (e₀ + σ + 3 * (σ * j / (m * N))) ≤ ε / 4 := by
  set e₀ : ℝ := min 1 (min (w₀ / 3) (ε / (12 * (B + 1)))) with he₀
  have he00 : 0 < e₀ := lt_min one_pos (lt_min (by positivity) (by positivity))
  have he1 : e₀ ≤ 1 := min_le_left _ _
  have hew : 3 * e₀ ≤ w₀ := by
    have h1 : e₀ ≤ w₀ / 3 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have heB : B * (3 * e₀) ≤ ε / 4 := by
    have h1 : e₀ ≤ ε / (12 * (B + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  have hΔ₁0 : 0 < Δ₁ := one_pos.trans_le hΔ₁
  set x₀ : ℝ := min (e₀ / W) (min (C ^ 2 / (4 * Δ₁))
    (min 1 (min (e₀ / (S * N * C + 1)) (e₀ / (3 * S + 1))))) with hx₀
  have hx00 : 0 < x₀ := by
    refine lt_min (by positivity) (lt_min (by positivity) (lt_min one_pos (lt_min ?_ ?_))) <;>
      positivity
  have hxW : x₀ ≤ e₀ / W := min_le_left _ _
  have hxC : x₀ ≤ C ^ 2 / (4 * Δ₁) := (min_le_right _ _).trans (min_le_left _ _)
  have hx1 : x₀ ≤ 1 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hxS : x₀ ≤ e₀ / (S * N * C + 1) := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))
  have hxS' : x₀ ≤ e₀ / (3 * S + 1) := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _)))
  rw [le_div_iff₀ (by positivity)] at hxW hxC hxS hxS'
  refine ⟨e₀, x₀, he00, he1, hx00, ?_⟩
  intro a θ m j ha hθ hθa hm0 hmθ hj
  have hj0 : 0 < j := by rw [hj]; positivity
  set x := θ / a with hx
  have hx0 : 0 < x := div_pos hθ ha
  have hθx : θ = x * a := (div_mul_cancel₀ θ ha.ne').symm
  have hxx : x ≤ x₀ := (div_le_iff₀ ha).2 hθa
  have hjx : j = x ^ 2 / C * a := by rw [hj, hθx]; field_simp
  refine ⟨?_, hj0, ?_, fun σ hσS ↦ ?_⟩
  · rw [hθx, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ ha.le
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right hxx hW0.le).trans hxW
  · have h1 : x ^ 2 * (4 * Δ₁) ≤ C ^ 2 := by
      have h3 : x ^ 2 ≤ x₀ := by nlinarith
      exact (mul_le_mul_of_nonneg_right h3 (by positivity)).trans hxC
    have h2 : Δ₁ * (x ^ 2 / C) ≤ C / 4 := by
      rw [← mul_div_assoc, div_le_iff₀ hC]; nlinarith
    calc Δ₁ * j = Δ₁ * (x ^ 2 / C) * a := by rw [hjx]; ring
      _ ≤ C / 4 * a := mul_le_mul_of_nonneg_right h2 ha.le
      _ = _ := by ring
  · have hσ0 : 0 ≤ σ := by rw [hσS]; positivity
    have hσe : σ ≤ e₀ := by
      have h1 : x * (m * N) / j = N * C * (m / θ) := by rw [hj, hx]; field_simp
      have h3 : m / θ ≤ x₀ := (div_le_iff₀ hθ).2 hmθ
      rw [hσS, h1]
      calc S * (N * C * (m / θ)) = S * N * C * (m / θ) := by ring
        _ ≤ S * N * C * x₀ := mul_le_mul_of_nonneg_left h3 (by positivity)
        _ ≤ e₀ := by linarith
    have hσe' : 3 * (σ * j / (m * N)) ≤ e₀ := by
      have h1 : σ * j / (m * N) = S * x := by rw [hσS]; field_simp
      rw [h1]
      linarith [mul_le_mul_of_nonneg_left hxx hS0]
    have h3 : e₀ + σ + 3 * (σ * j / (m * N)) ≤ 3 * e₀ := by linarith
    exact ⟨by positivity, h3.trans hew, (mul_le_mul_of_nonneg_left h3 hB).trans heB⟩

/-- The energy of the configurations other than the vacuum. -/
private theorem min_le_sum_massEnergy {n κ V E : Type*} [Fintype n] [Nonempty n] [DecidableEq V]
    [DecidableEq E] [Fintype V] [Fintype E] [Nontrivial V] {Λ : Lattice V E} {o : κ}
    {u : Bool → E → κ → ℝ} {J Ji Je m Δ : ℝ} {s : V → Bool} (hE : IsPatternEnergy n o u J Ji Je)
    (hs : ∀ e, s (Λ.dst e) = !s (Λ.src e))
    (hconn : ∀ A : Set V, (∀ e, Λ.src e ∈ A ↔ Λ.dst e ∈ A) → (∀ v, v ∈ A) ∨ ∀ v, v ∉ A)
    (hm : 0 ≤ m) {x : E ⊕ V → κ × Finset n}
    (hx : (∃ b, patternEnergy Λ o u J Ji b x ≠ 0) → Δ ≤ ∑ b, patternEnergy Λ o u J Ji b x) :
    (x ≠ pattern o (fun v ↦ s v ^^ false) →
      min Δ (m * Fintype.card n * Fintype.card V) ≤ ∑ b, massEnergy Λ o u J Ji m s b x) ∧
    ((∀ f, x ≠ pattern o fun v ↦ s v ^^ f) → Δ ≤ ∑ b, massEnergy Λ o u J Ji m s b x) := by
  have hle : ∑ b, patternEnergy Λ o u J Ji b x ≤ ∑ b, massEnergy Λ o u J Ji m s b x := by
    rw [show ∑ b, massEnergy Λ o u J Ji m s b x = _ from Fintype.sum_sum_type _]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun v _ ↦ mul_nonneg hm (defect_nonneg v x))
  by_cases hb0 : ∃ b, patternEnergy Λ o u J Ji b x ≠ 0
  · exact ⟨fun _ ↦ (min_le_left _ _).trans ((hx hb0).trans hle), fun _ ↦ (hx hb0).trans hle⟩
  push Not at hb0
  obtain ⟨f, rfl⟩ := (hE.forall_eq_zero_iff hs hconn x).1 hb0
  refine ⟨fun hxp ↦ ?_, fun hxp ↦ absurd rfl (hxp f)⟩
  cases f
  · exact absurd rfl hxp
  · refine (min_le_right _ _).trans ?_
    rw [Fintype.sum_sum_type]
    refine le_trans (le_of_eq ?_) (le_add_of_nonneg_left (Finset.sum_nonneg fun b _ ↦
      hE.nonneg b _))
    simp only [Bool.xor_true]
    change _ = ∑ v, m * defect s v _
    simp only [defect_pattern_not, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring

/-- The sizes for one ground state. -/
private theorem one_state_sizes {ε t p W Δ : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (ht : t ≤ ε / 4)
    (hΔ : 0 < Δ) (hp : p ≤ ε / 2 * Δ) (hW : W = (1 - t) * Δ - p) : p < (1 - t) * Δ ∧
      (1 - ε) * Δ ≤ W := by
  have h1 : 0 < ε * Δ := mul_pos hε hΔ
  have h2 : ε * Δ < Δ := mul_lt_of_lt_one_left hΔ hε1
  have h3 : t * Δ ≤ ε / 4 * Δ := mul_le_mul_of_nonneg_right ht hΔ.le
  rw [hW]
  constructor <;> linarith

/-- The error for one ground state. -/
private theorem error_le_min {ε q v e j Δ₁ g : ℝ} (hε : 0 < ε) (hj : 0 < j) (hv : 0 ≤ v)
    (hΔ₁ : 1 ≤ Δ₁) (hy : 6 * (q * v) * e ≤ ε / 4) (hg : 12 * q * e * j ≤ ε * g) :
    6 * (q * v) * e * j ≤ ε / 2 * min (Δ₁ * j) (g * v) := by
  rw [mul_min_of_nonneg _ _ (by positivity)]
  refine le_min ?_ ?_
  · have h1 : j ≤ Δ₁ * j := le_mul_of_one_le_left hj.le hΔ₁
    have h2 : 0 < Δ₁ * j := hj.trans_le h1
    calc 6 * (q * v) * e * j ≤ ε / 4 * (Δ₁ * j) := mul_le_mul hy h1 hj.le (by positivity)
      _ ≤ ε / 2 * (Δ₁ * j) := mul_le_mul_of_nonneg_right (by linarith) h2.le
  · calc 6 * (q * v) * e * j = (12 * q * e * j) * (v / 2) := by ring
      _ ≤ ε * g * (v / 2) := mul_le_mul_of_nonneg_right hg (by positivity)
      _ = _ := by ring

/-- The sizes for two low states. -/
private theorem two_state_sizes {ε t p Q Δ : ℝ} (hε : 0 < ε) (ht0 : 0 ≤ t)
    (ht : t ≤ ε / 4) (hΔ : 0 < Δ) (hp : p ≤ ε / 4 * Δ) (hQ0 : 0 ≤ Q) (hQ : Q ≤ (1 - ε) * Δ) :
    (1 + t) * Q + p < (1 - t) * Δ := by
  have h1 : 0 < ε * Δ := mul_pos hε hΔ
  have h2 : t * Q ≤ ε / 4 * Δ := mul_le_mul ht (hQ.trans (by linarith)) hQ0 (by positivity)
  have h3 : t * Δ ≤ ε / 4 * Δ := mul_le_mul_of_nonneg_right ht hΔ.le
  linarith

/-- The sizes for the filling of a vertex. -/
private theorem density_sizes {ε t e y j Δ D₀ T : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (ht0 : 0 ≤ t)
    (he : 1 ≤ e) (ht : t * e ≤ ε / 24) (hj : 0 < j) (hΔ : 0 < Δ) (hy0 : 0 ≤ y) (hy : y ≤ ε / 4)
    (hyΔ : y * j ≤ ε / 2 * Δ) (hD₀ : D₀ = y * j / (1 - t)) (hT : T ≤ ε / 48) :
    D₀ / Δ + t * e * (4 * D₀ / (1 / 2 * j) + 1) + 8 * T ≤ ε := by
  have ht1 : t ≤ 1 / 24 := by nlinarith
  have h0 : 0 ≤ y * j := by positivity
  have h1 : D₀ ≤ 24 / 23 * (y * j) := by
    rw [hD₀, div_le_iff₀ (by linarith)]
    nlinarith
  have h2 : D₀ / Δ ≤ 12 / 23 * ε := by
    rw [div_le_iff₀ hΔ]; linarith
  have h3 : 4 * D₀ / (1 / 2 * j) ≤ 48 / 23 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have h4 : 0 ≤ D₀ := by rw [hD₀]; exact div_nonneg h0 (by linarith)
  have h5 : t * e * (4 * D₀ / (1 / 2 * j) + 1) ≤ ε / 24 * (48 / 23 + 1) :=
    mul_le_mul ht (by linarith) (by positivity) (by positivity)
  linarith

/-- **The low states of quarks with a small mass on every large lattice with two colours.** For a
compact group with a representation of determinant one and the moments of the link variable of
`SU(N)`, `N ≥ 3`, for all numbers `k`, `d`, `q`, `K ≥ 1`, `Δ₁ ≥ 1` and `0 < ε < 1` there are
`x₀ > 0` and `n₀` with the following property. Let the lattice satisfy the conditions of
`LGT.YangMills.IsLinkBasis.exists_hasTwoVacua`, with the energy `Δ₁ j`, `j = θ²/(a c)`, of the walls
of the configurations other than the two patterns, and let `0 < θ ≤ x₀ a`, `0 < m ≤ x₀ θ`. Then

* if `12 q e^{-|V|/2} j ≤ ε m N`, there is one ground state on the gauge-invariant states with the
  gap `(1 - ε) min (Δ₁ j) (m N |V|)`, and at every vertex the mean of the number `δ_v` of the
  fermions or holes that the filling `s` does not have is at most `ε N`;
* if `m N |V| ≤ (1 - ε) Δ₁ j`, there are two orthonormal eigenvectors with energies within
  `(1 + ε) m N |V| + 6 q |V| e^{-|V|/2} j`, and all other energies are at least `(1 - ε) Δ₁ j` above
  the lower end of this interval. -/
theorem IsLinkBasis.exists_lowStates_mass {G : Type*} [Group G] {n : Type*} [Fintype n]
    [LinearOrder n] [Nonempty n] {D : G →* Matrix n n ℂ} {κ ι : Type*} [Fintype ι] [DecidableEq ι]
    [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G] {μ : Measure G} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    [μ.IsOpenPosMeasure] {hD : Continuous D} {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ}
    {T : ι → lieAlgebra D} (hT : IsColourBasis T) {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ}
    {o : κ} {c : ℝ} (hc : 0 < c) (hb : IsLinkBasis μ hD hU T b ev o c)
    (hdet : ∀ g, (D g).det = 1) {f : κ → ℕ} (hUl : IsUnitaryLink b f (linkU D) (linkUrev D))
    {M : ℕ} {u₀ : κ → ℝ} (hu : IsFluxLabel b ev o c M u₀) (hM : 1 ≤ M)
    (hQ : (gaugeLink D).IsFluxFree (constProj μ hD)) (k d q : ℕ) {K Δ₁ ε : ℝ} (hK : 1 ≤ K)
    (hΔ₁ : 1 ≤ Δ₁) (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ (x₀ : ℝ) (n₀ : ℕ), 0 < x₀ ∧ ∀ {V E P : Type*} [DecidableEq V] [DecidableEq E]
      [Fintype V] [Fintype E] [Fintype P] [Nontrivial V] {Λ : Lattice V E}
      {plaq : P → Σ x : V, Λ.Path x x} {β : P → ℂ} {t : E → ℂ} {s : V → Bool}
      {u : Bool → E → κ → ℝ} {a θ m j : ℝ}
      {Cj : ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n)} (r : V ↪ ℕ),
      n₀ ≤ Fintype.card V → Fintype.card (E ⊕ V) = q * Fintype.card V →
      IsQuarkModel n T plaq o ev (fun _ ↦ a) u c (a * c / 4) → (∀ e k, u true e k = a * u₀ k) →
      (∀ f e g, Commute (diagonalEnd b fun k ↦ (u f e k : ℂ)) (leftHom D g) ∧
        Commute (diagonalEnd b fun k ↦ (u f e k : ℂ)) (rightHom D g)) →
      (∀ e, s (Λ.dst e) = !s (Λ.src e)) →
      (∀ A : Set V, (∀ e, Λ.src e ∈ A ↔ Λ.dst e ∈ A) → (∀ v, v ∈ A) ∨ ∀ v, v ∉ A) →
      (∀ p, (plaq p).2.steps.length = 4) → IsConjugationOp o u Cj →
      (∀ i, Commute Cj (quarkTerm b Λ plaq β t r i)) →
      0 < a → 0 < θ → θ ≤ x₀ * a → 0 < m → m ≤ x₀ * θ → (∀ e, ‖t e‖ = θ) → (∀ p, ‖β p‖ ≤ K * θ) →
      (∀ i, (quarkSites Λ plaq i).card ≤ k) →
      (∀ s, (Finset.univ.filter fun i ↦ s ∈ quarkSites Λ plaq i).card ≤ d) →
      j = θ ^ 2 / (a * c) →
      (Δ₁ * j ≤ a * c / 4 → ∀ ψ ∈ physicalSubspace b (FermionFock.basis n) Λ
        (fun _ : V ↦ FermionFock.matter D) o ∅, ∀ x, ψ x ≠ 0 →
        (∃ b, patternEnergy Λ o u (Fintype.card n * θ ^ 2 / (a * c)) (a * c / 4) b x ≠ 0) →
        Δ₁ * j ≤ ∑ b, patternEnergy Λ o u (Fintype.card n * θ ^ 2 / (a * c)) (a * c / 4) b x) →
      (12 * q * Real.exp (-(Fintype.card V / 2)) * j ≤ ε * (m * Fintype.card n) →
        ∃ (Ψ : ConfigL2 (E ⊕ V) (κ × Finset n)) (E₀ : ℝ),
          IsGappedGroundStateOn
            (physicalSubspace b (FermionFock.basis n) Λ (fun _ : V ↦ FermionFock.matter D) o ∅)
            (MatterLattice.latticeEnergy ev (fun _ ↦ a) (staggeredEnergy n m s))
            (∑ i, quarkTerm b Λ plaq β t r i) Ψ E₀
            ((1 - ε) * min (Δ₁ * j) (m * Fintype.card n * Fintype.card V)) ∧
          ∀ v, ∑' x, defect s v x * ‖Ψ x‖ ^ 2 ≤ ε * Fintype.card n) ∧
      (m * Fintype.card n * Fintype.card V ≤ (1 - ε) * (Δ₁ * j) →
        ∃ (Ψ : Bool → ConfigL2 (E ⊕ V) (κ × Finset n)) (En : Bool → ℝ) (E₀ : ℝ),
          IsGappedGroundSpaceOn
            (physicalSubspace b (FermionFock.basis n) Λ (fun _ : V ↦ FermionFock.matter D) o ∅)
            (MatterLattice.latticeEnergy ev (fun _ ↦ a) (staggeredEnergy n m s))
            (∑ i, quarkTerm b Λ plaq β t r i) Ψ En E₀
            ((1 + ε) * (m * Fintype.card n * Fintype.card V) +
              6 * (q * Fintype.card V) * Real.exp (-(Fintype.card V / 2)) * j)
            ((1 - ε) * (Δ₁ * j))) := by
  obtain ⟨w₀, B, hw₀, hB, -, H⟩ := hb.exists_lowStates_of_isQuarkModel_mass hT hc hdet hUl hu hM hQ
    (κ₀ := 1) one_pos d
  have hN0 : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  -- the constants
  set κ₁ : ℝ := 1 + 2 * Real.log ((Fintype.card n + 1 : ℕ) : ℝ) with hκ₁
  set W := wallConstant (Fintype.card n) M k d c c K κ₁ with hW
  set τ₀ := termConstant (Fintype.card n) M k d c K κ₁ with hτ₀
  have hτ₀0 : 0 ≤ τ₀ := termConstant_nonneg _ _ _ _ _ hc (zero_le_one.trans hK)
  have hW0 : 0 < W := by
    rw [hW, wallConstant, ← hτ₀]
    positivity
  set S := 1100 * τ₀ * (2 * d * Real.exp (wallRate (Fintype.card n) κ₁ * 3)) with hS
  have hS0 : 0 ≤ S := by positivity
  have he3 : 1 ≤ Real.exp (1 * 3) := Real.one_le_exp (by norm_num)
  obtain ⟨e₀, x₁, he00, he1, hx10, hconst⟩ := exists_mass_constants hB hw₀ hW0 hS0 hN0 hc hΔ₁
    (ε := ε / (6 * Real.exp (1 * 3))) (by positivity)
  set x₀ : ℝ := min x₁ (ε / (48 * (τ₀ + 1))) with hx₀
  have hx00 : 0 < x₀ := lt_min hx10 (by positivity)
  obtain ⟨n₀, hn₀⟩ := exists_volume q (w := ε / 4) (by positivity)
  refine ⟨x₀, n₀, hx00, ?_⟩
  intro V E P _ _ _ _ _ _ Λ plaq β t s u a θ m j Cj r hn hcard hm hut htr hs hconn hp hCj hCt ha hθ
    hθa hm0 hmθ hteq hβle hk hd hj hwall
  obtain ⟨hWθ, hj0, hjle', hσα⟩ := hconst ha hθ
    (hθa.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) ha.le)) hm0
    (hmθ.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hθ.le)) hj
  have hτx : τ₀ * (θ / a) ≤ ε / 48 := by
    have h1 : θ / a ≤ ε / (48 * (τ₀ + 1)) := ((div_le_iff₀ ha).2 hθa).trans (min_le_right _ _)
    calc τ₀ * (θ / a) ≤ (τ₀ + 1) * (ε / (48 * (τ₀ + 1))) := by gcongr; linarith
      _ = ε / 48 := by field_simp
  have hwalls := hwall hjle'
  set J := Fintype.card n * θ ^ 2 / (a * c) with hJ
  have hJj : J = Fintype.card n * j := by rw [hJ, hj]; ring
  have hJ0 : 0 < J := by rw [hJj]; positivity
  have hNj : J / Fintype.card n = j := by rw [hJj]; field_simp
  have hjle : j ≤ a * c / 4 := (le_mul_of_one_le_left hj0.le hΔ₁).trans hjle'
  have hE : IsPatternEnergy n o u J (a * c / 4) (a * c / 4) :=
    ⟨hm.vacuum, hm.le_electric, hJ0, hNj.trans_le hjle, hNj.trans_le hjle⟩
  have hlow := fun x (hx : (∃ b, patternEnergy Λ o u J (a * c / 4) b x ≠ 0) →
    Δ₁ * j ≤ ∑ b, patternEnergy Λ o u J (a * c / 4) b x) ↦
      min_le_sum_massEnergy hE hs hconn hm0.le hx
  -- the sizes
  obtain ⟨hα0, hαw, hBα'⟩ := hσα (1100 * (τ₀ * (θ / a)) *
    (2 * d * Real.exp (wallRate (Fintype.card n) κ₁ * 3) * (m * Fintype.card n)) / j)
      (by rw [hS]; ring)
  have hBα0 := mul_nonneg hB hα0
  have hBα := hBα'.trans (div_le_div_of_nonneg_right (div_le_self hε.le (by linarith))
    (by norm_num : (0 : ℝ) ≤ 4))
  have hexp : -(1 / 2 * (Fintype.card V : ℝ)) = -(Fintype.card V / 2) := by ring
  have hyε := hn₀ _ hn
  rw [hexp] at hyε
  have hηy : 2 * (3 * (Fintype.card (E ⊕ V) : ℝ) * Real.exp (-(1 / 2 * Fintype.card V)) * j) =
      6 * (q * Fintype.card V : ℝ) * Real.exp (-(Fintype.card V / 2)) * j := by
    rw [hcard, hexp]
    push_cast; ring
  have hV : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hΔj : 0 < Δ₁ * j := by positivity
  constructor
  · intro hsmall
    have hΔ0 : 0 < min (Δ₁ * j) (m * Fintype.card n * Fintype.card V) :=
      lt_min hΔj (by positivity)
    have herr := error_le_min hε hj0 hV.le hΔ₁ hyε hsmall
    obtain ⟨h1, h2⟩ := one_state_sizes hε hε1 hBα hΔ0 herr rfl
    obtain ⟨Ψ, En, E₀, h, hdens⟩ := H (w := e₀) (ι₀ := Unit) (z := fun _ ↦ false) (m₀ := 0)
      (η := 3 * (Fintype.card (E ⊕ V) : ℝ) * Real.exp (-(1 / 2 * Fintype.card V)) * j)
      (Δ₀ := min (Δ₁ * j) (m * Fintype.card n * Fintype.card V)) r hm hut htr hs hconn hp hCj hCt
      ha hθ hteq hβle hK hk hd rfl hWθ he1 rfl hj hjle hm0 rfl rfl hαw
      (fun ψ hψ x hx hxp ↦ (hlow x (hwalls ψ hψ x hx)).1 (hxp ())) rfl (fun _ _ _ ↦ rfl) le_rfl
      (fun _ h ↦ absurd h (by simp)) (by rw [mul_zero, zero_add, hηy]; exact h1)
    have h4 := h.isGappedGroundStateOn_inf (S := ⊤) (j := ()) trivial
      fun i hi ↦ absurd (Subsingleton.elim i ()) hi
    rw [inf_top_eq, mul_zero, zero_add, hηy] at h4
    refine ⟨_, _, h4.of_le h2, fun v ↦ ?_⟩
    have h5 := (hdens _ rfl (fun _ ↦ rfl) () v).trans (density_sizes hε hε1 hBα0 he3
      ((mul_le_mul_of_nonneg_right hBα' (by positivity)).trans (le_of_eq (by field_simp; norm_num)))
      hj0 hΔ0 (by positivity) hyε herr (by rw [mul_zero, zero_add, hηy]) hτx)
    rw [← div_le_iff₀ hN0]
    refine le_trans (le_of_eq ?_) h5
    rw [div_eq_inv_mul, ← tsum_mul_left]
    exact tsum_congr fun x ↦ by ring
  · intro hsmall
    have hQ0 : (0 : ℝ) ≤ m * Fintype.card n * Fintype.card V := by positivity
    have hp' : 6 * (q * Fintype.card V : ℝ) * Real.exp (-(Fintype.card V / 2)) * j ≤
        ε / 4 * (Δ₁ * j) :=
      mul_le_mul hyε (le_mul_of_one_le_left hj0.le hΔ₁) hj0.le (by positivity)
    obtain ⟨Ψ, En, E₀, h, -⟩ := H (w := e₀) (ι₀ := Bool) (z := id)
      (m₀ := m * Fintype.card n * Fintype.card V)
      (η := 3 * (Fintype.card (E ⊕ V) : ℝ) * Real.exp (-(1 / 2 * Fintype.card V)) * j)
      (Δ₀ := Δ₁ * j) r hm hut htr hs hconn hp hCj hCt
      ha hθ hteq hβle hK hk hd rfl hWθ he1 rfl hj hjle hm0 rfl rfl hαw
      (fun ψ hψ x hx hxp ↦ (hlow x (hwalls ψ hψ x hx)).2 hxp) rfl Function.injective_id hQ0
      (fun _ _ ↦ le_rfl) (by
        rw [hηy]
        exact two_state_sizes hε hBα0 hBα hΔj hp' hQ0 hsmall)
    rw [hηy] at h
    exact ⟨Ψ, En, E₀, h.mono (add_le_add (mul_le_mul_of_nonneg_right (by linarith) hQ0) le_rfl)
      (mul_le_mul_of_nonneg_right (by linarith) hΔj.le)⟩

/-- **The low states of `SU(N)` with quarks of a small mass on every large lattice with two
colours.** The conditions on the lattice are those of
`LGT.YangMills.exists_hasTwoVacua_specialUnitary`: it is connected, with a two-colouring `s`, at
least `n₀` vertices and `q` links and vertices for each vertex; the supports of the terms have at
most `k` sites and a site is in at most `d` of them; and at least `w` links have equal ends for all
fillings other than the two patterns. Let `0 < θ ≤ x₀ a`, `0 < m ≤ x₀ θ`, `|t_e| = θ`,
`|β_p| ≤ K θ`, with
real coefficients, and `j = θ²/(a C_F)`. Then

* if `12 q e^{-|V|/2} j ≤ ε m N`, there is one ground state on the gauge-invariant states with the
  gap `(1 - ε) min (w N j) (m N |V|)`, and at every vertex the mean of the number of the fermions
  differs from that of the filling `s` by at most `ε N`;
* if `m N |V| ≤ (1 - ε) w N j`, there are two orthonormal eigenvectors with energies within
  `(1 + ε) m N |V| + 6 q |V| e^{-|V|/2} j`, and all other energies are at least `(1 - ε) w N j`
  above the lower end of this interval. -/
theorem exists_lowStates_specialUnitary_mass {N : ℕ} (hN : 3 ≤ N)
    [MeasurableSpace (specialUnitaryGroup (Fin N) ℂ)] [BorelSpace (specialUnitaryGroup (Fin N) ℂ)]
    (μ : Measure (specialUnitaryGroup (Fin N) ℂ)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    [μ.IsOpenPosMeasure] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : ι → lieAlgebra (specialUnitaryHom (Fin N))} (hT : IsColourBasis T) :
    ∃ (κ : Type) (b : Module.Basis κ ℂ (Space (specialUnitaryHom (Fin N)))) (ev : κ → ℝ) (o : κ),
      IsLinkBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup T b ev o
        (fundamentalCasimir (Fin N)) ∧
      ∀ (k d q : ℕ) {w K ε : ℝ}, 1 ≤ w → 1 ≤ K → 0 < ε → ε < 1 →
      ∃ (x₀ : ℝ) (n₀ : ℕ), 0 < x₀ ∧ ∀ {V E P : Type} [DecidableEq V] [DecidableEq E]
        [Fintype V] [Fintype E] [Fintype P] [Nontrivial V] {Λ : Lattice V E}
        {plaq : P → Σ x : V, Λ.Path x x} {β : P → ℂ} {t : E → ℂ} {s : V → Bool} {a θ m j : ℝ}
        (r : V ↪ ℕ), n₀ ≤ Fintype.card V → Fintype.card (E ⊕ V) = q * Fintype.card V →
        (∀ e, s (Λ.dst e) = !s (Λ.src e)) →
        (∀ A : Set V, (∀ e, Λ.src e ∈ A ↔ Λ.dst e ∈ A) → (∀ v, v ∈ A) ∨ ∀ v, v ∉ A) →
        (∀ p, (plaq p).2.linkList.Nodup) → (∀ p, (plaq p).2.steps.length = 4) →
        (∀ p, 2 ≤ (plaq p).2.links.card) →
        (∀ p p', (plaq p).2.links = (plaq p').2.links → p = p') →
        (∀ i, (quarkSites Λ plaq i).card ≤ k) →
        (∀ s, (Finset.univ.filter fun i ↦ s ∈ quarkSites Λ plaq i).card ≤ d) →
        (∀ m : V → ℕ, (∀ v, m v = 0 ∨ m v = N) → (∃ v, m v ≠ if s v then N else 0) →
          (∃ v, m v ≠ if s v then 0 else N) →
            w ≤ ∑ e, wallEnergy N (m (Λ.src e)) (m (Λ.dst e))) →
        0 < a → 0 < θ → θ ≤ x₀ * a → 0 < m → m ≤ x₀ * θ → (∀ e, star (t e) = t e) →
        (∀ e, ‖t e‖ = θ) → (∀ p, star (β p) = β p) → (∀ p, ‖β p‖ ≤ K * θ) →
        j = θ ^ 2 / (a * fundamentalCasimir (Fin N)) →
        (12 * q * Real.exp (-(Fintype.card V / 2)) * j ≤ ε * (m * N) →
          ∃ (Ψ : ConfigL2 (E ⊕ V) (κ × Finset (Fin N))) (E₀ : ℝ),
            IsGappedGroundStateOn (physicalSubspace b (FermionFock.basis (Fin N)) Λ
              (fun _ : V ↦ FermionFock.matter (specialUnitaryHom (Fin N))) o ∅)
              (MatterLattice.latticeEnergy ev (fun _ ↦ a) (staggeredEnergy (Fin N) m s))
              (∑ i, quarkTerm b Λ plaq β t r i) Ψ E₀
              ((1 - ε) * min (w * N * j) (m * N * Fintype.card V)) ∧
            ∀ v, ∑' x, defect s v x * ‖Ψ x‖ ^ 2 ≤ ε * N) ∧
        (m * N * Fintype.card V ≤ (1 - ε) * (w * N * j) →
          ∃ (Ψ : Bool → ConfigL2 (E ⊕ V) (κ × Finset (Fin N))) (En : Bool → ℝ) (E₀ : ℝ),
            IsGappedGroundSpaceOn (physicalSubspace b (FermionFock.basis (Fin N)) Λ
              (fun _ : V ↦ FermionFock.matter (specialUnitaryHom (Fin N))) o ∅)
              (MatterLattice.latticeEnergy ev (fun _ ↦ a) (staggeredEnergy (Fin N) m s))
              (∑ i, quarkTerm b Λ plaq β t r i) Ψ En E₀
              ((1 + ε) * (m * N * Fintype.card V) +
                6 * (q * Fintype.card V) * Real.exp (-(Fintype.card V / 2)) * j)
              ((1 - ε) * (w * N * j))) := by
  have : NeZero N := ⟨by omega⟩
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 (by omega)
  obtain ⟨κ, b, ev, o, u₀, hb, ⟨f, hUl⟩, hu, hdual, hQ, hmodel⟩ := exists_isQuarkModel_torus hN μ hT
  refine ⟨κ, b, ev, o, hb, ?_⟩
  intro k d q w K ε hw hK hε hε1
  set C := fundamentalCasimir (Fin N) with hCdef
  have hC : 0 < C := fundamentalCasimir_pos
  have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
  obtain ⟨x₀, n₀, hx₀, H⟩ := hb.exists_lowStates_mass hT hC (fun g ↦ g.2.2) hUl hu (by nlinarith) hQ
    k d q hK (Δ₁ := w * N) (by nlinarith) hε hε1
  refine ⟨x₀, n₀, hx₀, ?_⟩
  intro V E P _ _ _ _ _ _ Λ plaq β t s a θ m j r hn hcard hs hconn hnd hp h2 hinj hk hd hwall ha hθ
    hθa hm0 hmθ ht hteq hβ hβle hj
  have hm := isQuarkModel_splitEnergy (Λ := Λ) (plaq := plaq) hb hC hu
    hT.sum_mul_self_eq_fundamentalCasimir hC ha hnd h2 hinj
  have htr : ∀ f (e : E) g,
      Commute (diagonalEnd b fun k ↦ (splitEnergy (fun _ ↦ a) ev u₀ f e k : ℂ))
      (leftHom (specialUnitaryHom (Fin N)) g) ∧
        Commute (diagonalEnd b fun k ↦ (splitEnergy (fun _ ↦ a) ev u₀ f e k : ℂ))
          (rightHom (specialUnitaryHom (Fin N)) g) := fun f _ g ↦
    have : Fact (1 < 2) := ⟨one_lt_two⟩
    (hmodel 2 1 a ha).2 f (0, 0) g
  have hne : ∀ e, Λ.src e ≠ Λ.dst e := fun e h ↦ by
    have h1 := hs e
    rw [← h] at h1
    cases h2 : s (Λ.src e) <;> simp [h2] at h1
  -- the charge conjugation
  obtain ⟨Cj, hCj, -, hCp, hCe⟩ := hb.exists_isConjugationOp hT hUl (fun g ↦ g.2.2) Λ r plaq
    hβ ht isDualHom_specialUnitaryConj continuous_specialUnitaryConj surjective_specialUnitaryConj
    (η := fun v ↦ if s v then 1 else -1) (fun v ↦ by split_ifs <;> norm_num)
    (u := splitEnergy (fun _ ↦ a) ev u₀) fun f e ↦
      commute_splitEnergy_of_commute hb.casimir_eq (commute_dualLink_casimir _ hT) hdual _ f e
  have hCt : ∀ i, Commute Cj (quarkTerm b Λ plaq β t r i) := by
    rintro (p | e)
    · exact hCp p
    · refine hCe e (hne e) ?_
      rw [hs]
      cases s (Λ.src e) <;> simp
  -- the energy above the patterns
  have hNF : (0 : ℝ) < Fintype.card (Fin N) := by exact_mod_cast Fintype.card_pos
  have hj0 : 0 < θ ^ 2 / (a * C) := by positivity
  set J := Fintype.card (Fin N) * θ ^ 2 / (a * C) with hJ
  have hJ0 : 0 < J := by positivity
  have hNj : J / Fintype.card (Fin N) = θ ^ 2 / (a * C) := by rw [hJ]; field_simp
  have hNj' : w * N * j = w * J := by rw [hj, hJ, Fintype.card_fin]; ring
  obtain ⟨z, ζ, hζ, hz⟩ := exists_isPrimitiveRoot_specialUnitaryGroup (Fin N)
  have hl := fun g ↦ (hb.isAdjoint_translations g).1
  have hr := fun g ↦ (hb.isAdjoint_translations g).2
  have h := H (β := β) (t := t) (s := s) (a := a) (θ := θ) (m := m) (j := j) r hn hcard hm
    (fun _ _ ↦ rfl) htr hs hconn hp hCj hCt ha hθ hθa hm0 hmθ hteq hβle hk hd hj
    fun hjw ψ hψ x hx hne ↦ ?_
  · simpa only [Fintype.card_fin] using h
  have hjle : θ ^ 2 / (a * C) ≤ a * C / 4 := by
    rw [← hj] at hj0 ⊢
    nlinarith [mul_le_mul_of_nonneg_right (by nlinarith : 1 ≤ w * N) hj0.le]
  rw [hNj'] at hjw ⊢
  have hE : IsPatternEnergy (Fin N) o (splitEnergy (E := E) (fun _ ↦ a) ev u₀) J (a * C / 4)
      (a * C / 4) := ⟨hm.vacuum, hm.le_electric, hJ0, hNj.trans_le hjle, hNj.trans_le hjle⟩
  refine le_sum_patternEnergy hE hs hjw hjw (fun h0 h1 h2 ↦ ?_) hne
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ hJ0.le
  simp only [Fintype.card_fin] at h1 h2 ⊢
  refine hwall (fun v ↦ (x (.inr v)).2.card) (fun v ↦ ?_) h1 h2
  simpa using card_eq_of_mem_physicalSubspace hl hr specialUnitaryHom_mem_unitaryGroup hb.vacuum
    (IsPrimitiveRoot.coe_units_iff.2 hζ) hz hψ hx h0 v

/-- **`SU(N)` with staggered quarks of a small mass at strong coupling.** Let `N ≥ 3`. There is an
eigenbasis `b` of the electric energy of a link of `SU(N)`, such that for every dimension `D ≥ 1`
and all `K ≥ 1`, `0 < ε < 1` there are `x₀ > 0` and `L₀` with the following property. Let `L ≥ L₀`
be even, and let `s` be a two-colouring of the torus `(ℤ/L)^D`. Let the hopping amplitudes `t_e` be
real with `|t_e| = θ`, `0 < θ ≤ x₀ a`, let the coefficients of the plaquettes be real with
`|β_p| ≤ K θ`, and let `0 < m ≤ x₀ θ`. Let `H` be the Kogut–Susskind Hamiltonian with one species of
fermions, the staggered mass `m` (`LGT.YangMills.staggeredEnergy`) and no truncation, on the
gauge-invariant states, and `j = θ²/(a C_F)`. Then

* if `12 (D + 1) e^{-L^D/2} j ≤ ε m N`, then `H` has one ground state with the gap
  `(1 - ε) min (2 D N j) (m N L^D)`, and at every vertex the mean number of the fermions differs by
  at most `ε N` from that of the filling `s`, which has `N` fermions at the vertices with `s v` and
  none at the others;
* if `m N L^D ≤ (1 - ε) 2 D N j`, then `H` has two orthonormal eigenvectors with energies within
  `(1 + ε) m N L^D + 6 (D + 1) L^D e^{-L^D/2} j`, and all other energies are at least
  `(1 - ε) 2 D N j` above the lower end of this interval;
* at least one of the two conditions holds.

`x₀` and `L₀` depend on `N`, `D`, `K` and `ε` only. -/
theorem exists_lowStates_torus_mass {N : ℕ} (hN : 3 ≤ N)
    [MeasurableSpace (specialUnitaryGroup (Fin N) ℂ)] [BorelSpace (specialUnitaryGroup (Fin N) ℂ)]
    (μ : Measure (specialUnitaryGroup (Fin N) ℂ)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    [μ.IsOpenPosMeasure] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : ι → lieAlgebra (specialUnitaryHom (Fin N))} (hT : IsColourBasis T) :
    ∃ (κ : Type) (b : Module.Basis κ ℂ (Space (specialUnitaryHom (Fin N)))) (ev : κ → ℝ) (o : κ),
      IsLinkBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup T b ev o
        (fundamentalCasimir (Fin N)) ∧
      ∀ (D : ℕ), 1 ≤ D → ∀ (K ε : ℝ), 1 ≤ K → 0 < ε → ε < 1 →
      ∃ (x₀ : ℝ) (L₀ : ℕ), 0 < x₀ ∧ ∀ (L : ℕ) [NeZero L], Even L → L₀ ≤ L →
        ∀ {a θ m j : ℝ} {t : (Fin D → ZMod L) × Fin D → ℂ}
          {β : (Fin D → ZMod L) × {μν : Fin D × Fin D // μν.1 < μν.2} → ℂ}
          {s : (Fin D → ZMod L) → Bool} (r : (Fin D → ZMod L) ↪ ℕ),
        (∀ e, s ((hypercubicTorus L D).dst e) = !s ((hypercubicTorus L D).src e)) →
        0 < a → 0 < θ → θ ≤ x₀ * a → 0 < m → m ≤ x₀ * θ → (∀ e, star (t e) = t e) →
        (∀ e, ‖t e‖ = θ) → (∀ p, star (β p) = β p) → (∀ p, ‖β p‖ ≤ K * θ) →
        j = θ ^ 2 / (a * fundamentalCasimir (Fin N)) →
        (12 * (D + 1) * Real.exp (-(L ^ D / 2)) * j ≤ ε * (m * N) →
          ∃ (Ψ : ConfigL2 (((Fin D → ZMod L) × Fin D) ⊕ (Fin D → ZMod L)) (κ × Finset (Fin N)))
            (E₀ : ℝ), IsGappedGroundStateOn (physicalSubspace b (FermionFock.basis (Fin N))
              (hypercubicTorus L D)
              (fun _ ↦ FermionFock.matter (specialUnitaryHom (Fin N))) o ∅)
              (MatterLattice.latticeEnergy ev (fun _ ↦ a) (staggeredEnergy (Fin N) m s))
              (∑ i, quarkTerm b (hypercubicTorus L D) (hypercubicSquares L D) β t r i) Ψ E₀
              ((1 - ε) * min (2 * D * N * j) (m * N * L ^ D)) ∧
            ∀ v, ∑' x, defect s v x * ‖Ψ x‖ ^ 2 ≤ ε * N) ∧
        (m * N * L ^ D ≤ (1 - ε) * (2 * D * N * j) →
          ∃ (Ψ : Bool →
              ConfigL2 (((Fin D → ZMod L) × Fin D) ⊕ (Fin D → ZMod L)) (κ × Finset (Fin N)))
            (En : Bool → ℝ) (E₀ : ℝ), IsGappedGroundSpaceOn (physicalSubspace b
              (FermionFock.basis (Fin N)) (hypercubicTorus L D)
              (fun _ ↦ FermionFock.matter (specialUnitaryHom (Fin N))) o ∅)
              (MatterLattice.latticeEnergy ev (fun _ ↦ a) (staggeredEnergy (Fin N) m s))
              (∑ i, quarkTerm b (hypercubicTorus L D) (hypercubicSquares L D) β t r i) Ψ En E₀
              ((1 + ε) * (m * N * L ^ D) + 6 * ((D + 1) * L ^ D) * Real.exp (-(L ^ D / 2)) * j)
              ((1 - ε) * (2 * D * N * j))) ∧
        (12 * (D + 1) * Real.exp (-(L ^ D / 2)) * j ≤ ε * (m * N) ∨
          m * N * L ^ D ≤ (1 - ε) * (2 * D * N * j)) := by
  obtain ⟨κ, b, ev, o, hb, H⟩ := exists_lowStates_specialUnitary_mass hN μ hT
  refine ⟨κ, b, ev, o, hb, fun D hD K ε hK hε hε1 ↦ ?_⟩
  have hD0 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
  obtain ⟨x₀, n₀, hx₀, H⟩ := H (12 * D) (12 * D ^ 2) (D + 1) (w := 2 * D) (by linarith) hK hε hε1
  obtain ⟨n₁, hn₁⟩ := exists_volume (D + 1) (w := ε * (1 - ε)) (mul_pos hε (by linarith))
  refine ⟨x₀, max (max n₀ n₁) 2, hx₀, ?_⟩
  intro L _ hLeven hL a θ m j t β s r hs ha hθ hθa hm0 hmθ ht hteq hβ hβle hj
  have hL2 : 2 ≤ L := (le_max_right _ _).trans hL
  have hLn : max n₀ n₁ ≤ L := (le_max_left _ _).trans hL
  have : Fact (1 < L) := ⟨hL2⟩
  have : Nonempty (Fin D) := ⟨⟨0, hD⟩⟩
  have : Nontrivial (ZMod L) := ZMod.nontrivial_iff.2 (by omega)
  have hcardV : Fintype.card (Fin D → ZMod L) = L ^ D := by simp [ZMod.card]
  have hcard : Fintype.card (((Fin D → ZMod L) × Fin D) ⊕ (Fin D → ZMod L)) =
      (D + 1) * Fintype.card (Fin D → ZMod L) := by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; ring
  have hLD : L ≤ L ^ D := Nat.le_self_pow (by omega) L
  have hj0 : 0 < j := by
    have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 (by omega)
    have := fundamentalCasimir_pos (n := Fin N)
    rw [hj]; positivity
  have h := H (Λ := hypercubicTorus L D) (plaq := hypercubicSquares L D) (β := β) (t := t)
    (s := s) r (by rw [hcardV]; exact ((le_max_left _ _).trans hLn).trans hLD) hcard
    hs (MatterSites.hypercubicTorus_connected hL2) (fun p ↦ (hypercubicSquares_nodup p).1)
    (fun p ↦ (hypercubicSquares_nodup p).2)
    (fun p ↦ by rw [card_links_hypercubicSquares]; omega)
    (fun p p' ↦ links_hypercubicSquares_injective) card_quarkSites_torus_le
    card_filter_quarkSites_torus_le
    (fun m hm h0 h1 ↦ two_mul_le_sum_wallEnergy hL2 (by omega) (fun x i ↦ hs (x, i)) hm h0 h1)
    ha hθ hθa hm0 hmθ ht hteq hβ hβle hj
  simp only [hcardV, Nat.cast_pow, Nat.cast_add, Nat.cast_one] at h
  refine ⟨h.1, h.2, ?_⟩
  -- one of the two conditions holds
  refine or_iff_not_imp_right.2 fun h0 ↦ ?_
  rw [not_le] at h0
  have h1 := hn₁ (L ^ D) (((le_max_right _ _).trans hLn).trans hLD)
  have h2 : (0 : ℝ) < (L : ℝ) ^ D := by
    have : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
    positivity
  have h3 : -(1 / 2 * ((L ^ D : ℕ) : ℝ)) = -((L : ℝ) ^ D / 2) := by push_cast; ring
  rw [h3] at h1
  push_cast at h1
  refine le_of_mul_le_mul_right ?_ h2
  have h4 : (1 : ℝ) ≤ D * N := by nlinarith
  calc 12 * (D + 1) * Real.exp (-((L : ℝ) ^ D / 2)) * j * (L : ℝ) ^ D
      = 2 * (6 * ((D + 1) * (L : ℝ) ^ D) * Real.exp (-((L : ℝ) ^ D / 2))) * j := by ring
    _ ≤ 2 * (ε * (1 - ε)) * j := by gcongr
    _ = ε * ((1 - ε) * (2 * 1 * j)) := by ring
    _ ≤ ε * ((1 - ε) * (2 * (D * N) * j)) := by
        have : 0 ≤ 1 - ε := by linarith
        gcongr
    _ = ε * ((1 - ε) * (2 * D * N * j)) := by ring
    _ ≤ ε * (m * N * (L : ℝ) ^ D) := mul_le_mul_of_nonneg_left h0.le hε.le
    _ = _ := by ring

end YangMills

end LGT

end
