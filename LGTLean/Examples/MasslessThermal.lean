/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CompactGroupPhysicalThermal
import LGTLean.Examples.MasslessRelativeBound
import LGTLean.Examples.MasslessVacuaTorus
import LGTLean.Models.YangMills.PatternPartition
import LGTLean.Realization.CasimirPartition
import LGTLean.Realization.FermionScreening
import LGTLean.Reduction.ThermalRelativeBound

/-!
# Massless quarks at strong coupling and low temperature

The Kogut–Susskind Hamiltonian of `SU(N)`, `N ≥ 3`, with one species of massless fermions on
`(ℤ/L)^D`, without a truncation of the links, at strong coupling and a fixed lattice spacing. A link
`(x, y)` is *bad* in a configuration if `(n_x, n_y)` is neither `(0, N)` nor `(N, 0)`
(`LGT.YangMills.badLink`). In the two vacua almost no link is bad.

`LGT.YangMills.exists_sum_mean_badLink_le_torus`: **for `D ≥ 1`, `K ≥ 1` and `ε > 0` there are
`x₀ > 0`, `y₀` and `L₀`, such that for `θ ≤ x₀ a` and even `L ≥ L₀` the mean number of bad links in
the Gibbs state on the gauge-invariant states is at most `ε D L^D`, if the temperature is at most
`j / y₀`, `j = θ²/(a C_F)`.** The bound is uniform in the volume. The theorem holds on every large
connected lattice with two colours and supports of bounded size
(`LGT.YangMills.IsLinkBasis.exists_sum_mean_badLink_le`), and the Gibbs state exists on every finite
lattice (`LGT.YangMills.IsLinkBasis.exists_isThermalFamily`).

*Proof.* In a frame that a nearly local unitary operator `U` defines, `H` is bounded from below by
its ground energy and half of the energy `u₀` of the flux and the walls
(`LGT.YangMills.IsLinkBasis.exists_relative_bound`). By the variational principle
`tr(ρ U* u₀ U)` is at most `C T log ∑_x e^{-u₀(x)/(C T)}`, up to an exponentially small term
(`LGT.IsThermalFamily.mean_energy_le_of_relative`), and the sum is that of independent links up to a
factor `2^N` (`LGT.YangMills.MatterSites.IsPatternEnergy.tsum_exp_neg_le`). A bad link has an energy
of at least `j`, and `U` changes the probability of a bad link by a small number.

*What is not stated.* Long-range order at positive temperature. That a density of bad links is
exponentially improbable in the volume is the theorem of `LGTLean/Examples/MasslessWalls.lean`. For
`D = 1` a small density of bad links does not exclude that the density of fermions is not ordered;
the theorem says nothing on this.
-/

open Filter ManyBody MeasureTheory Topology LGT.FluxTail LGT.LocalCutoff LGT.PatternGap
  LGT.ProductVacuum
open Matrix (specialUnitaryGroup)
open scoped lp InnerProductSpace TensorProduct

noncomputable section

universe uκ um uV uE

namespace LGT

namespace YangMills

open MatterSites RepFunctions GaugeSystem

/-- **The configurations with a bad link** `e`: those in which the numbers of fermions at its two
ends are not `0` and `N` or `N` and `0`. -/
def badLink {n κ V E : Type*} [Fintype n] (Λ : Lattice V E) (e : E) :
    Set (E ⊕ V → κ × Finset n) :=
  {x | ¬(((x (.inr (Λ.src e))).2.card = 0 ∧ (x (.inr (Λ.dst e))).2.card = Fintype.card n) ∨
    ((x (.inr (Λ.src e))).2.card = Fintype.card n ∧ (x (.inr (Λ.dst e))).2.card = 0))}

/-- Every bad link has an energy of at least `J/N`. -/
theorem MatterSites.IsPatternEnergy.mul_sum_badLink_le {n κ V E : Type*} [Fintype n]
    [Nonempty n] [Fintype V]
    [Fintype E] {Λ : Lattice V E} {o : κ} {u : Bool → E → κ → ℝ} {J Ji Je : ℝ}
    (hE : IsPatternEnergy n o u J Ji Je) (x : E ⊕ V → κ × Finset n) :
    J / Fintype.card n * ∑ e, (badLink Λ e).indicator 1 x ≤ ∑ i, patternEnergy Λ o u J Ji i x := by
  classical
  have h0 := hE.nonneg (Λ := Λ)
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Finset.mul_sum]
  refine le_add_of_le_of_nonneg (Finset.sum_le_sum fun e _ ↦ ?_)
    (Finset.sum_nonneg fun s _ ↦ h0 _ x)
  rw [Fintype.sum_bool]
  refine le_add_of_nonneg_of_le (h0 _ x) ?_
  by_cases hx : x ∈ badLink Λ e
  · rw [Set.indicator_of_mem hx, Pi.one_apply, mul_one]
    refine (hE.eq_zero_or_le _ x).resolve_left fun h1 ↦ ?_
    obtain ⟨-, f, h2, h3⟩ := hE.of_eq_zero h1
    refine hx ?_
    rw [h2, h3, card_fill, card_fill]
    cases f <;> simp
  · rw [Set.indicator_of_notMem hx, mul_zero]
    exact h0 _ x

/-- **The mean number of bad links at positive temperature.** Let `ψ_k` be the eigenvectors of a
Hamiltonian on a connected lattice with Gibbs weights at the inverse temperature `b₀`, let `U` be
unitary with `‖U A - A U‖ ≤ s` for the projections `A` on the configurations with a bad link, and
let `c ⟨U ψ, u₀ U ψ⟩ ≤ ⟨ψ, H ψ⟩ - E₀ + δ` with the energy `u₀` of the patterns. -/
theorem MatterSites.IsPatternEnergy.sum_mean_badLink_le {n κ V E η : Type*} [Fintype n]
    [Nonempty n] [Fintype V] [Fintype E] [Nonempty V] {Λ : Lattice V E}
    {o : κ} {u : Bool → E → κ → ℝ} {J Ji Je : ℝ} (hE : IsPatternEnergy n o u J Ji Je)
    (hconn : ∀ A : Set V, (∀ e, Λ.src e ∈ A ↔ Λ.dst e ∈ A) → (∀ v, v ∈ A) ∨ ∀ v, v ∉ A)
    {ev : κ → ℝ} {α r c b₀ : ℝ} (hαu : ∀ e k, α * ev k ≤ u false e k + u true e k)
    (hc : 0 < c) (hb₀ : 0 < b₀) (hr0 : 0 ≤ r)
    (hs : Summable fun k ↦ Real.exp (-(c * b₀ / 2 * (α * ev k))))
    (hr : ∑' k, Real.exp (-(c * b₀ / 2 * (α * ev k))) ≤ 1 + r)
    {d : (E ⊕ V → κ × Finset n) → ℝ} {T U : ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ]
      ConfigL2 (E ⊕ V) (κ × Finset n)} {ψ : η → ConfigL2 (E ⊕ V) (κ × Finset n)} {lam p : η → ℝ}
    {z E₀ δ s : ℝ} (h : IsThermalFamily d T b₀ ψ lam p z)
    (hU : ∀ φ χ, ⟪U φ, U χ⟫_ℂ = ⟪φ, χ⟫_ℂ)
    (hUs : ∀ e, ‖U * cut (badLink Λ e) - cut (badLink Λ e) * U‖ ≤ s)
    (hidle : ∀ k x, (¬∀ s, idleValue o ∅ s x = 1) → U (ψ k) x = 0)
    (hrel : ∀ k, Summable (fun x ↦ (∑ i, patternEnergy Λ o u J Ji i x) * ‖U (ψ k) x‖ ^ 2) ∧
      c * ∑' x, (∑ i, patternEnergy Λ o u J Ji i x) * ‖U (ψ k) x‖ ^ 2 ≤ lam k - E₀ + δ)
    (hlow : ∃ k, lam k ≤ E₀ + δ) :
    ∑ e, ∑' k, p k * ‖cut (badLink Λ e) (ψ k)‖ ^ 2 ≤
      2 / (c * (b₀ * (J / Fintype.card n))) * (Fintype.card n * Real.log 2 + Fintype.card E *
        (r + 4 ^ Fintype.card n * Real.exp (-(c / 2 * (b₀ * (J / Fintype.card n)))))) +
          4 * δ / (c * (J / Fintype.card n)) + s * Fintype.card E := by
  classical
  have hj := hE.div_pos
  set j := J / Fintype.card n with hjdef
  obtain ⟨h1, h2⟩ := hE.tsum_exp_neg_le (Λ := Λ) hconn hαu (b := c * b₀ / 2) (by positivity) hs hr
  set S := {x : E ⊕ V → κ × Finset n | ∀ s, idleValue o ∅ s x = 1} with hS
  set x₁ := 4 ^ Fintype.card n * Real.exp (-(c * b₀ / 2 * j)) with hx₁
  have hx₁0 : 0 < x₁ := by positivity
  have hw0 : ∀ x : E ⊕ V → κ × Finset n, 0 ≤ ∑ i, patternEnergy Λ o u J Ji i x := fun x ↦
    Finset.sum_nonneg fun i _ ↦ hE.nonneg i x
  have horth : Orthonormal ℂ fun k ↦ U (ψ k) := by
    refine ⟨fun k ↦ ?_, fun k l hkl ↦ (hU _ _).trans (h.orthonormal.2 hkl)⟩
    rw [@norm_eq_sqrt_re_inner ℂ, hU, ← @norm_eq_sqrt_re_inner ℂ, h.orthonormal.1 k]
  obtain ⟨h3, h4⟩ := h.mean_energy_le_of_relative hb₀ hw0 hc h1 h2 horth (fun k x hx ↦ hidle k x hx)
    (fun k ↦ (hrel k).1.hasSum) (fun k ↦ (hrel k).2) hlow
  have h5 := h.sum_mean_cut_le hj (B := badLink Λ) (S := S)
    (fun x _ ↦ hE.mul_sum_badLink_le x) hU hUs (fun k x hx ↦ hidle k x hx)
    (fun k ↦ (hrel k).1.hasSum) h3
  -- the logarithm of the partition function
  have h6 : Real.log (2 ^ Fintype.card n * ((1 + r) * (1 + x₁)) ^ Fintype.card E) ≤
      Fintype.card n * Real.log 2 + Fintype.card E * (r + x₁) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
      Real.log_mul (by positivity) (by positivity)]
    have h7 := Real.log_le_sub_one_of_pos (show 0 < 1 + r by positivity)
    have h8 := Real.log_le_sub_one_of_pos (show 0 < 1 + x₁ by positivity)
    have h9 : (0 : ℝ) ≤ Fintype.card E := Nat.cast_nonneg _
    nlinarith
  refine h5.trans (add_le_add ?_ le_rfl)
  have h7 : c / 2 * (b₀ * j) = c * b₀ / 2 * j := by ring
  rw [div_le_iff₀ hj, h7]
  refine h4.trans ?_
  have h8 := mul_le_mul_of_nonneg_left (add_le_add_left h6 (2 * b₀ * δ))
    (show 0 ≤ 2 / (c * b₀) by positivity)
  refine (le_of_eq ?_).trans (h8.trans (le_of_eq ?_))
  · ring
  · rw [← hx₁]
    generalize (Fintype.card n * Real.log 2 + Fintype.card E * (r + x₁) : ℝ) = y
    field_simp
    ring

/-- **The transformed eigenvectors.** The conclusions of
`LGT.YangMills.IsLinkBasis.exists_relative_bound` for `U`, `E₀` and `δ` and the eigenvectors `ψ_k`
of a Gibbs state on the gauge-invariant states: `U` preserves the inner products, `U ψ_k` vanishes
where an idle factor is not in the vacuum, `c' ⟨U ψ_k, u₀ U ψ_k⟩ ≤ λ_k - E₀ + δ`, and one eigenvalue
is at most `E₀ + δ`. -/
theorem relative_eigenvectors {G : Type*} [Group G] {n : Type*} [Fintype n] [LinearOrder n]
    {D : G →* Matrix n n ℂ} {κ V E P η : Type*}
    [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] [Fintype P]
    {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ}
    {Λ : Lattice V E} {plaq : P → Σ x : V, Λ.Path x x} {β : P → ℂ} {t : E → ℂ}
    {u : Bool → E → κ → ℝ} {J Je a c' b₀ δ E₀ : ℝ} {r : V ↪ ℕ}
    (hTs : IsSelfAdjoint (∑ i, quarkTerm b Λ plaq β t r i))
    {U : ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n)}
    (hUu : U ∈ unitary (ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n)))
    (hUF : ∀ ψ ∈ physicalSubspace b (FermionFock.basis n) Λ (fun _ : V ↦ FermionFock.matter D) o ∅,
      U ψ ∈ physicalSubspace b (FermionFock.basis n) Λ (fun _ : V ↦ FermionFock.matter D) o ∅)
    (hform : ∀ ψ ∈ physicalSubspace b (FermionFock.basis n) Λ
        (fun _ : V ↦ FermionFock.matter D) o ∅, ∀ φ : ConfigL2 (E ⊕ V) (κ × Finset n),
      (∀ x, φ x = MatterLattice.latticeEnergy ev (fun _ ↦ a) (fun _ _ ↦ 0) x * ψ x) →
      Summable (fun x ↦ (∑ i, patternEnergy Λ o u J Je i x) * ‖U ψ x‖ ^ 2) ∧
      c' * ∑' x, (∑ i, patternEnergy Λ o u J Je i x) * ‖U ψ x‖ ^ 2 ≤
        (⟪ψ, φ + (∑ i, quarkTerm b Λ plaq β t r i) ψ⟫_ℂ).re - E₀ * ‖ψ‖ ^ 2 + δ * ‖ψ‖ ^ 2)
    (hχ : ∃ χ ∈ physicalSubspace b (FermionFock.basis n) Λ (fun _ : V ↦ FermionFock.matter D) o ∅,
      ‖χ‖ = 1 ∧ ∃ φ : ConfigL2 (E ⊕ V) (κ × Finset n), ‖φ‖ ≤ δ ∧
      ∀ x, MatterLattice.latticeEnergy ev (fun _ ↦ a) (fun _ _ ↦ 0) x * χ x +
        (∑ i, quarkTerm b Λ plaq β t r i) χ x = E₀ * χ x + φ x)
    {ψ : η → ConfigL2 (E ⊕ V) (κ × Finset n)} {lam p : η → ℝ} {z : ℝ}
    (h : IsThermalFamily (MatterLattice.latticeEnergy ev (fun _ ↦ a) fun _ _ ↦ 0)
      (∑ i, quarkTerm b Λ plaq β t r i) b₀ ψ lam p z)
    (hψ : ∀ k, ψ k ∈ physicalSubspace b (FermionFock.basis n) Λ
      (fun _ : V ↦ FermionFock.matter D) o ∅)
    (hcompl : ∀ x ∈ physicalSubspace b (FermionFock.basis n) Λ
      (fun _ : V ↦ FermionFock.matter D) o ∅, HasSum (fun k ↦ ‖⟪ψ k, x⟫_ℂ‖ ^ 2) (‖x‖ ^ 2)) :
    (∀ φ χ, ⟪U φ, U χ⟫_ℂ = ⟪φ, χ⟫_ℂ) ∧
      (∀ k x, (¬∀ s, idleValue o ∅ s x = 1) → U (ψ k) x = 0) ∧
      (∀ k, Summable (fun x ↦ (∑ i, patternEnergy Λ o u J Je i x) * ‖U (ψ k) x‖ ^ 2) ∧
        c' * ∑' x, (∑ i, patternEnergy Λ o u J Je i x) * ‖U (ψ k) x‖ ^ 2 ≤ lam k - E₀ + δ) ∧
      ∃ k, lam k ≤ E₀ + δ := by
  classical
  have hU2 : ∀ ψ, star U (U ψ) = ψ := DFunLike.congr_fun (Unitary.mem_iff.1 hUu).1
  have hUin : ∀ φ χ, ⟪U φ, U χ⟫_ℂ = ⟪φ, χ⟫_ℂ := fun φ χ ↦ by
    rw [← ContinuousLinearMap.adjoint_inner_right]
    exact congrArg _ (hU2 χ)
  have hrel : ∀ k, Summable (fun x ↦ (∑ i, patternEnergy Λ o u J Je i x) *
      ‖U (ψ k) x‖ ^ 2) ∧ c' * ∑' x, (∑ i, patternEnergy Λ o u J Je i x) *
        ‖U (ψ k) x‖ ^ 2 ≤ lam k - E₀ + δ := fun k ↦ by
    have h1 := hform (ψ k) (hψ k) ((lam k : ℂ) • ψ k - (∑ i, quarkTerm b Λ plaq β t r i) (ψ k))
      fun x ↦ by
        have h2 := h.eigen k x
        change (lam k : ℂ) * ψ k x - (∑ i, quarkTerm b Λ plaq β t r i) (ψ k) x = _
        linear_combination -h2
    have h2 : (⟪ψ k, (lam k : ℂ) • ψ k⟫_ℂ).re = lam k := by
      rw [inner_smul_right, inner_self_eq_norm_sq_to_K, h.orthonormal.1 k]
      simp
    rwa [sub_add_cancel, h2, h.orthonormal.1 k, one_pow, mul_one, mul_one] at h1
  have hlow : ∃ k, lam k ≤ E₀ + δ := by
    obtain ⟨χ, hχF, hχ1, φ, hφ, hHχ⟩ := hχ
    have h1 := hcompl χ hχF
    rw [hχ1, one_pow] at h1
    exact h.exists_eigenvalue_le hTs h1 hHχ hφ
  refine ⟨hUin, fun k x hx ↦ ?_, hrel, hlow⟩
  push Not at hx
  obtain ⟨s, hs⟩ := hx
  exact (hUF _ (hψ k)).2 x s hs

/-- **The mean number of bad links from the relative bound.** The setting is that of
`LGT.YangMills.IsLinkBasis.exists_relative_bound`, whose conclusions for `U`, `E₀`, `δ` and
`σ = B w + 8 τ` are hypotheses here, with `c' = 1 - B w > 0`. The Gibbs state is that on the
gauge-invariant states at the inverse temperature `b₀`, and `r` is a bound of the partition function
of a link. -/
theorem MatterSites.IsQuarkModel.sum_mean_badLink_le_of_relative {G : Type*} [Group G]
    {n : Type*} [Fintype n] [LinearOrder n] [Nonempty n] {D : G →* Matrix n n ℂ}
    {κ ι V E P η : Type*} [Fintype ι]
    [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] [Fintype P] [Nonempty V]
    {T : ι → lieAlgebra D} {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ}
    {Λ : Lattice V E} {plaq : P → Σ x : V, Λ.Path x x} {β : P → ℂ} {t : E → ℂ}
    {u : Bool → E → κ → ℝ} {J Je a C c' b₀ R δ σ E₀ : ℝ} {r : V ↪ ℕ}
    (hm : IsQuarkModel n T plaq o ev (fun _ ↦ a) u C Je)
    (hE : IsPatternEnergy n o u J Je Je)
    (hconn : ∀ A : Set V, (∀ e, Λ.src e ∈ A ↔ Λ.dst e ∈ A) → (∀ v, v ∈ A) ∨ ∀ v, v ∉ A)
    (hTs : IsSelfAdjoint (∑ i, quarkTerm b Λ plaq β t r i))
    {U : ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n)}
    (hUu : U ∈ unitary (ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n)))
    (hUF : ∀ ψ ∈ physicalSubspace b (FermionFock.basis n) Λ (fun _ : V ↦ FermionFock.matter D) o ∅,
      U ψ ∈ physicalSubspace b (FermionFock.basis n) Λ (fun _ : V ↦ FermionFock.matter D) o ∅)
    (hform : ∀ ψ ∈ physicalSubspace b (FermionFock.basis n) Λ
        (fun _ : V ↦ FermionFock.matter D) o ∅, ∀ φ : ConfigL2 (E ⊕ V) (κ × Finset n),
      (∀ x, φ x = MatterLattice.latticeEnergy ev (fun _ ↦ a) (fun _ _ ↦ 0) x * ψ x) →
      Summable (fun x ↦ (∑ i, patternEnergy Λ o u J Je i x) * ‖U ψ x‖ ^ 2) ∧
      c' * ∑' x, (∑ i, patternEnergy Λ o u J Je i x) * ‖U ψ x‖ ^ 2 ≤
        (⟪ψ, φ + (∑ i, quarkTerm b Λ plaq β t r i) ψ⟫_ℂ).re - E₀ * ‖ψ‖ ^ 2 + δ * ‖ψ‖ ^ 2)
    (hχ : ∃ χ ∈ physicalSubspace b (FermionFock.basis n) Λ (fun _ : V ↦ FermionFock.matter D) o ∅,
      ‖χ‖ = 1 ∧ ∃ φ : ConfigL2 (E ⊕ V) (κ × Finset n), ‖φ‖ ≤ δ ∧
      ∀ x, MatterLattice.latticeEnergy ev (fun _ ↦ a) (fun _ _ ↦ 0) x * χ x +
        (∑ i, quarkTerm b Λ plaq β t r i) χ x = E₀ * χ x + φ x)
    (hUA : ∀ (X₀ : Finset (E ⊕ V)) (f : (E ⊕ V → κ × Finset n) → ℂ)
      (A : ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n)),
      (∀ ψ x, A ψ x = f x * ψ x) → (∀ x y, (∀ s ∈ X₀, x s = y s) → f x = f y) →
      ‖U * A - A * U‖ ≤ σ * X₀.card * ‖A‖)
    (hσ : 0 ≤ σ) (hc' : 0 < c') (hb₀0 : 0 < b₀) (hR0 : 0 ≤ R)
    (hs1 : Summable fun k ↦ Real.exp (-(c' * b₀ / 2 * (a * ev k))))
    (hs2 : ∑' k, Real.exp (-(c' * b₀ / 2 * (a * ev k))) ≤ 1 + R)
    {ψ : η → ConfigL2 (E ⊕ V) (κ × Finset n)} {lam p : η → ℝ} {z : ℝ}
    (h : IsThermalFamily (MatterLattice.latticeEnergy ev (fun _ ↦ a) fun _ _ ↦ 0)
      (∑ i, quarkTerm b Λ plaq β t r i) b₀ ψ lam p z)
    (hψ : ∀ k, ψ k ∈ physicalSubspace b (FermionFock.basis n) Λ
      (fun _ : V ↦ FermionFock.matter D) o ∅)
    (hcompl : ∀ x ∈ physicalSubspace b (FermionFock.basis n) Λ
      (fun _ : V ↦ FermionFock.matter D) o ∅, HasSum (fun k ↦ ‖⟪ψ k, x⟫_ℂ‖ ^ 2) (‖x‖ ^ 2)) :
    ∑ e, ∑' k, p k * ‖cut (badLink Λ e) (ψ k)‖ ^ 2 ≤
      2 / (c' * (b₀ * (J / Fintype.card n))) * (Fintype.card n * Real.log 2 + Fintype.card E *
        (R + 4 ^ Fintype.card n * Real.exp (-(c' / 2 * (b₀ * (J / Fintype.card n)))))) +
          4 * δ / (c' * (J / Fintype.card n)) + 2 * σ * Fintype.card E := by
  classical
  obtain ⟨hUin, hidle, hrel, hlow⟩ := relative_eigenvectors hTs hUu hUF hform hχ h hψ hcompl
  -- the projections on the configurations with a bad link
  have hsUA : ∀ e, ‖U * cut (badLink Λ e) - cut (badLink Λ e) * U‖ ≤ 2 * σ := fun e ↦ by
    have h1 := hUA {.inr (Λ.src e), .inr (Λ.dst e)}
      (fun x ↦ (((badLink (n := n) (κ := κ) Λ e).indicator 1 x : ℝ) : ℂ)) (cut (badLink Λ e))
      (fun _ _ ↦ rfl) fun x y hxy ↦ by
        have h2 : x ∈ badLink Λ e ↔ y ∈ badLink Λ e := by
          simp only [badLink, Set.mem_ofPred_eq, hxy (.inr (Λ.src e)) (by simp),
            hxy (.inr (Λ.dst e)) (by simp)]
        by_cases hx : x ∈ badLink Λ e
        · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (h2.1 hx)]; rfl
        · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (mt h2.2 hx)]
    refine h1.trans ?_
    have h2 : ‖cut (badLink (n := n) (κ := κ) Λ e)‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun φ ↦ by
        rw [one_mul]; exact norm_cut_apply_le _ _
    have h3 : (({.inr (Λ.src e), .inr (Λ.dst e)} : Finset (E ⊕ V)).card : ℝ) ≤ 2 := by
      exact_mod_cast Finset.card_le_two
    calc _ ≤ σ * 2 * 1 := by gcongr
      _ = 2 * σ := by ring
  exact hE.sum_mean_badLink_le (Λ := Λ) hconn (ev := ev) (α := a) (r := R) (c := c')
    (b₀ := b₀) (fun e k ↦ by rw [hm.add_eq]) hc' hb₀0 hR0 hs1 hs2 h hUin hsUA hidle hrel hlow

/-- The arithmetic of the bound. -/
private theorem badLink_arithmetic {N m : ℕ} {X c' R δ j σ ε : ℝ} (hX0 : 0 < X) (hj : 0 < j)
    (hc' : 1 / 2 ≤ c') (hR : 0 ≤ R) (hε : 0 < ε) (hm : 1 ≤ m)
    (hX : 16 * (N * Real.log 2 + (R + 4 ^ N)) / ε ≤ X) (hδ : δ ≤ j * (ε / 32))
    (hσ : σ ≤ ε / 4) :
    2 / (c' * X) * (N * Real.log 2 + m * (R + 4 ^ N * Real.exp (-(c' / 2 * X)))) +
      4 * δ / (c' * j) + 2 * σ * m ≤ ε * m := by
  have hE1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hlog2 : 0 ≤ N * Real.log 2 :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg one_le_two)
  have h1 : Real.exp (-(c' / 2 * X)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  have h2 : (4 : ℝ) ^ N * Real.exp (-(c' / 2 * X)) ≤ 4 ^ N :=
    mul_le_of_le_one_right (by positivity) h1
  set Y : ℝ := N * Real.log 2 + (R + 4 ^ N) with hY
  have h3 : N * Real.log 2 + m * (R + 4 ^ N * Real.exp (-(c' / 2 * X))) ≤ m * Y := by
    rw [hY, mul_add (m : ℝ) (N * Real.log 2)]
    refine add_le_add (le_mul_of_one_le_left hlog2 hE1) (mul_le_mul_of_nonneg_left ?_ ?_)
    · linarith
    · linarith
  have h4 : 2 / (c' * X) ≤ 4 / X := by
    rw [div_le_div_iff₀ (by positivity) hX0]
    nlinarith
  have h5 : 4 / X * Y ≤ ε / 4 := by
    rw [div_le_iff₀ hε] at hX
    rw [div_mul_eq_mul_div, div_le_iff₀ hX0]
    linarith
  have h6 : 4 * δ / (c' * j) ≤ ε / 4 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hc' (mul_pos hj hε).le]
  calc _ ≤ 4 / X * (m * Y) + ε / 4 + 2 * (ε / 4) * m := by
        refine add_le_add (add_le_add (mul_le_mul h4 h3 ?_ (by positivity)) h6) (by gcongr)
        positivity
    _ = 4 / X * Y * m + ε / 4 * 1 + 2 * (ε / 4) * m := by ring
    _ ≤ ε / 4 * m + ε / 4 * m + 2 * (ε / 4) * m := by gcongr
    _ = ε * m := by ring

/-- **Few bad links at low temperature**, on every large lattice with two colours. For a compact
group with a representation of determinant one and the moments of the link variable of `SU(N)`,
`N ≥ 3`, for all numbers `k`, `d`, `q`, `K ≥ 1` and `ε > 0` there are `x₀ > 0`, `y₀` and `n₀` with
the following property. Let the lattice and the Hamiltonian be as in
`LGT.YangMills.IsLinkBasis.exists_hasTwoVacua`, without the condition on the energies of the
configurations, `θ ≤ x₀ a` and `j = θ²/(a c)`. In the Gibbs state on the gauge-invariant states at
an inverse temperature `b₀` with `b₀ j ≥ y₀` the mean number of bad links is at most `ε |E|`. -/
theorem IsLinkBasis.exists_sum_mean_badLink_le {G : Type*} [Group G] {n : Type*} [Fintype n]
    [LinearOrder n] [Nonempty n] {D : G →* Matrix n n ℂ} {κ ι : Type*} [Fintype ι] [DecidableEq ι]
    [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G] {μ : Measure G} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    [μ.IsOpenPosMeasure] {hD : Continuous D} {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ}
    {T : ι → lieAlgebra D} (hT : IsColourBasis T) {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ}
    {o : κ} {c : ℝ} (hc : 0 < c) (hb : IsLinkBasis μ hD hU T b ev o c)
    (hdet : ∀ g, (D g).det = 1) {f : κ → ℕ} (hUl : IsUnitaryLink b f (linkU D) (linkUrev D))
    {M : ℕ} {u₀ : κ → ℝ} (hu : IsFluxLabel b ev o c M u₀) (hM : 1 ≤ M)
    (hQ : (gaugeLink D).IsFluxFree (constProj μ hD)) (k d q : ℕ) {K ε : ℝ} (hK : 1 ≤ K)
    (hε : 0 < ε) :
    ∃ (x₀ y₀ : ℝ) (n₀ : ℕ), 0 < x₀ ∧ 0 < y₀ ∧ ∀ {V E P : Type*} [DecidableEq V] [DecidableEq E]
      [Fintype V] [Fintype E] [Fintype P] [Nontrivial V] {Λ : Lattice V E}
      {plaq : P → Σ x : V, Λ.Path x x} {β : P → ℂ} {t : E → ℂ} {s : V → Bool}
      {u : Bool → E → κ → ℝ} {a θ : ℝ}
      {Cj : ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n)} (r : V ↪ ℕ),
      n₀ ≤ Fintype.card V → Fintype.card (E ⊕ V) = q * Fintype.card V →
      IsQuarkModel n T plaq o ev (fun _ ↦ a) u c (a * c / 4) → (∀ e k, u true e k = a * u₀ k) →
      (∀ f e g, Commute (diagonalEnd b fun k ↦ (u f e k : ℂ)) (leftHom D g) ∧
        Commute (diagonalEnd b fun k ↦ (u f e k : ℂ)) (rightHom D g)) →
      (∀ e, s (Λ.dst e) = !s (Λ.src e)) →
      (∀ A : Set V, (∀ e, Λ.src e ∈ A ↔ Λ.dst e ∈ A) → (∀ v, v ∈ A) ∨ ∀ v, v ∉ A) →
      (∀ p, (plaq p).2.steps.length = 4) → IsConjugationOp o u Cj →
      (∀ i, Commute Cj (quarkTerm b Λ plaq β t r i)) →
      0 < a → 0 < θ → θ ≤ x₀ * a → (∀ e, ‖t e‖ = θ) → (∀ p, ‖β p‖ ≤ K * θ) →
      (∀ i, (quarkSites Λ plaq i).card ≤ k) →
      (∀ s, (Finset.univ.filter fun i ↦ s ∈ quarkSites Λ plaq i).card ≤ d) →
      ∀ {b₀ : ℝ} {η : Type*} {ψ : η → ConfigL2 (E ⊕ V) (κ × Finset n)} {lam p : η → ℝ} {z : ℝ},
        y₀ ≤ b₀ * (θ ^ 2 / (a * c)) →
        IsThermalFamily (MatterLattice.latticeEnergy ev (fun _ ↦ a) fun _ _ ↦ 0)
          (∑ i, quarkTerm b Λ plaq β t r i) b₀ ψ lam p z →
        (∀ k, ψ k ∈ physicalSubspace b (FermionFock.basis n) Λ
          (fun _ : V ↦ FermionFock.matter D) o ∅) →
        (∀ x ∈ physicalSubspace b (FermionFock.basis n) Λ (fun _ : V ↦ FermionFock.matter D) o ∅,
          HasSum (fun k ↦ ‖⟪ψ k, x⟫_ℂ‖ ^ 2) (‖x‖ ^ 2)) →
        ∑ e, ∑' k, p k * ‖cut (badLink Λ e) (ψ k)‖ ^ 2 ≤ ε * Fintype.card E := by
  obtain ⟨w₀, B, hw₀, hB, -, H⟩ := hb.exists_relative_bound hc hdet hUl hu hM hQ (κ₀ := 1) one_pos
  obtain ⟨Z₁, hZ₁, hZ⟩ := exists_sum_exp_casimir_le_pow μ hD hU hT
  -- the electric energy at the inverse temperature one
  have hev : ∀ k, 0 ≤ ev k := hb.ev_nonneg hc
  set R := Z₁ * (1 + 1 / 1) ^ (2 * Fintype.card n ^ 2) with hR
  have hR0 : 0 ≤ R := by positivity
  have hpart : ∀ {y : ℝ}, 1 ≤ y → Summable (fun k ↦ Real.exp (-(y * ev k))) ∧
      ∑' k, Real.exp (-(y * ev k)) ≤ 1 + R := fun {y} hy ↦ by
    have h1 : ∀ s : Finset κ, ∑ k ∈ s, Real.exp (-(y * ev k)) ≤ 1 + R := fun s ↦ by
      refine (Finset.sum_le_sum fun k _ ↦ Real.exp_le_exp.2 (neg_le_neg
        (mul_le_mul_of_nonneg_right hy (hev k)))).trans ?_
      exact (hZ hb.haarInner_eq hb.casimir_eq hev one_pos s).trans (by linarith)
    have h2 := summable_of_sum_le (fun k ↦ (Real.exp_pos _).le) h1
    exact ⟨h2, h2.tsum_le_of_sum_le h1⟩
  -- the constants
  set w := min w₀ (min (1 / 2) (min (1 / (2 * (B + 1))) (min (ε / (8 * (B + 1))) (ε / 64)))) with hw
  have hB1 : 0 < B + 1 := by linarith
  have hw0 : 0 < w := by
    refine lt_min hw₀ (lt_min (by norm_num) (lt_min (by positivity) (lt_min (by positivity) ?_)))
    positivity
  have hww₀ : w ≤ w₀ := min_le_left _ _
  have hw1 : w ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hw2 : w ≤ 1 / (2 * (B + 1)) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hw3 : w ≤ ε / (8 * (B + 1)) := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))
  have hw4 : w ≤ ε / 64 := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _)))
  have hBw : B * w ≤ 1 / 2 := by
    rw [le_div_iff₀ (by positivity)] at hw2
    nlinarith
  have hBw' : B * w ≤ ε / 8 := by
    rw [le_div_iff₀ (by positivity)] at hw3
    nlinarith
  obtain ⟨n₀, hn₀⟩ := exists_volume q (show 0 < ε / 16 by positivity)
  set W := wallConstant (Fintype.card n) M k d c c K 1 with hW
  set τ₀ := termConstant (Fintype.card n) M k d c K 1 with hτ₀
  have hτ₀0 : 0 ≤ τ₀ := termConstant_nonneg _ _ _ _ _ hc (zero_le_one.trans hK)
  have hWτ : τ₀ + 1 ≤ W := by
    rw [hW, wallConstant, ← hτ₀]
    have h1 : 0 ≤ 5 * 1100 ^ 2 * τ₀ ^ 3 * (c * c / 4) := by positivity
    have h2 : 0 ≤ (d : ℝ) * Real.exp (wallRate (Fintype.card n) 1 * k) *
      ((Fintype.card n + 2 * K ^ 2) / c) * (4 / c) := by positivity
    linarith
  have hW0 : 0 < W := by linarith
  set Y : ℝ := Fintype.card n * Real.log 2 + (R + 4 ^ Fintype.card n) with hY
  refine ⟨min (w / W) (min 1 (c ^ 2 / (4 * 2))), max c (16 * Y / ε), n₀, lt_min (div_pos hw0 hW0)
    (lt_min one_pos (by positivity)), lt_max_of_lt_left hc, ?_⟩
  intro V E P _ _ _ _ _ _ Λ plaq β t s u a θ Cj r hn hcard hm hut htr hs hconn hp hCj hCt ha hθ
    hθa hteq hβle hk hd b₀ η ψ lam p z hb₀ h hψ hcompl
  classical
  obtain ⟨hxW, hj0, -, -, hjle⟩ := coupling_bounds hc hW0 le_rfl ha hθ hθa
  have hx0 : 0 < θ / a := div_pos hθ ha
  have hθx : θ = θ / a * a := (div_mul_cancel₀ θ ha.ne').symm
  have hN : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  set j := θ ^ 2 / (a * c) with hj
  have hj1 : j ≤ a * c / 4 := by linarith
  set J := Fintype.card n * θ ^ 2 / (a * c) with hJ
  have hJ0 : 0 < J := by positivity
  have hJN : J / Fintype.card n = j := by rw [hJ, hj]; field_simp
  have hE : IsPatternEnergy n o u J (a * c / 4) (a * c / 4) :=
    ⟨hm.vacuum, hm.le_electric, hJ0, hJN.trans_le hj1, hJN.trans_le hj1⟩
  have hτw : τ₀ * (θ / a) ≤ w :=
    (mul_le_mul_of_nonneg_right (by linarith) hx0.le).trans hxW
  set δ := 3 * j * Fintype.card (E ⊕ V) * Real.exp (-(1 / 2 * Fintype.card V)) with hδ
  obtain ⟨U, E₀, hUu, hUF, hform, hχ, hUA, -⟩ := H (J := J) (j := j) (w := w)
    (δ := δ) r hm hut htr hs hconn hp hCj hCt ha hθ hteq hβle hK hk hd (by
      rw [← hW]
      nth_rw 1 [hθx]
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hxW ha.le) (by linarith) hww₀ rfl rfl hj1 rfl rfl
  set c' := 1 - B * w with hc'
  have hc'0 : 1 / 2 ≤ c' := by linarith
  -- the inverse temperature
  have hX1 : c ≤ b₀ * j := (le_max_left _ _).trans hb₀
  have hX2 : 16 * Y / ε ≤ b₀ * j := (le_max_right _ _).trans hb₀
  have hX0 : 0 < b₀ * j := hc.trans_le hX1
  have hb₀0 : 0 < b₀ := pos_of_mul_pos_left hX0 hj0.le
  have hba : 4 ≤ b₀ * a := by
    have h1 := hX1.trans (mul_le_mul_of_nonneg_left hj1 hb₀0.le)
    refine le_of_mul_le_mul_right ?_ hc
    linarith
  have hy1 : 1 ≤ c' * b₀ / 2 * a := by nlinarith
  obtain ⟨hs1, hs2⟩ := hpart hy1
  simp only [mul_assoc (c' * b₀ / 2)] at hs1 hs2
  have hTs : IsSelfAdjoint (∑ i, quarkTerm b Λ plaq β t r i) := isSelfAdjoint_sum _ fun i _ ↦
    (MatterLattice.isFermionMatter_fock_lattice (V := V) hU).isSelfAdjoint hUl r i
  refine (hm.sum_mean_badLink_le_of_relative (R := R) (c' := c') (b₀ := b₀) hE hconn hTs hUu hUF
    hform hχ hUA (by positivity) (by linarith) hb₀0 hR0 hs1 hs2 h hψ hcompl).trans ?_
  rw [hJN]
  obtain ⟨v₀⟩ : Nonempty V := inferInstance
  obtain ⟨e₀, -⟩ := exists_link_of_connected hconn v₀
  refine badLink_arithmetic hX0 hj0 hc'0 hR0 hε (Fintype.card_pos_iff.2 ⟨e₀⟩) hX2 ?_
    (by linarith)
  have h7 := mul_le_mul_of_nonneg_left (hn₀ _ hn) (show 0 ≤ j / 2 by positivity)
  refine (le_of_eq ?_).trans (h7.trans (le_of_eq (by ring)))
  rw [hδ, hcard]
  push_cast
  ring

/-- **The Gibbs state exists for fermions with a mass** `M_v(n_v) ≥ 0` that depends on the number
of fermions at a vertex: an orthonormal basis `ψ_k` of the gauge-invariant states of eigenvectors of
the Hamiltonian, with a finite partition function. -/
theorem IsLinkBasis.exists_isThermalFamily_mass {G : Type*} [Group G] {n : Type um} [Fintype n]
    [LinearOrder n] {D : G →* Matrix n n ℂ} {κ : Type uκ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G] {μ : Measure G} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    [μ.IsOpenPosMeasure] {hD : Continuous D} {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ}
    {T : ι → lieAlgebra D} (hT : IsColourBasis T) {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ}
    {o : κ} {c : ℝ} (hc : 0 < c) (hb : IsLinkBasis μ hD hU T b ev o c)
    {f : κ → ℕ} (hUl : IsUnitaryLink b f (linkU D) (linkUrev D)) {V : Type uV} {E : Type uE}
    {P : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] [Fintype P] [Nonempty V]
    {Λ : Lattice V E} (plaq : P → Σ x : V, Λ.Path x x) (β : P → ℂ) (t : E → ℂ) (r : V ↪ ℕ)
    {a b₀ : ℝ} (ha : 0 < a) (hb₀ : 0 < b₀) {M : V → ℕ → ℝ} (hM : ∀ v k, 0 ≤ M v k) :
    ∃ (η : Type (max uκ um uV uE)) (ψ : η → ConfigL2 (E ⊕ V) (κ × Finset n))
      (lam p : η → ℝ) (z : ℝ),
      IsThermalFamily (MatterLattice.latticeEnergy ev (fun _ ↦ a) fun v s ↦ M v s.card)
        (∑ i, quarkTerm b Λ plaq β t r i) b₀ ψ lam p z ∧
      (∀ k, ψ k ∈ physicalSubspace b (FermionFock.basis n) Λ
        (fun _ : V ↦ FermionFock.matter D) o ∅) ∧
      ∀ x ∈ physicalSubspace b (FermionFock.basis n) Λ (fun _ : V ↦ FermionFock.matter D) o ∅,
        HasSum (fun k ↦ ‖⟪ψ k, x⟫_ℂ‖ ^ 2) (‖x‖ ^ 2) := by
  classical
  set B := ∑ p, ‖β p‖ + ∑ e, ‖t e‖ with hB
  have hB1 : 0 ≤ ∑ p, ‖β p‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hB2 : 0 ≤ ∑ e, ‖t e‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hV : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hF := MatterLattice.isFermionMatter_fock_lattice (V := V) hU
  have hvac : ∀ g, ((FermionFock.matter D).charge g).val (FermionFock.basis n ∅) =
      FermionFock.basis n ∅ := fun g ↦ by
    change FermionFock.secondQ (D g) _ = _
    have h2 : FermionFock.basis n ∅ = 1 := FermionFock.basis_empty
    rw [h2, FermionFock.secondQ_apply_one]
  set M₁ := ∑ v, ∑ k ∈ Finset.range (Fintype.card n + 1), M v k with hM₁
  have hM₁le : ∀ v (s : Finset n), M v s.card ≤ M₁ := fun v s ↦
    (Finset.single_le_sum (f := fun k ↦ M v k) (fun k _ ↦ hM v k)
      (Finset.mem_range.2 (Nat.lt_succ_of_le s.card_le_univ))).trans
        (Finset.single_le_sum (f := fun v ↦ ∑ k ∈ Finset.range (Fintype.card n + 1), M v k)
          (fun v _ ↦ Finset.sum_nonneg fun k _ ↦ hM v k) (Finset.mem_univ v))
  obtain ⟨C, -, H⟩ := hb.exists_physicalThermalState (B := B) (M₁ := M₁) hT hc hUl
    (FermionFock.basis n) ∅ ha (by positivity) hb₀ (Fintype.card V)
      (Fintype.card (P ⊕ E) / Fintype.card V)
  obtain ⟨η, ψ, lam, p, z, h⟩ := H (W := Unit) (Λ := Λ) (plaq := plaq) (a₁ := a) (β := β) (t := t)
    (a := fun _ ↦ a) (M := fun v s ↦ M v s.card) (χ := fun _ ↦ FermionFock.basis n ∅)
    (σV := fun _ ↦ 1)
    (σE := fun _ ↦ 1) (σP := fun _ ↦ 1) hF
    { le_electric := fun _ ↦ le_rfl
      electric_le := fun _ ↦ le_rfl
      plaquette_le := fun p ↦ (Finset.single_le_sum (f := fun p ↦ ‖β p‖)
        (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ p)).trans (le_add_of_nonneg_right hB2)
      hopping_le := fun e ↦ (Finset.single_le_sum (f := fun e ↦ ‖t e‖)
        (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ e)).trans (le_add_of_nonneg_left hB1)
      mass_le := fun v s ↦ by
        rw [abs_of_nonneg (hM v _)]
        exact hM₁le v s
      unitary := hF.unitary
      mass_invariant := fun v g ↦ by
        have h8 : diagonalEnd (FermionFock.basis n) (fun s ↦ ((M v s.card : ℝ) : ℂ)) =
            FermionFock.diagonalOp fun s ↦ ((M v s.card : ℝ) : ℂ) :=
          (FermionFock.basis n).ext fun k ↦ by
            rw [diagonalEnd_basis, FermionFock.diagonalOp_basis]
        rw [h8]
        exact FermionFock.commute_diagonalOp (FermionFock.commute_totalNumber_secondQ (D g))
          fun s t h ↦ by rw [h] }
    (fun v s ↦ hM v _) (fun _ ↦ (FermionFock.basis n).ne_zero ∅) (fun v g ↦ hvac g)
    (fun _ ↦ ⟨fun _ ↦ rfl, fun _ ↦ rfl, fun p ↦ by simp⟩) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl) (by simp)
    (by rw [div_mul_cancel₀ _ hV.ne']) r
  have hz : 0 < z := by
    by_contra! hz
    have h1 : ∀ k, p k ≤ 0 := fun k ↦ by
      rw [h.weight_eq]
      exact div_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hz
    have := hasSum_le h1 h.hasSum hasSum_zero
    linarith
  exact ⟨η, ψ, lam, p, z, ⟨h.orthonormal, h.eigen, hz, h.weight_eq, h.hasSum⟩, h.physical,
    h.complete⟩

/-- **The Gibbs state exists** on the gauge-invariant states of every finite lattice, at every
temperature and every coupling: there is an orthonormal basis of eigenvectors with a finite
partition function. -/
theorem IsLinkBasis.exists_isThermalFamily {G : Type*} [Group G] {n : Type um} [Fintype n]
    [LinearOrder n] {D : G →* Matrix n n ℂ} {κ : Type uκ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G] {μ : Measure G} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    [μ.IsOpenPosMeasure] {hD : Continuous D} {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ}
    {T : ι → lieAlgebra D} (hT : IsColourBasis T) {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ}
    {o : κ} {c : ℝ} (hc : 0 < c) (hb : IsLinkBasis μ hD hU T b ev o c)
    {f : κ → ℕ} (hUl : IsUnitaryLink b f (linkU D) (linkUrev D)) {V : Type uV} {E : Type uE}
    {P : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] [Fintype P] [Nonempty V]
    {Λ : Lattice V E} (plaq : P → Σ x : V, Λ.Path x x) (β : P → ℂ) (t : E → ℂ) (r : V ↪ ℕ)
    {a b₀ : ℝ} (ha : 0 < a) (hb₀ : 0 < b₀) :
    ∃ (η : Type (max uκ um uV uE)) (ψ : η → ConfigL2 (E ⊕ V) (κ × Finset n))
      (lam p : η → ℝ) (z : ℝ),
      IsThermalFamily (MatterLattice.latticeEnergy ev (fun _ ↦ a) fun _ _ ↦ 0)
        (∑ i, quarkTerm b Λ plaq β t r i) b₀ ψ lam p z ∧
      (∀ k, ψ k ∈ physicalSubspace b (FermionFock.basis n) Λ
        (fun _ : V ↦ FermionFock.matter D) o ∅) ∧
      ∀ x ∈ physicalSubspace b (FermionFock.basis n) Λ (fun _ : V ↦ FermionFock.matter D) o ∅,
        HasSum (fun k ↦ ‖⟪ψ k, x⟫_ℂ‖ ^ 2) (‖x‖ ^ 2) := by
  simpa using hb.exists_isThermalFamily_mass hT hc hUl plaq β t r ha hb₀ (M := fun _ _ ↦ 0)
    fun _ _ ↦ le_rfl

/-- **The Gibbs state on the gauge-invariant states** of the Hamiltonian
`H = a ∑_e E_e² + ∑_i t_i` with one species of massless fermions at the inverse temperature `b₀`:
`ψ_k` is an orthonormal basis of the gauge-invariant states of eigenvectors with the eigenvalues
`λ_k`, and `p_k = e^{-b₀ λ_k} / z` with `∑_k p_k = 1`. -/
def IsGaugeGibbs {G : Type*} [Group G] {n : Type*} [Fintype n] [LinearOrder n]
    {D : G →* Matrix n n ℂ} {κ V E P η : Type*} [DecidableEq V] [DecidableEq E] [Fintype V]
    [Fintype E] [Fintype P] (b : Module.Basis κ ℂ (Space D)) (ev : κ → ℝ) (o : κ) (Λ : Lattice V E)
    (plaq : P → Σ x : V, Λ.Path x x) (β : P → ℂ) (t : E → ℂ) (a : ℝ) (r : V ↪ ℕ) (b₀ : ℝ)
    (ψ : η → ConfigL2 (E ⊕ V) (κ × Finset n)) (lam p : η → ℝ) (z : ℝ) : Prop :=
  IsThermalFamily (MatterLattice.latticeEnergy ev (fun _ ↦ a) fun _ _ ↦ 0)
    (∑ i, quarkTerm b Λ plaq β t r i) b₀ ψ lam p z ∧
  (∀ k, ψ k ∈ physicalSubspace b (FermionFock.basis n) Λ
    (fun _ ↦ FermionFock.matter D) o ∅) ∧
  ∀ x ∈ physicalSubspace b (FermionFock.basis n) Λ (fun _ ↦ FermionFock.matter D) o ∅,
    HasSum (fun k ↦ ‖⟪ψ k, x⟫_ℂ‖ ^ 2) (‖x‖ ^ 2)

/-- **Few bad links at low temperature for `SU(N)` with massless quarks.** Let `N ≥ 3`. There is an
eigenbasis `b` of the electric energy of a link of `SU(N)`, such that for every dimension `D ≥ 1`,
`K ≥ 1` and `ε > 0` there are `x₀ > 0`, `y₀ > 0` and `L₀` with the following property. Let `L ≥ L₀`
be even, let the hopping amplitudes on the torus `(ℤ/L)^D` be real with `|t_e| = θ`,
`0 < θ ≤ x₀ a`, and let the coefficients of the plaquettes be real with `|β_p| ≤ K θ`. Let `b₀` be
an inverse temperature with `b₀ j ≥ y₀`, `j = θ²/(a C_F)`.

* The Gibbs state on the gauge-invariant states exists (`LGT.YangMills.IsGaugeGibbs`): there is an
  orthonormal basis `ψ_k` of them of eigenvectors of the Kogut–Susskind Hamiltonian with one species
  of massless fermions and no truncation, with a finite partition function.
* For every such basis, with the weights `p_k = e^{-b₀ λ_k} / z`, **the mean number of links
  `(x, y)` with `(n_x, n_y) ≠ (0, N), (N, 0)` is at most `ε D L^D`**.

`x₀`, `y₀` and `L₀` depend on `N`, `D`, `K` and `ε` only. -/
theorem exists_sum_mean_badLink_le_torus {N : ℕ} (hN : 3 ≤ N)
    [MeasurableSpace (specialUnitaryGroup (Fin N) ℂ)] [BorelSpace (specialUnitaryGroup (Fin N) ℂ)]
    (μ : Measure (specialUnitaryGroup (Fin N) ℂ)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    [μ.IsOpenPosMeasure] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : ι → lieAlgebra (specialUnitaryHom (Fin N))} (hT : IsColourBasis T) :
    ∃ (κ : Type) (b : Module.Basis κ ℂ (Space (specialUnitaryHom (Fin N)))) (ev : κ → ℝ) (o : κ),
      IsLinkBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup T b ev o
        (fundamentalCasimir (Fin N)) ∧
      ∀ (D : ℕ), 1 ≤ D → ∀ (K ε : ℝ), 1 ≤ K → 0 < ε →
      ∃ (x₀ y₀ : ℝ) (L₀ : ℕ), 0 < x₀ ∧ 0 < y₀ ∧ ∀ (L : ℕ) [NeZero L], Even L → L₀ ≤ L →
        ∀ {a θ b₀ : ℝ} {t : (Fin D → ZMod L) × Fin D → ℂ}
          {β : (Fin D → ZMod L) × {μν : Fin D × Fin D // μν.1 < μν.2} → ℂ}
          (r : (Fin D → ZMod L) ↪ ℕ),
        0 < a → 0 < θ → θ ≤ x₀ * a → (∀ e, star (t e) = t e) → (∀ e, ‖t e‖ = θ) →
        (∀ p, star (β p) = β p) → (∀ p, ‖β p‖ ≤ K * θ) →
        y₀ ≤ b₀ * (θ ^ 2 / (a * fundamentalCasimir (Fin N))) →
        (∃ (η : Type) (ψ : η → ConfigL2 (((Fin D → ZMod L) × Fin D) ⊕ (Fin D → ZMod L))
            (κ × Finset (Fin N))) (lam p : η → ℝ) (z : ℝ),
          IsGaugeGibbs b ev o (hypercubicTorus L D) (hypercubicSquares L D) β t a r b₀
            ψ lam p z) ∧
        ∀ {η : Type} {ψ : η → ConfigL2 (((Fin D → ZMod L) × Fin D) ⊕ (Fin D → ZMod L))
            (κ × Finset (Fin N))} {lam p : η → ℝ} {z : ℝ},
          IsGaugeGibbs b ev o (hypercubicTorus L D) (hypercubicSquares L D) β t a r b₀
            ψ lam p z →
          ∑ e, ∑' k, p k * ‖cut (badLink (hypercubicTorus L D) e) (ψ k)‖ ^ 2 ≤ ε * (D * L ^ D) := by
  obtain ⟨κ, b, ev, o, u₀, hb, ⟨f, hUl⟩, hu, hQ, hmodel⟩ := exists_quarkModel_specialUnitary hN μ hT
  refine ⟨κ, b, ev, o, hb, fun D hD K ε hK hε ↦ ?_⟩
  have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 (by omega)
  have hC : 0 < fundamentalCasimir (Fin N) := fundamentalCasimir_pos
  obtain ⟨x₀, y₀, n₀, hx₀, hy₀, H⟩ := hb.exists_sum_mean_badLink_le hT hC (fun g ↦ g.2.2) hUl hu
    (by nlinarith) hQ (12 * D) (12 * D ^ 2) (D + 1) hK hε
  refine ⟨x₀, y₀, max n₀ 2, hx₀, hy₀, ?_⟩
  intro L _ hLeven hL a θ b₀ t β r ha hθ hθa ht hteq hβ hβle hb₀
  have hL2 : 2 ≤ L := (le_max_right _ _).trans hL
  have : Fact (1 < L) := ⟨hL2⟩
  have : Nonempty (Fin D) := ⟨⟨0, hD⟩⟩
  have : Nontrivial (ZMod L) := ZMod.nontrivial_iff.2 (by omega)
  have hs := evenVertex_dst (D := D) hLeven
  have hcardV : Fintype.card (Fin D → ZMod L) = L ^ D := by simp [ZMod.card]
  have hcard : Fintype.card (((Fin D → ZMod L) × Fin D) ⊕ (Fin D → ZMod L)) =
      (D + 1) * Fintype.card (Fin D → ZMod L) := by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; ring
  have hj0 : 0 < θ ^ 2 / (a * fundamentalCasimir (Fin N)) := by positivity
  have hb₀0 : 0 < b₀ := pos_of_mul_pos_left (hy₀.trans_le hb₀) hj0.le
  obtain ⟨hm, htr, Cj, hCj, -, hCt⟩ := hmodel (Λ := hypercubicTorus L D)
    (plaq := hypercubicSquares L D) (β := β) (t := t) (s := evenVertex L D) r hs
    (fun p ↦ (hypercubicSquares_nodup p).1) (fun p ↦ by rw [card_links_hypercubicSquares]; omega)
    (fun p p' ↦ links_hypercubicSquares_injective) ha ht hβ
  refine ⟨hb.exists_isThermalFamily hT hC hUl _ β t r ha hb₀0, ?_⟩
  rintro η ψ lam p z ⟨h1, h2, h3⟩
  have h4 := H (β := β) (t := t) (s := evenVertex L D) r
    (by rw [hcardV]; exact ((le_max_left _ _).trans hL).trans (Nat.le_self_pow (by omega) L)) hcard
    hm (fun _ _ ↦ rfl) htr hs (MatterSites.hypercubicTorus_connected hL2)
    (fun p ↦ (hypercubicSquares_nodup p).2) hCj hCt ha hθ hθa hteq hβle card_quarkSites_torus_le
    card_filter_quarkSites_torus_le hb₀ h1 h2 h3
  refine h4.trans (le_of_eq ?_)
  rw [Fintype.card_prod, hcardV, Fintype.card_fin]
  push_cast
  ring

end YangMills

end LGT

end
