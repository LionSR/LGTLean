/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.MasslessThermal

/-!
# Many walls are exponentially improbable at low temperature

The Kogut–Susskind Hamiltonian of `SU(N)`, `N ≥ 3`, with one species of massless fermions on
`(ℤ/L)^D`, without a truncation of the links, at strong coupling and a fixed lattice spacing. Let
`N_bad` be the number of links whose ends are not one empty and one full vertex
(`LGT.YangMills.badLinkCount`).

`LGT.YangMills.exists_exp_badLink_le_torus`: **for `D ≥ 1`, `K ≥ 1`, every `ϑ ≥ 0` and `ε > 0` there
are `x₀ > 0`, `y₀` and `L₀`, such that for `θ ≤ x₀ a`, even `L ≥ L₀` and temperatures of at most
`j / y₀`, `j = θ²/(a C_F)`, `⟨e^{ϑ N_bad}⟩ ≤ e^{ε L^D}` in the Gibbs state on the gauge-invariant
states.** So every event, given by a set of configurations with at least `m` bad links each, has a
probability of at most `e^{-ϑ m + ε L^D}`. The number of fermions does not commute with the
Hamiltonian, so this does not follow from a bound of the partition function of `H - δ N_bad`.

The theorem holds on every large connected lattice with two colours and supports of bounded size
(`LGT.YangMills.IsLinkBasis.exists_tsum_exp_badLink_le`).

*Proof.* Let `ψ` be an eigenvector with the eigenvalue `λ`. Two local Schrieffer–Wolff steps `U₁`
transform `H` to the energy of flux and walls with small local terms. In this frame
`‖e^{s N_bad} U₁ ψ‖²` grows with `s` at most like `e^{4 s (λ - E₀ + o(1) j |V|) / j}`
(`LGT.PatternGap.norm_expCount_sq_le`), and the way back costs a factor `e^{o(1) |V|}`, because the
generators of `U₁` are small local operators (`LGT.PatternGap.HasConjBound`); `o(1)` is a number
that is small with `θ/a`. The sum over the Gibbs state is bounded by a partition function at a
slightly higher temperature (`LGT.IsThermalFamily.tsum_exp_mul_le`), which is that of independent
links (`LGT.YangMills.MatterSites.IsPatternEnergy.tsum_exp_neg_le`).

*What is not stated.* Long-range order of the staggered density at positive temperature. For `D ≥ 2`
the theorem is one input of a Peierls argument. The other one is reflection positivity of the
distribution of the numbers of fermions, which is a hypothesis in
`LGTLean/Examples/MasslessStaggeredOrder.lean`.
-/

open Filter ManyBody MeasureTheory Topology LGT.FluxTail LGT.LocalCutoff LGT.PatternGap
  LGT.ProductVacuum
open Matrix (specialUnitaryGroup)
open scoped lp InnerProductSpace TensorProduct

noncomputable section

namespace LGT

namespace YangMills

open MatterSites RepFunctions GaugeSystem

section Count

variable {n κ V E : Type*} [Fintype n] [Fintype E]

open Classical in
/-- **The number of bad links** of a configuration. -/
def badLinkCount (Λ : Lattice V E) (x : E ⊕ V → κ × Finset n) : ℕ :=
  (Finset.univ.filter fun e ↦ x ∈ badLink Λ e).card

theorem badLinkCount_le (Λ : Lattice V E) (x : E ⊕ V → κ × Finset n) :
    badLinkCount Λ x ≤ Fintype.card E := Finset.card_le_univ _

theorem badLinkCount_eq_sum (Λ : Lattice V E) (x : E ⊕ V → κ × Finset n) :
    (badLinkCount Λ x : ℝ) = ∑ e, (badLink Λ e).indicator 1 x := by
  classical
  rw [badLinkCount, Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  by_cases hx : x ∈ badLink Λ e
  · rw [ite_eq_left hx, Set.indicator_of_mem hx]; rfl
  · rw [ite_eq_right hx, Set.indicator_of_notMem hx]

/-- **A change of the configuration on `X` changes the state of at most `d |X|` links**, if at most
`d` links end at a vertex. -/
theorem isLocalCount_badLinkCount [DecidableEq V] {Λ : Lattice V E} {d : ℕ}
    (hd : ∀ v, (Finset.univ.filter fun e ↦ v = Λ.src e ∨ v = Λ.dst e).card ≤ d) :
    IsLocalCount (badLinkCount (n := n) (κ := κ) Λ) d := fun X ↦ by
  classical
  let A : Finset E := Finset.univ.filter fun e ↦ .inr (Λ.src e) ∈ X ∨ .inr (Λ.dst e) ∈ X
  refine ⟨fun x ↦ (A.filter fun e ↦ x ∈ badLink Λ e).card, fun x ↦ ?_, fun x y hxy ↦ ?_⟩
  · refine (Finset.card_filter_le _ _).trans ?_
    have h1 : A ⊆ X.biUnion fun s ↦ s.elim (fun _ ↦ ∅)
        fun v ↦ Finset.univ.filter fun e ↦ v = Λ.src e ∨ v = Λ.dst e := fun e he ↦ by
      rcases (Finset.mem_filter.1 he).2 with h | h
      · exact Finset.mem_biUnion.2 ⟨_, h, Finset.mem_filter.2 ⟨Finset.mem_univ _, .inl rfl⟩⟩
      · exact Finset.mem_biUnion.2 ⟨_, h, Finset.mem_filter.2 ⟨Finset.mem_univ _, .inr rfl⟩⟩
    refine (Finset.card_le_card h1).trans ((Finset.card_biUnion_le_card_mul _ _ d
      fun s _ ↦ ?_).trans (le_of_eq (mul_comm _ _)))
    rcases s with e | v
    · exact Nat.zero_le _
    · exact hd v
  · have h1 : ∀ x : E ⊕ V → κ × Finset n, (badLinkCount Λ x : ℝ) =
        (A.filter fun e ↦ x ∈ badLink Λ e).card + (Aᶜ.filter fun e ↦ x ∈ badLink Λ e).card :=
      fun x ↦ by
        rw [badLinkCount, ← Nat.cast_add, ← Finset.card_union_of_disjoint, ← Finset.filter_union,
          Finset.union_compl]
        exact Finset.disjoint_filter_filter disjoint_compl_right
    have h2 : (Aᶜ.filter fun e ↦ x ∈ badLink Λ e) = Aᶜ.filter fun e ↦ y ∈ badLink Λ e := by
      refine Finset.filter_congr fun e he ↦ ?_
      have h3 : ¬(.inr (Λ.src e) ∈ X ∨ .inr (Λ.dst e) ∈ X) := fun h ↦
        Finset.mem_compl.1 he (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
      push Not at h3
      simp only [badLink, Set.mem_ofPred_eq, hxy _ h3.1, hxy _ h3.2]
    rw [h1, h1, h2]
    ring

end Count

/-- **The exponential moment of the number of bad links from the bounds for the eigenvectors.** The
hypotheses on `U`, `E₀`, `δ` are the conclusions of
`LGT.YangMills.IsLinkBasis.exists_relative_bound`, and `hmom` is its bound of the exponential
moments in an eigenvector, with the slope `y` and the constant `m₀`. The Gibbs state is that on the
gauge-invariant states at the inverse temperature `b₀ ≥ b₁ ≥ y`. -/
theorem MatterSites.IsQuarkModel.tsum_exp_badLink_le_of_relative {G : Type*} [Group G]
    {n : Type*} [Fintype n] [LinearOrder n] [Nonempty n] {D : G →* Matrix n n ℂ}
    {κ ι V E P η : Type*} [Fintype ι]
    [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] [Fintype P] [Nonempty V]
    {T : ι → lieAlgebra D} {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ}
    {Λ : Lattice V E} {plaq : P → Σ x : V, Λ.Path x x} {β : P → ℂ} {t : E → ℂ}
    {u : Bool → E → κ → ℝ} {J Je a C c' b₀ b₁ R δ E₀ y m₀ s' : ℝ} {r : V ↪ ℕ}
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
    (hmom : ∀ ψ ∈ physicalSubspace b (FermionFock.basis n) Λ
        (fun _ : V ↦ FermionFock.matter D) o ∅, ∀ lam : ℝ,
      (∀ x, MatterLattice.latticeEnergy ev (fun _ ↦ a) (fun _ _ ↦ 0) x * ψ x +
        (∑ i, quarkTerm b Λ plaq β t r i) ψ x = lam * ψ x) →
      ‖expCount (badLinkCount Λ) (badLinkCount_le Λ) s' ψ‖ ^ 2 ≤
        Real.exp (y * (lam - E₀) + m₀) * ‖ψ‖ ^ 2)
    (hδ : 0 ≤ δ) (hc' : 0 < c') (hy : 0 ≤ y) (hy1 : y ≤ b₁) (hb₁ : b₁ ≤ b₀) (hR0 : 0 ≤ R)
    (hs1 : Summable fun k ↦ Real.exp (-((b₁ - y) * c' * (a * ev k))))
    (hs2 : ∑' k, Real.exp (-((b₁ - y) * c' * (a * ev k))) ≤ 1 + R)
    {ψ : η → ConfigL2 (E ⊕ V) (κ × Finset n)} {lam p : η → ℝ} {z : ℝ}
    (h : IsThermalFamily (MatterLattice.latticeEnergy ev (fun _ ↦ a) fun _ _ ↦ 0)
      (∑ i, quarkTerm b Λ plaq β t r i) b₀ ψ lam p z)
    (hψ : ∀ k, ψ k ∈ physicalSubspace b (FermionFock.basis n) Λ
      (fun _ : V ↦ FermionFock.matter D) o ∅)
    (hcompl : ∀ x ∈ physicalSubspace b (FermionFock.basis n) Λ
      (fun _ : V ↦ FermionFock.matter D) o ∅, HasSum (fun k ↦ ‖⟪ψ k, x⟫_ℂ‖ ^ 2) (‖x‖ ^ 2)) :
    Summable (fun k ↦ p k * ‖expCount (badLinkCount Λ) (badLinkCount_le Λ) s' (ψ k)‖ ^ 2) ∧
      ∑' k, p k * ‖expCount (badLinkCount Λ) (badLinkCount_le Λ) s' (ψ k)‖ ^ 2 ≤
        Real.exp (m₀ + 2 * b₁ * δ + (Fintype.card n * Real.log 2 + Fintype.card E *
          (R + 4 ^ Fintype.card n *
            Real.exp (-((b₁ - y) * c' * (J / Fintype.card n)))))) := by
  classical
  obtain ⟨hUin, hidle, hrel, hlow⟩ := relative_eigenvectors hTs hUu hUF hform hχ h hψ hcompl
  set j := J / Fintype.card n with hjdef
  set x₁ := 4 ^ Fintype.card n * Real.exp (-((b₁ - y) * c' * j)) with hx₁
  have hx₁0 : 0 < x₁ := by positivity
  obtain ⟨h1, h2⟩ := hE.tsum_exp_neg_le (Λ := Λ) hconn (α := a) (ev := ev)
    (fun e k ↦ by rw [hm.add_eq]) (b := (b₁ - y) * c')
    (mul_nonneg (sub_nonneg.2 hy1) hc'.le) hs1 hs2
  have hw0 : ∀ x : E ⊕ V → κ × Finset n, 0 ≤ ∑ i, patternEnergy Λ o u J Je i x := fun x ↦
    Finset.sum_nonneg fun i _ ↦ hE.nonneg i x
  have horth : Orthonormal ℂ fun k ↦ U (ψ k) := by
    refine ⟨fun k ↦ ?_, fun k l hkl ↦ (hUin _ _).trans (h.orthonormal.2 hkl)⟩
    rw [@norm_eq_sqrt_re_inner ℂ, hUin, ← @norm_eq_sqrt_re_inner ℂ, h.orthonormal.1 k]
  obtain ⟨h3, h4⟩ := h.tsum_exp_mul_le hw0 hc'.le hy hy1 hb₁ hδ h1 h2 horth
    (fun k x hx ↦ hidle k x hx) (fun k ↦ (hrel k).1.hasSum) (fun k ↦ (hrel k).2) hlow
  have h5 : ∀ k, p k * ‖expCount (badLinkCount Λ) (badLinkCount_le Λ) s' (ψ k)‖ ^ 2 ≤
      Real.exp m₀ * (p k * Real.exp (y * (lam k - E₀))) := fun k ↦ by
    have h6 := mul_le_mul_of_nonneg_left (hmom (ψ k) (hψ k) (lam k) (h.eigen k))
      (h.weight_pos k).le
    rw [h.orthonormal.1 k, one_pow, mul_one, Real.exp_add] at h6
    linarith
  have h6 := (h3.mul_left (Real.exp m₀)).of_nonneg_of_le
    (fun k ↦ mul_nonneg (h.weight_pos k).le (sq_nonneg _)) h5
  refine ⟨h6, (h6.tsum_le_tsum h5 (h3.mul_left _)).trans ?_⟩
  rw [tsum_mul_left, Real.exp_add, Real.exp_add, mul_assoc]
  refine mul_le_mul_of_nonneg_left (h4.trans (mul_le_mul_of_nonneg_left ?_
    (Real.exp_pos _).le)) (Real.exp_pos _).le
  -- the partition function
  have h7 : (2 : ℝ) ^ Fintype.card n = Real.exp (Fintype.card n * Real.log 2) := by
    rw [Real.exp_natCast_mul, Real.exp_log two_pos]
  rw [Real.exp_add, ← h7, Real.exp_natCast_mul]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _) (by positivity)
  rw [Real.exp_add]
  have h8 := Real.add_one_le_exp R
  have h9 := Real.add_one_le_exp x₁
  exact mul_le_mul (by linarith) (by linarith) (by positivity) (Real.exp_pos _).le

/-- The arithmetic of the exponents. -/
private theorem exponent_arithmetic {N mV mE m𝔼 q : ℕ} {s w τ j δ y y₁ η₀ ε r₁ : ℝ} (hs : 0 ≤ s)
    (hj : 0 < j) (hy : y ≤ 4 * s / j) (hw0 : 0 ≤ w) (hτw : τ ≤ w)
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ j / 2 * η₀) (hy₁ : 0 ≤ y₁) (hη : (2 * s + y₁) * η₀ ≤ ε / 4)
    (hV : 1 ≤ mV) (h𝔼 : m𝔼 = q * mV) (hE : mE ≤ m𝔼) (hw : (8 * s + 8) * w * q ≤ ε / 4)
    (hN : N * Real.log 2 ≤ ε / 4 * mV) (hr0 : 0 ≤ r₁) (hr : r₁ * q ≤ ε / 4) (hε : 0 < ε) :
    y * (δ + 2 * w * (j * m𝔼)) + 8 * τ * m𝔼 + 2 * (y₁ / j) * δ + (N * Real.log 2 + mE * r₁) ≤
      ε * mV := by
  have hV1 : (1 : ℝ) ≤ mV := by exact_mod_cast hV
  have h𝔼' : (m𝔼 : ℝ) = q * mV := by exact_mod_cast h𝔼
  have hE' : (mE : ℝ) ≤ q * mV := by rw [← h𝔼']; exact_mod_cast hE
  have hm0 : (0 : ℝ) ≤ m𝔼 := Nat.cast_nonneg _
  have h1 : y * (δ + 2 * w * (j * m𝔼)) ≤ 2 * s * η₀ + 8 * s * w * m𝔼 := by
    calc _ ≤ 4 * s / j * (δ + 2 * w * (j * m𝔼)) :=
          mul_le_mul_of_nonneg_right hy (by positivity)
      _ = 4 * s / j * δ + 8 * s * w * m𝔼 := by field_simp; ring
      _ ≤ 4 * s / j * (j / 2 * η₀) + 8 * s * w * m𝔼 := by gcongr
      _ = _ := by field_simp; ring
  have h2 : 2 * (y₁ / j) * δ ≤ y₁ * η₀ := by
    calc _ ≤ 2 * (y₁ / j) * (j / 2 * η₀) := by gcongr
      _ = _ := by field_simp
  have h3 : 8 * τ * m𝔼 ≤ 8 * w * m𝔼 := by gcongr
  have h4 : (8 * s + 8) * w * m𝔼 ≤ ε / 4 * mV := by
    rw [h𝔼', ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hw (by linarith)
  have h5 : mE * r₁ ≤ ε / 4 * mV := by
    calc _ ≤ q * mV * r₁ := mul_le_mul_of_nonneg_right hE' hr0
      _ = r₁ * q * mV := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hr (by linarith)
  have h6 : ε / 4 ≤ ε / 4 * mV := le_mul_of_one_le_right (by positivity) hV1
  linarith

/-- The arithmetic of the slope and the temperature. -/
private theorem slope_arithmetic {s j a c w c' Y y₁ : ℝ} (hs : 0 ≤ s) (hj : 0 < j) (ha : 0 < a)
    (hc : 0 < c) (hja : j ≤ a * c / 4) (hw : w ≤ 1 / 2) (hc' : 1 / 2 ≤ c') (hY : c ≤ Y)
    (hy₁ : y₁ = 4 * s + 2 * Y) :
    0 ≤ 2 * s / ((1 - w) * j) ∧ 2 * s / ((1 - w) * j) ≤ 4 * s / j ∧
      2 * s / ((1 - w) * j) ≤ y₁ / j ∧ Y ≤ (y₁ / j - 2 * s / ((1 - w) * j)) * c' * j ∧
      4 * Y / c ≤ (y₁ / j - 2 * s / ((1 - w) * j)) * c' * a ∧ 4 ≤ 4 * Y / c := by
  have hw' : 1 / 2 ≤ 1 - w := by linarith
  have hY0 : 0 < Y := hc.trans_le hY
  have hd : 0 < (1 - w) * j := mul_pos (by linarith) hj
  have h1 : 2 * s / ((1 - w) * j) ≤ 4 * s / j := by
    rw [div_le_div_iff₀ hd hj]
    nlinarith [mul_nonneg (mul_nonneg hs hj.le) (by linarith : 0 ≤ 1 - w - 1 / 2)]
  set y := 2 * s / ((1 - w) * j)
  have h2 : 2 * Y / j ≤ y₁ / j - y := by
    have h3 : y₁ / j - 4 * s / j = 2 * Y / j := by rw [hy₁]; ring
    linarith
  have h3 : 0 < 2 * Y / j := by positivity
  have h4 : Y / j ≤ (y₁ / j - y) * c' := by
    calc Y / j = 2 * Y / j * (1 / 2) := by ring
      _ ≤ _ := mul_le_mul h2 hc' (by norm_num) (h3.le.trans h2)
  refine ⟨div_nonneg (by linarith) hd.le, h1, by linarith, ?_, ?_, ?_⟩
  · calc Y = Y / j * j := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right h4 hj.le
  · have h5 : 4 / c ≤ a / j := by
      rw [div_le_div_iff₀ hc hj]
      linarith
    calc 4 * Y / c = Y * (4 / c) := by ring
      _ ≤ Y * (a / j) := mul_le_mul_of_nonneg_left h5 hY0.le
      _ = Y / j * a := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h4 ha.le
  · rw [le_div_iff₀ hc]
    linarith

/-- The partition function of a link at low temperature. -/
theorem IsLinkBasis.exists_tsum_exp_ev_le {G : Type*} [Group G] {n : Type*} [Fintype n]
    [DecidableEq n] {D : G →* Matrix n n ℂ} {κ ι : Type*} [Fintype ι] [DecidableEq ι]
    [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G] {μ : Measure G} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    [μ.IsOpenPosMeasure] {hD : Continuous D} {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ}
    {T : ι → lieAlgebra D} (hT : IsColourBasis T) {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ}
    {o : κ} {c : ℝ} (hc : 0 < c) (hb : IsLinkBasis μ hD hU T b ev o c) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ y : ℝ, 1 ≤ y → Summable (fun k ↦ Real.exp (-(y * ev k))) ∧
      ∑' k, Real.exp (-(y * ev k)) ≤ 1 + R * Real.exp (-((y - 1) * c)) := by
  classical
  obtain ⟨Z₁, hZ₁, hZ⟩ := exists_sum_exp_casimir_le_pow μ hD hU hT
  have hev : ∀ k, 0 ≤ ev k := fun k ↦ by
    by_cases hk : k = o
    · rw [hk, hb.ev_vacuum]
    · exact hc.le.trans (hb.le_ev k hk)
  refine ⟨Z₁ * (1 + 1 / 1) ^ (2 * Fintype.card n ^ 2), by positivity, fun y hy ↦ ?_⟩
  have h1 : ∀ s : Finset κ, ∑ k ∈ s, Real.exp (-(y * ev k)) ≤
      1 + Z₁ * (1 + 1 / 1) ^ (2 * Fintype.card n ^ 2) * Real.exp (-((y - 1) * c)) := fun s ↦ by
    have h2 : ∀ k, Real.exp (-(y * ev k)) ≤
        (if k = o then 1 else 0) + Real.exp (-(1 * ev k)) * Real.exp (-((y - 1) * c)) := fun k ↦ by
      split_ifs with hk
      · rw [hk, hb.ev_vacuum, mul_zero, neg_zero, Real.exp_zero]
        exact le_add_of_nonneg_right (by positivity)
      · rw [zero_add, ← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        nlinarith [hb.le_ev k hk]
    refine (Finset.sum_le_sum fun k _ ↦ h2 k).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_ite_eq']
    refine add_le_add ?_ (mul_le_mul_of_nonneg_right
      (hZ hb.haarInner_eq hb.casimir_eq hev one_pos s) (Real.exp_pos _).le)
    split_ifs
    exacts [le_rfl, zero_le_one]
  have h2 := summable_of_sum_le (fun k ↦ (Real.exp_pos _).le) h1
  exact ⟨h2, h2.tsum_le_of_sum_le h1⟩

/-- **Exponential moments of the number of bad links at low temperature**, on every large lattice
with two colours. For a compact group with a representation of determinant one and the moments of
the link variable of `SU(N)`, `N ≥ 3`, for all numbers `k`, `d`, `q`, `K ≥ 1`, `ϑ ≥ 0` and `ε > 0`
there are `x₀ > 0`, `y₀ > 0` and `n₀` with the following property. Let the lattice and the
Hamiltonian be as in `LGT.YangMills.IsLinkBasis.exists_sum_mean_badLink_le`, `θ ≤ x₀ a` and
`j = θ²/(a c)`. In the Gibbs state on the gauge-invariant states at an inverse temperature `b₀` with
`b₀ j ≥ y₀` the mean of `e^{ϑ N_bad}` is at most `e^{ε |V|}`, `N_bad` the number of bad links. -/
theorem IsLinkBasis.exists_tsum_exp_badLink_le {G : Type*} [Group G] {n : Type*} [Fintype n]
    [LinearOrder n] [Nonempty n] {D : G →* Matrix n n ℂ} {κ ι : Type*} [Fintype ι] [DecidableEq ι]
    [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G] {μ : Measure G} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    [μ.IsOpenPosMeasure] {hD : Continuous D} {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ}
    {T : ι → lieAlgebra D} (hT : IsColourBasis T) {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ}
    {o : κ} {c : ℝ} (hc : 0 < c) (hb : IsLinkBasis μ hD hU T b ev o c)
    (hdet : ∀ g, (D g).det = 1) {f : κ → ℕ} (hUl : IsUnitaryLink b f (linkU D) (linkUrev D))
    {M : ℕ} {u₀ : κ → ℝ} (hu : IsFluxLabel b ev o c M u₀) (hM : 1 ≤ M)
    (hQ : (gaugeLink D).IsFluxFree (constProj μ hD)) (k d q : ℕ) {K ε ϑ : ℝ} (hK : 1 ≤ K)
    (hϑ : 0 ≤ ϑ) (hε : 0 < ε) :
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
        Summable (fun k ↦ p k * ‖expCount (badLinkCount Λ) (badLinkCount_le Λ) (ϑ / 2) (ψ k)‖ ^ 2) ∧
          ∑' k, p k * ‖expCount (badLinkCount Λ) (badLinkCount_le Λ) (ϑ / 2) (ψ k)‖ ^ 2 ≤
            Real.exp (ε * Fintype.card V) := by
  set s₀ := ϑ / 2 with hs₀
  have hs₀0 : 0 ≤ s₀ := by positivity
  set κ₀ : ℝ := (s₀ + 2) * d + 1 with hκ₀
  have hκ₀1 : 1 ≤ κ₀ := by rw [hκ₀]; linarith [show 0 ≤ (s₀ + 2) * d by positivity]
  have hκ₀0 : 0 < κ₀ := by linarith
  obtain ⟨w₀, B, hw₀, hB, -, H⟩ := hb.exists_relative_bound hc hdet hUl hu hM hQ (κ₀ := κ₀) hκ₀0
  obtain ⟨R, hR0, hpart⟩ := hb.exists_tsum_exp_ev_le hT hc
  -- the constants
  set q' : ℝ := q + 1 with hq'
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hq'0 : 0 < q' := by positivity
  set ε₁ := ε / (4 * q') with hε₁
  have hε₁0 : 0 < ε₁ := by positivity
  set A₁ := R * Real.exp c + 4 ^ Fintype.card n with hA₁
  have hA₁0 : 0 < A₁ := by positivity
  set Y := max c (A₁ / ε₁) with hY
  have hYc : c ≤ Y := le_max_left _ _
  have hY0 : 0 < Y := hc.trans_le hYc
  have hYε : A₁ * Real.exp (-Y) ≤ ε₁ := by
    have h1 : A₁ / ε₁ ≤ Real.exp Y :=
      (le_max_right _ _).trans ((by linarith : Y ≤ Y + 1).trans (Real.add_one_le_exp Y))
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    rw [div_le_iff₀ hε₁0] at h1
    linarith
  set y₁ := 4 * s₀ + 2 * Y with hy₁
  have hy₁0 : 0 < y₁ := by positivity
  set η₀ := ε / (4 * (2 * s₀ + y₁)) with hη₀
  have hη₀0 : 0 < η₀ := by positivity
  obtain ⟨n₁, hn₁⟩ := exists_volume q hη₀0
  obtain ⟨n₂, hn₂⟩ := exists_nat_ge (Fintype.card n * Real.log 2 / (ε / 4))
  set ε₂ := ε / (4 * (8 * s₀ + 8) * q') with hε₂
  have hε₂0 : 0 < ε₂ := by positivity
  have hB1 : 0 < B + 1 := by linarith
  set w := min w₀ (min (1 / 2) (min (1 / (2 * (B + 1))) ε₂)) with hw
  have hw0 : 0 < w := lt_min hw₀ (lt_min (by norm_num) (lt_min (by positivity) hε₂0))
  have hww₀ : w ≤ w₀ := min_le_left _ _
  have hw1 : w ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hw2 : w ≤ 1 / (2 * (B + 1)) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hw3 : w ≤ ε₂ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hBw : B * w ≤ 1 / 2 := by
    rw [le_div_iff₀ (by positivity)] at hw2
    nlinarith
  set W := wallConstant (Fintype.card n) M k d c c K κ₀ with hW
  set τ₀ := termConstant (Fintype.card n) M k d c K κ₀ with hτ₀
  have hτ₀0 : 0 ≤ τ₀ := termConstant_nonneg _ _ _ _ _ hc (zero_le_one.trans hK)
  have hWτ : τ₀ + 1 ≤ W := by
    rw [hW, wallConstant, ← hτ₀]
    have h1 : 0 ≤ 5 * 1100 ^ 2 * τ₀ ^ 3 * (c * c / 4) := by positivity
    have h2 : 0 ≤ (d : ℝ) * Real.exp (wallRate (Fintype.card n) κ₀ * k) *
      ((Fintype.card n + 2 * K ^ 2) / c) * (4 / c) := by positivity
    linarith
  have hW0 : 0 < W := by linarith
  refine ⟨min (w / W) (min 1 (c ^ 2 / (4 * 2))), y₁, max n₁ n₂, lt_min (div_pos hw0 hW0)
    (lt_min one_pos (by positivity)), hy₁0, ?_⟩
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
  set δ := 3 * j * Fintype.card (E ⊕ V) * Real.exp (-(κ₀ / 2 * Fintype.card V)) with hδ
  have hδ0 : 0 ≤ δ := by positivity
  obtain ⟨U, E₀, hUu, hUF, hform, hχ, -, hmom⟩ := H (J := J) (j := j) (w := w)
    (δ := δ) r hm hut htr hs hconn hp hCj hCt ha hθ hteq hβle hK hk hd (by
      rw [← hW]
      nth_rw 1 [hθx]
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hxW ha.le) (by linarith) hww₀ rfl rfl hj1 rfl rfl
  have hdeg : ∀ v, (Finset.univ.filter fun e ↦ v = Λ.src e ∨ v = Λ.dst e).card ≤ d := fun v ↦ by
    refine le_trans ?_ (hd (.inr v))
    rw [← Finset.card_map (Function.Embedding.inr : E ↪ P ⊕ E)]
    refine Finset.card_le_card fun i hi ↦ ?_
    obtain ⟨e, he, rfl⟩ := Finset.mem_map.1 hi
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
      Finset.mem_biUnion.2 ⟨e, Finset.mem_filter.2 ⟨Finset.mem_univ e, .inl (.inl rfl)⟩,
        inr_mem_hopSites.2 (Finset.mem_filter.1 he).2⟩⟩
  -- the slope of the exponential moments and the temperature
  set y := 2 * s₀ / ((1 - w) * j) with hy
  set c' := 1 - B * w with hc'
  have hc'0 : 1 / 2 ≤ c' := by linarith
  set b₁ := y₁ / j with hb₁
  have hb₁b : b₁ ≤ b₀ := (div_le_iff₀ hj0).2 hb₀
  obtain ⟨hy0, hyj, hyb, hYj, hYa, hY4⟩ := slope_arithmetic (y₁ := y₁) hs₀0 hj0 ha hc hj1 hw1 hc'0
    hYc hy₁
  obtain ⟨hs1, hs2⟩ := hpart _ (by linarith : (1 : ℝ) ≤ (b₁ - y) * c' * a)
  simp only [mul_assoc ((b₁ - y) * c')] at hs1 hs2
  set R' := R * Real.exp (-(((b₁ - y) * c' * a - 1) * c)) with hR'
  have hR'0 : 0 ≤ R' := by positivity
  obtain ⟨h1, h2⟩ := hm.tsum_exp_badLink_le_of_relative (y := y) (s' := s₀)
    (m₀ := y * (δ + 2 * w * (j * Fintype.card (E ⊕ V))) + 8 * (τ₀ * (θ / a)) *
      Fintype.card (E ⊕ V)) hE hconn
    (isSelfAdjoint_sum _ fun i _ ↦
      (MatterLattice.isFermionMatter_fock_lattice (V := V) hU).isSelfAdjoint hUl r i)
    hUu hUF hform hχ (fun ψ hψF lam hψe ↦ by
      refine (hmom (badLinkCount_le Λ) (isLocalCount_badLinkCount hdeg) (fun x ↦ ?_) hs₀0
        (by rw [hκ₀]; linarith) hw1 ψ hψF lam hψe).trans (le_of_eq ?_)
      · have h1 := hE.mul_sum_badLink_le (Λ := Λ) x
        rwa [hJN, ← badLinkCount_eq_sum] at h1
      · congr 2
        rw [hy]
        ring)
    hδ0 (by linarith) hy0 hyb hb₁b hR'0 hs1 hs2 h hψ hcompl
  refine ⟨h1, h2.trans (Real.exp_le_exp.2 ?_)⟩
  rw [hJN]
  have hVpos : 1 ≤ Fintype.card V := Fintype.card_pos
  have h3 : R' + 4 ^ Fintype.card n * Real.exp (-((b₁ - y) * c' * j)) ≤ ε₁ := by
    refine le_trans ?_ hYε
    rw [hA₁, add_mul, mul_assoc R, ← Real.exp_add]
    refine add_le_add (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hR0)
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (by positivity))
    have h4 := mul_le_mul_of_nonneg_right hYa hc.le
    rw [div_mul_cancel₀ _ hc.ne'] at h4
    linarith
  have hqε : ε₁ * q ≤ ε / 4 := by
    calc ε₁ * q ≤ ε₁ * q' := mul_le_mul_of_nonneg_left (by linarith) hε₁0.le
      _ = ε / 4 := by rw [hε₁]; field_simp
  refine exponent_arithmetic (y₁ := y₁) (η₀ := η₀) (q := q) hs₀0 hj0 hyj hw0.le hτw hδ0 ?_ hy₁0.le
    (le_of_eq (by rw [hη₀]; field_simp)) hVpos hcard ?_ ?_ ?_ (by positivity)
    ((mul_le_mul_of_nonneg_right h3 hq0).trans hqε) hε
  · have h4 := mul_le_mul_of_nonneg_left (hn₁ _ ((le_max_left _ _).trans hn))
      (show 0 ≤ j / 2 by positivity)
    refine le_trans ?_ h4
    rw [hδ, hcard]
    push_cast
    have h5 : Real.exp (-(κ₀ / 2 * Fintype.card V)) ≤ Real.exp (-(1 / 2 * Fintype.card V)) :=
      Real.exp_le_exp.2 (neg_le_neg (by gcongr))
    calc 3 * j * (q * Fintype.card V) * Real.exp (-(κ₀ / 2 * Fintype.card V)) ≤
          3 * j * (q * Fintype.card V) * Real.exp (-(1 / 2 * Fintype.card V)) := by gcongr
      _ = _ := by ring
  · rw [Fintype.card_sum]
    exact Nat.le_add_right _ _
  · calc (8 * s₀ + 8) * w * q ≤ (8 * s₀ + 8) * ε₂ * q' := by
          gcongr
          linarith
      _ = ε / 4 := by rw [hε₂]; field_simp
  · have h4 := hn₂.trans (Nat.cast_le.2 ((le_max_right n₁ n₂).trans hn))
    rw [div_le_iff₀ (by positivity)] at h4
    linarith

/-- The exponential moment in one state. -/
theorem norm_expCount_sq_eq {n κ V E : Type*} [Fintype n] [Fintype E] (Λ : Lattice V E) (ϑ : ℝ)
    (ψ : ConfigL2 (E ⊕ V) (κ × Finset n)) :
    ‖expCount (badLinkCount Λ) (badLinkCount_le Λ) (ϑ / 2) ψ‖ ^ 2 =
      ∑' x, Real.exp (ϑ * badLinkCount Λ x) * ‖ψ x‖ ^ 2 := by
  rw [← tsum_norm_sq]
  refine tsum_congr fun x ↦ ?_
  rw [expCount_apply, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), ← Real.exp_natCast_mul]
  congr 2
  push_cast
  ring

/-- **An event with many bad links is improbable**: if there are at least `m` bad links in all
configurations of `S`, the weight of `S` is at most `e^{-ϑ m}` times the exponential moment. -/
theorem norm_cut_sq_le_of_badLinkCount {n κ V E : Type*} [Fintype n] [Fintype E] (Λ : Lattice V E)
    {ϑ : ℝ} (hϑ : 0 ≤ ϑ) {S : Set (E ⊕ V → κ × Finset n)} {m : ℝ}
    (hS : ∀ x ∈ S, m ≤ badLinkCount Λ x) (ψ : ConfigL2 (E ⊕ V) (κ × Finset n)) :
    ‖cut S ψ‖ ^ 2 ≤ Real.exp (-(ϑ * m)) *
      ‖expCount (badLinkCount Λ) (badLinkCount_le Λ) (ϑ / 2) ψ‖ ^ 2 := by
  rw [← tsum_norm_sq, ← tsum_norm_sq, ← tsum_mul_left]
  refine (FluxTail.summable_norm_sq _).tsum_le_tsum (fun x ↦ ?_)
    ((FluxTail.summable_norm_sq _).mul_left _)
  by_cases hx : x ∈ S
  · rw [cut_apply_of_mem hx, expCount_apply, norm_mul, mul_pow, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_natCast_mul, ← mul_assoc,
      ← Real.exp_add]
    refine le_mul_of_one_le_left (sq_nonneg _) (Real.one_le_exp ?_)
    have h1 := mul_le_mul_of_nonneg_left (hS x hx) hϑ
    push_cast
    linarith
  · rw [cut_apply_of_notMem hx, norm_zero, zero_pow two_ne_zero]
    positivity

/-- **Many walls are exponentially improbable at low temperature, for `SU(N)` with massless
quarks.** Let `N ≥ 3`. There is an eigenbasis `b` of the electric energy of a link of `SU(N)`, such
that for every dimension `D ≥ 1`, `K ≥ 1`, `ϑ ≥ 0` and `ε > 0` there are `x₀ > 0`, `y₀ > 0` and `L₀`
with the following property. Let `L ≥ L₀` be even, let the hopping amplitudes on the torus
`(ℤ/L)^D` be real with `|t_e| = θ`, `0 < θ ≤ x₀ a`, and let the coefficients of the plaquettes be
real with `|β_p| ≤ K θ`. Let `b₀` be an inverse temperature with `b₀ j ≥ y₀`, `j = θ²/(a C_F)`. The
Gibbs state on the gauge-invariant states exists (`LGT.YangMills.IsGaugeGibbs`), and with the number
`N_bad` of the links `(x, y)` with `(n_x, n_y) ≠ (0, N), (N, 0)`

* **`⟨e^{ϑ N_bad}⟩ ≤ e^{ε L^D}`**;
* **every set `S` of configurations with at least `m` bad links each has a probability of at most
  `e^{-ϑ m + ε L^D}`**.

`x₀`, `y₀` and `L₀` depend on `N`, `D`, `K`, `ϑ` and `ε` only. The number `ϑ` is arbitrary, but the
coupling has to be stronger for a larger `ϑ`. The sum over `x` converges because `N_bad` is bounded,
and the convergence of the sum over `k` is part of the statement. -/
theorem exists_exp_badLink_le_torus {N : ℕ} (hN : 3 ≤ N)
    [MeasurableSpace (specialUnitaryGroup (Fin N) ℂ)] [BorelSpace (specialUnitaryGroup (Fin N) ℂ)]
    (μ : Measure (specialUnitaryGroup (Fin N) ℂ)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    [μ.IsOpenPosMeasure] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : ι → lieAlgebra (specialUnitaryHom (Fin N))} (hT : IsColourBasis T) :
    ∃ (κ : Type) (b : Module.Basis κ ℂ (Space (specialUnitaryHom (Fin N)))) (ev : κ → ℝ) (o : κ),
      IsLinkBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup T b ev o
        (fundamentalCasimir (Fin N)) ∧
      (∃ f, IsUnitaryLink b f (linkU (specialUnitaryHom (Fin N)))
        (linkUrev (specialUnitaryHom (Fin N)))) ∧
      ∀ (D : ℕ), 1 ≤ D → ∀ (K ϑ ε : ℝ), 1 ≤ K → 0 ≤ ϑ → 0 < ε →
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
          Summable (fun k ↦ p k *
            ∑' x, Real.exp (ϑ * badLinkCount (hypercubicTorus L D) x) * ‖ψ k x‖ ^ 2) ∧
          ∑' k, p k * ∑' x, Real.exp (ϑ * badLinkCount (hypercubicTorus L D) x) * ‖ψ k x‖ ^ 2 ≤
            Real.exp (ε * L ^ D) ∧
          ∀ (S : Set (((Fin D → ZMod L) × Fin D) ⊕ (Fin D → ZMod L) → κ × Finset (Fin N))) (m : ℝ),
            (∀ x ∈ S, m ≤ badLinkCount (hypercubicTorus L D) x) →
              ∑' k, p k * ‖cut S (ψ k)‖ ^ 2 ≤ Real.exp (-(ϑ * m) + ε * L ^ D) := by
  obtain ⟨κ, b, ev, o, u₀, hb, ⟨f, hUl⟩, hu, hQ, hmodel⟩ := exists_quarkModel_specialUnitary hN μ hT
  refine ⟨κ, b, ev, o, hb, ⟨f, hUl⟩, fun D hD K ϑ ε hK hϑ hε ↦ ?_⟩
  have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 (by omega)
  have hC : 0 < fundamentalCasimir (Fin N) := fundamentalCasimir_pos
  obtain ⟨x₀, y₀, n₀, hx₀, hy₀, H⟩ := hb.exists_tsum_exp_badLink_le hT hC (fun g ↦ g.2.2) hUl hu
    (by nlinarith) hQ (12 * D) (12 * D ^ 2) (D + 1) hK hϑ hε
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
  obtain ⟨h4, h5⟩ := H (β := β) (t := t) (s := evenVertex L D) r
    (by rw [hcardV]; exact ((le_max_left _ _).trans hL).trans (Nat.le_self_pow (by omega) L)) hcard
    hm (fun _ _ ↦ rfl) htr hs (MatterSites.hypercubicTorus_connected hL2)
    (fun p ↦ (hypercubicSquares_nodup p).2) hCj hCt ha hθ hθa hteq hβle card_quarkSites_torus_le
    card_filter_quarkSites_torus_le hb₀ h1 h2 h3
  rw [hcardV, Nat.cast_pow] at h5
  refine ⟨?_, ?_, fun S m hS ↦ ?_⟩
  · simpa only [norm_expCount_sq_eq] using h4
  · simpa only [norm_expCount_sq_eq] using h5
  · have h6 : ∀ k, p k * ‖cut S (ψ k)‖ ^ 2 ≤ Real.exp (-(ϑ * m)) *
        (p k * ‖expCount (badLinkCount (hypercubicTorus L D)) (badLinkCount_le _) (ϑ / 2)
          (ψ k)‖ ^ 2) := fun k ↦ by
      have h7 := mul_le_mul_of_nonneg_left
        (norm_cut_sq_le_of_badLinkCount (hypercubicTorus L D) hϑ hS (ψ k)) (h1.weight_pos k).le
      linarith
    have h7 := (h4.mul_left (Real.exp (-(ϑ * m)))).of_nonneg_of_le
      (fun k ↦ mul_nonneg (h1.weight_pos k).le (sq_nonneg _)) h6
    refine (h7.tsum_le_tsum h6 (h4.mul_left _)).trans ?_
    rw [tsum_mul_left, Real.exp_add]
    exact mul_le_mul_of_nonneg_left h5 (Real.exp_pos _).le

end YangMills

end LGT

end
