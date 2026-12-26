/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CompactGroupFermionExpansion
import LGTLean.Examples.FillingGapTorus
import LGTLean.Examples.FillingIndex

/-!
# `SU(N)` with quarks at fractional filling has no unique gapped ground state, in every dimension

Kogut–Susskind Hamiltonians of `SU(N)`, `N ≥ 2`, with one species of fermions in the fundamental
representation at every vertex of the torus `(ℤ/L)^d`, **for every dimension `d ≥ 1`, every coupling
and without a cutoff of the link spaces**:

`Σ_e a_e E_e² + Σ_v m_v(n_v) + Σ_p (β_p tr U_p + h.c.) + Σ_e (t_e ψ†_x U_e ψ_y + h.c.)`,

with couplings that do not change under the translation by one step in **one** direction `ν`, and
`|β_p|, |t_e| ≤ β₀`. The electric couplings `a_e` and the on-site energies `m_v` need no bound.

* `LGT.YangMills.IsLinkBasis.exists_norm_exp_filling_torus_le`: a ground state on the
  gauge-invariant states with the gap `Δ` and with `Q` quarks satisfies
  `|e^{2πi Q/(N L)} - 1| ≤ C L^d e^{-c L^{1/2}}`, with constants that depend on `N`, `d`, `β₀` and
  `Δ` only.
* `LGT.YangMills.IsLinkBasis.exists_dvd_of_gap_torus`: **for `L ≥ L₀(N, d, β₀, Δ)` the number of
  baryons for every step in the direction `ν`, `Q/(N L)`, is an integer.** So at a filling for which
  it is not an integer there is no unique ground state with a gap that is uniform in `L`.

* `LGT.YangMills.IsLinkBasis.exists_dvd_card_mul_of_gap_torus`: **several vacua.** Let `q` states
  with `Q` quarks have a gap above them that is larger than twice their splitting, among the
  gauge-invariant states with `Q` quarks. For `L ≥ L₀(N, d, β₀, Δ - 2δ, q)` the number `q` is a
  multiple of the denominator of `Q/(N L)`.

**What it does not say.** The gap is a hypothesis. At a fractional filling the ground states of
large tori may be gapless or nearly degenerate; the theorem does not decide between them. At half filling, `2 Q = N L^d`, the number `Q/(N L) = L^{d-1}/2` is an
integer for `d ≥ 2` and even `L`, and the theorem says nothing. The signs of massless staggered
fermions on the torus need an even `L` for `d ≥ 2`; the theorem then concerns other fillings, and at
half filling lattices with an odd cross section, to which
`LGT.YangMills.IsLinkBasis.exists_norm_exp_filling_sub_one_le` applies. Record:
`docs/conjectures/filling_index.md`.
-/

open Filter ManyBody MeasureTheory SpectralFilter Topology LGT.FluxTail LGT.LocalCutoff
open Matrix (specialUnitaryGroup)
open scoped lp TensorProduct

noncomputable section

namespace LGT

namespace YangMills

open RepFunctions GaugeSystem MatterSites MatterLattice

/-! ### Two estimates -/

/-- The distance of a root of unity of order `K` from one. -/
theorem four_div_le_norm_exp_sub_one {K Q : ℕ} (hK : 0 < K) (h : ¬K ∣ Q) :
    4 / (K : ℝ) ≤ ‖Complex.exp ((2 * Real.pi * (Q / K) : ℝ) * Complex.I) - 1‖ := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hr0 : 0 < Q % K := Nat.pos_of_ne_zero fun h0 ↦ h (Nat.dvd_of_mod_eq_zero h0)
  have hrK : Q % K < K := Nat.mod_lt _ hK
  set x : ℝ := Real.pi * ((Q % K : ℕ) / K) with hx
  have h1 : Complex.exp ((2 * Real.pi * (Q / K) : ℝ) * Complex.I) =
      Complex.exp (Complex.I * (2 * x : ℝ)) := by
    have h2 : (Q : ℝ) = K * (Q / K : ℕ) + (Q % K : ℕ) := by
      exact_mod_cast (Nat.div_add_mod Q K).symm
    have h3 : ((2 * Real.pi * (Q / K) : ℝ) : ℂ) * Complex.I =
        Complex.I * (2 * x : ℝ) + (Q / K : ℕ) * (2 * Real.pi * Complex.I) := by
      have h4 : (2 * Real.pi * (Q / K) : ℝ) = 2 * x + (Q / K : ℕ) * (2 * Real.pi) := by
        rw [h2, hx]
        field_simp
        ring
      rw [h4]
      push_cast
      ring
    rw [h3, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
  have hr1 : (1 : ℝ) / K ≤ (Q % K : ℕ) / K := by
    gcongr
    exact_mod_cast hr0
  have hr2 : ((Q % K : ℕ) : ℝ) / K ≤ 1 - 1 / K := by
    rw [le_sub_iff_add_le, ← add_div, div_le_one hK']
    exact_mod_cast hrK
  have hpi := Real.pi_pos
  have h5 : 2 / (K : ℝ) ≤ Real.sin x := by
    rcases le_total x (Real.pi / 2) with h6 | h6
    · refine le_trans ?_ (Real.mul_le_sin (by positivity) h6)
      rw [hx, ← mul_assoc, div_mul_cancel₀ _ hpi.ne', div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left hr1 zero_le_two
    · have h7 : x ≤ Real.pi := by
        rw [hx]
        refine mul_le_of_le_one_right hpi.le (hr2.trans ?_)
        linarith [(by positivity : (0 : ℝ) < 1 / K)]
      rw [← Real.sin_pi_sub]
      refine le_trans ?_ (Real.mul_le_sin (sub_nonneg.2 h7) (by linarith))
      have h8 : 2 / Real.pi * (Real.pi - x) = 2 * (1 - (Q % K : ℕ) / K) := by
        rw [hx]
        field_simp
      rw [h8, div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left (by linarith) zero_le_two
  rw [h1, Complex.norm_exp_I_mul_ofReal_sub_one, mul_div_cancel_left₀ _ two_ne_zero,
    Real.norm_eq_abs]
  refine le_trans ?_ (le_abs_self _)
  calc 4 / (K : ℝ) = 2 * (2 / K) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h5 zero_le_two

/-- A power of `L` times `e^{-c L^α}` tends to zero. -/
theorem exists_forall_pow_mul_exp_lt (C : ℝ) {c α ε : ℝ} (hc : 0 < c) (hα : 0 < α) (hε : 0 < ε)
    (p : ℕ) : ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
      C * (L : ℝ) ^ p * Real.exp (-(c * (L : ℝ) ^ α)) < ε := by
  have h1 : Tendsto (fun L : ℕ ↦ (L : ℝ) ^ α) atTop atTop :=
    (tendsto_rpow_atTop hα).comp tendsto_natCast_atTop_atTop
  have h2 := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (p / α) c hc).comp h1).const_mul C
  rw [mul_zero] at h2
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.1 (h2.eventually (gt_mem_nhds hε))
  refine ⟨L₀, fun L hL ↦ lt_of_eq_of_lt ?_ (hL₀ L hL)⟩
  simp only [Function.comp_apply]
  rw [← Real.rpow_mul (Nat.cast_nonneg L), mul_div_cancel₀ _ hα.ne', Real.rpow_natCast, mul_assoc,
    neg_mul]

/-! ### The torus -/

/-- A function of the number of the fermions is gauge invariant. -/
theorem MatterSites.IsNumberedMatter.commute_charge_diagonalEnd {G : Type*} [Group G] {n : Type*}
    [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ} {m Mm V : Type*} [AddCommGroup Mm]
    [Module ℂ Mm] {bm : Module.Basis m ℂ Mm} {matter : V → Matter D (Module.End ℂ Mm)} {N : m → ℕ}
    (h : IsNumberedMatter bm matter N) (g : ℕ → ℝ) (v : V) (x : G) :
    Commute ((matter v).charge x).val (diagonalEnd bm fun μ ↦ (g (N μ) : ℂ)) := by
  refine bm.ext fun ν ↦ bm.repr.injective (Finsupp.ext fun μ ↦ ?_)
  rw [mul_apply_eq_comp, mul_apply_eq_comp, diagonalEnd_basis, map_smul, map_smul, repr_diagonalEnd,
    Finsupp.smul_apply, smul_eq_mul]
  by_cases h0 : bm.repr (((matter v).charge x).val (bm ν)) μ = 0
  · rw [h0, mul_zero, mul_zero]
  · rw [h.charge v x μ ν h0]

section Torus

variable {n : Type*} [Fintype n] [LinearOrder n] [Nontrivial n]
  [MeasurableSpace (specialUnitaryGroup n ℂ)] [BorelSpace (specialUnitaryGroup n ℂ)]
  {μ : Measure (specialUnitaryGroup n ℂ)} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
  [μ.IsOpenPosMeasure] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {T : ι → lieAlgebra (specialUnitaryHom n)} {κ : Type*}
  {b : Module.Basis κ ℂ (Space (specialUnitaryHom n))} {ev : κ → ℝ} {o : κ}

/-- **Several vacua of `SU(N)` with quarks on the torus `(ℤ/L)^d`.** For all `d`, `β₀` and `s > 0`
there are `C` and `c > 0` such that for every `L ≥ 2`, every direction `ν`, every order `r` of the
vertices and all couplings `a`, `β`, `t` and on-site energies `M` that do not change under the
translation by one step in the direction `ν`, with `|β_p|, |t_e| ≤ β₀`: let `q` orthonormal
eigenstates among the gauge-invariant states with `Q` quarks have energies in `[E₀, E₀ + δ]`, and
let the other gauge-invariant states with `Q` quarks have energies of at least `E₀ + Δ`
**(hypothesis)**, `2 δ + 2 s < Δ`. Then

`|e^{2πi q Q/(N L)} - 1| ≤ q! q² C L^d e^{-c L^α}`,

with the exponent `α = 1/2` of the filter. The constants do not depend on `q`, `L`, `a` and `M`. -/
theorem IsLinkBasis.exists_norm_exp_card_mul_filling_torus_le (hT : IsColourBasis T)
    (hb : IsLinkBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup T b ev o
      (fundamentalCasimir n)) (d : ℕ) {β₀ s : ℝ} (hβ₀ : 0 ≤ β₀) (hs : 0 < s) :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ (L : ℕ) [NeZero L], 2 ≤ L → ∀ (ν : Fin d)
      (r : (Fin d → ZMod L) ↪ ℕ) {a : (Fin d → ZMod L) × Fin d → ℝ}
      {β : (Fin d → ZMod L) × {μν : Fin d × Fin d // μν.1 < μν.2} → ℂ}
      {t : (Fin d → ZMod L) × Fin d → ℂ} {M : (Fin d → ZMod L) → ℕ → ℝ},
      (∀ x i, a (x + Pi.single ν 1, i) = a (x, i)) →
      (∀ x p, β (x + Pi.single ν 1, p) = β (x, p)) →
      (∀ x i, t (x + Pi.single ν 1, i) = t (x, i)) → (∀ x, M (x + Pi.single ν 1) = M x) →
      (∀ p, ‖β p‖ ≤ β₀) → (∀ e, ‖t e‖ ≤ β₀) →
      ∀ {I : Type*} [Fintype I] [Nonempty I] {Q : ℕ}
        {Ψ : I → ConfigL2 (((Fin d → ZMod L) × Fin d) ⊕ (Fin d → ZMod L)) (κ × Finset n)}
        {En : I → ℝ} {E₀ δ Δ : ℝ}, 2 * δ + 2 * s < Δ →
      IsGappedGroundSpaceOn
        (physicalSubspace b (FermionFock.basis n) (hypercubicTorus L d)
          (fun _ ↦ FermionFock.matter (specialUnitaryHom n)) o ∅ ⊓
            numberSubspace κ (Fin d → ZMod L) ((Fin d → ZMod L) × Fin d) Finset.card Q)
        (latticeEnergy ev a fun x s ↦ M x s.card)
        (∑ i, quarkTerm b (hypercubicTorus L d) (hypercubicSquares L d) β t r i) Ψ En E₀ δ Δ →
        ‖Complex.exp ((2 * Real.pi * ((Fintype.card I * Q : ℕ) / (Fintype.card n * L : ℕ)) : ℝ) *
            Complex.I) - 1‖ ≤ (Fintype.card I).factorial * (Fintype.card I : ℝ) ^ 2 *
          (C * (L : ℝ) ^ d * Real.exp (-(c * (L : ℝ) ^ kernelExponent 1))) := by
  classical
  have hcE : 0 < fundamentalCasimir n := fundamentalCasimir_pos
  obtain ⟨Z, ω, hZ, hω, hDZ⟩ := exists_center_specialUnitaryGroup_exp n
  set φ : ℝ := 2 * Real.pi / Fintype.card n with hφ
  obtain ⟨C, c, hC, hc, H⟩ := hb.exists_norm_exp_card_mul_filling_sub_one_le hcE hT
    (FermionFock.basis n) ∅ Finset.card (2 * d + 4) hβ₀ hs
  refine ⟨C * (d + 2) * (1 + |φ|), c, by positivity, hc, ?_⟩
  intro L _ hL ν r a β t M ha hβ ht hM hβ1 ht1 I _ _ Q Ψ En E₀ δ Δ hsΔ hΨ
  have : Fact (1 < L) := ⟨hL⟩
  have hd1 : 1 ≤ d := Nat.one_le_iff_ne_zero.2 fun h0 ↦ by subst h0; exact ν.elim0
  have hF := isFermionMatter_fock_lattice (V := Fin d → ZMod L) (D := specialUnitaryHom n)
    specialUnitaryHom_mem_unitaryGroup
  have hN := isNumberedMatter_fock (D := specialUnitaryHom n) (V := Fin d → ZMod L)
  have hbd : IsBoundedLatticeMatter (FermionFock.basis n)
      (fun _ : Fin d → ZMod L ↦ FermionFock.matter (specialUnitaryHom n)) a β t
      (fun x s ↦ M x s.card) (-∑ e, |a e|) (∑ e, |a e|) β₀
      (∑ x, ∑ s : Finset n, |M x s.card|) :=
    { le_electric := fun e ↦ (neg_le_neg (Finset.single_le_sum (f := fun e ↦ |a e|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ e))).trans (neg_abs_le _)
      electric_le := fun e ↦ (le_abs_self _).trans (Finset.single_le_sum (f := fun e ↦ |a e|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ e))
      plaquette_le := hβ1
      hopping_le := ht1
      mass_le := fun x s ↦ (Finset.single_le_sum (f := fun s : Finset n ↦ |M x s.card|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ s)).trans
          (Finset.single_le_sum (f := fun x ↦ ∑ s : Finset n, |M x s.card|)
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ x))
      unitary := hF.unitary
      mass_invariant := fun x g ↦ hN.commute_charge_diagonalEnd (M x) x g }
  have hdir := isRingDirection_hypercubicTorus (L := L) ν
  have hstep : ∀ (x : Fin d → ZMod L) (i : Fin d),
      (x + Pi.single i 1 : Fin d → ZMod L) ν = x ν ∨
        (x + Pi.single i 1 : Fin d → ZMod L) ν = x ν + 1 := fun x i ↦ by
    by_cases hi : ν = i
    · subst hi
      exact Or.inr (by rw [Pi.add_apply, Pi.single_eq_same])
    · exact Or.inl (by rw [Pi.add_apply, Pi.single_eq_of_ne hi, add_zero])
  have hmain := H (φ := φ) (c := fun x : Fin d → ZMod L ↦ x ν) (S := directionLinks L ν) hsΔ hbd hF
    hN
    (fun p ↦ (card_fermionSites_le card_links_hypercubicSquares p).trans (by omega))
    (fun s ↦ (card_filter_fermionSites_hypercubicTorus_le hd1 s).trans (by omega))
    hdir.along hdir.transverse (fun p ↦ ⟨p.1 ν, fun e he ↦ by
      have h1 : e ∈ (hypercubicPlaquette p.1 p.2.val.1 p.2.val.2).links := he
      rw [links_hypercubicPlaquette] at h1
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1
      rcases h1 with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact hstep _ _
      · exact hstep _ _
      · exact Or.inl rfl⟩)
    (isLatticeSymmetry_hypercubicTorus (Pi.single ν 1)) (fun x ↦ by
      change (x + Pi.single ν 1 : Fin d → ZMod L) ν = x ν + 1
      rw [Pi.add_apply, Pi.single_eq_same]) (fun e ↦ by
      simp [directionLinks, hypercubicLinkTranslation]) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun e ↦ ha e.1 e.2) (fun p ↦ hβ p.1 p.2) (fun e ↦ ht e.1 e.2)
    (fun x ↦ funext fun s ↦ congrFun (hM x) s.card) hZ (by
      rw [hω, hφ]
      congr 1
      push_cast
      ring) (fun _ ↦ charge_fock_of_smul_one hDZ) r hΨ
  have h1 : (2 * Real.pi * ((Fintype.card I * Q : ℕ) / (Fintype.card n * L : ℕ)) : ℝ) =
      φ * (Fintype.card I * Q / L) := by
    rw [hφ]
    push_cast
    field_simp
  rw [h1]
  refine hmain.trans ?_
  rw [mul_assoc ((Fintype.card I).factorial * (Fintype.card I : ℝ) ^ 2)]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _))
    (by positivity)
  have h2 : (Fintype.card (((Fin d → ZMod L) × Fin d) ⊕ (Fin d → ZMod L)) : ℝ) =
      (L : ℝ) ^ d * d + (L : ℝ) ^ d := by
    simp [ZMod.card]
  have h3 : (1 : ℝ) ≤ (L : ℝ) ^ d := one_le_pow₀ (by exact_mod_cast NeZero.pos L)
  rw [h2]
  have h4 : 0 ≤ C * (1 + |φ|) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h3 h4]

/-- **The filling of `SU(N)` with quarks on the torus `(ℤ/L)^d`, in a ground state with a gap.** For
all `d`, `β₀` and `Δ > 0` there are `C` and `c > 0` such that for every `L ≥ 2`, every direction
`ν`, every order `r` of the vertices and all couplings `a`, `β`, `t` and on-site energies `M` that
do not change under the translation by one step in the direction `ν`, with `|β_p|, |t_e| ≤ β₀`: a
normalized ground state on the gauge-invariant states with the gap `Δ` **(hypothesis)** has a
definite number `Q` of quarks, and

`|e^{2πi Q/(N L)} - 1| ≤ C L^d e^{-c L^α}`,

with the exponent `α = 1/2` of the filter. The constants do not depend on `L`, `a` and `M`. -/
theorem IsLinkBasis.exists_norm_exp_filling_torus_le (hT : IsColourBasis T)
    (hb : IsLinkBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup T b ev o
      (fundamentalCasimir n)) (d : ℕ) {β₀ Δ : ℝ} (hβ₀ : 0 ≤ β₀) (hΔ : 0 < Δ) :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ (L : ℕ) [NeZero L], 2 ≤ L → ∀ (ν : Fin d)
      (r : (Fin d → ZMod L) ↪ ℕ) {a : (Fin d → ZMod L) × Fin d → ℝ}
      {β : (Fin d → ZMod L) × {μν : Fin d × Fin d // μν.1 < μν.2} → ℂ}
      {t : (Fin d → ZMod L) × Fin d → ℂ} {M : (Fin d → ZMod L) → ℕ → ℝ},
      (∀ x i, a (x + Pi.single ν 1, i) = a (x, i)) →
      (∀ x p, β (x + Pi.single ν 1, p) = β (x, p)) →
      (∀ x i, t (x + Pi.single ν 1, i) = t (x, i)) → (∀ x, M (x + Pi.single ν 1) = M x) →
      (∀ p, ‖β p‖ ≤ β₀) → (∀ e, ‖t e‖ ≤ β₀) →
      ∀ {Ω : ConfigL2 (((Fin d → ZMod L) × Fin d) ⊕ (Fin d → ZMod L)) (κ × Finset n)} {E₀ : ℝ},
      IsGappedGroundStateOn
        (physicalSubspace b (FermionFock.basis n) (hypercubicTorus L d)
          (fun _ ↦ FermionFock.matter (specialUnitaryHom n)) o ∅)
        (latticeEnergy ev a fun x s ↦ M x s.card)
        (∑ i, quarkTerm b (hypercubicTorus L d) (hypercubicSquares L d) β t r i) Ω E₀ Δ →
      ∃ Q, Ω ∈ numberSubspace κ (Fin d → ZMod L) ((Fin d → ZMod L) × Fin d) Finset.card Q ∧
        ‖Complex.exp ((2 * Real.pi * (Q / (Fintype.card n * L : ℕ)) : ℝ) * Complex.I) - 1‖ ≤
          C * (L : ℝ) ^ d * Real.exp (-(c * (L : ℝ) ^ kernelExponent 1)) := by
  classical
  have hcE : 0 < fundamentalCasimir n := fundamentalCasimir_pos
  obtain ⟨C, c, hC, hc, H⟩ := hb.exists_norm_exp_card_mul_filling_torus_le hT d hβ₀
    (by positivity : 0 < Δ / 4)
  refine ⟨C, c, hC, hc, ?_⟩
  intro L _ hL ν r a β t M ha hβ ht hM hβ1 ht1 Ω E₀ hΩ
  have hF := isFermionMatter_fock_lattice (V := Fin d → ZMod L) (D := specialUnitaryHom n)
    specialUnitaryHom_mem_unitaryGroup
  have hl := fun g ↦ (hb.isAdjoint_translations g).1
  have hr := fun g ↦ (hb.isAdjoint_translations g).2
  obtain ⟨C₀, hC₀, hCD⟩ := exists_coeff_mem_casimirCutoff hb.casimir_eq
  have hf := isUnitaryLink_linkU continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup μ
    hT hb.haarInner_eq hC₀ hb.casimir_eq hCD
  obtain ⟨Q, hQ⟩ := exists_mem_numberSubspace hF isNumberedMatter_fock hf hl hr hT hb.casimir_eq
    (hb.ev_nonneg hcE) hb.finite r hΔ hΩ
  refine ⟨Q, hQ, ?_⟩
  have h1 := H L hL ν r ha hβ ht hM hβ1 ht1 (I := Unit)
    (by linarith : 2 * (0 : ℝ) + 2 * (Δ / 4) < Δ) (hΩ.inf_numberSubspace hQ).isGappedGroundSpaceOn
  simpa using h1

/-- **The number of vacua at fractional filling.** For all `d`, `β₀`, `s > 0` and `q` there is an
`L₀` such that for every `L ≥ L₀`, on the torus `(ℤ/L)^d`: if a Kogut–Susskind Hamiltonian with quarks,
with couplings `|β_p|, |t_e| ≤ β₀` that do not change under the translation by one step in one
direction, and with any electric couplings and on-site energies, has `q` orthonormal eigenstates
among the gauge-invariant states with `Q` quarks, with energies in `[E₀, E₀ + δ]`, and all other
such states have energies of at least `E₀ + Δ`, `2 δ + 2 s < Δ`, then `q Q/(N L)` is an integer. So
**the number of the vacua is a multiple of the denominator of the number of baryons per step.** -/
theorem IsLinkBasis.exists_dvd_card_mul_of_gap_torus (hT : IsColourBasis T)
    (hb : IsLinkBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup T b ev o
      (fundamentalCasimir n)) (d q : ℕ) {β₀ s : ℝ} (hβ₀ : 0 ≤ β₀) (hs : 0 < s) :
    ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L → ∀ (ν : Fin d)
      (r : (Fin d → ZMod L) ↪ ℕ) {a : (Fin d → ZMod L) × Fin d → ℝ}
      {β : (Fin d → ZMod L) × {μν : Fin d × Fin d // μν.1 < μν.2} → ℂ}
      {t : (Fin d → ZMod L) × Fin d → ℂ} {M : (Fin d → ZMod L) → ℕ → ℝ},
      (∀ x i, a (x + Pi.single ν 1, i) = a (x, i)) →
      (∀ x p, β (x + Pi.single ν 1, p) = β (x, p)) →
      (∀ x i, t (x + Pi.single ν 1, i) = t (x, i)) → (∀ x, M (x + Pi.single ν 1) = M x) →
      (∀ p, ‖β p‖ ≤ β₀) → (∀ e, ‖t e‖ ≤ β₀) →
      ∀ {I : Type*} [Fintype I] [Nonempty I] {Q : ℕ}
        {Ψ : I → ConfigL2 (((Fin d → ZMod L) × Fin d) ⊕ (Fin d → ZMod L)) (κ × Finset n)}
        {En : I → ℝ} {E₀ δ Δ : ℝ}, Fintype.card I = q →
        2 * δ + 2 * s < Δ →
      IsGappedGroundSpaceOn
        (physicalSubspace b (FermionFock.basis n) (hypercubicTorus L d)
          (fun _ ↦ FermionFock.matter (specialUnitaryHom n)) o ∅ ⊓
            numberSubspace κ (Fin d → ZMod L) ((Fin d → ZMod L) × Fin d) Finset.card Q)
        (latticeEnergy ev a fun x s ↦ M x s.card)
        (∑ i, quarkTerm b (hypercubicTorus L d) (hypercubicSquares L d) β t r i) Ψ En E₀ δ Δ →
        Fintype.card n * L ∣ q * Q ∧ Fintype.card n * L / (Fintype.card n * L).gcd Q ∣ q := by
  obtain ⟨C, c, hC, hc, H⟩ := hb.exists_norm_exp_card_mul_filling_torus_le hT d hβ₀ hs
  have hn : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos (α := n)
  obtain ⟨L₀, hL₀⟩ := exists_forall_pow_mul_exp_lt (q.factorial * (q : ℝ) ^ 2 * C) hc
    (kernelExponent_pos (p := 1) le_rfl) (div_pos four_pos hn) (d + 1)
  refine ⟨max L₀ 2, ?_⟩
  intro L _ hL ν r a β t M ha hβ ht hM hβ1 ht1 I _ _ Q Ψ En E₀ δ Δ hq hsΔ hΨ
  have h1 := H L ((le_max_right _ _).trans hL) ν r ha hβ ht hM hβ1 ht1 hsΔ hΨ
  rw [hq] at h1
  have hK : 0 < Fintype.card n * L := Nat.mul_pos Fintype.card_pos (NeZero.pos L)
  have hdvd : Fintype.card n * L ∣ q * Q := by
    by_contra h2
    have hLpos : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
    have h3 := (four_div_le_norm_exp_sub_one hK h2).trans h1
    have h4 := hL₀ L ((le_max_left _ _).trans hL)
    have h5 : 4 / (Fintype.card n : ℝ) = 4 / ((Fintype.card n * L : ℕ) : ℝ) * L := by
      push_cast
      field_simp
    rw [h5] at h4
    refine absurd (mul_le_mul_of_nonneg_right h3 hLpos.le) (not_le.2 (lt_of_eq_of_lt ?_ h4))
    rw [pow_succ]
    ring
  refine ⟨hdvd, ?_⟩
  exact (Nat.Coprime.dvd_mul_right (Nat.coprime_div_gcd_div_gcd
    (Nat.gcd_pos_of_pos_left _ hK))).1 (by
      obtain ⟨g, hg⟩ := Nat.gcd_dvd_right (Fintype.card n * L) Q
      have hg0 := Nat.gcd_pos_of_pos_left Q hK
      refine (Nat.div_dvd_iff_dvd_mul (Nat.gcd_dvd_left _ _) hg0).2 ?_
      calc Fintype.card n * L ∣ q * Q := hdvd
        _ = _ := by
          rw [mul_left_comm, Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)])

/-- **`SU(N)` with quarks at fractional filling has no unique ground state with a uniform gap.** For
all `d`, `β₀` and `Δ > 0` there is an `L₀` such that for every `L ≥ L₀`, on the torus `(ℤ/L)^d`: if
a Kogut–Susskind Hamiltonian with quarks, with couplings `|β_p|, |t_e| ≤ β₀` that do not change
under the translation by one step in one direction, and with any electric couplings and on-site
energies, has a ground state with the gap `Δ` on the gauge-invariant states, its number `Q` of
quarks is a multiple of `N L`. -/
theorem IsLinkBasis.exists_dvd_of_gap_torus (hT : IsColourBasis T)
    (hb : IsLinkBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup T b ev o
      (fundamentalCasimir n)) (d : ℕ) {β₀ Δ : ℝ} (hβ₀ : 0 ≤ β₀) (hΔ : 0 < Δ) :
    ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L → ∀ (ν : Fin d)
      (r : (Fin d → ZMod L) ↪ ℕ) {a : (Fin d → ZMod L) × Fin d → ℝ}
      {β : (Fin d → ZMod L) × {μν : Fin d × Fin d // μν.1 < μν.2} → ℂ}
      {t : (Fin d → ZMod L) × Fin d → ℂ} {M : (Fin d → ZMod L) → ℕ → ℝ},
      (∀ x i, a (x + Pi.single ν 1, i) = a (x, i)) →
      (∀ x p, β (x + Pi.single ν 1, p) = β (x, p)) →
      (∀ x i, t (x + Pi.single ν 1, i) = t (x, i)) → (∀ x, M (x + Pi.single ν 1) = M x) →
      (∀ p, ‖β p‖ ≤ β₀) → (∀ e, ‖t e‖ ≤ β₀) →
      ∀ {Ω : ConfigL2 (((Fin d → ZMod L) × Fin d) ⊕ (Fin d → ZMod L)) (κ × Finset n)} {E₀ : ℝ},
      IsGappedGroundStateOn
        (physicalSubspace b (FermionFock.basis n) (hypercubicTorus L d)
          (fun _ ↦ FermionFock.matter (specialUnitaryHom n)) o ∅)
        (latticeEnergy ev a fun x s ↦ M x s.card)
        (∑ i, quarkTerm b (hypercubicTorus L d) (hypercubicSquares L d) β t r i) Ω E₀ Δ →
      ∃ Q, Ω ∈ numberSubspace κ (Fin d → ZMod L) ((Fin d → ZMod L) × Fin d) Finset.card Q ∧
        Fintype.card n * L ∣ Q := by
  obtain ⟨L₀, hL₀⟩ := hb.exists_dvd_card_mul_of_gap_torus hT d 1 hβ₀ (by positivity : 0 < Δ / 4)
  obtain ⟨C, c, -, -, H⟩ := hb.exists_norm_exp_filling_torus_le hT d hβ₀ hΔ
  refine ⟨max L₀ 2, ?_⟩
  intro L _ hL ν r a β t M ha hβ ht hM hβ1 ht1 Ω E₀ hΩ
  obtain ⟨Q, hQ, -⟩ := H L ((le_max_right _ _).trans hL) ν r ha hβ ht hM hβ1 ht1 hΩ
  have h1 := hL₀ L ((le_max_left _ _).trans hL) ν r ha hβ ht hM hβ1 ht1 (I := Unit) rfl
    (by linarith : 2 * (0 : ℝ) + 2 * (Δ / 4) < Δ) (hΩ.inf_numberSubspace hQ).isGappedGroundSpaceOn
  exact ⟨Q, hQ, by simpa using h1.1⟩

end Torus

end YangMills

end LGT

end
