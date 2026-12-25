/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CompactQEDCutoff
import LGTLean.Examples.CompactQEDSquarePenalty
import LGTLean.States.PEPS.LogHeightCutoff

/-!
# A cutoff for compact QED that does not know the size of the lattice

The ground state of compact QED on the `L × L` square lattice, with a gap, is approximated by that
of the Hamiltonian with the fluxes cut off at a height `M`. If `M` is the same at all links, every
link may violate the cutoff, and the estimates of the error need an `M` that grows with `L`. For the
entropy of a region of size `n` this is not necessary: here the height is

`M_e = ⌈log (n + d(e, c))⌉`,

with `d(e, c)` the distance of the link `e` from a point `c` of the region. It is of order `log n`
near the region. **The truncated Hamiltonian has a gap `Δ/2` and a ground state within `n^{-s}` of
the exact one, for every `L`** (`LGT.CompactQED.exists_isGapped_boxMatrix_logHeight`); the coupling
is arbitrary and the gap `Δ` is a hypothesis.

*Proof.* This is the case of `LGT.PlanarLinks.exists_isGapped_boxMatrix_logHeight`, a theorem on
local interactions on the links of the square lattice, in which the height is the flux `|l_e|` and
the terms are the plaquettes, which shift the flux of their links by one
(`LGT.CompactQED.isLocalInteraction_shiftOperator`). The gap on all states is that of the
Hamiltonian with a penalty for static charges.

This is one of the two parts of the fourth step of the proof of an area law without a cutoff in
`docs/conjectures/area_law_2d.md`. The other is `LGTLean/Net/ProductTerms/PositiveConstraints.lean`.
**It is not an area law**, and no gap is proved here.

## Main definitions

* `LGT.CompactQED.heightEmb` — the configurations with a height for every link.
* `LGT.CompactQED.shiftOperator` — the term of a plaquette as a bounded operator.

## Main results

* `LGT.CompactQED.exists_norm_cut_flux_le` — the flux decays faster than every exponential. It
  asks for a condition on the plaquettes at one link only, and follows from the flux tail of Tong,
  Albert, McClean, Preskill and Su.
* `LGT.CompactQED.isLocalInteraction_shiftOperator` — the plaquettes are a local interaction.
* `LGT.CompactQED.exists_isGapped_boxMatrix_logHeight` — **the cutoff without the size of the
  lattice**.
-/

open LGT.FluxTail LGT.PureFlux LGT.StrongCoupling LGT.PlanarLinks Matrix ManyBody TNLean.PEPS
open scoped lp ComplexConjugate

noncomputable section

namespace LGT

namespace CompactQED

/-- **The flux of a link decays faster than every exponential**, uniformly in the lattice: for every
rate `A` there is `M₀` such that the weight of a ground state on the fluxes `|l_e| > M`, `M ≥ M₀`,
has norm at most `3 e^{-A M}`. `M₀` depends on `g`, on `A` and on the number `n` of plaquettes at
the link. -/
theorem exists_norm_cut_flux_le {g : ℝ} (hg : g ≠ 0) (A : ℝ) {n : ℕ} (hn0 : 0 < n) :
    ∃ M₀ : ℕ, ∀ {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
      {Λ : Lattice V E} {P : Type*} [Fintype P] {plaq : P → Σ x : V, Λ.Path x x}
      {Ω : ℓ²(E → ℤ, ℂ)} {E₀ : ℝ}, (hopData Λ plaq g).IsLowerBound E₀ →
      (∀ l, (hopData Λ plaq g).act Ω l = E₀ * Ω l) → ∀ e : E,
      (∀ p, |(plaq p).2.flow e| ≤ 1) →
      (Finset.univ.filter fun p ↦ (plaq p).2.flow e ≠ 0).card ≤ n → ∀ M : ℕ, M₀ ≤ M →
      ‖cut {l : E → ℤ | (M : ℤ) < |l e|} Ω‖ ≤ 3 * Real.exp (-(A * M)) * ‖Ω‖ := by
  have hg2 : 0 < g ^ 2 := by positivity
  obtain ⟨N, hN⟩ := exists_nat_ge (Real.sinh |A| * (4 * √(2 * n)) / g ^ 2)
  refine ⟨2 * N + 2, fun {V E _ _ _ _ Λ P _ plaq Ω E₀} hE hΩ e hflow hn M hM ↦ ?_⟩
  set Λ₀ := (M + 1) / 2 with hΛ
  have h1 : 2 * Λ₀ ≤ M + 1 := by omega
  have h2 : M ≤ 2 * Λ₀ := by omega
  have h3 : N ≤ Λ₀ := by omega
  have h4 : 0 < Λ₀ := by omega
  have hW : (hopData Λ plaq g).IsWindow (Submodule.span ℂ {Ω}) E₀ 0 := fun ψ hψ ↦ by
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hψ
    refine ⟨0, Submodule.zero_mem _, by simp, fun x ↦ ?_⟩
    have h5 := hΩ x
    have h6 := act_eq (hopData Λ plaq g) (a • Ω) x
    rw [act_eq] at h5
    rw [map_smul] at h6
    refine Eq.trans ?_ (congrArg (· - (E₀ : ℂ) * (a • Ω : ℓ²(E → ℤ, ℂ)) x) h6.symm)
    change (0 : ℂ) = _ * (a * Ω x) + a * hoppingPart _ Ω x - E₀ * (a * Ω x)
    linear_combination -a * h5
  have h5 := tsum_flux_tail_le hg hE hW e hflow hn0 hn h4 (by positivity)
    (Submodule.mem_span_singleton_self Ω)
  rw [← norm_cut_sq] at h5
  have harsinh : |A| ≤ Real.arsinh (g ^ 2 * Λ₀ / (4 * √(2 * n))) := by
    rw [← Real.arsinh_sinh |A|]
    refine Real.arsinh_le_arsinh.2 ?_
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
    rw [le_div_iff₀ (by positivity), ← div_le_iff₀' hg2]
    exact hN.trans (by exact_mod_cast h3)
  have h6 : ‖cut {l : E → ℤ | 2 * (Λ₀ : ℤ) ≤ |l e|} Ω‖ ≤ 3 * Real.exp (-(A * M)) * ‖Ω‖ := by
    refine le_of_sq_le_sq (h5.trans ?_) (by positivity)
    rw [mul_pow, mul_pow, ← Real.exp_natCast_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    refine mul_le_mul (by norm_num) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by norm_num)
    have h7 : (M : ℝ) ≤ 2 * Λ₀ := by exact_mod_cast h2
    have h8 : A * M ≤ |A| * (2 * Λ₀) :=
      mul_le_mul (le_abs_self A) h7 (Nat.cast_nonneg _) (abs_nonneg A)
    have h9 : |A| * (2 * Λ₀) ≤ Real.arsinh (g ^ 2 * Λ₀ / (4 * √(2 * n))) * (2 * Λ₀) := by gcongr
    push_cast
    linarith
  refine (norm_cut_le_of_subset (fun l hl ↦ ?_) Ω).trans h6
  have h7 : (M : ℤ) < |l e| := hl
  change 2 * (Λ₀ : ℤ) ≤ |l e|
  omega

/-- **The configurations with a height for every link**, `|l_e| ≤ M_e`. -/
def heightEmb {E : Type*} (M : E → ℕ) :
    Config (fun e ↦ (Finset.Icc (-(M e : ℤ)) (M e) : Finset ℤ)) ↪ (E → ℤ) :=
  ⟨fun y e ↦ y e, fun _ _ h ↦ funext fun e ↦ Subtype.ext (congrFun h e)⟩

theorem mem_range_heightEmb {E : Type*} {M : E → ℕ} {l : E → ℤ} :
    l ∈ Set.range (heightEmb M) ↔ ∀ e, |l e| ≤ M e := by
  constructor
  · rintro ⟨y, rfl⟩ e
    exact abs_le.2 (Finset.mem_Icc.1 (y e).property)
  · exact fun h ↦ ⟨fun e ↦ ⟨l e, Finset.mem_Icc.2 (abs_le.1 (h e))⟩, rfl⟩

theorem range_heightEmb {E : Type*} (M : E → ℕ) :
    Set.range (heightEmb M) = LocalCutoff.heightBox Int.natAbs M :=
  Set.ext fun l ↦ mem_range_heightEmb.trans (forall_congr' fun e ↦ by
    rw [Int.abs_eq_natAbs]; exact Nat.cast_le)

section LocalInteraction

variable {E : Type*} [DecidableEq E] {σ : Equiv.Perm (E → ℤ)} {w : E → ℤ} {S : Finset E} {z : ℂ}
  {C : ℝ} (hz : ∀ _ : E → ℤ, ‖z‖ ≤ C)

omit [DecidableEq E] in
/-- A shift of the fluxes of the links in `S` is an operator on these links. -/
private theorem hopOp_shift_mem (hσ : ∀ x e, σ x e = x e + w e) (hw : ∀ e ∉ S, w e = 0) :
    hopOp (fun _ ↦ z) hz σ ∈ (configNet E ℤ).region S := by
  classical
  have h1 (x y : E → ℤ) : hopOp (fun _ ↦ z) hz σ (ketL2 y) x = z * if σ x = y then 1 else 0 := by
    rw [hopOp_apply, ketL2_apply]
  refine mem_configNet_region_iff.2 ⟨fun x y ⟨e, he, hxy⟩ ↦ ?_, fun x y x' y' hx hy h h' ↦ ?_⟩
  · rw [h1, ite_eq_right fun h ↦ hxy ?_, mul_zero]
    rw [← h, hσ, hw e he, add_zero]
  · rw [h1, h1]
    congr 1
    refine if_congr ⟨fun h2 ↦ funext fun e ↦ ?_, fun h2 ↦ funext fun e ↦ ?_⟩ rfl rfl
    · by_cases he : e ∈ S
      · rw [hσ, ← hx e he, ← hy e he, ← h2, hσ]
      · rw [hσ, hw e he, add_zero, h' e he]
    · by_cases he : e ∈ S
      · rw [hσ, hx e he, hy e he, ← h2, hσ]
      · rw [hσ, hw e he, add_zero, h e he]

omit [DecidableEq E] in
/-- A shift by at most one raises the height `|l_e|` by at most one. -/
private theorem cut_hopOp_shift (hσ : ∀ x e, σ x e = x e + w e) (e : E) (hw : |w e| ≤ 1) (N : ℕ)
    (ψ : ConfigL2 E ℤ) :
    cut {k : E → ℤ | N < (k e).natAbs}
      (hopOp (fun _ ↦ z) hz σ (cut {k | (k e).natAbs < N} ψ)) = 0 := by
  refine lp.ext (funext fun x ↦ ?_)
  by_cases hx : N < (x e).natAbs
  · have h : σ x ∉ {k : E → ℤ | (k e).natAbs < N} := fun h : (σ x e).natAbs < N ↦ by
      rw [hσ] at h
      have := abs_le.1 hw
      omega
    rw [cut_apply_of_mem (show x ∈ {k : E → ℤ | N < (k e).natAbs} from hx), hopOp_apply,
      cut_apply_of_notMem h, mul_zero]
    rfl
  · exact cut_apply_of_notMem (show x ∉ {k : E → ℤ | N < (k e).natAbs} from hx) _

/-- The term of the plaquette `p` in the Hamiltonian of compact QED, as a bounded operator. -/
def shiftOperator {V P : Type*} (Λ : Lattice V E) [Fintype E] (plaq : P → Σ x : V, Λ.Path x x)
    (g : ℝ) (p : P) : ConfigL2 E ℤ →L[ℂ] ConfigL2 E ℤ :=
  hopOp ((hopData Λ plaq g).coeff p) ((hopData Λ plaq g).norm_coeff_le p)
      ((hopData Λ plaq g).perm p) +
    ContinuousLinearMap.adjoint (hopOp ((hopData Λ plaq g).coeff p)
      ((hopData Λ plaq g).norm_coeff_le p) ((hopData Λ plaq g).perm p))

/-- **The plaquette terms of compact QED are a local interaction**, with the flux as the height. -/
theorem isLocalInteraction_shiftOperator {V P : Type*} [Fintype E] [Fintype P]
    (Λ : Lattice V E) (plaq : P → Σ x : V, Λ.Path x x) (g : ℝ) {n : ℕ}
    (hflow : ∀ p e, |(plaq p).2.flow e| ≤ 1)
    (hn : ∀ e, (Finset.univ.filter fun p ↦ e ∈ (plaq p).2.links).card ≤ n) :
    LocalCutoff.IsLocalInteraction (shiftOperator Λ plaq g) (fun p ↦ (plaq p).2.links)
      Int.natAbs (g ^ 2)⁻¹ n := by
  have h1 (p) (x : E → ℤ) (e) : (hopData Λ plaq g).perm p x e = x e + (plaq p).2.flow e := rfl
  have h2 (p) (x : E → ℤ) (e) :
      ((hopData Λ plaq g).perm p).symm x e = x e + -(plaq p).2.flow e := rfl
  have h0 (p) (e) (he : e ∉ (plaq p).2.links) : (plaq p).2.flow e = 0 :=
    (plaq p).2.flow_eq_zero_of_notMem_links he
  refine ⟨fun p ↦ add_mem ?_ ?_, fun p ↦ ?_, fun p ↦ ?_, hn, fun p e N ψ ↦ ?_⟩
  · exact hopOp_shift_mem _ (h1 p) (h0 p)
  · rw [adjoint_hopOp]
    exact hopOp_shift_mem (z := conj ((-((g ^ 2)⁻¹ / 2) : ℝ) : ℂ)) _ (h2 p)
      fun e he ↦ by rw [h0 p e he, neg_zero]
  · exact IsSelfAdjoint.add_star_self _
  · refine (norm_add_le _ _).trans ?_
    rw [LinearIsometryEquiv.norm_map]
    have h3 := norm_hopOp_le ((hopData Λ plaq g).coeff p) ((hopData Λ plaq g).norm_coeff_le p)
      ((hopData Λ plaq g).perm p)
    have h4 : |(hopData Λ plaq g).bound p| = (g ^ 2)⁻¹ / 2 :=
      abs_of_nonneg (show 0 ≤ (g ^ 2)⁻¹ / 2 by positivity)
    rw [h4] at h3
    linarith
  · rw [shiftOperator, _root_.add_apply, map_add, adjoint_hopOp]
    have h3 := cut_hopOp_shift ((hopData Λ plaq g).norm_coeff_le p) (h1 p) e (hflow p e) N ψ
    have h4 := cut_hopOp_shift (z := conj ((-((g ^ 2)⁻¹ / 2) : ℝ) : ℂ)) (C := (g ^ 2)⁻¹ / 2)
      (fun x ↦ (RCLike.norm_conj _).trans_le ((hopData Λ plaq g).norm_coeff_le p x)) (h2 p) e
      (by rw [abs_neg]; exact hflow p e) N ψ
    exact (congrArg₂ (· + ·) h3 h4).trans (add_zero _)

end LocalInteraction

/-- **A cutoff of the order of `log n` near a region of size `n`, without the size of the lattice.**
For every coupling `g ≠ 0` and every `Δ > 0` there is a penalty `λ ≥ 0`, `k` for static charges, and
for every power `s` a number `n₀`, with the following property. Let `Ω` be a normalized ground state
of the untruncated Kogut–Susskind Hamiltonian on the links of the `L × L` square lattice, for any
`L`, among the states without static charges, with a gap `Δ` among these states. Let `c` be a point
and `n ≥ n₀`, and cut the flux of every link `e` at `|l_e| ≤ ⌈log (n + d(e, c))⌉`. Then the
truncated Hamiltonian with the penalty has a unique ground state `Φ` on the configurations that
remain, with a gap of at least `Δ/2`, and `‖Ω - Φ‖ ≤ n^{-s}` for a suitable phase of `Φ`.

Neither the heights near `c` nor `n₀` depend on `L`. -/
theorem exists_isGapped_boxMatrix_logHeight {g : ℝ} (hg : g ≠ 0) {Δ : ℝ} (hΔ : 0 < Δ) :
    ∃ (lam : ℝ) (k : ℕ), 0 ≤ lam ∧ ∀ s : ℕ, ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      ∀ (L : ℕ) (Ω : ℓ²(Link L → ℤ, ℂ)) (E₀ : ℝ),
        (hopData (squareLinks L) (plaquettes L) g).IsGappedGroundStateOn
          (fluxSector (squareLinks L) 0) Ω E₀ Δ →
        ∀ c : ℤ × ℤ, ∃ (E : ℝ) (Φ : EuclideanSpace ℂ (Config fun e : Link L ↦
          (Finset.Icc (-(logHeight n c e : ℤ)) (logHeight n c e) : Finset ℤ))), ‖Φ‖ = 1 ∧
          IsGapped (boxMatrix (heightEmb (logHeight n c))
            (penalized (squareLinks L) (plaquettes L) g lam k).diag
            (hoppingPart (penalized (squareLinks L) (plaquettes L) g lam k))) E (Δ / 2) ∧
          groundSpace (boxMatrix (heightEmb (logHeight n c))
            (penalized (squareLinks L) (plaquettes L) g lam k).diag
            (hoppingPart (penalized (squareLinks L) (plaquettes L) g lam k))) E =
              Submodule.span ℂ {Φ} ∧
          ‖Ω - boxIncl (heightEmb (logHeight n c)) Φ‖ ≤ ((n : ℝ) ^ s)⁻¹ := by
  obtain ⟨lam, k, hlam, hpen⟩ := exists_isGappedGroundState_penalized hg hΔ
  have hg2 : 0 < g ^ 2 := by positivity
  have hΛ : Filter.Tendsto (fun N : ℕ ↦ g ^ 2 / 2 * (N : ℝ) ^ 2) .atTop .atTop :=
    ((Filter.tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop).const_mul_atTop
      (by positivity)
  refine ⟨lam, k, hlam, fun s ↦ ?_⟩
  obtain ⟨n₀, hn₀⟩ := PlanarLinks.exists_isGapped_boxMatrix_logHeight hΛ 0
    (inv_nonneg.2 hg2.le) 2 hΔ s
  refine ⟨n₀, fun n hn L Ω E₀ hsec c ↦ ?_⟩
  have hE := isLowerBound_of_isGappedGroundStateOn hg hΔ hsec
  have hΩ := (hpen L Ω E₀ hsec).isGappedGroundState
  have hd (l : Link L → ℤ) : ∑ e, g ^ 2 / 2 * (l e : ℝ) ^ 2 =
      (hopData (squareLinks L) (plaquettes L) g).diag l := (Finset.mul_sum _ _ _).symm
  have hT := isLocalInteraction_shiftOperator (squareLinks L) (plaquettes L) g
    (fun p e ↦ abs_flow_plaquette_le p e) fun e ↦ card_filter_mem_links_plaquette_le e
  have h1 := hn₀ n hn (T := shiftOperator (squareLinks L) (plaquettes L) g) (f := Int.natAbs)
    (o := (0 : ℤ)) (R := 0) (u := fun _ l ↦ g ^ 2 / 2 * (l : ℝ) ^ 2)
    (d := (penalized (squareLinks L) (plaquettes L) g lam k).diag) (Ω := Ω) (E₀ := E₀) c hT
    (fun _ l ↦ le_of_eq (by rw [Nat.cast_natAbs, Int.cast_abs, sq_abs])) (fun _ ↦ by simp)
    (fun y hy ↦ ?_)
    (fun l ↦ ?_) (.zero _) (fun ψ ↦ by simp) (by rw [add_zero]; exact hΩ)
    (heightEmb (logHeight n c)) (range_heightEmb _)
  · rw [add_zero] at h1
    exact h1
  · have h2 := hE (Finsupp.ofSupportFinite y hy)
    rw [Finsupp.ofSupportFinite_coe, tsum_norm_sq, FluxTail.form_eq] at h2
    simp only [LocalCutoff.energyForm, hd]
    exact h2
  · rw [hd]
    exact (act_eq (hopData (squareLinks L) (plaquettes L) g) Ω l).symm.trans (hsec.eigen l)

end CompactQED

end LGT

