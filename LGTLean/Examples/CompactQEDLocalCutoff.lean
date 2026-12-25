/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CompactQEDSubvolumeLaw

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

*Proof.* The error of a cutoff is a sum over the terms that cross the boundary of the box
(`LGT.FluxTail.exists_isGapped_boxMatrix_of_crossing`): a plaquette contributes the weight of `Ω` on
the fluxes `|l_e| > M_e` of its own links. This weight decays faster than every exponential in
`M_e`, uniformly in `L` (`LGT.CompactQED.exists_norm_cut_flux_le`, from the flux tail of Tong,
Albert, McClean, Preskill and Su), so faster than every power of `n + d(e, c)`, and the sum over the
links of the plane converges.

This is one of the two parts of the fourth step of the proof of an area law without a cutoff in
`docs/conjectures/area_law_2d.md`. The other is `LGTLean/Net/ProductTerms/PositiveConstraints.lean`.
**It is not an area law**, and no gap is proved here.

## Main definitions

* `LGT.CompactQED.heightEmb` — the configurations with a height for every link.
* `LGT.CompactQED.logHeight` — the height `⌈log (n + d(e, c))⌉`.

## Main results

* `LGT.CompactQED.exists_norm_cut_flux_le` — the flux decays faster than every exponential.
* `LGT.CompactQED.exists_isGapped_boxMatrix_logHeight` — **the cutoff without the size of the
  lattice**.
-/

open LGT.FluxTail LGT.PureFlux LGT.StrongCoupling LGT.PlanarLinks Matrix ManyBody TNLean.PEPS
open scoped lp

noncomputable section

namespace LGT

namespace CompactQED

/-- A plaquette passes a link at most once. -/
theorem abs_flow_plaquette_le {L : ℕ} (p : Corner L) (e : Link L) :
    |(plaquette p).flow e| ≤ 1 := by
  have h1 : (p.val, (0 : Fin 2)) ≠ (p.right, 1) := by simp
  have h2 : (p.val, (0 : Fin 2)) ≠ (p.up, 0) := by simp [Corner.up, Prod.ext_iff, Fin.ext_iff]
  have h3 : (p.val, (0 : Fin 2)) ≠ (p.val, 1) := by simp
  have h4 : (p.right, (1 : Fin 2)) ≠ (p.up, 0) := by simp
  have h5 : (p.right, (1 : Fin 2)) ≠ (p.val, 1) := by simp [Corner.right, Prod.ext_iff, Fin.ext_iff]
  have h6 : (p.up, (0 : Fin 2)) ≠ (p.val, 1) := by simp
  simp only [plaquette, Lattice.Path.flow, Lattice.Path.flow_cast, Pi.add_apply,
    Pi.zero_apply, Pi.single_apply, Pi.neg_apply]
  by_cases a : e = (p.val, 0)
  · subst a; simp [h1, h2, h3]
  by_cases b : e = (p.right, 1)
  · subst b; simp [h1.symm, h4, h5]
  by_cases c : e = (p.up, 0)
  · subst c; simp [h2.symm, h4.symm, h6]
  by_cases d : e = (p.val, 1)
  · subst d; simp [h3.symm, h5.symm, h6.symm]
  · simp [a, b, c, d]

/-- `∑_i (n + |i - c|)^{-(s + 2)} ≤ 4 n^{-s}` over the points of a line, whatever its length. -/
theorem sum_inv_pow_abs_sub_le {L n : ℕ} (hn : 1 ≤ n) (c : ℤ) (s : ℕ) :
    ∑ i : Fin L, (((n : ℝ) + |((i : ℕ) : ℝ) - c|) ^ (s + 2))⁻¹ ≤ 4 * ((n : ℝ) ^ s)⁻¹ := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 (i : Fin L) : (((n : ℝ) + |((i : ℕ) : ℝ) - c|) ^ (s + 2))⁻¹ ≤
      ((n : ℝ) ^ s)⁻¹ * ((1 + |((i : ℕ) : ℝ) - c|) ^ 2)⁻¹ := by
    rw [← mul_inv, pow_add]
    have := abs_nonneg (((i : ℕ) : ℝ) - c)
    gcongr
    linarith
  refine (Finset.sum_le_sum fun i _ ↦ h1 i).trans ?_
  rw [← Finset.mul_sum, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  -- the two halves of the line
  have hT (N : ℕ) : ∑ j ∈ Finset.range (N + 1), ((1 + (j : ℝ)) ^ 2)⁻¹ ≤ 2 - 1 / ((N : ℝ) + 1) := by
    induction N with
    | zero => norm_num
    | succ N ih =>
      rw [Finset.sum_range_succ]
      have h2 : ((1 + ((N + 1 : ℕ) : ℝ)) ^ 2)⁻¹ ≤
          1 / ((N : ℝ) + 1) - 1 / (((N + 1 : ℕ) : ℝ) + 1) := by
        push_cast
        rw [div_sub_div _ _ (by positivity) (by positivity), inv_eq_one_div,
          div_le_div_iff₀ (by positivity) (by positivity)]
        have : (0 : ℝ) ≤ N := N.cast_nonneg
        nlinarith
      linarith
  have hhalf (P : Fin L → Prop) [DecidablePred P] (hP : ∀ i j, P i → P j →
      ((i : ℕ) - c : ℤ).natAbs = ((j : ℕ) - c : ℤ).natAbs → i = j) :
      ∑ i with P i, ((1 + |((i : ℕ) : ℝ) - c|) ^ 2)⁻¹ ≤ 2 := by
    set N := (Finset.univ.filter P).sup (fun i ↦ ((i : ℕ) - c : ℤ).natAbs)
    have h2 : ∀ i : Fin L, |((i : ℕ) : ℝ) - c| = ((((i : ℕ) - c : ℤ).natAbs : ℕ) : ℝ) := fun i ↦ by
      rw [Nat.cast_natAbs]; push_cast; rfl
    simp only [h2]
    rw [← Finset.sum_image (s := Finset.univ.filter P) (g := fun i ↦ ((i : ℕ) - c : ℤ).natAbs)
      (f := fun j : ℕ ↦ ((1 + (j : ℝ)) ^ 2)⁻¹) fun i hi j hj h ↦
        hP i j (Finset.mem_filter.1 hi).2 (Finset.mem_filter.1 hj).2 h]
    refine (Finset.sum_le_sum_of_subset_of_nonneg (t := Finset.range (N + 1)) (fun j hj ↦ ?_)
      fun _ _ _ ↦ by positivity).trans ((hT N).trans (by
        have : (0 : ℝ) ≤ 1 / ((N : ℝ) + 1) := by positivity
        linarith))
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hj
    exact Finset.mem_range.2 (Nat.lt_succ_of_le
      (Finset.le_sup (f := fun i : Fin L ↦ ((i : ℕ) - c : ℤ).natAbs) hi))
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ fun i : Fin L ↦ c ≤ (i : ℕ)]
  have h3 := hhalf (fun i ↦ c ≤ (i : ℕ)) fun i j hi hj h ↦ Fin.ext (by omega)
  have h4 := hhalf (fun i ↦ ¬c ≤ (i : ℕ)) fun i j hi hj h ↦ Fin.ext (by omega)
  linarith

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

/-- **A cutoff that grows with the logarithm of the distance**: `⌈log (n + d(e, c))⌉`, with
`d(e, c)` the larger of the two coordinate distances of the link `e` from the point `c`. -/
def logHeight {L : ℕ} (n : ℕ) (c : ℤ × ℤ) (e : Link L) : ℕ :=
  ⌈Real.log (n + max |((e.1.1 : ℕ) : ℝ) - c.1| |((e.1.2 : ℕ) : ℝ) - c.2|)⌉₊

/-- The weights `e^{-2 (s + 2) M_e}` of the links add up to at most `32 / n^{2 s}`, for every `L`.
-/ theorem sum_exp_logHeight_le {L n : ℕ} (hn : 1 ≤ n) (c : ℤ × ℤ) (s : ℕ) :
    ∑ e : Link L, Real.exp (-(((2 * (s + 2) : ℕ) : ℝ) * logHeight n c e)) ≤
      32 * ((n : ℝ) ^ (2 * s))⁻¹ := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 (e : Link L) : Real.exp (-(((2 * (s + 2) : ℕ) : ℝ) * logHeight n c e)) ≤
      (((n : ℝ) + |((e.1.1 : ℕ) : ℝ) - c.1|) ^ (s + 2))⁻¹ *
        (((n : ℝ) + |((e.1.2 : ℕ) : ℝ) - c.2|) ^ (s + 2))⁻¹ := by
    set a := |((e.1.1 : ℕ) : ℝ) - c.1|
    set b := |((e.1.2 : ℕ) : ℝ) - c.2|
    have ha : 0 ≤ a := abs_nonneg _
    have hb : 0 ≤ b := abs_nonneg _
    have hm : 0 < (n : ℝ) + max a b := by have := le_max_left a b; linarith
    have h2 : Real.log (n + max a b) ≤ logHeight n c e := Nat.le_ceil _
    calc _ ≤ Real.exp (-(((2 * (s + 2) : ℕ) : ℝ) * Real.log (n + max a b))) := by gcongr
      _ = (((n : ℝ) + max a b) ^ (2 * (s + 2)))⁻¹ := by
        rw [Real.exp_neg, Real.exp_natCast_mul, Real.exp_log hm]
      _ ≤ _ := by
        rw [← mul_inv, ← mul_pow, pow_mul]
        have h3 : (n + a) * (n + b) ≤ ((n : ℝ) + max a b) ^ 2 := by
          rw [sq]
          gcongr
          exacts [le_max_left a b, le_max_right a b]
        gcongr
  refine (Finset.sum_le_sum fun e _ ↦ h1 e).trans ?_
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← Finset.mul_sum, Fintype.sum_prod_type]
  simp only [← Finset.mul_sum]
  rw [← Finset.sum_mul]
  have h2 := sum_inv_pow_abs_sub_le (L := L) hn c.1 s
  have h3 := sum_inv_pow_abs_sub_le (L := L) hn c.2 s
  have h4 := mul_le_mul h2 h3 (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
  have h5 : 4 * ((n : ℝ) ^ s)⁻¹ * (4 * ((n : ℝ) ^ s)⁻¹) = 16 * ((n : ℝ) ^ (2 * s))⁻¹ := by
    rw [two_mul, pow_add, mul_inv]; ring
  push_cast
  linarith

/-- **A cutoff of the order of `log n` near a region of size `n`, without the size of the lattice.**
For every coupling `g ≠ 0`, every `Δ > 0` and every power `s` there are a penalty `λ ≥ 0`, `k` for
static charges and a number `n₀` with the following property. Let `Ω` be a normalized ground state
of the untruncated Kogut–Susskind Hamiltonian on the links of the `L × L` square lattice, for any
`L`, among the states without static charges, with a gap `Δ` among these states. Let `c` be a point
and `n ≥ n₀`, and cut the flux of every link `e` at `|l_e| ≤ ⌈log (n + d(e, c))⌉`. Then the
truncated Hamiltonian with the penalty has a unique ground state `Φ` on the configurations that
remain, with a gap of at least `Δ/2`, and `‖Ω - Φ‖ ≤ n^{-s}` for a suitable phase of `Φ`.

Neither the heights near `c` nor `n₀` depend on `L`. -/
theorem exists_isGapped_boxMatrix_logHeight {g : ℝ} (hg : g ≠ 0) {Δ : ℝ} (hΔ : 0 < Δ) (s : ℕ) :
    ∃ (lam : ℝ) (k n₀ : ℕ), 0 ≤ lam ∧ ∀ n : ℕ, n₀ ≤ n →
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
  obtain ⟨M₀, hM₀⟩ := exists_norm_cut_flux_le hg ((2 * (s + 1 + 2) : ℕ) : ℝ) two_pos
  obtain ⟨n₁, hn₁⟩ := exists_nat_ge (max (Real.exp M₀) (96 * (2 + 8 / (g ^ 2 * Δ))))
  refine ⟨lam, k, max n₁ 1, hlam, fun n hn L Ω E₀ hsec c ↦ ?_⟩
  have hE := isLowerBound_of_isGappedGroundStateOn hg hΔ hsec
  have hact := hsec.eigen
  have hΩ := hpen L Ω E₀ hsec
  have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hnn : (n₁ : ℝ) ≤ n := by exact_mod_cast (le_max_left _ _).trans hn
  have hexp : Real.exp M₀ ≤ n := (le_max_left _ _).trans (hn₁.trans hnn)
  have hbig : 96 * (2 + 8 / (g ^ 2 * Δ)) ≤ n := (le_max_right _ _).trans (hn₁.trans hnn)
  set M : Link L → ℕ := logHeight n c with hM
  set 𝓗 := penalized (squareLinks L) (plaquettes L) g lam k with h𝓗
  set t : Link L → ℝ := fun e ↦ ‖cut {l : Link L → ℤ | (M e : ℤ) < |l e|} Ω‖ with ht
  have ht0 : ∀ e, 0 ≤ t e := fun e ↦ norm_nonneg _
  -- the tails of the links
  have hMge (e : Link L) : M₀ ≤ M e := by
    have h1 : (M₀ : ℝ) ≤
        Real.log (n + max |((e.1.1 : ℕ) : ℝ) - c.1| |((e.1.2 : ℕ) : ℝ) - c.2|) := by
      have h2 := (abs_nonneg (((e.1.1 : ℕ) : ℝ) - c.1)).trans (le_max_left _
        |((e.1.2 : ℕ) : ℝ) - c.2|)
      rw [Real.le_log_iff_exp_le (by linarith)]
      linarith
    exact (Nat.cast_le (α := ℝ)).1 (h1.trans (Nat.le_ceil _))
  have hmem (p : Corner L) (e : Link L) (h : (plaquette p).flow e ≠ 0) :
      e ∈ (plaquette p).links := by
    by_contra h1
    exact h ((plaquette p).flow_eq_zero_of_notMem_links h1)
  have htail (e : Link L) :
      t e ≤ 3 * Real.exp (-(((2 * (s + 1 + 2) : ℕ) : ℝ) * M e)) := by
    have h1 := hM₀ hE hact e (fun p ↦ abs_flow_plaquette_le p e)
      ((Finset.card_le_card (Finset.monotone_filter_right _ fun p _ ↦ hmem p e)).trans
        (card_filter_mem_links_plaquette_le e)) (M e) (hMge e)
    rwa [hΩ.norm_eq_one, mul_one] at h1
  set τ := ∑ e, t e with hτ
  have hτ0 : 0 ≤ τ := Finset.sum_nonneg fun e _ ↦ ht0 e
  have hτle : τ ≤ 96 * ((n : ℝ) ^ (2 * (s + 1)))⁻¹ := by
    refine (Finset.sum_le_sum fun e _ ↦ htail e).trans ?_
    rw [← Finset.mul_sum]
    have := sum_exp_logHeight_le (L := L) hn1 c (s + 1)
    linarith
  have hτ' : τ * (2 + 8 / (g ^ 2 * Δ)) ≤ ((n : ℝ) ^ s)⁻¹ := by
    have h1 : 0 < 2 + 8 / (g ^ 2 * Δ) := by positivity
    calc _ ≤ 96 * ((n : ℝ) ^ (2 * (s + 1)))⁻¹ * (2 + 8 / (g ^ 2 * Δ)) := by gcongr
      _ = 96 * (2 + 8 / (g ^ 2 * Δ)) * ((n : ℝ) ^ (2 * (s + 1)))⁻¹ := by ring
      _ ≤ n * ((n : ℝ) ^ (2 * (s + 1)))⁻¹ := by gcongr
      _ ≤ _ := by
        rw [← div_eq_mul_inv, div_le_iff₀ (by positivity), inv_mul_eq_div,
          le_div_iff₀ (by positivity), ← pow_succ']
        exact pow_le_pow_right₀ hn1' (by omega)
  have hle1 : ((n : ℝ) ^ s)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hn1')
  have hτ8 : τ * (8 / (g ^ 2 * Δ)) ≤ 1 := by nlinarith
  have hτ2 : τ ≤ 1 / 2 := by
    have : 0 ≤ τ * (8 / (g ^ 2 * Δ)) := by positivity
    linarith
  -- the weight outside the box
  have hη : ‖cut (Set.range (heightEmb M))ᶜ Ω‖ ≤ τ :=
    norm_cut_le_sum Finset.univ (fun l hl ↦ by
      rw [Set.mem_compl_iff, mem_range_heightEmb] at hl
      push Not at hl
      exact hl.imp fun e he ↦ ⟨Finset.mem_univ e, he⟩) Ω
  -- the terms across the boundary of the box
  set S : Corner L → Set (Link L → ℤ) := fun p ↦ {l | ∃ e ∈ (plaquette p).links, (M e : ℤ) < |l e|}
  have hS (p : Corner L) (x y : Link L → ℤ) (hx : x ∈ Set.range (heightEmb M))
      (hy : y ∉ Set.range (heightEmb M)) (hxy : ∀ e, (plaquette p).flow e = 0 → y e = x e) :
      y ∈ S p := by
    rw [mem_range_heightEmb] at hx hy
    push Not at hy
    obtain ⟨e, he⟩ := hy
    refine ⟨e, hmem p e fun h ↦ ?_, he⟩
    rw [hxy e h] at he
    exact absurd (hx e) (not_le.2 he)
  have hρ : ‖cut (Set.range (heightEmb M)) (hoppingPart 𝓗
      (cut (Set.range (heightEmb M))ᶜ Ω))‖ ≤ 2 / g ^ 2 * τ := by
    refine (norm_cut_hoppingPart_cut_compl_le 𝓗 (S := S)
      (fun p x hx hy ↦ hS p x _ hx hy fun e he ↦ ?_)
      (fun p x hx hy ↦ hS p x _ hx hy fun e he ↦ ?_) Ω).trans ?_
    · change x e + (plaquette p).flow e = x e
      rw [he, add_zero]
    · change x e + -(plaquette p).flow e = x e
      rw [he, neg_zero, add_zero]
    · have h1 (p : Corner L) : |𝓗.bound p| * ‖cut (S p) Ω‖ ≤
          (g ^ 2)⁻¹ / 2 * ∑ e ∈ (plaquette p).links, t e := by
        have h2 : |𝓗.bound p| = (g ^ 2)⁻¹ / 2 :=
          abs_of_nonneg (show 0 ≤ (g ^ 2)⁻¹ / 2 by positivity)
        rw [h2]
        exact mul_le_mul_of_nonneg_left (norm_cut_le_sum _ (fun l hl ↦ hl) Ω) (by positivity)
      have h3 : ∑ p : Corner L, ∑ e ∈ (plaquette p).links, t e ≤ 2 * τ := by
        have h4 : ∑ p : Corner L, ∑ e ∈ (plaquette p).links, t e =
            ∑ e, ((Finset.univ.filter fun p ↦ e ∈ (plaquette p).links).card : ℝ) * t e := by
          rw [Finset.sum_comm' (t' := Finset.univ)
            (s' := fun e ↦ Finset.univ.filter fun p ↦ e ∈ (plaquette p).links) (by simp)]
          exact Finset.sum_congr rfl fun e _ ↦ by rw [Finset.sum_const, nsmul_eq_mul]
        rw [h4, hτ, Finset.mul_sum]
        refine Finset.sum_le_sum fun e _ ↦ mul_le_mul_of_nonneg_right ?_ (ht0 e)
        exact_mod_cast card_filter_mem_links_plaquette_le e
      calc _ ≤ 2 * ∑ p : Corner L, (g ^ 2)⁻¹ / 2 * ∑ e ∈ (plaquette p).links, t e := 
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ ↦ h1 p) zero_le_two
        _ = (g ^ 2)⁻¹ * ∑ p : Corner L, ∑ e ∈ (plaquette p).links, t e := by
            rw [← Finset.mul_sum]; ring
        _ ≤ (g ^ 2)⁻¹ * (2 * τ) := by gcongr
        _ = _ := by ring
  have h8 : 4 * (2 / g ^ 2 * τ) / Δ = τ * (8 / (g ^ 2 * Δ)) := by field_simp; ring
  obtain ⟨E, Φ, -, hΦ, hgap, hspan, hdist⟩ := exists_isGapped_boxMatrix_of_crossing
    (isSelfAdjoint_hoppingPart 𝓗) hΔ hΩ.isGappedGroundState hη hτ2 hρ (by
      rw [← div_le_one hΔ, h8]; exact hτ8)
  refine ⟨E, Φ, hΦ, hgap, hspan, hdist.trans (le_trans (le_of_eq ?_) hτ')⟩
  rw [h8]
  ring

end CompactQED

end LGT
