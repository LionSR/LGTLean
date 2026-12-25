/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CompactQEDUniqueLimit

/-!
# Compact QED on `ℤ^d` at strong coupling: the limit of infinite volume

Let `d ≥ 2` and `g⁴ > 48 e (d - 1)`. For compact QED on `ℤ^d`, with no truncation of the fluxes:

* The ground states of all finite sets `F` of plaquettes converge on the local observables, along
  the directed set of the sets `F`: there is one and only one limit of infinite volume `ω`
  (`LGT.CompactQED.existsUnique_isInfiniteVolumeLimit_hypercubic`).
* `ω` is invariant under the translations of `ℤ^d`
  (`LGT.CompactQED.IsInfiniteVolumeLimit.translate`). It is a ground state for the dynamics in
  infinite volume with the gap `g²/2 - 4 e (d - 1)/g²`, obeys Gauss' law without static charges
  (`LGT.CompactQED.IsInfiniteVolumeLimit.isGroundState_hypercubic`), and its correlations decay
  exponentially (`LGT.CompactQED.IsInfiniteVolumeLimit.norm_mul_sub_le_hypercubic`).
* **The finite-size effects are exponentially small.** Let `F` contain all plaquettes with a base
  point in the box `|x_κ| ≤ L`, and let `A` be a bounded operator on finitely many links with base
  points in the box `|x_κ| ≤ R`. In the ground state `ψ` of `F`

  `|ω(A) - ⟨ψ, A ψ⟩| ≤ C ‖A‖ e^{μ R} e^{-μ L/2}`

  with the rate `μ > 0` of `LGT.CompactQED.decayRate` and a number `C` that depends on `d` and `g`
  only (`LGT.CompactQED.exists_norm_sub_vectorState_le_hypercubic`). The shape of `F` does not
  enter.

The energy per site of `ω` is the ground state energy density of the finite cubes
(`LGTLean/Examples/CompactQEDEnergyPerSite.lean`). The limits of the method, and what is known for
the Euclidean theory, are described in `LGTLean/Examples/CompactQEDUniqueLimit.lean`.

## Main definitions

* `LGT.CompactQED.coordNorm` — the largest coordinate of a vertex.
* `LGT.CompactQED.translate` — **the translations of the local observables**.

## Main results

* `LGT.CompactQED.existsUnique_isInfiniteVolumeLimit_hypercubic` — **the limit of infinite volume**.
* `LGT.CompactQED.IsInfiniteVolumeLimit.translate` — **translation invariance**.
* `LGT.CompactQED.exists_norm_sub_vectorState_le_hypercubic` — **the finite-size effects**.
-/

open Filter Finset ManyBody Topology
open scoped lp

noncomputable section

namespace LGT

namespace CompactQED

open FluxTail ManyBody.LocalNet UniformTrotter

variable {d : ℕ} {g : ℝ}

/-! ### Sums over the lattice -/

/-- The largest coordinate `max_κ |x_κ|` of a vertex of `ℤ^d`. -/
def coordNorm (x : Fin d → ZMod 0) : ℕ :=
  univ.sup fun κ ↦ (x κ).val

theorem val_le_coordNorm (x : Fin d → ZMod 0) (κ : Fin d) : (x κ).val ≤ coordNorm x :=
  le_sup (f := fun κ ↦ (x κ).val) (mem_univ κ)

private theorem summable_prod_int {f : ℤ → ℝ} (hf0 : ∀ z, 0 ≤ f z) (hf : Summable f) :
    ∀ d, Summable fun x : Fin d → ℤ ↦ ∏ κ, f (x κ)
  | 0 => Summable.of_finite
  | d + 1 => by
    rw [← (Fin.consEquiv fun _ : Fin (d + 1) ↦ ℤ).summable_iff]
    refine (hf.mul_of_nonneg (summable_prod_int hf0 hf d) hf0
      fun x ↦ prod_nonneg fun κ _ ↦ hf0 _).congr fun x ↦ ?_
    simp [Fin.consEquiv, Fin.prod_univ_succ]

private theorem summable_exp_natAbs {c : ℝ} (hc : 0 < c) :
    Summable fun z : ℤ ↦ Real.exp (-(c * z.natAbs)) := by
  have h1 : Summable fun n : ℕ ↦ Real.exp (-(c * n)) := by
    refine (Real.summable_exp_nat_mul_iff.2 (neg_neg_of_pos hc)).congr fun n ↦ ?_
    congr 1
    ring
  exact Summable.of_nat_of_neg (by simpa using h1) (by simpa using h1)

/-- `Σ_x e^{-c max_κ |x_κ|} < ∞` over the vertices of `ℤ^d`. -/
theorem summable_exp_coordNorm {c : ℝ} (hc : 0 < c) :
    Summable fun x : Fin d → ZMod 0 ↦ Real.exp (-(c * coordNorm x)) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact Summable.of_finite
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h1 : Summable fun x : Fin d → ZMod 0 ↦ ∏ κ, Real.exp (-(c / d * (x κ).val)) :=
    summable_prod_int (fun _ ↦ (Real.exp_nonneg _)) (summable_exp_natAbs (div_pos hc hd')) d
  refine h1.of_nonneg_of_le (fun _ ↦ Real.exp_nonneg _) fun x ↦ ?_
  rw [← Real.exp_sum, sum_neg_distrib]
  refine Real.exp_le_exp.2 (neg_le_neg ?_)
  calc ∑ κ, c / d * ((x κ).val : ℝ) ≤ ∑ _κ : Fin d, c / d * (coordNorm x : ℝ) :=
        sum_le_sum fun κ _ ↦ mul_le_mul_of_nonneg_left
          (by exact_mod_cast val_le_coordNorm x κ) (by positivity)
    _ = c * coordNorm x := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp

/-- A plaquette contains the link from its base point in its first direction. -/
theorem mem_support_hypercubicSquare
    (p : (Fin d → ZMod 0) × {μν : Fin d × Fin d // μν.1 < μν.2}) :
    (p.1, p.2.1.1) ∈ (hypercubicSquare p).2.finsuppFlow.support := by
  obtain ⟨x, ⟨⟨μ, ν⟩, hμν⟩⟩ := p
  rw [Finsupp.mem_support_iff, Lattice.Path.coe_finsuppFlow]
  change (hypercubicPlaquette x μ ν).flow (x, μ) ≠ 0
  have h1 : (Pi.single ν 1 : Fin d → ZMod 0) ≠ 0 := by simp
  rw [flow_hypercubicPlaquette]
  simp [hμν.ne, h1]

/-- A plaquette with the base point `x` is not reached from the links in the box `|y_κ| ≤ R` in
fewer than `max_κ |x_κ| - R - 1` steps. -/
theorem notMem_ball_hypercubicSquare {Y : Finset ((Fin d → ZMod 0) × Fin d)} {R : ℕ}
    (hY : ∀ y ∈ Y, coordNorm y.1 ≤ R)
    (p : (Fin d → ZMod 0) × {μν : Fin d × Fin d // μν.1 < μν.2}) :
    p ∉ ball (fun p ↦ (hypercubicSquare p).2.finsuppFlow.support) Y (coordNorm p.1 - R - 1) := by
  intro hp
  obtain ⟨y, hy, hle⟩ := exists_le_of_mem_ball linkDist_triangle (c := 1)
    (fun p _ hv _ hw ↦ linkDist_le_one p hv hw) hp (mem_support_hypercubicSquare p)
  have h1 : coordNorm p.1 ≤ linkDist (p.1, p.2.1.1) y + coordNorm y.1 :=
    Finset.sup_le fun κ _ ↦ by
      have h2 := linkDist_le_iff.1 (le_refl (linkDist (p.1, p.2.1.1) y)) κ
      have h3 := val_le_coordNorm y.1 κ
      refine le_trans ?_ (add_le_add h2 h3)
      conv_lhs => rw [← sub_add_cancel (p.1 κ) (y.1 κ)]
      exact Int.natAbs_add_le _ _
  have h2 := hY y hy
  have h3 : 0 < coordNorm p.1 - R - 1 := by
    obtain ⟨r, hr, -⟩ := mem_ball.1 hp
    omega
  omega

private theorem summable_exp_plaq {c : ℝ} (hc : 0 < c) :
    Summable fun p : (Fin d → ZMod 0) × {μν : Fin d × Fin d // μν.1 < μν.2} ↦
      Real.exp (-(c * coordNorm p.1)) :=
  ((summable_exp_coordNorm hc).mul_of_nonneg
    (Summable.of_finite (f := fun _ : {μν : Fin d × Fin d // μν.1 < μν.2} ↦ (1 : ℝ)))
      (fun _ ↦ Real.exp_nonneg _) fun _ ↦ zero_le_one).congr fun _ ↦ mul_one _

private theorem exp_steps_le {c : ℝ} (hc : 0 ≤ c) (R m : ℕ) :
    Real.exp (-(((m - R - 1 : ℕ) : ℝ) * c)) ≤
      Real.exp (c * R + c) * Real.exp (-(c * m)) := by
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h1 : (m : ℝ) ≤ ((m - R - 1 : ℕ) : ℝ) + R + 1 := by
    exact_mod_cast (by omega : m ≤ m - R - 1 + R + 1)
  nlinarith

private theorem summable_exp_steps {c : ℝ} (hc : 0 < c) (R : ℕ) :
    Summable fun p : (Fin d → ZMod 0) × {μν : Fin d × Fin d // μν.1 < μν.2} ↦
      Real.exp (-(((coordNorm p.1 - R - 1 : ℕ) : ℝ) * c)) :=
  ((summable_exp_plaq hc).mul_left _).of_nonneg_of_le (fun _ ↦ Real.exp_nonneg _)
    fun p ↦ exp_steps_le hc.le R (coordNorm p.1)

/-! ### The limit of infinite volume -/

/-- **The limit of infinite volume of compact QED on `ℤ^d` at strong coupling.** Let `d ≥ 2` and
`g⁴ > 48 e (d - 1)`. There is one and only one functional `ω` on the local observables such that
`⟨ψ_F, A ψ_F⟩ → ω(A)` for every local observable `A` and all ground states `ψ_F` of the finite sets
`F` of plaquettes, along the directed set of the sets `F`. The fluxes are not truncated. -/
theorem existsUnique_isInfiniteVolumeLimit_hypercubic (hd : 2 ≤ d)
    (hg : 48 * Real.exp 1 * (d - 1) < g ^ 4) :
    ∃! ω : observables ((Fin d → ZMod 0) × Fin d) →L[ℂ] ℂ,
      IsInfiniteVolumeLimit (Λ := hypercubicTorus 0 d) hypercubicSquare g ω := by
  classical
  have : Countable (ZMod 0) := inferInstanceAs (Countable ℤ)
  have hg' := strong_hypercubic hd hg
  obtain ⟨ω, hω⟩ := exists_isInfiniteVolumeLimit (Λ := hypercubicTorus 0 d)
    (plaq := hypercubicSquare) encard_setOf_mem_hypercubicSquare_le (by omega)
      (fun p ↦ (length_hypercubicSquare p).le) (by norm_num) hg' fun Y ↦
        ⟨fun p ↦ coordNorm p.1 - (Y.sup fun y ↦ coordNorm y.1) - 1,
          notMem_ball_hypercubicSquare fun y hy ↦ le_sup (f := fun y ↦ coordNorm y.1) hy,
          summable_exp_steps (decayRate_pos hg') _⟩
  exact ⟨ω, hω, fun ω' hω' ↦ hω'.unique (ne_zero_of_strong hg') hω⟩

/-- **The state of infinite volume on `ℤ^d` at strong coupling** is a ground state for the dynamics
of the local observables with the gap `g²/2 - 4 e (d - 1)/g²`, in terms of the dynamics and of
commutators, obeys Gauss' law without static charges and has the flux tails of
`LGT.CompactQED.HasSmallFluxes`. -/
theorem IsInfiniteVolumeLimit.isGroundState_hypercubic (hd : 2 ≤ d)
    (hg : 48 * Real.exp 1 * (d - 1) < g ^ 4)
    {ω : observables ((Fin d → ZMod 0) × Fin d) →L[ℂ] ℂ}
    (hω : IsInfiniteVolumeLimit (Λ := hypercubicTorus 0 d) hypercubicSquare g ω) :
    IsGroundState (fun t A ↦ hypercubicDynamics g d t A) ω ∧
      HasGap (fun t A ↦ hypercubicDynamics g d t A) ω (strongGap g (2 * (d - 1))) ∧
        IsLocallyGapped (hypercubicTorus 0 d) hypercubicSquare g (strongGap g (2 * (d - 1))) ω ∧
          ObeysGaussLaw (hypercubicTorus 0 d) ω ∧ HasSmallFluxes g (2 * (d - 1)) ω := by
  have : Countable (ZMod 0) := inferInstanceAs (Countable ℤ)
  exact hω.isGroundState _ (by omega) _ (by norm_num) abs_finsuppFlow_hypercubicSquare_le
    (strong_hypercubic hd hg)

/-- **Exponential decay of correlations in the state of infinite volume** on `ℤ^d`, with the rate
`μ` of `LGT.CompactQED.decayRate`, for bounded operators `A` and `B` on finite sets `Z` and `Y` of
links with a distance larger than `r ≥ 1`. -/
theorem IsInfiniteVolumeLimit.norm_mul_sub_le_hypercubic (hd : 2 ≤ d)
    (hg : 48 * Real.exp 1 * (d - 1) < g ^ 4)
    {ω : observables ((Fin d → ZMod 0) × Fin d) →L[ℂ] ℂ}
    (hω : IsInfiniteVolumeLimit (Λ := hypercubicTorus 0 d) hypercubicSquare g ω)
    {Y Z : Finset ((Fin d → ZMod 0) × Fin d)} {r : ℕ} (hr0 : 0 < r)
    (hr : ∀ e ∈ Z, ∀ e' ∈ Y, r < linkDist e e') {A B : observables ((Fin d → ZMod 0) × Fin d)}
    (hA : A.1 ∈ (fluxNet (FluxConfig.finsupp ((Fin d → ZMod 0) × Fin d) ℤ)).region Z)
    (hB : B.1 ∈ (fluxNet (FluxConfig.finsupp ((Fin d → ZMod 0) × Fin d) ℤ)).region Y) :
    ‖ω (A * B) - ω A * ω B‖ ≤ ‖A‖ * ‖B‖ * (1 + Z.card * √r) *
      Real.exp (-(r * decayRate g (2 * (d - 1)) 4)) := by
  classical
  choose ψ hψ _ using fun F ↦ exists_isVolumeGroundState (Λ := hypercubicTorus 0 d)
    (plaq := hypercubicSquare) (ne_zero_of_strong (strong_hypercubic hd hg)) F
  exact CompactQED.norm_mul_sub_le_hypercubic hd hg hψ (hω ψ hψ) hr0 hr hA hB

/-- **The finite-size effects are exponentially small.** Let `d ≥ 2` and `g⁴ > 48 e (d - 1)`. There
is a number `C`, that depends on `d` and `g` only, with the following property. Let `F` be a finite
set of plaquettes that contains all plaquettes with a base point in the box `|x_κ| ≤ L`, let `ψ` be
its ground state, and let `A` be a bounded operator on a finite set of links with base points in the
box `|x_κ| ≤ R`. Then `|ω(A) - ⟨ψ, A ψ⟩| ≤ C ‖A‖ e^{μ R} e^{-μ L/2}` with the rate `μ > 0` of
`LGT.CompactQED.decayRate`. -/
theorem exists_norm_sub_vectorState_le_hypercubic (hd : 2 ≤ d)
    (hg : 48 * Real.exp 1 * (d - 1) < g ^ 4) :
    ∃ C : ℝ, ∀ ω : observables ((Fin d → ZMod 0) × Fin d) →L[ℂ] ℂ,
      IsInfiniteVolumeLimit (Λ := hypercubicTorus 0 d) hypercubicSquare g ω →
        ∀ (F : Finset ((Fin d → ZMod 0) × {μν : Fin d × Fin d // μν.1 < μν.2})) (L : ℕ),
          (∀ p, coordNorm p.1 ≤ L → p ∈ F) → ∀ ψ : ℓ²((Fin d → ZMod 0) × Fin d →₀ ℤ, ℂ),
            IsVolumeGroundState (Λ := hypercubicTorus 0 d) hypercubicSquare g F ψ →
              ∀ (Y : Finset ((Fin d → ZMod 0) × Fin d)) (R : ℕ), (∀ y ∈ Y, coordNorm y.1 ≤ R) →
                ∀ A : observables ((Fin d → ZMod 0) × Fin d),
                  A.1 ∈ (fluxNet (FluxConfig.finsupp ((Fin d → ZMod 0) × Fin d) ℤ)).region Y →
                    ‖ω A - vectorState (observables _) ψ A‖ ≤
                      C * ‖A‖ * Real.exp (decayRate g (2 * (d - 1)) 4 * R) *
                        Real.exp (-(decayRate g (2 * (d - 1)) 4 * L / 2)) := by
  classical
  have : Countable (ZMod 0) := inferInstanceAs (Countable ℤ)
  have hg' := strong_hypercubic hd hg
  have hμ := decayRate_pos hg'
  set μ := decayRate g (2 * (d - 1)) 4 with hμd
  have hs := summable_exp_plaq (d := d) (half_pos hμ)
  refine ⟨8 * (Real.exp μ * ∑' p : (Fin d → ZMod 0) × {μν : Fin d × Fin d // μν.1 < μν.2},
    Real.exp (-(μ / 2 * coordNorm p.1))), fun ω hω F L hF ψ hψ Y R hY A hA ↦ ?_⟩
  refine (hω.norm_sub_vectorState_le_tsum encard_setOf_mem_hypercubicSquare_le (by omega)
    (fun p ↦ (length_hypercubicSquare p).le) (by norm_num) hg' (notMem_ball_hypercubicSquare hY)
      (summable_exp_steps hμ R) hψ hA).trans ?_
  have h1 : ∀ p : ((F : Set ((Fin d → ZMod 0) × {μν : Fin d × Fin d // μν.1 < μν.2}))ᶜ :
      Set ((Fin d → ZMod 0) × {μν : Fin d × Fin d // μν.1 < μν.2})),
      Real.exp (-(((coordNorm p.1.1 - R - 1 : ℕ) : ℝ) * μ)) ≤
        Real.exp (μ * R + μ) * Real.exp (-(μ * L / 2)) *
          Real.exp (-(μ / 2 * coordNorm p.1.1)) := fun p ↦ by
    refine (exp_steps_le hμ.le R _).trans ?_
    rw [mul_assoc, ← Real.exp_add (-(μ * L / 2))]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (Real.exp_nonneg _)
    have h2 : (L : ℝ) ≤ coordNorm p.1.1 := by
      exact_mod_cast le_of_not_ge fun h ↦ p.2 (hF p.1 h)
    nlinarith
  have h2 : ∑' p : ((F : Set ((Fin d → ZMod 0) × {μν : Fin d × Fin d // μν.1 < μν.2}))ᶜ :
      Set ((Fin d → ZMod 0) × {μν : Fin d × Fin d // μν.1 < μν.2})),
      Real.exp (-(((coordNorm p.1.1 - R - 1 : ℕ) : ℝ) * μ)) ≤
        Real.exp (μ * R + μ) * Real.exp (-(μ * L / 2)) *
          ∑' p : (Fin d → ZMod 0) × {μν : Fin d × Fin d // μν.1 < μν.2},
            Real.exp (-(μ / 2 * coordNorm p.1)) := by
    refine (((summable_exp_steps hμ R).subtype _).tsum_le_tsum h1
      ((hs.subtype _).mul_left _)).trans ?_
    rw [tsum_mul_left]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h3 := hs.sum_add_tsum_compl (s := F)
    have h4 : 0 ≤ ∑ p ∈ F, Real.exp (-(μ / 2 * coordNorm p.1)) :=
      sum_nonneg fun _ _ ↦ Real.exp_nonneg _
    linarith
  refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans (le_of_eq ?_)
  rw [Real.exp_add]
  ring

/-! ### Translations -/

/-- The translation of the links of `ℤ^d` by `a`. -/
def translateLink (a : Fin d → ZMod 0) : Equiv.Perm ((Fin d → ZMod 0) × Fin d) :=
  (Equiv.addRight a).prodCongr (Equiv.refl _)

/-- The translation of the plaquettes of `ℤ^d` by `a`. -/
def translatePlaq (a : Fin d → ZMod 0) :
    Equiv.Perm ((Fin d → ZMod 0) × {μν : Fin d × Fin d // μν.1 < μν.2}) :=
  (Equiv.addRight a).prodCongr (Equiv.refl _)

/-- **The translation of the local observables** of `ℤ^d` by `a`, an automorphism of the C*-algebra
that maps the operators on the links `(x, μ)` to those on the links `(x + a, μ)`. -/
def translate (a : Fin d → ZMod 0) :
    observables ((Fin d → ZMod 0) × Fin d) ≃⋆ₐ[ℂ] observables ((Fin d → ZMod 0) × Fin d) :=
  relabelLinks (translateLink a)

/-- The translations are symmetries of the lattice of plaquettes. -/
theorem isLatticeSymmetry_translate (a : Fin d → ZMod 0) :
    IsLatticeSymmetry (Λ := hypercubicTorus 0 d) hypercubicSquare (translateLink a)
      (translatePlaq a) := by
  rintro ⟨x, ⟨⟨μ, ν⟩, hμν⟩⟩
  refine Or.inl (DFunLike.coe_injective <| funext fun ⟨y, κ⟩ ↦ ?_)
  rw [linkPerm_apply, Lattice.Path.coe_finsuppFlow, Lattice.Path.coe_finsuppFlow]
  change (hypercubicPlaquette (x + a) μ ν).flow (y, κ) =
    (hypercubicPlaquette x μ ν).flow (y - a, κ)
  simp only [flow_hypercubicPlaquette, Pi.sub_apply, Pi.add_apply, Pi.single_apply, Prod.mk.injEq,
    sub_eq_iff_eq_add, add_right_comm]

/-- **The state of infinite volume is invariant under the translations of `ℤ^d`.** -/
theorem IsInfiniteVolumeLimit.translate (hg : g ≠ 0)
    {ω : observables ((Fin d → ZMod 0) × Fin d) →L[ℂ] ℂ}
    (hω : IsInfiniteVolumeLimit (Λ := hypercubicTorus 0 d) hypercubicSquare g ω)
    (a : Fin d → ZMod 0) (A : observables ((Fin d → ZMod 0) × Fin d)) :
    ω (CompactQED.translate a A) = ω A :=
  hω.relabelLinks hg (isLatticeSymmetry_translate a) A

end CompactQED

end LGT
