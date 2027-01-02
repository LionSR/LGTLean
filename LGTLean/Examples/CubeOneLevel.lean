/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CubeLevels
import LGTLean.Examples.CubeStuck

/-!
# One ground state with a gap on both sides of a corner of the energy, in every dimension

The theory in two fields of a finite group `G` on the torus `(ℤ/2ℓ)^d`, `d ≥ 2`, as in
`LGTLean/Examples/CubeLevels.lean`. Let the slope of the energy per vertex in the field `h` jump at
`h_c`: it is at least `d (1 - 1/256)` below `h_c`, as for confinement, and at most `d / 256` above,
as in the Higgs regime.

* `LGT.Hypercubic.hasGap_of_slope`: one ground state with a gap `g`, if the difference of the lowest
  energies for `h` and for a field at the distance `λ` is that of one phase, up to `λ V / 64`, with
  `V = d (2ℓ)^d` the number of the links.
* `LGT.Hypercubic.exists_gap_of_slope`: the same for groups of large order, with the numbers chosen.
* `LGT.Hypercubic.exists_gap_of_jump`: **for a group of large order and every `h ≠ h_c` there is one
  ground state with a gap of at least `c s / K` on all tori of even size `2 ℓ ≥ L₀(h)`.** The number
  `c` depends on `d` only.

The energy per vertex is given here by its limit (`LGT.Hypercubic.IsEnergyDensity`). That it exists,
and that there is such a field `h_c`, is used in `LGTLean/Examples/CubePhaseDiagram.lean`.

*Proof.* Two copies of a history of events cannot be exchanged only if they are in different phases
on each of `M₀ / 4` layers, for a time `M₀`. Then one of them is in the phase that is not that of
the ground state for a part of the time and of the whole torus, and this costs the energy `λ V`
times the time. For this the `d` links at the lowest vertex of each cube are counted
(`LGTLean/Examples/CubeTilt.lean`). There is no bound for `L₀(h)`: it comes from the convergence of
the energy per vertex.
-/

open Finset Function Filter Topology
open scoped InnerProductSpace

noncomputable section

namespace LGT.Hypercubic

open GroupElement EventHistory MatterVariables

variable {d : ℕ}

/-- **One ground state with a gap from the slope of the energy.** -/
theorem hasGap_of_slope {G : Type*} [Group G] [Fintype G] [DecidableEq G] {ℓ : ℕ} [NeZero ℓ]
    {hd : 2 ≤ d} {σ a b J h u v lam g V E₀ E₁ : ℝ} (hσ : 0 < σ) (ha : 0 < a) (hb : 0 ≤ b)
    (hJ : 0 < J) (hh : 0 ≤ h) (hu : 0 ≤ u) (hv : 0 ≤ v) (hv1 : v ≤ 1)
    (huv : u ≤ v ^ cellDegree d) (hg : 0 < g)
    (hv2 : ((cellDegree d * boxDegree d : ℕ) : ℝ) ^ 16 * v ^ 12 ≤ Real.exp (-(16 * (g * (2 * σ)))))
    (hu2 : 2 ^ 32 * u ≤ Real.exp (-(16 * (g * (2 * σ)))))
    (H : ∀ᶠ m : ℕ in atTop, ∀ [NeZero m], ∀ᶠ r : ℕ in atTop, ∀ [NeZero r],
      OffBound G ℓ (fun _ ↦ True) hd σ a b J h u m r) (hlam : 0 ≤ lam) (κ : Bool)
    (hh' : 0 ≤ h + bif κ then lam else -lam) (hV : V = d * (2 * ℓ) ^ d) (hL : 64 * g ≤ lam * V)
    {f f' : EuclideanSpace ℂ (Link (2 * ℓ) d → G)}
    (hf : IsLowestTwoField (hypercubicTorus (2 * ℓ) d) (hypercubicSquares (2 * ℓ) d) a b J h E₀ f)
    (hf' : IsLowestTwoField (hypercubicTorus (2 * ℓ) d) (hypercubicSquares (2 * ℓ) d) a b J
      (h + bif κ then lam else -lam) E₁ f')
    (hslope : E₀ + (bif κ then lam * V else 0) ≤ E₁ + lam * V / 64) :
    HasGapTwoField G (hypercubicTorus (2 * ℓ) d) (hypercubicSquares (2 * ℓ) d) a b J h g := by
  obtain ⟨l, Ω, hΩ, hl⟩ := exists_pos_eigenvector (G := G) (Λ := hypercubicTorus (2 * ℓ) d)
    (plaq := hypercubicSquares (2 * ℓ) d) ha hb hJ.le hh
  obtain ⟨l', Ω', hΩ', hl'⟩ := exists_pos_eigenvector (G := G) (Λ := hypercubicTorus (2 * ℓ) d)
    (plaq := hypercubicSquares (2 * ℓ) d) ha hb hJ.le hh'
  have h1 := lowest_eq_sub ha.le hb hJ.le hh hΩ hl hf.ne_zero hf.energy hf.lowest
  have h2 := lowest_eq_sub ha.le hb hJ.le hh' hΩ' hl' hf'.ne_zero hf'.energy hf'.lowest
  have hcard : (Fintype.card (Link (2 * ℓ) d) : ℝ) = V := by
    rw [hV]
    simp only [Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    push_cast
    ring
  have h3 := stuckBound_cube (G := G) (ℓ := ℓ) (hd := hd) hσ ha hb hJ hh hu hv hv1 huv hg.le hv2 hu2
    H hlam κ hV hL (l := l) (l' := l') (by
      rw [h1, h2, totalCoupling, totalCoupling, hcard]
      cases κ <;> simp only [Bool.cond_false, Bool.cond_true] at hslope ⊢ <;> linarith)
      hΩ hΩ' hl hl'
  rw [h1] at h3
  refine ⟨E₀, f, hf, fun f' hort ↦ le_inner_of_finrank_le_one
    (isSymmetric_twoFieldHamiltonian _ _ a b J h) hg hf.ne_zero hf.energy (fun W hW ↦ ?_) hort⟩
  exact finrank_le_of_stuckBound one_pos ha hb hJ.le hh linkList_ne_nil hf.ne_zero hf.energy
    hf.lowest hg (by positivity) h3 W (by simpa using hW)

/-- The numbers of the proof. They depend on `d` only. -/
theorem exists_numbers (d : ℕ) : ∃ t v : ℝ, 0 < t ∧ t ≤ 1 ∧ 0 ≤ v ∧ v ≤ 1 ∧
    8 * t ≤ v ^ cellDegree d ∧
    ((cellDegree d * boxDegree d : ℕ) : ℝ) ^ 16 * v ^ 12 ≤ Real.exp (-1) ∧
    2 ^ 32 * (8 * t) ≤ Real.exp (-1) := by
  set N : ℝ := ((cellDegree d * boxDegree d : ℕ) : ℝ) ^ 16 + 1 with hN
  have hN0 : 0 ≤ ((cellDegree d * boxDegree d : ℕ) : ℝ) ^ 16 := by positivity
  have he := Real.exp_pos (-1)
  have he1 : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
  have hv0 : 0 < Real.exp (-1) / N := by positivity
  have hv1 : Real.exp (-1) / N ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have hv := pow_pos hv0 (cellDegree d)
  refine ⟨min ((Real.exp (-1) / N) ^ cellDegree d / 8) (Real.exp (-1) / 2 ^ 35),
    Real.exp (-1) / N, lt_min (by positivity) (by positivity), ?_, hv0.le, hv1, ?_, ?_, ?_⟩
  · refine (min_le_right _ _).trans ?_
    rw [div_le_one (by positivity)]
    exact he1.trans (by norm_num)
  · have := min_le_left ((Real.exp (-1) / N) ^ cellDegree d / 8) (Real.exp (-1) / 2 ^ 35)
    linarith
  · calc _ ≤ ((cellDegree d * boxDegree d : ℕ) : ℝ) ^ 16 * (Real.exp (-1) / N) :=
          mul_le_mul_of_nonneg_left (pow_le_of_le_one hv0.le hv1 (by norm_num)) hN0
      _ ≤ N * (Real.exp (-1) / N) := mul_le_mul_of_nonneg_right (by linarith) hv0.le
      _ = _ := mul_div_cancel₀ _ (by positivity)
  · have := min_le_right ((Real.exp (-1) / N) ^ cellDegree d / 8) (Real.exp (-1) / 2 ^ 35)
    linarith

/-- **The finite tori near a corner**: a field at the distance `λ` on the side of `h` away from
`h_c`, such that the lowest energies of large tori have the slope of one phase. -/
theorem exists_slope {G : Type*} [Group G] [Fintype G] [DecidableEq G] (hd : 2 ≤ d)
    {a b J h h_c : ℝ} {e : ℝ → ℝ} (he : ∀ h, 0 ≤ h → IsEnergyDensity G d a b J h (e h))
    (hc : 0 < h_c)
    (hj1 : ∀ x y, 0 ≤ x → x < y → y < h_c → d * (1 - 1 / 256) * (y - x) ≤ e y - e x)
    (hj2 : ∀ x y, h_c < x → x < y → e y - e x ≤ d * (1 / 256) * (y - x)) (hh : 0 ≤ h)
    (hne : h ≠ h_c) {g : ℝ} : ∃ (κ : Bool) (lam : ℝ), 0 < lam ∧
      0 ≤ h + (bif κ then lam else -lam) ∧ ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
        64 * g ≤ lam * (d * L ^ d) ∧ ∃ (E₀ E₁ : ℝ) (f f' : EuclideanSpace ℂ (Link L d → G)),
          IsLowestTwoField (hypercubicTorus L d) (hypercubicSquares L d) a b J h E₀ f ∧
          IsLowestTwoField (hypercubicTorus L d) (hypercubicSquares L d) a b J
            (h + bif κ then lam else -lam) E₁ f' ∧
          E₀ + (bif κ then lam * (d * L ^ d) else 0) ≤ E₁ + lam * (d * L ^ d) / 64 := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  have hd0 : (0 : ℝ) < d := by linarith
  obtain ⟨κ, lam, hlam, hh', hsl⟩ : ∃ (κ : Bool) (lam : ℝ), 0 < lam ∧
      0 ≤ h + (bif κ then lam else -lam) ∧ e h + (bif κ then d * lam else 0) ≤
        e (h + bif κ then lam else -lam) + d * lam / 256 := by
    rcases lt_or_gt_of_ne hne with h7 | h7
    · refine ⟨true, (h_c - h) / 2, by linarith, ?_, ?_⟩
      · simp only [Bool.cond_true]
        linarith
      · have := hj1 h (h + (h_c - h) / 2) hh (by linarith) (by linarith)
        simp only [Bool.cond_true]
        linarith
    · refine ⟨false, (h - h_c) / 2, by linarith, ?_, ?_⟩
      · simp only [Bool.cond_false]
        linarith
      · have := hj2 (h + -((h - h_c) / 2)) h (by linarith) (by linarith)
        simp only [Bool.cond_false]
        linarith
  refine ⟨κ, lam, hlam, hh', ?_⟩
  set h' := h + bif κ then lam else -lam with hh'd
  have hE : ∀ h : ℝ, ∃ E : ℕ → ℝ, ∀ (L : ℕ) [NeZero L], ∃ f : EuclideanSpace ℂ (Link L d → G),
      IsLowestTwoField (hypercubicTorus L d) (hypercubicSquares L d) a b J h (E L) f := fun h ↦ by
    have h1 : ∀ L : ℕ, ∃ E : ℝ, ∀ [NeZero L], ∃ f : EuclideanSpace ℂ (Link L d → G),
        IsLowestTwoField (hypercubicTorus L d) (hypercubicSquares L d) a b J h E f := fun L ↦ by
      by_cases hL : L = 0
      · exact ⟨0, fun {h2} ↦ absurd hL h2.out⟩
      · have : NeZero L := ⟨hL⟩
        obtain ⟨E, f, hf⟩ := exists_isLowestTwoField (G := G) (Λ := hypercubicTorus L d)
          (plaq := hypercubicSquares L d) a b J h
        exact ⟨E, fun {_} ↦ ⟨f, hf⟩⟩
    choose E hE using h1
    exact ⟨E, fun L _ ↦ hE L⟩
  obtain ⟨E, hE₀⟩ := hE h
  obtain ⟨E', hE₁⟩ := hE h'
  have h7 := (he h hh E fun L _ _ ↦ hE₀ L).sub (he h' hh' E' fun L _ _ ↦ hE₁ L)
  have h8 : ∀ᶠ L : ℕ in atTop, E L / (L : ℝ) ^ d - E' L / (L : ℝ) ^ d <
      e h - e h' + d * lam / 128 := h7.eventually (gt_mem_nhds (by
    have : 0 < d * lam := by positivity
    linarith))
  have h9 : ∀ᶠ L : ℕ in atTop, 64 * g / lam ≤ (L : ℝ) :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop _)
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.1 (h8.and h9)
  refine ⟨L₀, fun L _ hL ↦ ?_⟩
  obtain ⟨h10, h11⟩ := hL₀ L hL
  have hL1 : (1 : ℝ) ≤ L := Nat.one_le_cast.2 (NeZero.pos L)
  have hV : (0 : ℝ) < (L : ℝ) ^ d := by positivity
  refine ⟨?_, E L, E' L, (hE₀ L).choose, (hE₁ L).choose, (hE₀ L).choose_spec, (hE₁ L).choose_spec,
    ?_⟩
  · rw [div_le_iff₀ hlam] at h11
    have h12 : (L : ℝ) ≤ d * L ^ d :=
      (le_self_pow₀ hL1 (by omega)).trans (le_mul_of_one_le_left hV.le hd1)
    have h13 := mul_le_mul_of_nonneg_left h12 hlam.le
    linarith
  · rw [← sub_div, div_lt_iff₀ hV] at h10
    have h12 := mul_le_mul_of_nonneg_right hsl hV.le
    have h13 : (bif κ then lam * (d * (L : ℝ) ^ d) else 0) =
        (bif κ then d * lam else 0) * (L : ℝ) ^ d := by
      cases κ <;> simp only [Bool.cond_false, Bool.cond_true] <;> ring
    have h14 : 0 ≤ d * lam * (L : ℝ) ^ d := by positivity
    rw [h13]
    linarith

/-- **One ground state with a gap from the slope of the energy**, for groups of large order, with a
gap of at most `c s / K`. The number `c` depends on `d` only. -/
theorem exists_gap_of_slope (hd : 2 ≤ d) : ∃ c : ℝ, 0 < c ∧ ∀ K : ℝ, 1 ≤ K → ∃ q₀ : ℕ,
    ∀ (G : Type*) [Group G] [Fintype G] [DecidableEq G], q₀ ≤ Fintype.card G →
    ∀ s a b J : ℝ, 0 < s → s ≤ a → s ≤ b → s ≤ J → a ≤ K * s → J ≤ K * s →
    s ≤ K * (d * a - squaresPerVertex d * b) → ∀ g h lam : ℝ, 0 < g → g ≤ c * (s / K) →
    0 ≤ h → 0 ≤ lam → ∀ κ : Bool, 0 ≤ h + (bif κ then lam else -lam) → ∀ (ℓ : ℕ) [NeZero ℓ],
    64 * g ≤ lam * (d * (2 * ℓ) ^ d) →
    ∀ (E₀ E₁ : ℝ) (f f' : EuclideanSpace ℂ (Link (2 * ℓ) d → G)),
      IsLowestTwoField (hypercubicTorus (2 * ℓ) d) (hypercubicSquares (2 * ℓ) d) a b J h E₀ f →
      IsLowestTwoField (hypercubicTorus (2 * ℓ) d) (hypercubicSquares (2 * ℓ) d) a b J
        (h + bif κ then lam else -lam) E₁ f' →
      E₀ + (bif κ then lam * (d * (2 * ℓ) ^ d) else 0) ≤ E₁ + lam * (d * (2 * ℓ) ^ d) / 64 →
      HasGapTwoField G (hypercubicTorus (2 * ℓ) d) (hypercubicSquares (2 * ℓ) d) a b J h g := by
  obtain ⟨t, v, ht, ht1, hv, hv1, huv, hv2, hu2⟩ := exists_numbers d
  obtain ⟨T, hT, c₀, hc₀, H⟩ := exists_offBound hd ht ht1
  refine ⟨1 / (32 * T), by positivity, fun K hK ↦ ⟨⌈(K * K) ^ 8 / c₀⌉₊, fun G _ _ _ hG s a b J hs
    hsa hsb hsJ haK hJK hab g h lam hg0 hg hh hlam κ hh' ℓ _ hL E₀ E₁ f f' hf hf' hsl ↦ ?_⟩⟩
  have hK0 : 0 < K := by linarith
  have hμ : 0 < s / K := div_pos hs hK0
  have hμs : s / K ≤ s := div_le_self hs.le hK
  have hKs : K * K * (s / K) = K * s := by field_simp
  have hKq : (K * K) ^ 8 ≤ c₀ * Fintype.card G := by
    rw [← div_le_iff₀' hc₀]
    exact (Nat.le_ceil _).trans (Nat.cast_le.2 hG)
  have hexp : Real.exp (-1) ≤ Real.exp (-(16 * (g * (2 * (T / (s / K)))))) := by
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    calc 16 * (g * (2 * (T / (s / K)))) ≤ 16 * (1 / (32 * T) * (s / K) * (2 * (T / (s / K)))) := by
          gcongr
      _ = 1 := by field_simp; norm_num
  have hoff := H G (K * K) (one_le_mul_of_one_le_of_one_le hK hK) hKq (h := h) hμ (hμs.trans hsa)
    (hμs.trans hsb) (hμs.trans hsJ) (hKs ▸ haK) (hKs ▸ hJK) hh (fun _ ↦ True) (fun τ hτ ↦ by
      cases τ with
      | order =>
        refine ⟨false, trivial, ?_⟩
        rw [div_le_iff₀' hK0]
        change s ≤ K * (d * a + J - (squaresPerVertex d * b + J))
        linarith
      | confined => exact absurd rfl (hτ false trivial)
      | higgs => exact absurd rfl (hτ true trivial)) ℓ
  exact hasGap_of_slope (hd := hd) (div_pos hT hμ) (hs.trans_le hsa) (hs.le.trans hsb)
    (hs.trans_le hsJ) hh (by positivity) hv hv1 huv hg0 (hv2.trans hexp) (hu2.trans hexp)
      (hoff.mono fun m hm _ ↦ hm.mono fun r hr _ ↦ hr) hlam κ hh' rfl hL hf hf' hsl

/-- **One ground state with a gap at every field `h ≠ h_c`**, on all tori `(ℤ/2ℓ)^d` of large even
size, if the slope of the energy per vertex jumps at `h_c`. The number `c` depends on `d` only. -/
theorem exists_gap_of_jump (hd : 2 ≤ d) : ∃ c : ℝ, 0 < c ∧ ∀ K : ℝ, 1 ≤ K → ∃ q₀ : ℕ,
    ∀ (G : Type*) [Group G] [Fintype G] [DecidableEq G], q₀ ≤ Fintype.card G →
    ∀ s a b J : ℝ, 0 < s → s ≤ a → s ≤ b → s ≤ J → a ≤ K * s → J ≤ K * s →
    s ≤ K * (d * a - squaresPerVertex d * b) → ∀ (e : ℝ → ℝ) (h_c : ℝ),
    (∀ h, 0 ≤ h → IsEnergyDensity G d a b J h (e h)) → 0 < h_c →
    (∀ x y, 0 ≤ x → x < y → y < h_c → d * (1 - 1 / 256) * (y - x) ≤ e y - e x) →
    (∀ x y, h_c < x → x < y → e y - e x ≤ d * (1 / 256) * (y - x)) →
    ∀ h, 0 ≤ h → h ≠ h_c → ∃ L₀ : ℕ, ∀ (ℓ : ℕ) [NeZero ℓ], L₀ ≤ 2 * ℓ →
      HasGapTwoField G (hypercubicTorus (2 * ℓ) d) (hypercubicSquares (2 * ℓ) d) a b J h
        (c * (s / K)) := by
  obtain ⟨c, hc, H⟩ := exists_gap_of_slope hd
  refine ⟨c, hc, fun K hK ↦ ?_⟩
  obtain ⟨q₀, hq₀⟩ := H K hK
  refine ⟨q₀, fun G _ _ _ hG s a b J hs hsa hsb hsJ haK hJK hab e h_c he hc0 hj1 hj2 h hh hne ↦ ?_⟩
  have hg0 : 0 < c * (s / K) := by positivity
  obtain ⟨κ, lam, hlam, hh', L₀, hL₀⟩ := exists_slope (g := c * (s / K)) hd he hc0 hj1 hj2 hh hne
  refine ⟨L₀, fun ℓ _ hℓ ↦ ?_⟩
  obtain ⟨h1, E₀, E₁, f, f', hf, hf', hsl⟩ := hL₀ (2 * ℓ) hℓ
  push_cast at h1 hsl
  exact hq₀ G hG s a b J hs hsa hsb hsJ haK hJK hab _ h lam hg0 le_rfl hh hlam.le κ hh' ℓ h1 E₀ E₁
    f f' hf hf' hsl

end LGT.Hypercubic

end
