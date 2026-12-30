/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureFlux.ZNLimitConfinement
import LGTLean.Examples.ZNLocal
import LGTLean.Reduction.EnergyDensityShift

/-!
# The ground state energy density of compact QED: truncation and `ℤ_N`

For the Kogut–Susskind Hamiltonian of compact QED on a finite lattice,

`H = (g²/2) Σ_e l_e² - (1/(2g²)) Σ_p (U_p + U_p†)`,

let every link lie in at most `n` plaquettes, each passing it at most once. Let `E₀` be the ground
state energy and `E₀(M)` that of the theory with the fluxes `|l_e| ≤ M`. For `8 n ≤ g⁴ (L + 1)²`

`E₀ ≤ E₀(L + w) ≤ E₀ + |E| (4n/g²) (8n / (g⁴ (L + 1)²))^w`

(`LGT.CompactQED.groundEnergy_sub_le`), so that

`E₀(M) ≤ E₀ + |E| ε` as soon as `M ≥ √(8 e n)/g² + log(1 + 4n/(g² ε))`

(`LGT.CompactQED.groundEnergy_le_of_register`). **The number of levels needed for a given accuracy
of the energy density does not depend on the size of the lattice**, and is logarithmic in the
accuracy. The same holds for the gauge group `ℤ_N` with the scaling `λ = g² N²/(4π²)`, uniformly in
`N` (`LGT.ZNLimit.groundEnergy_sub_le`), and the two theories agree on the register up to the error
`g² (2π/N)² M⁴ / 24` of the electric energy of each link. Hence the ground state energy densities of
the `ℤ_N` theory and of compact QED satisfy

`|E₀(ℤ_N) + λ |E| - E₀(U(1))| ≤ |E| ε` for `N ≥ C(g, n) ε^{-1/2} log(1/ε)²`,

**uniformly in the volume** (`LGT.ZNLimit.abs_groundEnergy_sub_le`): the limit `N → ∞` of the energy
density commutes with the limit of infinite volume.

`LGTLean/Examples/ZNLimitSpectrum.lean` proves the convergence of every eigenvalue on a fixed
lattice, with no rate; the source states that the `ℤ_N` theory "will correspond" to compact QED.
The bounds are the library's own, and their constants are not optimized. The ground state energies
are those on the space of all link states, the least over all static charges
(`LGTLean/Reduction/EnergyDensity.lean`).

Source of the Hamiltonians: arXiv:1503.02312, `eq:abKS` (line 726) and lines 856–866.

## Main results

* `LGT.CompactQED.groundEnergy_sub_le`, `LGT.CompactQED.groundEnergy_le_of_register` — **the number
  of levels for a given energy density does not depend on the volume**.
* `LGT.ZNLimit.groundEnergy_sub_le` — the same for the `ℤ_N` theory, uniformly in `N`.
* `LGT.ZNLimit.abs_groundEnergy_sub_le` — **the energy density of the `ℤ_N` theory tends to that of
  compact QED uniformly in the volume**.
-/

open scoped ComplexConjugate lp

noncomputable section

namespace LGT

open Finset FluxTail Real

variable {V E : Type*} [Fintype E] [DecidableEq E] {Λ : Lattice V E} {P : Type*} [Fintype P]
  {plaq : P → Σ x : V, Λ.Path x x} {g : ℝ} {n : ℕ}

namespace CompactQED

omit [DecidableEq E] in
/-- The sum over the plaquettes at a link of the norms of the plaquette terms. -/
theorem sum_two_mul_bound_le [DecidableEq E] {F : Type*} (𝓗 : HopData (E → F) P)
    (hb : ∀ p, 2 * |𝓗.bound p| ≤ 1 / g ^ 2)
    (hn : ∀ e, (univ.filter fun p ↦ (plaq p).2.flow e ≠ 0).card ≤ n) (e : E) :
    ∑ p with e ∈ plaquetteLinks plaq p, 2 * |𝓗.bound p| ≤ n / g ^ 2 := by
  calc _ ≤ ∑ p with e ∈ plaquetteLinks plaq p, 1 / g ^ 2 := sum_le_sum fun p _ ↦ hb p
    _ = (univ.filter fun p ↦ e ∈ plaquetteLinks plaq p).card * (1 / g ^ 2) := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ n * (1 / g ^ 2) := by
        gcongr
        exact_mod_cast card_filter_mem_plaquetteLinks_le hn e
    _ = _ := by ring

/-- **The truncation error of the energy density of compact QED does not depend on the volume.** Let
every link lie in at most `n` plaquettes, each passing it at most once, and let
`8 n ≤ g⁴ (L + 1)²`. The ground state energy with the fluxes `|l_e| ≤ L + w` exceeds that without
truncation by at most `|E| (4n/g²) (8n / (g⁴ (L + 1)²))^w`. -/
theorem groundEnergy_sub_le (hg : g ≠ 0) (hflow : ∀ p e, |(plaq p).2.flow e| ≤ 1) (hn0 : 0 < n)
    (hn : ∀ e, (univ.filter fun p ↦ (plaq p).2.flow e ≠ 0).card ≤ n) {L w : ℕ}
    (hL : 8 * n ≤ g ^ 4 * (L + 1) ^ 2) :
    (hopData Λ plaq g).groundEnergy Set.univ ≤
        (hopData Λ plaq g).groundEnergy {l | ∀ e, (l e).natAbs ≤ L + w} ∧
      (hopData Λ plaq g).groundEnergy {l | ∀ e, (l e).natAbs ≤ L + w} ≤
        (hopData Λ plaq g).groundEnergy Set.univ +
          Fintype.card E * (4 * n / g ^ 2 * (8 * n / (g ^ 4 * (L + 1) ^ 2)) ^ w) := by
  have hg2 : 0 < g ^ 2 := by positivity
  have hn1 : (0 : ℝ) < n := by exact_mod_cast hn0
  have h := HopData.groundEnergy_sub_le (𝓗 := hopData Λ plaq g) (S := plaquetteLinks plaq)
    (isShiftSystem_links (E := E) (F := ℤ)) (n := Int.natAbs) Int.natAbs_zero (d₀ := 0)
    (fun p e l ↦ ?_) (fun p e l he ↦ ?_) (fun p e s l _ ↦ ?_) (fun _ _ _ _ _ ↦ rfl) (fun l ↦ ?_)
    (L := L) (w := w) (G := g ^ 2 / 2 * (L + 1) ^ 2) (v := n / g ^ 2) (by positivity)
    (fun e l hl ↦ ?_) (sum_two_mul_bound_le _ (two_mul_bound_le (g := g)) hn) ?_
    ⟨0, fun e ↦ by simp⟩
  · rwa [show 4 * ((n : ℝ) / g ^ 2) = 4 * n / g ^ 2 by ring,
      show 4 * (n : ℝ) / g ^ 2 / (g ^ 2 / 2 * (L + 1) ^ 2) = 8 * n / (g ^ 4 * (L + 1) ^ 2) by
        field_simp; ring] at h
  · change (l e + (plaq p).2.flow e).natAbs ≤ _ ∧ _ ≤ (l e + (plaq p).2.flow e).natAbs + 1
    have := abs_le.1 (hflow p e)
    omega
  · change l e + (plaq p).2.flow e = l e
    rw [flow_eq_zero he, add_zero]
  · change l + Pi.single e s + _ = l + _ + Pi.single e s
    abel
  · change 0 ≤ g ^ 2 / 2 * ∑ e, (l e : ℝ) ^ 2
    positivity
  · have h1 : ((L : ℝ) + 1) ^ 2 ≤ (l e : ℝ) ^ 2 := by
      rw [← sq_abs (l e : ℝ)]
      have h2 : ((L + 1 : ℕ) : ℤ) ≤ |l e| := by
        rw [Int.abs_eq_natAbs]
        exact_mod_cast hl
      exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast h2) 2
    change g ^ 2 / 2 * ∑ e', (((l + Pi.single e (-l e) : E → ℤ) e' : ℤ) : ℝ) ^ 2 + _ ≤
      g ^ 2 / 2 * ∑ e', (l e' : ℝ) ^ 2
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← add_sum_erase _ _ (mem_univ e), ← add_sum_erase _ (fun e' ↦ (l e' : ℝ) ^ 2) (mem_univ e),
      sum_congr rfl fun e' he' ↦ show (((l + Pi.single e (-l e) : E → ℤ) e' : ℤ) : ℝ) ^ 2 =
        (l e' : ℝ) ^ 2 by rw [Pi.add_apply, Pi.single_eq_of_ne (ne_of_mem_erase he'), add_zero]]
    simp only [Pi.add_apply, Pi.single_eq_same, add_neg_cancel, Int.cast_zero]
    linarith
  · rw [mul_div_assoc', div_le_iff₀ hg2]
    nlinarith

/-- **The number of levels for a given accuracy of the energy density does not depend on the
volume**: `E₀(M) ≤ E₀ + |E| ε` as soon as `M ≥ √(8 e n)/g² + log(1 + 4n/(g² ε))`. -/
theorem groundEnergy_le_of_register (hg : g ≠ 0) (hflow : ∀ p e, |(plaq p).2.flow e| ≤ 1)
    (hn0 : 0 < n) (hn : ∀ e, (univ.filter fun p ↦ (plaq p).2.flow e ≠ 0).card ≤ n) {ε : ℝ}
    (hε : 0 < ε) {M : ℕ}
    (hM : √(8 * Real.exp 1 * n) / g ^ 2 + Real.log (1 + 4 * n / (g ^ 2 * ε)) ≤ M) :
    (hopData Λ plaq g).groundEnergy {l | ∀ e, (l e).natAbs ≤ M} ≤
      (hopData Λ plaq g).groundEnergy Set.univ + Fintype.card E * ε := by
  have hg2 : 0 < g ^ 2 := by positivity
  have hn1 : (0 : ℝ) < n := by exact_mod_cast hn0
  have hR2 : g ^ 4 * (√(8 * Real.exp 1 * n) / g ^ 2) ^ 2 = 8 * Real.exp 1 * n := by
    rw [div_pow, Real.sq_sqrt (by positivity)]
    field_simp
  obtain ⟨L, w, rfl, hL, hw⟩ := exists_split (R := √(8 * Real.exp 1 * n) / g ^ 2)
    (κ := 4 * n / g ^ 2) (ε := ε) (by positivity) (by positivity) hε (by rwa [div_div])
  have h1 : 8 * Real.exp 1 * n ≤ g ^ 4 * (L + 1) ^ 2 := by
    rw [← hR2]
    gcongr
  have he : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have h2 : 8 * (n : ℝ) ≤ g ^ 4 * (L + 1) ^ 2 := by nlinarith
  refine (groundEnergy_sub_le hg hflow hn0 hn h2).2.trans ?_
  gcongr
  refine hw _ (by positivity) ?_
  rw [div_mul_eq_mul_div, div_le_one (by positivity)]
  linarith

end CompactQED

namespace ZNLimit

variable {N : ℕ} [NeZero N]

omit [Fintype P] in
/-- Setting a flux at distance larger than `L` from zero to zero lowers the electric energy by at
least `(2 g²/π²) (L + 1)²`. -/
theorem diag_reset_add_le {L : ℕ} (e : E) (l : E → ZMod N) (hl : L < (l e).valMinAbs.natAbs) :
    (hopDataZN Λ plaq N g).diag (l + Pi.single e (-l e)) + 2 * g ^ 2 / π ^ 2 * (L + 1) ^ 2 ≤
      (hopDataZN Λ plaq N g).diag l := by
  have h1 : ((L : ℝ) + 1) ^ 2 ≤ ((l e).valMinAbs : ℝ) ^ 2 := by
    rw [← sq_abs ((l e).valMinAbs : ℝ)]
    have h2 : ((L + 1 : ℕ) : ℤ) ≤ |(l e).valMinAbs| := by
      rw [Int.abs_eq_natAbs]
      exact_mod_cast hl
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast h2) 2
  have h3 := (mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * g ^ 2 / π ^ 2)).trans
    (le_coupling_mul_one_sub_cos g (l e))
  have h4 : ∀ e' ∈ univ.erase e, 1 - cos (2 * π / N * ((l + Pi.single e (-l e) :
      E → ZMod N) e').val) = 1 - cos (2 * π / N * (l e').val) := fun e' he' ↦ by
    rw [Pi.add_apply, Pi.single_eq_of_ne (ne_of_mem_erase he'), add_zero]
  have h5 : (l + Pi.single e (-l e) : E → ZMod N) e = 0 := by simp
  have h6 : ∀ l' : E → ZMod N, (hopDataZN Λ plaq N g).diag l' =
      coupling N g * ((1 - cos (2 * π / N * (l' e).val)) +
        ∑ e' ∈ univ.erase e, (1 - cos (2 * π / N * (l' e').val))) := fun l' ↦
    congrArg (coupling N g * ·) (add_sum_erase _ _ (mem_univ e)).symm
  rw [h6, h6, sum_congr rfl h4, h5, ZMod.val_zero, Nat.cast_zero, mul_zero, cos_zero, sub_self,
    zero_add, mul_add]
  generalize coupling N g * (1 - cos (2 * π / N * (l e).val)) = a at h3 ⊢
  linarith

/-- **The truncation error of the energy density of the `ℤ_N` theory depends neither on the volume
nor on `N`.** Let every link lie in at most `n` plaquettes, each passing it at most once, and let
`2 π² n ≤ g⁴ (L + 1)²`. The ground state energy with the fluxes at distance at most `L + w` from
zero on the circle `ℤ_N` exceeds that of the `ℤ_N` theory by at most
`|E| (4n/g²) (2 π² n / (g⁴ (L + 1)²))^w`. -/
theorem groundEnergy_sub_le (hg : g ≠ 0) (hflow : ∀ p e, |(plaq p).2.flow e| ≤ 1) (hn0 : 0 < n)
    (hn : ∀ e, (univ.filter fun p ↦ (plaq p).2.flow e ≠ 0).card ≤ n) {L w : ℕ}
    (hL : 2 * π ^ 2 * n ≤ g ^ 4 * (L + 1) ^ 2) :
    (hopDataZN Λ plaq N g).groundEnergy Set.univ ≤
        (hopDataZN Λ plaq N g).groundEnergy {l | ∀ e, (l e).valMinAbs.natAbs ≤ L + w} ∧
      (hopDataZN Λ plaq N g).groundEnergy {l | ∀ e, (l e).valMinAbs.natAbs ≤ L + w} ≤
        (hopDataZN Λ plaq N g).groundEnergy Set.univ +
          Fintype.card E * (4 * n / g ^ 2 * (2 * π ^ 2 * n / (g ^ 4 * (L + 1) ^ 2)) ^ w) := by
  have hg2 : 0 < g ^ 2 := by positivity
  have hn1 : (0 : ℝ) < n := by exact_mod_cast hn0
  have hcpl : 0 ≤ coupling N g := by
    unfold coupling
    positivity
  have h := HopData.groundEnergy_sub_le (𝓗 := hopDataZN Λ plaq N g)
    (S := CompactQED.plaquetteLinks plaq) (isShiftSystem_links (E := E) (F := ZMod N))
    (n := fun z ↦ z.valMinAbs.natAbs) (by simp) (d₀ := 0)
    (fun p e l ↦ ?_) (fun p e l he ↦ ?_) (fun p e s l _ ↦ ?_) (fun _ _ _ _ _ ↦ rfl) (fun l ↦ ?_)
    (L := L) (w := w) (G := 2 * g ^ 2 / π ^ 2 * (L + 1) ^ 2) (v := n / g ^ 2) (by positivity)
    (fun e l hl ↦ ?_)
    (CompactQED.sum_two_mul_bound_le _ (CompactQED.two_mul_bound_le (Λ := Λ) (plaq := plaq)) hn) ?_
    ⟨0, fun e ↦ by simp⟩
  · rwa [show 4 * ((n : ℝ) / g ^ 2) = 4 * n / g ^ 2 by ring,
      show 4 * (n : ℝ) / g ^ 2 / (2 * g ^ 2 / π ^ 2 * (L + 1) ^ 2) =
        2 * π ^ 2 * n / (g ^ 4 * (L + 1) ^ 2) by field_simp; ring] at h
  · have h1 := abs_le.1 (abs_fluxDist_add_sub_le (N := N) e l (hflow p e))
    rw [fluxDist, fluxDist, Int.abs_eq_natAbs, Int.abs_eq_natAbs] at h1
    change ((l + reduce E N (plaq p).2.flow) e).valMinAbs.natAbs ≤ _ ∧
      _ ≤ ((l + reduce E N (plaq p).2.flow) e).valMinAbs.natAbs + 1
    omega
  · change l e + (((plaq p).2.flow e : ℤ) : ZMod N) = l e
    rw [CompactQED.flow_eq_zero he, Int.cast_zero, add_zero]
  · change l + Pi.single e s + _ = l + _ + Pi.single e s
    abel
  · exact mul_nonneg hcpl (sum_nonneg fun e _ ↦ sub_nonneg.2 (cos_le_one _))
  · exact diag_reset_add_le e l hl
  · rw [mul_div_assoc', div_mul_eq_mul_div, div_le_div_iff₀ hg2 (by positivity)]
    nlinarith

omit [DecidableEq E] in
theorem mem_localBox_iff {M : ℕ} {l : E → ℤ} :
    l ∈ localBox (fun e (l : E → ℤ) ↦ l e) univ (M + 1 : ℕ) ↔ ∀ e, (l e).natAbs ≤ M := by
  refine ⟨fun h e ↦ ?_, fun h e _ ↦ ?_⟩
  · have h1 := abs_lt.1 (show |l e| < ((M + 1 : ℕ) : ℤ) from h e (mem_univ e))
    omega
  · have h1 := h e
    exact abs_lt.2 (show -((M + 1 : ℕ) : ℤ) < l e ∧ l e < ((M + 1 : ℕ) : ℤ) by omega)

/-- **The two theories on the register** `|l_e| ≤ M`, `2 (M + 1) ≤ N`: the ground state energies
differ by at most `|E| g² (2π/N)² M⁴ / 24`. -/
theorem abs_groundEnergy_register_sub_le (hg : g ≠ 0) (hflow : ∀ p e, |(plaq p).2.flow e| ≤ 1)
    {M : ℕ} (hM : 2 * (M + 1) ≤ N) :
    |(CompactQED.hopData Λ plaq g).groundEnergy {l | ∀ e, (l e).natAbs ≤ M} -
      (hopDataZN Λ plaq N g).groundEnergy {l | ∀ e, (l e).valMinAbs.natAbs ≤ M}| ≤
      Fintype.card E * (π ^ 2 / 6 * g ^ 2 * M ^ 4 / N ^ 2) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have hcpl : 0 ≤ coupling N g := by
    unfold coupling
    positivity
  have hB : {l : E → ℤ | ∀ e, (l e).natAbs ≤ M} =
      localBox (fun e (l : E → ℤ) ↦ l e) univ (M + 1 : ℕ) :=
    Set.ext fun l ↦ mem_localBox_iff.symm
  have hB' : {l : E → ZMod N | ∀ e, (l e).valMinAbs.natAbs ≤ M} =
      reduce E N '' {l : E → ℤ | ∀ e, (l e).natAbs ≤ M} := by
    rw [hB, image_reduce_localBox hM]
    ext l
    refine ⟨fun h e _ ↦ ?_, fun h e ↦ ?_⟩
    · have h1 := h e
      rw [fluxDist, abs_abs]
      exact abs_lt.2 (by omega)
    · have h1 := h e (mem_univ e)
      rw [fluxDist, abs_abs, abs_lt] at h1
      change (l e).valMinAbs.natAbs ≤ M
      omega
  rw [hB']
  have hsum : ∀ (k : P → ℓ²(E → ℤ, ℂ) →L[ℂ] ℓ²(E → ℤ, ℂ)) x z,
      kernel (∑ p, k p) x z = ∑ p, kernel (k p) x z := fun k x z ↦ by
    simp only [kernel, _root_.sum_apply, lp.coeFn_sum, Finset.sum_apply]
  have hsum' : ∀ (k : P → ℓ²(E → ZMod N, ℂ) →L[ℂ] ℓ²(E → ZMod N, ℂ)) x z,
      kernel (∑ p, k p) x z = ∑ p, kernel (k p) x z := fun k x z ↦ by
    simp only [kernel, _root_.sum_apply, lp.coeFn_sum, Finset.sum_apply]
  refine abs_groundEnergy_sub_le_of_kernel (d₀ := 0) (d₀' := 0)
    (by rw [hB]; exact injOn_reduce_localBox hM) ⟨0, fun e ↦ by simp⟩ (fun l ↦ ?_) (fun l ↦ ?_)
    (fun x hx z hz ↦ ?_) (fun l hl ↦ ?_)
  · change 0 ≤ g ^ 2 / 2 * ∑ e, (l e : ℝ) ^ 2
    positivity
  · exact mul_nonneg hcpl (sum_nonneg fun e _ ↦ sub_nonneg.2 (cos_le_one _))
  · rw [hoppingPart_eq_sum_hop, hoppingPart_eq_sum_hop, hsum, hsum']
    rw [hB] at hx hz
    exact sum_congr rfl fun p _ ↦ kernel_hop_reduce hM hflow p hx hz
  · change |g ^ 2 / 2 * ∑ e, (l e : ℝ) ^ 2 -
      coupling N g * ∑ e, (1 - cos (2 * π / N * (reduce E N l e).val))| ≤ _
    rw [mul_sum, mul_sum, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ fun e _ ↦ ?_).trans
      (by rw [card_univ, nsmul_eq_mul]))
    rw [reduce_apply, cos_val_intCast]
    have h1 := abs_electric_link_le g (δ := 2 * π / N) (by positivity) (l e)
    refine h1.trans ?_
    have h2 : (l e : ℝ) ^ 4 ≤ (M : ℝ) ^ 4 := by
      have h3 : |(l e : ℝ)| ≤ M := by
        have h4 : |l e| ≤ (M : ℤ) := by
          have h5 := hl e
          exact abs_le.2 (by omega)
        exact_mod_cast h4
      calc (l e : ℝ) ^ 4 = |(l e : ℝ)| ^ 4 := by rw [← abs_pow, abs_of_nonneg (by positivity)]
        _ ≤ _ := pow_le_pow_left₀ (abs_nonneg _) h3 4
    calc g ^ 2 * (2 * π / N) ^ 2 * (l e : ℝ) ^ 4 / 24
        ≤ g ^ 2 * (2 * π / N) ^ 2 * (M : ℝ) ^ 4 / 24 := by gcongr
      _ = _ := by
          field_simp
          ring

/-- **The energy density of the `ℤ_N` theory tends to that of compact QED uniformly in the volume.**
Let every link lie in at most `n` plaquettes, each passing it at most once. If
`M ≥ √(2 e π² n)/g² + log(1 + 8n/(g² ε))`, `N ≥ 2 (M + 1)` and `N² ≥ (π²/3) g² M⁴ / ε`, the ground
state energies `E₀(ℤ_N) + λ |E|`, `λ = g² N² / (4π²)`, and `E₀(U(1))` differ by at most `|E| ε`. -/
theorem abs_groundEnergy_sub_le (hg : g ≠ 0) (hflow : ∀ p e, |(plaq p).2.flow e| ≤ 1) (hn0 : 0 < n)
    (hn : ∀ e, (univ.filter fun p ↦ (plaq p).2.flow e ≠ 0).card ≤ n) {ε : ℝ} (hε : 0 < ε) {M : ℕ}
    (hM : √(2 * Real.exp 1 * π ^ 2 * n) / g ^ 2 + Real.log (1 + 8 * n / (g ^ 2 * ε)) ≤ M)
    (hN : 2 * (M + 1) ≤ N) (hN2 : π ^ 2 / 3 * g ^ 2 * M ^ 4 ≤ ε * N ^ 2) :
    |(hopDataZN Λ plaq N g).groundEnergy Set.univ -
      (CompactQED.hopData Λ plaq g).groundEnergy Set.univ| ≤ Fintype.card E * ε := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have hg2 : 0 < g ^ 2 := by positivity
  have hn1 : (0 : ℝ) < n := by exact_mod_cast hn0
  have hR2 : g ^ 4 * (√(2 * Real.exp 1 * π ^ 2 * n) / g ^ 2) ^ 2 =
      2 * Real.exp 1 * π ^ 2 * n := by
    rw [div_pow, Real.sq_sqrt (by positivity)]
    field_simp
  obtain ⟨L, w, hLw, hL, hw⟩ := exists_split (R := √(2 * Real.exp 1 * π ^ 2 * n) / g ^ 2)
    (κ := 4 * n / g ^ 2) (ε := ε / 2) (M := M) (by positivity) (by positivity) (by positivity) (by
      rwa [show 4 * n / g ^ 2 / (ε / 2) = 8 * n / (g ^ 2 * ε) by field_simp; ring])
  have h1 : 2 * Real.exp 1 * π ^ 2 * n ≤ g ^ 4 * (L + 1) ^ 2 := by
    rw [← hR2]
    gcongr
  have he : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have hπ : 4 ≤ π ^ 2 := by nlinarith [Real.two_le_pi]
  have hπn : 0 < π ^ 2 * n := by positivity
  have h2 : 2 * π ^ 2 * n ≤ g ^ 4 * (L + 1) ^ 2 := by nlinarith
  have h3 : 8 * (n : ℝ) ≤ g ^ 4 * (L + 1) ^ 2 := by nlinarith
  have hU := CompactQED.groundEnergy_sub_le (Λ := Λ) (w := w) hg hflow hn0 hn h3
  have hZ := groundEnergy_sub_le (Λ := Λ) (N := N) (w := w) hg hflow hn0 hn h2
  have hD := abs_le.1 (abs_groundEnergy_register_sub_le (Λ := Λ) hg hflow hN)
  rw [← hLw] at hU hZ
  have hεU := hw (8 * n / (g ^ 4 * (L + 1) ^ 2)) (by positivity) (by
    rw [div_mul_eq_mul_div, div_le_one (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hπ (by positivity : 0 ≤ Real.exp 1 * n)])
  have hεZ := hw (2 * π ^ 2 * n / (g ^ 4 * (L + 1) ^ 2)) (by positivity) (by
    rw [div_mul_eq_mul_div, div_le_one (by positivity)]
    linarith)
  have hεD : π ^ 2 / 6 * g ^ 2 * (M : ℝ) ^ 4 / N ^ 2 ≤ ε / 2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hE : (0 : ℝ) ≤ Fintype.card E := Nat.cast_nonneg _
  have h4 := mul_le_mul_of_nonneg_left hεU hE
  have h5 := mul_le_mul_of_nonneg_left hεZ hE
  have h6 := mul_le_mul_of_nonneg_left hεD hE
  rw [abs_le]
  constructor <;> linarith [hU.1, hU.2, hZ.1, hZ.2, hD.1, hD.2]

end ZNLimit

end LGT
