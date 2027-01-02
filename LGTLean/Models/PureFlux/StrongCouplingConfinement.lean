/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureFlux.StrongCouplingAbelian
import LGTLean.Models.PureFlux.ZNLimitConfinement
import LGTLean.Gauge.Lattices.HypercubicTorusBridgeless

/-!
# Mass gap and linear confinement of compact QED and the `ℤ_N` theory at strong coupling

The pure Kogut–Susskind Hamiltonians `(g²/2) Σ_e L_e² - (1/g²) Σ_p cos θ_p` of compact QED, with
the flux of every link cut off at `|l_e| ≤ M`, and `-λ Σ_e cos(2π l_e/N) - β Σ_p cos θ_p` of the
`ℤ_N` theory, with no cutoff, on an arbitrary finite lattice whose plaquettes have at most `k` links
and whose links lie in at most `d` plaquettes. At strong coupling both have a unique ground state
without charges, and every link that the Gauss law forces to carry flux costs an energy at least

* `δ = g²/2 - 2 e d / g²` for compact QED, if `4 e d (k + 1) ≤ g⁴`;
* `δ = λ (1 - cos(2π/N)) - 2 e |β| d` for `ℤ_N`, if `2 e |β| d (k + 1) ≤ λ (1 - cos(2π/N))`;
* `δ = 2 g²/π² - 2 e d / g²` for `ℤ_N` with the couplings `λ = g² N²/(4π²)`, `β = 1/g²` of the limit
  `N → ∞`, if `e π² d (k + 1) ≤ g⁴`,

with `e = 2.718…`. The constants do not depend on the size of the lattice, nor on the cutoff `M` or,
in the last case, on `N`. So two static charges `±q`, `q ≠ 0`, at `x ≠ y` have an energy at
least `δ dist(x, y)` above the vacuum: the string tension is at least `δ`. The value at the order
zero in the magnetic term is `g²/2`. On the hypercubic torus `(ℤ_L)^D`, `L ≥ 4`, a nonzero closed
flux occupies at least four links, and the gap of the sector without charges is at least `4 δ`,
against `4 · g²/2 = 2 g²` at order zero.

**Scope restriction (strong coupling, fixed lattice spacing, flux cutoff):** these are statements
at a fixed lattice spacing and at a coupling `g` larger than an explicit constant. They say
nothing about the continuum limit of a theory, which is approached at weak coupling; compact QED in
three space dimensions is known to leave the confining phase there. Compact QED is treated with a
flux cutoff, with bounds uniform in it; `LGTLean/Examples/StrongCouplingUntruncated.lean` removes
the cutoff. See
`docs/paper-gaps/zcr16_strong_coupling_string_tension.tex`.

Source: Zohar, Cirac and Reznik, arXiv:1503.02312v2, lines 1075–1157: the strong-coupling limit,
at the order zero in the magnetic term, with the energy `N g²/2 · C₂` of `N` excited links and the
string tension `(g²/2) C₂`. The theorems here extend it to nonzero magnetic coupling and are not
statements of the source. The method is the expansion about a product vacuum of
`LGTLean/Reduction/ProductVacuum/Gap.lean`, after Yarotsky.

## Main results

* `LGT.StrongCoupling.exists_isConfiningVacuum_hamiltonianKS` — compact QED with a flux cutoff.
* `LGT.StrongCoupling.exists_isConfiningVacuum_hamiltonianZN`,
  `LGT.StrongCoupling.exists_isConfiningVacuum_hamiltonianZN_coupling` — the `ℤ_N` theory.
* `LGT.StrongCoupling.hypercubic_hamiltonianKS`, `LGT.StrongCoupling.hypercubic_hamiltonianZN` —
  the mass gap and linear confinement on the hypercubic torus.
-/

open LGT.Compression LGT.ZNLimit LGT.AbelianFlux Real

noncomputable section

namespace LGT

namespace StrongCoupling

section Lattice

variable {V E P : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype P]
  (Λ : Lattice V E) (plaq : P → Σ x : V, Λ.Path x x)

omit [DecidableEq V] [Fintype V] [Fintype E] [DecidableEq E] in
theorem zero_mem_window [Fintype E] [DecidableEq E] (M : ℕ) : (0 : E → ℤ) ∈ window E M := by
  simp [mem_window]

/-- **Compact QED at strong coupling**, with the fluxes cut off at `|l_e| ≤ M`: if every plaquette
has at most `k` links, every link lies in at most `d` plaquettes and `4 e d (k + 1) ≤ g⁴`, the
Kogut–Susskind Hamiltonian has a unique ground state, without charges, and every link that
the Gauss law forces to carry flux costs at least `g²/2 - 2 e d / g²`. The bound does not depend on
the lattice or on `M`. -/
theorem exists_isConfiningVacuum_hamiltonianKS {g : ℝ} (hg : g ≠ 0) {k d : ℕ} (hk : 1 ≤ k)
    (hplaq : ∀ p, (plaq p).2.links.card ≤ k)
    (hlink : ∀ e, (Finset.univ.filter fun p ↦ e ∈ (plaq p).2.links).card ≤ d)
    (hstrong : 4 * exp 1 * d * (k + 1) ≤ g ^ 4) (M : ℕ) :
    ∃ E₀ Ω, IsConfiningVacuum Λ (window E M) (zero_mem_window M)
      (compress (window E M) (hamiltonianKS Λ plaq g))
      (g ^ 2 / 2 - 2 * exp 1 * d / g ^ 2) E₀ Ω := by
  have hg2 : 0 < g ^ 2 := by positivity
  have habs : |(-((g ^ 2)⁻¹ / 2) : ℝ)| = (g ^ 2)⁻¹ / 2 := by
    rw [abs_neg, abs_of_pos (by positivity)]
  have h := exists_isConfiningVacuum_plaquettes Λ (K := Finset.Icc (-(M : ℤ)) M)
    (S := fun p ↦ (plaq p).2.links) (w := fun p ↦ (plaq p).2.flow) (c := -((g ^ 2)⁻¹ / 2))
    (f := fun a : ℤ ↦ g ^ 2 / 2 * (a : ℝ) ^ 2) (T := hamiltonianKS Λ plaq g) (Δ := g ^ 2 / 2)
    (fun l ↦ by simp only [mem_window, Finset.mem_Icc, abs_le]) (zero_mem_window M) ?_
    (isHermitianKernel_hamiltonianKS Λ plaq g) (by simp) ?_ (by positivity)
    (fun p ↦ (plaq p).2.divergence_flow_loop)
    (fun p e he ↦ (plaq p).2.flow_eq_zero_of_notMem_links he) hplaq hk hlink ?_
  · convert h using 6
    rw [habs]
    ring
  · rw [hamiltonianKS_eq, ← diagEnd_const_mul]
    congr 2
    funext l
    push_cast
    rw [Finset.mul_sum]
  · intro a _ ha
    have h1 : (1 : ℝ) ≤ (a : ℝ) ^ 2 := by
      exact_mod_cast (one_le_sq_iff_one_le_abs a).mpr (Int.one_le_abs ha)
    nlinarith
  · rw [habs]
    have : 4 * exp 1 * ((g ^ 2)⁻¹ / 2) * d * (k + 1) =
        (4 * exp 1 * d * (k + 1)) / (2 * g ^ 2) := by
      field_simp
    rw [this, div_le_div_iff₀ (by positivity) two_pos]
    nlinarith

/-- Every nonzero flux of a `ℤ_N` link has the electric energy of the flux one at least. -/
theorem cos_val_le {N : ℕ} [NeZero N] {a : ZMod N} (ha : a ≠ 0) :
    cos (2 * π / N * a.val) ≤ cos (2 * π / N) := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have h1 : (1 : ℝ) ≤ a.val := by exact_mod_cast ZMod.val_pos.mpr ha
  have h2 : (a.val : ℝ) + 1 ≤ N := by exact_mod_cast ZMod.val_lt a
  have h0 : 0 ≤ 2 * π / N := by positivity
  rcases le_total (a.val : ℝ) (N / 2) with h | h
  · refine cos_le_cos_of_nonneg_of_le_pi h0 ?_ (le_mul_of_one_le_right h0 h1)
    calc 2 * π / N * a.val ≤ 2 * π / N * (N / 2) := mul_le_mul_of_nonneg_left h h0
      _ = π := by field_simp
  · have h3 : cos (2 * π / N * a.val) = cos (2 * π / N * (N - a.val)) := by
      rw [show 2 * π / N * (N - a.val) = 2 * π - 2 * π / N * a.val by field_simp,
        cos_two_pi_sub]
    rw [h3]
    refine cos_le_cos_of_nonneg_of_le_pi h0 ?_ (le_mul_of_one_le_right h0 (by linarith))
    calc 2 * π / N * (N - a.val) ≤ 2 * π / N * (N / 2) :=
          mul_le_mul_of_nonneg_left (by linarith) h0
      _ = π := by field_simp

/-- The `ℤ_N` theory at strong coupling, with any lower bound `Δ` of the electric energy of a link
carrying flux. -/
theorem exists_isConfiningVacuum_hamiltonianZN_of_le {N : ℕ} [NeZero N] {lam β Δ : ℝ} (hΔ : 0 < Δ)
    (hel : ∀ a : ZMod N, a ≠ 0 → Δ ≤ lam * (1 - cos (2 * π / N * a.val))) {k d : ℕ} (hk : 1 ≤ k)
    (hplaq : ∀ p, (plaq p).2.links.card ≤ k)
    (hlink : ∀ e, (Finset.univ.filter fun p ↦ e ∈ (plaq p).2.links).card ≤ d)
    (hstrong : 2 * exp 1 * |β| * d * (k + 1) ≤ Δ) :
    ∃ E₀ Ω, IsConfiningVacuum Λ Finset.univ (Finset.mem_univ (0 : E → ZMod N))
      (compress Finset.univ (hamiltonianZN Λ plaq N lam β)) (Δ - 2 * exp 1 * |β| * d) E₀ Ω := by
  have habs : |(-(β / 2) : ℝ)| = |β| / 2 := by
    rw [abs_neg, abs_div, abs_two]
  have h := exists_isConfiningVacuum_plaquettes Λ (K := (Finset.univ : Finset (ZMod N)))
    (s := Finset.univ) (S := fun p ↦ (plaq p).2.links) (w := fun p ↦ reduce E N (plaq p).2.flow)
    (c := -(β / 2)) (f := fun a : ZMod N ↦ lam * (1 - cos (2 * π / N * a.val)))
    (T := hamiltonianZN Λ plaq N lam β + ((lam * Fintype.card E : ℝ) : ℂ) • 1) (Δ := Δ) (k := k)
    (d := d) (fun l ↦ by simp) (Finset.mem_univ _) ?_
    (isHermitianKernel_hamiltonianZN Λ plaq N lam β _) (by simp) (fun a _ ↦ hel a) hΔ ?_
    (fun p e he ↦ by simp [(plaq p).2.flow_eq_zero_of_notMem_links he]) hplaq hk hlink ?_
  · obtain ⟨E₀, Ω, h⟩ := h
    refine ⟨E₀ - lam * Fintype.card E, Ω, ?_⟩
    convert h.of_add_smul_one using 1
    rw [habs]
    ring
  · rw [hamiltonianZN_eq, add_right_comm, electricZN_add_smul_one]
    simp only [Finset.mul_sum]
  · intro p v
    rw [divergence_reduce, (plaq p).2.divergence_flow_loop, Int.cast_zero]
  · rw [habs]
    linarith

/-- **The `ℤ_N` theory at strong coupling**, `N ≥ 2`, with no truncation: if every plaquette has at
most `k` links, every link lies in at most `d` plaquettes and
`2 e |β| d (k + 1) ≤ λ (1 - cos(2π/N))`, `λ > 0`, the Hamiltonian has a unique ground state, without
charges, and every link that the Gauss law forces to carry flux costs at least
`λ (1 - cos(2π/N)) - 2 e |β| d`. The bound does not depend on the lattice. -/
theorem exists_isConfiningVacuum_hamiltonianZN {N : ℕ} [NeZero N] (hN : 2 ≤ N) {lam β : ℝ}
    (hlam : 0 < lam) {k d : ℕ} (hk : 1 ≤ k) (hplaq : ∀ p, (plaq p).2.links.card ≤ k)
    (hlink : ∀ e, (Finset.univ.filter fun p ↦ e ∈ (plaq p).2.links).card ≤ d)
    (hstrong : 2 * exp 1 * |β| * d * (k + 1) ≤ lam * (1 - cos (2 * π / N))) :
    ∃ E₀ Ω, IsConfiningVacuum Λ Finset.univ (Finset.mem_univ (0 : E → ZMod N))
      (compress Finset.univ (hamiltonianZN Λ plaq N lam β))
      (lam * (1 - cos (2 * π / N)) - 2 * exp 1 * |β| * d) E₀ Ω := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  refine exists_isConfiningVacuum_hamiltonianZN_of_le Λ plaq (mul_pos hlam ?_) (fun a ha ↦ ?_) hk
    hplaq hlink hstrong
  · have h : cos (2 * π / N) < cos 0 := by
      refine cos_lt_cos_of_nonneg_of_le_pi le_rfl ?_ (by positivity)
      rw [div_le_iff₀ (by positivity)]
      nlinarith [pi_pos]
    rw [cos_zero] at h
    linarith
  · exact mul_le_mul_of_nonneg_left (by linarith [cos_val_le ha]) hlam.le

/-- **The `ℤ_N` theory at strong coupling, uniformly in `N`**: with the couplings
`λ = g² N²/(4π²)`, `β = 1/g²` for which the `ℤ_N` theory tends to compact QED, if
`e π² d (k + 1) ≤ g⁴` every link that the Gauss law forces to carry flux costs at least
`2 g²/π² - 2 e d / g²`. The bound does not depend on the lattice or on `N`. -/
theorem exists_isConfiningVacuum_hamiltonianZN_coupling {N : ℕ} [NeZero N] {g : ℝ} (hg : g ≠ 0)
    {k d : ℕ} (hk : 1 ≤ k) (hplaq : ∀ p, (plaq p).2.links.card ≤ k)
    (hlink : ∀ e, (Finset.univ.filter fun p ↦ e ∈ (plaq p).2.links).card ≤ d)
    (hstrong : exp 1 * π ^ 2 * d * (k + 1) ≤ g ^ 4) :
    ∃ E₀ Ω, IsConfiningVacuum Λ Finset.univ (Finset.mem_univ (0 : E → ZMod N))
      (compress Finset.univ (hamiltonianZN Λ plaq N (coupling N g) (g ^ 2)⁻¹))
      (2 * g ^ 2 / π ^ 2 - 2 * exp 1 * d / g ^ 2) E₀ Ω := by
  have hg2 : 0 < g ^ 2 := by positivity
  have habs : |(g ^ 2)⁻¹| = (g ^ 2)⁻¹ := abs_of_pos (by positivity)
  have h := exists_isConfiningVacuum_hamiltonianZN_of_le Λ plaq (N := N) (lam := coupling N g)
    (β := (g ^ 2)⁻¹) (Δ := 2 * g ^ 2 / π ^ 2) (by positivity) (fun a ha ↦ ?_) hk hplaq hlink ?_
  · convert h using 6
    rw [habs]
    ring
  · refine le_trans ?_ (le_coupling_mul_one_sub_cos g a)
    have h0 : a.valMinAbs ≠ 0 := by simpa using ha
    have h1 : (1 : ℝ) ≤ (a.valMinAbs : ℝ) ^ 2 := by
      exact_mod_cast (one_le_sq_iff_one_le_abs _).mpr (Int.one_le_abs h0)
    exact le_mul_of_one_le_right (by positivity) h1
  · rw [habs]
    have : 2 * exp 1 * (g ^ 2)⁻¹ * d * (k + 1) =
        2 * (exp 1 * π ^ 2 * d * (k + 1)) / (π ^ 2 * g ^ 2) := by
      field_simp
    rw [this, div_le_div_iff₀ (by positivity) (by positivity)]
    have := pow_pos pi_pos 2
    nlinarith [mul_le_mul_of_nonneg_left hstrong this.le]

end Lattice

/-! ### The hypercubic torus -/

section Hypercubic

variable {L D : ℕ} [NeZero L]

/-- A nonzero closed flux of the hypercubic torus occupies at least four links for `L ≥ 4`. -/
theorem four_le_card_support_hypercubic (hL : 4 ≤ L) {F : Type*} [AddCommGroup F] [DecidableEq F]
    {l : (Fin D → ZMod L) × Fin D → F} (hl : (hypercubicTorus L D).IsDivergenceFree l)
    (h0 : l ≠ 0) : 4 ≤ (Finset.univ.filter fun e ↦ l e ≠ 0).card :=
  four_le_card_of_isBridgeless_hypercubic hL hl.isBridgeless (Function.ne_iff.mp h0)

/-- **Mass gap and linear confinement of compact QED on the hypercubic torus** `(ℤ_L)^D`, `L ≥ 4`,
with the fluxes cut off at `|l_e| ≤ M`, for `g⁴ ≥ 40 e (D - 1)`. With
`δ = g²/2 - 4 e (D - 1) / g²` there is an energy `E₀` such that

* `E₀` is an energy of the sector without charges, with a one-dimensional eigenspace;
* every other energy of the sector without charges is at least `E₀ + 4 δ`;
* every energy of the sector with static charges `q ≠ 0` at `x` and `-q` at `y ≠ x` is at least
  `E₀ + δ n`, if every path from `x` to `y` has at least `n` links.

Here `δ ≥ (4/5) g²/2 > 0`, and nothing depends on `L` or `M`. At order zero in the magnetic term
`δ = g²/2` (arXiv:1503.02312v2, lines 1106–1157). -/
theorem hypercubic_hamiltonianKS (hL : 4 ≤ L) {g : ℝ} (hg : g ≠ 0)
    (hstrong : 40 * exp 1 * (D - 1 : ℕ) ≤ g ^ 4) (M : ℕ) :
    let δ := g ^ 2 / 2 - 4 * exp 1 * (D - 1 : ℕ) / g ^ 2
    let H := compress (window _ M) (hamiltonianKS (hypercubicTorus L D) (hypercubicSquares L D) g)
    4 / 5 * (g ^ 2 / 2) ≤ δ ∧ ∃ (E₀ : ℝ) (Ω : EuclideanSpace ℂ (window _ M)),
      (Ω ≠ 0 ∧ H Ω = (E₀ : ℂ) • Ω ∧
        (∀ l, Ω l ≠ 0 → (hypercubicTorus L D).IsDivergenceFree l.val) ∧
        ∀ φ, H φ = (E₀ : ℂ) • φ → ∃ c : ℂ, φ = c • Ω) ∧
      (∀ (lam : ℂ) φ, φ ≠ 0 → H φ = lam • φ →
        (∀ l, φ l ≠ 0 → (hypercubicTorus L D).IsDivergenceFree l.val) → lam ≠ E₀ →
          E₀ + 4 * δ ≤ lam.re) ∧
      ∀ (x y : Fin D → ZMod L) (q : ℤ) (n : ℕ), x ≠ y → q ≠ 0 →
        (∀ p : (hypercubicTorus L D).Path x y, n ≤ p.length) →
        ∀ (lam : ℂ) φ, φ ≠ 0 → H φ = lam • φ →
          (∀ l, φ l ≠ 0 →
            (hypercubicTorus L D).divergence l.val = Lattice.pairCharge x y q) →
          E₀ + δ * n ≤ lam.re := by
  have : Fact (1 < L) := ⟨by omega⟩
  have hg2 : 0 < g ^ 2 := by positivity
  intro δ H
  obtain ⟨E₀, Ω, h⟩ := exists_isConfiningVacuum_hamiltonianKS (hypercubicTorus L D)
    (hypercubicSquares L D) hg (k := 4) (d := 2 * (D - 1)) (by norm_num)
    (fun p ↦ (card_links_hypercubicSquares p).le) card_filter_mem_links_hypercubicSquares_le
    (by push_cast; linarith) M
  have hδ : g ^ 2 / 2 - 2 * exp 1 * (2 * (D - 1) : ℕ) / g ^ 2 = δ := by
    simp only [δ]
    push_cast
    ring
  rw [hδ] at h
  refine ⟨?_, E₀, Ω, ⟨?_, h.apply_eq, h.isDivergenceFree, fun φ hφ ↦ ⟨_, h.eq_smul φ hφ⟩⟩, ?_, ?_⟩
  · have : 4 * exp 1 * (D - 1 : ℕ) / g ^ 2 ≤ g ^ 2 / 10 := by
      rw [div_le_div_iff₀ hg2 (by norm_num)]
      linarith
    simp only [δ]
    linarith
  · rintro rfl
    simpa using h.apply_zero
  · intro lam φ hφ hlam hq hne
    have := h.mass_gap (n := 4)
      (fun l _ hl h0 ↦ four_le_card_support_hypercubic hL hl h0) hφ hlam hq hne
    push_cast at this
    linarith
  · exact fun x y q n hxy hq hn lam φ hφ hlam hc ↦ h.linear_confinement hxy hq hn hφ hlam hc

/-- **Mass gap and linear confinement of the `ℤ_N` theory on the hypercubic torus** `(ℤ_L)^D`,
`L ≥ 4`, `N ≥ 2`, with no truncation, for `λ (1 - cos(2π/N)) ≥ 20 e |β| (D - 1)`, `λ > 0`: the
statements of `LGT.StrongCoupling.hypercubic_hamiltonianKS` with
`δ = λ (1 - cos(2π/N)) - 4 e |β| (D - 1)`, for fluxes and static charges in `ℤ_N`. -/
theorem hypercubic_hamiltonianZN (hL : 4 ≤ L) {N : ℕ} [NeZero N] (hN : 2 ≤ N) {lam β : ℝ}
    (hlam : 0 < lam)
    (hstrong : 20 * exp 1 * |β| * (D - 1 : ℕ) ≤ lam * (1 - cos (2 * π / N))) :
    let δ := lam * (1 - cos (2 * π / N)) - 4 * exp 1 * |β| * (D - 1 : ℕ)
    let H := compress Finset.univ
      (hamiltonianZN (hypercubicTorus L D) (hypercubicSquares L D) N lam β)
    4 / 5 * (lam * (1 - cos (2 * π / N))) ≤ δ ∧
    ∃ (E₀ : ℝ) (Ω : EuclideanSpace ℂ
        (Finset.univ : Finset ((Fin D → ZMod L) × Fin D → ZMod N))),
      (Ω ≠ 0 ∧ H Ω = (E₀ : ℂ) • Ω ∧
        (∀ l, Ω l ≠ 0 → (hypercubicTorus L D).IsDivergenceFree l.val) ∧
        ∀ φ, H φ = (E₀ : ℂ) • φ → ∃ c : ℂ, φ = c • Ω) ∧
      (∀ (μ : ℂ) φ, φ ≠ 0 → H φ = μ • φ →
        (∀ l, φ l ≠ 0 → (hypercubicTorus L D).IsDivergenceFree l.val) → μ ≠ E₀ →
          E₀ + 4 * δ ≤ μ.re) ∧
      ∀ (x y : Fin D → ZMod L) (q : ZMod N) (n : ℕ), x ≠ y → q ≠ 0 →
        (∀ p : (hypercubicTorus L D).Path x y, n ≤ p.length) →
        ∀ (μ : ℂ) φ, φ ≠ 0 → H φ = μ • φ →
          (∀ l, φ l ≠ 0 →
            (hypercubicTorus L D).divergence l.val = Lattice.pairCharge x y q) →
          E₀ + δ * n ≤ μ.re := by
  have : Fact (1 < L) := ⟨by omega⟩
  intro δ H
  obtain ⟨E₀, Ω, h⟩ := exists_isConfiningVacuum_hamiltonianZN (hypercubicTorus L D)
    (hypercubicSquares L D) hN hlam (β := β) (k := 4) (d := 2 * (D - 1)) (by norm_num)
    (fun p ↦ (card_links_hypercubicSquares p).le) card_filter_mem_links_hypercubicSquares_le
    (by push_cast; linarith)
  have hδ : lam * (1 - cos (2 * π / N)) - 2 * exp 1 * |β| * (2 * (D - 1) : ℕ) = δ := by
    simp only [δ]
    push_cast
    ring
  rw [hδ] at h
  refine ⟨by simp only [δ]; linarith, E₀, Ω,
    ⟨?_, h.apply_eq, h.isDivergenceFree, fun φ hφ ↦ ⟨_, h.eq_smul φ hφ⟩⟩, ?_, ?_⟩
  · rintro rfl
    simpa using h.apply_zero
  · intro μ φ hφ hμ hq hne
    have := h.mass_gap (n := 4)
      (fun l _ hl h0 ↦ four_le_card_support_hypercubic hL hl h0) hφ hμ hq hne
    push_cast at this
    linarith
  · exact fun x y q n hxy hq hn μ φ hφ hμ hc ↦ h.linear_confinement hxy hq hn hφ hμ hc

end Hypercubic

end StrongCoupling

end LGT

end
