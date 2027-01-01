/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LGTLean.Examples.StrongCouplingU1Spectrum
import LGTLean.Net.CutoffHeight

/-!
# The flux cutoff of compact QED: convergence of the spectrum

Truncated link models of compact QED keep the states with `|E_e| ≤ M` on every link. This file
compares the spectrum of the truncated Kogut–Susskind Hamiltonian with that of the untruncated one,
at every coupling `g ≠ 0`, on every set `S` of fluxes that the Hamiltonian preserves, in particular
on the fluxes with prescribed static charges.

With `v = |P| / g²`, a bound on the magnetic term, and `μ_k`, `μ_k(M)` the min–max values, which are
the eigenvalues in increasing order (`LGT.StrongCoupling.exists_hilbertBasis_minMaxValue`):

* `minMaxValue_window_anti`, `minMaxValue_le_window`: `μ_k(M)` decreases in `M` and is at least
  `μ_k`;
* `tendsto_minMaxValue_window`, `tendsto_gap_window`: `μ_k(M) → μ_k`, and the gap converges;
* `minMaxValue_window_le`: `μ_k(M) ≤ μ_k + v² / ((g²/2) (M + 1)² - v - μ_k)`;
* `minMaxValue_window_le_prod`: if every plaquette passes at most once through every link,
  `μ_k(M) ≤ μ_k + (v ∏_{m ≤ j < M} v / Δ_j)² / Δ_M` with `Δ_j = (g²/2) (j + 1)² - v - μ_k`, so the
  error is of the order `(2 v / g²)^{2 M} / (M!)⁴` up to a power of `M`;
* `tendsto_pow_mul_gap_window`: in that case the gap converges faster than every geometric sequence;
* `minMaxValue_window_add_le_of_isConfiningVacuum`,
  `minMaxValue_window_pairCharge_of_isConfiningVacuum`: at strong coupling the mass gap and linear
  confinement hold with the same constants at every cutoff `M`;
* `hypercubic_gap_window`: all of this on the hypercubic torus.

The constants `v` and `μ_k` are extensive, so the number `M` required for a given error grows with
the lattice, like the square root of the number of plaquettes; the bounds at strong
coupling do not depend on the lattice.
-/

open LGT.Compression LGT.ZNLimit LGT.AbelianFlux LGT.PureFlux ManyBody Real Filter
open scoped Topology

noncomputable section

namespace LGT

namespace StrongCoupling

variable {V E P : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype P]
  {Λ : Lattice V E} {plaq : P → Σ x : V, Λ.Path x x} {g : ℝ} {S : Set (E → ℤ)}

/-! ### The cutoff in terms of the largest flux -/

/-- The largest absolute value of the flux of a link. -/
def maxFlux (l : E → ℤ) : ℕ :=
  Finset.univ.sup fun e ↦ (l e).natAbs

theorem maxFlux_le_iff {l : E → ℤ} {M : ℕ} : maxFlux l ≤ M ↔ l ∈ window E M := by
  simp only [maxFlux, Finset.sup_le_iff, mem_window, Int.abs_eq_natAbs]
  refine ⟨fun h e ↦ ?_, fun h e _ ↦ ?_⟩
  · have := h e (Finset.mem_univ e); omega
  · have := h e; omega

theorem supported_inter_window (S : Set (E → ℤ)) (M : ℕ) :
    Finsupp.supported ℂ ℂ (S ∩ window E M) =
      Finsupp.supported ℂ ℂ S ⊓ cutoffSpan (fluxBasis ℤ E) fun l ↦ maxFlux l ≤ M := by
  rw [Finsupp.supported_inter]
  congr 1
  ext x
  rw [mem_cutoffSpan, Finsupp.mem_supported]
  exact ⟨fun h l hl ↦ maxFlux_le_iff.2 (h (Finsupp.mem_support_iff.2 hl)),
    fun h l hl ↦ maxFlux_le_iff.1 (h l (Finsupp.mem_support_iff.1 hl))⟩

theorem minMaxBounds_inter_window (H : Module.End ℂ ((E → ℤ) →₀ ℂ)) (S : Set (E → ℤ)) (M k : ℕ) :
    minMaxBounds H (S ∩ window E M) k = minMaxBoundsOn (fluxBasis ℤ E) H
      (Finsupp.supported ℂ ℂ S ⊓ cutoffSpan (fluxBasis ℤ E) fun l ↦ maxFlux l ≤ M) k := by
  rw [minMaxBounds_eq_minMaxBoundsOn, supported_inter_window]

theorem minMaxValue_inter_window (H : Module.End ℂ ((E → ℤ) →₀ ℂ)) (S : Set (E → ℤ)) (M k : ℕ) :
    minMaxValue H (S ∩ window E M) k = minMaxValueOn (fluxBasis ℤ E) H
      (Finsupp.supported ℂ ℂ S ⊓ cutoffSpan (fluxBasis ℤ E) fun l ↦ maxFlux l ≤ M) k := by
  rw [minMaxValue, minMaxBounds_inter_window, minMaxValueOn]

omit [DecidableEq E] in
theorem minMaxValue_eq_minMaxValueOn (H : Module.End ℂ ((E → ℤ) →₀ ℂ)) (S : Set (E → ℤ)) (k : ℕ) :
    minMaxValue H S k = minMaxValueOn (fluxBasis ℤ E) H (Finsupp.supported ℂ ℂ S) k := by
  rw [minMaxValue, minMaxBounds_eq_minMaxBoundsOn, minMaxValueOn]

omit [Fintype E] [DecidableEq E] in
theorem cutoffEnd_mem_supported (p : (E → ℤ) → Prop) [DecidablePred p] :
    ∀ x ∈ Finsupp.supported ℂ ℂ S, cutoffEnd (fluxBasis ℤ E) p x ∈ Finsupp.supported ℂ ℂ S :=
  fun x hx ↦ (Finsupp.mem_supported (M := ℂ) ℂ _).2 fun l hl ↦
    (Finsupp.mem_supported (M := ℂ) ℂ _).1 hx <| Finsupp.mem_support_iff.2 fun h ↦
      Finsupp.mem_support_iff.1 hl <| by
        have := repr_cutoffEnd (b := fluxBasis ℤ E) (p := p) x l
        exact this.trans (by rw [show (fluxBasis ℤ E).repr x l = 0 from h, ite_self])

omit [DecidableEq E] in
/-- Outside the cutoff `M` the electric energy is at least `(g²/2) (M + 1)²`. -/
theorem le_electricEnergy_of_lt_maxFlux {M : ℕ} {l : E → ℤ} (h : M < maxFlux l) :
    g ^ 2 / 2 * ((M : ℝ) + 1) ^ 2 ≤ ∑ e, g ^ 2 / 2 * (l e : ℝ) ^ 2 := by
  obtain ⟨e, -, he⟩ := (Finset.lt_sup_iff (f := fun e ↦ (l e).natAbs)).1 h
  have h1 : (M : ℝ) + 1 ≤ |(l e : ℝ)| := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs]
    exact_mod_cast he
  refine le_trans ?_ (Finset.single_le_sum (f := fun e ↦ g ^ 2 / 2 * (l e : ℝ) ^ 2)
    (fun e _ ↦ by positivity) (Finset.mem_univ e))
  rw [← sq_abs (l e : ℝ)]
  gcongr

theorem sum_magnetic_norm : ∑ _p : P, 2 * ‖((-((g ^ 2)⁻¹ / 2) : ℝ) : ℂ)‖ =
    Fintype.card P / g ^ 2 := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity), Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  ring

/-! ### Monotonicity, convergence and the error -/

section Convergence

theorem bddBelow_minMaxBounds_hamiltonianKS (S : Set (E → ℤ)) (k : ℕ) :
    BddBelow (minMaxBounds (hamiltonianKS Λ plaq g) S k) :=
  ⟨_, fun _ he ↦ neg_le_of_mem_minMaxBounds_hamiltonianKS Λ plaq he⟩

/-- **The truncated eigenvalues are at least the eigenvalues.** -/
theorem minMaxValue_le_window {M k : ℕ}
    (hne : (minMaxBounds (hamiltonianKS Λ plaq g) (S ∩ window E M) k).Nonempty) :
    minMaxValue (hamiltonianKS Λ plaq g) S k ≤
      minMaxValue (hamiltonianKS Λ plaq g) (S ∩ window E M) k := by
  rw [minMaxValue_inter_window, minMaxValue_eq_minMaxValueOn]
  rw [minMaxBounds_inter_window] at hne
  exact minMaxValueOn_le_cutoff (minMaxBounds_eq_minMaxBoundsOn (hamiltonianKS Λ plaq g) S k ▸
    bddBelow_minMaxBounds_hamiltonianKS S k) hne

/-- **The truncated eigenvalues decrease when the cutoff is raised.** -/
theorem minMaxValue_window_anti {M M' k : ℕ} (hM : M ≤ M')
    (hne : (minMaxBounds (hamiltonianKS Λ plaq g) (S ∩ window E M) k).Nonempty) :
    minMaxValue (hamiltonianKS Λ plaq g) (S ∩ window E M') k ≤
      minMaxValue (hamiltonianKS Λ plaq g) (S ∩ window E M) k := by
  rw [minMaxValue_inter_window, minMaxValue_inter_window]
  rw [minMaxBounds_inter_window] at hne
  exact minMaxValueOn_cutoff_anti (minMaxBounds_eq_minMaxBoundsOn (hamiltonianKS Λ plaq g) S k ▸
    bddBelow_minMaxBounds_hamiltonianKS S k) (fun _ h ↦ h.trans hM) hne

variable (Λ plaq g S) in
/-- **The spectrum of truncated compact QED converges to that of compact QED** at every coupling, on
every set of fluxes. -/
theorem tendsto_minMaxValue_window (k : ℕ) :
    Tendsto (fun M : ℕ ↦ minMaxValue (hamiltonianKS Λ plaq g) (S ∩ window E M) k) atTop
      (𝓝 (minMaxValue (hamiltonianKS Λ plaq g) S k)) := by
  simp only [minMaxValue_inter_window]
  rw [minMaxValue_eq_minMaxValueOn]
  exact tendsto_minMaxValueOn_cutoff (minMaxBounds_eq_minMaxBoundsOn (hamiltonianKS Λ plaq g) S k ▸
    bddBelow_minMaxBounds_hamiltonianKS S k) fun l ↦ eventually_ge_atTop (maxFlux l)

variable (Λ plaq g S) in
/-- **The gap of truncated compact QED converges to the gap of compact QED**, at every coupling. -/
theorem tendsto_gap_window :
    Tendsto (fun M : ℕ ↦ minMaxValue (hamiltonianKS Λ plaq g) (S ∩ window E M) 1 -
        minMaxValue (hamiltonianKS Λ plaq g) (S ∩ window E M) 0) atTop
      (𝓝 (minMaxValue (hamiltonianKS Λ plaq g) S 1 - minMaxValue (hamiltonianKS Λ plaq g) S 0)) :=
  (tendsto_minMaxValue_window Λ plaq g S 1).sub (tendsto_minMaxValue_window Λ plaq g S 0)

/-- **The error of the flux cutoff**: with `v = |P| / g²`, if `(g²/2) (M + 1)² > v + μ_k`, the
`k`-th eigenvalue at the cutoff `M` is at most `μ_k + v² / ((g²/2) (M + 1)² - v - μ_k)`. -/
theorem minMaxValue_window_le {M k : ℕ}
    (hne : (minMaxBounds (hamiltonianKS Λ plaq g) S k).Nonempty)
    (hM : Fintype.card P / g ^ 2 + minMaxValue (hamiltonianKS Λ plaq g) S k <
      g ^ 2 / 2 * ((M : ℝ) + 1) ^ 2) :
    minMaxValue (hamiltonianKS Λ plaq g) (S ∩ window E M) k ≤
      minMaxValue (hamiltonianKS Λ plaq g) S k + (Fintype.card P / g ^ 2) ^ 2 /
        (g ^ 2 / 2 * ((M : ℝ) + 1) ^ 2 - Fintype.card P / g ^ 2 -
          minMaxValue (hamiltonianKS Λ plaq g) S k) := by
  have key := (isDiagonalAddTerms_hamiltonianKS Λ plaq g).minMaxValueOn_cutoff_le (m := 0)
    (fun l ↦ by positivity) (p := fun l ↦ maxFlux l ≤ M)
    (fun l hl ↦ le_electricEnergy_of_lt_maxFlux (not_le.1 hl))
    (cutoffEnd_mem_supported (S := S) _) (k := k)
    (minMaxBounds_eq_minMaxBoundsOn (hamiltonianKS Λ plaq g) S k ▸ hne)
  rw [← minMaxValue_inter_window, ← minMaxValue_eq_minMaxValueOn, sum_magnetic_norm] at key
  exact key hM

omit [Fintype V] [DecidableEq V] in
/-- The largest flux is a height for plaquettes that pass at most once through every link. -/
theorem isHeight_maxFlux (hflow : ∀ p e, |(plaq p).2.flow e| ≤ 1) :
    IsHeight (fluxBasis ℤ E) (loopTerm 1 Λ plaq fun _ ↦ ((-((g ^ 2)⁻¹ / 2) : ℝ) : ℂ)) maxFlux
      Finset.univ :=
  IsHeight.sup fun e ↦ PureFlux.isHeight (1 : ℤ) Λ plaq _ (η := Int.natAbs)
    (fun l ↦ by omega) (fun l ↦ by omega) hflow e

/-- **The improved error of the flux cutoff.** If every plaquette passes at most once through every
link, then with `v = |P| / g²` and `Δ_j = (g²/2) (j + 1)² - v - μ_k` the `k`-th eigenvalue at the
cutoff `M` is at most `μ_k + (v ∏_{m ≤ j < M} v / Δ_j)² / Δ_M`, for every `m ≤ M` with
`Δ_j > v` for `j ≥ m`. -/
theorem minMaxValue_window_le_prod (hg : g ≠ 0) (hS : PreservesFluxes Λ plaq g S)
    (hflow : ∀ p e, |(plaq p).2.flow e| ≤ 1) {m M k : ℕ} (hmM : m ≤ M)
    (hne : (minMaxBounds (hamiltonianKS Λ plaq g) S k).Nonempty)
    (hm : 2 * (Fintype.card P / g ^ 2) + minMaxValue (hamiltonianKS Λ plaq g) S k <
      g ^ 2 / 2 * ((m : ℝ) + 1) ^ 2) :
    let v := Fintype.card P / g ^ 2
    let μ := minMaxValue (hamiltonianKS Λ plaq g) S k
    let Δ := fun j : ℕ ↦ g ^ 2 / 2 * ((j : ℝ) + 1) ^ 2 - v - μ
    minMaxValue (hamiltonianKS Λ plaq g) (S ∩ window E M) k ≤
      μ + (v * ∏ j ∈ Finset.Ico m M, v / Δ j) ^ 2 / Δ M := by
  intro v μ Δ
  have key := (isDiagonalAddTerms_hamiltonianKS Λ plaq g).minMaxValueOn_cutoff_le_prod
    (isHeight_maxFlux hflow) (finite_electricEnergy_le hg) (hamiltonianKS_mem_supported hS)
    (sum_loopTerm_mem_supported hS) (Λ := fun j ↦ g ^ 2 / 2 * ((j : ℝ) + 1) ^ 2)
    (fun _ _ ↦ le_electricEnergy_of_lt_maxFlux) hmM (cutoffEnd_mem_supported (S := S) _) (k := k)
    (minMaxBounds_eq_minMaxBoundsOn (hamiltonianKS Λ plaq g) S k ▸ hne)
  rw [← minMaxValue_inter_window, ← minMaxValue_eq_minMaxValueOn, sum_magnetic_norm] at key
  refine key fun j hj ↦ ?_
  have h1 : (m : ℝ) ≤ j := by exact_mod_cast (Finset.mem_Icc.1 hj).1
  refine lt_of_eq_of_lt (by ring) (hm.trans_le ?_)
  gcongr

/-- **The gap of truncated compact QED converges faster than every geometric sequence** in the
cutoff, at every coupling, if every plaquette passes at most once through every link. -/
theorem tendsto_pow_mul_gap_window (hg : g ≠ 0) (hS : PreservesFluxes Λ plaq g S)
    (hflow : ∀ p e, |(plaq p).2.flow e| ≤ 1) (ρ : ℝ) :
    Tendsto (fun M : ℕ ↦ ρ ^ M *
      ((minMaxValue (hamiltonianKS Λ plaq g) (S ∩ window E M) 1 -
          minMaxValue (hamiltonianKS Λ plaq g) (S ∩ window E M) 0) -
        (minMaxValue (hamiltonianKS Λ plaq g) S 1 - minMaxValue (hamiltonianKS Λ plaq g) S 0)))
      atTop (𝓝 0) := by
  simp only [minMaxValue_inter_window, minMaxValue_eq_minMaxValueOn _ S]
  refine (isDiagonalAddTerms_hamiltonianKS Λ plaq g).tendsto_pow_mul_gap_sub
    (isHeight_maxFlux hflow) (finite_electricEnergy_le hg) (hamiltonianKS_mem_supported hS)
    (sum_loopTerm_mem_supported hS) (Λ := fun j ↦ g ^ 2 / 2 * ((j : ℝ) + 1) ^ 2)
    (fun _ _ ↦ le_electricEnergy_of_lt_maxFlux) ?_ (fun _ ↦ cutoffEnd_mem_supported (S := S) _)
    0 1 ρ
  have hg2 : 0 < g ^ 2 / 2 := by positivity
  exact ((tendsto_pow_atTop two_ne_zero).comp
    (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)).const_mul_atTop hg2

end Convergence

/-! ### Strong coupling at every cutoff -/

section Strong

variable {δ E₀ : ℝ} {M : ℕ} {Ω : EuclideanSpace ℂ (window E M)}

/-- **A Rayleigh bound of a truncated sector gives eigenvectors at the same cutoff**: `k + 1`
linearly independent eigenvectors with divergence `q` and energies at most `e`. -/
theorem exists_eigenvectors_of_mem_minMaxBounds_window {q : V → ℤ} {k : ℕ} {e : ℝ}
    (he : e ∈ minMaxBounds (hamiltonianKS Λ plaq g) (fluxSector Λ q ∩ window E M) k) :
    ∃ v : Fin (k + 1) → EuclideanSpace ℂ (window E M), LinearIndependent ℂ v ∧
      ∀ i, (∀ l, v i l ≠ 0 → Λ.divergence l.val = q) ∧
        ∃ μ : ℝ, compress (window E M) (hamiltonianKS Λ plaq g) (v i) = (μ : ℂ) • v i ∧ μ ≤ e := by
  obtain ⟨s, W, hs, hW, hb⟩ := he
  set t := (window E M).filter fun l ↦ Λ.divergence l = q
  have hts : t ⊆ window E M := Finset.filter_subset _ _
  have hst : (s : Set (E → ℤ)) ⊆ t := fun l hl ↦
    Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨(hs hl).2, (hs hl).1⟩)
  obtain ⟨v, hv, hμ⟩ := exists_eigenvectors_of_mem_minMaxBounds (t := t)
    (isHermitianKernel_hamiltonianKS Λ plaq g) ⟨s, W, hst, hW, hb⟩
  have hinj : Function.Injective (embedAlong id t (window E M)) :=
    embedAlong_injective (fun c hc ↦ hts hc) (Set.injOn_id _)
  refine ⟨fun i ↦ embedAlong id t (window E M) (v i),
    hv.linearIndependent.map' _ (LinearMap.ker_eq_bot.mpr hinj), fun i ↦ ⟨fun l hl ↦ ?_, ?_⟩⟩
  · rw [embedAlong_id_apply] at hl
    split_ifs at hl with h
    · exact (Finset.mem_filter.mp h).2
    · exact absurd rfl hl
  · obtain ⟨μ, h1, h2⟩ := hμ i
    exact ⟨μ, compress_embedAlong_sector (divergence_eq_of_hamiltonianKS Λ plaq) h1, h2⟩

variable (hΩ : IsConfiningVacuum Λ (window E M) (zero_mem_window M)
  (compress (window E M) (hamiltonianKS Λ plaq g)) δ E₀ Ω)

include hΩ

/-- The ground state energy with a cutoff is at least the lowest min–max value at this cutoff. -/
theorem minMaxValue_window_le_of_isConfiningVacuum :
    minMaxValue (hamiltonianKS Λ plaq g) (fluxSector Λ 0 ∩ window E M) 0 ≤ E₀ := by
  refine csInf_le (bddBelow_minMaxBounds_hamiltonianKS _ _) ?_
  set t := (window E M).filter fun l ↦ Λ.divergence l = 0
  have hts : ∀ c ∈ t, id c ∈ window E M := fun c hc ↦ Finset.filter_subset _ _ hc
  set x := restrictAlong id t (window E M) Ω
  have hx : embedAlong id t (window E M) x = Ω := by
    ext l
    rw [embedAlong_restrictAlong_apply hts (Set.injOn_id _), Finset.image_id]
    refine ite_eq_left_iff.mpr fun hl ↦ ?_
    by_contra h0
    exact hl (Finset.mem_filter.mpr
      ⟨l.property, funext (hΩ.isDivergenceFree l (Ne.symm h0))⟩)
  have hx0 : x ≠ 0 := fun h0 ↦ by
    have := hΩ.apply_zero
    rw [← hx, h0, map_zero] at this
    simp at this
  refine ⟨t, Submodule.span ℂ {x}, fun l hl ↦ ⟨(Finset.mem_filter.mp hl).2,
    (Finset.mem_filter.mp hl).1⟩, finrank_span_singleton hx0, fun y hy ↦ ?_⟩
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
  rw [compress_eq_compressAlong, ← inner_embedAlong_compress hts,
    ← norm_embedAlong hts (Set.injOn_id _), map_smul, hx, map_smul, hΩ.apply_eq, smul_comm c,
    inner_smul_right, inner_self_eq_norm_sq_to_K]
  change ((E₀ : ℂ) * ((‖c • Ω‖ : ℝ) : ℂ) ^ 2).re ≤ _
  rw [← Complex.ofReal_pow, Complex.re_ofReal_mul, Complex.ofReal_re]

/-- The mass gap at a cutoff in terms of min–max values. -/
theorem minMaxValue_window_add_le_of_isConfiningVacuum {n : ℕ}
    (hn : ∀ l : E → ℤ, Λ.IsDivergenceFree l → l ≠ 0 →
      n ≤ (Finset.univ.filter fun e ↦ l e ≠ 0).card)
    (hne : ∃ l ∈ window E M, Λ.IsDivergenceFree l ∧ l ≠ 0) :
    minMaxValue (hamiltonianKS Λ plaq g) (fluxSector Λ 0 ∩ window E M) 0 + δ * n ≤
      minMaxValue (hamiltonianKS Λ plaq g) (fluxSector Λ 0 ∩ window E M) 1 := by
  refine le_csInf ?_ fun e he ↦ ?_
  · obtain ⟨l, hlM, hl, hl0⟩ := hne
    refine minMaxBounds_nonempty _ (s := {0, l}) ?_ (by rw [Finset.card_pair hl0.symm])
    rw [Finset.coe_pair, Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨⟨funext fun v ↦ by simp [Lattice.divergence], zero_mem_window M⟩, funext hl, hlM⟩
  · obtain ⟨v, hv, hvi⟩ := exists_eigenvectors_of_mem_minMaxBounds_window he
    have h2 := minMaxValue_window_le_of_isConfiningVacuum hΩ
    -- Two independent eigenvectors are not both ground states.
    obtain ⟨i, hi⟩ : ∃ i, ¬ ∃ c : ℂ, v i = c • Ω := by
      by_contra! hall
      obtain ⟨a, ha⟩ := hall 0
      obtain ⟨b, hb⟩ := hall 1
      have h3 := Fintype.linearIndependent_iff.mp hv ![b, -a] (by
        rw [Fin.sum_univ_two, ha, hb]
        simp [smul_smul, mul_comm]) 1
      have h4 : a = 0 := by simpa using h3
      exact hv.ne_zero 0 (by rw [ha, h4, zero_smul])
    obtain ⟨hdiv, μ, hμ, hμe⟩ := hvi i
    have h1 := hΩ.mass_gap (fun l _ ↦ hn l) (hv.ne_zero i) hμ
      (fun l hl v ↦ congrFun (hdiv l hl) v)
      fun h' ↦ hi ⟨_, hΩ.eq_smul _ (by rw [hμ, h'])⟩
    rw [Complex.ofReal_re] at h1
    linarith

/-- Linear confinement at a cutoff in terms of min–max values. -/
theorem minMaxValue_window_pairCharge_of_isConfiningVacuum {x y : V} (hxy : x ≠ y) {q : ℤ}
    (hq : q ≠ 0) {n : ℕ} (hn : ∀ p : Λ.Path x y, n ≤ p.length)
    (hne : (fluxSector Λ (Lattice.pairCharge x y q) ∩ window E M).Nonempty) :
    minMaxValue (hamiltonianKS Λ plaq g) (fluxSector Λ 0 ∩ window E M) 0 + δ * n ≤
      minMaxValue (hamiltonianKS Λ plaq g)
        (fluxSector Λ (Lattice.pairCharge x y q) ∩ window E M) 0 := by
  refine le_csInf ?_ fun e he ↦ ?_
  · obtain ⟨l, hl⟩ := hne
    exact minMaxBounds_nonempty _ (s := {l}) (by rwa [Finset.coe_singleton,
      Set.singleton_subset_iff]) (by simp)
  · obtain ⟨v, hv, hvi⟩ := exists_eigenvectors_of_mem_minMaxBounds_window he
    obtain ⟨hdiv, μ, hμ, hμe⟩ := hvi 0
    have h1 := hΩ.linear_confinement hxy hq hn (hv.ne_zero 0) hμ hdiv
    have h2 := minMaxValue_window_le_of_isConfiningVacuum hΩ
    rw [Complex.ofReal_re] at h1
    linarith

end Strong

/-- The plaquettes of the hypercubic torus pass at most once through every link. -/
theorem abs_flow_hypercubicSquares_le {L D : ℕ} [Fact (1 < L)]
    (p : (Fin D → ZMod L) × {μν : Fin D × Fin D // μν.1 < μν.2}) (e : (Fin D → ZMod L) × Fin D) :
    |(hypercubicSquares L D p).2.flow e| ≤ 1 := by
  have hμν := p.2.property.ne
  have h1 : ∀ {a b : (Fin D → ZMod L) × Fin D}, a.2 ≠ b.2 →
      0 ≤ (Pi.single a 1 + Pi.single b 1 : (Fin D → ZMod L) × Fin D → ℤ) e ∧
        (Pi.single a 1 + Pi.single b 1 : (Fin D → ZMod L) × Fin D → ℤ) e ≤ 1 := fun {a b} hab ↦ by
    simp only [Pi.add_apply, Pi.single_apply]
    split_ifs with h2 h3
    · exact absurd (congrArg Prod.snd (h2.symm.trans h3)) hab
    all_goals norm_num
  change |(hypercubicPlaquette p.1 p.2.val.1 p.2.val.2).flow e| ≤ 1
  rw [flow_hypercubicPlaquette, sub_sub, Pi.sub_apply, abs_le]
  have h2 := h1 (a := (p.1, p.2.val.1)) (b := (p.1 + Pi.single p.2.val.1 1, p.2.val.2)) hμν
  have h3 := h1 (a := (p.1 + Pi.single p.2.val.2 1, p.2.val.1)) (b := (p.1, p.2.val.2)) hμν
  constructor <;> linarith [h2.1, h2.2, h3.1, h3.2]

/-- **Truncated and untruncated compact QED on the hypercubic torus** `(ℤ_L)^D`, `L ≥ 4`, `D ≥ 1`.
Let `E_k(M)` be the eigenvalues, in increasing order, of the Kogut–Susskind Hamiltonian on the
fluxes without charges and with `|E_e| ≤ M`, and `E_k` those without a cutoff.

* At every coupling `g ≠ 0`, `E_1(M) - E_0(M)` tends to `E_1 - E_0`, faster than every geometric
  sequence.
* For `g⁴ ≥ 40 e (D - 1)` all these gaps, for every `M ≥ 1`, and the gap without a cutoff are at
  least `4 δ` with `δ = g²/2 - 4 e (D - 1) / g² ≥ (4/5) g²/2`.

The lattice spacing is fixed; this is not a statement about the continuum theory. -/
theorem hypercubic_gap_window {L D : ℕ} [NeZero L] (hL : 4 ≤ L) (hD : 1 ≤ D) {g : ℝ} (hg : g ≠ 0) :
    let H := hamiltonianKS (hypercubicTorus L D) (hypercubicSquares L D) g
    let S := fluxSector (hypercubicTorus L D) 0
    let gap := minMaxValue H S 1 - minMaxValue H S 0
    let W := fun M : ℕ ↦ S ∩ window ((Fin D → ZMod L) × Fin D) M
    let gapM := fun M : ℕ ↦ minMaxValue H (W M) 1 - minMaxValue H (W M) 0
    Tendsto gapM atTop (𝓝 gap) ∧
      (∀ ρ : ℝ, Tendsto (fun M ↦ ρ ^ M * (gapM M - gap)) atTop (𝓝 0)) ∧
      (40 * exp 1 * (D - 1 : ℕ) ≤ g ^ 4 →
        let δ := g ^ 2 / 2 - 4 * exp 1 * (D - 1 : ℕ) / g ^ 2
        4 / 5 * (g ^ 2 / 2) ≤ δ ∧ 4 * δ ≤ gap ∧ ∀ M, 1 ≤ M → 4 * δ ≤ gapM M) := by
  intro H S gap W gapM
  have : Fact (1 < L) := ⟨by omega⟩
  refine ⟨tendsto_gap_window _ _ g S, fun ρ ↦ tendsto_pow_mul_gap_window hg
    (preservesFluxes_fluxSector 0) (fun p e ↦ ?_) ρ, fun hstrong ↦ ?_⟩
  · exact abs_flow_hypercubicSquares_le p e
  intro δ
  obtain ⟨h1, -, h2, -⟩ := hypercubic_untruncated hL hD hg hstrong
  refine ⟨h1, le_sub_iff_add_le'.2 h2, fun M hM ↦ le_sub_iff_add_le'.2 ?_⟩
  have hs : 4 * exp 1 * (2 * (D - 1) : ℕ) * ((4 : ℕ) + 1) ≤ g ^ 4 := by push_cast; linarith
  obtain ⟨E₀, Ω, hΩ⟩ := exists_isConfiningVacuum_hamiltonianKS (hypercubicTorus L D)
    (hypercubicSquares L D) hg (k := 4) (d := 2 * (D - 1)) (by norm_num)
    (fun p ↦ (card_links_hypercubicSquares p).le) card_filter_mem_links_hypercubicSquares_le hs M
  have hδ : g ^ 2 / 2 - 2 * exp 1 * (2 * (D - 1) : ℕ) / g ^ 2 = δ := by
    simp only [δ]
    push_cast
    ring
  rw [hδ] at hΩ
  have h := minMaxValue_window_add_le_of_isConfiningVacuum hΩ (n := 4)
    (fun l hl h0 ↦ four_le_card_support_hypercubic hL hl h0) ?_
  · push_cast at h
    linarith
  -- The flux one on every link of the first direction is closed.
  let μ : Fin D := ⟨0, hD⟩
  refine ⟨fun e ↦ if e.2 = μ then 1 else 0, mem_window.2 fun e ↦ ?_, fun v ↦ ?_, fun h ↦ ?_⟩
  · (split_ifs <;> simp); omega
  · simp [Lattice.divergence, Fintype.sum_prod_type, ← eq_sub_iff_add_eq,
      Finset.sum_comm (s := (Finset.univ : Finset (Fin D → ZMod L)))]
  · simpa using congrFun h (0, μ)

end StrongCoupling

end LGT

end
