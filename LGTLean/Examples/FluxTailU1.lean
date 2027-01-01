/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CutoffSpectrumU1
import LGTLean.Net.SiteTail
import LGTLean.Net.UniformCutoff

/-!
# The flux of a link in compact QED: tails that do not depend on the volume

Let `H = (g²/2) Σ_e E_e² - (1/(2 g²)) Σ_p (U_p + U_p†)` be the Kogut–Susskind Hamiltonian of compact
QED on a finite lattice, at an arbitrary coupling `g ≠ 0`, on a set `S` of fluxes that it preserves,
for example the fluxes with prescribed static charges. Let `d` be a bound on the number of
plaquettes that contain a given link, `E₀` the least energy on all fluxes, and

  `Δ_j(μ) = (g²/2) (j + 1)² - 2 d / g² - (μ - E₀)`,
  `θ_n(μ) = ∏_{m ≤ j < n} (d / g²) / Δ_j(μ)`, with `m` such that `Δ_j(μ) > 0` for `j ≥ m`.

* An eigenvector `Ψ` of `H` with eigenvalue `μ` has a part with `|E_e| > n` on a given link of norm
  at most `θ_{n+1}(μ) ‖Ψ‖` (`LGT.StrongCoupling.norm_sub_starProjection_flux_le`). The number of
  links and plaquettes does not enter, and there is no hypothesis on a gap or on the multiplicity.
* The part outside `|E_e| ≤ n` for all `e` has at most the weight `|E| θ_{n+1}(μ)² ‖Ψ‖²`
  (`LGT.StrongCoupling.norm_sub_starProjection_window_sq_le`).
* The expectation value of a bounded operator changes by at most `2 ‖A‖ √|R| θ_{n+1}(μ)` if the
  links of a region `R` are cut off (`LGT.StrongCoupling.norm_inner_sub_inner_region_le`).
* The `k`-th eigenvalue `μ_k(n)` at the cutoff `n` is at most
  `μ_k + |E| ((μ_k - E₀) θ_{n+1}² + 2 (d/g²) θ_n θ_{n+1}) / (1 - |E| θ_{n+1}²)`
  (`LGT.StrongCoupling.minMaxValue_window_le_card`).

* For given `g`, `d`, `ε` and a bound on `μ - E₀`, a cutoff `n ≥ log |E| / log log |E|` leaves the
  weight `ε` outside and changes the eigenvalue by at most `ε`, on every lattice with sufficiently
  many links (`LGT.StrongCoupling.exists_card_cutoff_le`).

The constants are the local couplings and the excitation energy `μ - E₀`. If `S` contains static
charges, `μ - E₀` contains the energy of the charges.

The bounds of `LGTLean/Examples/CutoffSpectrumU1.lean` contain instead `|P| / g²` and `μ` in `Δ_j`,
so the cutoff that they require grows like a power of the volume.
-/

open LGT.Compression LGT.ZNLimit LGT.AbelianFlux LGT.PureFlux ManyBody Real Filter
open scoped Topology InnerProductSpace lp

universe u v w

noncomputable section

namespace LGT

namespace PureFlux

variable {F : Type*} [AddCommGroup F] {V E P : Type*} [DecidableEq E]
  {u : F} {Λ : Lattice V E} {plaq : P → Σ x : V, Λ.Path x x} {β : P → ℂ}

/-- Raising the fluxes of other links commutes with resetting the flux of a link. -/
theorem commute_raise_resetEnd [DecidableEq F] {w : E → F} {e : E} (hw : w e = 0) (l₀ l : F) :
    Commute (raise w) (resetEnd (fluxBasis F E) (fun k ↦ k e) (Function.update · e l₀) l) := by
  have h1 : ∀ k : E → F, resetEnd (fluxBasis F E) (fun k ↦ k e) (Function.update · e l₀) l
      (Finsupp.single k (1 : ℂ)) =
        if k e = l then Finsupp.single (Function.update k e l₀) 1 else 0 := fun k ↦ by
    have := resetEnd_basis (b := fluxBasis F E) (y := fun k ↦ k e) (σ := (Function.update · e l₀))
      l k
    simpa only [Finsupp.coe_basisSingleOne] using this
  refine (fluxBasis F E).ext fun k ↦ ?_
  rw [mul_apply_eq_comp, mul_apply_eq_comp, Finsupp.coe_basisSingleOne, raise_single, h1, h1,
    Pi.add_apply, hw, add_zero]
  split_ifs
  · rw [raise_single]
    congr 1
    funext e'
    by_cases he : e' = e
    · subst he; simp [hw]
    · simp [he]
  · rw [map_zero]

/-- The loops that do not pass through a link commute with resetting the flux of the link. -/
theorem commute_loopTerm_resetEnd [DecidableEq F] {p : P} {e : E} (h : (plaq p).2.flow e = 0)
    (l₀ l : F) : Commute (loopTerm u Λ plaq β p)
      (resetEnd (fluxBasis F E) (fun k ↦ k e) (Function.update · e l₀) l) := by
  rw [loopTerm, ← raise_neg]
  exact ((commute_raise_resetEnd (by simp [h]) _ _).smul_left _).add_left
    ((commute_raise_resetEnd (by simp [h]) _ _).smul_left _)

end PureFlux

namespace StrongCoupling

variable {V E P : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype P]
  {Λ : Lattice V E} {plaq : P → Σ x : V, Λ.Path x x} {g : ℝ} {S : Set (E → ℤ)}

variable (Λ plaq g) in
/-- The least energy of compact QED on all fluxes, including those with charges. -/
def leastEnergy : ℝ := minMaxValue (hamiltonianKS Λ plaq g) Set.univ 0

theorem leastEnergy_mul_le (x : (E → ℤ) →₀ ℂ) :
    leastEnergy Λ plaq g * ‖toL2 (fluxBasis ℤ E) x‖ ^ 2 ≤
      (basisInner (fluxBasis ℤ E) x (hamiltonianKS Λ plaq g x)).re := by
  rw [leastEnergy, minMaxValue_eq_minMaxValueOn, Finsupp.supported_univ]
  refine minMaxValueOn_top_mul_le ?_ x
  have := bddBelow_minMaxBounds_hamiltonianKS (Λ := Λ) (plaq := plaq) (g := g) Set.univ 0
  rwa [minMaxBounds_eq_minMaxBoundsOn, Finsupp.supported_univ] at this

/-- The least energy on all fluxes is at most every eigenvalue in a sector. -/
theorem leastEnergy_le {k : ℕ}
    (hne : (minMaxBounds (hamiltonianKS Λ plaq g) S k).Nonempty) :
    leastEnergy Λ plaq g ≤ minMaxValue (hamiltonianKS Λ plaq g) S k := by
  rw [minMaxValue_eq_minMaxValueOn, minMaxValueOn]
  rw [minMaxBounds_eq_minMaxBoundsOn] at hne
  exact le_csInf hne fun e he ↦ le_of_mem_minMaxBoundsOn_of_forall leastEnergy_mul_le he

/-- **The energy of the tails of the flux of a link** in compact QED: a state with `|E_e| > n` has
energy at least `E₀ + (g²/2) (n + 1)² - 2 d / g²`, where `d` bounds the number of plaquettes that
contain the link `e`, and `E₀` is the least energy of the whole lattice. -/
theorem hasTailEnergy_flux (hflow : ∀ p e, |(plaq p).2.flow e| ≤ 1) {d : ℕ} (e : E)
    (hd : (Finset.univ.filter fun p ↦ (plaq p).2.flow e ≠ 0).card ≤ d) :
    HasTailEnergy (fluxBasis ℤ E) (hamiltonianKS Λ plaq g) (fun l ↦ (l e).natAbs) (d / g ^ 2)
      fun n ↦ leastEnergy Λ plaq g + (g ^ 2 / 2 * ((n : ℝ) + 1) ^ 2 - 2 * (d / g ^ 2)) := by
  have hf := PureFlux.isHeight (1 : ℤ) Λ plaq (fun _ ↦ ((-((g ^ 2)⁻¹ / 2) : ℝ) : ℂ))
    (η := Int.natAbs) (fun l ↦ by omega) (fun l ↦ by omega) hflow e
  have h1 : ∀ l l' : E → ℤ, l e = l' e → Function.update l e 0 = Function.update l' e 0 → l = l' :=
    fun l l' h1 h2 ↦ funext fun e' ↦ by
      by_cases he : e' = e
      · subst he; exact h1
      · simpa [he] using congrFun h2 e'
  have h2 : ∀ l : E → ℤ, ∑ e', g ^ 2 / 2 * (Function.update l e 0 e' : ℝ) ^ 2 +
      g ^ 2 / 2 * (l e : ℝ) ^ 2 = ∑ e', g ^ 2 / 2 * (l e' : ℝ) ^ 2 +
        g ^ 2 / 2 * ((0 : ℤ) : ℝ) ^ 2 := fun l ↦ by
    have h1 : ∑ e' ∈ Finset.univ.erase e, g ^ 2 / 2 * (Function.update l e 0 e' : ℝ) ^ 2 =
        ∑ e' ∈ Finset.univ.erase e, g ^ 2 / 2 * (l e' : ℝ) ^ 2 :=
      Finset.sum_congr rfl fun e' he' ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase he')]
    have h2 := Finset.add_sum_erase _ (fun e' ↦ g ^ 2 / 2 * (Function.update l e 0 e' : ℝ) ^ 2)
      (Finset.mem_univ e)
    have h3 := Finset.add_sum_erase _ (fun e' ↦ g ^ 2 / 2 * (l e' : ℝ) ^ 2) (Finset.mem_univ e)
    simp only [Function.update_self] at h2
    linarith
  have h3 : ∑ p with (plaq p).2.flow e ≠ 0, 2 * ‖((-((g ^ 2)⁻¹ / 2) : ℝ) : ℂ)‖ ≤ d / g ^ 2 := by
    rw [Finset.sum_const, nsmul_eq_mul, Complex.norm_real, Real.norm_eq_abs, abs_neg,
      abs_of_nonneg (by positivity), div_eq_mul_inv]
    have : ((Finset.univ.filter fun p ↦ (plaq p).2.flow e ≠ 0).card : ℝ) ≤ d := by
      exact_mod_cast hd
    calc _ = ((Finset.univ.filter fun p ↦ (plaq p).2.flow e ≠ 0).card : ℝ) * (g ^ 2)⁻¹ := by ring
      _ ≤ _ := by rw [div_eq_mul_inv]; gcongr
  have h4 : ∀ (n : ℕ) (l : ℤ), n < l.natAbs →
      g ^ 2 / 2 * ((n : ℝ) + 1) ^ 2 ≤ g ^ 2 / 2 * (l : ℝ) ^ 2 := fun n l hl ↦ by
    have h1 : (n : ℝ) + 1 ≤ |(l : ℝ)| := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs]
      exact_mod_cast hl
    rw [← sq_abs (l : ℝ)]
    gcongr
  have h5 : ∀ p ∉ Finset.univ.filter fun p ↦ (plaq p).2.flow e ≠ 0, ∀ l,
      Commute (loopTerm 1 Λ plaq (fun _ ↦ ((-((g ^ 2)⁻¹ / 2) : ℝ) : ℂ)) p)
        (resetEnd (fluxBasis ℤ E) (fun k ↦ k e) (Function.update · e 0) l) := fun p hp l ↦
    commute_loopTerm_resetEnd (by simpa using hp) 0 l
  refine ((isDiagonalAddTerms_hamiltonianKS Λ plaq g).hasTailEnergy_site
    (u := fun m : ℤ ↦ g ^ 2 / 2 * (m : ℝ) ^ 2) h1 (fun l ↦ Function.update_self ..) h2 _ h5 h3
    leastEnergy_mul_le hf.le_of_mem h4).mono le_rfl fun n ↦ ?_
  exact le_of_eq (by norm_num; ring)

omit [Fintype V] [DecidableEq V] [DecidableEq E] in
theorem cutoffSpan_maxFlux (n : ℕ) : (cutoffSpan (fluxBasis ℤ E) fun l ↦ maxFlux l ≤ n) =
    cutoffSpan (fluxBasis ℤ E) fun l ↦ ∀ e, (l e).natAbs ≤ n := by
  simp only [maxFlux, Finset.sup_le_iff, Finset.mem_univ, true_imp_iff]

section Tails

variable (hflow : ∀ p e, |(plaq p).2.flow e| ≤ 1) {d : ℕ}
  (hd : ∀ e, (Finset.univ.filter fun p ↦ (plaq p).2.flow e ≠ 0).card ≤ d)

variable (Λ plaq g) in
/-- `Δ_j(μ) = (g²/2) (j + 1)² - 2 d / g² - (μ - E₀)`, the energy that a flux larger than `j` on one
link costs, compared with the excitation energy `μ - E₀`. -/
def fluxCost (d : ℕ) (μ : ℝ) (j : ℕ) : ℝ :=
  g ^ 2 / 2 * ((j : ℝ) + 1) ^ 2 - 2 * (d / g ^ 2) - (μ - leastEnergy Λ plaq g)

theorem fluxCost_eq (d : ℕ) (μ : ℝ) (j : ℕ) : leastEnergy Λ plaq g +
    (g ^ 2 / 2 * ((j : ℝ) + 1) ^ 2 - 2 * (d / g ^ 2)) - μ = fluxCost Λ plaq g d μ j := by
  rw [fluxCost]; ring

variable {hS : PreservesFluxes Λ plaq g S}
  {Ψ : L2Closure (fluxBasis ℤ E) (Finsupp.supported ℂ ℂ S)} {μ : ℝ}
  (hΨ : (Ψ, (μ : ℂ) • Ψ) ∈ (sectorOperator hS).graph)

include hflow hd

include hΨ in
/-- **The flux of a link in an eigenvector of compact QED**, at every coupling: the part of `Ψ` with
`|E_e| > n` has norm at most `∏_{m ≤ j ≤ n} (d/g²) / Δ_j(μ) ‖Ψ‖`. The constants are the couplings at
the link `e` and the excitation energy `μ - E₀`; the size of the lattice does not enter. -/
theorem norm_sub_starProjection_flux_le (e : E) {m : ℕ} (n : ℕ)
    (hm : ∀ j ∈ Finset.Ico m (n + 1), 0 < fluxCost Λ plaq g d μ j) :
    ‖(Ψ : ℓ²(E → ℤ, ℂ)) - (cutoffSpace fun l : E → ℤ ↦ (l e).natAbs ≤ n).starProjection
        (Ψ : ℓ²(E → ℤ, ℂ))‖ ≤
      (∏ j ∈ Finset.Ico m (n + 1), d / g ^ 2 / fluxCost Λ plaq g d μ j) * ‖Ψ‖ := by
  have h := (hasTailEnergy_flux (g := g) hflow e (hd e)).norm_sub_starProjection_le hΨ (m := m) n
    fun j hj ↦ by have := hm j hj; rw [← fluxCost_eq] at this; linarith
  simpa only [fluxCost_eq] using h

include hΨ in
/-- **The weight of an eigenvector outside a flux cutoff on all links** is at most the number of
links times the square of the bound for one link. -/
theorem norm_sub_starProjection_window_sq_le {m : ℕ} (n : ℕ)
    (hm : ∀ j ∈ Finset.Ico m (n + 1), 0 < fluxCost Λ plaq g d μ j) :
    ‖(Ψ : ℓ²(E → ℤ, ℂ)) - (cutoffSpace fun l : E → ℤ ↦ ∀ e, (l e).natAbs ≤ n).starProjection
        (Ψ : ℓ²(E → ℤ, ℂ))‖ ^ 2 ≤ Fintype.card E *
      ((∏ j ∈ Finset.Ico m (n + 1), d / g ^ 2 / fluxCost Λ plaq g d μ j) * ‖Ψ‖) ^ 2 := by
  have h := HasTailEnergy.norm_sub_starProjection_forall_sq_le
    (fun e ↦ hasTailEnergy_flux (g := g) hflow e (hd e)) hΨ (m := m) n
    fun j hj ↦ by have := hm j hj; rw [← fluxCost_eq] at this; linarith
  simpa only [fluxCost_eq] using h

include hΨ in
/-- **Local observables with a flux cutoff on the links of a region.** The expectation value of a
bounded operator in an eigenvector changes by at most `2 ‖A‖ √|R| θ_{n+1}(μ) ‖Ψ‖²` when the links of
the region `R` are cut off at `|E_e| ≤ n`. The bound does not depend on the volume. -/
theorem norm_inner_sub_inner_region_le {m : ℕ} (n : ℕ)
    (hm : ∀ j ∈ Finset.Ico m (n + 1), 0 < fluxCost Λ plaq g d μ j) (R : Finset E)
    (A : ℓ²(E → ℤ, ℂ) →L[ℂ] ℓ²(E → ℤ, ℂ)) :
    let Φ := (cutoffSpace fun l : E → ℤ ↦ ∀ e : R, (l e).natAbs ≤ n).starProjection
      (Ψ : ℓ²(E → ℤ, ℂ))
    ‖⟪(Ψ : ℓ²(E → ℤ, ℂ)), A Ψ⟫_ℂ - ⟪Φ, A Φ⟫_ℂ‖ ≤ 2 * ‖A‖ * √R.card *
      (∏ j ∈ Finset.Ico m (n + 1), d / g ^ 2 / fluxCost Λ plaq g d μ j) * ‖Ψ‖ ^ 2 := by
  have h := HasTailEnergy.norm_inner_sub_inner_starProjection_le
    (fun e ↦ hasTailEnergy_flux (g := g) hflow e (hd e)) hΨ (m := m) n
    (fun j hj ↦ by have := hm j hj; rw [← fluxCost_eq] at this; linarith) R A
  simpa only [fluxCost_eq] using h

/-- **The error of the flux cutoff is proportional to the number of links**, with a factor that does
not depend on the lattice: with `θ_n = ∏_{m ≤ j < n} (d/g²) / Δ_j(μ_k)`, if `|E| θ_{n+1}² < 1`, the
`k`-th eigenvalue at the cutoff `|E_e| ≤ n` is at most
`μ_k + |E| ((μ_k - E₀) θ_{n+1}² + 2 (d/g²) θ_n θ_{n+1}) / (1 - |E| θ_{n+1}²)`. -/
theorem minMaxValue_window_le_card (hg : g ≠ 0) (hS : PreservesFluxes Λ plaq g S) {m n k : ℕ}
    (hne : (minMaxBounds (hamiltonianKS Λ plaq g) S k).Nonempty)
    (hm : ∀ j ∈ Finset.Ico m (n + 1),
      0 < fluxCost Λ plaq g d (minMaxValue (hamiltonianKS Λ plaq g) S k) j) :
    let μ := minMaxValue (hamiltonianKS Λ plaq g) S k
    let θ := fun n : ℕ ↦ ∏ j ∈ Finset.Ico m n, d / g ^ 2 / fluxCost Λ plaq g d μ j
    Fintype.card E * θ (n + 1) ^ 2 < 1 →
    minMaxValue (hamiltonianKS Λ plaq g) (S ∩ window E n) k ≤
      μ + Fintype.card E * ((μ - leastEnergy Λ plaq g) * θ (n + 1) ^ 2 +
        2 * (d / g ^ 2) * θ n * θ (n + 1)) / (1 - Fintype.card E * θ (n + 1) ^ 2) := by
  intro μ θ hN
  have hD := isDiagonalAddTerms_hamiltonianKS Λ plaq g
  have h := HasTailEnergy.minMaxValueOn_cutoff_forall_le
    (fun e ↦ hasTailEnergy_flux (g := g) hflow e (hd e)) leastEnergy_mul_le
    (hamiltonianKS_mem_supported hS) (hD.exists_finite_cutoff (finite_electricEnergy_le hg)
      (hamiltonianKS_mem_supported hS) (sum_loopTerm_mem_supported hS)) (k := k) (m := m) (n := n)
    (cutoffEnd_mem_supported (S := S) _) (minMaxBounds_eq_minMaxBoundsOn _ S k ▸ hne)
  rw [← cutoffSpan_maxFlux, ← minMaxValue_inter_window, ← minMaxValue_eq_minMaxValueOn]
    at h
  simp only [fluxCost_eq] at h
  exact h (fun j hj ↦ by have := hm j hj; rw [← fluxCost_eq] at this; linarith) hN

end Tails

/-- **A cutoff that grows like `log |E| / log log |E|` suffices.** For given coupling `g ≠ 0`, bound
`d` on the number of plaquettes at a link, bound `B` on the excitation energy and `ε > 0` there is
an `N₀` such that on every finite lattice with at least `N₀` links, on every set of fluxes that the
Hamiltonian preserves, and for every cutoff `n ≥ log |E| / log log |E|`:

* every eigenvector `Ψ` with energy `μ ≤ E₀ + B` has weight at most `ε ‖Ψ‖²` outside `|E_e| ≤ n`;
* every eigenvalue `μ_k ≤ E₀ + B` satisfies `μ_k(n) ≤ μ_k + ε`. -/
theorem exists_card_cutoff_le {g : ℝ} (hg : g ≠ 0) (d : ℕ) {B ε : ℝ} (hB : 0 ≤ B) (hε : 0 < ε) :
    ∃ N₀ : ℝ, ∀ (V : Type u) (E : Type v) (P : Type w) [Fintype V] [DecidableEq V] [Fintype E]
      [DecidableEq E] [Fintype P] (Λ : Lattice V E) (plaq : P → Σ x : V, Λ.Path x x)
      (S : Set (E → ℤ)) (hS : PreservesFluxes Λ plaq g S),
      (∀ p e, |(plaq p).2.flow e| ≤ 1) →
      (∀ e, (Finset.univ.filter fun p ↦ (plaq p).2.flow e ≠ 0).card ≤ d) →
      N₀ ≤ Fintype.card E →
      ∀ n : ℕ, log (Fintype.card E) / log (log (Fintype.card E)) ≤ n →
        (∀ (Ψ : L2Closure (fluxBasis ℤ E) (Finsupp.supported ℂ ℂ S)) (μ : ℝ),
          (Ψ, (μ : ℂ) • Ψ) ∈ (sectorOperator hS).graph →
          μ ≤ leastEnergy Λ plaq g + B →
          ‖(Ψ : ℓ²(E → ℤ, ℂ)) - (cutoffSpace fun l : E → ℤ ↦ ∀ e, (l e).natAbs ≤ n).starProjection
            (Ψ : ℓ²(E → ℤ, ℂ))‖ ^ 2 ≤ ε * ‖Ψ‖ ^ 2) ∧
        ∀ k, (minMaxBounds (hamiltonianKS Λ plaq g) S k).Nonempty →
          minMaxValue (hamiltonianKS Λ plaq g) S k ≤ leastEnergy Λ plaq g + B →
          minMaxValue (hamiltonianKS Λ plaq g) (S ∩ window E n) k ≤
            minMaxValue (hamiltonianKS Λ plaq g) S k + ε := by
  have hg2 : 0 < g ^ 2 / 2 := by positivity
  -- the energy of a flux grows at least linearly
  have hgrow : ∀ᶠ j : ℕ in atTop, g ^ 2 / 2 * ((j : ℝ) + 1) + B ≤
      g ^ 2 / 2 * ((j : ℝ) + 1) ^ 2 - 2 * (d / g ^ 2) := by
    have h1 : Tendsto (fun j : ℕ ↦ g ^ 2 / 2 * (j : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop hg2
    filter_upwards [h1.eventually_ge_atTop (B + 2 * (d / g ^ 2))] with j hj
    have h2 : (0 : ℝ) ≤ j := j.cast_nonneg
    nlinarith [mul_nonneg hg2.le (mul_nonneg h2 h2)]
  obtain ⟨N₀, h⟩ := ManyBody.exists_card_cutoff_le.{v, v, v} (χ := d / g ^ 2) (by positivity) hg2 hB
    hε hgrow
  refine ⟨N₀, fun V E P _ _ _ _ _ Λ plaq S hS hflow hd hN n hn ↦ ?_⟩
  obtain ⟨h1, h2⟩ := h (E → ℤ) ((E → ℤ) →₀ ℂ) E (fluxBasis ℤ E) (hamiltonianKS Λ plaq g)
    (Finsupp.supported ℂ ℂ S) (fun e l ↦ (l e).natAbs) (leastEnergy Λ plaq g)
    (fun e ↦ hasTailEnergy_flux hflow e (hd e)) leastEnergy_mul_le (hamiltonianKS_mem_supported hS)
    hN n hn
  refine ⟨h1, fun k hne hk ↦ ?_⟩
  have h3 := h2 ((isDiagonalAddTerms_hamiltonianKS Λ plaq g).exists_finite_cutoff
    (finite_electricEnergy_le hg) (hamiltonianKS_mem_supported hS) (sum_loopTerm_mem_supported hS))
    (cutoffEnd_mem_supported (S := S) _) k (minMaxBounds_eq_minMaxBoundsOn _ S k ▸ hne)
    (by rwa [← minMaxValue_eq_minMaxValueOn])
  rwa [← cutoffSpan_maxFlux, ← minMaxValue_inter_window, ← minMaxValue_eq_minMaxValueOn] at h3

end StrongCoupling

end LGT

end
