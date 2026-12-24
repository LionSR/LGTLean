/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.DivergenceFree
import LGTLean.Realization.AbelianFlux
import Mathlib.Analysis.Complex.Basic

/-!
# The strong-coupling gap of compact QED on the infinite lattice

In the strong-coupling limit the Kogut–Susskind Hamiltonian is its electric part
`H_E = g²/2 Σ_e E_e²`. On the infinite lattice `ℤ^d` the states generated from the strong-coupling
vacuum `|Ω⟩ = ⊗_e |0⟩` by the link operators are the finite superpositions of the product states
`|l⟩` whose flux `l : E → ℤ` vanishes on all but finitely many links. On them `Σ_e E_e²` is a
finite sum, and the Gauss law of the pure gauge theory reads `div l = 0` at every vertex.

On any lattice, finite or not, the energies of the gauge-invariant states are `g²/2 Σ_e l_e²` over
the divergence-free fluxes `l`, and for `g² ≠ 0` the vacuum is the unique state of energy `0`. On
`ℤ^d` a nonzero divergence-free flux has `Σ_e l_e² ≥ 4`
(`LGT.ZLattice.four_le_sum_sq_of_divergenceFinsupp_eq_zero`): the flux through a hyperplane
between two layers of the lattice vanishes, so every direction with a link carrying flux has two of
them, and a flux carried by links of one direction only is constant along the lines of that
direction, hence zero. For `d ≥ 2` the flux around one plaquette attains the bound, and the gap is
`4 · g²/2 = 2g²` (`LGT.StrongCouplingU1.isLeast_strongCoupling_gap_infinite`), in every dimension
and with no restriction on the size of the lattice.

Source: Zohar, Cirac and Reznik, arXiv:1503.02312v2, file `progrep.tex`, lines 1075–1132: the
strong-coupling limit `H_E ≡ H_0` (lines 1078–1081), the vacuum with no electric field
(lines 1095–1104), `L² U |0⟩ = U |0⟩` for compact QED (lines 1116–1119) and the energy
`N g²/2 C₂` of `N` excited links (lines 1131–1132). The gap `2g²` of the plaquette excitation is
that of Kogut and Susskind, Phys. Rev. D 11 (1975) 395, which is not available here. The finite
torus, with matter, is `LGTLean.Examples.StrongCouplingU1Gap`.

## Main definitions

* `LGT.Lattice.divergenceFinsupp` — the divergence of a flux on finitely many links.
* `LGT.zLattice` — the hypercubic lattice `ℤ^d`.
* `LGT.StrongCouplingU1.electricFinsupp`, `LGT.StrongCouplingU1.gaugeInvariantFinsupp` — `H_E` and
  the gauge-invariant states.

## Main results

* `LGT.StrongCouplingU1.exists_eigenvector_finsupp_iff` — the spectrum of `H_E`.
* `LGT.StrongCouplingU1.electricFinsupp_eq_zero_iff` — the vacuum is the unique ground state.
* `LGT.ZLattice.four_le_sum_sq_of_divergenceFinsupp_eq_zero` — the bound on the flux.
* `LGT.StrongCouplingU1.isLeast_strongCoupling_gap_infinite` — the gap is `2g²`.
-/

noncomputable section

namespace LGT

/-! ### The divergence of a flux on finitely many links -/

namespace Lattice

variable {V E : Type*} [DecidableEq V] (Λ : Lattice V E)

/-- **The divergence at a vertex of a flux on finitely many links** of a lattice that may be
infinite: the flux leaving the vertex minus the flux entering it. On a finite lattice it is
`LGT.Lattice.divergence` (`LGT.Lattice.divergenceFinsupp_eq_divergence`). -/
def divergenceFinsupp (v : V) : (E →₀ ℤ) →+ ℤ :=
  Finsupp.liftAddHom fun e ↦
    AddMonoidHom.mulRight ((if Λ.src e = v then 1 else 0) - if Λ.dst e = v then 1 else 0)

theorem divergenceFinsupp_apply (v : V) (l : E →₀ ℤ) :
    Λ.divergenceFinsupp v l =
      l.sum fun e m ↦ m * ((if Λ.src e = v then 1 else 0) - if Λ.dst e = v then 1 else 0) :=
  rfl

theorem divergenceFinsupp_single (v : V) (e : E) (m : ℤ) :
    Λ.divergenceFinsupp v (Finsupp.single e m) =
      m * ((if Λ.src e = v then 1 else 0) - if Λ.dst e = v then 1 else 0) := by
  simp [divergenceFinsupp_apply]

theorem divergenceFinsupp_eq_divergence [Fintype E] (v : V) (l : E →₀ ℤ) :
    Λ.divergenceFinsupp v l = Λ.divergence l v := by
  rw [divergenceFinsupp_apply, Finsupp.sum_fintype _ _ (by simp), divergence,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> simp

/-- **Summation by parts**: a divergence-free flux on finitely many links does no work against the
gradient of any function of the vertices. For the indicator of a set of vertices this says that
the flux through its boundary vanishes. -/
theorem sum_mul_sub_eq_zero_of_divergenceFinsupp {l : E →₀ ℤ}
    (hl : ∀ v, Λ.divergenceFinsupp v l = 0) (φ : V → ℤ) :
    ∑ e ∈ l.support, l e * (φ (Λ.src e) - φ (Λ.dst e)) = 0 := by
  let A : Finset V := l.support.image Λ.src ∪ l.support.image Λ.dst
  have h : ∑ v ∈ A, φ v * Λ.divergenceFinsupp v l = 0 := by simp [hl]
  simp only [divergenceFinsupp_apply, Finsupp.sum, Finset.mul_sum] at h
  rw [Finset.sum_comm] at h
  rw [← h]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have hs : Λ.src e ∈ A := Finset.mem_union_left _ (Finset.mem_image_of_mem _ he)
  have ht : Λ.dst e ∈ A := Finset.mem_union_right _ (Finset.mem_image_of_mem _ he)
  simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, hs, ht,
    ite_true]
  ring

end Lattice

/-! ### The hypercubic lattice `ℤ^d` -/

/-- **The hypercubic lattice `ℤ^d`**: the link `(x, μ)` goes from `x` to `x + μ̂`. The infinite
lattice of arXiv:1503.02312v2. -/
abbrev zLattice (d : ℕ) : Lattice (Fin d → ℤ) ((Fin d → ℤ) × Fin d) where
  src e := e.1
  dst e := e.1 + Pi.single e.2 1

namespace ZLattice

variable {d : ℕ} {l : (Fin d → ℤ) × Fin d →₀ ℤ}

/-- **Every direction with a link carrying flux has two**: the flux through the hyperplane between
the layers `x_μ = v_μ` and `x_μ = v_μ + 1` vanishes. -/
theorem exists_ne_parallel (hl : ∀ v, (zLattice d).divergenceFinsupp v l = 0) {v : Fin d → ℤ}
    {μ : Fin d} (h : l (v, μ) ≠ 0) : ∃ w, w ≠ v ∧ l (w, μ) ≠ 0 := by
  by_contra! hc
  have h0 := (zLattice d).sum_mul_sub_eq_zero_of_divergenceFinsupp hl
    fun x ↦ if x μ ≤ v μ then 1 else 0
  rw [Finset.sum_eq_single (v, μ)] at h0
  · simp [h] at h0
  · rintro ⟨w, ν⟩ - hne
    by_cases hν : ν = μ
    · subst hν
      rw [hc w fun hw ↦ hne (by rw [hw]), zero_mul]
    · simp [Pi.single_eq_of_ne (Ne.symm hν)]
  · intro hv
    rw [Finsupp.notMem_support_iff.mp hv, zero_mul]

/-- **A divergence-free flux is not carried by one direction only**: it would be constant along
the lines of that direction. -/
theorem exists_ne_direction (hl : ∀ v, (zLattice d).divergenceFinsupp v l = 0) {v : Fin d → ℤ}
    {μ : Fin d} (h : l (v, μ) ≠ 0) : ∃ w ν, ν ≠ μ ∧ l (w, ν) ≠ 0 := by
  by_contra! hc
  have h0 := (zLattice d).sum_mul_sub_eq_zero_of_divergenceFinsupp hl
    fun x ↦ if x μ ≤ v μ ∧ ∀ ν, ν ≠ μ → x ν = v ν then 1 else 0
  rw [Finset.sum_eq_single (v, μ)] at h0
  · simp [h] at h0
  · rintro ⟨w, ν⟩ - hne
    by_cases hν : ν = μ
    · subst hν
      have h1 : (∀ κ, κ ≠ ν → (w + Pi.single ν 1 : Fin d → ℤ) κ = v κ) ↔ ∀ κ, κ ≠ ν → w κ = v κ :=
        forall₂_congr fun κ hκ ↦ by simp [Pi.single_eq_of_ne hκ]
      by_cases h2 : ∀ κ, κ ≠ ν → w κ = v κ
      · have h3 : w ν ≠ v ν := fun h3 ↦ hne (by
          congr 1
          funext κ
          by_cases hκ : κ = ν
          · rw [hκ, h3]
          · exact h2 κ hκ)
        have h4 : (w + Pi.single ν 1 : Fin d → ℤ) ν ≤ v ν ↔ w ν ≤ v ν := by
          rw [Pi.add_apply, Pi.single_eq_same]
          omega
        simp only [h1, h4, sub_self, mul_zero]
      · simp only [h1, h2, and_false, sub_self, mul_zero]
    · rw [hc w ν hν, zero_mul]
  · intro hv
    rw [Finsupp.notMem_support_iff.mp hv, zero_mul]

/-- **A nonzero divergence-free flux on `ℤ^d` has `Σ_e l_e² ≥ 4`**: two directions carry flux, each
on at least two links. -/
theorem four_le_sum_sq_of_divergenceFinsupp_eq_zero
    (hl : ∀ v, (zLattice d).divergenceFinsupp v l = 0) (hne : l ≠ 0) :
    4 ≤ l.sum fun _ m ↦ m ^ 2 := by
  obtain ⟨⟨v, μ⟩, hv⟩ := Finsupp.ne_iff.mp hne
  obtain ⟨v', hv', hv1⟩ := exists_ne_parallel hl hv
  obtain ⟨w, ν, hν, hw⟩ := exists_ne_direction hl hv
  obtain ⟨w', hw', hw1⟩ := exists_ne_parallel hl hw
  let t : Finset ((Fin d → ℤ) × Fin d) := {(v, μ), (v', μ), (w, ν), (w', ν)}
  have ht : t.card = 4 := by
    simp [t, Finset.card_insert_of_notMem, hv'.symm, hw'.symm, hν.symm]
  have hsub : t ⊆ l.support := by
    intro e he
    simp only [t, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl <;> simpa
  calc (4 : ℤ) = ∑ _e ∈ t, 1 := by simp [ht]
    _ ≤ ∑ e ∈ t, l e ^ 2 := Finset.sum_le_sum fun e he ↦
        Int.one_le_abs (pow_ne_zero 2 (Finsupp.mem_support_iff.mp (hsub he))) |>.trans_eq
          (abs_of_nonneg (sq_nonneg _))
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _

/-- **The flux around the plaquette at `x` in the directions `μ`, `ν`**: `+1` along `(x, μ)` and
`(x + μ̂, ν)`, `-1` along `(x + ν̂, μ)` and `(x, ν)`. -/
def plaquetteFlux (x : Fin d → ℤ) (μ ν : Fin d) : (Fin d → ℤ) × Fin d →₀ ℤ :=
  .single (x, μ) 1 + .single (x + Pi.single μ 1, ν) 1 - .single (x + Pi.single ν 1, μ) 1 -
    .single (x, ν) 1

theorem divergenceFinsupp_plaquetteFlux (x : Fin d → ℤ) (μ ν : Fin d) (v : Fin d → ℤ) :
    (zLattice d).divergenceFinsupp v (plaquetteFlux x μ ν) = 0 := by
  simp only [plaquetteFlux, map_sub, map_add, Lattice.divergenceFinsupp_single,
    add_right_comm x (Pi.single ν 1) (Pi.single μ 1)]
  ring

theorem sum_sq_plaquetteFlux (x : Fin d → ℤ) {μ ν : Fin d} (h : μ ≠ ν) :
    ((plaquetteFlux x μ ν).sum fun _ m ↦ m ^ 2) = 4 := by
  have h1 (κ : Fin d) : x + Pi.single κ 1 ≠ x := by simp
  have hs : (plaquetteFlux x μ ν).support ⊆
      {(x, μ), (x + Pi.single μ 1, ν), (x + Pi.single ν 1, μ), (x, ν)} := by
    intro e he
    by_contra hc
    refine Finsupp.mem_support_iff.mp he ?_
    replace he := hc
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at he
    simp [plaquetteFlux, Ne.symm he.1, Ne.symm he.2.1, Ne.symm he.2.2.1,
      Ne.symm he.2.2.2]
  rw [Finsupp.sum_of_support_subset _ hs _ (by simp),
    Finset.sum_insert (by simp [h, (h1 ν).symm]), Finset.sum_insert (by simp [h.symm, h1 μ]),
    Finset.sum_insert (by simp [h]), Finset.sum_singleton]
  simp [plaquetteFlux, h, h.symm, h1]

end ZLattice

/-! ### The strong-coupling limit -/

namespace StrongCouplingU1

open AbelianFlux

variable {V E : Type*} [DecidableEq V] (Λ : Lattice V E)

variable (E) in
/-- **The electric Hamiltonian** `H_E = g²/2 Σ_e E_e²` on the finitely supported wave functions of
the fluxes on finitely many links, on which the sum over the links of an infinite lattice is
finite. Source: arXiv:1503.02312v2, lines 1078–1081. -/
def electricFinsupp (g2 : ℂ) : Module.End ℂ ((E →₀ ℤ) →₀ ℂ) :=
  diagEnd fun l ↦ g2 / 2 * ((l.sum fun _ m ↦ m ^ 2 : ℤ) : ℂ)

/-- **The gauge-invariant states** of the pure gauge theory without charges: those annihilated by
the Gauss operator `div E` of every vertex. -/
def gaugeInvariantFinsupp : Submodule ℂ ((E →₀ ℤ) →₀ ℂ) :=
  ⨅ v, LinearMap.ker (diagEnd fun l ↦ ((Λ.divergenceFinsupp v l : ℤ) : ℂ))

theorem mem_gaugeInvariantFinsupp_iff {ψ : (E →₀ ℤ) →₀ ℂ} :
    ψ ∈ gaugeInvariantFinsupp Λ ↔ ∀ l, ψ l ≠ 0 → ∀ v, Λ.divergenceFinsupp v l = 0 := by
  simp only [gaugeInvariantFinsupp, Submodule.mem_iInf, LinearMap.mem_ker, Finsupp.ext_iff,
    diagEnd_apply, Finsupp.coe_zero, Pi.zero_apply, mul_eq_zero, Int.cast_eq_zero]
  exact ⟨fun h l hl v ↦ (h v l).resolve_right hl, fun h v l ↦ or_iff_not_imp_right.mpr (h l · v)⟩

theorem single_mem_gaugeInvariantFinsupp {l : E →₀ ℤ} (hl : ∀ v, Λ.divergenceFinsupp v l = 0) :
    Finsupp.single l 1 ∈ gaugeInvariantFinsupp Λ := by
  refine (mem_gaugeInvariantFinsupp_iff Λ).mpr fun k hk ↦ ?_
  obtain rfl : k = l := by
    by_contra h
    exact hk (Finsupp.single_eq_of_ne h)
  exact hl

/-- **The spectrum of the strong-coupling limit** on any lattice: `μ` is an eigenvalue of `H_E`
with a gauge-invariant eigenvector exactly when `μ = g²/2 Σ_e l_e²` for a divergence-free flux `l`
on finitely many links. Source: arXiv:1503.02312v2, lines 1095–1132. -/
theorem exists_eigenvector_finsupp_iff (g2 μ : ℂ) :
    (∃ ψ ∈ gaugeInvariantFinsupp Λ, ψ ≠ 0 ∧ electricFinsupp E g2 ψ = μ • ψ) ↔
      ∃ l : E →₀ ℤ, (∀ v, Λ.divergenceFinsupp v l = 0) ∧
        μ = g2 / 2 * ((l.sum fun _ m ↦ m ^ 2 : ℤ) : ℂ) := by
  constructor
  · rintro ⟨ψ, hψ, hne, h⟩
    obtain ⟨l, hl⟩ := Finsupp.ne_iff.mp hne
    refine ⟨l, (mem_gaugeInvariantFinsupp_iff Λ).mp hψ l hl, ?_⟩
    have h1 := DFunLike.congr_fun h l
    rw [electricFinsupp, diagEnd_apply, Finsupp.smul_apply, smul_eq_mul] at h1
    exact (mul_right_cancel₀ hl h1).symm
  · rintro ⟨l, hl, rfl⟩
    refine ⟨_, single_mem_gaugeInvariantFinsupp Λ hl, by simp, ?_⟩
    rw [electricFinsupp, diagEnd_single, Finsupp.smul_single, smul_eq_mul]

/-- **The strong-coupling vacuum is the unique ground state** on any lattice: for `g² ≠ 0` a state
is annihilated by `H_E` exactly when it is a multiple of the state `|0⟩` of no flux. Source:
arXiv:1503.02312v2, lines 1095–1104. -/
theorem electricFinsupp_eq_zero_iff {g2 : ℂ} (hg : g2 ≠ 0) {ψ : (E →₀ ℤ) →₀ ℂ} :
    electricFinsupp E g2 ψ = 0 ↔ ∃ a : ℂ, ψ = Finsupp.single 0 a := by
  constructor
  · refine fun h ↦ ⟨ψ 0, Finsupp.ext fun l ↦ ?_⟩
    by_cases hl : l = 0
    · rw [hl, Finsupp.single_eq_same]
    rw [Finsupp.single_eq_of_ne hl]
    have h1 := DFunLike.congr_fun h l
    rw [electricFinsupp, diagEnd_apply, Finsupp.zero_apply] at h1
    refine (mul_eq_zero.mp h1).resolve_left (mul_ne_zero (div_ne_zero hg two_ne_zero) ?_)
    obtain ⟨e, he⟩ := Finsupp.ne_iff.mp hl
    exact_mod_cast (Finset.sum_pos' (fun e _ ↦ sq_nonneg (l e))
      ⟨e, Finsupp.mem_support_iff.mpr he, sq_pos_of_ne_zero he⟩).ne'
  · rintro ⟨a, rfl⟩
    simp [electricFinsupp, diagEnd_single]

/-- **The strong-coupling gap on the infinite lattice `ℤ^d` is `2g²`**: for `d ≥ 2` and `g² > 0`,
the least nonzero eigenvalue of the strong-coupling Hamiltonian with a gauge-invariant eigenvector
is `2g²`, the energy of the flux around one plaquette. Source: arXiv:1503.02312v2,
lines 1075–1132; Kogut and Susskind, Phys. Rev. D 11 (1975) 395. -/
theorem isLeast_strongCoupling_gap_infinite {d : ℕ} (hd : 2 ≤ d) {g2 : ℝ} (hg : 0 < g2) :
    IsLeast {μ : ℝ | μ ≠ 0 ∧ ∃ ψ ∈ gaugeInvariantFinsupp (zLattice d), ψ ≠ 0 ∧
      electricFinsupp _ (g2 : ℂ) ψ = (μ : ℂ) • ψ} (2 * g2) := by
  simp only [exists_eigenvector_finsupp_iff]
  refine ⟨⟨by positivity, ZLattice.plaquetteFlux 0 ⟨0, by omega⟩ ⟨1, by omega⟩,
    ZLattice.divergenceFinsupp_plaquetteFlux _ _ _, ?_⟩, ?_⟩
  · rw [ZLattice.sum_sq_plaquetteFlux _ (by simp)]
    push_cast
    ring
  · rintro μ ⟨hμ, l, hl, h⟩
    have h1 : μ = g2 / 2 * ((l.sum fun _ m ↦ m ^ 2 : ℤ) : ℝ) := by
      apply Complex.ofReal_injective
      rw [h, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_intCast]
      rfl
    have h2 : (4 : ℝ) ≤ ((l.sum fun _ m ↦ m ^ 2 : ℤ) : ℝ) := by
      exact_mod_cast ZLattice.four_le_sum_sq_of_divergenceFinsupp_eq_zero hl fun h0 ↦
        hμ (by simp [h1, h0])
    rw [h1]
    nlinarith

end StrongCouplingU1

end LGT

end
