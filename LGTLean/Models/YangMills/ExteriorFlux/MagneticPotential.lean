/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Models.YangMills.ExteriorFlux.CasimirScaling
import LGTLean.Models.YangMills.ExteriorFlux.ForestIndex
import LGTLean.Models.YangMills.ExteriorFlux.MagneticTransport
import LGTLean.Models.YangMills.ExteriorFlux.String
import LGTLean.Models.YangMills.StaticStringTrial
import LGTLean.Models.YangMills.StrongCoupling

/-!
# Magnetic static potentials of exterior charges

For a finite lattice, use the same untruncated Kogut–Susskind Hamiltonian
(arXiv:1503.02312v2, `eq:KS_Ham`, line 699) with and without the charges.
Let `W` be the least sum of electric coefficients on a path joining them.
With the Casimir normalization of arXiv:hep-lat/0107007v2, Appendix A.3,
(56)–(59), write `C_a = (N+1) a (N-a)/(2N)` and `m = min(a,N-a)`.

* At every magnetic coupling `V_a ≤ W C_a` by paired scalar trials.
* At strong coupling, if the dressing error on each link is at most
  `ρ` times its electric coefficient, `V_a ≥ W min(C_a-ρ, m(C_F-ρ))`
  for nonzero charges. A sharper lower bound uses the individual link costs.
* For `m(k+1) ≥ N-1`, the standard strong-coupling condition for plaquettes
  of length at most `k` already implies `(1-2/N) W C_a ≤ V_a ≤ W C_a`.
  These bounds hold simultaneously at all separations and volumes.
* Every partition into nonzero charges has an explicit binding margin
  when `2ρ < (m-1)(N+1)/N`. Discrete concavity for *all* nonzero charges
  holds when `2ρ ≤ (N+1)/N`.

The bounds concern finite-volume ground energies. No thermodynamic limit,
exact Casimir scaling or control at weak coupling is inferred from the
strong-coupling estimates.
-/

open Matrix ManyBody MeasureTheory Finset LGT.RepFunctions LGT.QubitEmbedding

noncomputable section

namespace LGT.YangMills

variable {N : ℕ} [NeZero N] {V E : Type*} [LinearOrder V] [Fintype V]
  [DecidableEq E] [Fintype E] {Λ : Lattice V E} {x y : V} {a : ZMod N}
  {α : Type*} [Fintype α] [DecidableEq α] {T : α → lieAlgebra (specialUnitaryHom (Fin N))}
  {P : Type*} [Fintype P] {w : E → ℝ} {β : P → ℂ} {plaq : P → Σ x : V, Λ.Path x x}

local notation "D₀" => specialUnitaryHom (Fin N)
local notation "G₀" => specialUnitaryGroup (Fin N) ℂ
local notation "C₁" => fundamentalCasimir (Fin N)

variable [MeasurableSpace G₀] [BorelSpace G₀] (μ : Measure G₀)
  [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure]

/-- Difference of the physical ground energies in the presence and absence of
the static exterior charge and its conjugate. The two Hamiltonians share their
electric weights, plaquette paths, and complex magnetic coefficients. -/
def exteriorPotential (Λ : Lattice V E) (T : α → lieAlgebra D₀) (μ : Measure G₀)
    (w : E → ℝ) (β : P → ℂ) (plaq : P → Σ x : V, Λ.Path x x) (x y : V) (a : ZMod N) : ℝ :=
  groundEnergy Λ (staticPair D₀ (exteriorHom N a.val) x y) (pairBasis (CompoundIndex N a.val) x y) μ
    (couplingHamiltonian Λ (staticPair D₀ (exteriorHom N a.val) x y) T w β plaq) -
  groundEnergy Λ (noMatter V D₀) (noMatterBasis V) μ
    (couplingHamiltonian Λ (noMatter V D₀) T w β plaq)

/-- An upper bound by every trail, with arbitrary magnetic couplings.
It holds also at zero charge. -/
theorem exteriorPotential_le (β : P → ℂ) (plaq : P → Σ x : V, Λ.Path x x)
    (hT : IsColourBasis T) (hw : ∀ e, 0 ≤ w e) (hxy : x ≠ y)
    (p : Λ.Path x y) (hp : p.links.card = p.length) (a : ZMod N) :
    exteriorPotential Λ T μ w β plaq x y a ≤ (∑ e ∈ p.links, w e) * fluxCost a := by
  have : Nonempty (CompoundIndex N a.val) := Fintype.card_pos_iff.mp
    (by rw [card_compoundIndex]; exact Nat.choose_pos a.val_lt.le)
  exact sub_le_iff_le_add'.mpr (groundEnergy_staticPair_le μ continuous_specialUnitaryHom
    specialUnitaryHom_mem_unitaryGroup β plaq hT hw (hasEigenEntries_exteriorHom a hT)
    exteriorHom_unitary hxy p hp)

variable {Δ v ρ : ℝ} {k d : ℕ} (hT : IsColourBasis T) (hxy : x ≠ y)
  (hs : IsStrongCoupling Λ N w plaq β C₁ Δ v k d)

local notation "M₀" => staticPair D₀ (exteriorHom N a.val) x y
local notation "B₀" => pairBasis (CompoundIndex N a.val) x y

/-- The static sector is nonempty whenever the two sites are connected. -/
theorem rayleighBounds_nonempty_exterior (a : ZMod N) (hxy : x ≠ y)
    (hpath : Nonempty (Λ.Path x y)) :
    (rayleighBounds (pairBasis (CompoundIndex N a.val) x y) μ
      (couplingHamiltonian Λ (staticPair D₀ (exteriorHom N a.val) x y) T w β plaq)
      (system Λ (staticPair D₀ (exteriorHom N a.val) x y)).physical 0).Nonempty := by
  obtain ⟨p, hp⟩ := Lattice.Path.exists_shortest hpath
  have hp' := p.card_links_eq_length_of_shortest hp
  have hm := exteriorString_mem_physical a hxy p hp'
  have hn := exteriorString_ne_zero a hxy p hp'
  exact rayleighBounds_nonempty (pairBasis (CompoundIndex N a.val) x y) μ
    continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup
    (couplingHamiltonian Λ (staticPair D₀ (exteriorHom N a.val) x y) T w β plaq)
    (k := 0) ((Submodule.span_singleton_le_iff_mem _ _).mpr hm) (finrank_span_singleton hn)

include hT hs in
/-- In the strong-coupling regime, the unconstrained pure vacuum
energy agrees with the physical ground energy in the pure gauge sector. -/
theorem exteriorPotential_eq_minMaxValue_sub (ha : a ≠ 0) :
    exteriorPotential Λ T μ w β plaq x y a =
      minMaxValue B₀ μ (couplingHamiltonian Λ M₀ T w β plaq) (system Λ M₀).physical 0 -
        vacuumEnergy Λ T μ w plaq β := by
  have hN : 2 ≤ N := two_le_of_residue_ne_zero ha
  letI : Fact (1 < N) := ⟨hN⟩
  have hc := hasLinkGap_specialUnitary hT
  rw [exteriorPotential, groundEnergy_eq_minMaxValue _ μ continuous_specialUnitaryHom
    specialUnitaryHom_mem_unitaryGroup, groundEnergy_eq_minMaxValue _ μ
    continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup,
    minMaxValue_physical_zero_eq_of_hasLinkGap continuous_specialUnitaryHom
      specialUnitaryHom_mem_unitaryGroup Λ μ hT hc (by simpa only [Fintype.card_fin] using hs)]

include hT hxy hs in
/-- **Magnetic transport lower bound.** Some trail between the sources is
affordable at the individually discounted edge prices. Its geometry can
depend on the charge and need not minimize the bare electric length. -/
theorem exists_path_le_exteriorPotential (ha : a ≠ 0) (hpath : Nonempty (Λ.Path x y)) :
    ∃ p : Λ.Path x y, p.links.card = p.length ∧
      (∑ e ∈ p.links, effectiveFluxCost (w e) (dressingError v k d) a) ≤
        exteriorPotential Λ T μ w β plaq x y a := by
  have hN : 2 ≤ N := two_le_of_residue_ne_zero ha
  obtain ⟨z, hz, _⟩ := exists_centre_rootN (N := N)
  have hne := rayleighBounds_nonempty_exterior μ (T := T) (w := w) (β := β) (plaq := plaq)
    a hxy hpath
  obtain ⟨l, hl, hF, h⟩ := exists_forest_le_minMaxValue hN hT hz (exterior_charge a hxy hz) hs hne
  obtain ⟨t, ht, _, he⟩ := Lattice.exists_path_of_isForest (neg_ne_zero.mpr ha) hl
    (fun e he ↦ by simpa using he) hF
  rw [he, sum_effectiveFluxCost_path _ _ _ _ ht] at h
  simp only [effectiveFluxCost_neg] at h
  refine ⟨t, ht, ?_⟩
  rw [exteriorPotential_eq_minMaxValue_sub μ hT hs ha]
  exact h

include hT hxy hs in
/-- **Two-sided weighted bound.** A single minimum-weight path works at
every charge. The normalized loss `ρ` may be chosen smaller than `C_F/(k+1)`
if the actual magnetic coupling is weaker. -/
theorem exteriorPotential_mem_Icc (ha : a ≠ 0) {p : Λ.Path x y} (hp : p.IsMinWeight w)
    (hρ : ρ ≤ C₁) (hr : ∀ e, dressingError v k d ≤ w e * ρ) :
    exteriorPotential Λ T μ w β plaq x y a ∈
      Set.Icc ((∑ e ∈ p.links, w e) * effectiveFluxCost 1 ρ a)
        ((∑ e ∈ p.links, w e) * fluxCost a) := by
  have hw (e : E) := le_of_lt (pos_of_mul_pos_left (hs.pos.trans_le (hs.le_link e))
    fundamentalCasimir_nonneg)
  refine ⟨?_, exteriorPotential_le μ β plaq hT hw hxy p hp.1 a⟩
  obtain ⟨t, ht, hl⟩ := exists_path_le_exteriorPotential μ hT hxy hs ha ⟨p⟩
  have hD := effectiveFluxCost_nonneg (r := ρ) zero_le_one (by simpa only [one_mul] using hρ) a
  refine (mul_le_mul_of_nonneg_right (hp.2 t ht) hD).trans (le_trans ?_ hl)
  rw [sum_mul]
  exact sum_le_sum fun e _ ↦ mul_effectiveFluxCost_le (hw e) (hr e) a

omit [Fintype E] [Fintype V] [LinearOrder V] in
/-- The usual strong-coupling hypothesis supplies the relative deduction
on every link. -/
theorem IsStrongCoupling.dressingError_le {N : ℕ} {c : ℝ}
    (hs : IsStrongCoupling Λ N w plaq β c Δ v k d) (e : E) :
    dressingError v k d ≤ w e * (c / (k + 1)) := by
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
  exact hs.weak.trans (hs.le_link e)

include hT hxy hs in
/-- **Uniform leading Casimir law for large charges.** The multiplicative
error bound is independent of the lattice, its link weights and the separation.
No strengthening of the standard strong-coupling inequality is required. -/
theorem exteriorPotential_mem_Icc_of_large_charge (ha : a ≠ 0)
    (hm : N - 1 ≤ (k + 1) * a.valMinAbs.natAbs) {p : Λ.Path x y} (hp : p.IsMinWeight w) :
    exteriorPotential Λ T μ w β plaq x y a ∈
      Set.Icc ((1 - 2 / (N : ℝ)) * ((∑ e ∈ p.links, w e) * fluxCost a))
        ((∑ e ∈ p.links, w e) * fluxCost a) := by
  have hρ : C₁ / (k + 1) ≤ C₁ :=
    div_le_self fundamentalCasimir_nonneg (by simp)
  obtain ⟨hl, hu⟩ := exteriorPotential_mem_Icc μ hT hxy hs ha hp hρ hs.dressingError_le
  refine ⟨le_trans ?_ hl, hu⟩
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left (relative_le_effectiveFluxCost ha (fundamentalCasimir_div_le hm))
    (sum_nonneg fun e _ ↦ ?_)
  exact (pos_of_mul_pos_left (hs.pos.trans_le (hs.le_link e)) fundamentalCasimir_nonneg).le

/-! ### Binding and curvature -/

variable {p : Λ.Path x y} (hp : p.IsMinWeight w)
  (hρ : ρ ≤ C₁) (hr : ∀ e, dressingError v k d ≤ w e * ρ)

include hT hxy hs hp hρ hr in
/-- **Binding against an arbitrary finite family of nonzero charges.** All potentials
refer to the same two endpoints. If the displayed margin is positive, fragmentation
into any number of strings costs energy proportional to the weighted distance,
with no assumptions on the orientations or relative sizes of the fragments. -/
theorem exteriorPotential_add_binding_le_sum {I : Type*} {s : Finset I} {b : I → ZMod N}
    (hb : ∀ i ∈ s, b i ≠ 0) (hs' : 2 ≤ s.card) (he : ∑ i ∈ s, b i = a)
    (hm : 2 ≤ a.valMinAbs.natAbs)
    (hbnd : ρ ≤ (((N : ℝ) + 1) / N) / 2 * ((a.valMinAbs.natAbs : ℝ) - 1)) :
    exteriorPotential Λ T μ w β plaq x y a +
      (∑ e ∈ p.links, w e) * (s.card * ((((N : ℝ) + 1) / N) / 2 *
        ((a.valMinAbs.natAbs : ℝ) - 1) - ρ)) ≤
      ∑ i ∈ s, exteriorPotential Λ T μ w β plaq x y (b i) := by
  have h := fluxCost_add_card_mul_le_sum_effectiveFluxCost (w := 1) (r := ρ)
    zero_le_one hb hs' he hm (by rwa [one_mul])
  simp only [one_mul] at h
  have hw (e : E) := (pos_of_mul_pos_left (hs.pos.trans_le (hs.le_link e))
    fundamentalCasimir_nonneg).le
  refine (add_le_add (exteriorPotential_le μ β plaq hT hw hxy p hp.1 a) le_rfl).trans ?_
  rw [← mul_add]
  refine (mul_le_mul_of_nonneg_left h (sum_nonneg (fun e _ ↦ hw e))).trans ?_
  rw [mul_sum]
  exact sum_le_sum fun i hi ↦ (exteriorPotential_mem_Icc μ hT hxy hs (hb i hi) hp hρ hr).1

include hT hxy hs hp in
/-- **Strict binding at ordinary strong coupling.** In particular for plaquettes of
length at most four one may take `k = 4`. This criterion requires no additional
smallness as the lattice, separation or number of fragments grows. -/
theorem exteriorPotential_lt_sum_of_large_charge {I : Type*} {s : Finset I} {b : I → ZMod N}
    (hb : ∀ i ∈ s, b i ≠ 0) (hs' : 2 ≤ s.card) (he : ∑ i ∈ s, b i = a)
    (hm : N - 1 < (k + 1) * (a.valMinAbs.natAbs - 1)) :
    exteriorPotential Λ T μ w β plaq x y a <
      ∑ i ∈ s, exteriorPotential Λ T μ w β plaq x y (b i) := by
  have hm' : 2 ≤ a.valMinAbs.natAbs := by
    by_contra! h
    rw [Nat.sub_eq_zero_of_le (show a.valMinAbs.natAbs ≤ 1 by omega), mul_zero] at hm
    omega
  have hρ : C₁ / (k + 1) ≤ C₁ := div_le_self fundamentalCasimir_nonneg (by simp)
  have h := fundamentalCasimir_div_lt hm
  refine lt_of_lt_of_le (lt_add_of_pos_right _ ?_)
    (exteriorPotential_add_binding_le_sum μ hT hxy hs hp hρ hs.dressingError_le hb hs' he hm' h.le)
  have hn : p.links.Nonempty := by
    cases p with
    | nil => exact (hxy rfl).elim
    | forward | backward => exact nonempty_insert _ _
  have hw (e : E) := pos_of_mul_pos_left (hs.pos.trans_le (hs.le_link e)) fundamentalCasimir_nonneg
  exact mul_pos (sum_pos (fun e _ ↦ hw e) hn) (mul_pos (by exact_mod_cast (by omega : 0 < s.card))
    (sub_pos.mpr h))

include hT hxy hs hp hρ hr in
/-- **Discrete curvature at all charges**, including the two neighbors of zero.
The margin is strictly positive at `2ρ < (N+1)/N`. -/
theorem exteriorPotential_curvature (ha : a ≠ 0) (hsmall : 2 * ρ ≤ ((N : ℝ) + 1) / N) :
    exteriorPotential Λ T μ w β plaq x y (a + 1) + exteriorPotential Λ T μ w β plaq x y (a - 1) +
      (∑ e ∈ p.links, w e) * (((N : ℝ) + 1) / N - 2 * ρ) ≤
        2 * exteriorPotential Λ T μ w β plaq x y a := by
  have hw (e : E) := (pos_of_mul_pos_left (hs.pos.trans_le (hs.le_link e))
    fundamentalCasimir_nonneg).le
  have hu := exteriorPotential_le μ β plaq hT hw hxy p hp.1
  have hl := (exteriorPotential_mem_Icc μ hT hxy hs ha hp hρ hr).1
  refine (add_le_add (add_le_add (hu (a + 1)) (hu (a - 1))) le_rfl).trans ?_
  rw [← mul_add, ← mul_add]
  refine (mul_le_mul_of_nonneg_left (fluxCost_add_curvature_le_effectiveFluxCost ha hsmall)
    (sum_nonneg (fun e _ ↦ hw e))).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hl (by norm_num)

include hT hxy hs hp hρ hr in
/-- **Two-body binding**, including fusion to a neutral charge. The charge-specific
coefficient is the difference of three bare Casimirs minus two deductions.
For nonzero residues the bare difference is always at least `(N+1)/N`. -/
theorem exteriorPotential_add_binding_le {b : ZMod N} (ha : a ≠ 0) (hb : b ≠ 0)
    (hsmall : 2 * ρ ≤ ((N : ℝ) + 1) / N) :
    exteriorPotential Λ T μ w β plaq x y (a + b) + (∑ e ∈ p.links, w e) *
      (fluxCost a + fluxCost b - fluxCost (a + b) - 2 * ρ) ≤
    exteriorPotential Λ T μ w β plaq x y a + exteriorPotential Λ T μ w β plaq x y b := by
  have hw (e : E) := (pos_of_mul_pos_left (hs.pos.trans_le (hs.le_link e))
    fundamentalCasimir_nonneg).le
  have hl (u : ZMod N) (hu : u ≠ 0) :
      (∑ e ∈ p.links, w e) * (fluxCost u - ρ) ≤ exteriorPotential Λ T μ w β plaq x y u := by
    have hm : (1 : ℝ) ≤ u.valMinAbs.natAbs := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr
        (show u.valMinAbs.natAbs ≠ 0 by simpa using hu)
    have h := le_mul_of_one_le_right (show 0 ≤ ((N : ℝ) + 1) / N by positivity) hm
    have h' := (exteriorPotential_mem_Icc μ hT hxy hs hu hp hρ hr).1
    rwa [effectiveFluxCost_eq_sub hu (by rw [one_mul]; exact hsmall.trans h), one_mul] at h'
  refine (add_le_add (exteriorPotential_le μ β plaq hT hw hxy p hp.1 (a + b)) le_rfl).trans ?_
  exact le_trans (le_of_eq (by ring)) (add_le_add (hl a ha) (hl b hb))

end LGT.YangMills
