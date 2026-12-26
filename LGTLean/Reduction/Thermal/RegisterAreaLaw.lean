/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.ShiftRegister
import LGTLean.Reduction.Thermal.AreaLaw
import LGTLean.Reduction.Thermal.OnsiteEnergy

/-!
# The area law for integer variables, uniformly in the cutoff

The link variable of a `U(1)` gauge theory is an integer flux with the electric energy
`φ(l) ≥ Δ |l|`, and the area law of `LGTLean.Reduction.Thermal.AreaLaw` for a finite group, with
`log |G|` for every boundary vertex, says nothing when the cutoff of the flux is removed. Here the
electric energy replaces the cutoff.

* `LGT.Thermal.incidenceLaw`: Gauss' law with integer coefficients.
* `LGT.Thermal.mul_sum_meanAbs_le`: in the thermal state, `Δ ∑_s ⟨|l_s|⟩` is at most a constant
  times the volume. The constant depends on the coefficients of the Hamiltonian, on `β` and on `Δ`
  and not on the finite set `R` of values of the variables.
* `LGT.Thermal.regionMutualInformation_register_le`: the area law for one region, with the mean
  absolute flux at the boundary vertices.
* `LGT.Thermal.sum_regionMutualInformation_le`: **the area law for a family of regions**, uniformly
  in the cutoff, if every variable contributes to the flux through one boundary at most and every
  term of the Hamiltonian crosses one boundary at most. The mean absolute flux is bounded only after
  summation over the volume, so the mutual information is bounded only after summation over a family
  such as all parallel hyperplanes. The concavity of the logarithm gives the bound
  `1 + log (3 + 2 A)` for a boundary vertex, with the density `A` of the flux.

The statements and their proofs are the library's own; see `LGTLean.Reduction.Thermal.AreaLaw` for
the sources of the argument for one region.
-/

open scoped Matrix ComplexOrder MatrixOrder Kronecker Matrix.Norms.L2Operator
open Matrix ManyBody

noncomputable section

namespace LGT

open FluxTail

namespace Thermal

/-! ### Gauss' law with integer coefficients -/

section Incidence

variable {E U G : Type*} [Fintype E] [DecidableEq E] [AddCommGroup G]

/-- **Gauss' law `∑_s ε(u, s) l_s = c(u)`** with integer coefficients, for variables `l_s` in a
finite part `R` of an abelian group. For a lattice gauge theory `s` is a link or a matter site, and
`ε(u, s)` is `1` if the link starts at `u`, `-1` if it ends at `u`, and the sign of the matter
charge for the matter at `u`. -/
def incidenceLaw (R : Finset G) (ε : U → E → ℤ) (c : U → G) : GaussLaw (fun _ : E ↦ R) U G where
  charge u s x := ε u s • (x : G)
  background := c
  star u := Finset.univ.filter fun s ↦ ε u s ≠ 0
  charge_eq_zero u s hs x := by
    have h : ε u s = 0 := by simpa using hs
    rw [h, zero_smul]

omit [DecidableEq E] in
theorem isPhysical_incidenceLaw {R : Finset G} {ε : U → E → ℤ} {c : U → G} {l : E → R} :
    (incidenceLaw R ε c).IsPhysical l ↔ ∀ u, ∑ s, ε u s • (l s : G) = c u := Iff.rfl

end Incidence

/-! ### The terms across the boundary -/

section Crossing

variable {E G K : Type*} [Fintype E] [DecidableEq E] [AddCommGroup G] [DecidableEq G] [Fintype K]
  {R : Finset G} {φ : E → G → ℝ} {a : K → (E → G) → ℂ} {w : K → E → G} {p : K → Finset E}
  (ha : ∀ k x y, (∀ i ∈ p k, x i = y i) → a k x = a k y) (hw : ∀ k i, w k i ≠ 0 → i ∈ p k)

/-- **The terms on single sites do not cross a cut**, and the others have norm at most `2 C`. -/
theorem sum_norm_crossingTerms_le {C : K → ℝ} (hC : ∀ k x, ‖a k x‖ ≤ C k) (D : Finset E) :
    ∑ i ∈ crossingTerms (Sum.elim (fun e ↦ {e}) p : E ⊕ K → Finset E) D,
        ‖(shiftInteraction R φ ha hw).term i‖ ≤
      2 * ∑ k ∈ crossingTerms p D, C k := by
  have h : crossingTerms (Sum.elim (fun e ↦ {e}) p : E ⊕ K → Finset E) D =
      (crossingTerms p D).map Function.Embedding.inr := by
    ext i
    rw [mem_crossingTerms, Finset.mem_map]
    rcases i with e | k
    · simp only [Sum.elim_inl, Finset.mem_singleton, exists_eq_left, Function.Embedding.inr_apply,
        reduceCtorEq, and_false, exists_false, iff_false, not_and, not_not, imp_self]
    · simp only [Sum.elim_inr, Function.Embedding.inr_apply, Sum.inr.injEq, exists_eq_right,
        mem_crossingTerms]
  rw [h, Finset.sum_map, Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ ↦
    norm_hopMatrix_le ((norm_nonneg _).trans (hC k 0)) (hC k) _

theorem isHermitian_hamiltonian_shiftInteraction :
    (shiftInteraction R φ ha hw).hamiltonian.IsHermitian :=
  ManyBody.Interaction.isHermitian_hamiltonian fun j ↦ isHermitian_shiftInteraction ha hw j

end Crossing

section Integer

variable {E U K : Type*} [Fintype E] [DecidableEq E] [Fintype U] [Fintype K] {R : Finset ℤ}
  {φ : E → ℤ → ℝ} {a : K → (E → ℤ) → ℂ} {w : K → E → ℤ} {p : K → Finset E}
  (ha : ∀ k x y, (∀ i ∈ p k, x i = y i) → a k x = a k y) (hw : ∀ k i, w k i ≠ 0 → i ∈ p k)
  {ε : U → E → ℤ} {c : U → ℤ} {C : K → ℝ} {Δ β : ℝ}

/-- **The mean absolute value of a variable**, `⟨|l_s|⟩`. -/
def meanAbs (ρ : Matrix (E → R) (E → R) ℂ) (s : E) : ℝ := ∑ l, (ρ l l).re * |((l s : ℤ) : ℝ)|

/-- **The mean values of the variables in the thermal state**, uniformly in the register. The energy
of every variable is at least `Δ |l_s|`; `l₀` is a configuration that obeys Gauss' law. -/
theorem mul_sum_meanAbs_le (hC : ∀ k x, ‖a k x‖ ≤ C k) (hΔ : 0 < Δ) (hβ : 0 < β)
    (hφ : ∀ (s : E) (z : ℤ), Δ * |(z : ℝ)| ≤ φ s z) {l₀ : E → R}
    (hl₀ : (incidenceLaw R ε c).IsPhysical l₀) :
    Δ * ∑ s, meanAbs ((incidenceLaw R ε c).thermalState
        (β • (shiftInteraction R φ ha hw).hamiltonian)) s ≤
      2 * ∑ s, φ s (l₀ s) + 8 * ∑ k, C k +
        2 / β * (Fintype.card E * Real.log (1 + 4 / (β * Δ))) := by
  set H := (shiftInteraction R φ ha hw).hamiltonian
  set ρ := (incidenceLaw R ε c).thermalState (β • H)
  have hH := isHermitian_hamiltonian_shiftInteraction (R := R) (φ := φ) ha hw
  have hW : (β • ∑ k, hopMatrix (R := R) (a k) (w k)).IsHermitian :=
    IsHermitian.smul (isSelfAdjoint_sum Finset.univ fun k _ ↦
      (isHermitian_hopMatrix (a k) (w k)).isSelfAdjoint).isHermitian (IsSelfAdjoint.all β)
  have h1 : β • H = (diagonal fun l : E → R ↦ ((β * ∑ s, φ s (l s) : ℝ) : ℂ)) +
      β • ∑ k, hopMatrix (a k) (w k) := by
    change β • (shiftInteraction R φ ha hw).hamiltonian = _
    rw [hamiltonian_shiftInteraction, smul_add]
    congr 1
    ext l l'
    by_cases h : l = l' <;> simp [h]
  have h2 := sum_constrainedGibbs_mul_le (C := (incidenceLaw R ε c).IsPhysical)
    (ε := fun l : E → R ↦ β * ∑ s, φ s (l s)) hW hl₀
  rw [← h1] at h2
  have hρ : ρ.PosSemidef :=
    GaussLaw.posSemidef_thermalState ⟨l₀, hl₀⟩ (hH.smul (IsSelfAdjoint.all β))
  have h3 : β * (Δ * ∑ s, meanAbs ρ s) ≤ ∑ l, (ρ l l).re * (β * ∑ s, φ s (l s)) := by
    have h : β * (Δ * ∑ s, meanAbs ρ s) =
        ∑ l, (ρ l l).re * (β * ∑ s, Δ * |((l s : ℤ) : ℝ)|) := by
      simp only [meanAbs, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
    rw [h]
    refine Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_left ?_
      (Complex.nonneg_iff.1 (hρ.diag_nonneg (i := l))).1
    gcongr with s
    exact hφ s _
  have h4 : ‖β • ∑ k, hopMatrix (R := R) (a k) (w k)‖ ≤ β * (2 * ∑ k, C k) := by
    rw [norm_smul, Real.norm_of_nonneg hβ.le, Finset.mul_sum]
    gcongr
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦
      norm_hopMatrix_le ((norm_nonneg _).trans (hC k 0)) (hC k) _)
  have h5 : Real.log (∑ l : E → R, Real.exp (-(β * (∑ s, φ s (l s)) / 2))) ≤
      Fintype.card E * Real.log (1 + 4 / (β * Δ)) := by
    have h6 := log_sum_exp_neg_sum (fun s (x : R) ↦ β * φ s x / 2) fun s ↦ ⟨l₀ s⟩
    have h7 (l : E → R) : β * (∑ s, φ s (l s)) / 2 = ∑ s, β * φ s (l s) / 2 := by
      rw [Finset.mul_sum, Finset.sum_div]
    simp only [h7]
    refine h6.trans_le ((Finset.sum_le_card_nsmul _ _ _ fun s _ ↦ ?_).trans_eq
      (nsmul_eq_mul _ _))
    refine Real.log_le_log (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨l₀ s, Finset.mem_univ _⟩) ?_
    calc ∑ x : R, Real.exp (-(β * φ s x / 2))
        ≤ ∑ x : R, Real.exp (-(β * Δ / 2 * |((x : ℤ) : ℝ)|)) := by
          refine Finset.sum_le_sum fun x _ ↦ Real.exp_le_exp.2 (neg_le_neg ?_)
          have := mul_le_mul_of_nonneg_left (hφ s x) hβ.le
          linarith
      _ = ∑ z ∈ R, Real.exp (-(β * Δ / 2 * |(z : ℝ)|)) :=
          Finset.sum_coe_sort R fun z ↦ Real.exp (-(β * Δ / 2 * |(z : ℝ)|))
      _ ≤ 1 + 2 / (β * Δ / 2) := sum_exp_neg_abs_le (by positivity) R
      _ = 1 + 4 / (β * Δ) := by field_simp; ring
  have h8 := h3.trans h2
  rw [← mul_le_mul_iff_right₀ hβ]
  calc β * (Δ * ∑ s, meanAbs ρ s) ≤ _ := h8
    _ ≤ 2 * (β * ∑ s, φ s (l₀ s) + 2 * (β * (2 * ∑ k, C k)) +
        Fintype.card E * Real.log (1 + 4 / (β * Δ))) := by gcongr
    _ = _ := by field_simp; ring

/-- **The area law for one cut**: at every temperature, the mutual information of the region `D` and
its complement is at most `∑_u (1 + log (3 + 2 ⟨|d_u|⟩)) + 4 β ∑_k C_k`, where `u` runs over the
vertices of the boundary and `k` over the terms across the boundary. -/
theorem regionMutualInformation_register_le (hC : ∀ k x, ‖a k x‖ ≤ C k) (hβ : 0 ≤ β)
    (hne : ∃ l, (incidenceLaw R ε c).IsPhysical l) (D : Finset E) :
    regionMutualInformation ((incidenceLaw R ε c).thermalState
        (β • (shiftInteraction R φ ha hw).hamiltonian)) D ≤
      ∑ u ∈ (incidenceLaw R ε c).boundary D,
          (1 + Real.log (3 + 2 * (incidenceLaw R ε c).meanFlux ((incidenceLaw R ε c).thermalState
            (β • (shiftInteraction R φ ha hw).hamiltonian)) D u)) +
        4 * β * ∑ k ∈ crossingTerms p D, C k := by
  refine (GaussLaw.regionMutualInformation_le_sum_log (shiftInteraction R φ ha hw) hne
    (isHermitian_hamiltonian_shiftInteraction ha hw) β D).trans (add_le_add_right ?_ _)
  rw [abs_of_nonneg hβ]
  have h := mul_le_mul_of_nonneg_left (sum_norm_crossingTerms_le (R := R) (φ := φ) ha hw hC D)
    (by positivity : 0 ≤ 2 * β)
  linarith

omit [Fintype U] in
/-- The mean absolute flux is at most the sum of the mean absolute values of the variables at the
vertex. -/
theorem meanFlux_le {ρ : Matrix (E → R) (E → R) ℂ} (hρ : ρ.PosSemidef) (D : Finset E) (u : U) :
    (incidenceLaw R ε c).meanFlux ρ D u ≤ ∑ s ∈ D, |(ε u s : ℝ)| * meanAbs ρ s := by
  have h : ∑ s ∈ D, |(ε u s : ℝ)| * meanAbs ρ s =
      ∑ l, (ρ l l).re * ∑ s ∈ D, |(ε u s : ℝ)| * |((l s : ℤ) : ℝ)| := by
    simp only [meanAbs, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
  rw [h, GaussLaw.meanFlux]
  refine Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_left ?_
    (Complex.nonneg_iff.1 (hρ.diag_nonneg (i := l))).1
  rw [Int.cast_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ ↦ ?_)
  change |((ε u s • (l s : ℤ) : ℤ) : ℝ)| ≤ _
  rw [smul_eq_mul, Int.cast_mul, abs_mul]

/-- **The area law on average over a family of cuts, uniformly in the register.** Let `D_j` be
regions such that every variable contributes at most once to the fluxes through the boundaries
`∂D_j`, and such that every term of the Hamiltonian crosses at most one of them. Let the energy of
every variable be at least `Δ |l_s|`, let `n > 0` be at least the number of the boundary vertices of
all cuts, and let `A` bound the energy density,

`2 ∑_s φ_s(l₀) + 8 ∑_k C_k + (2/β) |E| log (1 + 4/(β Δ)) ≤ Δ A n`

for one configuration `l₀` that obeys Gauss' law. Then the sum over the cuts of the mutual
information of `D_j` and its complement is at most `n (1 + log (3 + 2 A)) + 4 β ∑_k C_k`. The
register does not enter. -/
theorem sum_regionMutualInformation_le {J : Type*} [Fintype J] {D : J → Finset E}
    (hC : ∀ k x, ‖a k x‖ ≤ C k) (hΔ : 0 < Δ) (hβ : 0 < β)
    (hφ : ∀ (s : E) (z : ℤ), Δ * |(z : ℝ)| ≤ φ s z) {l₀ : E → R}
    (hl₀ : (incidenceLaw R ε c).IsPhysical l₀)
    (h1 : ∀ s, ∑ j, ∑ u ∈ (incidenceLaw R ε c).boundary (D j),
      (if s ∈ D j then |(ε u s : ℝ)| else 0) ≤ 1)
    (h2 : ∀ k j j', k ∈ crossingTerms p (D j) → k ∈ crossingTerms p (D j') → j = j') {A : ℝ}
    {n : ℝ} (hn' : 0 < n) (hn : ∑ j, (((incidenceLaw R ε c).boundary (D j)).card : ℝ) ≤ n)
    (hA : 2 * ∑ s, φ s (l₀ s) + 8 * ∑ k, C k +
        2 / β * (Fintype.card E * Real.log (1 + 4 / (β * Δ))) ≤
      Δ * A * n) :
    ∑ j, regionMutualInformation ((incidenceLaw R ε c).thermalState
        (β • (shiftInteraction R φ ha hw).hamiltonian)) (D j) ≤
      n * (1 + Real.log (3 + 2 * A)) + 4 * β * ∑ k, C k := by
  set ρ := (incidenceLaw R ε c).thermalState (β • (shiftInteraction R φ ha hw).hamiltonian)
  have hρ : ρ.PosSemidef := GaussLaw.posSemidef_thermalState ⟨l₀, hl₀⟩
    ((isHermitian_hamiltonian_shiftInteraction ha hw).smul (IsSelfAdjoint.all β))
  have hm0 (s : E) : 0 ≤ meanAbs ρ s := Finset.sum_nonneg fun l _ ↦
    mul_nonneg (Complex.nonneg_iff.1 (hρ.diag_nonneg (i := l))).1 (abs_nonneg _)
  -- the mean values of the variables
  have h3 : ∑ s, meanAbs ρ s ≤ A * n := by
    have h := (mul_sum_meanAbs_le ha hw hC hΔ hβ hφ hl₀).trans hA
    rw [mul_assoc] at h
    exact (mul_le_mul_iff_right₀ hΔ).1 h
  have hA0 : 0 ≤ A := by
    by_contra hneg
    have := mul_neg_of_neg_of_pos (not_le.1 hneg) hn'
    linarith [Finset.sum_nonneg fun s (_ : s ∈ Finset.univ) ↦ hm0 s]
  -- the mean fluxes through the boundaries
  have h4 : ∑ j, ∑ u ∈ (incidenceLaw R ε c).boundary (D j),
      (incidenceLaw R ε c).meanFlux ρ (D j) u ≤ A * n := by
    refine le_trans ?_ h3
    calc _ ≤ ∑ j, ∑ u ∈ (incidenceLaw R ε c).boundary (D j),
          ∑ s, (if s ∈ D j then |(ε u s : ℝ)| else 0) * meanAbs ρ s := by
          refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun u _ ↦
            (meanFlux_le hρ (D j) u).trans_eq ?_
          simp only [ite_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
      _ = ∑ s, (∑ j, ∑ u ∈ (incidenceLaw R ε c).boundary (D j),
          (if s ∈ D j then |(ε u s : ℝ)| else 0)) * meanAbs ρ s := by
          simp only [Finset.sum_mul]
          refine (Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm).trans ?_
          exact Finset.sum_comm
      _ ≤ ∑ s, 1 * meanAbs ρ s :=
          Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_right (h1 s) (hm0 s)
      _ = _ := by simp only [one_mul]
  -- the concavity of the logarithm
  have h5 (m : ℝ) (hm : 0 ≤ m) : 1 + Real.log (3 + 2 * m) ≤
      1 + Real.log (3 + 2 * A) + 2 / (3 + 2 * A) * (m - A) := by
    have h := Real.log_le_sub_one_of_pos (x := (3 + 2 * m) / (3 + 2 * A)) (by positivity)
    rw [Real.log_div (by positivity) (by positivity)] at h
    have h' : (3 + 2 * m) / (3 + 2 * A) - 1 = 2 / (3 + 2 * A) * (m - A) := by
      field_simp
      ring
    linarith
  have h6 : ∑ j, ∑ u ∈ (incidenceLaw R ε c).boundary (D j),
      (1 + Real.log (3 + 2 * (incidenceLaw R ε c).meanFlux ρ (D j) u)) ≤
        n * (1 + Real.log (3 + 2 * A)) := by
    set N := ∑ j, (((incidenceLaw R ε c).boundary (D j)).card : ℝ)
    set T := ∑ j, ∑ u ∈ (incidenceLaw R ε c).boundary (D j),
      (incidenceLaw R ε c).meanFlux ρ (D j) u
    have h7 : ∑ j, ∑ u ∈ (incidenceLaw R ε c).boundary (D j),
        (1 + Real.log (3 + 2 * A) +
          2 / (3 + 2 * A) * ((incidenceLaw R ε c).meanFlux ρ (D j) u - A)) =
        N * (1 + Real.log (3 + 2 * A) - 2 / (3 + 2 * A) * A) + 2 / (3 + 2 * A) * T := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
        Finset.sum_const, nsmul_eq_mul, N, T, ← Finset.sum_mul]
      ring
    have h8 : 0 ≤ 1 + Real.log (3 + 2 * A) - 2 / (3 + 2 * A) * A := by
      have h : 2 / (3 + 2 * A) * A ≤ 1 := by
        rw [div_mul_eq_mul_div, div_le_one (by positivity)]
        linarith
      linarith [Real.log_nonneg (by linarith : 1 ≤ 3 + 2 * A)]
    refine (Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun u _ ↦ h5 _ ?_).trans (h7.trans_le ?_)
    · exact Finset.sum_nonneg fun l _ ↦
        mul_nonneg (Complex.nonneg_iff.1 (hρ.diag_nonneg (i := l))).1 (abs_nonneg _)
    · calc _ ≤ n * (1 + Real.log (3 + 2 * A) - 2 / (3 + 2 * A) * A) +
            2 / (3 + 2 * A) * (A * n) := by gcongr
        _ = _ := by ring
  -- the terms across the boundaries
  have h9 : ∑ j, ∑ k ∈ crossingTerms p (D j), C k ≤ ∑ k, C k := by
    classical
    rw [← Finset.sum_biUnion fun j _ j' _ hjj' ↦ Finset.disjoint_left.2 fun k hk hk' ↦
      hjj' (h2 k j j' hk hk')]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun k _ _ ↦ (norm_nonneg _).trans (hC k 0)
  calc _ ≤ ∑ j, (∑ u ∈ (incidenceLaw R ε c).boundary (D j),
          (1 + Real.log (3 + 2 * (incidenceLaw R ε c).meanFlux ρ (D j) u)) +
        4 * β * ∑ k ∈ crossingTerms p (D j), C k) :=
        Finset.sum_le_sum fun j _ ↦
          regionMutualInformation_register_le ha hw hC hβ.le ⟨l₀, hl₀⟩ (D j)
    _ ≤ _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        gcongr

end Integer

end Thermal

end LGT
