/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.PlaquetteExchange
import LGTLean.Models.YangMills.SquareExchange
import LGTLean.Examples.GlueballDispersion
import LGTLean.Models.YangMills.PlaquetteTriples
import LGTLean.Reduction.GroundStateSectorOn

/-!
# Second-order matrix elements between two different plaquette loops of `SU(N)`

On the torus `(ℤ/L)^D`, `L ≥ 3`, with gauge group `SU(N)`, `N ≥ 3`, let `H₀ = a ∑_e E_e²` and
`V = ∑_p (β_p tr U_p + h.c.)`. Let `|i⟩ = tr U_i |0⟩` and `|i, j⟩ = tr U_i tr U_j |0⟩` be the
states of one and of two oriented plaquette loops on the vacuum of `H₀` (`hb.orientedSquare`,
`hb.twoSquares`), and `ε₀ = 4 a C_F` the energy of one loop. For loops around different plaquettes

    ⟨i, j| (H₀ - ε₀)⁻¹ |i, j⟩ = 1 / ε₀ + s(i, j) / a.

Here `s(i, j) = squareExchange N i j` is `0` without a common link, and a common link contributes
`parallelExchange N` or `oppositeExchange N`, according to whether the loops traverse it in the
same or in the opposite direction. The term `1 / ε₀` cancels against the second-order energy of
the vacuum, so the second-order matrix element between `|i⟩` and `|j⟩` is `-β_i β̄_j s(i, j) / a`,
where a reversed loop has the conjugate coefficient.

The two values come from the decomposition of `ℂ^N ⊗ ℂ^N` and `ℂ^N ⊗ (ℂ^N)*` on the common link.

## Main results

* `LGT.YangMills.IsLinkBasis.resolventForm_distinct`: the first formula.
* `LGT.YangMills.IsLinkBasis.secondForm_exchange`: the second-order matrix element.
* `LGT.YangMills.IsLinkBasis.firstForm_at_origin`: the first order vanishes between plaquettes at
  different sites.
-/

open Matrix ManyBody MeasureTheory LGT.CompactGroup LGT.FluxTail LGT.PatternGap
  LGT.ProductVacuum LGT.RepFunctions
open scoped InnerProductSpace lp

noncomputable section

namespace LGT.YangMills

open MatterSites

/-- For `N ≥ 3` the coefficient of a common link traversed in the same direction is positive. -/
theorem parallelExchange_pos {N : ℕ} (hN : 3 ≤ N) : 0 < parallelExchange N := by
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 (by omega)
  have hc : 0 < fundamentalCasimir (Fin N) := fundamentalCasimir_pos
  have hn : (3 : ℝ) ≤ N := by exact_mod_cast hN
  exact div_pos (by positivity) (by nlinarith)

/-- For `N ≥ 3` a common link traversed in opposite directions has the larger coefficient. -/
theorem parallelExchange_lt_oppositeExchange {N : ℕ} (hN : 3 ≤ N) :
    parallelExchange N < oppositeExchange N := by
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 (by omega)
  have hc : 0 < fundamentalCasimir (Fin N) := fundamentalCasimir_pos
  have hn : (3 : ℝ) ≤ N := by exact_mod_cast hN
  exact div_lt_div_of_pos_left (by positivity) (by nlinarith) (by nlinarith)

private theorem parallel_channels {N : ℕ} (hN : 3 ≤ N) :
    let c := fundamentalCasimir (Fin N)
    let A := antisymmetricCasimir N
    let w := 2⁻¹ * (1 - (N : ℝ)⁻¹)
    (2 * c + A)⁻¹ * w + (2 * c + (A + 2))⁻¹ * (1 - w) =
      (4 * c)⁻¹ + parallelExchange N := by
  have hn : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have h : (0 : ℝ) < N := by linarith
  have hc : (0 : ℝ) < (N : ℝ) ^ 2 - 1 := by nlinarith
  have ha : (0 : ℝ) < (N : ℝ) - 2 := by linarith
  have hs : (0 : ℝ) < 4 * (N : ℝ) ^ 2 - 9 := by nlinarith
  simp only [parallelExchange, fundamentalCasimir, antisymmetricCasimir, Fintype.card_fin]
  field_simp
  ring_nf at hs ⊢
  field_simp [hs.ne']
  ring

private theorem opposite_channels {N : ℕ} (hN : 3 ≤ N) :
    let c := fundamentalCasimir (Fin N)
    (2 * c)⁻¹ * ((N : ℝ)⁻¹ ^ 2) + (2 * c + N)⁻¹ * (1 - (N : ℝ)⁻¹ ^ 2) =
      (4 * c)⁻¹ + oppositeExchange N := by
  have hn : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have h : (0 : ℝ) < N := by linarith
  have hc : (0 : ℝ) < (N : ℝ) ^ 2 - 1 := by nlinarith
  have hs : (0 : ℝ) < 2 * (N : ℝ) ^ 2 - 1 := by nlinarith
  simp only [oppositeExchange, fundamentalCasimir, Fintype.card_fin]
  field_simp [hs.ne']
  ring

section Pairs

variable {N L D : ℕ}

theorem squareExchange_nonneg (hN : 3 ≤ N) (i j : PlaquetteIndex L D × Bool) :
    0 ≤ squareExchange N i j := by
  have h := parallelExchange_pos hN
  exact Finset.sum_nonneg fun _ _ ↦ ite_nonneg h.le
    (h.le.trans (parallelExchange_lt_oppositeExchange hN).le)

/-- If two plaquettes have a common link and `N ≥ 3`, then
`squareExchange N i j ≥ parallelExchange N`. -/
theorem parallelExchange_le_squareExchange (hN : 3 ≤ N) {i j : PlaquetteIndex L D × Bool}
    (h : ¬Disjoint (hypercubicSquares L D i.1).2.links
      (hypercubicSquares L D j.1).2.links) :
    parallelExchange N ≤ squareExchange N i j := by
  obtain ⟨e, he, hj⟩ := Finset.not_disjoint_iff.1 h
  have hp := parallelExchange_pos hN
  unfold squareExchange
  refine le_trans ?_ (Finset.single_le_sum (f := fun f ↦ if squareDirection i f =
    squareDirection j f then parallelExchange N else oppositeExchange N)
    (fun _ _ ↦ ite_nonneg hp.le (hp.le.trans (parallelExchange_lt_oppositeExchange hN).le))
    (Finset.mem_inter.2 ⟨he, hj⟩))
  split_ifs
  · exact le_rfl
  · exact (parallelExchange_lt_oppositeExchange hN).le

theorem squareExchange_comm (N : ℕ) (i j : PlaquetteIndex L D × Bool) :
    squareExchange N i j = squareExchange N j i := by
  rw [squareExchange, squareExchange, Finset.inter_comm]
  exact Finset.sum_congr rfl fun e _ ↦ by simp only [eq_comm (a := squareDirection i e)]

/-- The coefficient does not change if both orientations are reversed. -/
theorem squareExchange_flipDir [Fact (1 < L)] (N : ℕ) (i j : PlaquetteIndex L D × Bool) :
    squareExchange N (flipDir i) (flipDir j) = squareExchange N i j := by
  rw [squareExchange, squareExchange, show (flipDir i).1 = i.1 from rfl,
    show (flipDir j).1 = j.1 from rfl]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  rw [squareDirection_flipDir (Finset.mem_inter.1 he).1,
    squareDirection_flipDir (Finset.mem_inter.1 he).2]
  simp

/-- The sum of the coefficients of `j` with its two orientations is the number of common links times
`parallelExchange N + oppositeExchange N`. -/
theorem squareExchange_add_flipDir [Fact (1 < L)] (N : ℕ)
    (i j : PlaquetteIndex L D × Bool) :
    squareExchange N i j + squareExchange N i (flipDir j) =
      ((hypercubicSquares L D i.1).2.links ∩ (hypercubicSquares L D j.1).2.links).card *
        (parallelExchange N + oppositeExchange N) := by
  rw [squareExchange, squareExchange, show (flipDir j).1 = j.1 from rfl,
    ← Finset.sum_add_distrib, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  rw [squareDirection_flipDir (i := j) (Finset.mem_inter.1 he).2]
  cases squareDirection i e <;> cases squareDirection j e <;> simp [add_comm]


end Pairs

variable {N : ℕ} [MeasurableSpace (specialUnitaryGroup (Fin N) ℂ)]
  [BorelSpace (specialUnitaryGroup (Fin N) ℂ)] {μ : Measure (specialUnitaryGroup (Fin N) ℂ)}
  [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] {ι' : Type*} [Fintype ι'] [DecidableEq ι']
  {T : ι' → lieAlgebra (specialUnitaryHom (Fin N))} {κ : Type*}
  {b : Module.Basis κ ℂ (Space (specialUnitaryHom (Fin N)))} {ev : κ → ℝ} {o : κ} {c₀ : ℝ}
  (hb : IsLinkBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem
    T b ev o c₀)
  (hT : IsColourBasis T) {L D : ℕ} [NeZero L]

include hb hT

/-- If the different plaquettes `i` and `j` have no common link, `|i, j⟩` has the energy `2 ε₀`, and
`⟨i, j| (H₀ - ε₀)⁻¹ |i, j⟩ = 1 / ε₀`. -/
theorem IsLinkBasis.resolventForm_separated (hN : 3 ≤ N) (hL : 3 ≤ L)
    {i j : PlaquetteIndex L D × Bool} (hij : i.1 ≠ j.1)
    (he : Disjoint (hypercubicSquares L D i.1).2.links (hypercubicSquares L D j.1).2.links)
    (a : ℝ) :
    let E := a * (4 * fundamentalCasimir (Fin N))
    resolventForm (fun x ↦ ∑ e, a * ev (x e)) E (hb.twoSquares i j) (hb.twoSquares i j) =
      ((E⁻¹ : ℝ) : ℂ) := by
  have : NeZero N := ⟨by omega⟩
  have : Fact (1 < L) := ⟨by omega⟩
  have hC := hT.sum_mul_self_eq_fundamentalCasimir
  dsimp only
  rw [resolventForm_one_level (r := a * (4 * fundamentalCasimir (Fin N))) _ (fun x hx ↦ ?_),
    inner_self_eq_norm_sq_to_K,
    hb.norm_twoSquares hC (fun _ ↦ mem_range_scalar_of_commute_specialUnitary) hL hij]
  · simp
  rw [hb.energy_twoSquares_disjoint hC he hx]
  ring

/-- If `i` and `j` have exactly the link `e` in common and traverse it in the same direction, then
`⟨i, j| (H₀ - ε₀)⁻¹ |i, j⟩ = 1 / ε₀ + parallelExchange N / a`. The antisymmetric tensors on `e` have
the weight `(1 - 1/N) / 2`, and the symmetric ones the rest. -/
theorem IsLinkBasis.resolventForm_parallel (hN : 3 ≤ N) (hL : 3 ≤ L)
    {i j : PlaquetteIndex L D × Bool} (hij : i.1 ≠ j.1)
    {e : (Fin D → ZMod L) × Fin D}
    (he : (hypercubicSquares L D i.1).2.links ∩ (hypercubicSquares L D j.1).2.links = {e})
    (hd : squareDirection i e = squareDirection j e) (a : ℝ) :
    let E := a * (4 * fundamentalCasimir (Fin N))
    resolventForm (fun x ↦ ∑ e, a * ev (x e)) E (hb.twoSquares i j) (hb.twoSquares i j) =
      ((E⁻¹ + a⁻¹ * parallelExchange N : ℝ) : ℂ) := by
  have : NeZero N := ⟨by omega⟩
  have : Fact (1 < L) := ⟨by omega⟩
  have hC := hT.sum_mul_self_eq_fundamentalCasimir
  obtain ⟨hi, hj⟩ := Finset.mem_inter.1 (he.symm ▸ Finset.mem_singleton_self e :
    e ∈ (hypercubicSquares L D i.1).2.links ∩ (hypercubicSquares L D j.1).2.links)
  obtain ⟨hs, hw⟩ := hb.twoSquares_parallel hC hT mem_lieAlgebra_specialUnitary
    (fun _ ↦ mem_range_scalar_of_commute_specialUnitary) hL hij hi hj hd
  rw [Fintype.card_fin] at hs hw
  let c := fundamentalCasimir (Fin N)
  let A := antisymmetricCasimir N
  dsimp only
  rw [resolventForm_split (r := a * (2 * c + A)) (s := a * (2 * c + (A + 2))) _
    {x | ev (x e) = A} (fun x hx hz ↦ ?_) (fun x hx hz ↦ ?_), hw, inner_self_eq_norm_sq_to_K,
    hb.norm_twoSquares hC (fun _ ↦ mem_range_scalar_of_commute_specialUnitary) hL hij]
  · have eq := congrArg (fun x : ℝ ↦ ((x : ℝ) : ℂ)) (parallel_channels hN)
    dsimp only [c, A] at *
    simp only [_root_.mul_inv_rev]
    push_cast at eq ⊢
    linear_combination (a : ℂ)⁻¹ * eq
  · rw [hb.energy_twoSquares_shared hC he hz, show ev (x e) = A from hx]
    dsimp only [c]
    ring
  · rw [hb.energy_twoSquares_shared hC he hz, (hs x hz).resolve_left hx]
    dsimp only [c, A]
    ring

/-- If `i` and `j` have exactly the link `e` in common and traverse it in opposite directions, then
`⟨i, j| (H₀ - ε₀)⁻¹ |i, j⟩ = 1 / ε₀ + oppositeExchange N / a`. The trivial representation on `e` has
the weight `1 / N²`, and the adjoint one the rest. -/
theorem IsLinkBasis.resolventForm_opposite (hN : 3 ≤ N) (hL : 3 ≤ L)
    {i j : PlaquetteIndex L D × Bool} (hij : i.1 ≠ j.1)
    {e : (Fin D → ZMod L) × Fin D}
    (he : (hypercubicSquares L D i.1).2.links ∩ (hypercubicSquares L D j.1).2.links = {e})
    (hd : squareDirection i e ≠ squareDirection j e) (a : ℝ) :
    let E := a * (4 * fundamentalCasimir (Fin N))
    resolventForm (fun x ↦ ∑ e, a * ev (x e)) E (hb.twoSquares i j) (hb.twoSquares i j) =
      ((E⁻¹ + a⁻¹ * oppositeExchange N : ℝ) : ℂ) := by
  have : NeZero N := ⟨by omega⟩
  have : Fact (1 < L) := ⟨by omega⟩
  have hC := hT.sum_mul_self_eq_fundamentalCasimir
  obtain ⟨hs, hw⟩ := hb.twoSquares_opposite hT mem_lieAlgebra_specialUnitary
    (fun _ ↦ mem_range_scalar_of_commute_specialUnitary) hL hij he hd
  rw [Fintype.card_fin] at hs hw
  let c := fundamentalCasimir (Fin N)
  dsimp only
  rw [resolventForm_split (r := a * (2 * c)) (s := a * (2 * c + N)) _
    {x | x e = o} (fun x hx hz ↦ ?_) (fun x hx hz ↦ ?_), inner_self_cut, hw,
    inner_self_eq_norm_sq_to_K,
    hb.norm_twoSquares hC (fun _ ↦ mem_range_scalar_of_commute_specialUnitary) hL hij]
  · have eq := congrArg (fun x : ℝ ↦ ((x : ℝ) : ℂ)) (opposite_channels hN)
    dsimp only [c] at *
    simp only [_root_.mul_inv_rev]
    push_cast at eq ⊢
    linear_combination (a : ℂ)⁻¹ * eq
  · rw [hb.energy_twoSquares_shared hC he hz, show x e = o from hx, hb.ev_vacuum]
    dsimp only [c]
    ring
  · rw [hb.energy_twoSquares_shared hC he hz, (hs x hz).resolve_left hx]
    dsimp only [c]
    ring

/-- For loops around two different plaquettes,
`⟨i, j| (H₀ - ε₀)⁻¹ |i, j⟩ = 1 / ε₀ + squareExchange N i j / a`. -/
theorem IsLinkBasis.resolventForm_distinct (hN : 3 ≤ N) (hL : 3 ≤ L)
    {i j : PlaquetteIndex L D × Bool} (hij : i.1 ≠ j.1) (a : ℝ) :
    let E := a * (4 * fundamentalCasimir (Fin N))
    resolventForm (fun x ↦ ∑ e, a * ev (x e)) E (hb.twoSquares i j) (hb.twoSquares i j) =
      ((E⁻¹ + a⁻¹ * squareExchange N i j : ℝ) : ℂ) := by
  dsimp only
  rw [squareExchange]
  by_cases hd : Disjoint (hypercubicSquares L D i.1).2.links (hypercubicSquares L D j.1).2.links
  · rw [Finset.disjoint_iff_inter_eq_empty.1 hd, Finset.sum_empty, mul_zero, add_zero]
    exact hb.resolventForm_separated hT hN hL hij hd a
  obtain ⟨e, he⟩ := Finset.card_eq_one.1 (le_antisymm (card_inter_links_hypercubicSquares_le hL hij)
    (Finset.card_pos.2 (Finset.ne_empty_iff_nonempty.1
      (mt Finset.disjoint_iff_inter_eq_empty.2 hd))))
  rw [he, Finset.sum_singleton]
  split_ifs with h
  · exact hb.resolventForm_parallel hT hN hL hij he h a
  · exact hb.resolventForm_opposite hT hN hL hij he h a

omit hb hT in
/-- If `N` does not divide `k`, there is a central element `w • 1` of `SU(N)` with `w ^ k ≠ 1`. -/
theorem exists_central_scalar {N k : ℕ} [NeZero N] (hk : ¬ N ∣ k) :
    ∃ (g : specialUnitaryGroup (Fin N) ℂ) (w : ℂˣ),
      specialUnitaryHom (Fin N) g = (w : ℂ) • 1 ∧ w ^ k ≠ 1 := by
  obtain ⟨g, hg, -⟩ := exists_centre_rootN (N := N)
  let w : ℂˣ := Units.mk0 (rootN N) rootN_ne_zero
  refine ⟨g, w, hg, fun he ↦ ?_⟩
  have hz : (rootN N) ^ k = 1 := by
    simpa [w] using congrArg (fun z : ℂˣ ↦ (z : ℂ)) he
  exact hk ((isPrimitiveRoot_rootN (N := N)).dvd_of_pow_eq_one k hz)

omit hb hT in
/-- For `N ≥ 2` the only vector of `ℂ^N` fixed by all of `SU(N)` is `0`. -/
theorem no_vector_fixed_specialUnitary {N : ℕ} (hN : 2 ≤ N) :
    ∀ v : Fin N → ℂ, (∀ g, specialUnitaryHom (Fin N) g *ᵥ v = v) → v = 0 := by
  have : NeZero N := ⟨by omega⟩
  apply eq_zero_of_forall_mulVec_eq specialUnitaryHom_mem
    (fun X hX ↦ mem_range_scalar_of_commute_specialUnitary hX)
  obtain ⟨z, hz, -⟩ := exists_centre_rootN (N := N)
  refine ⟨z, fun h ↦ (isPrimitiveRoot_rootN (N := N)).ne_one (by omega) ?_⟩
  rw [hz] at h
  have h1 := congrFun (congrFun h 0) 0
  simpa using h1

omit hT [DecidableEq ι'] in
/-- For couplings `β` that depend only on the plane, the first-order matrix elements of `V` between
the loops `((x, i), s)` and `((y, j), s')` vanish for `x ≠ y`, and for `x = y` they equal those at
the site `0`. -/
theorem IsLinkBasis.firstForm_at_origin (hN : 3 ≤ N) (hL : 3 ≤ L) (β : Plane D → ℂ)
    (x y : Fin D → ZMod L) (i j : Plane D × Bool) :
    let B := ∑ p : PlaquetteIndex L D,
      hb.magneticOperator (β p.2) (hypercubicSquares L D p).2.steps
    firstForm B (fun _ ↦ o) (hb.orientedSquare ((x, i.1), i.2))
      (hb.orientedSquare ((y, j.1), j.2)) =
      if x = y then
        firstForm B (fun _ ↦ o) (hb.orientedSquare ((0, i.1), i.2))
          (hb.orientedSquare ((0, j.1), j.2))
      else 0 := by
  have : NeZero N := ⟨by omega⟩
  have : Fact (1 < L) := ⟨by omega⟩
  have := isOpenPosMeasure_of_mulLeftInvariant_of_compact (μ := μ)
  obtain ⟨J, hJ⟩ := hb.exists_waveIso (V := Fin D → ZMod L) (E := (Fin D → ZMod L) × Fin D)
    specialUnitaryHom_injective (hypercubicTorus L D)
  dsimp only [orientedSquare]
  simp only [firstForm, hb.inner_magnetic_bare (no_vector_fixed_specialUnitary (by omega)),
    zero_mul, sub_zero,
    hb.inner_magnetic_plaquettes hJ hL (no_vector_fixed_specialUnitary (by omega)), Prod.mk.injEq]
  by_cases h : x = y <;> simp [h]

omit [μ.IsMulLeftInvariant] [NeZero L] in
/-- Loops around two different plaquettes give orthogonal states, whatever their orientations. -/
theorem IsLinkBasis.inner_orientedSquare_of_ne (hN : 3 ≤ N) (hL : 3 ≤ L)
    {i j : PlaquetteIndex L D × Bool} (hij : i.1 ≠ j.1) :
    ⟪hb.orientedSquare i, hb.orientedSquare j⟫_ℂ = 0 := by
  have : NeZero N := ⟨by omega⟩
  have : Fact (1 < L) := ⟨by omega⟩
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 (by omega)
  rw [orientedSquare, orientedSquare, ← ContinuousLinearMap.adjoint_inner_right,
    ← ContinuousLinearMap.star_eq_adjoint, hb.star_loopOperator, ← orientedSteps_flipDir,
    inner_ketL2]
  change hb.twoSquares (flipDir i) j (fun _ ↦ o) = 0
  by_contra hn
  obtain ⟨e, hi, hj⟩ := exists_edge_outside hL hij
  have hz := hb.twoSquares_private hT.sum_mul_self_eq_fundamentalCasimir hn hi hj
  rw [hb.ev_vacuum] at hz
  exact fundamentalCasimir_pos.ne' hz.symm

/-- **The second order between different plaquettes.** For `a > 0` and couplings `β_p` that may
depend on the plaquette, the matrix element through second order between `|i⟩` and `|j⟩`, relative
to the vacuum, is `-β_i β̄_j squareExchange N i j / a`. Here `β_i` is replaced by its conjugate for
a reversed loop (`loopCoefficient`). -/
theorem IsLinkBasis.secondForm_exchange (hc : 0 < c₀) (hN : 3 ≤ N) (hL : 3 ≤ L)
    (β : PlaquetteIndex L D → ℂ)
    {i j : PlaquetteIndex L D × Bool} (hij : i.1 ≠ j.1) {a : ℝ} (ha : 0 < a) :
    secondForm (fun x ↦ ∑ e, a * ev (x e)) (a * (4 * fundamentalCasimir (Fin N)))
      (∑ p, hb.magneticOperator (β p) (hypercubicSquares L D p).2.steps) (fun _ ↦ o)
      (hb.orientedSquare i) (hb.orientedSquare j) =
      -(loopCoefficient β i * star (loopCoefficient β j)) *
        ((a⁻¹ * squareExchange N i j : ℝ) : ℂ) := by
  have : NeZero N := ⟨by omega⟩
  have := isOpenPosMeasure_of_mulLeftInvariant_of_compact (μ := μ)
  obtain ⟨J, hJ⟩ := hb.exists_waveIso (V := Fin D → ZMod L) (E := (Fin D → ZMod L) × Fin D)
    specialUnitaryHom_injective (hypercubicTorus L D)
  obtain ⟨g, w, hg, hw⟩ := exists_central_scalar (N := N) (k := 2)
    (fun h ↦ (by omega : ¬ N ≤ 2) (Nat.le_of_dvd (by decide) h))
  have hz : ⟪hb.orientedSquare i,
      (∑ p, hb.magneticOperator (β p) (hypercubicSquares L D p).2.steps)
        (hb.orientedSquare j)⟫_ℂ = 0 := by
    rw [orientedSquare, orientedSquare, hb.inner_magnetic_plaquettes hJ hL
      (no_vector_fixed_specialUnitary (by omega)), ite_eq_right hij]
  rw [secondForm, hz, hb.inner_orientedSquare_of_ne hT hN hL hij,
    hb.magnetic_exchange hc hT mem_lieAlgebra_specialUnitary
      (w := w) hg hw hL β hij ha, hb.resolventForm_distinct hT hN hL hij]
  push_cast
  ring

end LGT.YangMills
