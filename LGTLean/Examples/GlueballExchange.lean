/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.PlaquetteExchange
import LGTLean.Examples.GlueballDispersion
import LGTLean.Models.YangMills.PlaquetteTriples
import LGTLean.Reduction.GroundStateSectorOn

/-!
# Motion between different squares for SU(N)

For the dispersion problem of `mission.yaml`, two elementary circuits can
exchange positions to second order by sharing a link. For positive electric
coupling the resolvent exceeds the vacuum denominator in both orientations.
The constants here apply also to SU(4), where the fourth moment of the trace at a single
square can see the determinant.
-/

open Matrix ManyBody MeasureTheory LGT.CompactGroup LGT.FluxTail LGT.PatternGap
  LGT.ProductVacuum LGT.RepFunctions
open scoped InnerProductSpace lp

noncomputable section

namespace LGT.YangMills

open MatterSites

/-- Excess over the vacuum denominator for two parallel traversals. -/
def parallelExchange (N : ℕ) : ℝ :=
  (4 * fundamentalCasimir (Fin N))⁻¹ / (4 * (N : ℝ) ^ 2 - 9)

/-- Excess over the vacuum denominator for two opposite traversals. -/
def oppositeExchange (N : ℕ) : ℝ :=
  (4 * fundamentalCasimir (Fin N))⁻¹ / (2 * (N : ℝ) ^ 2 - 1)

theorem parallelExchange_pos {N : ℕ} (hN : 3 ≤ N) : 0 < parallelExchange N := by
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 (by omega)
  have hc : 0 < fundamentalCasimir (Fin N) := fundamentalCasimir_pos
  have hn : (3 : ℝ) ≤ N := by exact_mod_cast hN
  exact div_pos (by positivity) (by nlinarith)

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

/-- The exchange coefficient is supported on common links. It will be
used only for squares with different underlying plaquettes. -/
def squareExchange (N : ℕ) (i j : PlaquetteIndex L D × Bool) : ℝ :=
  ∑ e ∈ (hypercubicSquares L D i.1).2.links ∩ (hypercubicSquares L D j.1).2.links,
    if squareDirection i e = squareDirection j e then parallelExchange N else oppositeExchange N

theorem squareExchange_nonneg (hN : 3 ≤ N) (i j : PlaquetteIndex L D × Bool) :
    0 ≤ squareExchange N i j := by
  have h := parallelExchange_pos hN
  exact Finset.sum_nonneg fun _ _ ↦ ite_nonneg h.le
    (h.le.trans (parallelExchange_lt_oppositeExchange hN).le)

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

/-- Reversal of both orientations preserves the common-edge correction. -/
theorem squareExchange_flipLoop [Fact (1 < L)] (N : ℕ) (i j : PlaquetteIndex L D × Bool) :
    squareExchange N (flipLoop i) (flipLoop j) = squareExchange N i j := by
  rw [squareExchange, squareExchange, show (flipLoop i).1 = i.1 from rfl,
    show (flipLoop j).1 = j.1 from rfl]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  rw [squareDirection_flipLoop (Finset.mem_inter.1 he).1,
    squareDirection_flipLoop (Finset.mem_inter.1 he).2]
  simp

/-- The sum over the two orientations is independent of the direction
of the common link. -/
theorem squareExchange_add_flipLoop [Fact (1 < L)] (N : ℕ)
    (i j : PlaquetteIndex L D × Bool) :
    squareExchange N i j + squareExchange N i (flipLoop j) =
      ((hypercubicSquares L D i.1).2.links ∩ (hypercubicSquares L D j.1).2.links).card *
        (parallelExchange N + oppositeExchange N) := by
  rw [squareExchange, squareExchange, show (flipLoop j).1 = j.1 from rfl,
    ← Finset.sum_add_distrib, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  rw [squareDirection_flipLoop (i := j) (Finset.mem_inter.1 he).2]
  cases squareDirection i e <;> cases squareDirection j e <;> simp [add_comm]


end Pairs

variable {N : ℕ} [MeasurableSpace (specialUnitaryGroup (Fin N) ℂ)]
  [BorelSpace (specialUnitaryGroup (Fin N) ℂ)] {μ : Measure (specialUnitaryGroup (Fin N) ℂ)}
  [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] {ι' : Type*} [Fintype ι'] [DecidableEq ι']
  {T : ι' → lieAlgebra (specialUnitaryHom (Fin N))} {κ : Type*}
  {b : Module.Basis κ ℂ (Space (specialUnitaryHom (Fin N)))} {ev : κ → ℝ} {o : κ} {c₀ : ℝ}
  (hb : IsLinkBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup
    T b ev o c₀)
  (hT : IsColourBasis T) {L D : ℕ} [NeZero L]

include hb hT

/-- The state on two edge-disjoint squares has energy twice the
unperturbed energy. Its contribution will cancel the vacuum term. -/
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

/-- Resolvent at a parallel common link. The antisymmetric summand
carries mass `(1-1/N)/2` in the spectral measure. -/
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

/-- Resolvent at an oppositely traversed common link. The trivial summand
has spectral mass `1/N²`, with the rest in the adjoint. -/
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

/-- Two distinct oriented squares contribute the bare denominator and a
correction if they have a common edge. This correction is positive for `a > 0`. -/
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
/-- A central scalar detected by any power not divisible by the number of colours. -/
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
/-- The fundamental representation of SU(N) has no nonzero fixed vector for N ≥ 2. -/
theorem no_vector_fixed_specialUnitary {N : ℕ} (hN : 2 ≤ N) :
    ∀ v : Fin N → ℂ, (∀ g, specialUnitaryHom (Fin N) g *ᵥ v = v) → v = 0 := by
  have : NeZero N := ⟨by omega⟩
  apply eq_zero_of_forall_mulVec_eq specialUnitaryHom_mem_unitaryGroup
    (fun X hX ↦ mem_range_scalar_of_commute_specialUnitary hX)
  obtain ⟨z, hz, -⟩ := exists_centre_rootN (N := N)
  refine ⟨z, fun h ↦ (isPrimitiveRoot_rootN (N := N)).ne_one (by omega) ?_⟩
  rw [hz] at h
  have h1 := congrFun (congrFun h 0) 0
  simpa using h1

omit hT [DecidableEq ι'] in
/-- The first order is confined to each square. For translation-invariant
couplings, the matrix at one position is repeated at every other position. -/
theorem IsLinkBasis.firstForm_at_origin (hN : 3 ≤ N) (hL : 3 ≤ L) (β : Directions D → ℂ)
    (x y : Fin D → ZMod L) (i j : Directions D × Bool) :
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
/-- Distinct squares give orthogonal oriented bare states. -/
theorem IsLinkBasis.inner_orientedSquare_of_ne (hN : 3 ≤ N) (hL : 3 ≤ L)
    {i j : PlaquetteIndex L D × Bool} (hij : i.1 ≠ j.1) :
    ⟪hb.orientedSquare i, hb.orientedSquare j⟫_ℂ = 0 := by
  have : NeZero N := ⟨by omega⟩
  have : Fact (1 < L) := ⟨by omega⟩
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 (by omega)
  rw [orientedSquare, orientedSquare, ← ContinuousLinearMap.adjoint_inner_right,
    ← ContinuousLinearMap.star_eq_adjoint, hb.star_loopOperator, ← orientedSteps_flipLoop,
    inner_ketL2]
  change hb.twoSquares (flipLoop i) j (fun _ ↦ o) = 0
  by_contra hn
  obtain ⟨e, hi, hj⟩ := exists_edge_outside hL hij
  have hz := hb.twoSquares_private hT.sum_mul_self_eq_fundamentalCasimir hn hi hj
  rw [hb.ev_vacuum] at hz
  exact fundamentalCasimir_pos.ne' hz.symm

/-- **The second order between different elementary circuits.** The exchange
and vacuum contributions cancel in the absence of a common link. On a
common link their difference depends only on the relative orientations.
The coefficients of the magnetic energy may vary from square to square. -/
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
