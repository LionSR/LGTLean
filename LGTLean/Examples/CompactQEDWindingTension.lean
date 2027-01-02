/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Examples.CompactQEDColumnSpectrum
import LGTLean.Examples.StrongCouplingU1Spectrum

/-!
# The energy of an electric flux around the torus in compact QED at strong coupling

Let `H` be the untruncated Hamiltonian of compact QED, arXiv:1503.02312v2, line 726, on an `M × N`
torus: `(g²/2) ∑_e l_e²` on the integer fluxes `l` of the links, plus the shifts of `l` by the
plaquette boundaries with the coefficient `-1/(2 g²)`. Put `δ = g²/2 - 4 e / g²`, `e = exp 1`,
which is positive for `g⁴ > 8 e`.

Let `windingCost M N g r` be the least energy of the states without charges and with the flux `-r`
around the torus in the horizontal direction, minus the ground-state energy. For `g⁴ > 48 e`

    windingCost M N g r ≥ M δ |r|,

an energy per unit length independent of `M` and `N`.

As a consequence, in the presence of static charges `u(x) - u(x - 1)` on all sites of the columns
`x`, with `g² |∑_x u(x)| < M δ`, the Hamiltonian has a unique ground state and a gap of at least
`min (δ, M δ - g² |∑_x u(x)|)`. The number of charges can be proportional to the volume.

## Main results

* `LGT.CompactQED.windingCost_strong`: the bound of the winding cost.
* `LGT.CompactQED.isGappedOperator_columns`: the gap with charges.
-/

open Finset

noncomputable section

namespace LGT.CompactQED

open FluxTail Compression ZNLimit AbelianDuality RectangularTorus

variable {M N : ℕ} [NeZero M] [NeZero N] {g : ℝ}

local notation "T" => rectangularTorus M N
local notation "P" => torusPlaquettes M N
local notation "H" => hopData T P g
local notation "K" => hamiltonianKS T P g

omit [NeZero M] [NeZero N] in
private theorem card_links (v : ZMod M × ZMod N) : (P v).2.links.card ≤ 4 :=
  (rectangularPlaquette v).card_links_le_length

private theorem card_at (e : TorusLink M N) : (plaquettesAt P e).card ≤ 2 := by
  refine (card_le_card (t := {e.1, if e.2 then (e.1.1 - 1, e.1.2) else (e.1.1, e.1.2 - 1)})
    fun p hp ↦ ?_).trans card_le_two
  rw [mem_insert, mem_singleton]
  rcases mem_plaquettesAt_torus.mp hp with he | he
  · exact Or.inl he
  right
  cases h : e.2 <;> simp only [h, Bool.false_eq_true, ite_false, ite_true] at he ⊢
  · have hh := congrArg Prod.fst he
    exact Prod.ext hh (eq_sub_of_add_eq (congrArg Prod.snd he))
  have hh := congrArg Prod.snd he
  exact Prod.ext (eq_sub_of_add_eq (congrArg Prod.fst he)) hh

private theorem winding_length {l : TorusLink M N → ℤ} {r : ℤ}
    (hl : l ∈ windingSector M N r) : M * r.natAbs ≤ ∑ e, (l e).natAbs := by
  have hd : (T).divergence l = 0 := funext hl.1
  have hh : horizontal l = -r := hl.2
  have hx (x : ZMod M) : r.natAbs ≤ ∑ y, (l ((x, y), false)).natAbs := by
    have hh' := Int.natAbs_sum_le univ (fun y ↦ l ((x, y), false))
    rw [sum_horizontal_eq hd, hh, Int.natAbs_neg] at hh'
    exact hh'
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  rw [show M * r.natAbs = ∑ _x : ZMod M, r.natAbs by simp [ZMod.card]]
  exact sum_le_sum fun x _ ↦ (hx x).trans (sum_le_sum fun y _ ↦ Nat.le_add_left _ _)

variable (M N) in
/-- For `g⁴ > 48 e` the least energy with horizontal flux `-r` around the `M × N` torus exceeds the
ground-state energy by at least `M (g²/2 - 4 e / g²) |r|`, `e = exp 1`. -/
theorem windingCost_strong (hg : g ≠ 0)
    (hs : 48 * Real.exp 1 < g ^ 4) (r : ℤ) :
    (M : ℝ) * (g ^ 2 / 2 - 4 * Real.exp 1 / g ^ 2) * |(r : ℝ)| ≤
      windingCost M N g r := by
  by_cases hr : r = 0
  · simp [hr, windingCost_zero M N hg]
  let D := ((T).divergenceHom ℤ).prod horizontal
  have hD (p) : D (P p).2.flow = 0 :=
    Prod.ext ((T).divergenceHom_eq_iff.mpr ((P p).2.divergence_flow_loop))
      (horizontal_plaquette p)
  have he (s : ℤ) : {l | D l = (0, -s)} = windingSector M N s := by
    ext l
    exact Prod.ext_iff.trans (and_congr (T).divergenceHom_eq_iff Iff.rfl)
  have hn : {l | D l = (0, -r)}.Nonempty := by
    rw [he]
    exact windingSector_nonempty M N r
  have hq : ((0 : ZMod M × ZMod N → ℤ), -r) ≠ 0 :=
    fun h ↦ hr (neg_eq_zero.mp (congrArg Prod.snd h))
  have hk (p) : (univ.filter fun e ↦ (P p).2.flow e ≠ 0).card ≤ 4 := by
    refine le_trans (card_le_card ?_) (card_links p)
    exact fun e h ↦ by_contra fun h' ↦ (mem_filter.mp h).2
      (Lattice.Path.flow_eq_zero_of_notMem_links _ h')
  have hp (e) : (univ.filter fun p ↦ (P p).2.flow e ≠ 0).card ≤ 2 := by
    refine le_trans (card_le_card ?_) (card_at e)
    exact fun p h ↦ mem_filter.mpr ⟨mem_univ _, by_contra fun h' ↦ (mem_filter.mp h).2
      (Lattice.Path.flow_eq_zero_of_notMem_links _ h')⟩
  have hg2 : 0 < g ^ 2 := by positivity
  have hsmall : 4 * ((4 : ℕ) + (2 : ℝ)) * Real.exp 1 * (2 : ℕ) * ((g ^ 2)⁻¹ / 2) <
      g ^ 2 / 2 :=
    strong_of_lt hg2 (lt_of_eq_of_lt (by push_cast; ring) (hs.trans_eq (by ring)))
  have hN := isFluxEnergy g
  have h := (isFluxSystem (Λ := T) (plaq := P) (g := g)).add_le_groundEnergy_sector
    (tendsto_diag_cofinite hg) (by positivity) hN.map_zero (fun b hb ↦ hN.le_of_ne
      (by positivity) hb) (by positivity) (by decide : 0 < 4) hk hp hsmall hD hq hn
    fun l hl ↦ hN.sub_mul_sum_le (by positivity) (four_mul_lt_of_strong (by positivity)
      hsmall).le l (winding_length (show l ∈ windingSector M N r by rw [← he]; exact hl))
  have hz : (H).groundEnergy (windingSector M N 0) = (H).groundEnergy Set.univ :=
    sub_eq_zero.mp (windingCost_zero M N hg)
  have he0 : {l | D l = 0} = windingSector M N 0 := by
    rw [← he, neg_zero]
    rfl
  rw [he0, hz, he] at h
  rw [windingCost, le_sub_iff_add_le, add_comm]
  refine le_trans (le_of_eq ?_) h
  rw [Nat.cast_mul, Nat.cast_natAbs]
  push_cast
  ring

open StrongCoupling ManyBody

private theorem neutral_gap (hg : g ≠ 0) (hs : 48 * Real.exp 1 < g ^ 4) :
    (H).groundEnergy Set.univ + (g ^ 2 / 2 - 4 * Real.exp 1 / g ^ 2) ≤
      minMaxValue K {l | ∀ v, (T).divergence l v = 0} 1 := by
  have hn (l : TorusLink M N → ℤ) (_ : (T).IsDivergenceFree l) (hl : l ≠ 0) :
      1 ≤ (univ.filter fun e ↦ l e ≠ 0).card := by
    obtain ⟨e, he⟩ := Function.ne_iff.mp hl
    exact card_pos.mpr ⟨e, mem_filter.mpr ⟨mem_univ _, he⟩⟩
  obtain ⟨l, hl, hh⟩ := exists_horizontal M N (1 : ℤ)
  have hne : l ≠ 0 := by
    intro he
    simp [he] at hh
  have hb : 4 * Real.exp 1 * (2 : ℕ) * ((4 : ℕ) + (1 : ℝ)) ≤ g ^ 4 := by
    push_cast
    linarith [Real.exp_pos 1]
  have h := mass_gap_hamiltonianKS T P hg (by decide : 1 ≤ 4) card_links card_at hb hn
    ⟨l, fun v ↦ congrFun hl v, hne⟩
  have he : fluxSector T (0 : ZMod M × ZMod N → ℤ) =
      {l | ∀ v, (T).divergence l v = 0} := Set.ext fun l ↦ funext_iff
  have h0 (l) : 0 ≤ (H).diag l := by simp only [hopData]; positivity
  rw [he, minMaxValue_zero_eq_groundEnergy (hamiltonianKS_apply T P g) h0
    ⟨0, fun v ↦ Lattice.divergence_zero v⟩, groundEnergy_gauss hg] at h
  push_cast at h
  rwa [mul_one, show 2 * Real.exp 1 * 2 = 4 * Real.exp 1 by ring] at h

/-- Let `g⁴ > 48 e`, `δ = g²/2 - 4 e / g²`, and let `g² |∑_x u(x)| < M δ`. In the sector with the
charges `u(x) - u(x - 1)` at all sites of the column `x`, the self-adjoint Hamiltonian has a simple
lowest eigenvalue, and the rest of its spectrum is higher by at least
`min (δ, M δ - g² |∑_x u(x)|)`. -/
theorem isGappedOperator_columns (hg : g ≠ 0) (hs : 48 * Real.exp 1 < g ^ 4)
    (u : ZMod M → ℤ)
    (hu : g ^ 2 * |∑ i, (u i : ℝ)| < M * (g ^ 2 / 2 - 4 * Real.exp 1 / g ^ 2)) :
    let δ := g ^ 2 / 2 - 4 * Real.exp 1 / g ^ 2
    let Δ := min δ (M * δ - g ^ 2 * |∑ i, (u i : ℝ)|)
    let q := columnCharge N u
    let A := sectorOperator (preservesFluxes_fluxSector (Λ := T) (plaq := P) (g := g) q)
    IsGappedOperator A (minMaxValue K (fluxSector T q) 0) Δ := by
  intro δ Δ q A
  have hd : 0 < δ := by
    unfold δ
    rw [sub_pos, div_lt_div_iff₀ (by positivity) two_pos]
    nlinarith [Real.exp_pos 1]
  have hΔ : 0 < Δ := lt_min hd (sub_pos.mpr hu)
  have hn : (fluxSector T q).Nonempty := ⟨columns N u, divergence_columns u⟩
  apply isGappedOperator_sectorOperator hg _ hn hΔ
  have h0 (l) : 0 ≤ (H).diag l := by simp only [hopData]; positivity
  rw [minMaxValue_zero_eq_groundEnergy (hamiltonianKS_apply T P g) h0 hn]
  have he : fluxSector T q = {l | ∀ v, (T).divergence l v = columnCharge N u v} :=
    Set.ext fun l ↦ funext_iff
  rw [he]
  have hh := minMaxValue_column_low hg (windingCost_strong M N hg hs) u hu.le 1
  dsimp only at hh
  have hle : (H).groundEnergy Set.univ + Δ ≤
      minMaxValue K {l | ∀ v, (T).divergence l v = columnCharge N u v} 1 -
        columnPotential N g u := by
    refine le_trans ?_ (hh.ge.trans (min_le_right _ _))
    exact le_min (add_le_add_right (min_le_right _ _) _)
      ((add_le_add_right (min_le_left _ _) _).trans (neutral_gap hg hs))
  simp only [columnPotential, staticPotential] at hle
  linarith only [hle]

end LGT.CompactQED
