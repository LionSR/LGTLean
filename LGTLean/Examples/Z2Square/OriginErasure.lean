/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Band.SectorErasure
import LGTLean.Examples.Z2Square.UniformRectangle
import LGTLean.Net.Band.Amplification
import LGTLean.Examples.Z2Square.ToricGeometry

/-!
# Exact local indistinguishability for the toric code without fields

Consider the toric code `-b Σ_p W_p - J Σ_v A_v` on the link configurations of the `L × L` torus;
its matrix is `-fieldMatrix L 0 b J 0`. Let `W` be the span of four lowest eigenvectors, separated
by a gap from the others. Let `D` be a set of links for which there are a row and a column of
vertices that contain no starting point of a link of `D`. We prove that every operator `B`
supported on `D` satisfies, for some number `c`,

`⟨u, B z⟩ = c ⟨u, z⟩` for all `u, z ∈ W`.

In particular all unit vectors of `W` have the same means for operators on a square of side less
than `L`. The two links that start at a vertex form one site, and the square consists of the links
that start at its vertices.

The Wilson loops along the row and the column take four pairs of values on the configurations, and
the flat configurations along the dual cycles permute them. An operator on `D` and the Hamiltonian
commute with the multiplication by these Wilson loops and with these translations. The statement
then follows from `LGT.IsGappedVacua.scalar_of_sector_permutations`, for every choice of the basis
of `W`.

This is TQO-1 of Bravyi, Hastings and Michalakis, arXiv:1001.0344, §§2.2 and 2.4, for the toric
code.

## Main results

* `LGT.Z2.scalar_origin_of_avoids`, `LGT.Z2.scalar_origin_of_square`: the identity, for sets that
  avoid a row and a column and for squares.
* `LGT.Z2.exists_erasure_buffer_origin`: a neighbourhood of a square for which it holds.
* `LGT.Z2.exists_erasure_origin`: the statement for all large tori.
-/

open Matrix Finset ManyBody
open scoped InnerProductSpace Matrix.Norms.L2Operator

noncomputable section

namespace LGT.Z2

open GroupElement
open AbelianDuality (rowHolonomy columnHolonomy windingLoop cycleDist)

variable {L : ℕ} [NeZero L]

local notation "ℰ" => (ZMod L × ZMod L) × Bool
local notation "𝒞" => ℰ → ℤˣ
local notation "𝒳" => (fun _ : ℰ ↦ ℤˣ)

private theorem label_gaugeAct (x y : ZMod L) (k : ZMod L × ZMod L → ℤˣ) (g : 𝒞) :
    (rowHolonomy y (gaugeAct (Λ := squareTorus L) k g),
      columnHolonomy x (gaugeAct (Λ := squareTorus L) k g)) =
      (rowHolonomy y g, columnHolonomy x g) := by
  obtain ⟨h₁, h₂⟩ := AbelianDuality.holonomy_gaugeAct_one k y x
  rw [rectangularTorus_self] at h₁ h₂
  rw [gaugeAct_eq_mul, map_mul, map_mul, h₁, h₂, one_mul, one_mul]

private theorem label_fieldMatrix (b J : ℝ) (x y : ZMod L) (g g' : 𝒞)
    (h : fieldMatrix L 0 b J 0 g g' ≠ 0) :
    (rowHolonomy y g, columnHolonomy x g) = (rowHolonomy y g', columnHolonomy x g') := by
  by_contra hn
  have hne : g ≠ g' := fun he ↦ hn (by rw [he])
  have hg (k : ZMod L × ZMod L → ℤˣ) : gaugeMatrix k g g' = 0 := by
    refine ite_eq_right ?_
    intro he
    exact hn (by rw [he, label_gaugeAct])
  apply h
  rw [fieldMatrix, chargedMatrix_add_eq]
  simp [flipPart, Matrix.sum_apply, hne, hg]

private theorem twist_fieldMatrix (b J : ℝ) (x y : ZMod L) (a d : ℤˣ) (g g' : 𝒞) :
    fieldMatrix L 0 b J 0 (g * windingLoop x y a d) (g' * windingLoop x y a d) =
      fieldMatrix L 0 b J 0 g g' := by
  let t := windingLoop x y a d
  have hf (p) : plaquetteSign t p = 1 := by
    have ht := congrFun (AbelianDuality.flux_windingLoop x y a d) p
    rw [AbelianDuality.flux_torus, Int.units_inv_eq_self, Int.units_inv_eq_self] at ht
    exact ht
  have hd : diagonalPart b 0 (g * t) = diagonalPart b 0 g := by
    simp [diagonalPart, plaquetteSign_mul, hf]
  have hg (k : ZMod L × ZMod L → ℤˣ) :
      gaugeMatrix k (g * t) (g' * t) = gaugeMatrix k g g' := by
    rw [gaugeMatrix_apply, gaugeMatrix_apply, gaugeAct_eq_mul (Λ := squareTorus L) k (g * t),
      gaugeAct_eq_mul (Λ := squareTorus L) k g, ← mul_assoc]
    exact if_congr mul_right_cancel_iff rfl rfl
  change fieldMatrix L 0 b J 0 (g * t) (g' * t) = _
  rw [fieldMatrix, chargedMatrix_add_eq]
  simp [flipPart, Matrix.sum_apply, diagonal_apply, hd, hg]

private theorem twist_supported {D : Finset ℰ} {B : Matrix 𝒞 𝒞 ℂ}
    (hB : B ∈ supportedOperators 𝒳 D) {t : 𝒞} (ht : ∀ e ∈ D, t e = 1) (g g' : 𝒞) :
    B (g * t) (g' * t) = B g g' := by
  by_cases ho : ∀ e ∉ D, g e = g' e
  · exact hB.2 _ _ _ _ (fun e he ↦ by rw [Pi.mul_apply, ht _ he, mul_one])
      (fun e he ↦ by rw [Pi.mul_apply, ht _ he, mul_one])
      (fun e he ↦ by rw [Pi.mul_apply, Pi.mul_apply, ho _ he]) ho
  · push Not at ho
    obtain ⟨e, he, hne⟩ := ho
    have hn : (g * t) e ≠ (g' * t) e := fun h ↦ hne (mul_right_cancel h)
    rw [hB.1 _ _ ⟨e, he, hn⟩, hB.1 _ _ ⟨e, he, hne⟩]

variable {v : Fin 4 → EuclideanSpace ℂ ((ZMod L × ZMod L) × Bool → ℤˣ)}
  {b J E₀ δ Δ : ℝ} {D : Finset ((ZMod L × ZMod L) × Bool)}

local notation "W" => Submodule.span ℂ (Set.range v)

/-- Let `W` be the span of four lowest eigenvectors of the toric code without fields, with a gap,
and let no link of `D` start in the column `x` or in the row `y`. For every operator `B` supported
on `D` there is a number `c` with `⟨u, B z⟩ = c ⟨u, z⟩` for all `u, z ∈ W`. This is the toric-code
case of TQO-1 in arXiv:1001.0344, §2.2. -/
theorem scalar_origin_of_avoids
    (h : IsGappedVacua (-((fieldMatrix L 0 b J 0).map ((↑) : ℝ → ℂ))) v E₀ δ Δ)
    (hδ : δ < Δ) {x y : ZMod L} (hD : ∀ e ∈ D, e.1.1 ≠ x ∧ e.1.2 ≠ y)
    {B : Matrix 𝒞 𝒞 ℂ} (hB : B ∈ supportedOperators 𝒳 D) :
    ∃ c : ℂ, ∀ u ∈ W, ∀ z ∈ W, ⟪u, toEuclideanLin B z⟫_ℂ = c * ⟪u, z⟫_ℂ := by
  let p := fun g : 𝒞 ↦ (rowHolonomy y g, columnHolonomy x g)
  let σ := fun w : ℤˣ × ℤˣ ↦ Equiv.mulRight (windingLoop x y w.1 w.2)
  have hc : Fintype.card (Fin 4) = Fintype.card (ℤˣ × ℤˣ) := by
    rw [Fintype.card_prod, Fintype.card_units_int, Fintype.card_fin]
  refine h.scalar_of_sector_permutations hδ hc p σ ?_ ?_ ?_ (B := B) ?_ ?_
  · intro w g
    change p (g * windingLoop x y w.1 w.2) = _
    simp [p, map_mul, AbelianDuality.rowHolonomy_windingLoop,
      AbelianDuality.columnHolonomy_windingLoop]
    rfl
  · intro g g' hne
    refine label_fieldMatrix b J x y g g' fun hz ↦ hne ?_
    simp [hz]
  · intro w g g'
    change -((fieldMatrix L 0 b J 0 (g * windingLoop x y w.1 w.2)
      (g' * windingLoop x y w.1 w.2) : ℝ) : ℂ) = _
    rw [twist_fieldMatrix]
    rfl
  · intro g g' hne
    have ho (e : ℰ) (he : e ∉ D) : g e = g' e := by
      by_contra hn
      exact hne (hB.1 _ _ ⟨e, he, hn⟩)
    exact Prod.ext (prod_congr rfl fun a _ ↦ ho ((a, y), false)
        fun he ↦ (hD _ he).2 rfl)
      (prod_congr rfl fun d _ ↦ ho ((x, d), true) fun he ↦ (hD _ he).1 rfl)
  · intro w g g'
    refine twist_supported hB (t := windingLoop x y w.1 w.2) ?_ g g'
    rintro ⟨⟨a, d⟩, _ | _⟩ he
    · exact ite_eq_right (hD _ he).1
    · exact ite_eq_right (hD _ he).2

/-- If no link of `D` starts in the column `x` or in the row `y`, all unit vectors of the span of
the four lowest eigenvectors have the same means for the operators on `D`. -/
theorem distinguishability_origin_of_avoids
    (h : IsGappedVacua (-((fieldMatrix L 0 b J 0).map ((↑) : ℝ → ℂ))) v E₀ δ Δ)
    (hδ : δ < Δ) {x y : ZMod L} (hD : ∀ e ∈ D, e.1.1 ≠ x ∧ e.1.2 ≠ y) :
    HasDistinguishabilityLE W (supportedOperators 𝒳 D) 0 := by
  intro B hB _ _ u hu hu₁ z hz hz₁
  obtain ⟨c, hc⟩ := scalar_origin_of_avoids h hδ hD hB
  rw [hc _ hu _ hu, hc _ hz _ hz, inner_self_eq_norm_sq_to_K,
    inner_self_eq_norm_sq_to_K, hu₁, hz₁, sub_self, mul_zero]

/-- **Erasure of fewer than `L` arbitrary links.** Each projection of
their tails onto a coordinate cycle has at most `D.card` elements.
The erased links need not form a connected region. -/
theorem distinguishability_origin_of_card_lt
    (h : IsGappedVacua (-((fieldMatrix L 0 b J 0).map ((↑) : ℝ → ℂ))) v E₀ δ Δ)
    (hδ : δ < Δ) (hD : D.card < L) :
    HasDistinguishabilityLE W (supportedOperators 𝒳 D) 0 := by
  have hm (f : ℰ → ZMod L) : ∃ x, x ∉ D.image f := by
    by_contra! hsurj
    have hu : univ ⊆ D.image f := fun x _ ↦ hsurj x
    have hle := (card_le_card hu).trans card_image_le
    rw [card_univ, ZMod.card] at hle
    exact hD.not_ge hle
  obtain ⟨x, hx⟩ := hm (fun e ↦ e.1.1)
  obtain ⟨y, hy⟩ := hm (fun e ↦ e.1.2)
  exact distinguishability_origin_of_avoids h hδ (x := x) (y := y) fun e he ↦
    ⟨fun hx' ↦ hx (mem_image.mpr ⟨e, he, hx'⟩), fun hy' ↦ hy (mem_image.mpr ⟨e, he, hy'⟩)⟩

/-! ## Moving the loops away from a square -/

omit [NeZero L] in
private theorem exists_index_of_cycleDist_le {a b : ZMod L} {i r d : ℕ}
    (hi : i < r) (hd : cycleDist (a + (i : ZMod L)) b ≤ d) :
    ∃ k < r + 2 * d, b = a - (d : ZMod L) + (k : ZMod L) := by
  rw [AbelianDuality.cycleDist_comm, cycleDist] at hd
  let k := (b - (a + i)).valMinAbs + d + i
  have hk : 0 ≤ k := by unfold k; omega
  refine ⟨k.toNat, by unfold k; omega, ?_⟩
  have hkc : (k.toNat : ZMod L) = (k : ZMod L) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hk]
  rw [hkc]
  unfold k
  push_cast
  abel

omit [NeZero L] in
/-- If a link starts in a square of side `r` and another one starts at distance at most `d` from
it, the latter starts in the square enlarged by `d` on all four sides. The square may meet the
seams of the torus. -/
theorem InSquare.of_torusDist_le {a : ZMod L × ZMod L} {r d : ℕ} {e f : ℰ}
    (he : InSquare a r e) (hd : AbelianDuality.torusDist e.1 f.1 ≤ d) :
    InSquare (a.1 - (d : ZMod L), a.2 - (d : ZMod L)) (r + 2 * d) f := by
  obtain ⟨i, j, hi, hj, he⟩ := he
  rw [he, AbelianDuality.torusDist] at hd
  obtain ⟨x, hx, hx'⟩ := exists_index_of_cycleDist_le hi
    ((Nat.le_add_right _ _).trans hd)
  obtain ⟨y, hy, hy'⟩ := exists_index_of_cycleDist_le hj
    ((Nat.le_add_left _ _).trans hd)
  exact ⟨x, y, hx, hy, Prod.ext hx' hy'⟩

private theorem cycleDist_from_cut (a : ZMod L) {r d i : ℕ} (hi : i < r)
    (hr : r + 2 * d < L) :
    d < cycleDist (a + (i : ZMod L)) (a + ((r + d : ℕ) : ZMod L)) := by
  rw [AbelianDuality.cycleDist_comm, cycleDist, add_sub_add_left_eq_sub,
    ← Nat.cast_sub (show i ≤ r + d by omega), ZMod.valMinAbs_natAbs_eq_min,
    ZMod.val_natCast_of_lt (by omega : r + d - i < L)]
  omega

/-- If `r + 2d < L`, there are a column and a row whose distance from all starting points of the
links of a given square of side `r` is greater than `d`. -/
theorem exists_cuts_far_from_square (a : ZMod L × ZMod L) {r d : ℕ}
    (hr : r + 2 * d < L) :
    ∃ x y : ZMod L, ∀ e : ℰ, InSquare a r e →
      d < cycleDist e.1.1 x ∧ d < cycleDist e.1.2 y := by
  refine ⟨a.1 + (r + d : ℕ), a.2 + (r + d : ℕ), fun e he ↦ ?_⟩
  obtain ⟨i, j, hi, hj, he⟩ := he
  rw [he]
  exact ⟨cycleDist_from_cut _ hi hr, cycleDist_from_cut _ hj hr⟩

private theorem exists_cuts_avoiding {a : ZMod L × ZMod L} {r : ℕ} (hr : r < L)
    (hD : ∀ e ∈ D, InSquare a r e) :
    ∃ x y : ZMod L, ∀ e ∈ D, e.1.1 ≠ x ∧ e.1.2 ≠ y := by
  obtain ⟨x, y, hxy⟩ := exists_cuts_far_from_square a (r := r) (d := 0) (by simpa using hr)
  refine ⟨x, y, fun e he ↦ ?_⟩
  obtain ⟨hx, hy⟩ := hxy e (hD e he)
  constructor
  · intro hn
    rw [hn, AbelianDuality.cycleDist_self] at hx
    exact (lt_irrefl _ hx)
  · intro hn
    rw [hn, AbelianDuality.cycleDist_self] at hy
    exact (lt_irrefl _ hy)

/-- For `r < L` and every operator `B` supported on the links of a square of side `r` there is a
number `c` with `⟨u, B z⟩ = c ⟨u, z⟩` for all `u, z` in the span of the four lowest eigenvectors
of the toric code without fields. -/
theorem scalar_origin_of_square
    (h : IsGappedVacua (-((fieldMatrix L 0 b J 0).map ((↑) : ℝ → ℂ))) v E₀ δ Δ)
    (hδ : δ < Δ) {a : ZMod L × ZMod L} {r : ℕ} (hr : r < L)
    (hD : ∀ e ∈ D, InSquare a r e) {B : Matrix 𝒞 𝒞 ℂ} (hB : B ∈ supportedOperators 𝒳 D) :
    ∃ c : ℂ, ∀ u ∈ W, ∀ z ∈ W, ⟪u, toEuclideanLin B z⟫_ℂ = c * ⟪u, z⟫_ℂ := by
  obtain ⟨x, y, hxy⟩ := exists_cuts_avoiding hr hD
  exact scalar_origin_of_avoids h hδ hxy hB

/-- For `r < L` all unit vectors of the span of the four lowest eigenvectors have the same means
for the operators on a square of side `r`. This is TQO-1 of arXiv:1001.0344, §§2.2 and 2.4, up to
side `L - 1`. -/
theorem distinguishability_origin_of_square
    (h : IsGappedVacua (-((fieldMatrix L 0 b J 0).map ((↑) : ℝ → ℂ))) v E₀ δ Δ)
    (hδ : δ < Δ) {a : ZMod L × ZMod L} {r : ℕ} (hr : r < L)
    (hD : ∀ e ∈ D, InSquare a r e) :
    HasDistinguishabilityLE W (supportedOperators 𝒳 D) 0 := by
  obtain ⟨x, y, hxy⟩ := exists_cuts_avoiding hr hD
  exact distinguishability_origin_of_avoids h hδ hxy

/-- If `r + 2d < L`, there is a set `R` of links that contains all links whose starting points
have distance at most `d` from those of a given square of side `r`, and such that the unit vectors
of the span of the four lowest eigenvectors have equal means for the operators on `R`. -/
theorem exists_erasure_neighbourhood_origin
    (h : IsGappedVacua (-((fieldMatrix L 0 b J 0).map ((↑) : ℝ → ℂ))) v E₀ δ Δ)
    (hδ : δ < Δ) (a : ZMod L × ZMod L) {r d : ℕ} (hr : r + 2 * d < L) :
    ∃ R : Finset ℰ, (∀ e : ℰ, InSquare a r e →
      ∀ f ∉ R, d < AbelianDuality.torusDist e.1 f.1) ∧
      HasDistinguishabilityLE W (supportedOperators 𝒳 R) 0 := by
  obtain ⟨x, y, hxy⟩ := exists_cuts_far_from_square a hr
  let R : Finset ℰ := univ.filter fun e ↦ e.1.1 ≠ x ∧ e.1.2 ≠ y
  refine ⟨R, fun e he f hf ↦ ?_,
    distinguishability_origin_of_avoids h hδ (x := x) (y := y)
      (fun _ hmem ↦ (mem_filter.mp hmem).2)⟩
  obtain ⟨hx, hy⟩ := hxy e he
  unfold AbelianDuality.torusDist
  by_contra! hle
  apply hf
  refine mem_filter.mpr ⟨mem_univ _, fun heq ↦ ?_, fun heq ↦ ?_⟩
  · rw [heq] at hle
    omega
  · rw [heq] at hle
    omega

/-- If `r + 4s < L`, a square of side `r` has a neighbourhood `R` with the same property that
contains all links at distance at most `s`, in the integer distance used in
`ManyBody.exists_truncation_on_buffer`, which changes by at most one on the support of every term
of the Hamiltonian. -/
theorem exists_erasure_buffer_origin
    (h : IsGappedVacua (-((fieldMatrix L 0 b J 0).map ((↑) : ℝ → ℂ))) v E₀ δ Δ)
    (hδ : δ < Δ) {a : ZMod L × ZMod L} {r s : ℕ} (hr : r + 4 * s < L)
    (hD : ∀ e ∈ D, InSquare a r e) :
    ∃ (R : Finset ℰ) (d : ℰ → ℕ),
      (∀ i, ∀ e ∈ AbelianFields.termSupport L i, ∀ f ∈ AbelianFields.termSupport L i,
        d e ≤ d f + 1) ∧ (∀ e ∈ D, d e = 0) ∧ (∀ f, d f ≤ s → f ∈ R) ∧
      HasDistinguishabilityLE W (supportedOperators 𝒳 R) 0 := by
  obtain ⟨R, hR, hzero⟩ :=
    exists_erasure_neighbourhood_origin h hδ a (r := r) (d := 2 * s) (by omega)
  obtain ⟨d, hd, hD', hR'⟩ :=
    AbelianFields.exists_distance_termSupport (X := D) fun e he ↦ hR e (hD e he)
  exact ⟨R, d, hd, hD', hR', hzero⟩

/-- For `b, J > 0` there is `c > 0` such that for all large `L` the toric code without fields has
four lowest eigenvectors with exponentially small spread of the energies and the gap `c`, and for
every square of side `r < L` the unit vectors of their span have equal means for all operators on
the square. -/
theorem exists_erasure_origin {b J : ℝ} (hb : 0 < b) (hJ : 0 < J) :
    ∃ c > 0, ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
      ∃ (E₀ : ℝ) (v : Fin 4 → EuclideanSpace ℂ ((ZMod L × ZMod L) × Bool → ℤˣ)),
        IsGappedVacua (-((fieldMatrix L 0 b J 0).map ((↑) : ℝ → ℂ))) v E₀
          (Real.exp (-(c * L))) c ∧ Real.exp (-(c * L)) < c ∧
        ∀ (a : ZMod L × ZMod L) (r : ℕ), r < L → ∀ D : Finset ((ZMod L × ZMod L) × Bool),
          (∀ e ∈ D, InSquare a r e) →
          HasDistinguishabilityLE (Submodule.span ℂ (Set.range v))
            (supportedOperators (fun _ ↦ ℤˣ) D) 0 := by
  have hκ : 0 < b / 128 := by positivity
  have hβ : -b / 2 < 0 := by linarith
  obtain ⟨h₀, hh₀, c, hc, L₀, H⟩ :=
    exists_uniformGappedVacua_of_criterion hκ hβ hJ
      (hasFiniteCriterion_of_le hκ.le hβ (by linarith))
  obtain ⟨N, hN⟩ := exists_nat_gt (c⁻¹ / c)
  refine ⟨c, hc, max L₀ N, fun L _ hL ↦ ?_⟩
  have hδ : Real.exp (-(c * L)) < c := by
    have hNL : (N : ℝ) ≤ L := by exact_mod_cast (max_le_iff.mp hL).2
    have hcl := (div_lt_iff₀ hc).mp (hN.trans_le hNL)
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) hc]
    linarith [Real.add_one_le_exp (c * L)]
  obtain ⟨E₀, v, E, hv, _⟩ := H L (max_le_iff.mp hL).1 0 ⟨le_rfl, hκ.le⟩ 0 ⟨le_rfl, hh₀.le⟩
  rw [show -(2 * (-b / 2)) = b by ring] at hv
  exact ⟨E₀, v, hv, hδ, fun _ _ hr _ hD ↦ distinguishability_origin_of_square hv hδ hr hD⟩

end LGT.Z2
