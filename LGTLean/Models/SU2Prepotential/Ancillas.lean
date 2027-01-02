/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.VertexNet
import LGTLean.Models.SU2Prepotential.Cutoff
import LGTLean.Net.FermionModes
import LGTLean.Realization.ConfigurationMatrix
import LGTLean.Realization.GroupElementUnitary
import LGTLean.Reduction.Digital.Hermitian
import LGTLean.Reduction.LinkAncillas

/-!
# The `SU(2)` hopping mediated by heavy fermions, with prepotential bosons below a cutoff

On any finite lattice let fermions `ψ_v` with two colours sit on the vertices, heavy fermions `χ_e`
with two colours on the middles of the links, and two bosons at each of the two ends of every link,
with at most `M` bosons at an end. All of them act on a finite-dimensional space: the basis states
are the occupation numbers, and the fermions are made of the local ones by the Jordan–Wigner
transformation in any order of the vertices and the middles. Consider
```
H = λ Σ_e χ†_e χ_e + Σ_v μ_v ψ†_v ψ_v + Σ_e (w_{e,L}(N_L) + w_{e,R}(N_R))
      + (g² / λ) Σ_e (ψ†_x N_L ψ_x + ψ†_y N_R ψ_y)
      + g Σ_e (ψ†_x W_L χ_e + χ†_e W_R ψ_y + h.c.)
```
for links `e` from `x` to `y`, with the matrices `W_L`, `W_R` of the prepotential formulation
(`LGTLean/Models/SU2Prepotential/Cutoff.lean`), which satisfy `W_L W_L† = N_L + 1` and
`W_R† W_R = N_R + 1` on the states with less than `M` bosons at every end. On these states, and
without `χ`, `H` is unitarily equivalent to
```
Σ_v μ_v ψ†_v ψ_v + Σ_e (w_{e,L}(N_L) + w_{e,R}(N_R))
  - (g² / λ) (Σ_e (ψ†_x W_L W_R ψ_y + h.c.) + Σ_v z_v ψ†_v ψ_v)
```
up to `2^{-k} · 2 J + (5 / 8) k (λ₁ / λ)² J` for every vertex and every link
(`LGT.PrepotentialAncilla.exists_effective`), for any order `1 ≤ k ≤ λ / λ₁`, with
`λ₁ = 60 π e^{-κ'} J / (κ₀ - κ')` and
```
J = 2 m e^{κ₀} + z (ε + 2 (g² / λ) M) e^{2 κ₀} + 8 z |g| √M e^{2 κ₀}
```
if `|μ_v| ≤ m`, `|w(N)| ≤ ε` for `N ≤ M`, and at most `z ≥ 2` ends of links lie at a vertex; `z_v`
is their number at `v`. With the other parameters fixed the condition on `λ` holds for all large
`λ`. For `M ≥ 1` there are such states
(`LGT.PrepotentialAncilla.filledProj_mul_below_ne_zero`). Thus all hypotheses of
`LGT.Lattice.exists_linkAncilla_effective_counterterm` can be met together, and `W_L W_R` is
`√(N_L + 1) U √(N_R + 1)` with the link variable `U` of `SU(2)`
(`LGT.PrepotentialLattice.link_one`), up to the truncation.

**Scope restriction (truncation):** the source has no cutoff of the bosons; here there are at most
`M` bosons at an end of a link. `J`, and with it the smallest `λ` allowed, grows with `M`, through
the norm `√M` of the boson operators and through the counterterm. The statement is uniform in the
volume and not in the cutoff. Nothing is said about the states with `M` bosons at some end, and the
projection onto the states below the cutoff does not commute with `H` in general. See
`docs/paper-gaps/zcr12c_ancilla_cutoff.tex`.

**Not proved here:** the invariance of `H` under the gauge transformations at the vertices, and the
conservation of `N_L - N_R + χ†_e σ_z χ_e` on each link, by which the constraint `N_L = N_R` of the
prepotential formulation is preserved. The gauge group of the gauge systems below is trivial; they
serve to place the operators on the lattice.

Source: arXiv:1211.2241, `YM1d.tex`, lines 227–303 and 435–464, on a chain, with `g = ε / 2^{1/4}`
and without a cutoff; `LGTLean/Reduction/LinkAncillas.lean` compares the coefficients. The cutoff
and the theorem with an error are ours.

## Main definitions

* `LGT.Lattice.halfLinks` — the lattice with a vertex in the middle of every link.
* `LGT.PrepotentialAncilla.ψ`, `LGT.PrepotentialAncilla.χ` — the fermions.
* `LGT.PrepotentialAncilla.WL`, `LGT.PrepotentialAncilla.WR`, `LGT.PrepotentialAncilla.number`.
* `LGT.PrepotentialAncilla.mass`, `LGT.PrepotentialAncilla.electric`,
  `LGT.PrepotentialAncilla.counterterm`, `LGT.PrepotentialAncilla.coupling`,
  `LGT.PrepotentialAncilla.hopping` — the parts of the two Hamiltonians.
* `LGT.PrepotentialAncilla.below` — the projection onto the states below the cutoff.

## Main results

* `LGT.PrepotentialAncilla.WL_mul_conjTranspose_apply_mul_below`,
  `LGT.PrepotentialAncilla.conjTranspose_WR_mul_WR_apply_mul_below`.
* `LGT.PrepotentialAncilla.filledProj_mul_below_ne_zero`.
* `LGT.PrepotentialAncilla.exists_effective`.
-/

open Finset Matrix ManyBody ManyBody.Potential
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace LGT

/-- **The half-links of a lattice**: a vertex in the middle of every link, and for every end of a
link a link from the vertex of this end to the middle. -/
def Lattice.halfLinks {V E : Type*} (Λ : Lattice V E) : Lattice (V ⊕ E) (E × Bool) where
  src p := .inl (Λ.endVertex p)
  dst p := .inr p.1

namespace PrepotentialAncilla

open Boson GaugeSystem

/-- The operators of the two bosons of one end of a link, with the matrix `W` in the place of the
link variable. The gauge group is trivial here. -/
def endLink (M : ℕ) : GaugeLink (1 : Unit →* Matrix (Fin 2) (Fin 2) ℂ)
    (Module.End ℂ (BelowCutoff M →₀ ℂ)) where
  left := 1
  right := 1
  left_right_commute _ _ := Commute.one_left _
  U := truncDoublet M
  Urev := truncDoubletDag M
  left_U _ := by ext; simp
  right_U _ := by ext; simp
  left_Urev _ := by ext; simp
  right_Urev _ := by ext; simp

/-- The fermions of two colours at a site. -/
abbrev site : Matter (1 : Unit →* Matrix (Fin 2) (Fin 2) ℂ)
    (Module.End ℂ (Finset (Fin 2) →₀ ℂ)) :=
  FermionFock.basisMatter (1 : Unit →* Matrix (Fin 2) (Fin 2) ℂ) 1

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

variable (V E) in
/-- The basis states: the numbers of the two bosons at every end of a link, with at most `M` in
total, and the occupied colours at every vertex and at the middle of every link. -/
abbrev Conf (M : ℕ) : Type _ := (E × Bool → BelowCutoff M) × (V ⊕ E → Finset (Fin 2))

variable (Λ : Lattice V E) (M : ℕ)

/-- The operators of the bosons at the ends of the links and of the sites of the fermions, as
matrices over the basis states. -/
def system : GaugeSystem Λ.halfLinks (1 : Unit →* Matrix (Fin 2) (Fin 2) ℂ)
    (fun _ ↦ Module.End ℂ (BelowCutoff M →₀ ℂ)) (fun _ ↦ Module.End ℂ (Finset (Fin 2) →₀ ℂ))
    (Matrix (Conf V E M) (Conf V E M) ℂ) :=
  configurationSystem Λ.halfLinks (fun _ ↦ endLink M) fun _ ↦ site

/-- The parity of the fermions of a site. -/
def parity (_ : V ⊕ E) : Module.End ℂ (Finset (Fin 2) →₀ ℂ) := diagEnd fun s ↦ (-1 : ℂ) ^ s.card

theorem isJWString (x : V ⊕ E) : ((system Λ M).matter x).IsJWString (parity x) :=
  FermionFock.isJWString_basisMatter (1 : Unit →* Matrix (Fin 2) (Fin 2) ℂ) 1

theorem isCAR (x : V ⊕ E) : ((system Λ M).matter x).IsCAR := 
  FermionFock.isCAR_basisMatter (1 : Unit →* Matrix (Fin 2) (Fin 2) ℂ) 1

theorem isSelfAdjointString : IsSelfAdjointString (system Λ M) parity := fun x ↦
  conjTranspose_configurationSystem_matterEmb _ _ _ x fun o o' ↦ by
    simp only [parity, diagEnd_single, Finsupp.single_apply]
    by_cases h : o = o'
    · simp [h]
    · simp [h, Ne.symm h]

theorem isAdjointMatter : IsAdjointMatter (system Λ M) := fun x a ↦
  conjTranspose_configurationSystem_matterEmb _ _ _ x
    (FermionFock.basisMatter_ψdag_single_apply (1 : Unit →* Matrix (Fin 2) (Fin 2) ℂ) 1 a)

variable [LinearOrder (V ⊕ E)]

/-- The annihilation operators of the matter at the vertices. -/
def ψ (v : V) : Fin 2 → Matrix (Conf V E M) (Conf V E M) ℂ :=
  (system Λ M).jwAnnihilation parity (.inl v)

/-- The annihilation operators of the heavy fermions at the middles of the links. -/
def χ (p : E × Fin 2) : Matrix (Conf V E M) (Conf V E M) ℂ :=
  (system Λ M).jwAnnihilation parity (.inr p.1) p.2

/-! ### The fermions -/

private theorem star_jw (x : V ⊕ E) (a : Fin 2) :
    star ((system Λ M).jwAnnihilation parity x a) = (system Λ M).jwCreation parity x a :=
  star_jwAnnihilation (isSelfAdjointString Λ M) (isAdjointMatter Λ M) x a

/-- All fermions, those of the vertices and those of the middles. -/
theorem isFermionModes_jw : IsFermionModes (Algebra.ofId ℂ _)
    (fun x : (V ⊕ E) × Fin 2 ↦ star ((system Λ M).jwAnnihilation parity x.1 x.2))
    fun x ↦ (system Λ M).jwAnnihilation parity x.1 x.2 := by
  refine .of_complex (fun x y ↦ ?_) (fun x y ↦ ?_) fun x y ↦
    (system Λ M).jwAnnihilation_anticomm (isJWString Λ M) (isCAR Λ M) _ _ _ _
  · rw [star_jw]
    refine ((system Λ M).jwAnnihilation_jwCreation (isJWString Λ M) (isCAR Λ M) _ _ _ _).trans ?_
    simp only [Prod.ext_iff]
    congr
  · rw [star_jw, star_jw]
    exact (system Λ M).jwCreation_anticomm (isJWString Λ M) (isCAR Λ M) _ _ _ _

/-- **The heavy fermions satisfy the canonical anticommutation relations.** -/
theorem isFermionModes_χ : IsFermionModes (Algebra.ofId ℂ _) (fun p ↦ star (χ Λ M p)) (χ Λ M) := by
  have h := isFermionModes_jw Λ M
  refine .of_complex (fun x y ↦ ?_) (fun x y ↦ h.cd_cd (.inr x.1, x.2) (.inr y.1, y.2)) fun x y ↦
    h.c_c (.inr x.1, x.2) (.inr y.1, y.2)
  refine (h.c_cd (.inr x.1, x.2) (.inr y.1, y.2)).trans ?_
  simp [Prod.ext_iff]

private theorem norm_jw_le_one (x : V ⊕ E) (a : Fin 2) :
    ‖(system Λ M).jwAnnihilation parity x a‖ ≤ 1 :=
  norm_le_one_of_star_mul_self rfl ((isFermionModes_jw Λ M).isIdempotentElem_occupation (x, a))

theorem commute_occupation_χ_ψ (p : E × Fin 2) (v : V) (i : Fin 2) :
    Commute (occupation (χ Λ M) p) (ψ Λ M v i) := by
  have h := isFermionModes_jw Λ M
  have h1 := h.c_cd (.inl v, i) (.inr p.1, p.2)
  rw [ite_eq_right (by simp)] at h1
  exact (commute_mul_of_anticomm (eq_neg_of_add_eq_zero_left h1)
    (eq_neg_of_add_eq_zero_left (h.c_c (.inl v, i) (.inr p.1, p.2)))).symm

private theorem commute_linkEmb_jw (p : E × Bool) (X : Module.End ℂ (BelowCutoff M →₀ ℂ))
    (x : V ⊕ E) (a : Fin 2) :
    Commute ((system Λ M).linkEmb p X) ((system Λ M).jwAnnihilation parity x a) :=
  (system Λ M).commute_linkEmb_jwAnnihilation p X x a

theorem commute_occupation_χ_linkEmb (p : E × Fin 2) (q : E × Bool)
    (X : Module.End ℂ (BelowCutoff M →₀ ℂ)) :
    Commute (occupation (χ Λ M) p) ((system Λ M).linkEmb q X) := by
  have h1 : Commute ((system Λ M).linkEmb q X) (star (χ Λ M p)) := by
    rw [χ, star_jw]
    exact (system Λ M).commute_linkEmb_jwCreation q X _ _
  exact (h1.mul_right (commute_linkEmb_jw Λ M q X _ _)).symm

/-! ### The bosons -/

omit [LinearOrder (V ⊕ E)] in
theorem star_linkEmb_truncDoublet (p : E × Bool) (i k : Fin 2) :
    star ((system Λ M).linkEmb p (truncDoublet M i k)) =
      (system Λ M).linkEmb p (truncDoubletDag M k i) :=
  conjTranspose_configurationSystem_linkEmb _ _ _ p fun x y ↦
    truncDoubletDag_single_apply M i k x y

omit [LinearOrder (V ⊕ E)] in
private theorem linkEmb_diagEnd (p : E × Bool) (φ : BelowCutoff M → ℂ) :
    (system Λ M).linkEmb p (diagEnd φ) = diagonal fun q ↦ φ (q.1 p) := by
  unfold system
  rw [configurationSystem_linkEmb_diagEnd]

omit [LinearOrder (V ⊕ E)] in
theorem norm_linkEmb_diagEnd_le (p : E × Bool) {φ : BelowCutoff M → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x, ‖φ x‖ ≤ C) : ‖(system Λ M).linkEmb p (diagEnd φ)‖ ≤ C := by
  rw [linkEmb_diagEnd, l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg hC).mpr fun q ↦ h (q.1 p)

omit [LinearOrder (V ⊕ E)] in
private theorem star_linkEmb_diagEnd (p : E × Bool) (φ : BelowCutoff M → ℝ) :
    star ((system Λ M).linkEmb p (diagEnd fun n ↦ (φ n : ℂ))) =
      (system Λ M).linkEmb p (diagEnd fun n ↦ (φ n : ℂ)) := by
  rw [linkEmb_diagEnd, star_eq_conjTranspose, diagonal_conjTranspose]
  congr 1
  funext q
  exact Complex.conj_ofReal _

omit [LinearOrder (V ⊕ E)] in
/-- **The entries of the truncated `W` have norm at most `√M`.** -/
theorem norm_linkEmb_truncDoublet_le (p : E × Bool) (i k : Fin 2) :
    ‖(system Λ M).linkEmb p (truncDoublet M i k)‖ ≤ √M := by
  have h1 : ∀ i, star ((system Λ M).linkEmb p (trunc M (an i))) =
      (system Λ M).linkEmb p (trunc M (cr i)) := fun i ↦
    conjTranspose_configurationSystem_linkEmb _ _ _ p fun x y ↦ trunc_cr_single_apply M i x y
  have h2 : ∀ i, ‖(system Λ M).linkEmb p (trunc M (an i))‖ ≤ √M := fun i ↦ by
    refine Real.le_sqrt_of_sq_le ?_
    rw [pow_two, ← CStarRing.norm_star_mul_self, h1, ← map_mul, trunc_cr_mul_trunc_an]
    refine norm_linkEmb_diagEnd_le Λ M p M.cast_nonneg fun n ↦ ?_
    rw [Complex.norm_natCast, Nat.cast_le]
    refine le_trans ?_ n.property
    fin_cases i
    exacts [Nat.le_add_right _ _, Nat.le_add_left _ _]
  have h3 : ∀ i, ‖(system Λ M).linkEmb p (trunc M (cr i))‖ ≤ √M := fun i ↦ by
    rw [← h1, norm_star]
    exact h2 i
  have h4 : ∀ i, ‖(system Λ M).linkEmb p (trunc M (-an i))‖ ≤ √M := fun i ↦ by
    rw [trunc_neg, map_neg, norm_neg]
    exact h2 i
  fin_cases i <;> fin_cases k
  exacts [h3 0, h4 1, h3 1, h2 0]

/-- `W_L` of the link `e` after the truncation, as a matrix of operators. -/
def WL (e : E) : Matrix (Fin 2) (Fin 2) (Matrix (Conf V E M) (Conf V E M) ℂ) :=
  Matrix.of fun i k ↦ (system Λ M).linkEmb (e, false) (truncDoublet M i k)

/-- `W_R` of the link `e` after the truncation, as a matrix of operators. -/
def WR (e : E) : Matrix (Fin 2) (Fin 2) (Matrix (Conf V E M) (Conf V E M) ℂ) :=
  Matrix.of fun k j ↦ (system Λ M).linkEmb (e, true) (truncDoublet M j k)

/-- The number of bosons at an end of a link: `N_L` for `(e, false)` and `N_R` for `(e, true)`. -/
def number (p : E × Bool) : Matrix (Conf V E M) (Conf V E M) ℂ :=
  diagonal fun q ↦ ((q.1 p).val 0 : ℂ) + (q.1 p).val 1

variable (V E) in
/-- **The projection onto the states with less than `M` bosons at every end of every link.** -/
def below : Matrix (Conf V E M) (Conf V E M) ℂ :=
  diagonal fun q ↦ if ∀ p, (q.1 p).val 0 + (q.1 p).val 1 < M then 1 else 0

omit [LinearOrder (V ⊕ E)] in
private theorem linkEmb_number (p : E × Bool) :
    (system Λ M).linkEmb p (diagEnd fun n ↦ ((n.val 0 : ℂ) + n.val 1)) = number M p :=
  linkEmb_diagEnd Λ M p _

omit [LinearOrder (V ⊕ E)] in
private theorem truncBelowProj_mul_below (p : E × Bool) :
    (system Λ M).linkEmb p (truncBelowProj M) * below V E M = below V E M := by
  rw [truncBelowProj, linkEmb_diagEnd, below, diagonal_mul_diagonal]
  congr 1
  funext q
  split_ifs with h1 h2 h2
  · exact mul_one _
  · exact mul_zero _
  · exact absurd (h2 p) h1
  · exact mul_zero _

omit [LinearOrder (V ⊕ E)] in
private theorem linkEmb_sum_mul_below (p : E × Bool)
    {X Y : Fin 2 → Module.End ℂ (BelowCutoff M →₀ ℂ)} {i j : Fin 2}
    (h : (∑ k, X k * Y k) * truncBelowProj M =
      if i = j then (diagEnd fun n ↦ (n.val 0 : ℂ) + n.val 1 + 1) * truncBelowProj M else 0) :
    (∑ k, (system Λ M).linkEmb p (X k) * (system Λ M).linkEmb p (Y k)) * below V E M =
      if i = j then (number M p + 1) * below V E M else 0 := by
  have h1 : (system Λ M).linkEmb p (diagEnd fun n ↦ (n.val 0 : ℂ) + n.val 1 + 1) =
      number M p + 1 := by
    rw [diagEnd_add_one, map_add, map_one, linkEmb_number]
  rw [← truncBelowProj_mul_below Λ M p]
  simp only [← map_mul, ← map_sum]
  rw [← mul_assoc, ← map_mul, h]
  split_ifs
  · rw [map_mul, h1, mul_assoc]
  · rw [map_zero, zero_mul]

omit [LinearOrder (V ⊕ E)] in
/-- **`W_L W_L† = N_L + 1`** on the states with less than `M` bosons at every end. -/
theorem WL_mul_conjTranspose_apply_mul_below (e : E) (i j : Fin 2) :
    (WL Λ M e * (WL Λ M e)ᴴ) i j * below V E M =
      if i = j then (number M (e, false) + 1) * below V E M else 0 := by
  rw [Matrix.mul_apply]
  simp only [conjTranspose_apply, WL, Matrix.of_apply, star_linkEmb_truncDoublet]
  exact linkEmb_sum_mul_below Λ M _ (sum_truncDoublet_mul_truncDoubletDag M i j)

omit [LinearOrder (V ⊕ E)] in
/-- **`W_R† W_R = N_R + 1`** on the states with less than `M` bosons at every end. -/
theorem conjTranspose_WR_mul_WR_apply_mul_below (e : E) (i j : Fin 2) :
    ((WR Λ M e)ᴴ * WR Λ M e) i j * below V E M =
      if i = j then (number M (e, true) + 1) * below V E M else 0 := by
  rw [Matrix.mul_apply]
  simp only [conjTranspose_apply, WR, Matrix.of_apply, star_linkEmb_truncDoublet]
  exact linkEmb_sum_mul_below Λ M _ (sum_truncDoubletDag_mul_truncDoublet M i j)

/-! ### The Hamiltonian -/

/-- The masses `Σ_v μ_v ψ†_v ψ_v`. -/
def mass (μ : V → ℝ) : Matrix (Conf V E M) (Conf V E M) ℂ :=
  ∑ v, μ v • ∑ i, star (ψ Λ M v i) * ψ Λ M v i

omit [LinearOrder (V ⊕ E)] in
/-- The electric energy `Σ_e (w_{e,L}(N_L) + w_{e,R}(N_R))`, a function of the number of bosons at
every end of a link. -/
def electric (w : E × Bool → ℕ → ℝ) : Matrix (Conf V E M) (Conf V E M) ℂ :=
  ∑ p, (system Λ M).linkEmb p (diagEnd fun n ↦ (w p (n.val 0 + n.val 1) : ℂ))

/-- The counterterm `Σ_e (ψ†_x N_L ψ_x + ψ†_y N_R ψ_y)`, for `e` from `x` to `y`. -/
def counterterm : Matrix (Conf V E M) (Conf V E M) ℂ :=
  ∑ e, (∑ i, star (ψ Λ M (Λ.src e) i) * number M (e, false) * ψ Λ M (Λ.src e) i +
    ∑ i, star (ψ Λ M (Λ.dst e) i) * number M (e, true) * ψ Λ M (Λ.dst e) i)

/-- The coupling `Σ_e (ψ†_x W_L χ_e + χ†_e W_R ψ_y + h.c.)` of the vertices to the middles. -/
def coupling : Matrix (Conf V E M) (Conf V E M) ℂ :=
  ∑ e, (star (ψ Λ M (Λ.src e)) ⬝ᵥ WL Λ M e *ᵥ (fun j ↦ χ Λ M (e, j)) +
      star (star (ψ Λ M (Λ.src e)) ⬝ᵥ WL Λ M e *ᵥ fun j ↦ χ Λ M (e, j)) +
    (star (fun j ↦ χ Λ M (e, j)) ⬝ᵥ WR Λ M e *ᵥ ψ Λ M (Λ.dst e) +
      star (star (fun j ↦ χ Λ M (e, j)) ⬝ᵥ WR Λ M e *ᵥ ψ Λ M (Λ.dst e))))

/-- The hopping `Σ_e (ψ†_x W_L W_R ψ_y + h.c.)`. -/
def hopping : Matrix (Conf V E M) (Conf V E M) ℂ :=
  ∑ e, (star (ψ Λ M (Λ.src e)) ⬝ᵥ (WL Λ M e * WR Λ M e) *ᵥ ψ Λ M (Λ.dst e) +
    star (star (ψ Λ M (Λ.src e)) ⬝ᵥ (WL Λ M e * WR Λ M e) *ᵥ ψ Λ M (Λ.dst e)))

/-! ### The terms and their norms -/

omit [LinearOrder (V ⊕ E)] in
private theorem isGaussLaw_zero : (system Λ M).IsGaussLaw parity 0 where
  commute _ _ := Commute.zero_right _
  commute_link _ _ _ _ _ := Commute.zero_right _
  commute_matter _ _ _ _ := Commute.zero_right _
  commute_string _ := Commute.zero_right _

/-- The net of local operators over the vertices and the middles of the links. -/
private def net : LocalNet ℂ (V ⊕ E) (Matrix (Conf V E M) (Conf V E M) ℂ) :=
  (system Λ M).vertexNet (fun x ↦ (isJWString Λ M x).mul_self) (isGaussLaw_zero Λ M)

private theorem linkEmb_mem (p : E × Bool) (X : Module.End ℂ (BelowCutoff M →₀ ℂ)) :
    (system Λ M).linkEmb p X ∈ (net Λ M).region (Λ.halfLinks.linkEnds p) := by
  unfold net
  exact linkEmb_mem_vertexNet (S := system Λ M) (fun x ↦ (isJWString Λ M x).mul_self)
    (isGaussLaw_zero Λ M)
    (fun x hx ↦ by simpa [Lattice.linkEnds] using hx) X

private theorem star_jw_mul_jw_mem {Z : Finset (V ⊕ E)} {x y : V ⊕ E} (hx : x ∈ Z) (hy : y ∈ Z)
    (a b : Fin 2) : star ((system Λ M).jwAnnihilation parity x a) *
      (system Λ M).jwAnnihilation parity y b ∈ (net Λ M).region Z := by
  rw [star_jw]
  unfold net
  exact dressed_mul_dressed_mem_vertexNet (S := system Λ M)
    (fun x ↦ (isJWString Λ M x).mul_self) (isGaussLaw_zero Λ M) hx hy
    ((isJWString Λ M x).anticomm_ψdag a) ((isJWString Λ M y).anticomm_ψ b)

/-- A hop between the two vertices of a half-link is localized there. -/
private theorem hop_mem (p : E × Bool) (X : Module.End ℂ (BelowCutoff M →₀ ℂ)) {x y : V ⊕ E}
    (hx : x ∈ Λ.halfLinks.linkEnds p) (hy : y ∈ Λ.halfLinks.linkEnds p) (a b : Fin 2) :
    star ((system Λ M).jwAnnihilation parity x a) * ((system Λ M).linkEmb p X *
      (system Λ M).jwAnnihilation parity y b) ∈ (net Λ M).region (Λ.halfLinks.linkEnds p) := by
  have h := (system Λ M).commute_linkEmb_jwCreation (τ := parity) p X x a
  rw [← mul_assoc, star_jw, ← h.eq, mul_assoc, ← star_jw]
  exact mul_mem (linkEmb_mem Λ M p X) (star_jw_mul_jw_mem Λ M hx hy a b)

/-- A contraction of two multiplets with a matrix of operators of a half-link, and its adjoint. -/
private theorem contract_mem (p : E × Bool)
    (X X' : Fin 2 → Fin 2 → Module.End ℂ (BelowCutoff M →₀ ℂ))
    (hX : ∀ i k, star ((system Λ M).linkEmb p (X i k)) = (system Λ M).linkEmb p (X' i k))
    {x y : V ⊕ E} (hx : x ∈ Λ.halfLinks.linkEnds p) (hy : y ∈ Λ.halfLinks.linkEnds p) :
    star ((system Λ M).jwAnnihilation parity x) ⬝ᵥ
        (Matrix.of fun i k ↦ (system Λ M).linkEmb p (X i k)) *ᵥ
          (system Λ M).jwAnnihilation parity y +
      star (star ((system Λ M).jwAnnihilation parity x) ⬝ᵥ
        (Matrix.of fun i k ↦ (system Λ M).linkEmb p (X i k)) *ᵥ
          (system Λ M).jwAnnihilation parity y) ∈
      (net Λ M).region (Λ.halfLinks.linkEnds p) := by
  simp only [dotProduct, mulVec, mul_sum, star_sum, Matrix.of_apply, Pi.star_apply]
  refine add_mem (sum_mem fun i _ ↦ sum_mem fun k _ ↦ hop_mem Λ M p _ hx hy _ _)
    (sum_mem fun i _ ↦ sum_mem fun k _ ↦ ?_)
  rw [star_mul, star_mul, star_star, hX, mul_assoc]
  exact hop_mem Λ M p _ hy hx _ _

private theorem norm_contract_le {A : Type*} [NormedRing A] [StarRing A] [NormedStarGroup A]
    {c d : Fin 2 → A} {W : Matrix (Fin 2) (Fin 2) A} {C : ℝ} (hc : ∀ i, ‖c i‖ ≤ 1)
    (hd : ∀ i, ‖d i‖ ≤ 1) (hW : ∀ i k, ‖W i k‖ ≤ C) : ‖star c ⬝ᵥ W *ᵥ d‖ ≤ 4 * C := by
  have h1 : ∀ i k, ‖star (c i) * (W i k * d k)‖ ≤ C := fun i k ↦ by
    refine (norm_mul_le _ _).trans ?_
    rw [norm_star]
    have h2 := (norm_mul_le (W i k) (d k)).trans
      (mul_le_of_le_one_right (norm_nonneg (W i k)) (hd k))
    exact (mul_le_of_le_one_left (norm_nonneg _) (hc i)).trans (h2.trans (hW i k))
  simp only [dotProduct, mulVec, mul_sum, Pi.star_apply]
  refine (norm_sum_le_of_le _ fun i _ ↦ norm_sum_le_of_le _ fun k _ ↦ h1 i k).trans_eq ?_
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-- The terms that do not move a fermion: the mass of a vertex, and for every end of a link its
electric energy and its part of the counterterm. -/
private def localTerm (μ : V → ℝ) (w : E × Bool → ℕ → ℝ) (δ : ℝ) :
    V ⊕ (E × Bool) → Matrix (Conf V E M) (Conf V E M) ℂ
  | .inl v => μ v • ∑ i, star (ψ Λ M v i) * ψ Λ M v i
  | .inr p => (system Λ M).linkEmb p (diagEnd fun n ↦ (w p (n.val 0 + n.val 1) : ℂ)) +
      δ • ∑ i, star (ψ Λ M (Λ.endVertex p) i) * number M p * ψ Λ M (Λ.endVertex p) i

omit [Fintype V] [Fintype E] [LinearOrder (V ⊕ E)] in
private def localSupp : V ⊕ (E × Bool) → Finset (V ⊕ E)
  | .inl v => {.inl v}
  | .inr p => {.inl (Λ.endVertex p), .inr p.1}

variable {μ : V → ℝ} {w : E × Bool → ℕ → ℝ} {δ : ℝ}

omit [LinearOrder (V ⊕ E)] in
private theorem number_eq (p : E × Bool) : number M p =
    (system Λ M).linkEmb p (diagEnd fun n ↦ (((n.val 0 + n.val 1 : ℕ) : ℝ) : ℂ)) := by
  rw [← linkEmb_number Λ M p]
  congr 2
  funext n
  push_cast
  rfl

private theorem sum_localTerm : ∑ i, localTerm Λ M μ w δ i =
    mass Λ M μ + electric Λ M w + δ • counterterm Λ M := by
  have h1 : ∑ p, ∑ i, star (ψ Λ M (Λ.endVertex p) i) * number M p * ψ Λ M (Λ.endVertex p) i =
      counterterm Λ M := by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun e _ ↦ ?_
    rw [Fintype.sum_bool, add_comm]
    rfl
  rw [Fintype.sum_sum_type, add_assoc, ← h1, smul_sum]
  exact congrArg (mass Λ M μ + ·) sum_add_distrib

private theorem star_localTerm (i) :
    star (localTerm Λ M μ w δ i) = localTerm Λ M μ w δ i := by
  have hr : ∀ (r : ℝ) (Z : Matrix (Conf V E M) (Conf V E M) ℂ), star (r • Z) = r • star Z :=
    fun r Z ↦ by rw [star_smul, star_trivial]
  rcases i with v | p
  · simp only [localTerm, hr, star_sum, star_mul, star_star]
  · simp only [localTerm, star_add, hr, star_sum, star_mul, star_star, star_linkEmb_diagEnd,
      number_eq Λ M p, mul_assoc]

private theorem localTerm_mem (i) :
    localTerm Λ M μ w δ i ∈ (net Λ M).region (localSupp Λ i) := by
  have hr : ∀ (r : ℝ) (S : Finset (V ⊕ E)) (Z : Matrix (Conf V E M) (Conf V E M) ℂ),
      Z ∈ (net Λ M).region S → r • Z ∈ (net Λ M).region S := fun r S Z hZ ↦ by
    rw [← Complex.coe_smul]
    exact ((net Λ M).region S).smul_mem hZ _
  rcases i with v | p
  · refine hr _ _ _ (sum_mem fun i _ ↦ ?_)
    exact star_jw_mul_jw_mem Λ M (mem_singleton_self _) (mem_singleton_self _) i i
  · refine add_mem (linkEmb_mem Λ M p _) (hr _ _ _ (sum_mem fun i _ ↦ ?_))
    rw [← linkEmb_number Λ M p, mul_assoc]
    exact hop_mem Λ M p _ (mem_insert_self _ _) (mem_insert_self _ _) i i

private theorem commute_localTerm (q : E × Fin 2) (i) :
    Commute (occupation (χ Λ M) q) (localTerm Λ M μ w δ i) := by
  have hst : ∀ v i, Commute (occupation (χ Λ M) q) (star (ψ Λ M v i)) := fun v i ↦ by
    simpa only [(isSelfAdjoint_occupation q).star_eq] using
      (commute_occupation_χ_ψ Λ M q v i).star_star
  rcases i with v | p
  · exact .smul_right (.sum_right _ _ _ fun i _ ↦
      (hst v i).mul_right (commute_occupation_χ_ψ Λ M q v i)) _
  · refine .add_right (commute_occupation_χ_linkEmb Λ M q p _)
      (.smul_right (.sum_right _ _ _ fun i _ ↦ ?_) _)
    rw [← linkEmb_number Λ M p]
    exact ((hst _ i).mul_right (commute_occupation_χ_linkEmb Λ M q p _)).mul_right
      (commute_occupation_χ_ψ Λ M q _ i)

omit [LinearOrder (V ⊕ E)] in
private theorem norm_number_le (p : E × Bool) :
    ‖(number M p : Matrix (Conf V E M) (Conf V E M) ℂ)‖ ≤ (M : ℝ) := by
  rw [number, l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg M.cast_nonneg).mpr fun q ↦ ?_
  rw [← Nat.cast_add, Complex.norm_natCast, Nat.cast_le]
  exact (q.1 p).property

private theorem norm_star_ψ_mul_le {X : Matrix (Conf V E M) (Conf V E M) ℂ} {C : ℝ}
    (hX : ‖X‖ ≤ C) (v : V) :
    ‖∑ i, star (ψ Λ M v i) * X * ψ Λ M v i‖ ≤ 2 * C := by
  have h1 : ∀ i, ‖star (ψ Λ M v i) * X * ψ Λ M v i‖ ≤ C := fun i ↦ by
    have h2 := norm_jw_le_one Λ M (.inl v) i
    refine (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) h2).trans ?_)
    refine (norm_mul_le _ _).trans ?_
    rw [norm_star]
    exact (mul_le_of_le_one_left (norm_nonneg _) h2).trans hX
  refine (norm_sum_le_of_le _ fun i _ ↦ h1 i).trans_eq ?_
  simp

private theorem norm_localTerm_inl_le {m : ℝ} (hμ : ∀ v, |μ v| ≤ m) (v : V) :
    ‖localTerm Λ M μ w δ (.inl v)‖ ≤ 2 * m := by
  have h1 := norm_star_ψ_mul_le Λ M (X := 1) norm_one.le v
  simp only [mul_one] at h1
  rw [localTerm, norm_smul, Real.norm_eq_abs, mul_comm]
  exact mul_le_mul h1 (hμ v) (abs_nonneg _) zero_le_two

private theorem norm_localTerm_inr_le {ε : ℝ} (hw : ∀ p N, N ≤ M → |w p N| ≤ ε) (hδ : 0 ≤ δ)
    (p : E × Bool) : ‖localTerm Λ M μ w δ (.inr p)‖ ≤ ε + 2 * δ * M := by
  have h0 : 0 ≤ ε := (abs_nonneg _).trans (hw p 0 M.zero_le)
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine norm_linkEmb_diagEnd_le Λ M p h0 fun n ↦ ?_
    rw [Complex.norm_real]
    exact hw p _ n.property
  · rw [norm_smul, Real.norm_of_nonneg hδ]
    refine (mul_le_mul_of_nonneg_left
      (norm_star_ψ_mul_le Λ M (norm_number_le (V := V) M p) _) hδ).trans_eq ?_
    ring

private theorem term_strength_le {m ε κ₀ : ℝ} {z : ℕ} (hμ : ∀ v, |μ v| ≤ m)
    (hw : ∀ p N, N ≤ M → |w p N| ≤ ε) (hδ : 0 ≤ δ) (hκ : 0 ≤ κ₀) (hm : 0 ≤ m) (hε : 0 ≤ ε)
    (hz : ∀ v, #{e | Λ.src e = v} + #{e | Λ.dst e = v} ≤ z) (hz2 : 2 ≤ z) (x : V ⊕ E) :
    ∑ i with x ∈ localSupp Λ i, Real.exp (κ₀ * #(localSupp Λ i)) * ‖localTerm Λ M μ w δ i‖ ≤
      2 * m * Real.exp κ₀ + z * (ε + 2 * δ * M) * Real.exp (2 * κ₀) := by
  have hC : 0 ≤ ε + 2 * δ * M := by positivity
  have h1 : ∑ v, (if x ∈ localSupp Λ (.inl v) then Real.exp (κ₀ * #(localSupp Λ (.inl v))) *
      ‖localTerm Λ M μ w δ (.inl v)‖ else 0) ≤ 2 * m * Real.exp κ₀ := by
    have h2 : ∀ v, (if x ∈ localSupp Λ (.inl v) then Real.exp (κ₀ * #(localSupp Λ (.inl v))) *
        ‖localTerm Λ M μ w δ (.inl v)‖ else 0) ≤ if x = .inl v then 2 * m * Real.exp κ₀ else 0 :=
      fun v ↦ by
        simp only [localSupp, mem_singleton, card_singleton, Nat.cast_one, mul_one]
        split_ifs
        · rw [mul_comm]
          exact mul_le_mul_of_nonneg_right (norm_localTerm_inl_le Λ M hμ v) (Real.exp_pos _).le
        · exact le_rfl
    refine (sum_le_sum fun v _ ↦ h2 v).trans ?_
    rcases x with v | e
    · simp
    · simp only [reduceCtorEq, ite_false, sum_const_zero]
      positivity
  have h3 : ∑ p, (if x ∈ localSupp Λ (.inr p) then Real.exp (κ₀ * #(localSupp Λ (.inr p))) *
      ‖localTerm Λ M μ w δ (.inr p)‖ else 0) ≤ z * (ε + 2 * δ * M) * Real.exp (2 * κ₀) := by
    have h4 : ∀ p, (if x ∈ localSupp Λ (.inr p) then Real.exp (κ₀ * #(localSupp Λ (.inr p))) *
        ‖localTerm Λ M μ w δ (.inr p)‖ else 0) ≤
        if x = .inl (Λ.endVertex p) ∨ x = .inr p.1 then
          (ε + 2 * δ * M) * Real.exp (2 * κ₀) else 0 := fun p ↦ by
      have h5 : (#(localSupp Λ (.inr p)) : ℝ) ≤ 2 := by exact_mod_cast card_le_two
      have h6 : Real.exp (κ₀ * #(localSupp Λ (.inr p))) ≤ Real.exp (2 * κ₀) :=
        Real.exp_le_exp.mpr (by nlinarith)
      have h7 : x ∈ localSupp Λ (.inr p) ↔ x = .inl (Λ.endVertex p) ∨ x = .inr p.1 := by
        simp [localSupp]
      simp only [h7]
      split_ifs
      · rw [mul_comm]
        exact mul_le_mul (norm_localTerm_inr_le Λ M hw hδ p) h6 (Real.exp_pos _).le hC
      · exact le_rfl
    refine (sum_le_sum fun p _ ↦ h4 p).trans ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_assoc (z : ℝ)]
    refine mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_)
      (mul_nonneg hC (Real.exp_pos _).le)
    rcases x with v | e
    · refine le_trans (le_of_eq ?_) (hz v)
      rw [card_filter, Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, reduceCtorEq, or_false, Sum.inl.injEq, sum_add_distrib,
        card_filter, Lattice.endVertex, ite_true, Bool.false_eq_true, ite_false, eq_comm (a := v)]
      exact add_comm _ _
    · refine le_trans (le_of_eq ?_) hz2
      rw [card_filter, Fintype.sum_prod_type]
      simp
  rw [sum_filter, Fintype.sum_sum_type]
  exact add_le_add h1 h3

private theorem commute_jw_below (x : V ⊕ E) (i : Fin 2) :
    Commute ((system Λ M).jwAnnihilation parity x i) (below V E M) := by
  have h1 : ∀ (y : V ⊕ E) (K : Module.End ℂ (Finset (Fin 2) →₀ ℂ)),
      Commute ((system Λ M).matterEmb y K) (below V E M) := fun y K ↦ by
    unfold system below
    refine Matrix.ext fun q q' ↦ ?_
    rw [mul_diagonal, diagonal_mul, configurationSystem_matterEmb_apply]
    by_cases h : q.1 = q'.1
    · rw [h, mul_comm]
    · rw [ite_eq_right fun h' ↦ h h'.1, zero_mul, mul_zero]
  have h2 : Commute ((system Λ M).jwString parity x) (below V E M) := by
    unfold jwString jwStringOn
    exact (noncommProd_commute _ _ _ _ fun l _ ↦ (h1 l _).symm).symm
  exact h2.mul_left (h1 x _)

private theorem commute_occupation_below (p : E × Fin 2) :
    Commute (occupation (χ Λ M) p) (below V E M) := by
  have h1 := commute_jw_below Λ M (.inr p.1) p.2
  have h2 : star (below V E M) = below V E M := by
    rw [below, star_eq_conjTranspose, diagonal_conjTranspose]
    congr 1
    funext q
    rw [Pi.star_apply, apply_ite star, star_one, star_zero]
  have h3 := h1.star_star
  rw [h2] at h3
  exact h3.mul_left h1

omit [LinearOrder (V ⊕ E)] in
private theorem norm_below_le_one : ‖below V E M‖ ≤ 1 := by
  rw [below, l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun q ↦ ?_
  split_ifs <;> simp

private theorem left_mem (e : E) :
    star (ψ Λ M (Λ.src e)) ⬝ᵥ WL Λ M e *ᵥ (fun j ↦ χ Λ M (e, j)) +
      star (star (ψ Λ M (Λ.src e)) ⬝ᵥ WL Λ M e *ᵥ fun j ↦ χ Λ M (e, j)) ∈
        (net Λ M).region {.inl (Λ.src e), .inr e} :=
  contract_mem Λ M (e, false) _ (fun i k ↦ truncDoubletDag M k i)
    (star_linkEmb_truncDoublet Λ M _) (x := .inl (Λ.src e)) (y := .inr e)
    (mem_insert_self _ _) (mem_insert_of_mem (mem_singleton_self _))

private theorem right_mem (e : E) :
    star (fun j ↦ χ Λ M (e, j)) ⬝ᵥ WR Λ M e *ᵥ ψ Λ M (Λ.dst e) +
      star (star (fun j ↦ χ Λ M (e, j)) ⬝ᵥ WR Λ M e *ᵥ ψ Λ M (Λ.dst e)) ∈
        (net Λ M).region {.inl (Λ.dst e), .inr e} :=
  contract_mem Λ M (e, true) (fun k j ↦ truncDoublet M j k) (fun k j ↦ truncDoubletDag M k j)
    (fun k j ↦ star_linkEmb_truncDoublet Λ M _ j k) (x := .inr e) (y := .inl (Λ.dst e))
    (mem_insert_of_mem (mem_singleton_self _)) (mem_insert_self _ _)

private theorem norm_left_le (e : E) :
    ‖star (ψ Λ M (Λ.src e)) ⬝ᵥ WL Λ M e *ᵥ fun j ↦ χ Λ M (e, j)‖ ≤ 4 * √M :=
  norm_contract_le (fun i ↦ norm_jw_le_one Λ M _ i) (fun i ↦ norm_jw_le_one Λ M _ i) fun i k ↦
    norm_linkEmb_truncDoublet_le Λ M _ i k

private theorem norm_right_le (e : E) :
    ‖star (fun j ↦ χ Λ M (e, j)) ⬝ᵥ WR Λ M e *ᵥ ψ Λ M (Λ.dst e)‖ ≤ 4 * √M :=
  norm_contract_le (fun i ↦ norm_jw_le_one Λ M _ i) (fun i ↦ norm_jw_le_one Λ M _ i) fun k j ↦
    norm_linkEmb_truncDoublet_le Λ M _ j k

private theorem occupation_mem (p : E × Fin 2) :
    occupation (χ Λ M) p ∈ (net Λ M).region {.inr p.1} :=
  star_jw_mul_jw_mem Λ M (mem_singleton_self _) (mem_singleton_self _) _ _

/-- **There are states without heavy fermions and below the cutoff**, for `M ≥ 1`. -/
theorem filledProj_mul_below_ne_zero (hM : 0 < M) : filledProj (χ Λ M) ∅ * below V E M ≠ 0 := by
  let q : Conf V E M := (fun _ ↦ default, fun _ ↦ ∅)
  let Z : Matrix (Conf V E M) (Conf V E M) ℂ := Matrix.single q q 1
  have h1 : below V E M * Z = Z := by
    ext a b
    rw [below, diagonal_mul]
    by_cases h : q = a
    · subst h
      have h2 : ∀ p, (q.1 p).val 0 + (q.1 p).val 1 < M := fun _ ↦ hM
      rw [ite_eq_left h2, one_mul]
    · simp [Z, h]
  have h2 : ∀ p, χ Λ M p * Z = 0 := fun p ↦ by
    have h3 : (system Λ M).matterEmb (.inr p.1) (site.ψ p.2) * Z = 0 := by
      ext a b
      rw [Matrix.mul_apply, Matrix.zero_apply]
      refine sum_eq_zero fun c _ ↦ ?_
      by_cases h : q = c
      · subst h
        have h4 : site.ψ p.2 (Finsupp.single (q.2 (.inr p.1)) 1) = 0 := by
          change FermionFock.basisConj (Fin 2) (FermionFock.c p.2) (Finsupp.single ∅ 1) = 0
          rw [FermionFock.basisConj_single, one_smul,
            FermionFock.c_basis_of_notMem (notMem_empty _), map_zero]
        have h5 : (system Λ M).matterEmb (.inr p.1) (site.ψ p.2) a q = 0 := by
          unfold system
          rw [configurationSystem_matterEmb_apply, h4, Finsupp.zero_apply, ite_self]
        rw [h5, zero_mul]
      · simp [Z, h]
    change (system Λ M).jwString parity (.inr p.1) *
      (system Λ M).matterEmb (.inr p.1) (site.ψ p.2) * Z = 0
    rw [mul_assoc, h3, mul_zero]
  have h3 : filledProj (χ Λ M) ∅ * Z = Z := by
    have h4 : (∑ p, occupation (χ Λ M) p) * Z = 0 := by
      rw [sum_mul]
      exact sum_eq_zero fun p _ ↦ by rw [occupation, mul_assoc, h2, mul_zero]
    have h5 := congrArg (· * Z) (isFermionModes_χ Λ M).isReducedResolvent_filledProj_empty.res_mul
    simp only [zero_smul, add_zero, mul_assoc, h4, mul_zero, sub_mul, one_mul] at h5
    exact (sub_eq_zero.mp h5.symm).symm
  intro h
  have h4 : Z = 0 := by rw [← h3, ← h1, ← mul_assoc, h, zero_mul]
  have h5 := congrFun (congrFun h4 q) q
  simp [Z] at h5

/-- **The mediated hopping with prepotential bosons below the cutoff `M`**, on any finite lattice.
For `k ≥ 1` and `λ ≥ k λ₁`, `λ₁ = 60 π e^{-κ'} J / (κ₀ - κ')`, there is a unitary `Y` that
transforms `λ Σ_e χ†_e χ_e + H_m + H_E + (g² / λ) Σ_e (ψ†_x N_L ψ_x + ψ†_y N_R ψ_y) +
g Σ_e (ψ†_x W_L χ_e + χ†_e W_R ψ_y + h.c.)`, on the states without `χ` and with less than `M` bosons
at every end of a link, into
```
H_m + H_E - (g² / λ) (Σ_e (ψ†_x W_L W_R ψ_y + h.c.) + Σ_v z_v ψ†_v ψ_v)
```
up to `(|V| + |E|) (2^{-k} · 2 J + (5 / 8) k (λ₁ / λ)² J)`. The order of the vertices and the
middles of the links is the one of the Jordan–Wigner transformation and is arbitrary. -/
theorem exists_effective {m ε g lam κ₀ κ' : ℝ} {z k : ℕ} (hμ : ∀ v, |μ v| ≤ m) (hm : 0 ≤ m)
    (hw : ∀ p N, N ≤ M → |w p N| ≤ ε) (hε : 0 ≤ ε)
    (hz : ∀ v, #{e | Λ.src e = v} + #{e | Λ.dst e = v} ≤ z) (hz2 : 2 ≤ z)
    (hl : 0 < lam) (hκ' : 0 ≤ κ') (hκ : κ' < κ₀) (hk : 0 < k) {J : ℝ}
    (hJ : J = 2 * m * Real.exp κ₀ + z * (ε + 2 * (g ^ 2 / lam) * M) * Real.exp (2 * κ₀) +
      2 * z * (|g| * (4 * √M)) * Real.exp (2 * κ₀))
    (hlam : k * energyScale J κ₀ κ' ≤ lam) :
    ∃ Y ∈ unitary (Matrix (Conf V E M) (Conf V E M) ℂ),
      ‖Y * (lam • ∑ p, occupation (χ Λ M) p + (mass Λ M μ + electric Λ M w +
            (g ^ 2 / lam) • counterterm Λ M + g • coupling Λ M)) * star Y *
          (filledProj (χ Λ M) ∅ * below V E M) -
        (mass Λ M μ + electric Λ M w - (g ^ 2 / lam) • (hopping Λ M +
            ∑ v, (#{e | Λ.src e = v} + #{e | Λ.dst e = v}) • ∑ i, star (ψ Λ M v i) * ψ Λ M v i)) *
          (filledProj (χ Λ M) ∅ * below V E M)‖ ≤
      (Fintype.card V + Fintype.card E) * ((1 / 2) ^ k * (2 * J) +
        5 / 8 * k * (energyScale J κ₀ κ' / lam) ^ 2 * J) := by
  have hδ : 0 ≤ g ^ 2 / lam := by positivity
  rw [← sum_localTerm]
  exact Lattice.exists_linkAncilla_effective_counterterm (Λ := Λ) (𝔄 := net Λ M) (α := 4 * √M)
    (f := localTerm Λ M μ w (g ^ 2 / lam)) (T := localSupp Λ) (ψ := ψ Λ M) (a := WL Λ M)
    (b := WR Λ M) (N := fun e ↦ number M (e, false)) (N' := fun e ↦ number M (e, true))
    (isFermionModes_χ Λ M) (occupation_mem Λ M) (commute_occupation_χ_ψ Λ M)
    (fun p e i j ↦ commute_occupation_χ_linkEmb Λ M p _ _)
    (fun p e i j ↦ commute_occupation_χ_linkEmb Λ M p _ _) (commute_localTerm Λ M)
    (star_gather (.refl _) (fun _ ↦ rfl) fun i ↦ (star_localTerm Λ M i).symm)
    (localTerm_mem Λ M)
    (by rintro (v | p); exacts [singleton_nonempty _, insert_nonempty _ _])
    (left_mem Λ M) (right_mem Λ M) (norm_left_le Λ M) (norm_right_le Λ M)
    hz hz2 hl hκ' hκ hk (by positivity) (by positivity)
    (term_strength_le Λ M hμ hw hδ (hκ'.trans hκ.le) hm hε hz hz2) hJ hlam
    (norm_below_le_one M) (fun v ↦ commute_jw_below Λ M (.inl v)) (commute_occupation_below Λ M)
    (WL_mul_conjTranspose_apply_mul_below Λ M) (conjTranspose_WR_mul_WR_apply_mul_below Λ M)
    (sum_localTerm Λ M)

end PrepotentialAncilla

end LGT
