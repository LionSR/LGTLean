/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CompactQEDAreaLaw

/-!
# The area law for compact QED in 2+1 dimensions without a cutoff, given the gap: proofs

The definitions and the statements repeat those of `Challenge.lean`. The library states them for a
general operator with a diagonal part and finitely many shifts, for paths on a lattice and for
regions of `ℤ × ℤ`; the lemmas below identify the two forms. The proofs are
`LGT.CompactQED.exists_fluxEntropy_le` and `LGT.CompactQED.exists_isGappedGroundStateOn_square`.
-/

open Matrix

open scoped ComplexConjugate ENNReal lp

noncomputable section

namespace LGTComparator.CompactQEDAreaLaw

/-! ### The lattice -/

/-- The vertices of the `L × L` square lattice. -/
abbrev Vertex (L : ℕ) : Type := Fin L × Fin L

/-- The links: every vertex `v` carries the link `(v, 0)` to the right and the link `(v, 1)`
upwards. The links at the right and at the upper side end at additional points. -/
abbrev Link (L : ℕ) : Type := Vertex L × Fin 2

/-- The points at which links start or end. -/
abbrev Point (L : ℕ) : Type := Fin (L + 1) × Fin (L + 1)

variable {L : ℕ}

/-- The start of a link. -/
def source (e : Link L) : Point L := (e.1.1.castSucc, e.1.2.castSucc)

/-- The end of a link. -/
def target (e : Link L) : Point L :=
  if e.2 = 0 then (e.1.1.succ, e.1.2.castSucc) else (e.1.1.castSucc, e.1.2.succ)

variable (L) in
/-- The plaquettes, given by the lower left corner. -/
abbrev Plaquette : Type := {v : Vertex L // (v.1 : ℕ) + 1 < L ∧ (v.2 : ℕ) + 1 < L}

/-- The lower right corner of a plaquette. -/
def Plaquette.right (p : Plaquette L) : Vertex L := (⟨p.val.1 + 1, p.property.1⟩, p.val.2)

/-- The upper left corner of a plaquette. -/
def Plaquette.up (p : Plaquette L) : Vertex L := (p.val.1, ⟨p.val.2 + 1, p.property.2⟩)

/-! ### The states and the Hamiltonian -/

variable (L) in
/-- The configurations of the electric flux: an integer on every link, without a cutoff. -/
abbrev Flux : Type := Link L → ℤ

/-- The flux of one unit around a plaquette, counterclockwise. -/
def loop (p : Plaquette L) : Flux L :=
  Pi.single (p.val, 0) 1 + Pi.single (p.right, 1) 1 - Pi.single (p.up, 0) 1 -
    Pi.single (p.val, 1) 1

/-- **Gauss's law without static charges**: at every point the flux of the outgoing links is that of
the incoming links. At the additional points this says that no flux leaves the lattice. -/
def GaussLaw (l : Flux L) : Prop :=
  ∀ x : Point L, ∑ e with source e = x, l e = ∑ e with target e = x, l e

/-- **The Hamiltonian** on functions of the flux,
`(H ψ)(l) = (g² / 2) Σ_e l_e² ψ(l) - (1 / (2 g²)) Σ_p (ψ(l + p) + ψ(l - p))`. -/
def hamiltonian (g : ℝ) (ψ : Flux L → ℂ) (l : Flux L) : ℂ :=
  ((g ^ 2 / 2 * ∑ e, (l e : ℝ) ^ 2 : ℝ) : ℂ) * ψ l -
    ((1 / (2 * g ^ 2) : ℝ) : ℂ) * ∑ p, (ψ (l + loop p) + ψ (l - loop p))

/-- `Ω` is **a normalized ground state with the energy `E₀` and the gap `Δ` among the states without
static charges**: `Ω` satisfies Gauss's law, `H Ω = E₀ Ω`, and `⟨y, H y⟩ ≥ (E₀ + Δ) ‖y‖²` for every
finitely supported `y` that satisfies Gauss's law and is orthogonal to `Ω`. -/
structure IsGappedGroundState (g : ℝ) (Ω : ℓ²(Flux L, ℂ)) (E₀ Δ : ℝ) : Prop where
  norm_eq_one : ‖Ω‖ = 1
  gauss_law : ∀ l, ¬ GaussLaw l → Ω l = 0
  eigen : ∀ l, hamiltonian g Ω l = E₀ * Ω l
  gap : ∀ y : Flux L →₀ ℂ, (∀ l, ¬ GaussLaw l → y l = 0) → ∑ l ∈ y.support, conj (Ω l) * y l = 0 →
    (E₀ + Δ) * ∑ l ∈ y.support, ‖y l‖ ^ 2 ≤
      (∑ l ∈ y.support, conj (y l) * hamiltonian g y l).re

/-! ### The entropy -/

/-- For a finite matrix `M` with `M Mᴴ = p ρ`, where `ρ` is a density matrix, the number `p S(ρ)`
with `S(ρ) = -tr ρ log ρ`. -/
def weightedEntropy {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) : ℝ :=
  ∑ i, Real.negMulLog ((isHermitian_mul_conjTranspose_self M).eigenvalues i) -
    Real.negMulLog (trace (M * Mᴴ)).re

/-- The flux configuration with the values `a` on the links in `B` and `b` on the others. -/
def glue {B : Finset (Link L)} (a : {e // e ∈ B} → ℤ) (b : {e // e ∉ B} → ℤ) : Flux L :=
  fun e ↦ if h : e ∈ B then a ⟨e, h⟩ else b ⟨e, h⟩

/-- **The entanglement entropy** of the links in `B` in the state `ψ`, with values in `[0, ∞]`: the
supremum over all finite sets of configurations of `B` and of its complement of `p S(ρ)`, where `p`
is the weight of the restriction of `ψ` to these configurations and `ρ` the reduced density matrix
of the normalized restriction. The number `p S(ρ)` does not decrease when configurations are
added. -/
def entropy (ψ : Flux L → ℂ) (B : Finset (Link L)) : ℝ≥0∞ :=
  ⨆ (m : ℕ) (n : ℕ) (a : Fin m ↪ ({e // e ∈ B} → ℤ)) (b : Fin n ↪ ({e // e ∉ B} → ℤ)),
    ENNReal.ofReal (weightedEntropy (Matrix.of fun i j ↦ ψ (glue (a i) (b j))))

/-- The links that belong to a set of vertices: the outgoing links of its vertices. -/
def linksOf (A : Finset (Vertex L)) : Finset (Link L) := Finset.univ.filter fun e ↦ e.1 ∈ A

/-- Two vertices are nearest neighbours. -/
def Adjacent (v w : Vertex L) : Prop :=
  v.2 = w.2 ∧ ((v.1 : ℕ) + 1 = w.1 ∨ (w.1 : ℕ) + 1 = v.1) ∨
    v.1 = w.1 ∧ ((v.2 : ℕ) + 1 = w.2 ∨ (w.2 : ℕ) + 1 = v.2)

open scoped Classical in
/-- **The boundary** `∂A`: the pairs of nearest neighbours `v ∈ A`, `w ∉ A`. -/
def boundary (A : Finset (Vertex L)) : Finset (Vertex L × Vertex L) :=
  Finset.univ.filter fun p ↦ p.1 ∈ A ∧ p.2 ∉ A ∧ Adjacent p.1 p.2

/-! ### Comparison with the library -/

section Bridge

open LGT LGT.CompactQED LGT.PlanarLinks LGT.StrongCoupling LGT.FluxTail LGT.ZNLimit

theorem loop_eq (p : Plaquette L) : loop p = (plaquettes L p).2.flow := by
  simp only [plaquettes, plaquette, Lattice.Path.flow, Lattice.Path.flow_cast, add_zero]
  rw [loop, sub_eq_add_neg, sub_eq_add_neg, add_assoc, add_assoc]
  rfl

theorem hamiltonian_eq (g : ℝ) (ψ : Flux L → ℂ) (l : Flux L) :
    hamiltonian g ψ l = (hopData (squareLinks L) (plaquettes L) g).act ψ l := by
  have h : (1 / (2 * g ^ 2) : ℝ) = (g ^ 2)⁻¹ / 2 := by
    rw [one_div, mul_inv]
    ring
  simp only [hamiltonian, HopData.act, hopData, Complex.conj_ofReal, h, Equiv.addRight_symm,
    Equiv.coe_addRight, ← loop_eq, sub_eq_add_neg, ← mul_add, ← Finset.mul_sum]
  rw [Complex.ofReal_neg, neg_mul]

theorem gaussLaw_iff (l : Flux L) : GaussLaw l ↔ l ∈ fluxSector (squareLinks L) 0 := by
  simp only [GaussLaw, fluxSector, Set.mem_ofPred_eq, funext_iff, Lattice.divergence, Pi.zero_apply,
    sub_eq_zero, Finset.sum_filter]
  rfl

theorem memℓp_finsupp (y : Flux L →₀ ℂ) : Memℓp (y : Flux L → ℂ) 2 :=
  (memℓp_zero (y.support.finite_toSet.subset fun _ h ↦ Finsupp.mem_support_iff.2 h)).of_exponent_ge
    zero_le

theorem energy_eq (g : ℝ) (y : Flux L →₀ ℂ) :
    (∑ l ∈ y.support, conj (y l) * hamiltonian g y l).re =
      (hopData (squareLinks L) (plaquettes L) g).form y := by
  have h : (hopData (squareLinks L) (plaquettes L) g).act y =
      hamiltonianKS (squareLinks L) (plaquettes L) g y :=
    funext fun l ↦ (hamiltonianKS_apply _ _ g y l).symm
  rw [form_eq_re_tsum _ (memℓp_finsupp y) (h ▸ memℓp_finsupp _),
    tsum_eq_sum (s := y.support) fun l hl ↦ by simp [Finsupp.notMem_support_iff.1 hl]]
  simp only [hamiltonian_eq]

theorem norm_sq_eq (y : Flux L →₀ ℂ) : ∑ l ∈ y.support, ‖y l‖ ^ 2 = ∑' l, ‖y l‖ ^ 2 :=
  (tsum_eq_sum fun l hl ↦ by simp [Finsupp.notMem_support_iff.1 hl]).symm

theorem isGappedGroundState_iff (g : ℝ) (Ω : ℓ²(Flux L, ℂ)) (E₀ Δ : ℝ) :
    IsGappedGroundState g Ω E₀ Δ ↔ (hopData (squareLinks L) (plaquettes L) g).IsGappedGroundStateOn
      (fluxSector (squareLinks L) 0) Ω E₀ Δ := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    simp only [gaussLaw_iff, hamiltonian_eq] at h2 h3
    simp only [gaussLaw_iff, energy_eq, norm_sq_eq] at h4
    exact ⟨h1, h3, h2, h4⟩
  · rintro ⟨h1, h3, h2, h4⟩
    refine ⟨h1, ?_, ?_, ?_⟩
    · simpa only [gaussLaw_iff] using h2
    · simpa only [hamiltonian_eq] using h3
    · simpa only [gaussLaw_iff, energy_eq, norm_sq_eq] using h4

theorem entropy_eq (ψ : Flux L → ℂ) (B : Finset (Link L)) : entropy ψ B = fluxEntropy ψ B := rfl

/-- A set of vertices as a region of the library. -/
def region (A : Finset (Vertex L)) : Finset ↥(ManyBody.rectangularDomain L L) :=
  A.map (ManyBody.rectangleSiteEquiv L L).toEmbedding

theorem mem_region {A : Finset (Vertex L)} {v : Vertex L} :
    ManyBody.rectangleSiteEquiv L L v ∈ region A ↔ v ∈ A := by
  simp [region]

theorem linksOf_eq (A : Finset (Vertex L)) : linksOf A = LGT.CompactQED.linksOf (region A) := by
  ext e
  rw [linksOf, Finset.mem_filter, ← mem_region (A := A)]
  simp only [LGT.CompactQED.linksOf, ManyBody.mem_sitesOver, Finset.mem_univ, true_and]
  exact Iff.rfl

theorem card_edgeBoundary_le (A : Finset (Vertex L)) :
    (ManyBody.edgeBoundary (ManyBody.planeDomainGraph (ManyBody.rectangularDomain L L))
      (region A)).card ≤ (boundary A).card := by
  classical
  let φ := ManyBody.rectangleSiteEquiv L L
  refine (Finset.card_le_card fun e he ↦ ?_).trans
    (Finset.card_image_le (s := boundary A) (f := fun p ↦ s(φ p.1, φ p.2)))
  obtain ⟨hadj, x, hx, y, hy, rfl⟩ := ManyBody.mem_edgeBoundary.1 he
  obtain ⟨v, rfl⟩ := φ.surjective x
  obtain ⟨w, rfl⟩ := φ.surjective y
  refine Finset.mem_image.2 ⟨(v, w), ?_, rfl⟩
  rw [boundary, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, mem_region.1 hx, fun h ↦ hy (mem_region.2 h), ?_⟩
  have h : (ManyBody.squareLatticeGraph L L).Adj v w :=
    (ManyBody.rectangleGraphIso L L).map_rel_iff.1 hadj
  simpa only [Adjacent, ManyBody.squareLatticeGraph_adj, ManyBody.squareLatticeHorizontalNeighbor,
    ManyBody.squareLatticeVerticalNeighbor] using h

theorem entropy_le {C : ℝ} (hC : 0 ≤ C) {Ω : ℓ²(Flux L, ℂ)}
    (h : ∀ A : Finset ↥(ManyBody.rectangularDomain L L),
      fluxEntropy Ω (LGT.CompactQED.linksOf A) ≤ ENNReal.ofReal (C * (ManyBody.edgeBoundary
        (ManyBody.planeDomainGraph (ManyBody.rectangularDomain L L)) A).card))
    (A : Finset (Vertex L)) : entropy Ω (linksOf A) ≤ ENNReal.ofReal (C * (boundary A).card) := by
  rw [entropy_eq, linksOf_eq]
  exact (h _).trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (Nat.cast_le.2 (card_edgeBoundary_le A)) hC))

end Bridge

/-! ### The theorems -/

/-- **A gap implies the area law, without a cutoff.** `C` depends on `g` and `Δ` only. -/
theorem entropy_le_of_gap {g : ℝ} (hg : g ≠ 0) {Δ : ℝ} (hΔ : 0 < Δ) :
    ∃ C : ℝ, ∀ (L : ℕ) (Ω : ℓ²(Flux L, ℂ)) (E₀ : ℝ), IsGappedGroundState g Ω E₀ Δ →
      ∀ A : Finset (Vertex L), entropy Ω (linksOf A) ≤ ENNReal.ofReal (C * (boundary A).card) := by
  obtain ⟨C, hC, h⟩ := LGT.CompactQED.exists_fluxEntropy_le hg hΔ
  exact ⟨C, fun L Ω E₀ hΩ ↦ entropy_le hC (h L Ω E₀ ((isGappedGroundState_iff _ _ _ _).1 hΩ))⟩

/-- **The area law at strong coupling**, without a hypothesis on the gap: for `g⁴ ≥ 40 e` there is
for every `L` a ground state with the gap `g² / 2 - 4 e / g² > 0`, and it satisfies the area law
with a constant that does not depend on `L`. -/
theorem entropy_le_of_strong_coupling {g : ℝ} (hg : g ≠ 0) (hstrong : 40 * Real.exp 1 ≤ g ^ 4) :
    0 < g ^ 2 / 2 - 4 * Real.exp 1 / g ^ 2 ∧
    ∃ C : ℝ, ∀ L : ℕ, ∃ (Ω : ℓ²(Flux L, ℂ)) (E₀ : ℝ),
      IsGappedGroundState g Ω E₀ (g ^ 2 / 2 - 4 * Real.exp 1 / g ^ 2) ∧
      ∀ A : Finset (Vertex L), entropy Ω (linksOf A) ≤ ENNReal.ofReal (C * (boundary A).card) := by
  obtain ⟨hΔ, H⟩ := LGT.CompactQED.exists_isGappedGroundStateOn_square hg hstrong
  obtain ⟨C, hC, h⟩ := LGT.CompactQED.exists_fluxEntropy_le hg hΔ
  refine ⟨hΔ, C, fun L ↦ ?_⟩
  obtain ⟨Ω, E₀, hΩ⟩ := H L
  exact ⟨Ω, E₀, (isGappedGroundState_iff _ _ _ _).2 hΩ, entropy_le hC (h L Ω E₀ hΩ)⟩

end LGTComparator.CompactQEDAreaLaw
