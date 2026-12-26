/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.FourLinks
import LGTLean.Models.YangMills.PlaquetteSectors

/-!
# The lowest levels of the electric energy on the torus

Consider the gauge-invariant states of the links of the hypercubic torus of period `L ≥ 5`, in any
dimension, with the electric energy `a Σ_e C(J_e)`. Let the least energy `c` of a nontrivial
representation belong to `A` and its complex conjugate `A'` only, and let the others have at least
`c + g`, `0 ≤ g ≤ c`. Then the lowest levels are

* `0`, once, the state without flux;
* `4 a c`, as often as there are pairs of a plaquette and a member of `{A, A'}`: flux in the
  representation `A` runs around the plaquette in one or the other orientation;
* nothing else below `a (4 c + g)`

(`LGT.YangMills.electric_levels_torus`). The states with the energy `4 a c` have an orthonormal
basis labelled by these pairs (`LGT.YangMills.exists_plaquette_states`).
-/

open Finset Matrix ManyBody MeasureTheory LGT.CompactGroup LGT.FluxTail LGT.RepFunctions
open scoped InnerProductSpace lp

noncomputable section

namespace LGT

namespace YangMills

open MatterSites

/-! ### The squares of the torus -/

/-- The plaquettes of the torus are squares. -/
theorem isSquare_hypercubicTorus {L D : ℕ} (hL : 2 ≤ L) (x : Fin D → ZMod L) {μ ν : Fin D}
    (hμν : μ ≠ ν) : IsSquare (hypercubicTorus L D) (x, μ) (x + Pi.single μ 1, ν)
      (x + Pi.single ν 1, μ) (x, ν) x (x + Pi.single μ 1) (x + Pi.single μ 1 + Pi.single ν 1)
        (x + Pi.single ν 1) := by
  have : Fact (1 < L) := ⟨hL⟩
  have h1 : (1 : ZMod L) ≠ 0 := one_ne_zero
  have key : ∀ {y z : Fin D → ZMod L} (i : Fin D), y i ≠ z i → y ≠ z := fun i h h0 ↦ h (h0 ▸ rfl)
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact add_right_comm _ _ _
  · exact key μ (by simp)
  · exact key μ (by simp [hμν])
  · exact key ν (by simp)
  · exact key ν (by simp)
  · exact key μ (by simp [hμν])
  · exact key μ (by simp [hμν])

section Labels

variable {G : Type*} [Group G] [TopologicalSpace G]
  {ι : Type*} {d : ι → Type*} [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] {R : IrrepFamily G d}
  {O : ι}

/-- The trivial member of a family is a trivial label for the conjugate family. -/
theorem isTrivialLabel_conjFamily (hO : IsTrivialIrrep R O) :
    IsTrivialLabel (conjFamily R) O := by
  have h1 : ∀ J, (∀ g, conjFamily R J g = 1) → J = O := fun J hJ ↦ by
    have h2 : ∀ g, R.rep J g = 1 := fun g ↦ by
      ext i k
      have h3 := congrArg star (congrFun (congrFun (hJ g) i) k)
      rw [conjFamily, conjRep_apply, star_star] at h3
      rw [h3, Matrix.one_apply]
      split_ifs <;> simp
    obtain ⟨i⟩ := nonempty_index R J
    obtain ⟨k⟩ := nonempty_index R O
    refine R.eq_of_equiv (nonempty_equiv_of_mul_eq (R.irreducible J) (R.irreducible O)
      (F := Matrix.of fun _ _ ↦ 1) (fun g ↦ ?_) fun h0 ↦ ?_)
    · rw [h2, hO.rep_eq, Matrix.one_mul, Matrix.mul_one]
    · exact one_ne_zero (congrFun (congrFun h0 k) i)
  refine IsTrivialLabel.of_isIrreducible (fun g ↦ ?_)
    (fun J _ ↦ isIrreducible_conjRep (R.unitary J) (R.irreducible J)) fun J hJ ↦ ?_
  · ext i k
    rw [conjFamily, conjRep_apply, hO.rep_eq, Matrix.one_apply]
    split_ifs <;> simp
  · by_contra! h
    exact hJ (h1 J h)

end Labels

section Levels

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D₀ : G →* Matrix n n ℂ}
  [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] {μ : Measure G} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
  {hD : Continuous D₀} {hU : ∀ g, D₀ g ∈ Matrix.unitaryGroup n ℂ}
  {ι' : Type*} [Fintype ι'] {T : ι' → lieAlgebra D₀}
  {ι : Type*} {d : ι → Type*} [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] {R : IrrepFamily G d}
  {b : Module.Basis (Σ J, d J × d J) ℂ (Space D₀)} {C : ι → ℝ} {o : Σ J, d J × d J} {c : ℝ}
  {L D : ℕ}

/-- The indices of the plaquettes of the torus. -/
abbrev PlaquetteIndex (L D : ℕ) : Type :=
  (Fin D → ZMod L) × {μν : Fin D × Fin D // μν.1 < μν.2}

open Classical in
/-- **The labels of the flux around a plaquette**: `J` on two links, `J'` on the other two, and `O`
elsewhere. -/
def squareLabel (O : ι) (p : PlaquetteIndex L D) (J J' : ι) (e : (Fin D → ZMod L) × Fin D) : ι :=
  if e = (p.1, p.2.val.1) ∨ e = (p.1 + Pi.single p.2.val.1 1, p.2.val.2) then J
    else if e = (p.1 + Pi.single p.2.val.2 1, p.2.val.1) ∨ e = (p.1, p.2.val.2) then J' else O

variable (hL : 5 ≤ L)

include hL

/-- The four links of a plaquette are different. -/
private theorem links_ne (p : PlaquetteIndex L D) :
    (p.1, p.2.val.1) ≠ (p.1 + Pi.single p.2.val.2 (1 : ZMod L), p.2.val.1) ∧
    (p.1, p.2.val.1) ≠ (p.1, p.2.val.2) ∧
    (p.1 + Pi.single p.2.val.1 (1 : ZMod L), p.2.val.2) ≠
      (p.1 + Pi.single p.2.val.2 (1 : ZMod L), p.2.val.1) ∧
    (p.1 + Pi.single p.2.val.1 (1 : ZMod L), p.2.val.2) ≠ (p.1, p.2.val.2) := by
  have : Fact (1 < L) := ⟨by omega⟩
  have hne := p.2.property.ne
  refine ⟨fun h ↦ ?_, fun h ↦ hne (congrArg Prod.snd h), fun h ↦ hne (congrArg Prod.snd h).symm,
    fun h ↦ ?_⟩
  · have h1 := congrFun (congrArg Prod.fst h) p.2.val.2
    simp at h1
  · have h1 := congrFun (congrArg Prod.fst h) p.2.val.1
    simp at h1

/-- The values of the labels. -/
private theorem squareLabel_values (O : ι) (p : PlaquetteIndex L D) (J J' : ι) :
    squareLabel O p J J' (p.1, p.2.val.1) = J ∧
    squareLabel O p J J' (p.1 + Pi.single p.2.val.1 1, p.2.val.2) = J ∧
    squareLabel O p J J' (p.1 + Pi.single p.2.val.2 1, p.2.val.1) = J' ∧
    squareLabel O p J J' (p.1, p.2.val.2) = J' := by
  classical
  obtain ⟨h1, h2, h3, h4⟩ := links_ne hL p
  refine ⟨ite_eq_left (.inl rfl), ite_eq_left (.inr rfl), ?_, ?_⟩
  · rw [squareLabel, ite_eq_right (by rintro (h | h); exacts [h1 h.symm, h3 h.symm]),
      ite_eq_left (.inl rfl)]
  · rw [squareLabel, ite_eq_right (by rintro (h | h); exacts [h2 h.symm, h4 h.symm]),
      ite_eq_left (.inr rfl)]

omit hL in
private theorem squareLabel_off (O : ι) (p : PlaquetteIndex L D) (J J' : ι)
    (e : (Fin D → ZMod L) × Fin D) (h1 : e ≠ (p.1, p.2.val.1))
    (h2 : e ≠ (p.1 + Pi.single p.2.val.1 1, p.2.val.2))
    (h3 : e ≠ (p.1 + Pi.single p.2.val.2 1, p.2.val.1)) (h4 : e ≠ (p.1, p.2.val.2)) :
    squareLabel O p J J' e = O := by
  classical
  rw [squareLabel, ite_eq_right (by rintro (h | h); exacts [h1 h, h2 h]),
    ite_eq_right (by rintro (h | h); exacts [h3 h, h4 h])]

omit hL in
private theorem mem_links_iff (p : PlaquetteIndex L D) (e : (Fin D → ZMod L) × Fin D) :
    e ∈ (hypercubicSquares L D p).2.links ↔ e = (p.1, p.2.val.1) ∨
      e = (p.1 + Pi.single p.2.val.1 1, p.2.val.2) ∨
      e = (p.1 + Pi.single p.2.val.2 1, p.2.val.1) ∨ e = (p.1, p.2.val.2) := by
  change e ∈ (hypercubicPlaquette p.1 p.2.val.1 p.2.val.2).links ↔ _
  rw [links_hypercubicPlaquette]
  simp only [Finset.mem_insert, Finset.mem_singleton]

/-- A plaquette is determined by its links. -/
theorem links_hypercubicSquares_injective {p q : PlaquetteIndex L D}
    (h : (hypercubicSquares L D p).2.links = (hypercubicSquares L D q).2.links) : p = q := by
  have : Fact (1 < L) := ⟨by omega⟩
  have h1 : (1 : ZMod L) ≠ 0 := one_ne_zero
  have h2 : (1 : ZMod L) + 1 ≠ 0 := fun h ↦ by
    have h4 : ((2 : ℕ) : ZMod L) = 0 := by push_cast; linear_combination h
    have := Nat.le_of_dvd two_pos ((ZMod.natCast_eq_zero_iff 2 L).1 h4)
    omega
  obtain ⟨x, ⟨μ, ν⟩, hμν⟩ := p
  obtain ⟨y, ⟨μ', ν'⟩, hμν'⟩ := q
  have hmem := fun e ↦ (mem_links_iff (x, ⟨(μ, ν), hμν⟩) e).symm.trans
    ((Finset.ext_iff.1 h e).trans (mem_links_iff (y, ⟨(μ', ν'), hμν'⟩) e))
  dsimp only at hmem hμν hμν'
  -- the two directions
  have hdir : ∀ {ρ : Fin D} {z : Fin D → ZMod L}, (z, ρ) = (y, μ') ∨
      (z, ρ) = (y + Pi.single μ' 1, ν') ∨ (z, ρ) = (y + Pi.single ν' 1, μ') ∨ (z, ρ) = (y, ν') →
      (ρ = μ' ∧ (z = y ∨ z = y + Pi.single ν' 1)) ∨
        (ρ = ν' ∧ (z = y ∨ z = y + Pi.single μ' 1)) := by
    rintro ρ z (h | h | h | h) <;> simp only [Prod.mk.injEq] at h <;> tauto
  have ha := hdir ((hmem (x, μ)).1 (.inl rfl))
  have hb := hdir ((hmem (x + Pi.single ν 1, μ)).1 (.inr (.inr (.inl rfl))))
  have hc := hdir ((hmem (x, ν)).1 (.inr (.inr (.inr rfl))))
  have hμ : μ = μ' ∧ ν = ν' := by
    rcases ha with ⟨h3, -⟩ | ⟨h3, -⟩ <;> rcases hc with ⟨h4, -⟩ | ⟨h4, -⟩
    · exact absurd (h3.trans h4.symm) hμν.ne
    · exact ⟨h3, h4⟩
    · rw [h3, h4] at hμν; exact absurd hμν hμν'.not_gt
    · exact absurd (h3.trans h4.symm) hμν.ne
  obtain ⟨rfl, rfl⟩ := hμ
  have ha' : x = y ∨ x = y + Pi.single ν 1 := by
    rcases ha with ⟨-, h3⟩ | ⟨h3, -⟩
    exacts [h3, absurd h3 hμν.ne]
  have hb' : x + Pi.single ν 1 = y ∨ x + Pi.single ν 1 = y + Pi.single ν 1 := by
    rcases hb with ⟨-, h3⟩ | ⟨h3, -⟩
    exacts [h3, absurd h3 hμν.ne]
  have hxy : x = y := by
    rcases ha' with h3 | h3
    · exact h3
    rcases hb' with h4 | h4
    · exfalso
      have h5 := congrFun h4 ν
      rw [h3] at h5
      simp only [Pi.add_apply, Pi.single_eq_same] at h5
      exact h2 (by linear_combination h5)
    · exact add_right_cancel h4
  rw [hxy]

variable [NeZero L] (hb : IsLinkBasis μ hD hU T b (fun x ↦ C x.1) o c) (hR : IsIrrepBasis R b)
  (hO : IsTrivialIrrep R o.1) {A A' : ι} (hA : IsConjugate R A A')

include hO

omit [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G] in
/-- The sector of flux in the representation `J` around a plaquette has one invariant state. -/
private theorem finrank_squareLabel (p : PlaquetteIndex L D) {J J' : ι} (hJ : IsConjugate R J J') :
    Module.finrank ℂ (mulVecRepresentation (sectorGauge (conjFamily R) (hypercubicTorus L D)
      (squareLabel o.1 p J J'))).invariants = 1 := by
  obtain ⟨h1, h2, h3, h4⟩ := squareLabel_values hL o.1 p J J'
  exact (isSquare_hypercubicTorus (by omega) p.1 p.2.property.ne).finrank_invariants_eq_one hO
    (squareLabel_off o.1 p J J') (by rw [h1, h4]; exact hJ) (by rw [h1, h2]) (by rw [h3, h4])

include hb hR

variable {g : ℝ} (hc : 0 < c) (hg : g ≤ c)
  (hgap : ∀ J, C J < c + g → J = o.1 ∨ J = A ∨ J = A')

include hc hg hgap hA

omit hA in
/-- **The configurations of low energy of a gauge-invariant state**: no flux, or flux in the
representation `A` or its conjugate around one plaquette. -/
theorem eq_vacuum_or_exists_squareLabel {w : ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J)}
    (hw : w ∈ invariantLinks b (hypercubicTorus L D))
    {x : (Fin D → ZMod L) × Fin D → Σ J, d J × d J} (hx : w x ≠ 0)
    (hlow : ∑ e, C (x e).1 < 4 * c + g) : (x = fun _ ↦ o) ∨ ∃ (p : PlaquetteIndex L D) (J J' : ι),
      (J = A ∨ J = A') ∧ IsConjugate R J J' ∧ (fun e ↦ (x e).1) = squareLabel o.1 p J J' := by
  classical
  have hsub := hO.subsingleton
  have hso : ∀ y : Σ J, d J × d J, y.1 = o.1 → y = o := by
    rintro ⟨J, αβ⟩ hJ
    obtain rfl : J = o.1 := hJ
    exact Sigma.ext rfl (heq_of_eq (Subsingleton.elim _ _))
  have hxo : ∀ e, (x e).1 = o.1 → x e = o := fun e he ↦ hso (x e) he
  have hCc : ∀ e, (x e).1 ≠ o.1 → c ≤ C (x e).1 := fun e he ↦
    hb.le_ev (x e) fun h ↦ he (by rw [h])
  have hCo : C o.1 = 0 := hb.ev_vacuum
  have hC0 : ∀ e, 0 ≤ C (x e).1 := fun e ↦ by
    by_cases he : (x e).1 = o.1
    · rw [he, hCo]
    · exact hc.le.trans (hCc e he)
  set j : (Fin D → ZMod L) × Fin D → ι := fun e ↦ (x e).1 with hj
  have hne : (mulVecRepresentation
      (sectorGauge (conjFamily R) (hypercubicTorus L D) j)).invariants ≠ ⊥ := fun h0 ↦ by
    have h1 := sectorCoeff_mem_invariants hb hR hw j
    rw [h0, Submodule.mem_bot] at h1
    obtain ⟨a, ha⟩ := exists_sectorConfig_eq x
    refine hx ?_
    rw [← ha]
    exact congrFun h1 a
  have hleaf := isLeafless_excitedLinks (hypercubicTorus L D) (isTrivialLabel_conjFamily hO) hne
  set S := LGT.excitedLinks o.1 j with hS
  have hSm : ∀ e, e ∈ S ↔ (x e).1 ≠ o.1 := fun e ↦ LGT.mem_excitedLinks (j := j)
  have hsum : ∑ e ∈ S, C (x e).1 = ∑ e, C (x e).1 :=
    Finset.sum_subset (Finset.subset_univ _) fun e _ he ↦ by
      rw [not_not.1 (mt (hSm e).2 he), hCo]
  have hSc : ∀ e ∈ S, c ≤ C (x e).1 := fun e he ↦ hCc e ((hSm e).1 he)
  rcases S.eq_empty_or_nonempty with h0 | h0
  · refine .inl (funext fun e ↦ hxo e ?_)
    exact congrFun (LGT.excitedLinks_eq_empty_iff.1 h0) e
  refine .inr ?_
  have h4 : 4 ≤ S.card :=
    (isTriangleFree_hypercubicTorus (by omega)).four_le_card hleaf h0
  have h5 : S.card = 4 := by
    by_contra h5
    have h6 : (5 : ℝ) ≤ S.card := by exact_mod_cast (by omega : 5 ≤ S.card)
    have h7 : (S.card : ℝ) * c ≤ ∑ e ∈ S, C (x e).1 := by
      rw [← nsmul_eq_mul]
      exact Finset.card_nsmul_le_sum _ _ _ hSc
    rw [hsum] at h7
    nlinarith
  have hlab : ∀ e ∈ S, j e = A ∨ j e = A' := fun e he ↦ by
    have h6 : C (x e).1 < c + g := by
      have h7 : ((S.erase e).card : ℝ) * c ≤ ∑ e' ∈ S.erase e, C (x e').1 := by
        rw [← nsmul_eq_mul]
        exact Finset.card_nsmul_le_sum _ _ _ fun e' he' ↦ hSc e' (Finset.mem_of_mem_erase he')
      have h8 := Finset.add_sum_erase S (fun e ↦ C (x e).1) he
      rw [Finset.card_erase_of_mem he, h5] at h7
      push_cast at h7
      linarith
    exact (hgap _ h6).resolve_left ((hSm e).1 he)
  obtain ⟨p, hp⟩ := exists_links_eq_of_isLeafless hL hleaf h5
  have hmem : ∀ e, e ∈ S ↔ e = (p.1, p.2.val.1) ∨
      e = (p.1 + Pi.single p.2.val.1 1, p.2.val.2) ∨
      e = (p.1 + Pi.single p.2.val.2 1, p.2.val.1) ∨ e = (p.1, p.2.val.2) := fun e ↦ by
    rw [hp]; exact mem_links_iff p e
  have hoff : ∀ e, e ≠ (p.1, p.2.val.1) → e ≠ (p.1 + Pi.single p.2.val.1 1, p.2.val.2) →
      e ≠ (p.1 + Pi.single p.2.val.2 1, p.2.val.1) → e ≠ (p.1, p.2.val.2) → j e = o.1 := by
    intro e h1 h2 h3 h4
    by_contra h6
    have h7 := (hmem e).1 ((hSm e).2 h6)
    tauto
  obtain ⟨h1, h2, h3⟩ := (isSquare_hypercubicTorus (by omega) p.1
    p.2.property.ne).labels_of_ne_bot hO hoff hne
  refine ⟨p, j (p.1, p.2.val.1), j (p.1, p.2.val.2), hlab _ ((hmem _).2 (.inl rfl)), h1,
    funext fun e ↦ ?_⟩
  obtain ⟨g1, g2, g3, g4⟩ := squareLabel_values hL o.1 p (j (p.1, p.2.val.1)) (j (p.1, p.2.val.2))
  by_cases e1 : e = (p.1, p.2.val.1)
  · rw [e1, g1]
  by_cases e2 : e = (p.1 + Pi.single p.2.val.1 1, p.2.val.2)
  · rw [e2, g2]; exact h2
  by_cases e3 : e = (p.1 + Pi.single p.2.val.2 1, p.2.val.1)
  · rw [e3, g3]; exact h3
  by_cases e4 : e = (p.1, p.2.val.2)
  · rw [e4, g4]
  rw [squareLabel_off o.1 p _ _ e e1 e2 e3 e4]
  exact hoff e e1 e2 e3 e4

open Classical in
/-- **The states of flux around the plaquettes.** Let the period be `L ≥ 5`, let `A` and `A'` be
complex conjugate representations with the energy `c > 0`, and let all representations with an
energy below `c + g`, `g ≤ c`, be trivial, `A` or `A'`. There are orthonormal gauge-invariant
states `u_i`, labelled by the plaquettes with a member of `{A, A'}`, such that

* `u_i` is supported on configurations with the electric energy `4 a c` and with flux exactly on
  the links of the plaquette;
* a gauge-invariant state orthogonal to all `u_i` is supported on the state without flux and on the
  configurations with at least the energy `a (4 c + g)`. -/
theorem exists_plaquette_states (hCA : C A = c) (hCA' : C A' = c) {a : ℝ}
    (ha : 0 < a) : ∃ u : PlaquetteIndex L D × ({A, A'} : Finset ι) →
      ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J),
      (∀ i, u i ∈ invariantLinks b (hypercubicTorus L D)) ∧ Orthonormal ℂ u ∧
      (∀ i x, u i x ≠ 0 → ∑ e, a * C (x e).1 = 4 * a * c ∧
        ∀ e, e ∈ (hypercubicSquares L D i.1).2.links ↔ x e ≠ o) ∧
      ∀ w ∈ invariantLinks b (hypercubicTorus L D), (∀ i, ⟪u i, w⟫_ℂ = 0) → ∀ x, w x ≠ 0 →
        (x = fun _ ↦ o) ∨ a * (4 * c + g) ≤ ∑ e, a * C (x e).1 := by
  have hCo : C o.1 = 0 := hb.ev_vacuum
  have hC0 : ∀ k : Σ J, d J × d J, 0 ≤ C k.1 := fun k ↦ by
    by_cases h : k = o
    · rw [h, hCo]
    · exact hc.le.trans (hb.le_ev k h)
  -- the conjugate label
  let bar : ι → ι := fun J ↦ if J = A then A' else A
  have hbar : ∀ J, J = A ∨ J = A' → IsConjugate R J (bar J) ∧ C J = c ∧ C (bar J) = c := by
    intro J hJ
    by_cases h : J = A
    · have h1 : bar J = A' := ite_eq_left h
      rw [h1, h]
      exact ⟨hA, hCA, hCA'⟩
    · have h1 : bar J = A := ite_eq_right h
      rw [h1, hJ.resolve_left h]
      exact ⟨hA.symm, hCA', hCA⟩
  let I := PlaquetteIndex L D × ({A, A'} : Finset ι)
  have hImem : ∀ i : I, i.2.val = A ∨ i.2.val = A' := fun i ↦ by
    have h1 := i.2.property
    rwa [Finset.mem_insert, Finset.mem_singleton] at h1
  let lab : I → (Fin D → ZMod L) × Fin D → ι := fun i ↦ squareLabel o.1 i.1 i.2.val (bar i.2.val)
  -- the energy of the labels
  have hlabE : ∀ i, ∑ e, a * C (lab i e) = 4 * a * c := fun i ↦ by
    obtain ⟨g1, g2, g3, g4⟩ := squareLabel_values hL o.1 i.1 i.2.val (bar i.2.val)
    obtain ⟨n1, n2, n3, n4⟩ := links_ne hL i.1
    obtain ⟨-, k1, k2⟩ := hbar _ (hImem i)
    have hon : ∀ e ∈ (hypercubicSquares L D i.1).2.links, a * C (lab i e) = a * c := fun e he ↦ by
      rcases (mem_links_iff i.1 e).1 he with rfl | rfl | rfl | rfl
      · change a * C (squareLabel _ _ _ _ _) = _; rw [g1, k1]
      · change a * C (squareLabel _ _ _ _ _) = _; rw [g2, k1]
      · change a * C (squareLabel _ _ _ _ _) = _; rw [g3, k2]
      · change a * C (squareLabel _ _ _ _ _) = _; rw [g4, k2]
    have : Fact (1 < L) := ⟨by omega⟩
    rw [← Finset.sum_subset (Finset.subset_univ (hypercubicSquares L D i.1).2.links)
      fun e _ he ↦ ?_, Finset.sum_congr rfl hon, Finset.sum_const, card_links_hypercubicSquares,
      nsmul_eq_mul]
    · push_cast; ring
    · rw [mem_links_iff] at he
      push Not at he
      change a * C (squareLabel _ _ _ _ e) = 0
      rw [squareLabel_off o.1 i.1 _ _ e he.1 he.2.1 he.2.2.1 he.2.2.2, hCo, mul_zero]
  have hlabne : ∀ i, lab i ≠ fun _ ↦ o.1 := fun i h ↦ by
    have h1 := hlabE i
    rw [h] at h1
    simp only [hCo, mul_zero, Finset.sum_const_zero] at h1
    have : 0 < 4 * a * c := by positivity
    linarith
  have hAo : ∀ J, J = A ∨ J = A' → J ≠ o.1 := fun J hJ h ↦ by
    have := (hbar J hJ).2.1
    rw [h, hCo] at this
    exact hc.ne this
  have hlinks : ∀ i : I, ∀ e, e ∈ (hypercubicSquares L D i.1).2.links ↔ lab i e ≠ o.1 := by
    intro i e
    obtain ⟨g1, g2, g3, g4⟩ := squareLabel_values hL o.1 i.1 i.2.val (bar i.2.val)
    have hJ := hAo _ (hImem i)
    have hJ' : bar i.2.val ≠ o.1 := fun h ↦ by
      have := (hbar _ (hImem i)).2.2
      rw [h, hCo] at this
      exact hc.ne this
    rw [mem_links_iff]
    constructor
    · rintro (rfl | rfl | rfl | rfl)
      · change squareLabel _ _ _ _ _ ≠ _; rwa [g1]
      · change squareLabel _ _ _ _ _ ≠ _; rwa [g2]
      · change squareLabel _ _ _ _ _ ≠ _; rwa [g3]
      · change squareLabel _ _ _ _ _ ≠ _; rwa [g4]
    · intro h
      by_contra h0
      push Not at h0
      exact h (squareLabel_off o.1 i.1 _ _ e h0.1 h0.2.1 h0.2.2.1 h0.2.2.2)
  have hlabinj : Function.Injective lab := fun i i' h ↦ by
    have h1 : i.1 = i'.1 := links_hypercubicSquares_injective hL (Finset.ext fun e ↦ by
      rw [hlinks, hlinks, h])
    refine Prod.ext h1 (Subtype.ext ?_)
    have h2 := (squareLabel_values hL o.1 i.1 i.2.val (bar i.2.val)).1
    have h3 := (squareLabel_values hL o.1 i'.1 i'.2.val (bar i'.2.val)).1
    refine h2.symm.trans (Eq.trans ?_ h3)
    rw [show ((i.1.1, i.1.2.val.1) : (Fin D → ZMod L) × Fin D) = (i'.1.1, i'.1.2.val.1) by rw [h1]]
    exact congrFun h (i'.1.1, i'.1.2.val.1)
  -- the states
  have hone : ∀ i, Module.finrank ℂ (mulVecRepresentation (sectorGauge (conjFamily R)
      (hypercubicTorus L D) (lab i))).invariants = 1 := fun i ↦
    finrank_squareLabel hL hO i.1 (hbar _ (hImem i)).1
  choose f hf0 hfs using fun i ↦ finrank_eq_one_iff'.1 (hone i)
  let u : I → ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J) := fun i ↦
    sectorVector (lab i) (f i).val
  have hu : ∀ i, u i ∈ invariantLinks b (hypercubicTorus L D) := fun i ↦
    sectorVector_mem_invariantLinks hb hR (f i).property
  have hu0 : ∀ i, u i ≠ 0 := fun i h ↦ hf0 i (Subtype.ext
    (sectorVector_injective (lab i) (h.trans (map_zero _).symm)))
  have husupp : ∀ i x, u i x ≠ 0 → (fun e ↦ (x e).1) = lab i := fun i x hx ↦ by
    by_contra h
    exact hx (sectorVector_apply_of_ne _ _ h)
  have hinner : ∀ φ ψ : ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J),
      (∀ x, φ x = 0 ∨ ψ x = 0) → ⟪φ, ψ⟫_ℂ = 0 := fun φ ψ h ↦ by
    rw [lp.inner_eq_tsum]
    refine (tsum_congr fun x ↦ ?_).trans tsum_zero
    rw [RCLike.inner_apply]
    rcases h x with h | h <;> simp [h]
  have hscale : ∀ x : (Fin D → ZMod L) × Fin D → Σ J, d J × d J,
      ∑ e, a * C (x e).1 = a * ∑ e, C (x e).1 := fun x ↦ (Finset.mul_sum _ _ _).symm
  have hso : ∀ x : Σ J, d J × d J, x.1 ≠ o.1 ↔ x ≠ o := fun x ↦ by
    refine not_congr ⟨fun hx ↦ ?_, fun hx ↦ by rw [hx]⟩
    have hsub := hO.subsingleton
    obtain ⟨J, αβ⟩ := x
    obtain rfl : J = o.1 := hx
    exact Sigma.ext rfl (heq_of_eq (Subsingleton.elim _ _))
  have hsm : ∀ i x, (((‖u i‖⁻¹ : ℝ) : ℂ) • u i) x ≠ 0 → u i x ≠ 0 := fun i x h h0 ↦ h (by
    change ((‖u i‖⁻¹ : ℝ) : ℂ) * u i x = 0
    rw [h0, mul_zero])
  refine ⟨fun i ↦ ((‖u i‖⁻¹ : ℝ) : ℂ) • u i, fun i ↦ Submodule.smul_mem _ _ (hu i), ⟨fun i ↦ ?_,
    fun i i' hii ↦ hinner _ _ fun x ↦ ?_⟩, fun i x hx ↦ ?_, fun w hw hwu x hx ↦ ?_⟩
  · rw [norm_smul, Complex.norm_real, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 (hu0 i))]
  · by_contra! h
    exact hii (hlabinj ((husupp _ x (hsm i x h.1)).symm.trans (husupp _ x (hsm i' x h.2))))
  · have h1 := husupp i x (hsm i x hx)
    refine ⟨by rw [← hlabE i, ← h1], fun e ↦ ?_⟩
    rw [hlinks, ← h1]
    exact hso (x e)
  · refine or_iff_not_imp_right.2 fun hlt ↦ ?_
    rw [hscale] at hlt
    have h1 : ∑ e, C (x e).1 < 4 * c + g := by
      by_contra h
      exact hlt (mul_le_mul_of_nonneg_left (not_lt.1 h) ha.le)
    rcases eq_vacuum_or_exists_squareLabel hL hb hR hO hc hg hgap hw hx h1 with
      h | ⟨p, J, J', hJ, hJJ, h⟩
    · exact h
    · have h2 : J' = bar J := hJJ.unique (hbar J hJ).1
      let i : I := (p, ⟨J, by simpa using hJ⟩)
      have hi : (fun e ↦ (x e).1) = lab i := by rw [h, h2]
      -- the coefficients of `w` in the sector are a multiple of those of `u_i`
      obtain ⟨r, hr⟩ := hfs i ⟨_, sectorCoeff_mem_invariants hb hR hw (lab i)⟩
      have hr' : ∀ y, (fun e ↦ (y e).1) = lab i → w y = r * u i y := fun y hy ↦ by
        have h3 : ∃ α, sectorConfig (lab i) α = y := by rw [← hy]; exact exists_sectorConfig_eq y
        obtain ⟨α, rfl⟩ := h3
        have h4 := congrFun (congrArg Subtype.val hr) α
        change _ = r * sectorVector (lab i) (f i).val (sectorConfig (lab i) α)
        rw [sectorVector_apply_config]
        exact h4.symm
      have h5 : ⟪u i, w⟫_ℂ = r * ⟪u i, u i⟫_ℂ := by
        rw [lp.inner_eq_tsum, lp.inner_eq_tsum, ← tsum_mul_left]
        refine tsum_congr fun y ↦ ?_
        rw [RCLike.inner_apply, RCLike.inner_apply]
        by_cases hy : u i y = 0
        · simp [hy]
        · rw [hr' y (husupp i y hy)]; ring
      have h6 : ⟪u i, w⟫_ℂ = 0 := by
        have h7 := hwu i
        rw [inner_smul_left] at h7
        refine (mul_eq_zero.1 h7).resolve_left ?_
        rw [Complex.conj_ofReal]
        exact Complex.ofReal_ne_zero.2 (inv_ne_zero (norm_ne_zero_iff.2 (hu0 i)))
      rw [h5] at h6
      have h7 : r = 0 := (mul_eq_zero.1 h6).resolve_right (inner_self_ne_zero.2 (hu0 i))
      exact (hx (by rw [hr' x hi, h7, zero_mul])).elim

open Classical in
/-- **The lowest levels of the electric energy on the torus.** Let the period be `L ≥ 5`, let `A`
and `A'` be complex conjugate representations with the energy `c > 0`, and let all representations
with an energy below `c + g`, `0 < g ≤ c`, be trivial, `A` or `A'`. Let `m` be the number of the
plaquettes, times two if `A ≠ A'`. Then the levels of `a Σ_e C(J_e)` on the gauge-invariant states
are `e_0 = 0`, `e_1 = … = e_m = 4 a c`, and `e_{m+1} ≥ a (4 c + g)` if there are so many states. -/
theorem electric_levels_torus (hg0 : 0 < g) (hCA : C A = c) (hCA' : C A' = c) {a : ℝ} (ha : 0 < a)
    {m : ℕ} (hm : m = Fintype.card (PlaquetteIndex L D) * ({A, A'} : Finset ι).card) :
    (∀ k ≤ m, (levelBounds (invariantLinks b (hypercubicTorus L D))
      (fun x ↦ ∑ e, a * C (x e).1) 0 k).Nonempty) ∧
    level (invariantLinks b (hypercubicTorus L D)) (fun x ↦ ∑ e, a * C (x e).1) 0 0 = 0 ∧
    (∀ k, 1 ≤ k → k ≤ m →
      level (invariantLinks b (hypercubicTorus L D)) (fun x ↦ ∑ e, a * C (x e).1) 0 k =
        4 * a * c) ∧
    ((levelBounds (invariantLinks b (hypercubicTorus L D))
      (fun x ↦ ∑ e, a * C (x e).1) 0 (m + 1)).Nonempty →
      a * (4 * c + g) ≤
        level (invariantLinks b (hypercubicTorus L D)) (fun x ↦ ∑ e, a * C (x e).1) 0 (m + 1)) := by
  have hCo : C o.1 = 0 := hb.ev_vacuum
  have hC0 : ∀ k : Σ J, d J × d J, 0 ≤ C k.1 := fun k ↦ by
    by_cases h : k = o
    · rw [h, hCo]
    · exact hc.le.trans (hb.le_ev k h)
  obtain ⟨u, hu, huo, husupp, huw⟩ :=
    exists_plaquette_states (L := L) (D := D) hL hb hR hO hA hc hg hgap hCA hCA' ha
  let v : ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J) := ketL2 fun _ ↦ o
  have hvsupp : ∀ x, v x ≠ 0 → x = fun _ ↦ o := fun x hx ↦ by
    by_contra h
    exact hx (by rw [ketL2_apply, ite_eq_right h])
  have hvu : ∀ i, ⟪v, u i⟫_ℂ = 0 := fun i ↦ by
    rw [inner_ketL2]
    by_contra h
    have h1 := (husupp i _ h).1
    simp only [hCo, mul_zero, Finset.sum_const_zero] at h1
    have : 0 < 4 * a * c := by positivity
    linarith
  let ex := Fintype.equivFinOfCardEq (α := PlaquetteIndex L D × ({A, A'} : Finset ι)) (n := m) (by
    rw [hm, Fintype.card_prod, Fintype.card_coe])
  have hli : LinearIndependent ℂ (Fin.cons v (u ∘ ex.symm) :
      Fin (m + 1) → ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J)) := by
    refine linearIndependent_of_ne_zero_of_inner_eq_zero (𝕜 := ℂ) (fun i ↦ ?_) fun i i' hii ↦ ?_
    · refine Fin.cases ?_ (fun i ↦ ?_) i
      · rw [Fin.cons_zero]
        intro h
        have h1 := congrArg (fun φ : ConfigL2 _ _ ↦ φ fun _ ↦ o) h
        simp [v, ketL2_apply] at h1
      · rw [Fin.cons_succ]; exact huo.ne_zero _
    · induction i using Fin.cases with
      | zero =>
        induction i' using Fin.cases with
        | zero => exact absurd rfl hii
        | succ i' => exact hvu (ex.symm i')
      | succ i =>
        induction i' using Fin.cases with
        | zero => exact inner_eq_zero_symm.1 (hvu (ex.symm i))
        | succ i' => exact huo.2 fun h ↦ hii (congrArg Fin.succ (ex.symm.injective h))
  have hscale : ∀ x : (Fin D → ZMod L) × Fin D → Σ J, d J × d J,
      ∑ e, a * C (x e).1 = a * ∑ e, C (x e).1 := fun x ↦ (Finset.mul_sum _ _ _).symm
  have hvac : ∀ w ∈ invariantLinks b (hypercubicTorus L D), ⟪v, w⟫_ℂ = 0 → w (fun _ ↦ o) = 0 :=
    fun w _ h ↦ by rwa [inner_ketL2] at h
  refine level_of_band (fun x ↦ Finset.sum_nonneg fun e _ ↦ mul_nonneg ha.le (hC0 _))
    (ε := 4 * a * c) (γ := a * (4 * c + g)) (by positivity) (ketL2_vacuum_mem_invariantLinks hb)
    (fun i ↦ hu _) hli (fun x ↦ ?_) (fun i x ↦ ?_) (fun w hw hwv x hx ↦ ?_)
    fun w hw hwv hwu x hx ↦ ?_
  · by_cases h : v x = 0
    · exact (congrArg _ h).trans (mul_zero _)
    · rw [hvsupp x h]
      simp [hCo]
  · by_cases h : u (ex.symm i) x = 0
    · change _ * u (ex.symm i) x = _ * u (ex.symm i) x
      rw [h, mul_zero, mul_zero]
    · change ((∑ e, a * C (x e).1 : ℝ) : ℂ) * u (ex.symm i) x = _ * u (ex.symm i) x
      rw [(husupp _ x h).1]
  · by_contra hlt
    rw [hscale] at hlt
    have h1 : ∑ e, C (x e).1 < 4 * c := by
      by_contra h
      exact hlt (by nlinarith [mul_le_mul_of_nonneg_left (not_lt.1 h) ha.le])
    -- a component along the states of the plaquettes has the energy `4 a c`
    set w' := w - ∑ i, ⟪u i, w⟫_ℂ • u i with hw'
    have h2 : w' x = w x := by
      rw [hw', lp.coeFn_sub, Pi.sub_apply, lp.coeFn_sum, Finset.sum_apply,
        Finset.sum_eq_zero fun i _ ↦ ?_, sub_zero]
      change ⟪u i, w⟫_ℂ * u i x = 0
      by_contra h
      have h3 := (husupp i x (right_ne_zero_of_mul h)).1
      rw [hscale] at h3
      nlinarith
    have h3 : w' ∈ invariantLinks b (hypercubicTorus L D) :=
      Submodule.sub_mem _ hw (Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (hu i))
    have h4 : ∀ i, ⟪u i, w'⟫_ℂ = 0 := fun i ↦ by
      rw [hw', inner_sub_right, huo.inner_right_fintype, sub_self]
    rcases huw w' h3 h4 x (by rwa [h2]) with h | h
    · rw [h] at hx; exact hx (hvac w hw hwv)
    · rw [hscale] at h
      nlinarith
  · rcases huw w hw (fun i ↦ by simpa using hwu (ex i)) x hx with h | h
    · rw [h] at hx; exact (hx (hvac w hw hwv)).elim
    · exact h

end Levels

end YangMills

end LGT

end
