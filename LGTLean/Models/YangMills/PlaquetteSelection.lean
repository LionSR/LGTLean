/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.HypercubicPlaquettePairs
import LGTLean.Models.YangMills.GlueballStates
import LGTLean.Models.YangMills.LoopPhases

/-!
# Selection rules for the states of two oriented squares

*Setting.* A compact gauge group acts through its defining representation `D₀`, by unitary `N × N`
matrices. On the torus `(ℤ/L)^D` the states are the square-summable functions of the labels of the
links, for an eigenbasis `b` of the electric energy `E²` of one link with the eigenvalues `ev` and
the constant function `b o` (`IsLinkBasis`). For an oriented square `i = (p, s)`, a plaquette `p`
with an orientation `s`, `W_i = hb.loopOperator (orientedSteps p s)` is the trace of the link
variables around it, and `twoSquares i r = W_i W_r 1`, where `1` is the state without flux.

The second order of perturbation theory for the energy of one glueball contains the matrix elements
`⟨W_i W_r 1, (H₀ - ε)⁻¹ W_j W_u 1⟩` of the electric energy `H₀ = a ∑_e E_e²` (`resolventForm`). Let
`L ≥ 3` and let some group element act by a scalar `w`. If `w⁴ ≠ 1`, as for `SU(3)`, the matrix
element vanishes unless

* `(j, u) = (i, r)` or `(j, u) = (r, i)`, or
* `r` is the reversal of `i` and `u` the reversal of `j`.

If only `w² ≠ 1`, as for `SU(4)`, there is the further case `r = i`, `u = j` with `j` the reversal
of `i`, which needs all squares to lie on one plaquette.

*Proof.* For `L ≥ 3` each of at most four distinct plaquettes has a link that belongs to none of the
others. Translation by the central element at this link multiplies `W_i` by `w`, `w⁻¹` or `1`
according to the orientation of `i` on this plaquette. It commutes with `H₀`, so that a nonzero
matrix element requires equal phases on both sides, for every plaquette.

## Main definitions

* `LGT.YangMills.IsLinkBasis.twoSquares`: the state `W_i W_r 1`.

## Main results

* `LGT.YangMills.exists_private_link`: the link of one plaquette only.
* `LGT.YangMills.IsLinkBasis.match_twoSquares`, `LGT.YangMills.IsLinkBasis.match_twoSquares_sq`,
  `LGT.YangMills.IsLinkBasis.match_twoSquares_of_ne`: the selection rules.
-/

open Matrix ManyBody MeasureTheory LGT.CompactGroup LGT.FluxTail LGT.PatternGap
  LGT.ProductVacuum LGT.RepFunctions
open scoped InnerProductSpace lp

noncomputable section

namespace LGT.YangMills

open MatterSites

section Geometry

variable {L D : ℕ}

/-- For `L ≥ 3`, each member of a set of at most four plaquettes has a link that belongs to none of
the others. -/
theorem exists_private_link (hL : 3 ≤ L) {S : Finset (PlaquetteIndex L D)}
    (hS : S.card ≤ 4) {p : PlaquetteIndex L D} (hp : p ∈ S) :
    ∃ e ∈ (hypercubicSquares L D p).2.links, ∀ q ∈ S, q ≠ p →
      e ∉ (hypercubicSquares L D q).2.links := by
  classical
  have : Fact (1 < L) := ⟨by omega⟩
  let f := fun q ↦ (hypercubicSquares L D p).2.links ∩ (hypercubicSquares L D q).2.links
  have h1 := Finset.card_biUnion_le_card_mul (S.erase p) f 1 fun q hq ↦
    card_inter_links_hypercubicSquares_le hL (Finset.mem_erase.1 hq).1.symm
  have h2 := Finset.card_erase_lt_of_mem hp
  by_contra! h
  have h3 : (hypercubicSquares L D p).2.links ⊆ (S.erase p).biUnion f := fun e he ↦ by
    obtain ⟨q, hq, hn, hqe⟩ := h e he
    exact Finset.mem_biUnion.2 ⟨q, Finset.mem_erase.2 ⟨hn, hq⟩, Finset.mem_inter.2 ⟨he, hqe⟩⟩
  have h4 := (Finset.card_le_card h3).trans h1
  rw [card_links_hypercubicSquares] at h4
  omega

end Geometry

section Line

variable {E : Type*} [DecidableEq E] (e : E) (w : ℂˣ)

/-- A central translation at a link `e` does not change the line along a path that avoids `e`. -/
theorem linePhase_of_absent {l : List (E × Bool)} (he : e ∉ l.map Prod.fst) :
    linePhase (fun f ↦ if f = e then w else 1) l = 1 := by
  refine List.prod_eq_one fun z hz ↦ ?_
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hz
  have h : t.1 ≠ e := fun h ↦ he (h ▸ List.mem_map_of_mem ht)
  simp [stepPhase, h]

/-- A central translation by `w` at a link `e` multiplies the line along a path that visits `e`
exactly once by `w` or by `w⁻¹`. -/
theorem linePhase_of_present {l : List (E × Bool)} (hl : (l.map Prod.fst).Nodup)
    (he : e ∈ l.map Prod.fst) :
    let z := linePhase (fun f ↦ if f = e then w else 1) l
    z = w ∨ z = w⁻¹ := by
  induction l with
  | nil => simp at he
  | cons t l ih =>
    rw [List.map_cons, List.nodup_cons] at hl
    rw [List.map_cons, List.mem_cons] at he
    dsimp only
    rw [linePhase_cons]
    rcases he with he | he
    · subst e
      rw [linePhase_of_absent _ _ hl.1, mul_one]
      cases h : t.2 <;> simp [stepPhase, h]
    · have h : t.1 ≠ e := fun h ↦ hl.1 (h ▸ he)
      simpa [stepPhase, h] using ih hl.2 he

end Line

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D₀ : G →* Matrix n n ℂ}
  [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] {μ : Measure G} [IsProbabilityMeasure μ]
  {hD : Continuous D₀} {hU : ∀ g, D₀ g ∈ Matrix.unitaryGroup n ℂ}
  {ι' : Type*} [Fintype ι'] {T : ι' → lieAlgebra D₀} {κ : Type*}
  {b : Module.Basis κ ℂ (Space D₀)} {ev : κ → ℝ} {o : κ} {c : ℝ}
  (hb : IsLinkBasis μ hD hU T b ev o c)

variable {L D : ℕ}

include hb


/-- The state `W_i W_r 1`: the traces of the link variables around two oriented squares, applied to
the state without flux. -/
def IsLinkBasis.twoSquares (i r : PlaquetteIndex L D × Bool) :
    ConfigL2 ((Fin D → ZMod L) × Fin D) κ :=
  hb.loopOperator (orientedSteps i.1 i.2)
    (hb.loopOperator (orientedSteps r.1 r.2) (ketL2 fun _ ↦ o))

variable [NeZero L] [μ.IsMulLeftInvariant]

/-- If the group elements `γ_e` act by the scalars `θ_e`, then the translation of the links by `γ`
maps `W ψ` to `θ(W) W (translate of ψ)`, where `θ(W)` is the product of the scalars along the steps
of the oriented square. -/
theorem IsLinkBasis.translation_orientedSteps
    {γ : (Fin D → ZMod L) × Fin D → G} {θ : (Fin D → ZMod L) × Fin D → ℂˣ}
    (hθ : ∀ e, D₀ (γ e) = (θ e : ℂ) • 1) (p : PlaquetteIndex L D) (s : Bool)
    (ψ : ConfigL2 ((Fin D → ZMod L) × Fin D) κ) :
    translationL2 b (Fin D → ZMod L) γ (hb.loopOperator (orientedSteps p s) ψ) =
      (linePhase θ (orientedSteps p s) : ℂ) • hb.loopOperator (orientedSteps p s)
        (translationL2 b (Fin D → ZMod L) γ ψ) := by
  cases s
  · exact hb.translationL2_loopOperator hθ (hypercubicSquares L D p).2 ψ
  · have h := hb.translationL2_loopOperator hθ (hypercubicSquares L D p).2.reverse ψ
    rw [Lattice.Path.steps_reverse] at h
    exact h

private theorem IsLinkBasis.testPhase_twoSquares [DecidableEq ι'] (hc : 0 < c)
    (hT : IsColourBasis T) {g : G} {w : ℂˣ} (hg : D₀ g = (w : ℂ) • 1) {m : ℕ} (hw : w ^ m ≠ 1)
    (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a) (y : ℝ) {i r j u : PlaquetteIndex L D × Bool}
    (hn : resolventForm (fun x ↦ ∑ e, a * ev (x e)) (a * y)
      (hb.twoSquares i r) (hb.twoSquares j u) ≠ 0) :
    ∀ p : PlaquetteIndex L D, ∃ z : ℂˣ, z ^ m ≠ 1 ∧
      testPhase p z i * testPhase p z r = testPhase p z j * testPhase p z u := by
  classical
  have : Fact (1 < L) := ⟨by omega⟩
  let S : Finset (PlaquetteIndex L D) := {i.1, r.1, j.1, u.1}
  have hi : i.1 ∈ S := by simp [S]
  have hr : r.1 ∈ S := by simp [S]
  have hj : j.1 ∈ S := by simp [S]
  have hu : u.1 ∈ S := by simp [S]
  intro p
  by_cases hp : p ∈ S
  · have hS : S.card ≤ 4 := by
      exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
        ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_le_two))))
    obtain ⟨e, he, hq⟩ := exists_private_link hL hS hp
    let θ : (Fin D → ZMod L) × Fin D → ℂˣ := fun f ↦ if f = e then w else 1
    let γ : (Fin D → ZMod L) × Fin D → G := fun f ↦ if f = e then g else 1
    have hθ : ∀ f, D₀ (γ f) = (θ f : ℂ) • 1 := fun f ↦ by
      by_cases h : f = e
      · simpa only [γ, θ, ite_eq_left h] using hg
      · simp [γ, θ, h]
    let z := linePhase θ (orientedSteps p false)
    have hz : z ^ m ≠ 1 := by
      have hz' : z = w ∨ z = w⁻¹ := linePhase_of_present e w (nodup_orientedSteps p false)
        ((mem_map_fst_orientedSteps p false e).2 he)
      rcases hz' with h | h <;> simp [h, inv_pow, hw]
    have hphase : ∀ k : PlaquetteIndex L D × Bool, k.1 ∈ S →
        linePhase θ (orientedSteps k.1 k.2) = testPhase p z k := by
      rintro ⟨q, s⟩ hqs
      by_cases h : q = p
      · subst q
        cases s
        · simp [testPhase, z]
        · simp [testPhase, z, orientedSteps, reverseSteps, linePhase_reverse]
      · have h' : e ∉ (orientedSteps q s).map Prod.fst := fun hn ↦
          hq q hqs h ((mem_map_fst_orientedSteps q s e).1 hn)
        exact (linePhase_of_absent e w h').trans (ite_eq_right h).symm
    let A := fun k : PlaquetteIndex L D × Bool ↦ hb.loopOperator (orientedSteps k.1 k.2)
    let U := translationL2 b (Fin D → ZMod L) γ
    have hA : ∀ k k' : PlaquetteIndex L D × Bool, k.1 ∈ S → k'.1 ∈ S →
        ∀ ψ, U ((A k * A k') ψ) = ((testPhase p z k * testPhase p z k' : ℂˣ) : ℂ) •
          (A k * A k') (U ψ) := by
      intro k k' hk hk' ψ
      change U (A k (A k' ψ)) = _ • A k (A k' (U ψ))
      dsimp only [U, A]
      rw [hb.translation_orientedSteps hθ, hb.translation_orientedSteps hθ, map_smul,
        smul_smul, hphase k hk, hphase k' hk', Units.val_mul]
    exact ⟨z, hz, hb.phase_eq_of_resolventForm_ne_zero hc hT (Fin D → ZMod L) γ ha y
      (hA i r hi hr) (hA j u hj hu) hn⟩
  · refine ⟨w, hw, ?_⟩
    have h : ∀ k : PlaquetteIndex L D × Bool, k.1 ∈ S → testPhase p w k = 1 :=
      fun k hk ↦ ite_eq_right fun e : k.1 = p ↦ hp (e ▸ hk)
    rw [h i hi, h r hr, h j hj, h u hu]

/-- **Selection rule for the electric resolvent of two squares**, for a central element acting by
`w` with `w⁴ ≠ 1`, as in `SU(3)`: if `⟨W_i W_r 1, (H₀ - a y)⁻¹ W_j W_u 1⟩ ≠ 0`, then `(j, u)` is
`(i, r)` or `(r, i)`, or `r` and `u` are the reversals of `i` and `j`. -/
theorem IsLinkBasis.match_twoSquares [DecidableEq ι'] (hc : 0 < c)
    (hT : IsColourBasis T) {g : G} {w : ℂˣ} (hg : D₀ g = (w : ℂ) • 1) (hw : w ^ 4 ≠ 1)
    (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a) (y : ℝ) {i r j u : PlaquetteIndex L D × Bool}
    (hn : resolventForm (fun x ↦ ∑ e, a * ev (x e)) (a * y)
      (hb.twoSquares i r) (hb.twoSquares j u) ≠ 0) :
    (i = j ∧ r = u) ∨ (i = u ∧ r = j) ∨ (r = flipDir i ∧ u = flipDir j) :=
  match_of_testPhase (hb.testPhase_twoSquares hc hT hg hw hL ha y hn)

/-- The selection rule for a central element acting by `w` with `w² ≠ 1`, as in `SU(4)`. Besides the
three cases for `w⁴ ≠ 1`, a nonzero matrix element is possible between `W_i W_i 1` and `W_j W_j 1`,
where `j` is the reversal of `i`. -/
theorem IsLinkBasis.match_twoSquares_sq [DecidableEq ι'] (hc : 0 < c)
    (hT : IsColourBasis T) {g : G} {w : ℂˣ} (hg : D₀ g = (w : ℂ) • 1) (hw : w ^ 2 ≠ 1)
    (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a) (y : ℝ) {i r j u : PlaquetteIndex L D × Bool}
    (hn : resolventForm (fun x ↦ ∑ e, a * ev (x e)) (a * y)
      (hb.twoSquares i r) (hb.twoSquares j u) ≠ 0) :
    (i = j ∧ r = u) ∨ (i = u ∧ r = j) ∨ (r = flipDir i ∧ u = flipDir j) ∨
      (r = i ∧ j = flipDir i ∧ u = j) :=
  match_of_testPhase_sq (hb.testPhase_twoSquares hc hT hg hw hL ha y hn)

/-- **Selection between squares `i` and `j` on different plaquettes**, for a central element acting
by `w` with `w² ≠ 1`: if `⟨W_i W_r 1, (H₀ - a y)⁻¹ W_j W_u 1⟩ ≠ 0`, then `r = j` and `u = i`, or `r`
and `u` are the reversals of `i` and `j`. -/
theorem IsLinkBasis.match_twoSquares_of_ne [DecidableEq ι'] (hc : 0 < c)
    (hT : IsColourBasis T) {g : G} {w : ℂˣ} (hg : D₀ g = (w : ℂ) • 1) (hw : w ^ 2 ≠ 1)
    (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a) (y : ℝ) {i r j u : PlaquetteIndex L D × Bool}
    (hij : i.1 ≠ j.1)
    (hn : resolventForm (fun x ↦ ∑ e, a * ev (x e)) (a * y)
      (hb.twoSquares i r) (hb.twoSquares j u) ≠ 0) :
    (r = j ∧ u = i) ∨ (r = flipDir i ∧ u = flipDir j) := by
  rcases hb.match_twoSquares_sq hc hT hg hw hL ha y hn with h | h | h | h
  · exact absurd (congrArg Prod.fst h.1) hij
  · exact .inl ⟨h.2, h.1.symm⟩
  · exact .inr h
  · exact absurd (congrArg Prod.fst h.2.1.symm) hij

end LGT.YangMills
