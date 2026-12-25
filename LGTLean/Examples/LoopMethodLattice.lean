/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.LoopMethodBound
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# The loop method on several plaquettes: the model

The loop method of Zohar, Cirac and Reznik (arXiv:1503.02312, lines 2367–2379) obtains the
plaquette interaction of a lattice gauge theory from the fourth order of perturbation theory in
the hopping of ancillas, which are confined energetically to special vertices and go around a
plaquette virtually. `LGT.LoopMethodBound` describes one ancilla on one plaquette. This file
treats a finite family `ι` of plaquettes, each with its own ancilla, on a common Hilbert space
`E` of any dimension:
```
H₀ = Σᵢ Δ (1 - p₀ⁱ),    V = Σᵢ εᵢ (Sᵢ + Sᵢ⁻¹),    K = ⋂ᵢ ran p₀ⁱ.
```

## The arrangement of the ancillas

The source does not write the ancillas out. The caption of the figure `loopfig` (lines
2403–2412) speaks of heavy ancillary fermions of two types, constrained energetically to occupy
certain vertices, whose virtual loops around a plaquette produce the plaquette term; the details
are deferred to [AngMom] (Zohar, Cirac and Reznik, Phys. Rev. A 88, 023617 (2013),
arXiv:1303.5040v3, lines 1031–1139). Here every plaquette carries one ancilla that hops only
around its own plaquette, and the ancillas of different plaquettes are independent: the
structure `Lattice` assumes that their projections and hops commute. This holds when the link
operators of a shared link are commuting multiplication operators and the hop of each ancilla is
an even fermion bilinear; the two fermion species of [AngMom] on one plaquette are such a `Lattice`
(`LGT.LoopMethodFermion.FermionPlaquette.toLattice`), and one ancilla on one plaquette is a
`Lattice` with one member (`LGT.LoopMethodLattice.Lattice.single`).

## The odd orders

A word of hops in which the ancilla of some plaquette hops an odd number of times has no component
on `K`, by the parity of that ancilla; so the odd orders vanish ancilla by ancilla. The parities
commute with `H₀`, hence with its reduced resolvent `R`, so this also holds for the words
`P V R V ⋯ R V P` of perturbation theory (`starProjection_word_eq_zero`).

The effective Hamiltonian is computed in `LGTLean.Examples.LoopMethodEffective`, and the bounds on
the spectrum are in `LGTLean.Examples.LoopMethodSpectrum`.

Source: Zohar, Cirac and Reznik, arXiv:1503.02312, lines 2367–2379 and the figure `loopfig`
(lines 2403–2412).

## Main definitions

* `LGT.LoopMethodLattice.Lattice`: one ancilla on each plaquette of a finite family, with
  commuting projections and hops.
* `LGT.LoopMethodLattice.Lattice.penalty`, `LGT.LoopMethodLattice.Lattice.hopping`: `H₀`, `V`.
* `LGT.LoopMethodLattice.Lattice.plaquette`: `Σᵢ εᵢ⁴ (U_□ᵢ + U_□ᵢ†)` on `K`.

## Main results

* `LGT.LoopMethodLattice.Lattice.starProjection_word_eq_zero`: the odd orders vanish.
* `LGT.LoopMethodLattice.Lattice.gap_penalty`: `H₀ ≥ Δ` on `Kᗮ`.

**Scope restriction (independent ancillas):** the ancillas are abstract and independent, one for
each plaquette, rather than the two fermion species of [AngMom], for which the orders of the
effective Hamiltonian on the whole torus, without an error bound, are
`LGT.LoopMethodSeries.loopMethod_torus` (`LGTLean.Examples.LoopMethodFock`). See
`docs/paper-gaps/zcr16_penalty_second_order.tex`.
-/

namespace LGT

namespace LoopMethodLattice

open Module.End LoopMethodBound

open scoped InnerProductSpace

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- `A (B x) = B (A x)` for commuting operators. -/
theorem comm_apply {A B : Module.End ℂ E} (h : Commute A B) (x : E) : A (B x) = B (A x) := by
  rw [← mul_apply_eq_comp, h.eq, mul_apply_eq_comp]

/-- In a complex vector space only `0` is its own negative. -/
theorem eq_zero_of_eq_neg {x : E} (h : x = -x) : x = 0 := by
  have h2 : (2 : ℂ) • x = 0 := by
    rw [two_smul]
    nth_rewrite 2 [h]
    exact add_neg_cancel x
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

/-- A list of odd length contains some element an odd number of times. -/
private theorem exists_odd_count [DecidableEq ι] {l : List ι} (h : Odd l.length) :
    ∃ a, Odd (l.count a) := by
  by_contra hc
  push Not at hc
  have : Even l.length := by
    rw [← List.sum_toFinset_count_eq_length]
    exact Finset.even_sum _ fun a _ ↦ hc a
  exact (Nat.not_even_iff_odd.mpr h) this

/-- **One ancilla on each of several plaquettes.** For every `i : ι`, an ancilla hops around
the plaquette `i` (`LGT.LoopMethodBound.Plaquette`). The ancillas of different plaquettes are
independent: their projections and hops commute. Source: arXiv:1503.02312, lines 2367–2379 and
the figure `loopfig` (lines 2403–2412). -/
structure Lattice (ι E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] where
  /-- The ancilla of the plaquette `i`. -/
  plaq : ι → Plaquette E
  /-- The projections of two ancillas commute. -/
  commute_proj : ∀ i j, i ≠ j → ∀ x y, Commute ((plaq i).proj x) ((plaq j).proj y)
  /-- The hop of one ancilla commutes with the projections of another. -/
  commute_hop_proj : ∀ i j, i ≠ j → ∀ y, Commute (plaq i).hop ((plaq j).proj y)
  /-- The hops of two ancillas commute. -/
  commute_hop_hop : ∀ i j, i ≠ j → Commute (plaq i).hop (plaq j).hop

namespace Lattice

/-- **One ancilla on one plaquette** as a family with one member. -/
def single (L : Plaquette E) : Lattice Unit E where
  plaq _ := L
  commute_proj i j h := absurd (Subsingleton.elim i j) h
  commute_hop_proj i j h := absurd (Subsingleton.elim i j) h
  commute_hop_hop i j h := absurd (Subsingleton.elim i j) h

variable (M : Lattice ι E)

/-! ### The algebra of the hops -/

/-- The hop `S_i + S_i⁻¹` of the ancilla of the plaquette `i`, in both directions. -/
abbrev hops (i : ι) : Module.End ℂ E :=
  (M.plaq i).hops

/-- The plaquette operator `U_□ + U_□† = S_i⁴ + S_i⁻⁴` of the plaquette `i`. -/
abbrev plaquetteOp (i : ι) : Module.End ℂ E :=
  (M.plaq i).plaquetteOp

/-- **The algebras of two ancillas commute.** -/
theorem commute_of_mem {i j : ι} (h : i ≠ j) {X Y : Module.End ℂ E}
    (hX : X ∈ (M.plaq i).algebra) (hY : Y ∈ (M.plaq j).algebra) : Commute X Y := by
  have inv {k : ι} {Z : Module.End ℂ E} (h : Commute (M.plaq k).hop Z) :
      Commute (M.plaq k).hopInv Z :=
    commute_of_inv (M.plaq k).hop_mul_hopInv (M.plaq k).hopInv_mul_hop h
  have key : ∀ Z ∈ (M.plaq j).algebra, Commute Z X := fun Z hZ ↦
    (M.plaq i).commute_of_forall (fun x ↦ ?_) ?_ ?_ hX
  · exact (key Y hY).symm
  · exact ((M.plaq j).commute_of_forall (M.commute_proj i j h x)
      (M.commute_hop_proj j i h.symm x).symm (inv (M.commute_hop_proj j i h.symm x)).symm hZ).symm
  · exact ((M.plaq j).commute_of_forall (M.commute_hop_proj i j h) (M.commute_hop_hop i j h)
      (inv (M.commute_hop_hop j i h.symm)).symm hZ).symm
  · exact ((M.plaq j).commute_of_forall (fun x ↦ inv (M.commute_hop_proj i j h x))
      (inv (M.commute_hop_hop i j h)) (inv (inv (M.commute_hop_hop i j h)).symm).symm hZ).symm

/-- `U_□ᵢ + U_□ᵢ†` commutes with the algebra of every ancilla. -/
theorem commute_plaquetteOp (i : ι) {j : ι} {X : Module.End ℂ E} (hX : X ∈ (M.plaq j).algebra) :
    Commute (M.plaquetteOp i) X := by
  by_cases h : i = j
  · subst h
    exact (M.plaq i).commute_plaquetteOp hX
  · exact M.commute_of_mem h (M.plaq i).plaquetteOp_mem hX

/-- `p₀ʲ Wᵢ u = Wᵢ p₀ʲ u` for `i ≠ j`. -/
theorem proj_hops {i j : ι} (h : i ≠ j) (u : E) :
    (M.plaq j).proj 0 (M.hops i u) = M.hops i ((M.plaq j).proj 0 u) :=
  comm_apply (M.commute_of_mem h.symm ((M.plaq j).proj_mem 0) (M.plaq i).hops_mem) u

/-- `Wᵢ Wⱼ u = Wⱼ Wᵢ u` for `i ≠ j`. -/
theorem hops_hops_comm {i j : ι} (h : i ≠ j) (u : E) :
    M.hops i (M.hops j u) = M.hops j (M.hops i u) :=
  comm_apply (M.commute_of_mem h (M.plaq i).hops_mem (M.plaq j).hops_mem) u

/-- One hop leaves the vertex `0`: `p₀ⁱ Wᵢ u = 0` if `p₀ⁱ u = u`. -/
theorem proj_hops_self_of {i : ι} {u : E} (hu : (M.plaq i).proj 0 u = u) :
    (M.plaq i).proj 0 (M.hops i u) = 0 := by
  have h := congrArg (fun X : Module.End ℂ E ↦ X u) (M.plaq i).proj_hops_one
  simpa only [mul_apply_eq_comp, hu, LinearMap.zero_apply] using h

/-- Two hops return to the vertex `0` in two ways: `p₀ⁱ Wᵢ² u = 2 u` if `p₀ⁱ u = u`. -/
theorem proj_hops_hops_self_of {i : ι} {u : E} (hu : (M.plaq i).proj 0 u = u) :
    (M.plaq i).proj 0 (M.hops i (M.hops i u)) = (2 : ℂ) • u := by
  have h := congrArg (fun X : Module.End ℂ E ↦ X u) (M.plaq i).proj_hops_two_full
  simp only [mul_apply_eq_comp, hu, LinearMap.add_apply] at h
  rwa [two_smul]

/-- The low-energy space `K = ⋂ᵢ ran p₀ⁱ`: every ancilla at its special vertex. -/
def lowSpace : Submodule ℂ E :=
  ⨅ i, (M.plaq i).lowSpace

/-- `u ∈ K` iff every ancilla of `u` is at its special vertex. -/
theorem mem_lowSpace {u : E} : u ∈ M.lowSpace ↔ ∀ i, (M.plaq i).proj 0 u = u := by
  simp only [lowSpace, Submodule.mem_iInf, Plaquette.mem_lowSpace]

/-- An operator commuting with the projections `p₀ⁱ` of the ancillas preserves the low-energy
space. -/
theorem apply_mem_lowSpace_of_commute {D : Module.End ℂ E}
    (hD : ∀ i, Commute D ((M.plaq i).proj 0)) {u : E} (hu : u ∈ M.lowSpace) :
    D u ∈ M.lowSpace :=
  M.mem_lowSpace.mpr fun i ↦ by rw [← comm_apply (hD i), M.mem_lowSpace.mp hu i]

/-- The plaquette operators preserve the low-energy space. -/
theorem plaquetteOp_apply_mem (i : ι) {u : E} (hu : u ∈ M.lowSpace) :
    M.plaquetteOp i u ∈ M.lowSpace :=
  M.apply_mem_lowSpace_of_commute (fun j ↦ M.commute_plaquetteOp i ((M.plaq j).proj_mem 0)) hu

/-- The low-energy space of a Hilbert space is closed, so it has an orthogonal projection. -/
instance [CompleteSpace E] : M.lowSpace.HasOrthogonalProjection := by
  have h : (M.lowSpace : Set E) = ⋂ i, {u | (M.plaq i).proj 0 u = u} := by
    ext u
    simp [mem_lowSpace]
  have : IsClosed (M.lowSpace : Set E) := h ▸ isClosed_iInter fun i ↦
    isClosed_eq ((M.plaq i).isSymmetric_proj 0).continuous continuous_id
  have := this.completeSpace_coe
  infer_instance

/-! ### The parity of each ancilla, and the odd orders -/

/-- The parity `Πₐ` of the ancilla `a` anticommutes with `Wₐ` and commutes with `Wᵢ`,
`i ≠ a`. -/
theorem parity_hops [DecidableEq ι] (a i : ι) (u : E) :
    (M.plaq a).parity (M.hops i u) =
      (if i = a then -1 else 1 : ℂ) • M.hops i ((M.plaq a).parity u) := by
  by_cases h : i = a
  · subst h
    rw [ite_eq_left rfl, neg_one_smul, ← mul_apply_eq_comp, (M.plaq i).parity_mul_hops,
      LinearMap.neg_apply, mul_apply_eq_comp]
  · rw [ite_eq_right h, one_smul,
      comm_apply (M.commute_of_mem (Ne.symm h) (M.plaq a).parity_mem (M.plaq i).hops_mem)]

/-- The word `R W_{l₁} R W_{l₂} ⋯ R W_{lₙ} u` of hops, each followed by the operator `R`: the
identity, or the reduced resolvent of the penalty. -/
def word (R : E →ₗ[ℂ] E) (l : List ι) (u : E) : E :=
  l.foldr (fun i y ↦ R (M.hops i y)) u

/-- The parity of every ancilla is `1` on `K`. -/
theorem parity_apply_of_mem {u : E} (hu : u ∈ M.lowSpace) (a : ι) :
    (M.plaq a).parity u = u := by
  rw [← M.mem_lowSpace.mp hu a, ← mul_apply_eq_comp, (M.plaq a).parity_mul_proj]

section Word

variable {R : E →ₗ[ℂ] E} (hR : ∀ a x, (M.plaq a).parity (R x) = R ((M.plaq a).parity x))
include hR

/-- `Πₐ (R W)_l u = (-1) ^ c (R W)_l Πₐ u`, with `c` the number of hops of the ancilla `a` in the
word `l`, if `R` commutes with the parities. -/
theorem parity_word [DecidableEq ι] (a : ι) (l : List ι) (u : E) :
    (M.plaq a).parity (M.word R l u) =
      ((-1 : ℂ) ^ l.count a) • M.word R l ((M.plaq a).parity u) := by
  induction l with
  | nil => simp [word]
  | cons i l ih =>
    change (M.plaq a).parity (R (M.hops i (M.word R l u))) = _ • R (M.hops i (M.word R l _))
    rw [hR, M.parity_hops, ih]
    by_cases h : i = a <;> simp [h, pow_succ, smul_smul]

variable [M.lowSpace.HasOrthogonalProjection]

omit hR in
/-- `P p₀ⁱ = P`: the projection onto `K` absorbs `p₀ⁱ`. -/
theorem starProjection_proj (i : ι) (u : E) :
    M.lowSpace.starProjection ((M.plaq i).proj 0 u) = M.lowSpace.starProjection u := by
  rw [← sub_eq_zero, ← map_sub, Submodule.starProjection_apply_eq_zero_iff]
  refine (Submodule.mem_orthogonal _ _).mpr fun k hk ↦ ?_
  rw [inner_sub_right, ← (M.plaq i).isSymmetric_proj 0, M.mem_lowSpace.mp hk i, sub_self]

omit hR in
/-- `P u = u` on `K`. -/
theorem starProjection_of_mem {u : E} (hu : u ∈ M.lowSpace) :
    M.lowSpace.starProjection u = u :=
  Submodule.starProjection_eq_self_iff.mpr hu

omit hR in
/-- `P Πₐ = P`. -/
theorem starProjection_parity (a : ι) (y : E) :
    M.lowSpace.starProjection ((M.plaq a).parity y) = M.lowSpace.starProjection y := by
  rw [← M.starProjection_proj a, ← mul_apply_eq_comp, (M.plaq a).proj_mul_parity,
    M.starProjection_proj]

/-- **The odd orders vanish ancilla by ancilla**: a word of hops in which the ancilla of some
plaquette hops an odd number of times has no component on `K`. Source: arXiv:1503.02312,
lines 2373–2379. -/
theorem starProjection_word_eq_zero_of_count [DecidableEq ι] {u : E} (hu : u ∈ M.lowSpace)
    {i a : ι} {l : List ι} (hl : Odd ((i :: l).count a)) :
    M.lowSpace.starProjection (M.hops i (M.word R l u)) = 0 := by
  refine eq_zero_of_eq_neg ?_
  conv_lhs => rw [← M.starProjection_parity a, M.parity_hops, M.parity_word hR,
    M.parity_apply_of_mem hu]
  rw [List.count_cons] at hl
  by_cases h : i = a
  · have he : Even (l.count a) := by simpa [h, Nat.odd_add_one] using hl
    simp [h, he.neg_one_pow]
  · have ho : Odd (l.count a) := by simpa [h] using hl
    simp [h, ho.neg_one_pow]

/-- **The odd orders vanish**: a word with an odd number of hops has no component on `K`, since
some ancilla hops an odd number of times. Source: arXiv:1503.02312, lines 2373–2379 ("the
perturbative series … contains only even orders"). -/
theorem starProjection_word_eq_zero {u : E} (hu : u ∈ M.lowSpace) {l : List ι}
    (hl : Even l.length) (i : ι) : M.lowSpace.starProjection (M.hops i (M.word R l u)) = 0 := by
  classical
  obtain ⟨a, ha⟩ := exists_odd_count (l := i :: l) hl.add_one
  exact M.starProjection_word_eq_zero_of_count hR hu ha

end Word

/-! ### Words of up to four hops -/

section Words

variable [M.lowSpace.HasOrthogonalProjection] {u : E} (hu : u ∈ M.lowSpace)
include hu

/-- Two hops: `P Wₘ Wₙ u = 2 δₘₙ u`. -/
theorem starProjection_hops_hops [DecidableEq ι] (m n : ι) :
    M.lowSpace.starProjection (M.hops m (M.hops n u)) = if n = m then (2 : ℂ) • u else 0 := by
  by_cases h : n = m
  · subst h
    rw [ite_eq_left rfl, ← M.starProjection_proj n,
      M.proj_hops_hops_self_of (M.mem_lowSpace.mp hu n), map_smul, M.starProjection_of_mem hu]
  · rw [ite_eq_right h]
    exact M.starProjection_word_eq_zero_of_count (R := LinearMap.id) (fun _ _ ↦ rfl) hu
      (l := [n]) (a := m) (by simp [h])

/-- Four hops of one ancilla: `P Wᵢ⁴ u = U_□ᵢ u + 6 u`. -/
theorem starProjection_hops_four_self (i : ι) :
    M.lowSpace.starProjection (M.hops i (M.hops i (M.hops i (M.hops i u)))) =
      M.plaquetteOp i u + (6 : ℂ) • u := by
  have h : (M.plaq i).proj 0 (M.hops i (M.hops i (M.hops i (M.hops i u)))) =
      (M.plaq i).proj 0 (M.plaquetteOp i u) + 6 • u := by
    have h' := congrArg (fun X : Module.End ℂ E ↦ X u) (M.plaq i).proj_hops_four_full
    simp only [mul_apply_eq_comp, LinearMap.add_apply, LinearMap.smul_apply] at h'
    rw [M.mem_lowSpace.mp hu i] at h'
    exact h'
  rw [← M.starProjection_proj i, h, map_add, M.starProjection_proj, map_nsmul,
    M.starProjection_of_mem hu, M.starProjection_of_mem (M.plaquetteOp_apply_mem i hu),
    ← Nat.cast_smul_eq_nsmul ℂ]
  norm_num

/-- Two hops of each of two ancillas: `P Wᵢ² Wⱼ² u = 4 u` for `i ≠ j`. -/
theorem starProjection_hops_pair {i j : ι} (h : i ≠ j) :
    M.lowSpace.starProjection (M.hops i (M.hops i (M.hops j (M.hops j u)))) = (4 : ℂ) • u := by
  classical
  rw [← M.starProjection_proj j, M.proj_hops h, M.proj_hops h,
    M.proj_hops_hops_self_of (M.mem_lowSpace.mp hu j), map_smul, map_smul, map_smul,
    M.starProjection_hops_hops hu, ite_eq_left rfl, smul_smul]
  norm_num

/-- **Four hops**: the component on `K` of `W_m W_n W_j W_i u` is `U_□ᵢ u + 6 u` if the four
hops are those of one ancilla, `4 u` if two ancillas hop twice each, and `0` otherwise. -/
theorem starProjection_hops_four [DecidableEq ι] (i j m n : ι) :
    M.lowSpace.starProjection (M.hops m (M.hops n (M.hops j (M.hops i u)))) =
      (if m = i ∧ n = i ∧ j = i then M.plaquetteOp i u - (6 : ℂ) • u else 0) +
        (4 : ℂ) • ((if j = i ∧ n = m then u else 0) + (if m = i ∧ n = j then u else 0) +
          (if m = j ∧ n = i then u else 0)) := by
  have hw : ∀ a, Odd (List.count a [m, n, j, i]) →
      M.lowSpace.starProjection (M.hops m (M.hops n (M.hops j (M.hops i u)))) = 0 :=
    fun a ha ↦ M.starProjection_word_eq_zero_of_count (R := LinearMap.id) (fun _ _ ↦ rfl) hu
      (l := [n, j, i]) ha
  by_cases hji : j = i
  · subst j
    by_cases hnm : n = m
    · subst n
      by_cases hmi : m = i
      · subst m
        rw [M.starProjection_hops_four_self hu]
        simp only [and_self, ite_true]
        module
      · rw [M.starProjection_hops_pair hu hmi]
        simp [hmi]
    · by_cases hmi : m = i
      · subst m
        rw [hw n (by simp [Ne.symm hnm])]
        simp [hnm]
      · rw [hw m (by simp [hnm, Ne.symm hmi])]
        simp [hnm, hmi]
  · by_cases hmi : m = i
    · subst m
      by_cases hnj : n = j
      · subst n
        rw [M.hops_hops_comm hji, M.hops_hops_comm hji,
          M.starProjection_hops_pair hu (Ne.symm hji)]
        simp [hji, Ne.symm hji]
      · rw [hw j (by simp [Ne.symm hji, hnj])]
        simp [hji, Ne.symm hji, hnj]
    · by_cases hmj : m = j
      · subst m
        by_cases hni : n = i
        · subst n
          rw [M.hops_hops_comm (Ne.symm hji), M.starProjection_hops_pair hu hji]
          simp [hji, Ne.symm hji]
        · rw [hw i (by simp [hji, hni])]
          simp [hji, hni]
      · by_cases hni : n = i
        · subst n
          rw [hw j (by simp [hmj, Ne.symm hji])]
          simp [hji, hmi, hmj]
        · rw [hw i (by simp [hmi, hni, hji])]
          simp [hji, hmi, hmj, hni]

end Words

/-! ### The model -/

section Model

variable [Fintype ι]

/-- The penalty `H₀ = Δ Σᵢ (1 - p₀ⁱ)`: every ancilla away from its special vertex costs `Δ`.
Source: arXiv:1503.02312, lines 2367–2372 ("constrained to populate only some special
vertices"). -/
noncomputable def penalty (Δ : ℝ) : Module.End ℂ E :=
  ∑ i, (M.plaq i).penalty Δ

/-- The hopping `V = Σᵢ εᵢ (Sᵢ + Sᵢ⁻¹)` of the ancillas around their plaquettes. Source:
arXiv:1503.02312, lines 2367–2372 (the on-link interactions `eq:gip`). -/
noncomputable def hopping (ε : ι → ℝ) : Module.End ℂ E :=
  ∑ i, (M.plaq i).hopping (ε i)

/-- `Σᵢ εᵢ⁴ (U_□ᵢ + U_□ᵢ†)`, the weighted sum of the plaquette operators on the low-energy
space. Source: arXiv:1503.02312, lines 2367–2379 (the plaquette interactions). -/
noncomputable def plaquette (ε : ι → ℝ) : M.lowSpace →ₗ[ℂ] M.lowSpace :=
  (∑ i, ((ε i : ℂ) ^ 4) • M.plaquetteOp i).restrict fun u hu ↦ by
    simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (M.plaquetteOp_apply_mem i hu)

/-- The weighted plaquette operator, applied. -/
theorem coe_plaquette_apply (ε : ι → ℝ) (φ : M.lowSpace) :
    (M.plaquette ε φ : E) = ∑ i, ((ε i : ℂ) ^ 4) • M.plaquetteOp i φ := by
  simp [plaquette, LinearMap.restrict_apply, LinearMap.coe_sum, Finset.sum_apply]

/-- `H₀ u = Σᵢ Δ (u - p₀ⁱ u)`. -/
theorem penalty_apply (Δ : ℝ) (u : E) :
    M.penalty Δ u = ∑ i, (Δ : ℂ) • (u - (M.plaq i).proj 0 u) := by
  simp [penalty, Plaquette.penalty, LinearMap.coe_sum, Finset.sum_apply]

/-- `V u = Σᵢ εᵢ Wᵢ u`. -/
theorem hopping_apply (ε : ι → ℝ) (u : E) :
    M.hopping ε u = ∑ i, (ε i : ℂ) • M.hops i u := by
  simp [hopping, Plaquette.hopping, LinearMap.coe_sum, Finset.sum_apply]

/-- `H₀ = 0` on `K`. -/
theorem penalty_apply_of_mem (Δ : ℝ) {u : E} (hu : u ∈ M.lowSpace) : M.penalty Δ u = 0 := by
  simp [penalty_apply, M.mem_lowSpace.mp hu]

/-- The penalty is symmetric. -/
theorem isSymmetric_penalty (Δ : ℝ) : (M.penalty Δ).IsSymmetric :=
  LinearMap.isSymmetric_sum _ fun i _ ↦ (M.plaq i).isSymmetric_penalty Δ

/-- The hopping is symmetric. -/
theorem isSymmetric_hopping (ε : ι → ℝ) : (M.hopping ε).IsSymmetric :=
  LinearMap.isSymmetric_sum _ fun i _ ↦ (M.plaq i).isSymmetric_hopping (ε i)

/-- `‖V u‖ ≤ 2 Σᵢ |εᵢ| ‖u‖`. -/
theorem norm_hopping_apply_le (ε : ι → ℝ) (u : E) :
    ‖M.hopping ε u‖ ≤ (2 * ∑ i, |ε i|) * ‖u‖ := by
  rw [hopping, LinearMap.coe_sum, Finset.sum_apply, Finset.mul_sum, Finset.sum_mul]
  exact (norm_sum_le _ _).trans
    (Finset.sum_le_sum fun i _ ↦ (M.plaq i).norm_hopping_apply_le (ε i) u)

/-- The weighted plaquette operator `Σᵢ εᵢ⁴ (U_□ᵢ + U_□ᵢ†)` on `K` is symmetric. -/
theorem isSymmetric_plaquette (ε : ι → ℝ) : (M.plaquette ε).IsSymmetric :=
  (LinearMap.isSymmetric_sum _ fun i _ ↦ ((M.plaq i).isSymmetric_plaquetteOp.smul
    (by rw [map_pow, Complex.conj_ofReal]))).restrict_invariant _

/-! ### The gap -/

omit [Fintype ι] in
/-- The vectors orthogonal to the common fixed vectors of commuting projections `p₀ⁱ`,
`i ∈ F`, satisfy `‖x‖² ≤ Σ_{i ∈ F} ‖x - p₀ⁱ x‖²`: at least one ancilla is excited. -/
theorem norm_sq_le_sum (F : Finset ι) (x : E)
    (hx : ∀ k : E, (∀ i ∈ F, (M.plaq i).proj 0 k = k) → ⟪k, x⟫_ℂ = 0) :
    ‖x‖ ^ 2 ≤ ∑ i ∈ F, ‖x - (M.plaq i).proj 0 x‖ ^ 2 := by
  classical
  induction F using Finset.induction_on generalizing x with
  | empty => simp [inner_self_eq_zero.mp (hx x (by simp))]
  | insert a F ha ih =>
    have hc : ∀ i ∈ F, ∀ y, (M.plaq i).proj 0 ((M.plaq a).proj 0 y) =
        (M.plaq a).proj 0 ((M.plaq i).proj 0 y) := fun i hi ↦
      comm_apply (M.commute_proj i a (by rintro rfl; exact ha hi) 0 0)
    have h1 := ih ((M.plaq a).proj 0 x) fun k hk ↦ by
      rw [← (M.plaq a).isSymmetric_proj 0]
      refine hx _ fun i hi ↦ ?_
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact (M.plaq i).proj_proj_apply 0 k
      · rw [hc i hi, hk i hi]
    have h2 : ∀ i ∈ F, ‖(M.plaq a).proj 0 x - (M.plaq i).proj 0 ((M.plaq a).proj 0 x)‖ ^ 2 ≤
        ‖x - (M.plaq i).proj 0 x‖ ^ 2 := fun i hi ↦ by
      rw [hc i hi, ← map_sub]
      exact pow_le_pow_left₀ (norm_nonneg _) ((M.plaq a).norm_proj_apply_le _) 2
    rw [Finset.sum_insert ha]
    linarith [Finset.sum_le_sum h2, (M.plaq a).norm_sq_eq_proj x]

/-- **The gap of the penalty**: `H₀ ≥ Δ` on `Kᗮ`, since every vector of `Kᗮ` has at least one
ancilla away from its special vertex. -/
theorem gap_penalty {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    ∀ u ∈ M.lowSpaceᗮ, Δ * ‖u‖ ^ 2 ≤ RCLike.re ⟪u, M.penalty Δ u⟫_ℂ := by
  intro u hu
  have h := M.norm_sq_le_sum Finset.univ u fun k hk ↦
    Submodule.inner_right_of_mem_orthogonal (M.mem_lowSpace.mpr fun i ↦ hk i
      (Finset.mem_univ i)) hu
  have h1 : ∀ i, ⟪u, u - (M.plaq i).proj 0 u⟫_ℂ = ((‖u - (M.plaq i).proj 0 u‖ ^ 2 : ℝ) : ℂ) :=
    fun i ↦ by
      have h0 : ⟪(M.plaq i).proj 0 u, u - (M.plaq i).proj 0 u⟫_ℂ = 0 := by
        rw [(M.plaq i).isSymmetric_proj 0, map_sub, (M.plaq i).proj_proj_apply, sub_self,
          inner_zero_right]
      nth_rewrite 1 [← sub_add_cancel u ((M.plaq i).proj 0 u)]
      rw [inner_add_left, h0, add_zero, inner_self_eq_norm_sq_to_K]
      norm_cast
  rw [penalty_apply, inner_sum, map_sum]
  simp only [inner_smul_right, RCLike.re_to_complex, Complex.re_ofReal_mul, h1, Complex.ofReal_re,
    ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left h hΔ

end Model

end Lattice

end LoopMethodLattice

end LGT
