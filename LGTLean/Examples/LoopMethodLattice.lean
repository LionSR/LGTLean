/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.LoopMethodBound

/-!
# The loop method on several plaquettes

The loop method of Zohar, Cirac and Reznik (arXiv:1503.02312, lines 2367–2379) obtains the
plaquette interaction of a lattice gauge theory from the fourth order of perturbation theory in
the hopping of ancillas, which are confined energetically to special vertices and go around a
plaquette virtually. `LGT.LoopMethodBound` treats one ancilla on one plaquette. This file treats
a finite family `ι` of plaquettes, each with its own ancilla, on a common Hilbert space `E`:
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
(`LGT.LoopMethodFermion.FermionPlaquette.toLattice`).

## The effective Hamiltonian

With `s = Σᵢ εᵢ²` and `q = Σᵢ εᵢ⁴`, every term of the fourth-order Schrieffer–Wolff
Hamiltonian `Feshbach.fourthOrder` is computed exactly on `K`, from the parity of each ancilla
(a word of hops with an odd number of hops of some ancilla has no component on `K`) and the
reduced resolvent of `H₀`:
```
P V R V P = (2 s / Δ) P,        P V R² V P = (2 s / Δ²) P,
P V R V R V R V P = Δ⁻³ (Σᵢ εᵢ⁴ (U_□ᵢ + U_□ᵢ†) + 4 s² - 2 q) P.
```
The last term contains the disconnected products `4 Δ⁻³ Σ_{i ≠ j} εᵢ² εⱼ²`, and these cancel
exactly against `½ (P V R² V P · P V R V P + P V R V P · P V R² V P) = (4 s² / Δ³) P`. The
effective Hamiltonian is the sum of the effective Hamiltonians of the single plaquettes
(`fourthOrderOn_eq`):
```
H_eff = -2 s / Δ + 2 q / Δ³ - Δ⁻³ Σᵢ εᵢ⁴ (U_□ᵢ + U_□ᵢ†).
```
So the cross terms between plaquettes cancel, and each plaquette receives the coefficient
`-εᵢ⁴ / Δ³` of `LGT.LoopMethodBound`. The source prints no coefficient.

Source: Zohar, Cirac and Reznik, arXiv:1503.02312, lines 2367–2379 and the figure `loopfig`
(lines 2403–2412); the fourth-order Schrieffer–Wolff effective Hamiltonian, Bravyi, DiVincenzo
and Loss, Ann. Phys. 326 (2011) 2793, arXiv:1105.0675.

## Main definitions

* `LGT.LoopMethodLattice.Lattice`: one ancilla on each plaquette of a finite family, with
  commuting projections and hops.
* `LGT.LoopMethodLattice.Lattice.penalty`, `LGT.LoopMethodLattice.Lattice.hopping`: `H₀`, `V`.
* `LGT.LoopMethodLattice.Lattice.plaquette`: `Σᵢ εᵢ⁴ (U_□ᵢ + U_□ᵢ†)` on `K`.

## Main results

* `LGT.LoopMethodLattice.Lattice.fourthOrderOn_eq`: the fourth-order effective Hamiltonian on
  `K`, with the cross terms cancelled.
* `LGT.LoopMethodLattice.Lattice.abs_sub_secondOrder_le`: an eigenvalue `e` of `H₀ + V` with
  `2 |e| ≤ Δ` lies within `64 v³ / Δ²` of `-2 s / Δ`, where `v = Σᵢ |εᵢ|`.
* `LGT.LoopMethodLattice.Lattice.exists_hasEigenvalue_plaquette`: for `8 v ≤ Δ`, such an
  eigenvalue lies within `1024 v⁵ / Δ⁴` of `-2 s / Δ + 2 q / Δ³ - ν / Δ³` for an eigenvalue
  `ν` of the weighted plaquette operator, by `Feshbach.exists_hasEigenvalue_fourthOrderOn` with
  `‖V‖ ≤ 2 v`.

The effective Hamiltonian for the fermions of the source on the whole torus is
`LGT.LoopMethodSeries.loopMethod_torus` (`LGTLean.Examples.LoopMethodFock`); the source states no
error bound. In this file the ancillas are abstract and independent, one for each plaquette, rather
than the two fermion species of [AngMom]; the bounds are global, so the condition `8 Σᵢ |εᵢ| ≤ Δ`
and the error `1024 (Σᵢ |εᵢ|)⁵ / Δ⁴` grow with the number of plaquettes and are not uniform in the
size of the lattice. This file proves the direction from eigenvalues of `H₀ + V` to eigenvalues of
`H_eff`; both directions, with multiplicities and the error `O(v⁶/Δ⁵)`, are in
`LGT.LoopMethodConverse`. See `docs/paper-gaps/zcr16_penalty_second_order.tex`.
-/

namespace LGT

namespace LoopMethodLattice

open Feshbach ParityOrders Module.End LoopMethodBound

open scoped InnerProductSpace

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- `a'` commutes with `b` if its inverse `a` does. -/
private theorem commute_of_inv {a a' b : Module.End ℂ E} (h1 : a * a' = 1) (h2 : a' * a = 1)
    (h : Commute a b) : Commute a' b := by
  unfold Commute SemiconjBy
  calc a' * b = a' * b * (a * a') := by rw [h1, mul_one]
    _ = a' * (b * a) * a' := by simp only [mul_assoc]
    _ = a' * (a * b) * a' := by rw [h.eq]
    _ = b * a' := by rw [← mul_assoc a' a b, h2, one_mul]

private theorem eq_zero_of_eq_neg {x : E} (h : x = -x) : x = 0 := by
  have h2 : (2 : ℂ) • x = 0 := by
    rw [two_smul]
    nth_rewrite 2 [h]
    exact add_neg_cancel x
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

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

variable (M : Lattice ι E)

/-! ### The algebra of the hops -/

/-- The hop `S_i + S_i⁻¹` of the ancilla of the plaquette `i`, in both directions. -/
def hops (i : ι) : Module.End ℂ E :=
  (M.plaq i).hop + (M.plaq i).hopInv

/-- The plaquette operator `U_□ + U_□† = S_i⁴ + S_i⁻⁴` of the plaquette `i`. -/
def plaquetteOp (i : ι) : Module.End ℂ E :=
  (M.plaq i).hop ^ 4 + (M.plaq i).hopInv ^ 4

/-- The inverse hop of one ancilla commutes with the projections of another. -/
theorem commute_hopInv_proj {i j : ι} (h : i ≠ j) (y : ZMod 4) :
    Commute (M.plaq i).hopInv ((M.plaq j).proj y) :=
  commute_of_inv (M.plaq i).hop_mul_hopInv (M.plaq i).hopInv_mul_hop (M.commute_hop_proj i j h y)

/-- `Wᵢ = Sᵢ + Sᵢ⁻¹` commutes with the projections of another ancilla. -/
theorem commute_hops_proj {i j : ι} (h : i ≠ j) (y : ZMod 4) :
    Commute (M.hops i) ((M.plaq j).proj y) :=
  (M.commute_hop_proj i j h y).add_left (M.commute_hopInv_proj h y)

/-- The inverse hop of one ancilla commutes with the hop of another. -/
theorem commute_hopInv_hop {i j : ι} (h : i ≠ j) : Commute (M.plaq i).hopInv (M.plaq j).hop :=
  commute_of_inv (M.plaq i).hop_mul_hopInv (M.plaq i).hopInv_mul_hop (M.commute_hop_hop i j h)

/-- The inverse hops of two ancillas commute. -/
theorem commute_hopInv_hopInv {i j : ι} (h : i ≠ j) :
    Commute (M.plaq i).hopInv (M.plaq j).hopInv :=
  commute_of_inv (M.plaq i).hop_mul_hopInv (M.plaq i).hopInv_mul_hop
    (M.commute_hopInv_hop (Ne.symm h)).symm

/-- The hops `Wᵢ` and `Wⱼ` of two ancillas commute. -/
theorem commute_hops_hops {i j : ι} (h : i ≠ j) : Commute (M.hops i) (M.hops j) :=
  ((M.commute_hop_hop i j h).add_right (M.commute_hopInv_hop (Ne.symm h)).symm).add_left
    ((M.commute_hopInv_hop h).add_right (M.commute_hopInv_hopInv h))

/-- `U_□ᵢ + U_□ᵢ†` commutes with every `p₀ʲ`: four hops return the ancilla `i` to its vertex. -/
theorem commute_plaquetteOp_proj (i j : ι) :
    Commute (M.plaquetteOp i) ((M.plaq j).proj 0) := by
  by_cases h : i = j
  · subst h
    exact (M.plaq i).plaquetteOp_mul_proj
  · exact ((M.commute_hop_proj i j h 0).pow_left 4).add_left
      ((M.commute_hopInv_proj h 0).pow_left 4)

/-- `p₀ʲ Wᵢ u = Wᵢ p₀ʲ u` for `i ≠ j`. -/
theorem proj_hops {i j : ι} (h : i ≠ j) (u : E) :
    (M.plaq j).proj 0 (M.hops i u) = M.hops i ((M.plaq j).proj 0 u) := by
  rw [← Module.End.mul_apply, ← (M.commute_hops_proj h 0).eq, Module.End.mul_apply]

/-- `Wᵢ Wⱼ u = Wⱼ Wᵢ u` for `i ≠ j`. -/
theorem hops_hops_comm {i j : ι} (h : i ≠ j) (u : E) :
    M.hops i (M.hops j u) = M.hops j (M.hops i u) := by
  rw [← Module.End.mul_apply, (M.commute_hops_hops h).eq, Module.End.mul_apply]

/-- One hop leaves the vertex `0`: `p₀ⁱ Wᵢ u = 0` if `p₀ⁱ u = u`. -/
theorem proj_hops_self_of {i : ι} {u : E} (hu : (M.plaq i).proj 0 u = u) :
    (M.plaq i).proj 0 (M.hops i u) = 0 := by
  have h := congrArg (fun X : Module.End ℂ E ↦ X u) (M.plaq i).proj_hops_one
  simpa only [hops, Module.End.mul_apply, hu, LinearMap.zero_apply] using h

/-- Two hops return to the vertex `0` in two ways: `p₀ⁱ Wᵢ² u = 2 u` if `p₀ⁱ u = u`. -/
theorem proj_hops_hops_self_of {i : ι} {u : E} (hu : (M.plaq i).proj 0 u = u) :
    (M.plaq i).proj 0 (M.hops i (M.hops i u)) = (2 : ℂ) • u := by
  have h := congrArg (fun X : Module.End ℂ E ↦ X u) (M.plaq i).proj_hops_two_full
  simp only [Module.End.mul_apply, hu, LinearMap.add_apply] at h
  rw [two_smul]
  exact h

/-- The low-energy space `K = ⋂ᵢ ran p₀ⁱ`: every ancilla at its special vertex. -/
def lowSpace : Submodule ℂ E :=
  ⨅ i, (M.plaq i).lowSpace

/-- `u ∈ K` iff every ancilla of `u` is at its special vertex. -/
theorem mem_lowSpace {u : E} : u ∈ M.lowSpace ↔ ∀ i, (M.plaq i).proj 0 u = u := by
  simp only [lowSpace, Submodule.mem_iInf, Plaquette.mem_lowSpace]

/-- The plaquette operators preserve the low-energy space. -/
theorem plaquetteOp_apply_mem (i : ι) {u : E} (hu : u ∈ M.lowSpace) :
    M.plaquetteOp i u ∈ M.lowSpace := by
  rw [mem_lowSpace] at hu ⊢
  intro j
  rw [← Module.End.mul_apply, ← (M.commute_plaquetteOp_proj i j).eq, Module.End.mul_apply, hu]

/-! ### The parity of each ancilla -/

theorem commute_parity_hops {a i : ι} (h : i ≠ a) :
    Commute (M.plaq a).parity (M.hops i) := by
  have c := fun y ↦ (M.commute_hops_proj h y).symm
  unfold Plaquette.parity
  exact (((c 0).sub_left (c 1)).add_left (c 2)).sub_left (c 3)

/-- The parity `Πₐ` of the ancilla `a` anticommutes with `Wₐ` and commutes with `Wᵢ`,
`i ≠ a`. -/
theorem parity_hops [DecidableEq ι] (a i : ι) (u : E) :
    (M.plaq a).parity (M.hops i u) =
      (if i = a then -1 else 1 : ℂ) • M.hops i ((M.plaq a).parity u) := by
  by_cases h : i = a
  · subst h
    have hW : (M.plaq i).parity * M.hops i = -(M.hops i * (M.plaq i).parity) := by
      rw [hops, mul_add, add_mul, (M.plaq i).parity_mul_hop, (M.plaq i).parity_mul_hopInv,
        neg_add]
    rw [ite_eq_left rfl, neg_one_smul, ← Module.End.mul_apply, hW, LinearMap.neg_apply,
      Module.End.mul_apply]
  · rw [ite_eq_right h, one_smul, ← Module.End.mul_apply, (M.commute_parity_hops h).eq,
      Module.End.mul_apply]

/-- The word `W_{l₁} ⋯ W_{lₙ} u` of hops. -/
def word (l : List ι) (u : E) : E :=
  l.foldr (fun i y ↦ M.hops i y) u

/-- `Πₐ W_l u = (-1) ^ c W_l Πₐ u`, with `c` the number of hops of the ancilla `a` in the
word `l`. -/
theorem parity_word [DecidableEq ι] (a : ι) (l : List ι) (u : E) :
    (M.plaq a).parity (M.word l u) =
      ((-1 : ℂ) ^ l.count a) • M.word l ((M.plaq a).parity u) := by
  induction l with
  | nil => simp [word]
  | cons i l ih =>
    change (M.plaq a).parity (M.hops i (M.word l u)) = _ • M.hops i (M.word l _)
    rw [parity_hops, ih, map_smul, smul_smul, List.count_cons]
    by_cases h : i = a <;> simp [h, pow_succ]

/-- The parity of every ancilla is `1` on `K`. -/
theorem parity_apply_of_mem {u : E} (hu : u ∈ M.lowSpace) (a : ι) :
    (M.plaq a).parity u = u := by
  have h := M.mem_lowSpace.mp hu a
  rw [← h, ← Module.End.mul_apply, (M.plaq a).parity_mul_proj]

/-! ### The projection onto the low-energy space -/

section Projection

variable [FiniteDimensional ℂ E]

/-- `P p₀ⁱ = P`: the projection onto `K` absorbs `p₀ⁱ`. -/
theorem starProjection_proj (i : ι) (u : E) :
    M.lowSpace.starProjection ((M.plaq i).proj 0 u) = M.lowSpace.starProjection u := by
  rw [← sub_eq_zero, ← map_sub, Submodule.starProjection_apply_eq_zero_iff]
  refine (Submodule.mem_orthogonal _ _).mpr fun k hk ↦ ?_
  rw [inner_sub_right, ← (M.plaq i).isSymmetric_proj 0, M.mem_lowSpace.mp hk i, sub_self]

/-- `P u = u` on `K`. -/
theorem starProjection_of_mem {u : E} (hu : u ∈ M.lowSpace) :
    M.lowSpace.starProjection u = u :=
  Submodule.starProjection_eq_self_iff.mpr hu

/-- `P Πₐ = P`. -/
theorem starProjection_parity (a : ι) (y : E) :
    M.lowSpace.starProjection ((M.plaq a).parity y) = M.lowSpace.starProjection y := by
  rw [← M.starProjection_proj a, ← Module.End.mul_apply, (M.plaq a).proj_mul_parity,
    M.starProjection_proj]

/-- **The odd orders vanish ancilla by ancilla**: a word of hops in which the ancilla of some
plaquette hops an odd number of times has no component on `K`. Source: arXiv:1503.02312,
lines 2373–2379. -/
theorem starProjection_word_eq_zero [DecidableEq ι] {u : E} (hu : u ∈ M.lowSpace)
    {l : List ι} {a : ι} (hl : Odd (l.count a)) :
    M.lowSpace.starProjection (M.word l u) = 0 := by
  refine eq_zero_of_eq_neg ?_
  conv_lhs => rw [← M.starProjection_parity a, M.parity_word, M.parity_apply_of_mem hu,
    map_smul, hl.neg_one_pow, neg_one_smul]

/-! ### Words of up to four hops -/

section Words

variable {u : E} (hu : u ∈ M.lowSpace)
include hu

/-- One hop: `P Wᵢ u = 0`. -/
theorem starProjection_hops (i : ι) : M.lowSpace.starProjection (M.hops i u) = 0 := by
  classical
  exact M.starProjection_word_eq_zero hu (l := [i]) (a := i) (by simp)

/-- Two hops: `P Wₘ Wₙ u = 2 δₘₙ u`. -/
theorem starProjection_hops_hops [DecidableEq ι] (m n : ι) :
    M.lowSpace.starProjection (M.hops m (M.hops n u)) = if n = m then (2 : ℂ) • u else 0 := by
  by_cases h : n = m
  · subst h
    rw [ite_eq_left rfl, ← M.starProjection_proj n,
      M.proj_hops_hops_self_of (M.mem_lowSpace.mp hu n), map_smul, M.starProjection_of_mem hu]
  · rw [ite_eq_right h]
    exact M.starProjection_word_eq_zero hu (l := [m, n]) (a := m) (by simp [h])

/-- Three hops: `P Wₖ Wⱼ Wᵢ u = 0`. -/
theorem starProjection_hops_three (i j k : ι) :
    M.lowSpace.starProjection (M.hops k (M.hops j (M.hops i u))) = 0 := by
  classical
  have hw : ∀ a, Odd (List.count a [k, j, i]) →
      M.lowSpace.starProjection (M.hops k (M.hops j (M.hops i u))) = 0 :=
    fun a ha ↦ M.starProjection_word_eq_zero hu ha
  by_cases hji : j = i
  · subst j
    by_cases hki : k = i
    · subst k
      exact hw i (by simp [Nat.odd_iff])
    · exact hw k (by simp [Ne.symm hki])
  · by_cases hki : k = i
    · subst k
      exact hw j (by simp [Ne.symm hji])
    · exact hw i (by simp [hji, hki])

/-- Four hops of one ancilla: `P Wᵢ⁴ u = U_□ᵢ u + 6 u`. -/
theorem starProjection_hops_four_self (i : ι) :
    M.lowSpace.starProjection (M.hops i (M.hops i (M.hops i (M.hops i u)))) =
      M.plaquetteOp i u + (6 : ℂ) • u := by
  have h : (M.plaq i).proj 0 (M.hops i (M.hops i (M.hops i (M.hops i u)))) =
      (M.plaq i).proj 0 (M.plaquetteOp i u) + 6 • u := by
    have h' := congrArg (fun X : Module.End ℂ E ↦ X u) (M.plaq i).proj_hops_four_full
    simp only [Module.End.mul_apply, LinearMap.add_apply, LinearMap.smul_apply] at h'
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
    fun a ha ↦ M.starProjection_word_eq_zero hu ha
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

end Projection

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
  simp [hopping, Plaquette.hopping, hops, LinearMap.coe_sum, Finset.sum_apply]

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

/-! ### The gap -/

section Gap

variable [FiniteDimensional ℂ E]

omit [Fintype ι] in
/-- `‖p₀ᵃ z‖ ≤ ‖z‖`. -/
theorem norm_proj_apply_le (a : ι) (z : E) : ‖(M.plaq a).proj 0 z‖ ≤ ‖z‖ := by
  rw [← (M.plaq a).starProjection_lowSpace]
  exact Submodule.norm_starProjection_apply_le _ z

omit [Fintype ι] in
/-- Pythagoras for `p₀ᵃ`: `‖z‖² = ‖p₀ᵃ z‖² + ‖z - p₀ᵃ z‖²`. -/
theorem norm_sq_eq_proj (a : ι) (z : E) :
    ‖z‖ ^ 2 = ‖(M.plaq a).proj 0 z‖ ^ 2 + ‖z - (M.plaq a).proj 0 z‖ ^ 2 := by
  rw [← (M.plaq a).starProjection_lowSpace, ← Submodule.starProjection_orthogonal_val]
  exact Submodule.norm_sq_eq_add_norm_sq_starProjection z _

omit [Fintype ι] [FiniteDimensional ℂ E] in
/-- `Re ⟪u, (1 - p₀ᵃ) u⟫ = ‖(1 - p₀ᵃ) u‖²`. -/
theorem re_inner_sub_proj (a : ι) (u : E) :
    RCLike.re ⟪u, u - (M.plaq a).proj 0 u⟫_ℂ = ‖u - (M.plaq a).proj 0 u‖ ^ 2 := by
  have hw : (M.plaq a).proj 0 (u - (M.plaq a).proj 0 u) = 0 := by
    rw [map_sub, (M.plaq a).proj_proj_apply, sub_self]
  have h0 : ⟪(M.plaq a).proj 0 u, u - (M.plaq a).proj 0 u⟫_ℂ = 0 := by
    rw [(M.plaq a).isSymmetric_proj 0, hw, inner_zero_right]
  have h : ⟪u, u - (M.plaq a).proj 0 u⟫_ℂ =
      ⟪u - (M.plaq a).proj 0 u, u - (M.plaq a).proj 0 u⟫_ℂ +
        ⟪(M.plaq a).proj 0 u, u - (M.plaq a).proj 0 u⟫_ℂ := by
    rw [← inner_add_left, sub_add_cancel]
  rw [h, h0, add_zero]
  exact inner_self_eq_norm_sq _

omit [Fintype ι] in
/-- The vectors orthogonal to the common fixed vectors of commuting projections `p₀ⁱ`,
`i ∈ F`, satisfy `‖x‖² ≤ Σ_{i ∈ F} ‖x - p₀ⁱ x‖²`: at least one ancilla is excited. -/
theorem norm_sq_le_sum (F : Finset ι) (x : E)
    (hx : ∀ k : E, (∀ i ∈ F, (M.plaq i).proj 0 k = k) → ⟪k, x⟫_ℂ = 0) :
    ‖x‖ ^ 2 ≤ ∑ i ∈ F, ‖x - (M.plaq i).proj 0 x‖ ^ 2 := by
  classical
  induction F using Finset.induction_on generalizing x with
  | empty =>
    have h := hx x (by simp)
    rw [inner_self_eq_zero] at h
    simp [h]
  | insert a F ha ih =>
    rw [Finset.sum_insert ha]
    have hy : ∀ k : E, (∀ i ∈ F, (M.plaq i).proj 0 k = k) →
        ⟪k, (M.plaq a).proj 0 x⟫_ℂ = 0 := by
      intro k hk
      rw [← (M.plaq a).isSymmetric_proj 0]
      refine hx _ fun i hi ↦ ?_
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact (M.plaq i).proj_proj_apply 0 k
      · have hne : i ≠ a := fun h ↦ ha (h ▸ hi)
        rw [← Module.End.mul_apply, (M.commute_proj i a hne 0 0).eq, Module.End.mul_apply,
          hk i hi]
    have h1 := ih _ hy
    have h2 : ∀ i ∈ F, ‖(M.plaq a).proj 0 x - (M.plaq i).proj 0 ((M.plaq a).proj 0 x)‖ ^ 2 ≤
        ‖x - (M.plaq i).proj 0 x‖ ^ 2 := by
      intro i hi
      have hne : i ≠ a := fun h ↦ ha (h ▸ hi)
      rw [← Module.End.mul_apply ((M.plaq i).proj 0), (M.commute_proj i a hne 0 0).eq,
        Module.End.mul_apply, ← map_sub]
      exact pow_le_pow_left₀ (norm_nonneg _) (M.norm_proj_apply_le a _) 2
    have h3 := M.norm_sq_eq_proj a x
    linarith [Finset.sum_le_sum h2]

/-- **The gap of the penalty**: `H₀ ≥ Δ` on `Kᗮ`, since every vector of `Kᗮ` has at least one
ancilla away from its special vertex. -/
theorem gap_penalty {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    ∀ u ∈ M.lowSpaceᗮ, Δ * ‖u‖ ^ 2 ≤ RCLike.re ⟪u, M.penalty Δ u⟫_ℂ := by
  intro u hu
  have h := M.norm_sq_le_sum Finset.univ u fun k hk ↦
    Submodule.inner_right_of_mem_orthogonal (M.mem_lowSpace.mpr fun i ↦ hk i
      (Finset.mem_univ i)) hu
  rw [penalty_apply, inner_sum, map_sum]
  simp only [inner_smul_right, RCLike.re_to_complex, Complex.re_ofReal_mul]
  simp only [← RCLike.re_to_complex, re_inner_sub_proj, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left h hΔ

end Gap

/-! ### The penalty on few excitations -/

section Excitations

variable {u : E} (hu : u ∈ M.lowSpace)
include hu

/-- One hop excites one ancilla: `H₀ Wᵢ u = Δ Wᵢ u`. -/
theorem penalty_hops (Δ : ℝ) (i : ι) : M.penalty Δ (M.hops i u) = (Δ : ℂ) • M.hops i u := by
  classical
  have hk : ∀ k, M.hops i u - (M.plaq k).proj 0 (M.hops i u) =
      if k = i then M.hops i u else 0 := by
    intro k
    by_cases h : k = i
    · subst h
      rw [ite_eq_left rfl, M.proj_hops_self_of (M.mem_lowSpace.mp hu k), sub_zero]
    · rw [ite_eq_right h, M.proj_hops (Ne.symm h), M.mem_lowSpace.mp hu k, sub_self]
  rw [penalty_apply]
  simp only [hk, smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Two hops: `H₀ Wⱼ Wᵢ u = 2 Δ Wⱼ Wᵢ u` for `j ≠ i` (two ancillas excited), and
`H₀ Wᵢ² u = Δ (Wᵢ² u - 2 u)`. -/
theorem penalty_hops_hops [DecidableEq ι] (Δ : ℝ) (i j : ι) :
    M.penalty Δ (M.hops j (M.hops i u)) = (Δ : ℂ) • ((2 : ℂ) • M.hops j (M.hops i u) -
      if j = i then M.hops i (M.hops i u) + (2 : ℂ) • u else 0) := by
  have hp := M.mem_lowSpace.mp hu
  by_cases hji : j = i
  · subst j
    have hk : ∀ k, M.hops i (M.hops i u) - (M.plaq k).proj 0 (M.hops i (M.hops i u)) =
        if k = i then M.hops i (M.hops i u) - (2 : ℂ) • u else 0 := by
      intro k
      by_cases h : k = i
      · subst h
        rw [ite_eq_left rfl, M.proj_hops_hops_self_of (hp k)]
      · rw [ite_eq_right h, M.proj_hops (Ne.symm h), M.proj_hops (Ne.symm h), hp k, sub_self]
    rw [penalty_apply]
    simp only [hk, smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    module
  · have hk : ∀ k, M.hops j (M.hops i u) - (M.plaq k).proj 0 (M.hops j (M.hops i u)) =
        (if k = i then M.hops j (M.hops i u) else 0) +
          (if k = j then M.hops j (M.hops i u) else 0) := by
      intro k
      by_cases hki : k = i
      · subst k
        rw [ite_eq_left rfl, ite_eq_right (Ne.symm hji), M.proj_hops hji,
          M.proj_hops_self_of (hp i), map_zero, sub_zero, add_zero]
      · by_cases hkj : k = j
        · subst k
          have hi : (M.plaq j).proj 0 (M.hops i u) = M.hops i u := by
            rw [M.proj_hops (Ne.symm hji), hp j]
          rw [ite_eq_right hki, ite_eq_left rfl, M.proj_hops_self_of hi, sub_zero, zero_add]
        · rw [ite_eq_right hki, ite_eq_right hkj, M.proj_hops (Ne.symm hkj),
            M.proj_hops (Ne.symm hki), hp k, sub_self, add_zero]
    rw [penalty_apply]
    simp only [hk, smul_add, smul_ite, smul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, hji, ite_false]
    module

omit hu in
/-- `V² u = Σᵢ Σⱼ εᵢ εⱼ Wⱼ Wᵢ u`. -/
theorem hopping_hopping_apply (ε : ι → ℝ) (u : E) :
    M.hopping ε (M.hopping ε u) = ∑ i, ∑ j, ((ε i : ℂ) * ε j) • M.hops j (M.hops i u) := by
  simp only [hopping_apply, map_sum, map_smul, Finset.smul_sum, smul_smul]

end Excitations

/-! ### The orders up to four -/

section Orders

variable [FiniteDimensional ℂ E] {u : E} (hu : u ∈ M.lowSpace)
include hu

/-- The first order vanishes: `P V u = 0`. -/
theorem starProjection_hopping (ε : ι → ℝ) :
    M.lowSpace.starProjection (M.hopping ε u) = 0 := by
  simp [hopping_apply, M.starProjection_hops hu]

/-- The second order: `P V² u = 2 (Σᵢ εᵢ²) u`. -/
theorem starProjection_hopping_hopping (ε : ι → ℝ) :
    M.lowSpace.starProjection (M.hopping ε (M.hopping ε u)) =
      (2 * ∑ i, (ε i : ℂ) ^ 2) • u := by
  classical
  simp only [hopping_hopping_apply, map_sum, map_smul, M.starProjection_hops_hops hu, smul_ite,
    smul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, smul_smul, Finset.mul_sum,
    Finset.sum_smul]
  exact Finset.sum_congr rfl fun i _ ↦ by congr 1; ring

/-- The third order vanishes: `P V³ u = 0`. -/
theorem starProjection_hopping_three (ε : ι → ℝ) :
    M.lowSpace.starProjection (M.hopping ε (M.hopping ε (M.hopping ε u))) = 0 := by
  simp [hopping_apply, map_sum, M.starProjection_hops_three hu]

/-- **Four hops through two given hops**: `P V² Wⱼ Wᵢ u`. -/
theorem starProjection_hopping_hopping_hops_hops [DecidableEq ι] (ε : ι → ℝ) (i j : ι) :
    M.lowSpace.starProjection (M.hopping ε (M.hopping ε (M.hops j (M.hops i u)))) =
      (if j = i then (ε i : ℂ) ^ 2 • M.plaquetteOp i u +
        (4 * ∑ k, (ε k : ℂ) ^ 2 - 6 * (ε i : ℂ) ^ 2) • u else 0) +
          (8 * (ε i : ℂ) * ε j) • u := by
  rw [hopping_hopping_apply]
  simp only [map_sum, map_smul, M.starProjection_hops_four hu]
  by_cases hji : j = i
  · subst j
    simp only [ite_and, smul_add, smul_ite, smul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have hs : ∑ k, ((ε k : ℂ) * ε k) • (4 : ℂ) • u = (4 * ∑ k, (ε k : ℂ) ^ 2) • u := by
      rw [Finset.mul_sum, Finset.sum_smul]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [smul_smul]; congr 1; ring
    rw [hs]
    module
  · simp [hji, ite_and, smul_add, smul_ite, Finset.sum_add_distrib, Finset.sum_ite_eq']
    module

/-- **The fourth power**: `P V⁴ u = Σᵢ εᵢ⁴ U_□ᵢ u + (12 s² - 6 q) u`, `s = Σᵢ εᵢ²`,
`q = Σᵢ εᵢ⁴`. -/
theorem starProjection_hopping_four (ε : ι → ℝ) :
    M.lowSpace.starProjection
        (M.hopping ε (M.hopping ε (M.hopping ε (M.hopping ε u)))) =
      ∑ i, (ε i : ℂ) ^ 4 • M.plaquetteOp i u +
        (12 * (∑ i, (ε i : ℂ) ^ 2) ^ 2 - 6 * ∑ i, (ε i : ℂ) ^ 4) • u := by
  classical
  set s := ∑ i, (ε i : ℂ) ^ 2
  rw [M.hopping_hopping_apply ε u]
  simp only [map_sum, map_smul, M.starProjection_hopping_hopping_hops_hops hu]
  have hi : ∀ i, ∑ j, ((ε i : ℂ) * ε j) • ((if j = i then (ε i : ℂ) ^ 2 • M.plaquetteOp i u +
      (4 * s - 6 * (ε i : ℂ) ^ 2) • u else 0) + (8 * (ε i : ℂ) * ε j) • u) =
      (ε i : ℂ) ^ 4 • M.plaquetteOp i u + (12 * (ε i : ℂ) ^ 2 * s - 6 * (ε i : ℂ) ^ 4) • u := by
    intro i
    simp only [smul_add, smul_ite, smul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, smul_smul]
    have hs : ∑ j, ((ε i : ℂ) * ε j * (8 * ε i * ε j)) • u = (8 * (ε i : ℂ) ^ 2 * s) • u := by
      rw [Finset.mul_sum, Finset.sum_smul]
      exact Finset.sum_congr rfl fun j _ ↦ by congr 1; ring
    rw [hs]
    module
  rw [Finset.sum_congr rfl fun i _ ↦ hi i, Finset.sum_add_distrib, ← Finset.sum_smul]
  congr 2
  simp only [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  ring

/-- `P V² Σᵢ εᵢ² Wᵢ² u = Σᵢ εᵢ⁴ U_□ᵢ u + (4 s² + 2 q) u`. -/
theorem starProjection_hopping_hopping_sum (ε : ι → ℝ) :
    M.lowSpace.starProjection (M.hopping ε (M.hopping ε
        (∑ i, (ε i : ℂ) ^ 2 • M.hops i (M.hops i u)))) =
      ∑ i, (ε i : ℂ) ^ 4 • M.plaquetteOp i u +
        (4 * (∑ i, (ε i : ℂ) ^ 2) ^ 2 + 2 * ∑ i, (ε i : ℂ) ^ 4) • u := by
  classical
  simp only [map_sum, map_smul, M.starProjection_hopping_hopping_hops_hops hu, ite_true]
  have hi : ∀ i, (ε i : ℂ) ^ 2 • ((ε i : ℂ) ^ 2 • M.plaquetteOp i u +
      (4 * ∑ k, (ε k : ℂ) ^ 2 - 6 * (ε i : ℂ) ^ 2) • u + (8 * (ε i : ℂ) * ε i) • u) =
      (ε i : ℂ) ^ 4 • M.plaquetteOp i u +
        (4 * (ε i : ℂ) ^ 2 * ∑ k, (ε k : ℂ) ^ 2 + 2 * (ε i : ℂ) ^ 4) • u := fun i ↦ by
    module
  rw [Finset.sum_congr rfl fun i _ ↦ hi i, Finset.sum_add_distrib, ← Finset.sum_smul]
  congr 2
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  ring

end Orders

/-! ### The reduced resolvent -/

section Resolvent

variable [FiniteDimensional ℂ E] {Δ : ℝ} (hΔ : 0 < Δ) {R : E →ₗ[ℂ] E}
  (hR : ∀ x, R x ∈ M.lowSpaceᗮ ∧ M.penalty Δ (R x) = x - M.lowSpace.starProjection x)
include hΔ hR

/-- `R V u = Δ⁻¹ V u`: one ancilla is excited. -/
theorem resolvent_hopping (ε : ι → ℝ) {u : E} (hu : u ∈ M.lowSpace) :
    R (M.hopping ε u) = (Δ : ℂ)⁻¹ • M.hopping ε u := by
  have hΔc : (Δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΔ.ne'
  refine resolvent_apply_eq hΔ (M.gap_penalty hΔ.le) hR ?_ ?_
  · rw [← Submodule.starProjection_apply_eq_zero_iff, map_smul, M.starProjection_hopping hu,
      smul_zero]
  · rw [map_smul, M.starProjection_hopping hu, sub_zero, hopping_apply, map_sum,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, M.penalty_hops hu, smul_comm, inv_smul_smul₀ hΔc]

/-- `R Wⱼ Wᵢ u`: one ancilla excited (`j = i`, after removing the return to `K`) or two. -/
theorem resolvent_hops_hops [DecidableEq ι] {u : E} (hu : u ∈ M.lowSpace) (i j : ι) :
    R (M.hops j (M.hops i u)) = if j = i then (Δ : ℂ)⁻¹ • (M.hops i (M.hops i u) - (2 : ℂ) • u)
      else (2 * (Δ : ℂ))⁻¹ • M.hops j (M.hops i u) := by
  have hΔc : (Δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΔ.ne'
  by_cases hji : j = i
  · subst j
    rw [ite_eq_left rfl]
    refine resolvent_apply_eq hΔ (M.gap_penalty hΔ.le) hR ?_ ?_
    · rw [← Submodule.starProjection_apply_eq_zero_iff, map_smul, map_sub, map_smul,
        M.starProjection_hops_hops hu, ite_eq_left rfl, M.starProjection_of_mem hu, sub_self,
        smul_zero]
    · rw [map_smul, map_sub, map_smul, M.penalty_hops_hops hu, ite_eq_left rfl,
        M.penalty_apply_of_mem _ hu, M.starProjection_hops_hops hu, ite_eq_left rfl,
        ← inv_smul_smul₀ hΔc (M.hops i (M.hops i u) - (2 : ℂ) • u)]
      congr 1
      module
  · rw [ite_eq_right hji]
    refine resolvent_apply_eq hΔ (M.gap_penalty hΔ.le) hR ?_ ?_
    · rw [← Submodule.starProjection_apply_eq_zero_iff, map_smul, M.starProjection_hops_hops hu,
        ite_eq_right (Ne.symm hji), smul_zero]
    · rw [map_smul, M.penalty_hops_hops hu, ite_eq_right hji, sub_zero,
        M.starProjection_hops_hops hu, ite_eq_right (Ne.symm hji), sub_zero, smul_smul,
        smul_smul, show (2 * (Δ : ℂ))⁻¹ * Δ * 2 = 1 by field_simp, one_smul]

/-- **`R V² u` in closed form**: `R V² u = (2 Δ)⁻¹ (V² u + Σᵢ εᵢ² Wᵢ² u - 4 s u)`. The two
ancillas excited cost `2 Δ`; one ancilla excited costs `Δ`. -/
theorem resolvent_hopping_hopping (ε : ι → ℝ) {u : E} (hu : u ∈ M.lowSpace) :
    R (M.hopping ε (M.hopping ε u)) = (2 * (Δ : ℂ))⁻¹ • (M.hopping ε (M.hopping ε u) +
      ∑ i, (ε i : ℂ) ^ 2 • M.hops i (M.hops i u) - (4 * ∑ i, (ε i : ℂ) ^ 2) • u) := by
  classical
  have hΔc : (Δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΔ.ne'
  rw [M.hopping_hopping_apply, Finset.mul_sum, Finset.sum_smul, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib, Finset.smul_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hj : ∀ j, ((ε i : ℂ) * ε j) • R (M.hops j (M.hops i u)) =
      ((ε i : ℂ) * ε j) • ((2 * (Δ : ℂ))⁻¹ • M.hops j (M.hops i u)) +
        if j = i then (ε i : ℂ) ^ 2 • ((2 * (Δ : ℂ))⁻¹ • M.hops i (M.hops i u) -
          (Δ : ℂ)⁻¹ • (2 : ℂ) • u) else 0 := by
    intro j
    rw [M.resolvent_hops_hops hΔ hR hu]
    by_cases hji : j = i
    · subst j
      rw [ite_eq_left rfl, ite_eq_left rfl]
      field_simp
      module
    · rw [ite_eq_right hji, ite_eq_right hji, add_zero]
  simp only [map_sum, map_smul, hj, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, smul_comm _ (2 * (Δ : ℂ))⁻¹, ← Finset.smul_sum]
  module

/-- **`P V R` from `R V P`**: `P V R y = Δ⁻¹ P V y`. -/
theorem starProjection_hopping_resolvent (ε : ι → ℝ) (y : E) :
    M.lowSpace.starProjection (M.hopping ε (R y)) =
      (Δ : ℂ)⁻¹ • M.lowSpace.starProjection (M.hopping ε y) := by
  have h := starProjection_apply_resolvent (M.isSymmetric_penalty Δ) (M.isSymmetric_hopping ε)
    hR (c := Δ⁻¹) (fun x hx ↦ by rw [Complex.ofReal_inv]; exact M.resolvent_hopping hΔ hR ε hx) y
  rwa [Complex.ofReal_inv] at h

/-! ### The effective Hamiltonian -/

/-- **The second order is a constant**: `-P V R V P = -(2 s / Δ) P` on `K`, `s = Σᵢ εᵢ²`.
Source: arXiv:1503.02312, lines 2373–2379. -/
theorem effective_apply_of_mem (ε : ι → ℝ) {u : E} (hu : u ∈ M.lowSpace) :
    effective M.lowSpace (M.hopping ε) R u = (-(2 * ∑ i, (ε i : ℂ) ^ 2) / Δ) • u := by
  rw [effective_apply, M.starProjection_of_mem hu, M.resolvent_hopping hΔ hR ε hu, map_smul,
    map_smul, M.starProjection_hopping_hopping hu, smul_smul]
  module

/-- `P V R² V P = (2 s / Δ²) P` on `K`. -/
theorem admixture_apply_of_mem (ε : ι → ℝ) {u : E} (hu : u ∈ M.lowSpace) :
    admixture M.lowSpace (M.hopping ε) R u = (2 * (∑ i, (ε i : ℂ) ^ 2) / Δ ^ 2) • u := by
  rw [admixture_apply, M.starProjection_of_mem hu, M.resolvent_hopping hΔ hR ε hu, map_smul,
    M.resolvent_hopping hΔ hR ε hu]
  simp only [map_smul, M.starProjection_hopping_hopping hu, smul_smul]
  module

/-- **The connected fourth order**:
`-P V R V R V R V P = -Δ⁻³ (Σᵢ εᵢ⁴ U_□ᵢ + (4 s² - 2 q))` on `K`, `s = Σᵢ εᵢ²`,
`q = Σᵢ εᵢ⁴`. Besides the loops of every ancilla around its plaquette, it contains the
disconnected processes of two ancillas, `-4 Δ⁻³ Σ_{i ≠ j} εᵢ² εⱼ²`. Source: arXiv:1503.02312,
lines 2367–2379 and the figure `loopfig`. -/
theorem connectedFourth_apply_of_mem (ε : ι → ℝ) {u : E} (hu : u ∈ M.lowSpace) :
    connectedFourth M.lowSpace (M.hopping ε) R u =
      -(((Δ : ℂ) ^ 3)⁻¹ • (∑ i, (ε i : ℂ) ^ 4 • M.plaquetteOp i u +
        (4 * (∑ i, (ε i : ℂ) ^ 2) ^ 2 - 2 * ∑ i, (ε i : ℂ) ^ 4) • u)) := by
  rw [connectedFourth_apply, M.starProjection_of_mem hu, M.resolvent_hopping hΔ hR ε hu,
    map_smul, map_smul, M.resolvent_hopping_hopping hΔ hR ε hu,
    M.starProjection_hopping_resolvent hΔ hR ε]
  simp only [map_smul, map_add, map_sub, M.starProjection_hopping_four hu,
    M.starProjection_hopping_hopping_sum hu, M.starProjection_hopping_hopping hu]
  module

/-- **The fourth-order effective Hamiltonian of the loop method on several plaquettes**:
`H_eff = (-2 s / Δ + 2 q / Δ³) - Δ⁻³ Σᵢ εᵢ⁴ U_□ᵢ` on `K`, that is
`Σᵢ [-2 εᵢ² / Δ + 2 εᵢ⁴ / Δ³ - (εᵢ⁴ / Δ³) (U_□ᵢ + U_□ᵢ†)]`, the sum of the effective
Hamiltonians of the single plaquettes: the disconnected processes of two ancillas in
`-P V R V R V R V P` cancel against `½ (A B + B A)`. Source: arXiv:1503.02312, lines 2367–2379;
Bravyi–DiVincenzo–Loss, arXiv:1105.0675. -/
theorem fourthOrder_apply_of_mem (ε : ι → ℝ) {u : E} (hu : u ∈ M.lowSpace) :
    fourthOrder M.lowSpace (M.hopping ε) R u =
      (-(2 * ∑ i, (ε i : ℂ) ^ 2) / Δ + 2 * (∑ i, (ε i : ℂ) ^ 4) / Δ ^ 3) • u -
        ((Δ : ℂ) ^ 3)⁻¹ • ∑ i, (ε i : ℂ) ^ 4 • M.plaquetteOp i u := by
  rw [fourthOrder_apply, M.effective_apply_of_mem hΔ hR ε hu,
    M.connectedFourth_apply_of_mem hΔ hR ε hu, M.admixture_apply_of_mem hΔ hR ε hu, map_smul,
    map_smul, M.effective_apply_of_mem hΔ hR ε hu, M.admixture_apply_of_mem hΔ hR ε hu]
  module

/-- **On the low-energy space, `H_eff = c - Δ⁻³ Σᵢ εᵢ⁴ (U_□ᵢ + U_□ᵢ†)`** with
`c = -2 Σᵢ εᵢ² / Δ + 2 Σᵢ εᵢ⁴ / Δ³`. Source: arXiv:1503.02312, lines 2367–2379. -/
theorem fourthOrderOn_eq (ε : ι → ℝ) :
    fourthOrderOn M.lowSpace (M.hopping ε) R =
      (-(2 * ∑ i, (ε i : ℂ) ^ 2) / Δ + 2 * (∑ i, (ε i : ℂ) ^ 4) / Δ ^ 3) • 1 -
        ((Δ : ℂ) ^ 3)⁻¹ • M.plaquette ε := by
  ext φ
  change fourthOrder M.lowSpace (M.hopping ε) R φ = _
  rw [M.fourthOrder_apply_of_mem hΔ hR ε φ.property]
  simp [M.coe_plaquette_apply]

end Resolvent

/-! ### The bounds -/

section Bounds

variable [FiniteDimensional ℂ E]

/-- **The second order of the loop method is a constant**: if `8 Σᵢ |εᵢ| ≤ Δ`, every
eigenvalue `e` of `H₀ + V` with `2 |e| ≤ Δ` is within `64 (Σᵢ |εᵢ|)³ / Δ²` of
`-2 Σᵢ εᵢ² / Δ`. Source: arXiv:1503.02312, lines 2373–2379 (the fourth order is the
second-leading one); Bravyi–DiVincenzo–Loss, arXiv:1105.0675. -/
theorem abs_sub_secondOrder_le {Δ : ℝ} (hΔ : 0 < Δ) (ε : ι → ℝ) (h8 : 8 * ∑ i, |ε i| ≤ Δ)
    {e : ℝ} (he : 2 * |e| ≤ Δ) {ψ : E} (hψ0 : ψ ≠ 0)
    (hψ : (M.penalty Δ + M.hopping ε) ψ = (e : ℂ) • ψ) :
    |e - -(2 * ∑ i, ε i ^ 2) / Δ| ≤ 64 * (∑ i, |ε i|) ^ 3 / Δ ^ 2 := by
  obtain ⟨R, hR⟩ := exists_resolvent (M.isSymmetric_penalty Δ)
    (fun x hx ↦ M.penalty_apply_of_mem Δ hx) hΔ (M.gap_penalty hΔ.le)
  have hS : 0 ≤ ∑ i, |ε i| := Finset.sum_nonneg fun i _ ↦ abs_nonneg _
  obtain ⟨μ, hμ, hle⟩ := exists_hasEigenvalue_effectiveOn (M.isSymmetric_penalty Δ)
    (fun x hx ↦ M.penalty_apply_of_mem Δ hx) hΔ (M.gap_penalty hΔ.le) (M.isSymmetric_hopping ε)
    (by positivity) (M.norm_hopping_apply_le ε) (by linarith)
    (fun x hx ↦ ⟨(hR _).1, by rw [(hR _).2, M.starProjection_hopping hx, sub_zero]⟩) he hψ0 hψ
  obtain ⟨x, hx⟩ := hμ.exists_hasEigenvector
  have hxe := mem_eigenspace_iff.mp hx.1
  have hc : (μ : ℂ) = -(2 * ∑ i, (ε i : ℂ) ^ 2) / Δ := by
    have h1 : (effectiveOn M.lowSpace (M.hopping ε) R x : E) =
        (-(2 * ∑ i, (ε i : ℂ) ^ 2) / Δ) • (x : E) :=
      M.effective_apply_of_mem hΔ hR ε x.property
    rw [hxe, Submodule.coe_smul] at h1
    exact smul_left_injective ℂ (fun h ↦ hx.2 (Subtype.ext h)) h1
  have hμ' : μ = -(2 * ∑ i, ε i ^ 2) / Δ := by exact_mod_cast hc
  rw [← hμ']
  refine hle.trans_eq ?_
  ring

/-- **The plaquettes at fourth order.** If `8 Σᵢ |εᵢ| ≤ Δ`, every eigenvalue `e` of
`H₀ + V` with `2 |e| ≤ Δ` lies within `1024 (Σᵢ |εᵢ|)⁵ / Δ⁴` of
`-2 Σᵢ εᵢ² / Δ + 2 Σᵢ εᵢ⁴ / Δ³ - ν / Δ³` for an eigenvalue `ν` of
`Σᵢ εᵢ⁴ (U_□ᵢ + U_□ᵢ†)` on the low-energy space. Source: arXiv:1503.02312, lines 2367–2379
(the plaquette interactions as fourth-order processes, the odd orders vanishing);
Bravyi–DiVincenzo–Loss, arXiv:1105.0675. -/
theorem exists_hasEigenvalue_plaquette {Δ : ℝ} (hΔ : 0 < Δ) (ε : ι → ℝ)
    (h8 : 8 * ∑ i, |ε i| ≤ Δ) {e : ℝ} (he : 2 * |e| ≤ Δ) {ψ : E} (hψ0 : ψ ≠ 0)
    (hψ : (M.penalty Δ + M.hopping ε) ψ = (e : ℂ) • ψ) :
    ∃ ν : ℝ, HasEigenvalue (M.plaquette ε) ν ∧
      |e - (-(2 * ∑ i, ε i ^ 2) / Δ + 2 * (∑ i, ε i ^ 4) / Δ ^ 3 - ν / Δ ^ 3)| ≤
        1024 * (∑ i, |ε i|) ^ 5 / Δ ^ 4 := by
  obtain ⟨R, hR⟩ := exists_resolvent (M.isSymmetric_penalty Δ)
    (fun x hx ↦ M.penalty_apply_of_mem Δ hx) hΔ (M.gap_penalty hΔ.le)
  have hS : 0 ≤ ∑ i, |ε i| := Finset.sum_nonneg fun i _ ↦ abs_nonneg _
  obtain ⟨μ, hμ, hle⟩ := exists_hasEigenvalue_fourthOrderOn (M.isSymmetric_penalty Δ)
    (fun x hx ↦ M.penalty_apply_of_mem Δ hx) hΔ (M.gap_penalty hΔ.le) (M.isSymmetric_hopping ε)
    (by positivity) (M.norm_hopping_apply_le ε) (by linarith) hR
    (fun x hx ↦ M.starProjection_hopping hx ε) (fun x hx ↦ by
      rw [M.starProjection_hopping_resolvent hΔ hR, M.resolvent_hopping hΔ hR ε hx]
      simp only [map_smul, M.starProjection_hopping_three hx, smul_zero]) he hψ0 hψ
  set c : ℝ := -(2 * ∑ i, ε i ^ 2) / Δ + 2 * (∑ i, ε i ^ 4) / Δ ^ 3 with hc
  have hcC : ((c : ℝ) : ℂ) =
      -(2 * ∑ i, (ε i : ℂ) ^ 2) / Δ + 2 * (∑ i, (ε i : ℂ) ^ 4) / Δ ^ 3 := by
    rw [hc]
    push_cast
    ring
  have hΔc : ((Δ : ℂ) ^ 3) ≠ 0 := pow_ne_zero 3 (Complex.ofReal_ne_zero.mpr hΔ.ne')
  obtain ⟨x, hx⟩ := hμ.exists_hasEigenvector
  have hxe := mem_eigenspace_iff.mp hx.1
  rw [M.fourthOrderOn_eq hΔ hR, ← hcC] at hxe
  refine ⟨Δ ^ 3 * (c - μ), hasEigenvalue_of_hasEigenvector ⟨mem_eigenspace_iff.mpr ?_, hx.2⟩, ?_⟩
  · have h : ((Δ : ℂ) ^ 3)⁻¹ • M.plaquette ε x = ((c : ℂ) - μ) • x := by
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply] at hxe
      rw [sub_smul, ← hxe]
      abel
    calc M.plaquette ε x = ((Δ : ℂ) ^ 3) • (((Δ : ℂ) ^ 3)⁻¹ • M.plaquette ε x) :=
          (smul_inv_smul₀ hΔc _).symm
      _ = ((Δ ^ 3 * (c - μ) : ℝ) : ℂ) • x := by
          rw [h, smul_smul]
          push_cast
          rfl
  · have e1 : c - Δ ^ 3 * (c - μ) / Δ ^ 3 = μ := by field_simp; ring
    rw [e1]
    refine hle.trans_eq ?_
    ring

end Bounds

end Model

end Lattice

end LoopMethodLattice

end LGT
