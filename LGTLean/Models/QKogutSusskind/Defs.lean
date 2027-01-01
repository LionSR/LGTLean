/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.FinsuppOperator
import LGTLean.Realization.QSixJHalf
import Mathlib.Analysis.Complex.Basic
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# The `q`-deformed Kogut–Susskind model in the spin network basis

T. V. Zache, D. González-Cuadra and P. Zoller, arXiv:2304.02527, define the Kogut–Susskind
Hamiltonian of `SU(2)` (equation `eq:KS`) and its deformation to `SU(2)_k` in the basis of spin
network states: every link of a trivalent lattice carries a spin, and the spins at every vertex
satisfy the fusion constraints. The trivalent lattice arises from the square lattice by splitting
each vertex into two; the additional links carry no electric energy.

* `SpinNetworkLattice`: the links at every vertex, the closed loop of links of every plaquette
  together with the outer link at each of its corners, and the set of links with electric energy.
* `admissible`, `levelAdmissible`: the labellings that satisfy the constraints of `SU(2)` and of
  `SU(2)_k`.
* `plaquetteAmp`, `qPlaquetteAmp`: the matrix elements of the plaquette operator `U_□`, equation
  `eq:plaquette`, as products of `F`-matrices over the corners.
* `hamiltonian`, `qHamiltonian`:
  `H = g²/(2a) ∑_ℓ E_ℓ² - 1/(2a g²) ∑_□ (U_□ + U_□†)` with `E_ℓ² = j (j + 1)` in both cases, as in
  the source.

Spins are given by their doubles. The operators act on finitely supported wave functions on all
labellings; the models are their compressions to the admissible labellings. The matrix elements for
the source's square lattice have six corners; here the number of corners is arbitrary.

**Scope restriction (spin network basis):** the source derives the matrix elements for `SU(2)` from
the Kogut–Susskind Hamiltonian on the gauge-invariant states. This derivation is not formalized; the
Hamiltonian of `SU(2)` is defined here by the same matrix elements, as in the source. See
`docs/paper-gaps/zgz23_su2k_limit.tex`.
-/

open Finset TauCeti.SU2

namespace LGT.QDeformed

/-- **A finite trivalent lattice with plaquettes**, with the links of the original lattice singled
out as those carrying electric energy. -/
structure SpinNetworkLattice (V E P : Type*) where
  /-- The three links at a vertex. -/
  vertex : V → Fin 3 → E
  /-- The number of links, and of corners, of a plaquette. -/
  length : P → ℕ
  /-- The links of the plaquette, in cyclic order. -/
  loop : ∀ p, Fin (length p) → E
  /-- The outer link at the corner between `loop p i` and the next link. -/
  leg : ∀ p, Fin (length p) → E
  /-- The links that carry electric energy. -/
  electric : Finset E
  /-- A plaquette uses no link twice. -/
  loop_injective : ∀ p, Function.Injective (loop p)
  /-- The outer links of a plaquette are not among its links. -/
  leg_ne_loop : ∀ p i i', leg p i ≠ loop p i'
  /-- At every corner of a plaquette its two links and the outer link meet at a vertex. -/
  corner : ∀ p i, ∃ v, ∃ σ : Equiv.Perm (Fin 3),
    vertex v ∘ σ = ![leg p i, loop p i, loop p (finRotate _ i)]
  /-- Every link ends at a vertex. -/
  exists_vertex : ∀ e, ∃ v i, vertex v i = e
  /-- A link without electric energy meets two links with electric energy at some vertex, as the
  links introduced by splitting the vertices of the square lattice do. -/
  exists_electric : ∀ e, e ∉ electric → ∃ v, ∃ σ : Equiv.Perm (Fin 3),
    vertex v (σ 0) = e ∧ vertex v (σ 1) ∈ electric ∧ vertex v (σ 2) ∈ electric

namespace SpinNetworkLattice

variable {V E P : Type*} (Λ : SpinNetworkLattice V E P)

/-- The labellings that satisfy the constraints of `SU(2)` at every vertex. -/
def admissible : Set (E → ℕ) :=
  {j | ∀ v, IsTriad (j (Λ.vertex v 0)) (j (Λ.vertex v 1)) (j (Λ.vertex v 2))}

/-- The labellings that satisfy the constraints of `SU(2)_k` at every vertex. -/
def levelAdmissible (k : ℕ) : Set (E → ℕ) :=
  {j | ∀ v, IsLevelTriad k (j (Λ.vertex v 0)) (j (Λ.vertex v 1)) (j (Λ.vertex v 2))}

theorem levelAdmissible_subset (k : ℕ) : Λ.levelAdmissible k ⊆ Λ.admissible :=
  fun _ h v ↦ (h v).1

/-- The spins of an admissible labelling of level `k` are at most `k / 2`. -/
theorem le_level {k : ℕ} {j : E → ℕ} (h : j ∈ Λ.levelAdmissible k) (e : E) : j e ≤ k := by
  obtain ⟨v, i, rfl⟩ := Λ.exists_vertex e
  obtain ⟨h1, h2⟩ := h v
  rw [isTriad_iff] at h1
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> omega

variable [Fintype E] [DecidableEq E]

/-- The links of a plaquette. -/
def loopLinks (p : P) : Finset E := univ.image (Λ.loop p)

/-- **The matrix element `⟨j'| U_□ |j⟩`** of `SU(2)_k`, arXiv:2304.02527, equation `eq:plaquette`:
the product over the corners of the `F`-matrix elements, if the labels agree outside the
plaquette. -/
noncomputable def qPlaquetteAmp (k : ℕ) (p : P) (j' j : E → ℕ) : ℝ :=
  if ∀ e, e ∉ Λ.loopLinks p → j' e = j e then
    ∏ i, qF k (j (Λ.leg p i)) (j (Λ.loop p i)) (j (Λ.loop p (finRotate _ i))) 1
      (j' (Λ.loop p (finRotate _ i))) (j' (Λ.loop p i))
  else 0

/-- **The matrix element `⟨j'| U_□ |j⟩`** of `SU(2)`, arXiv:2304.02527, equation `eq:plaquette`. -/
noncomputable def plaquetteAmp (p : P) (j' j : E → ℕ) : ℝ :=
  if ∀ e, e ∉ Λ.loopLinks p → j' e = j e then
    ∏ i, suF (j (Λ.leg p i)) (j (Λ.loop p i)) (j (Λ.loop p (finRotate _ i))) 1
      (j' (Λ.loop p (finRotate _ i))) (j' (Λ.loop p i))
  else 0

/-- The labellings that differ from `j` by at most a spin `1/2` on the links of the plaquette and
agree with it elsewhere. -/
def neighbours (p : P) (j : E → ℕ) : Finset (E → ℕ) :=
  Fintype.piFinset fun e ↦ if e ∈ Λ.loopLinks p then {j e - 1, j e, j e + 1} else {j e}

theorem mem_neighbours {p : P} {j j' : E → ℕ} : j' ∈ Λ.neighbours p j ↔
    ∀ e, (j' e = j e ∨ e ∈ Λ.loopLinks p ∧ (j' e + 1 = j e ∨ j' e = j e + 1)) := by
  rw [neighbours, Fintype.mem_piFinset]
  refine forall_congr' fun e ↦ ?_
  split_ifs with h
  · simp only [mem_insert, mem_singleton, h, true_and]
    omega
  · simp [h]

theorem mem_neighbours_comm {p : P} {j j' : E → ℕ} :
    j' ∈ Λ.neighbours p j ↔ j ∈ Λ.neighbours p j' := by
  simp only [mem_neighbours]
  refine forall_congr' fun e ↦ ?_
  by_cases h : e ∈ Λ.loopLinks p <;> simp only [h, true_and, false_and, or_false] <;> omega

theorem card_neighbours_le (p : P) (j : E → ℕ) :
    (Λ.neighbours p j).card ≤ 3 ^ Λ.length p := by
  have h1 : (Λ.loopLinks p).card ≤ Λ.length p := by
    exact card_image_le.trans (card_fin _).le
  refine le_trans ?_ (Nat.pow_le_pow_right (by norm_num) h1)
  rw [neighbours, Fintype.card_piFinset, ← prod_const, ← prod_ite_mem_eq (Λ.loopLinks p)]
  refine prod_le_prod fun e _ ↦ ?_
  split_ifs
  · exact card_le_three
  · simp

/-- The matrix elements of the plaquette operator of `SU(2)_k` vanish unless the labels on its links
change by a spin `1/2`. -/
theorem qPlaquetteAmp_eq_zero {k : ℕ} {p : P} {j j' : E → ℕ} (h : j' ∉ Λ.neighbours p j) :
    Λ.qPlaquetteAmp k p j' j = 0 := by
  rw [qPlaquetteAmp]
  split_ifs with hoff
  · rw [mem_neighbours] at h
    push Not at h
    obtain ⟨e, h1, h2⟩ := h
    have he : e ∈ Λ.loopLinks p := by_contra fun he ↦ h1 (hoff e he)
    obtain ⟨i, -, rfl⟩ := mem_image.mp he
    refine prod_eq_zero (mem_univ i) (qF_half_eq_zero fun h3 ↦ ?_)
    have := h2 he
    omega
  · rfl

theorem abs_qPlaquetteAmp_le_one (k : ℕ) (p : P) (j j' : E → ℕ) :
    |Λ.qPlaquetteAmp k p j' j| ≤ 1 := by
  rw [qPlaquetteAmp]
  split_ifs
  · rw [abs_prod]
    refine (prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦
      abs_qF_half_le_one _ _ _ _ _ _).trans (by simp)
  · simp

open Filter Topology in
/-- The matrix elements of the plaquette operators of `SU(2)_k` tend to those of `SU(2)`. -/
theorem tendsto_qPlaquetteAmp (p : P) (j j' : E → ℕ) :
    Tendsto (fun k ↦ Λ.qPlaquetteAmp k p j' j) atTop (𝓝 (Λ.plaquetteAmp p j' j)) := by
  unfold qPlaquetteAmp plaquetteAmp
  split_ifs
  · exact tendsto_finsetProd _ fun i _ ↦ tendsto_qF _ _ _ _ _ _
  · exact tendsto_const_nhds

theorem plaquetteAmp_eq_zero {p : P} {j j' : E → ℕ} (h : j' ∉ Λ.neighbours p j) :
    Λ.plaquetteAmp p j' j = 0 :=
  tendsto_nhds_unique (Λ.tendsto_qPlaquetteAmp p j j')
    (by simp only [Λ.qPlaquetteAmp_eq_zero h, tendsto_const_nhds])

theorem abs_plaquetteAmp_le_one (p : P) (j j' : E → ℕ) : |Λ.plaquetteAmp p j' j| ≤ 1 :=
  le_of_tendsto (Λ.tendsto_qPlaquetteAmp p j j').abs
    (.of_forall fun k ↦ Λ.abs_qPlaquetteAmp_le_one k p j j')

/-- The operator on the finitely supported wave functions with the matrix elements
`⟨j'| · |j⟩ = A j' j + A j j'` between neighbouring labellings of a plaquette. For the matrix
elements `A` of `U_□` it is `U_□ + U_□†`. -/
noncomputable def addAdjoint (p : P) (A : (E → ℕ) → (E → ℕ) → ℝ) :
    Module.End ℂ ((E → ℕ) →₀ ℂ) :=
  Finsupp.linearCombination ℂ fun j ↦
    ∑ j' ∈ Λ.neighbours p j, Finsupp.single j' ((A j' j + A j j' : ℝ) : ℂ)

theorem addAdjoint_single (p : P) {A : (E → ℕ) → (E → ℕ) → ℝ}
    (hA : ∀ j j', j' ∉ Λ.neighbours p j → A j' j = 0) (j j' : E → ℕ) :
    Λ.addAdjoint p A (Finsupp.single j 1) j' = ((A j' j + A j j' : ℝ) : ℂ) := by
  rw [addAdjoint, Finsupp.linearCombination_single, one_smul, Finsupp.finsetSum_apply]
  simp only [Finsupp.single_apply]
  rw [sum_ite_eq' (Λ.neighbours p j) j']
  split_ifs with h
  · rfl
  · rw [hA j j' h, hA j' j (mt Λ.mem_neighbours_comm.mpr h)]
    simp

/-- The electric energy `g²/(2a) ∑_ℓ j_ℓ (j_ℓ + 1)` of a labelling, the sum over the links of the
original lattice; `j (j + 1) = n (n + 2) / 4` for `n = 2 j`. -/
noncomputable def electricEnergy (g a : ℝ) (j : E → ℕ) : ℝ :=
  g ^ 2 / (2 * a) * ∑ e ∈ Λ.electric, ((j e : ℝ) / 2) * ((j e : ℝ) / 2 + 1)

variable [Fintype P]

/-- **The `q`-deformed Kogut–Susskind Hamiltonian** of `SU(2)_k`, arXiv:2304.02527, equation `eq:KS`
with the matrix elements `eq:plaquette`. -/
noncomputable def qHamiltonian (g a : ℝ) (k : ℕ) : Module.End ℂ ((E → ℕ) →₀ ℂ) :=
  diagEnd (fun j ↦ (Λ.electricEnergy g a j : ℂ)) +
    ((-(1 / (2 * a * g ^ 2)) : ℝ) : ℂ) • ∑ p, Λ.addAdjoint p (Λ.qPlaquetteAmp k p)

/-- **The Kogut–Susskind Hamiltonian** of `SU(2)` in the spin network basis, arXiv:2304.02527,
equation `eq:KS` with the matrix elements `eq:plaquette`. -/
noncomputable def hamiltonian (g a : ℝ) : Module.End ℂ ((E → ℕ) →₀ ℂ) :=
  diagEnd (fun j ↦ (Λ.electricEnergy g a j : ℂ)) +
    ((-(1 / (2 * a * g ^ 2)) : ℝ) : ℂ) • ∑ p, Λ.addAdjoint p (Λ.plaquetteAmp p)

end SpinNetworkLattice

end LGT.QDeformed
