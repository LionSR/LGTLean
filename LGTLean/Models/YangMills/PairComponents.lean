/-
Copyright (c) 2027 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.PairPolynomial
import LGTLean.Models.YangMills.WilsonEnergy

/-!
# A variational test for static pairs

The Hamiltonian acts in the same way on every component of a multiplet
of static charges. A common upper bound for the energy of the components
is therefore an upper bound for the energy of the contracted state. We
allow zero components, provided some component is nonzero.

This is the passage from a local operator to a variational bound for the
screening question in arXiv:1701.06941, §4.2, lines 1757–1768.
-/

open Matrix ManyBody MeasureTheory
open scoped TensorProduct

noncomputable section

namespace LGT.YangMills

open RepFunctions

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] {Λ : Lattice V E}
variable {x y : V} {d : E → ℕ}
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → lieAlgebra D} {a : E → ℝ}
  {P : Type*} [Fintype P] {β : P → ℂ} {plaq : P → Σ x : V, Λ.Path x x}

section Insertion

variable {MM : V → Type*} [∀ v, AddCommGroup (MM v)] [∀ v, Module ℂ (MM v)]
  (matter : ∀ v, Matter D (Module.End ℂ (MM v)))

omit [DecidableEq ι] in
theorem couplingHamiltonian_insertMatter (T : ι → lieAlgebra D) (a : E → ℝ)
    (β : P → ℂ) (plaq : P → Σ x : V, Λ.Path x x) (m : ⨂[ℂ] v, MM v)
    (φ : (⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) :
    couplingHamiltonian Λ matter T a β plaq (insertMatter D E m φ) =
      insertMatter D E m (couplingHamiltonian Λ (noMatter V D) T a β plaq φ) := by
  simp only [couplingHamiltonian, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply,
    electric_insertMatter, wilsonLoop_insertMatter, map_add, map_smul, map_sum]

end Insertion

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G] (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
  [μ.IsOpenPosMeasure]
  (hD : Continuous D) (hU : ∀ g, D g ∈ unitaryGroup n ℂ)

include μ hD hU

omit [DecidableEq E] [Fintype E] in
/-- The basis of the static colours is orthonormal. -/
theorem sum_insertMatter_ne_zero [Finite E] (hxy : x ≠ y)
    (w : n → n → (⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D))
    (hne : ∃ i j, w i j ≠ 0) :
    (∑ i, ∑ j, insertMatter D E (pairVec x y (Pi.single i 1) (Pi.single j 1)) (w i j)) ≠ 0 := by
  let := Fintype.ofFinite E
  obtain ⟨i, j, h⟩ := hne
  intro h0
  have he := latticeInner_sum_insertMatter μ hD hU hxy w w
  rw [(latticeInner_self_eq_zero _ _ hD hU).mpr h0] at he
  have hh := congrArg Complex.re he
  simp only [Complex.zero_re, Complex.re_sum] at hh
  have hn := fun k l ↦ re_latticeInner_noMatter_nonneg μ hD hU (w k l)
  exact (Finset.sum_pos' (fun k _ ↦ Finset.sum_nonneg fun l _ ↦ hn k l)
    ⟨i, Finset.mem_univ _, Finset.sum_pos' (fun l _ ↦ hn i l)
      ⟨j, Finset.mem_univ _, re_latticeInner_self_pos μ hD hU _ h⟩⟩).ne hh

/-- A nonzero pair polynomial supplies a physical state of the pair. -/
theorem HasPairPolynomial.exists_physical_ne_zero (h : HasPairPolynomial D Λ x y d)
    (hxy : x ≠ y) : ∃ ψ ∈ (system Λ (quarkPair D x y)).physical, ψ ≠ 0 := by
  obtain ⟨A, -, hn, hg⟩ := h
  let w := fun i j ↦ A i j (pureVacuum D V E)
  exact ⟨_, sum_insertMatter_mem_physical Λ hxy w (hg _ (pureVacuum_mem_physical Λ)),
    sum_insertMatter_ne_zero μ hD hU hxy w hn⟩

/-- Bound the static energy one colour component at a time. -/
theorem groundEnergy_quarkPair_le_of_components (hT : IsColourBasis T) (ha : ∀ e, 0 < a e)
    (hxy : x ≠ y) (w : n → n → (⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D))
    (hw : ∀ (g : V → G) i j, ((system Λ (noMatter V D)).gauge g).val (w i j) =
      ∑ a, ∑ b, (D (g x)⁻¹ i a * D (g y) b j) • w a b)
    (hne : ∃ i j, w i j ≠ 0) {t : ℝ} (ht : ∀ i j, (latticeInner (noMatterBasis V) μ (w i j)
      (couplingHamiltonian Λ (noMatter V D) T a β plaq (w i j))).re ≤
        t * (latticeInner (noMatterBasis V) μ (w i j) (w i j)).re) :
    groundEnergy Λ (quarkPair D x y) (pairBasis n x y) μ
      (couplingHamiltonian Λ (quarkPair D x y) T a β plaq) ≤ t := by
  have hp := sum_insertMatter_mem_physical Λ hxy w hw
  have hn := sum_insertMatter_ne_zero μ hD hU hxy w hne
  have hL : BddBelow (physicalEnergies Λ (quarkPair D x y) (pairBasis n x y) μ
      (couplingHamiltonian Λ (quarkPair D x y) T a β plaq)) := by
    refine ⟨leastEnergy (pairBasis n x y) μ (couplingHamiltonian Λ (quarkPair D x y) T a β plaq),
      ?_⟩
    rintro _ ⟨φ, -, hφ, rfl⟩
    rw [le_div_iff₀ (re_latticeInner_self_pos μ hD hU _ hφ)]
    exact leastEnergy_mul_le_re_latticeInner _ _ μ hD hU hT ha φ
  refine (csInf_le hL ⟨_, hp, hn, rfl⟩).trans ?_
  rw [div_le_iff₀ (re_latticeInner_self_pos μ hD hU _ hn)]
  simp only [map_sum, couplingHamiltonian_insertMatter]
  rw [latticeInner_sum_insertMatter μ hD hU hxy w
    (fun i j ↦ couplingHamiltonian Λ (noMatter V D) T a β plaq (w i j)),
    latticeInner_sum_insertMatter μ hD hU hxy w w]
  simp only [Complex.re_sum, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ht i j

end LGT.YangMills
