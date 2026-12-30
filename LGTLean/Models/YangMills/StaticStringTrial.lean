/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Models.YangMills.ConstantDensity
import LGTLean.Models.YangMills.PairMatrix
import LGTLean.Models.YangMills.StaticString

/-!
# Wilson-line trial bounds for general static representations

One unitary matrix of coefficients at each configuration is enough to make
the trial argument work. The Wilson line can be in a different representation
from the plaquette term and the couplings can vary between links.
We use the endpoint convention of arXiv:1503.02312v2, lines 1087–1093.
-/

open Matrix ManyBody MeasureTheory LGT.StaticColour LGT.RepFunctions
open scoped TensorProduct

noncomputable section

namespace LGT.YangMills

variable {G : Type*} [Group G] {n m : Type*} [Fintype n] [DecidableEq n]
  [Fintype m] [DecidableEq m] {D : G →* Matrix n n ℂ} {B : G →* Matrix m m ℂ}
  {V E : Type*} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E] {Λ : Lattice V E}
  {x y : V} {φ : (⨂[ℂ] v, ((pairColour x y v).Index m → ℂ)) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)}

/-- The pointwise squared norm is the dimension of the charge, even
if a path revisits vertices and links. -/
theorem density_staticPair (hB : ∀ g, B g ∈ unitaryGroup m ℂ) (hxy : x ≠ y) (p : Λ.Path x y)
    (hv : ∀ u, value u φ = value u (pairState Λ p (pureVacuum B V E))) (u : E → G) :
    density (pairBasis m x y) φ u = Fintype.card m := by
  let A := B (p.holonomy u)
  have hA : star A * A = 1 := (hB _).1
  let e := Equiv.ofBijective _ (bijective_pairIndex (n := m) hxy)
  rw [← Complex.ofReal_inj, ofReal_density, hv, value_pairState_pureVacuum,
    ← e.sum_comp, Fintype.sum_prod_type, Complex.ofReal_natCast]
  change ∑ i, ∑ j, star (pairMatrix (pairTensor x y A) i j) *
    pairMatrix (pairTensor x y A) i j = (Fintype.card m : ℂ)
  rw [pairMatrix_pairTensor hxy, Finset.sum_comm]
  calc
    _ = ∑ j, (star A * A) j j := by simp only [Matrix.mul_apply, star_apply]
    _ = _ := by simp [hA]

variable [MeasurableSpace G] [TopologicalSpace G] [BorelSpace G] [CompactSpace G]
  [IsTopologicalGroup G] (μ : Measure G) [IsFiniteMeasure μ] [μ.IsMulLeftInvariant]
  [μ.IsOpenPosMeasure] (hD : Continuous D) (hU : ∀ g, D g ∈ unitaryGroup n ℂ)
  {α : Type*} [Fintype α] [DecidableEq α] {T : α → lieAlgebra D} {c : ℝ}
  {P : Type*} [Fintype P] {w : E → ℝ} (β : P → ℂ) (plaq : P → Σ x : V, Λ.Path x x)

include hD hU in
/-- **Bare string upper bound for arbitrary magnetic couplings.** Any unitary
representation with matrix elements of common electric energy can carry the
charges. The Wilson line uses each link at most once. -/
theorem groundEnergy_staticPair_le [Nonempty m] (hT : IsColourBasis T)
    (hw : ∀ e, 0 ≤ w e) (hB : HasEigenEntries (casimir T) (c : ℂ) B)
    (hBU : ∀ g, B g ∈ unitaryGroup m ℂ) (hxy : x ≠ y)
    (p : Λ.Path x y) (hp : p.links.card = p.length) :
    groundEnergy Λ (staticPair D B x y) (pairBasis m x y) μ
        (couplingHamiltonian Λ (staticPair D B x y) T w β plaq) ≤
      groundEnergy Λ (noMatter V D) (noMatterBasis V) μ
        (couplingHamiltonian Λ (noMatter V D) T w β plaq) + (∑ e ∈ p.links, w e) * c := by
  obtain ⟨φ, he, hv⟩ := exists_pairString hT hB p hp
  refine groundEnergy_le_of_density_eq μ hD hU β plaq hT hw (mem_physical_staticPair hxy p hv)
    (by positivity) (density_staticPair hBU hxy p hv) ?_
  rw [electric_of_mem_linkEigenspace_on he]
  push_cast
  rfl

end LGT.YangMills
