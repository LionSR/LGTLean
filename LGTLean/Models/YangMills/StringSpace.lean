/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.ReferenceSpace

/-!
# A string of flux inside a set of sites

On a finite lattice let a string of flux in the irreducible representation `A` lie on a path with
the links `s_0, …, s_{r-1}` and the vertices `p_0, …, p_r`, all different. For a set `X` of sites
let `K_X` be the space of the states that have in `X` the representation `A` on the links of the
string, no flux on the other links and invariant matter at the vertices
(`LGT.YangMills.MatterSites.IsRefOn`), and **in which the colours of two consecutive links of the
string in `X` form a singlet** (`LGT.YangMills.MatterSites.stringSpace`). The state outside `X` is
arbitrary. The condition on the colours does not follow from the Gauss law, since a link outside
`X` can carry flux to the vertex between the two links.

`Π_X` is the projection on `K_X` (`LGT.YangMills.MatterSites.stringProj`). For an even
gauge-invariant operator `T` on `X`:

* `LGT.YangMills.MatterSites.stringProj_mem_evenNet`: `Π_X` is itself an even operator on `X`;
* `LGT.YangMills.MatterSites.exists_stringProj_mul_mul`: **`Π_X T Π_X = c Π_X`**;
* `LGT.YangMills.MatterSites.labels_of_sub_ne_zero`: **a vector in the range of `(1 - Π_X) T Π_X`
  has in `X` other labels than those of the reference**, and if the only flux in `X` is on the links
  of the string, then one of these links has lost its flux or gained energy.

The first two follow from Schur's lemma at the ends of the intervals of the string in `X`, which
are different vertices. The intersection of `X` with the string need not be connected.
-/

open Matrix ManyBody Module LGT.CompactGroup LGT.ProductVacuum LGT.FluxTail
open scoped TensorProduct lp InnerProductSpace

noncomputable section

namespace LGT

namespace YangMills

namespace MatterSites

open RepFunctions GaugeSystem

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  [TopologicalSpace G]
  {ι : Type*} {d : ι → Type*} [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] {R : IrrepFamily G d}
  {m : Type*} {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm] {V E : Type*} [DecidableEq V]
  [DecidableEq E] [Fintype V] [Fintype E]
  {b : Module.Basis (Σ J, d J × d J) ℂ (Space D)} {bm : Module.Basis m ℂ Mm} {Λ : Lattice V E}
  {matter : V → Matter D (Module.End ℂ Mm)} {r : ℕ} {o : Σ J, d J × d J} {μ₀ : m} {μ : V → m}
  {A : ι} {s : Fin r → E} {p : Fin (r + 1) → V} {X : Finset (E ⊕ V)}
  {x y : E ⊕ V → (Σ J, d J × d J) × m} {δ : V → m → ℝ} {t : V → m → ℂ} {rk : V ↪ ℕ}

/-! ### The space -/

variable (Λ s p) in
/-- The vertices between two links of the string in `X`. -/
def innerVertices (X : Finset (E ⊕ V)) : Set V :=
  {v | ∃ k l : Fin r, k.succ = l.castSucc ∧ .inl (s k) ∈ X ∧ .inl (s l) ∈ X ∧ p k.succ = v}

variable (b bm Λ matter o μ₀ μ A s p) in
/-- **The states with a string of flux in `X`**: they have the labels of the reference in `X`, and
the rotations restricted to `X` fix them at the vertices between two links of the string in `X`. -/
abbrev stringSpace (X : Finset (E ⊕ V)) :
    Submodule ℂ (ConfigL2 (E ⊕ V) ((Σ J, d J × d J) × m)) :=
  refSpace b bm Λ matter (IsRefOn o μ₀ μ A s X) (innerVertices s p X) X

variable (b bm Λ matter o μ₀ μ A s p) in
/-- **The projection `Π_X` on the states with a string of flux in `X`.** -/
abbrev stringProj (X : Finset (E ⊕ V)) : ConfigL2 (E ⊕ V) ((Σ J, d J × d J) × m) →L[ℂ]
    ConfigL2 (E ⊕ V) ((Σ J, d J × d J) × m) :=
  refProj b bm Λ matter (IsRefOn o μ₀ μ A s X) (innerVertices s p X) X

local notation "𝐏" => stringProj b bm Λ matter o μ₀ μ A s p X
local notation "𝐑" => partialL2 b bm Λ matter X

variable (hl : ∀ g, IsAdjoint b (leftHom D g) (leftHom D g⁻¹))
  (hr : ∀ g, IsAdjoint b (rightHom D g) (rightHom D g⁻¹))
  (hM : ∀ v, IsUnitaryMatter bm (matter v))
include hl hr hM

omit [TopologicalSpace G] [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] in
/-- **`Π_X` is an operator on `X`.** -/
theorem stringProj_mem_configNet :
    𝐏 ∈ (configNet (E ⊕ V) ((Σ J, d J × d J) × m)).region X :=
  refProj_mem_configNet hl hr hM fun _ _ h hy ↦ hy.congr fun u hu ↦ (h u hu).symm

omit [TopologicalSpace G] [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] in
/-- **`Π_X` is an even operator on `X`.** -/
theorem stringProj_mem_evenNet :
    𝐏 ∈ (evenNet (E := E) (Σ J, d J × d J) t μ₀ rk).region X :=
  refProj_mem_evenNet hl hr hM (fun _ _ h hy ↦ hy.congr fun u hu ↦ (h u hu).symm)
    fun x y hx hy v hv ↦ by rw [hx.site v hv, hy.site v hv]

variable [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  (hb : IsIrrepBasis R b)
  (hδ : ∀ v g ν ν', bm.repr (((matter v).charge g).val (bm ν)) ν' ≠ 0 → δ v ν' = δ v ν)
  (hμ : ∀ v ν, δ v ν = δ v (μ v) → ν = μ v)
include hb hδ hμ

/-- **`Π_X` commutes with the parts of the gauge transformations on `X`.** -/
theorem commute_stringProj_partialL2 (g : V → G) : Commute 𝐏 (𝐑 g) :=
  commute_refProj_partialL2 hl hr hM hb hδ (fun _ _ h hy ↦ hy.of_sameSector hμ h) g

/-- **`Π_X` is gauge invariant.** -/
theorem commute_stringProj_gaugeL2 (g : V → G) : Commute 𝐏 (gaugeL2 b bm Λ matter g) :=
  commute_refProj_gaugeL2 hl hr hM hb hδ (fun _ _ h hy ↦ hy.of_sameSector hμ h)
    (fun _ _ h hy ↦ hy.congr fun u hu ↦ (h u hu).symm) g

end MatterSites

end YangMills

end LGT

end
