/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Gauge.PathNodup
import LGTLean.Gauge.WilsonWeights
import LGTLean.Models.YangMills.MassGap

/-!
# Transitions of a link to and from the state without flux

A cutoff is a finite set `s` of basis functions of a link, eigenfunctions of the electric energy
`E²` with the eigenvalues `ev`; the label `o` is that of the constant function, the link without
flux. The trace of the link variables along a closed path `p` has on the configurations of these
labels the matrix `cutoffLoop` (`CutoffHamiltonian.lean`).

If `p` visits every link at most once, then it acts on each of its links by one matrix element of
the defining representation, for which `E²` has the value `C`. Hence a transition that starts
without flux on a link of `p` ends with the energy `C` on this link. Since the magnetic term of a
plaquette is Hermitian, it can also bring a link to the state without flux only from the energy `C`.
The cutoff need not contain the defining representation: if it does not, there are no such
transitions.

## Main results

* `LGT.YangMills.cutoffLoop_ev_of_vacuum`: transitions from the state without flux.
* `LGT.YangMills.IsDressedCutoff.ev_of_cutoffInteraction_vacuum`: transitions to it.
-/

open Matrix ManyBody MeasureTheory LGT.RepFunctions

noncomputable section

namespace LGT.YangMills

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n]
  {D : G →* Matrix n n ℂ} {V E : Type*} [DecidableEq E] [Fintype E]
  {Λ : Lattice V E} {κ : Type} [DecidableEq κ] {b : Module.Basis κ ℂ (Space D)}
  {ev : κ → ℝ} {s : Finset κ} {o : s} {ι : Type*} [Fintype ι] {T : ι → lieAlgebra D}
  {C : ℝ} (hC : ∑ i, (T i).val * (T i).val = (C : ℂ) • 1)
  (hb : ∀ k, casimir T (b k) = (ev k : ℂ) • b k)
  (ho : ∃ r, b o = algebraMap ℂ (Space D) r)

omit [DecidableEq n] in
private theorem exists_ne_zero_of_trace {H I : Type*} [AddCommGroup H] [Module ℂ H]
    {b : Module.Basis I ℂ H} {M : Matrix n n (Module.End ℂ H)} {j k : I}
    (h : b.repr (M.trace (b k)) j ≠ 0) :
    ∃ i, b.repr (M i i (b k)) j ≠ 0 := by
  rw [Matrix.trace, LinearMap.sum_apply, map_sum, Finsupp.finsetSum_apply] at h
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨i, hi⟩

include hC hb ho in
/-- If a closed path visits every link at most once and its matrix element from the configuration
`y` to `z` is not zero, then a link `e` of the path without flux in `y` has the energy `C` of the
defining representation in `z`. -/
theorem cutoffLoop_ev_of_vacuum [Finite V] {x : V} {p : Λ.Path x x}
    (hp : p.links.card = p.length) {z y : Config fun _ : E ↦ s}
    (hzy : cutoffLoop Λ b s p z y ≠ 0) {e : E} (he : e ∈ p.links) (hy : y e = o) :
    ev (z e) = C := by
  classical
  let := Fintype.ofFinite V
  have h0 : vacuumProj D (b o) = b o := by
    obtain ⟨r, hr⟩ := ho
    rw [hr, Algebra.algebraMap_eq_smul_one, map_smul, vacuumProj_one]
  have hs (u : Module.End ℂ (Space D))
      (hu : casimir T * u * vacuumProj D = (C : ℂ) • (u * vacuumProj D))
      (k j : κ) (hkj : b.repr (u (b k)) j ≠ 0) (hk : k = o.val) : ev j = C := by
    have h := LinearMap.congr_fun hu (b o)
    rw [mul_apply_eq_comp, mul_apply_eq_comp, LinearMap.smul_apply, mul_apply_eq_comp, h0] at h
    subst k
    have h' := repr_apply_of_eigenbasis b hb (u (b o)) j
    rw [h, map_smul, Finsupp.smul_apply, smul_eq_mul] at h'
    exact Complex.ofReal_injective (mul_right_cancel₀ hkj h'.symm)
  rw [cutoffLoop_apply Λ b s (noMatter V D) (noMatterBasis V) p (fun _ ↦ ())] at hzy
  rw [GaugeSystem.wilsonLoop] at hzy
  obtain ⟨a, ha⟩ := exists_ne_zero_of_trace hzy
  have h := GaugeSystem.repr_wilsonLine_ne_zero (Λ := Λ) (bM := noMatterBasis V)
    (matter := noMatter V D) (bL := fun _ : E ↦ b) (link := fun _ ↦ gaugeLink D)
    (near := fun _ j k ↦ k = o.val → ev j = C)
    (fun _ i j ↦ hs _ (casimir_mul_linkU_mul_vacuumProj hC i j))
    (fun _ i j ↦ hs _ (casimir_mul_linkUrev_mul_vacuumProj hC i j))
    p (Lattice.Path.nodup_linkList_of_card hp) a a _ _ ha
  rw [p.links_eq_toFinset_linkList, List.mem_toFinset] at he
  exact h.2.2 e he (congrArg Subtype.val hy)

variable [Fintype V] [TopologicalSpace G] [CompactSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [IsProbabilityMeasure μ]
  {hD : Continuous D} {hU : ∀ g, D g ∈ unitaryGroup n ℂ} {P : Type*} [Fintype P]
  {a : E → ℝ} {β : P → ℂ} {plaq : P → Σ x : V, Λ.Path x x} {δ E₁ : ℝ}
  {F : Submodule ℂ (Space D)} {S : (CutoffMatrix E s)ˣ}

namespace IsDressedCutoff

variable (hd : IsDressedCutoff Λ T μ hD hU a plaq β δ F b ev s o S E₁)
  {i : P} (hp : (plaq i).2.links.card = (plaq i).2.length)

include hd hC hp

/-- If the matrix element of the magnetic term of a plaquette from `y` to `z` is not zero, and a
link `e` of the plaquette is without flux in `z`, then it has the energy `C` of the defining
representation in `y`. -/
theorem ev_of_cutoffInteraction_vacuum {z y : Config fun _ : E ↦ s}
    (hzy : (cutoffInteraction Λ b s plaq β).term i z y ≠ 0) {e : E}
    (he : e ∈ (plaq i).2.links) (hz : z e = o) : ev (y e) = C := by
  let A := (cutoffInteraction Λ b s plaq β).term i
  have hA : Aᴴ = A := by
    simp only [A, cutoffInteraction]
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul, star_star,
      ← conjTranspose_cutoffLoop Λ s μ hD hU hd.isAdaptedBasis.haarInner_eq,
      Matrix.conjTranspose_conjTranspose, add_comm]
  have hyz : A y z ≠ 0 := by
    rw [← hA, Matrix.conjTranspose_apply]
    exact star_ne_zero.mpr hzy
  have hconst := hd.constant o ((hd.vacuum o).mpr rfl)
  by_contra hne
  exact hyz (by
    have hn : cutoffLoop Λ b s (plaq i).2 y z = 0 := by
      by_contra h'
      exact hne (cutoffLoop_ev_of_vacuum hC hd.isAdaptedBasis.casimir_eq hconst hp h' he hz)
    have hr : cutoffLoop Λ b s (plaq i).2.reverse y z = 0 := by
      by_contra h'
      exact hne (cutoffLoop_ev_of_vacuum hC hd.isAdaptedBasis.casimir_eq hconst
        (by rw [Lattice.Path.links_reverse, Lattice.Path.length_reverse]; exact hp)
        h' (by rw [Lattice.Path.links_reverse]; exact he) hz)
    simp [A, cutoffInteraction, hn, hr])

end IsDressedCutoff

end LGT.YangMills
