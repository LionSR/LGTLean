/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ApproximateEigenvector
import LGTLean.Net.InvariantSector
import LGTLean.Net.IsolatedLevels
import LGTLean.Reduction.LimitVectors

/-!
# The spectrum of the generator on a preserved subspace

Let `V t = e^{itH}` be a strongly continuous unitary group and `M` a closed subspace that every
`V t` preserves. Approximate eigenvectors of `H` in `M` give points of the spectrum of the
restriction of `H` to `M` (`LGT.mem_spectrumSet_restrict_of_approx`), and a lower bound for
`‖(H - e) x‖`, `x ∈ M`, excludes `e` (`LGT.notMem_spectrumSet_restrict`). The lower bound may come
from finite systems that converge to `H` (`LGT.notMem_spectrumSet_restrict_of_finite_volumes`).
-/

open Filter ManyBody Topology

noncomputable section

namespace LGT

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  {V : UnitaryFlow K} {M : Submodule ℂ K} [CompleteSpace M]

/-- **Approximate eigenvectors in a preserved subspace** give a point of the spectrum of the
restriction. -/
theorem mem_spectrumSet_restrict_of_approx (hM : V.Preserves M) {z : ℂ}
    (h : ∀ ε > 0, ∃ u w, (u, w) ∈ V.generator.graph ∧ u ∈ M ∧ u ≠ 0 ∧ ‖w - z • u‖ ≤ ε * ‖u‖) :
    z ∈ spectrumSet (V.restrict hM).generator := by
  refine mem_spectrumSet_of_approx (V.restrict hM).isSelfAdjoint_generator.isClosed fun ε hε ↦ ?_
  obtain ⟨u, w, h1, hu, h2, h3⟩ := h ε hε
  have hw := hM.snd_mem_of_mem_graph
    (completeSpace_coe_iff_isComplete.1 inferInstance).isClosed h1 hu
  exact ⟨⟨u, hu⟩, ⟨w, hw⟩, (UnitaryFlow.mem_generator_graph_restrict hM).2 h1,
    fun h ↦ h2 (congrArg Subtype.val h), h3⟩

/-- **A lower bound on a preserved subspace** excludes a real number from the spectrum of the
restriction. -/
theorem notMem_spectrumSet_restrict (hM : V.Preserves M) {e δ : ℝ} (hδ : 0 < δ)
    (h : ∀ x y, (x, y) ∈ V.generator.graph → x ∈ M → δ * ‖x‖ ≤ ‖y - (e : ℂ) • x‖) :
    (e : ℂ) ∉ spectrumSet (V.restrict hM).generator := by
  have h' : ∀ x y, (x, y) ∈ (V.restrict hM).generator.graph → δ * ‖x‖ ≤ ‖y - (e : ℂ) • x‖ :=
    fun x y hxy ↦ h x y ((UnitaryFlow.mem_generator_graph_restrict hM).1 hxy) x.property
  refine notMem_spectrumSet_of_le (V.restrict hM).isSelfAdjoint_generator hδ h' ?_
  rwa [Complex.conj_ofReal]

/-- **A gap of finite systems passes to a preserved subspace in infinite volume.** Let
`δ ‖w‖ ≤ ‖A_i w‖` for the vectors `w` of subspaces `F_i` of finite systems that the resolvents of
`A_i` preserve, for all large `i`. If the finite systems converge to `H - e`, with a common core of
local vectors, and every vector of `M` is approximated by local vectors close to `F_i`, then `e` is
not in the spectrum of the restriction of `H` to `M`. -/
theorem notMem_spectrumSet_restrict_of_finite_volumes [CompleteSpace K] (hM : V.Preserves M)
    {I : Type*}
    {l : Filter I} [l.NeBot] {H : I → Type*} [∀ i, NormedAddCommGroup (H i)]
    [∀ i, InnerProductSpace ℂ (H i)] [∀ i, CompleteSpace (H i)] {𝒜 : Type*} [AddCommGroup 𝒜]
    [Module ℂ 𝒜] {v : ∀ i, 𝒜 →ₗ[ℂ] H i} {u : 𝒜 →ₗ[ℂ] K} {A : ∀ i, H i →ₗ.[ℂ] H i}
    (hA : ∀ i, IsSelfAdjoint (A i)) {e δ : ℝ} (hδ : 0 < δ)
    (hu : ∀ X, Tendsto (fun i ↦ ‖v i X‖) l (𝓝 ‖u X‖))
    (hc : ∀ Y : 𝒜, ∀ ε > 0, ∃ O C : 𝒜, (u O, u C) ∈ (V.rotate e).generator.graph ∧
      ‖u C + (((1 : ℝ) : ℂ) * Complex.I) • u O - u Y‖ ≤ ε ∧
        ∀ᶠ i in l, (v i O, v i C) ∈ (A i).graph ∧
          ‖v i C + (((1 : ℝ) : ℂ) * Complex.I) • v i O - v i Y‖ ≤ ε)
    {F : ∀ i, Submodule ℂ (H i)}
    (hF : ∀ i, ∀ w ∈ F i, (hA i).resolventI one_ne_zero w ∈ F i)
    (hb : ∀ᶠ i in l, ∀ w y, (w, y) ∈ (A i).graph → w ∈ F i → δ * ‖w‖ ≤ ‖y‖)
    (hMl : ∀ x ∈ M, ∀ ε > 0, ∃ Y : 𝒜, ‖x - u Y‖ ≤ ε ∧
      ∀ᶠ i in l, ∃ w ∈ F i, ‖v i Y - w‖ ≤ ε) :
    (e : ℂ) ∉ spectrumSet (V.restrict hM).generator :=
  notMem_spectrumSet_restrict hM hδ fun _ _ hxy hx ↦
    le_norm_of_finite_volumes hA (V.rotate e).isSelfAdjoint_generator hu hc hF hδ.le hb hMl
      (UnitaryFlow.mem_generator_graph_rotate e hxy) hx
      (M.sub_mem (hM.snd_mem_of_mem_graph
        (completeSpace_coe_iff_isComplete.1 inferInstance).isClosed hxy hx) (M.smul_mem _ hx))

end LGT

end
