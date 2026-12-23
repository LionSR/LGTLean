/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SymmetricBasis
import LGTLean.Realization.RepresentativeFunctionsHaar
import Mathlib.LinearAlgebra.FreeAlgebra
import Mathlib.RingTheory.Finiteness.Bilinear

/-!
# The spectral decomposition of the electric energy of a link

Every representative function of a matrix group lies in a finite-dimensional space invariant under
all electric field operators (`LGT.RepFunctions.exists_finiteDimensional_leftGen`): products of `k`
matrix entries go to products of `k` matrix entries. The space of representative functions has
countable dimension (`LGT.RepFunctions.rank_space_le`). Hence, for a compact group, the electric
energy `E² = Σ_a E_a²` has an algebraic basis of eigenfunctions with real eigenvalues that is
orthonormal in `L²(G)` (`LGT.RepFunctions.exists_haar_eigenbasis`), the algebraic part of the
Peter–Weyl decomposition. No limits are involved: every wave function is a finite combination of
the eigenfunctions.

Source: the representation basis of Zohar and Burrello, arXiv:1409.3085v2, lines 92–110.
-/

open Matrix ManyBody MeasureTheory

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LGT

namespace RepFunctions

section Finite

variable {𝕜 : Type*} [Field 𝕜] {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n]
  {D : G →* Matrix n n 𝕜}

/-- **The electric field is locally finite**: every representative function lies in a
finite-dimensional space invariant under all left electric fields. -/
theorem exists_finiteDimensional_leftGen (f : Space D) :
    ∃ W : Submodule 𝕜 (Space D), FiniteDimensional 𝕜 W ∧ f ∈ W ∧
      ∀ X, ∀ h ∈ W, leftGen D X h ∈ W := by
  have hspan : ∀ s : Set (Space D), s.Finite → (∀ X, ∀ h ∈ s, leftGen D X h ∈ Submodule.span 𝕜 s) →
      ∀ X, ∀ h ∈ Submodule.span 𝕜 s, leftGen D X h ∈ Submodule.span 𝕜 s := by
    intro s _ hs X h hh
    have h1 : Submodule.span 𝕜 s ≤ (Submodule.span 𝕜 s).comap (leftGen D X) :=
      Submodule.span_le.2 fun h hh ↦ hs X h hh
    exact h1 hh
  induction f using induction with
  | coeff a b =>
    have hfin := Set.finite_range fun c ↦ coeff D c b
    refine ⟨Submodule.span 𝕜 (Set.range fun c ↦ coeff D c b),
      FiniteDimensional.span_of_finite 𝕜 hfin, Submodule.subset_span ⟨a, rfl⟩, hspan _ hfin ?_⟩
    rintro X _ ⟨c, rfl⟩
    dsimp only
    rw [leftGen_coeff]
    exact Submodule.neg_mem _ (Submodule.sum_mem _ fun d _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨d, rfl⟩))
  | coeffInv a b =>
    have hfin := Set.finite_range fun c ↦ coeffInv D a c
    refine ⟨Submodule.span 𝕜 (Set.range fun c ↦ coeffInv D a c),
      FiniteDimensional.span_of_finite 𝕜 hfin, Submodule.subset_span ⟨b, rfl⟩, hspan _ hfin ?_⟩
    rintro X _ ⟨c, rfl⟩
    dsimp only
    rw [leftGen_coeffInv]
    exact Submodule.sum_mem _ fun d _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨d, rfl⟩)
  | algebraMap r =>
    refine ⟨Submodule.span 𝕜 {algebraMap 𝕜 (Space D) r},
      FiniteDimensional.span_of_finite 𝕜 (Set.finite_singleton _),
      Submodule.subset_span rfl, hspan _ (Set.finite_singleton _) ?_⟩
    rintro X _ rfl
    rw [leftGen_algebraMap]
    exact Submodule.zero_mem _
  | add f f' hf hf' =>
    obtain ⟨W, hW, hfW, hWi⟩ := hf
    obtain ⟨W', hW', hfW', hWi'⟩ := hf'
    refine ⟨W ⊔ W', inferInstance, Submodule.add_mem_sup hfW hfW', fun X h hh ↦ ?_⟩
    obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.1 hh
    rw [map_add]
    exact Submodule.add_mem_sup (hWi X x hx) (hWi' X y hy)
  | mul f f' hf hf' =>
    obtain ⟨W, hW, hfW, hWi⟩ := hf
    obtain ⟨W', hW', hfW', hWi'⟩ := hf'
    refine ⟨W * W', ?_, Submodule.mul_mem_mul hfW hfW', fun X h hh ↦ ?_⟩
    · exact Module.Finite.iff_fg.2 ((Module.Finite.iff_fg.1 hW).mul (Module.Finite.iff_fg.1 hW'))
    · refine Submodule.mul_induction_on hh (fun x hx y hy ↦ ?_) fun x y hx hy ↦ ?_
      · rw [leftGen_mul, mul_comm y]
        exact add_mem (Submodule.mul_mem_mul hx (hWi' X y hy))
          (Submodule.mul_mem_mul (hWi X x hx) hy)
      · rw [map_add]
        exact add_mem hx hy

variable (D) in
/-- The representative functions have countable dimension. -/
theorem rank_space_le : Module.rank 𝕜 (Space D) ≤ Cardinal.aleph0 := by
  refine (Algebra.rank_adjoin_le _).trans (max_le ?_ le_rfl)
  exact Cardinal.mk_le_aleph0_iff.2 (((Set.finite_range _).union (Set.finite_range _)).countable)

end Finite

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] (μ : Measure G) [IsFiniteMeasure μ] (hD : Continuous D)
  (hU : ∀ g, D g ∈ unitaryGroup n ℂ)

/-- The electric energy is symmetric. -/
theorem haarInner_casimir_comm [μ.IsMulLeftInvariant] {ι : Type*} [Fintype ι]
    {T : ι → lieAlgebra D} (hT : ∀ a, (T a).1.IsHermitian)
    (h : ∀ a, ∃ γ, IsOneParameter D (T a).1 γ) (f f' : Space D) :
    haarInner μ hD hU (casimir T f) f' = haarInner μ hD hU f (casimir T f') := by
  have h1 : ∀ f f', haarInner μ hD hU f (casimir T f') =
      ∑ a, haarInner μ hD hU (leftGen D (T a) f) (leftGen D (T a) f') := fun f f' ↦ by
    rw [casimir_apply, haarInner_sum_right]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    obtain ⟨γ, hγ⟩ := h a
    exact (haarInner_leftGen μ hD hU (hT a) hγ f _).symm
  rw [← star_haarInner, h1, h1, star_sum]
  exact Finset.sum_congr rfl fun a _ ↦ star_haarInner μ hD hU _ _

/-- **The spectral decomposition of the electric energy of a link**: the representative functions
have an algebraic basis, orthonormal in `L²(G)`, of eigenfunctions of `E²` with real
eigenvalues. -/
theorem exists_haar_eigenbasis [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] {ι : Type*} [Fintype ι]
    {T : ι → lieAlgebra D} (hT : ∀ a, (T a).1.IsHermitian)
    (h : ∀ a, ∃ γ, IsOneParameter D (T a).1 γ) :
    ∃ (κ : Type) (b : Module.Basis κ ℂ (Space D)) (ev : κ → ℝ),
      (∀ f f', haarInner μ hD hU f f' = basisInner b f f') ∧
        ∀ k, casimir T (b k) = (ev k : ℂ) • b k := by
  classical
  let core := haarCore μ hD hU
  let _ : NormedAddCommGroup (Space D) := core.toNormedAddCommGroup
  let _ : InnerProductSpace ℂ (Space D) := InnerProductSpace.ofCore core.toCore
  obtain ⟨κ, b, ev, hb, hev⟩ := exists_orthonormal_eigenbasis (T := casimir T) (rank_space_le D)
    (fun f f' ↦ haarInner_casimir_comm μ hD hU hT h f f') fun f ↦ by
      obtain ⟨W, hW, hf, hi⟩ := exists_finiteDimensional_leftGen f
      refine ⟨W, hW, hf, fun g hg ↦ ?_⟩
      rw [casimir_apply]
      exact W.sum_mem fun a _ ↦ hi _ _ (hi _ _ hg)
  refine ⟨κ, b, ev, fun f f' ↦ ?_, hev⟩
  have := eq_basisInner b (B := innerₛₗ ℂ) fun i j ↦ by
    simpa using orthonormal_iff_ite.1 hb i j
  exact LinearMap.congr_fun (LinearMap.congr_fun this f) f'

end RepFunctions

end LGT

end
