/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SiteContraction
import LGTLean.Reduction.LocalTail

/-!
# Local interactions from products of operators on single sites

Let `X` be an operator of the finitely supported functions of the configurations of finitely many
sites, with the adjoint `X'`. If both are sums of at most `N` products of contractions over the
sites in `S`, have norm at most `C`, and raise the height of every site by at most one
(`LGT.LocalCutoff.IsSiteTerm`), the bounded operator of `z X + z̄ X'` satisfies the conditions on a
term of a local interaction (`LGT.LocalCutoff.isLocalInteraction_hermitianTerm`): it belongs to the
operators of the sites in `S`, is self-adjoint, has norm at most `2 C |z|`, raises the height of
every site by at most one, and is a sum of at most `2 N` products
(`LGT.LocalCutoff.IsSiteTerm.hasSiteProducts`).

The file mentions no gauge theory and belongs in QICLean.
-/

open ManyBody LGT.FluxTail
open scoped lp

noncomputable section

namespace LGT

namespace LocalCutoff

variable {𝔼 κ : Type*} [Fintype 𝔼]

/-- **A term made of operators on single sites**: `X'` is the adjoint of `X`, both have norm at most
`C`, raise the heights by at most one, and are sums of at most `N` products of contractions over the
sites in `S`. -/
structure IsSiteTerm (f : κ → ℕ) (S : Finset 𝔼) (X X' : Module.End ℂ ((𝔼 → κ) →₀ ℂ)) (C : ℝ)
    (N : ℕ) : Prop where
  /-- The adjoint. -/
  isAdjoint : IsAdjoint (configBasisL2 𝔼 κ) X X'
  /-- The bound of the norm is not negative. -/
  nonneg : 0 ≤ C
  /-- The norm. -/
  isL2Bounded : IsL2Bounded (configBasisL2 𝔼 κ) X C
  /-- The products. -/
  products : IsProductSum S X N
  /-- The products of the adjoint. -/
  products_adjoint : IsProductSum S X' N
  /-- The heights. -/
  raisesBy : ∀ s, RaisesBy (configBasisL2 𝔼 κ) (fun k ↦ f (k s)) 1 X
  /-- The heights, for the adjoint. -/
  raisesBy_adjoint : ∀ s, RaisesBy (configBasisL2 𝔼 κ) (fun k ↦ f (k s)) 1 X'

/-- The bounded operator of `z X + z̄ X'`. -/
def hermitianTerm (z : ℂ) (X X' : Module.End ℂ ((𝔼 → κ) →₀ ℂ)) : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ :=
  extendL2 (configBasisL2 𝔼 κ) (z • X + star z • X')

namespace IsSiteTerm

variable {f : κ → ℕ} {S : Finset 𝔼} {X X' : Module.End ℂ ((𝔼 → κ) →₀ ℂ)} {C : ℝ} {N : ℕ}
  (h : IsSiteTerm f S X X' C N) (z : ℂ)

include h

theorem mono {C' : ℝ} {N' : ℕ} (hC : C ≤ C') (hN : N ≤ N') : IsSiteTerm f S X X' C' N' :=
  { h with
    nonneg := h.nonneg.trans hC
    isL2Bounded := h.isL2Bounded.mono hC
    products := h.products.mono subset_rfl hN
    products_adjoint := h.products_adjoint.mono subset_rfl hN }

theorem isL2Bounded_adjoint : IsL2Bounded (configBasisL2 𝔼 κ) X' C :=
  h.isL2Bounded.adjoint h.nonneg h.isAdjoint

theorem isL2Bounded_smul_add :
    IsL2Bounded (configBasisL2 𝔼 κ) (z • X + star z • X') (2 * C * ‖z‖) :=
  ((h.isL2Bounded.smul z).add (h.isL2Bounded_adjoint.smul (star z))).mono
    (by rw [norm_star]; linarith)

/-- The term is a sum of at most `2 N` products. -/
theorem hasSiteProducts : HasSiteProducts S (hermitianTerm z X X') ‖z‖ (2 * N) := by
  rw [hermitianTerm, extendL2_add (h.isL2Bounded.smul z) (h.isL2Bounded_adjoint.smul (star z)),
    two_mul]
  have h1 := h.products_adjoint.hasSiteProducts_smul (star z)
  rw [norm_star] at h1
  exact (h.products.hasSiteProducts_smul z).add h1

theorem isSelfAdjoint : IsSelfAdjoint (hermitianTerm z X X') := by
  have h1 := (h.isAdjoint.smul z).add (h.isAdjoint.symm.smul (star z))
  rw [star_star, add_comm (star z • X')] at h1
  exact adjoint_extendL2 (mul_nonneg (mul_nonneg zero_le_two h.nonneg) (norm_nonneg z))
    (h.isL2Bounded_smul_add z) h1

theorem norm_le : ‖hermitianTerm z X X'‖ ≤ 2 * C * ‖z‖ :=
  norm_extendL2_le (mul_nonneg (mul_nonneg zero_le_two h.nonneg) (norm_nonneg z))
    (h.isL2Bounded_smul_add z)

/-- The term raises the height of every site by at most one. -/
theorem raises (s : 𝔼) (M : ℕ) (ψ : ConfigL2 𝔼 κ) :
    cut {k : 𝔼 → κ | M < f (k s)} (hermitianTerm z X X' (cut {k | f (k s) < M} ψ)) = 0 := by
  have h1 := ((h.raisesBy s).smul z).add ((h.raisesBy_adjoint s).smul (star z))
  have h2 : hermitianTerm z X X' (cut {k | f (k s) < M} ψ) ∈
      cutoffSpace fun k : 𝔼 → κ ↦ f (k s) ≤ M :=
    extendL2_mem_cutoffSpace (p := fun k ↦ f (k s) < M) (h.isL2Bounded_smul_add z)
      (fun k hk j hj ↦ (h1 k j hj).trans hk) (mem_cutoffSpace.2 fun k hk ↦ cut_apply_of_notMem hk ψ)
  refine lp.ext (funext fun k ↦ ?_)
  by_cases hk : k ∈ {k : 𝔼 → κ | M < f (k s)}
  · rw [cut_apply_of_mem hk]
    exact mem_cutoffSpace.1 h2 k (not_le.2 hk)
  · rw [cut_apply_of_notMem hk]
    rfl

end IsSiteTerm

/-- **A local interaction from operators on single sites.** -/
theorem isLocalInteraction_hermitianTerm [DecidableEq 𝔼] {P : Type*} [Fintype P] {f : κ → ℕ}
    {S : P → Finset 𝔼}
    {X X' : P → Module.End ℂ ((𝔼 → κ) →₀ ℂ)} {C : ℝ} {N : P → ℕ} {z : P → ℂ} {B : ℝ} {n : ℕ}
    (h : ∀ p, IsSiteTerm f (S p) (X p) (X' p) C (N p)) (hz : ∀ p, ‖z p‖ ≤ B)
    (hn : ∀ s, (Finset.univ.filter fun p ↦ s ∈ S p).card ≤ n) :
    IsLocalInteraction (fun p ↦ hermitianTerm (z p) (X p) (X' p)) S f (2 * C * B) n where
  mem p := ((h p).hasSiteProducts (z p)).mem_region
  isSelfAdjoint p := (h p).isSelfAdjoint (z p)
  norm_le p := ((h p).norm_le (z p)).trans
    (mul_le_mul_of_nonneg_left (hz p) (mul_nonneg zero_le_two (h p).nonneg))
  card_le := hn
  raises p := (h p).raises (z p)

end LocalCutoff

end LGT

end
