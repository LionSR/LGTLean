/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.Digital.Plaquette

/-!
# The gauge–matter interaction through a stator

The source gives a second realization of the gauge–matter step, which never lets the link
interact with the matter: a group-element stator of the link and a control is created, the
control interacts with the matter, the fermions tunnel, the control interacts with the matter
again, and the stator is undone (lines 688–697). The control holds a copy `|g̃⟩` of the group
element of the link, so the interaction `𝒰̃_W = Σ_h |h̃⟩⟨h̃| ⊗ θ_h` of the control with the matter
acts on the stator as the interaction `𝒰_W = Σ_g |g⟩⟨g| ⊗ θ_g` of the link with the matter:
`𝒰̃_W S = S 𝒰_W` (`LGT.Digital.ancillaCtrl_mul_stator`). Hence
`𝒰_e† 𝒰̃_W 𝒰_t 𝒰̃_W† 𝒰_e |ψ⟩|in⟩ = |in⟩ ⊗ 𝒰_W 𝒰_t 𝒰_W† |ψ⟩`
(`LGT.Digital.stator_gaugeMatter_sequence`), and `𝒰_W 𝒰_t 𝒰_W†` is `W_{eh}` by
`LGT.GaugeSystem.parallelGaugeMatter_evolution`.

The system is `X × M`: configurations `x : X` of the links, of which the stator reads the
group element `c x` (for one link `e`, `c g = g e`), and a basis `M` of the matter. The
operators `θ_g` of the matter are an arbitrary family `f : G → Matrix M M 𝕜`; the free
tunnelling `T` acts on the matter only. The interaction `𝒰_W` is `Σ_g P_g (1 ⊗ θ_g)` with the
projections `P_g = Σ_{c x = g} |x⟩⟨x| ⊗ 1`, the form `LGT.Digital.ctrlUnit` of
`LGT.GaugeSystem.gaugeMatterUnit`.

Source: Zohar, Farace, Reznik and Cirac, arXiv:1607.08121, `DigSimLong_Final.tex`,
lines 688–697, with the group element stator of lines 501–520.

**Scope restriction (finite groups):** `G` is finite and the spaces are finite-dimensional, as
in `LGTLean.Reduction.Digital.Plaquette`. Documented in
`docs/paper-gaps/zfrc16_stator_plaquette.tex`.

## Main definitions

* `LGT.Digital.linkMatterCtrl` — `𝒰_W = Σ_g |g⟩⟨g| ⊗ θ_g`, the link controlling the matter.
* `LGT.Digital.ancillaCtrl` — `𝒰̃_W = Σ_h |h̃⟩⟨h̃| ⊗ θ_h`, the control controlling the matter.

## Main results

* `LGT.Digital.linkMatterCtrl_eq_sum`, `LGT.Digital.linkMatterCtrl_mul` — `𝒰_W` as a controlled
  operation, and the product of two of them.
* `LGT.Digital.ancillaCtrl_mul_stator` — `𝒰̃_W S = S 𝒰_W`.
* `LGT.Digital.stator_gaugeMatter_sequence` — the sequence of lines 688–697.
-/

open Matrix
open scoped Kronecker

noncomputable section

namespace LGT

namespace Digital

variable {𝕜 G X M : Type*} [CommRing 𝕜] [Group G] [DecidableEq G] [Fintype G] [Fintype X]
  [DecidableEq X] [Fintype M] [DecidableEq M]

variable (𝕜) in
/-- **The interaction of the links with the matter**, `𝒰_W = Σ_g P_g ⊗ f(g)` with the projection
`P_g = Σ_{c x = g} |x⟩⟨x|` onto the configurations whose controlling group element is `g`: on
`|x⟩|μ⟩` it acts as `f(c x)` on the matter. Source: arXiv:1607.08121, lines 623–627. -/
def linkMatterCtrl (c : X → G) (f : G → Matrix M M 𝕜) : Matrix (X × M) (X × M) 𝕜 :=
  ∑ g, diagonal (fun x ↦ if c x = g then 1 else 0) ⊗ₖ f g

omit [Group G] [Fintype X] [Fintype M] [DecidableEq M] in
theorem linkMatterCtrl_apply (c : X → G) (f : G → Matrix M M 𝕜) (p q : X × M) :
    linkMatterCtrl 𝕜 c f p q = if p.1 = q.1 then f (c q.1) p.2 q.2 else 0 := by
  simp only [linkMatterCtrl, Matrix.sum_apply, kroneckerMap_apply, diagonal_apply]
  by_cases h : p.1 = q.1
  · simp [h]
  · simp [h]

omit [Group G] in
/-- `𝒰_W = Σ_g P_g (1 ⊗ f(g))` with `P_g = Σ_{c x = g} |x⟩⟨x| ⊗ 1`: the form
`LGT.Digital.ctrlUnit` of the gauge–matter interaction. -/
theorem linkMatterCtrl_eq_sum (c : X → G) (f : G → Matrix M M 𝕜) :
    linkMatterCtrl 𝕜 c f = ∑ g, (diagonal (fun x ↦ if c x = g then 1 else 0) ⊗ₖ 1) *
      ((1 : Matrix X X 𝕜) ⊗ₖ f g) := by
  simp only [linkMatterCtrl, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]

omit [Group G] [DecidableEq M] in
/-- The interactions compose as the operators of the matter: `𝒰_W(f) 𝒰_W(f') = 𝒰_W(f f')`; in
particular `𝒰_W(θ⁻¹)` is the inverse of `𝒰_W(θ)`. -/
theorem linkMatterCtrl_mul (c : X → G) (f f' : G → Matrix M M 𝕜) :
    linkMatterCtrl 𝕜 c f * linkMatterCtrl 𝕜 c f' = linkMatterCtrl 𝕜 c (f * f') := by
  ext ⟨x, μ⟩ ⟨x', μ'⟩
  simp only [Matrix.mul_apply, linkMatterCtrl_apply, Fintype.sum_prod_type, ite_mul, zero_mul,
    Pi.mul_apply]
  by_cases hx : x = x'
  · subst hx
    simp
  · simp only [hx, ite_false]
    exact Finset.sum_eq_zero fun y _ ↦ Finset.sum_eq_zero fun ν _ ↦ by
      by_cases hy : x = y
      · subst hy
        simp [hx]
      · simp [hy]

variable (X) in
/-- **The interaction of the control with the matter**, `𝒰̃_W = Σ_h f(h) ⊗ |h̃⟩⟨h̃|` on the system
`X × M` and the control `G`: on `|x⟩|μ⟩|h̃⟩` it acts as `f(h)` on the matter. Source:
arXiv:1607.08121, lines 688–690. -/
def ancillaCtrl (f : G → Matrix M M 𝕜) : Matrix ((X × M) × G) ((X × M) × G) 𝕜 :=
  ∑ h, ((1 : Matrix X X 𝕜) ⊗ₖ f h) ⊗ₖ diagonal (Pi.single h 1)

omit [Group G] [Fintype X] [Fintype M] [DecidableEq M] in
theorem ancillaCtrl_apply (f : G → Matrix M M 𝕜) (p q : (X × M) × G) :
    ancillaCtrl X f p q = if p.1.1 = q.1.1 ∧ p.2 = q.2 then f q.2 p.1.2 q.1.2 else 0 := by
  simp only [ancillaCtrl, Matrix.sum_apply, kroneckerMap_apply, diagonal_apply, Matrix.one_apply,
    Pi.single_apply]
  by_cases h₁ : p.1.1 = q.1.1 <;> by_cases h₂ : p.2 = q.2
  · simp [h₁, h₂]
  · simp [h₁, h₂]
  · simp [h₁, h₂]
  · simp [h₁, h₂]

/-- **The control acts on the stator as the link**: for the group-element stator
`S |x⟩|μ⟩ = |x⟩|μ⟩|c(x)~⟩`, `𝒰̃_W S = S 𝒰_W`. Source: arXiv:1607.08121, lines 688–697. -/
theorem ancillaCtrl_mul_stator (c : X → G) (f : G → Matrix M M 𝕜) :
    ancillaCtrl X f * stator (ctrlMul 𝕜 fun p : X × M ↦ c p.1) (Pi.single 1 1) =
      stator (ctrlMul 𝕜 fun p : X × M ↦ c p.1) (Pi.single 1 1) * linkMatterCtrl 𝕜 c f := by
  rw [stator_ctrlMul]
  ext ⟨⟨x, μ⟩, h⟩ ⟨x', μ'⟩
  simp only [Matrix.mul_apply, ancillaCtrl_apply, linkMatterCtrl_apply, of_apply,
    Fintype.sum_prod_type, Prod.mk.injEq]
  simp only [ite_and, ite_mul, mul_ite, one_mul, mul_one, zero_mul, mul_zero, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]

/-- An operator of the matter commutes with a translation of the control controlled by the
links. -/
theorem one_kronecker_kronecker_one_mul_ctrlMul (c : X → G) (T : Matrix M M 𝕜) :
    ((1 : Matrix X X 𝕜) ⊗ₖ T) ⊗ₖ (1 : Matrix G G 𝕜) * ctrlMul 𝕜 (fun p : X × M ↦ c p.1) =
      ctrlMul 𝕜 (fun p : X × M ↦ c p.1) * ((1 : Matrix X X 𝕜) ⊗ₖ T) ⊗ₖ (1 : Matrix G G 𝕜) := by
  ext ⟨⟨x, μ⟩, h⟩ ⟨⟨x', μ'⟩, h'⟩
  simp only [Matrix.mul_apply, kroneckerMap_apply, Matrix.one_apply, ctrlMul_apply,
    Fintype.sum_prod_type, Prod.mk.injEq]
  by_cases hx : x = x'
  · subst hx
    simp only [ite_and, ite_mul, mul_ite, one_mul, mul_one, zero_mul, mul_zero,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
      Finset.sum_const_zero]
  · rw [Finset.sum_eq_zero fun y _ ↦ Finset.sum_eq_zero fun ν _ ↦
      Finset.sum_eq_zero fun k _ ↦ ?_, Finset.sum_eq_zero fun y _ ↦ Finset.sum_eq_zero fun ν _ ↦
      Finset.sum_eq_zero fun k _ ↦ ?_]
    · by_cases hy : x = y
      · subst hy
        simp [hx]
      · simp [hy]
    · by_cases hy : y = x' <;> simp [hy, hx]

/-- **The gauge–matter step through a stator** (arXiv:1607.08121, lines 688–697): creating the
group-element stator of the links with `𝒰_e`, letting the control interact with the matter by
`𝒰̃_W† = Σ_h |h̃⟩⟨h̃| ⊗ f(h)`, letting the matter evolve by `T`, interacting again by
`𝒰̃_W = Σ_h |h̃⟩⟨h̃| ⊗ f'(h)` and undoing the stator acts on `|ψ⟩|in⟩` as
`𝒰_W T 𝒰_W†` on the system, with the same `f'` and `f` controlled by the links, and returns the
control to `|in⟩ = |e⟩`. For `f = θ⁻¹`, `f' = θ` and `T = e^{-iH_tτ}` the right side is
`W_{eh}` (`LGT.GaugeSystem.parallelGaugeMatter_evolution`). -/
theorem stator_gaugeMatter_sequence (c : X → G) (T : Matrix M M 𝕜) (f f' : G → Matrix M M 𝕜) :
    ctrlMul 𝕜 (fun p : X × M ↦ (c p.1)⁻¹) * ancillaCtrl X f' *
        (((1 : Matrix X X 𝕜) ⊗ₖ T) ⊗ₖ (1 : Matrix G G 𝕜)) * ancillaCtrl X f *
        ctrlMul 𝕜 (fun p : X × M ↦ c p.1) * attachKet (Pi.single (1 : G) (1 : 𝕜)) =
      attachKet (Pi.single (1 : G) (1 : 𝕜)) *
        (linkMatterCtrl 𝕜 c f' * ((1 : Matrix X X 𝕜) ⊗ₖ T) * linkMatterCtrl 𝕜 c f) := by
  have hS := ancillaCtrl_mul_stator (𝕜 := 𝕜) (M := M) c
  have hT : ((1 : Matrix X X 𝕜) ⊗ₖ T) ⊗ₖ (1 : Matrix G G 𝕜) *
      stator (ctrlMul 𝕜 fun p : X × M ↦ c p.1) (Pi.single 1 1) =
        stator (ctrlMul 𝕜 fun p : X × M ↦ c p.1) (Pi.single 1 1) * ((1 : Matrix X X 𝕜) ⊗ₖ T) := by
    rw [stator, ← Matrix.mul_assoc, one_kronecker_kronecker_one_mul_ctrlMul, Matrix.mul_assoc,
      kronecker_one_mul_attachKet, Matrix.mul_assoc]
  have hU : ctrlMul 𝕜 (fun p : X × M ↦ (c p.1)⁻¹) * ctrlMul 𝕜 (fun p : X × M ↦ c p.1) = 1 := by
    rw [ctrlMul_mul]
    convert ctrlMul_one (𝕜 := 𝕜) (G := G) (X := X × M)
    funext p
    simp
  simp only [Matrix.mul_assoc]
  rw [← stator, hS, ← Matrix.mul_assoc _ (stator _ _), hT, Matrix.mul_assoc (stator _ _),
    ← Matrix.mul_assoc (ancillaCtrl X f'), hS, stator]
  simp only [← Matrix.mul_assoc]
  rw [hU, Matrix.one_mul]

end Digital

end LGT
