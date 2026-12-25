/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.FluxTruncation
import LGTLean.Gauge.FluxTube
import LGTLean.Gauge.StringEnergy
import LGTLean.Net.BasisL2
import LGTLean.Net.Charge

/-!
# The charge of a Wilson line on a link

Let a gauge system with untruncated links act on a space `M` with a basis `b` in which `U⁻¹ = U†`
(`LGT.GaugeSystem.IsUnitary`). The Wilson line `W(p)` of a path is a unitary matrix of operators, so
that every entry is a contraction (`LGT.GaugeSystem.IsUnitary.isL2Bounded_wilsonLine`).

Let `N` be an operator of the link `l`, such as `2 L_z` for `SU(2)` or a weight of a Cartan
generator, for which the row `a` of `U_l` carries the charge `λ_a`: `[N, U_{ab}] = λ_a U_{ab}`. A
path that follows `l` at most once is cut at `l` into `p = q r`, such that every product
`W(q)_{ia} W(r)_{aj}` carries a charge that depends on the colour index `a` only
(`LGT.GaugeSystem.exists_append_hasCharge`). Every entry of a Wilson line, and every Wilson loop, is
therefore a sum of contractions of definite charge, their number independent of the length of the
path.

Source of the relation of the generators with the link variable: arXiv:1409.3085v2, `generators`,
lines 123–129.

## Main results

* `LGT.GaugeSystem.IsUnitary.isL2Bounded_wilsonLine`.
* `LGT.GaugeSystem.exists_append_hasCharge` — the cut of a path at a link.
* `LGT.GaugeSystem.isAdjoint_gauge` — gauge transformations are unitary.
-/

open Matrix ManyBody

noncomputable section

namespace LGT

namespace GaugeSystem

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {V E : Type*}
  {Λ : Lattice V E} {D : G →* Matrix n n ℂ} {AL : E → Type*} {AM : V → Type*} {X M : Type*}
  [AddCommGroup M] [Module ℂ M] {b : Module.Basis X ℂ M} [∀ e, Ring (AL e)]
  [∀ e, Algebra ℂ (AL e)] [∀ v, Ring (AM v)] [∀ v, Algebra ℂ (AM v)]
  (S : GaugeSystem Λ D AL AM (Module.End ℂ M))

/-! ### Gauge transformations -/

/-- **A gauge transformation is unitary**, if the translations of every link and the matter
transformations at every vertex are. -/
theorem isAdjoint_gauge [Fintype V] [Fintype E]
    (hl : ∀ e g, S.linkEmb e (S.linkAct e g) ∈ basisUnitary b)
    (hm : ∀ v g, S.matterEmb v (S.matterAct v g) ∈ basisUnitary b) (g : V → G) :
    IsAdjoint b (S.gauge g : Module.End ℂ M) (S.gauge g⁻¹ : (Module.End ℂ M)ˣ) := by
  rw [map_inv]
  refine coe_mem_basisUnitary.1 ?_
  rw [coe_gauge]
  exact mul_mem
    (Submonoid.noncommProd_mem _ _ _ (fun _ _ _ _ h ↦ S.linkUnitHom_pairwise h _ _)
      fun e _ ↦ hl e g)
    (Submonoid.noncommProd_mem _ _ _ (fun _ _ _ _ h ↦ S.matterUnitHom_pairwise h _ _)
      fun v _ ↦ hm v g)

/-! ### Wilson lines -/

variable {S} in
/-- **Every entry of a Wilson line is a contraction**, when the links are untruncated. -/
theorem IsUnitary.isL2Bounded_wilsonLine {τ : ∀ v, AM v} (h : S.IsUnitary τ b) {x y : V}
    (p : Λ.Path x y) (i j : n) : IsL2Bounded b (S.wilsonLine p i j) 1 :=
  isL2Bounded_entry (h.isAdjoint_wilsonLine p) (S.wilsonLine_reverse_mul h.link_invertible p) i j

/-! ### The charge of a Wilson line on a link -/

section Charge

variable [DecidableEq E] {l : E} {N : AL l} {w : n → ℤ}

/-- **The cut of a path at a link.** Let the row `a` of `U_l` carry the charge `w a` of an operator
`N` of the link `l`, and the column `a` of `U_l⁻¹` the charge `-w a`. A path `p` that follows no
link twice is a concatenation `p = q r` such that `W(q)_{ia} W(r)_{aj}` carries a charge `κ a`, for
all `i` and `j`; `|κ a| ≤ 1` if `|w a| ≤ 1`, and `κ = 0` if `p` does not follow `l`. -/
theorem exists_append_hasCharge
    (hU : ∀ a a', HasCharge (S.linkEmb l N) (w a : ℂ) (S.U l a a'))
    (hUrev : ∀ a a', HasCharge (S.linkEmb l N) (-w a' : ℂ) (S.Urev l a a'))
    (hw : ∀ a, |w a| ≤ 1) {x y : V} (p : Λ.Path x y) (hp : p.links.card = p.length) :
    ∃ (z : V) (q : Λ.Path x z) (r : Λ.Path z y) (κ : n → ℤ), p = q.append r ∧
      (∀ a, |κ a| ≤ 1) ∧ (l ∉ p.links → ∀ a, κ a = 0) ∧
        ∀ i a j, HasCharge (S.linkEmb l N) (κ a : ℂ) (S.wilsonLine q i a * S.wilsonLine r a j) := by
  induction p with
  | nil v =>
    refine ⟨v, .nil v, .nil v, 0, rfl, by simp, by simp, fun i a j ↦ ?_⟩
    have h : l ∉ (.nil v : Λ.Path v v).links := by simp [Lattice.Path.links]
    rw [Pi.zero_apply, Int.cast_zero]
    exact HasCharge.of_commute
      ((S.commute_linkEmb_wilsonLine N _ h i a).mul_right (S.commute_linkEmb_wilsonLine N _ h a j))
  | forward e p ih =>
    rw [Lattice.Path.links, Lattice.Path.length] at hp
    obtain ⟨he, hp⟩ := Lattice.Path.notMem_links_of_card p e hp
    by_cases hel : e = l
    · subst hel
      refine ⟨_, .nil _, .forward e p, w, rfl, hw, fun h ↦ (h (by
        simp [Lattice.Path.links])).elim, fun i a j ↦ ?_⟩
      rw [wilsonLine_nil, Matrix.one_apply]
      split_ifs
      · rw [one_mul, wilsonLine_forward, Matrix.mul_apply]
        refine HasCharge.sum _ fun k _ ↦ ?_
        have := (hU a k).mul (HasCharge.of_commute (S.commute_linkEmb_wilsonLine N p he k j))
        rwa [add_zero] at this
      · rw [zero_mul]
        exact HasCharge.zero
    · obtain ⟨z, q, r, κ, rfl, h1, h2, h3⟩ := ih hp
      refine ⟨z, .forward e q, r, κ, rfl, h1, fun h ↦ h2 fun h' ↦ h (by
        rw [Lattice.Path.links]; exact Finset.mem_insert_of_mem h'), fun i a j ↦ ?_⟩
      rw [wilsonLine_forward, Matrix.mul_apply, Finset.sum_mul]
      refine HasCharge.sum _ fun k _ ↦ ?_
      rw [mul_assoc]
      have := (HasCharge.of_commute (𝕜 := ℂ) (S.link_commute (Ne.symm hel) N
        ((S.link e).U i k))).mul (h3 k a j)
      rwa [zero_add] at this
  | backward e p ih =>
    rw [Lattice.Path.links, Lattice.Path.length] at hp
    obtain ⟨he, hp⟩ := Lattice.Path.notMem_links_of_card p e hp
    by_cases hel : e = l
    · subst hel
      refine ⟨_, .backward e (.nil _), p, fun a ↦ -w a, rfl, fun a ↦ by simpa using hw a,
        fun h ↦ (h (by simp [Lattice.Path.links])).elim, fun i a j ↦ ?_⟩
      rw [wilsonLine_backward, wilsonLine_nil, Matrix.mul_one]
      have := (hUrev i a).mul (HasCharge.of_commute (S.commute_linkEmb_wilsonLine N p he a j))
      rw [add_zero] at this
      push_cast
      exact this
    · obtain ⟨z, q, r, κ, rfl, h1, h2, h3⟩ := ih hp
      refine ⟨z, .backward e q, r, κ, rfl, h1, fun h ↦ h2 fun h' ↦ h (by
        rw [Lattice.Path.links]; exact Finset.mem_insert_of_mem h'), fun i a j ↦ ?_⟩
      rw [wilsonLine_backward, Matrix.mul_apply, Finset.sum_mul]
      refine HasCharge.sum _ fun k _ ↦ ?_
      rw [mul_assoc]
      have := (HasCharge.of_commute (𝕜 := ℂ) (S.link_commute (Ne.symm hel) N
        ((S.link e).Urev i k))).mul (h3 k a j)
      rwa [zero_add] at this

end Charge

end GaugeSystem

end LGT
