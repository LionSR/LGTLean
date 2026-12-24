/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.FluxTube
import LGTLean.Gauge.StringEnergy
import LGTLean.Net.BasisL2
import LGTLean.Net.Charge

/-!
# Wilson lines and fermions as contractions, and the charge they carry on a link

Let a gauge system act on a space `M` with a basis `b`, and let `U⁻¹ = U†` in the inner product of
`b`, entry by entry: `(U⁻¹)_{ij}` is the adjoint of `U_{ji}`. For untruncated links the Wilson line
`W(p)` of a path is a unitary matrix of operators, so that every entry is a contraction
(`LGT.GaugeSystem.isBoundedBy_wilsonLine`), with the adjoint `W(p)_{ij}† = W(p⁻¹)_{ji}`
(`LGT.GaugeSystem.isAdjoint_wilsonLine`). The global fermion operators are contractions by the
canonical anticommutation relations.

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

* `LGT.GaugeSystem.isAdjoint_wilsonLine`, `LGT.GaugeSystem.isBoundedBy_wilsonLine`.
* `LGT.GaugeSystem.exists_append_hasCharge` — the cut of a path at a link.
* `LGT.GaugeSystem.isAdjoint_wilsonLoop`, `LGT.GaugeSystem.isAdjoint_fermionHopping` — reversing the
  path is the adjoint.
* `LGT.GaugeSystem.isAdjoint_jwCreation`, `LGT.GaugeSystem.isBoundedBy_jwCreation`,
  `LGT.GaugeSystem.isBoundedBy_jwAnnihilation` — the global fermions.
* `LGT.GaugeSystem.isBoundedBy_wilsonLoop`, `LGT.GaugeSystem.isBoundedBy_fermionHopping`.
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

section WilsonLine

variable (hadj : ∀ e i j, IsAdjoint b (S.Urev e i j) (S.U e j i))

include hadj

/-- **The adjoint of a Wilson line is the Wilson line of the reversed path**, entry by entry:
`W(p)_{ij}† = W(p⁻¹)_{ji}`. -/
theorem isAdjoint_wilsonLine : ∀ {x y : V} (p : Λ.Path x y) (i j : n),
    IsAdjoint b (S.wilsonLine p i j) (S.wilsonLine p.reverse j i)
  | _, _, .nil _, i, j => by
    rw [Lattice.Path.reverse_nil, wilsonLine_nil, one_apply, one_apply]
    by_cases h : i = j
    · simpa [h] using IsAdjoint.one
    · simpa [h, Ne.symm h] using IsAdjoint.zero
  | _, _, .forward e p, i, j => by
    rw [wilsonLine_reverse_forward, wilsonLine_forward, mul_apply, mul_apply]
    exact IsAdjoint.sum _ fun k _ ↦ (hadj e k i).symm.mul (isAdjoint_wilsonLine p k j)
  | _, _, .backward e p, i, j => by
    rw [wilsonLine_reverse_backward, wilsonLine_backward, mul_apply, mul_apply]
    exact IsAdjoint.sum _ fun k _ ↦ (hadj e i k).mul (isAdjoint_wilsonLine p k j)

/-- **Every entry of a Wilson line is a contraction**, when the links are untruncated. -/
theorem isBoundedBy_wilsonLine (hinv : ∀ e, (S.link e).IsInvertible) {x y : V} (p : Λ.Path x y)
    (i j : n) : IsBoundedBy b (S.wilsonLine p i j) 1 := by
  refine isBoundedBy_one_of_sum (A := fun k ↦ S.wilsonLine p k j)
    (A' := fun k ↦ S.wilsonLine p.reverse j k) (fun k ↦ S.isAdjoint_wilsonLine hadj p k j) ?_ i
  rw [← mul_apply, S.wilsonLine_reverse_mul hinv, one_apply_eq]

/-- **The adjoint of a Wilson loop is the Wilson loop of the reversed path.** -/
theorem isAdjoint_wilsonLoop {x : V} (p : Λ.Path x x) :
    IsAdjoint b (S.wilsonLoop p) (S.wilsonLoop p.reverse) :=
  IsAdjoint.sum _ fun i _ ↦ S.isAdjoint_wilsonLine hadj p i i

/-- A Wilson loop is bounded by the dimension of the representation, when the links are
untruncated. -/
theorem isBoundedBy_wilsonLoop (hinv : ∀ e, (S.link e).IsInvertible) {x : V} (p : Λ.Path x x) :
    IsBoundedBy b (S.wilsonLoop p) (Fintype.card n) := by
  have h := IsBoundedBy.sum Finset.univ (A := fun i ↦ S.wilsonLine p i i) (c := fun _ : n ↦ (1 : ℝ))
    fun i _ ↦ S.isBoundedBy_wilsonLine hadj hinv p i i
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h
  exact h

end WilsonLine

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
      rw [wilsonLine_nil, one_apply]
      split_ifs
      · rw [one_mul, wilsonLine_forward, mul_apply]
        refine HasCharge.sum _ fun k _ ↦ ?_
        have := (hU a k).mul (HasCharge.of_commute (S.commute_linkEmb_wilsonLine N p he k j))
        rwa [add_zero] at this
      · rw [zero_mul]
        exact HasCharge.zero
    · obtain ⟨z, q, r, κ, rfl, h1, h2, h3⟩ := ih hp
      refine ⟨z, .forward e q, r, κ, rfl, h1, fun h ↦ h2 fun h' ↦ h (by
        rw [Lattice.Path.links]; exact Finset.mem_insert_of_mem h'), fun i a j ↦ ?_⟩
      rw [wilsonLine_forward, mul_apply, Finset.sum_mul]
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
      rw [wilsonLine_backward, mul_apply, Finset.sum_mul]
      refine HasCharge.sum _ fun k _ ↦ ?_
      rw [mul_assoc]
      have := (HasCharge.of_commute (𝕜 := ℂ) (S.link_commute (Ne.symm hel) N
        ((S.link e).Urev i k))).mul (h3 k a j)
      rwa [zero_add] at this

end Charge

/-! ### Fermions -/

section Fermions

variable [LinearOrder V] [Fintype V] {τ : ∀ v, AM v}

omit [Fintype V] [LinearOrder V] in
/-- A product of self-adjoint on-site operators is self-adjoint. -/
theorem isAdjoint_jwStringOn (hτ : ∀ v, IsAdjoint b (S.matterEmb v (τ v)) (S.matterEmb v (τ v)))
    (s : Finset V) : IsAdjoint b (S.jwStringOn τ s) (S.jwStringOn τ s) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [jwStringOn_empty] using IsAdjoint.one
  | insert a s ha ih =>
    rw [Finset.insert_eq, S.jwStringOn_union τ (Finset.disjoint_singleton_left.mpr ha),
      jwStringOn_singleton]
    have := (hτ a).mul ih
    rwa [(S.commute_jwStringOn_matterEmb τ ha (τ a)).eq] at this

variable (hτ : ∀ v, IsAdjoint b (S.matterEmb v (τ v)) (S.matterEmb v (τ v)))
  (hψ : ∀ v a, IsAdjoint b (S.creation v a) (S.annihilation v a))

include hτ hψ

/-- **The global creation and annihilation operators are adjoint to each other.** -/
theorem isAdjoint_jwCreation (x : V) (a : n) :
    IsAdjoint b (S.jwCreation τ x a) (S.jwAnnihilation τ x a) := by
  have := (S.isAdjoint_jwStringOn hτ (Finset.univ.filter (· < x))).mul (hψ x a)
  have hx : S.jwAnnihilation τ x a = S.annihilation x a * S.jwString τ x :=
    (S.commute_jwString_matterEmb τ le_rfl ((S.matter x).ψ a)).eq
  rw [hx]
  exact this

variable (hJ : ∀ v, (S.matter v).IsJWString (τ v)) (hc : ∀ v, (S.matter v).IsCAR)

include hJ hc

theorem isBoundedBy_jwCreation (x : V) (a : n) : IsBoundedBy b (S.jwCreation τ x a) 1 := by
  refine isBoundedBy_one_of_add (S.isAdjoint_jwCreation hτ hψ x a)
    (S.isAdjoint_jwCreation hτ hψ x a).symm ?_
  rw [S.jwAnnihilation_jwCreation hJ hc]
  simp

theorem isBoundedBy_jwAnnihilation (x : V) (a : n) :
    IsBoundedBy b (S.jwAnnihilation τ x a) 1 :=
  (S.isBoundedBy_jwCreation hτ hψ hJ hc x a).adjoint zero_le_one (S.isAdjoint_jwCreation hτ hψ x a)

/-- A hopping term is bounded by the square of the dimension of the representation, when the links
are untruncated. -/
theorem isBoundedBy_fermionHopping (hadj : ∀ e i j, IsAdjoint b (S.Urev e i j) (S.U e j i))
    (hinv : ∀ e, (S.link e).IsInvertible) {x y : V} (p : Λ.Path x y) :
    IsBoundedBy b (S.fermionHopping τ p) (Fintype.card n * Fintype.card n) := by
  have h' : S.fermionHopping τ p = ∑ a, ∑ c, S.jwCreation τ x a *
      (S.wilsonLine p a c * S.jwAnnihilation τ y c) := by
    simp only [fermionHopping, dotProduct, mulVec, Finset.mul_sum]
  have h := IsBoundedBy.sum (b := b) Finset.univ fun a _ ↦ IsBoundedBy.sum Finset.univ fun c _ ↦
    (S.isBoundedBy_jwCreation hτ hψ hJ hc x a).mul zero_le_one
      ((S.isBoundedBy_wilsonLine hadj hinv p a c).mul zero_le_one
        (S.isBoundedBy_jwAnnihilation hτ hψ hJ hc y c))
  rw [← h'] at h
  simpa only [mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using h

omit hJ hc in
/-- **The adjoint of a hopping term is the hopping term of the reversed path.** -/
theorem isAdjoint_fermionHopping (hadj : ∀ e i j, IsAdjoint b (S.Urev e i j) (S.U e j i)) {x y : V}
    (p : Λ.Path x y) : IsAdjoint b (S.fermionHopping τ p) (S.fermionHopping τ p.reverse) := by
  have h : S.fermionHopping τ p.reverse = ∑ a, ∑ c, S.jwCreation τ y c *
      S.wilsonLine p.reverse c a * S.jwAnnihilation τ x a := by
    rw [Finset.sum_comm]
    simp only [fermionHopping, dotProduct, mulVec, Finset.mul_sum, mul_assoc]
  have h' : S.fermionHopping τ p = ∑ a, ∑ c, S.jwCreation τ x a *
      (S.wilsonLine p a c * S.jwAnnihilation τ y c) := by
    simp only [fermionHopping, dotProduct, mulVec, Finset.mul_sum]
  rw [h, h']
  exact IsAdjoint.sum _ fun a _ ↦ IsAdjoint.sum _ fun c _ ↦
    (S.isAdjoint_jwCreation hτ hψ x a).mul
      ((S.isAdjoint_wilsonLine hadj p a c).mul (S.isAdjoint_jwCreation hτ hψ y c).symm)

end Fermions

end GaugeSystem

end LGT
