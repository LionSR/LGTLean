/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.InvariantFilter.ProductSymmetry
import LGTLean.Reduction.BoxCompression
import LGTLean.Reduction.GroundStateBoxOn
import LGTLean.Reduction.LocalCutoff
import LGTLean.Reduction.LocalHamiltonian

/-!
# A local symmetry of a planar Hamiltonian, and the cutoff

Let `H = Σ_e u_e(k_e) + Σ_p T_p` be a planar Hamiltonian on `ℓ²(𝔼 → κ)`
(`LGT.LocalCutoff.IsPlanarHamiltonian`). A local symmetry of `H`
(`LGT.LocalCutoff.IsPlanarSymmetry`) is given by sets of products `⊗_e m_e` of matrices on the
states of a link, one set for every member `w` of a finite set, for example the gauge
transformations at the vertex `w`:

* `m_e` has matrix elements between states of the same height and energy only, and is unitary on the
  states of bounded height;
* `m_e = 1` unless `e` belongs to a finite set `S_w` of links near each other;
* the products of different members commute, and all of them commute with the terms `T_p`.

The invariant functions form a subspace `K` (`LGT.LocalCutoff.invariantSubspace`). Since the
symmetry preserves the heights, it acts on the functions on a box of bounded heights
(`LGT.LocalCutoff.IsPlanarSymmetry.boxSymmetry`).

**Main result** (`LGT.LocalCutoff.IsPlanarSymmetry.exists_isInvariantGroundState_of_tails`). Let `Ω`
be a normalized invariant ground state with a gap `Δ` on the invariant functions. If the weights of
the heights above the cutoff are small, the Hamiltonian with the cutoff has an invariant eigenvector
close to `Ω`, with a gap `Δ/2` on the invariant functions. **The energy of the functions that are
not invariant does not enter**, neither as a hypothesis nor in a constant.

The statements mention no gauge theory; the file moves to QICLean with `LGT.FluxTail`.
-/

open Matrix ManyBody LGT.FluxTail
open scoped lp InnerProductSpace ComplexOrder

noncomputable section

namespace LGT

namespace LocalCutoff

variable {𝔼 κ P W : Type*}

/-- A matrix on the states of a link, restricted to a finite set of states. -/
def restrictMatrix (A : Matrix κ κ ℂ) (s : Finset κ) : Matrix s s ℂ :=
  A.submatrix Subtype.val Subtype.val

variable [Fintype 𝔼] [DecidableEq 𝔼]

/-- **The functions that are invariant under the products `⊗_e m_e`** of matrices that preserve the
height. The sum is over the configurations with heights at most those of `x`. -/
def invariantSubspace (f : κ → ℕ) (𝒰 : W → Set (𝔼 → Matrix κ κ ℂ)) :
    Submodule ℂ (ConfigL2 𝔼 κ) where
  carrier := {ψ | ∀ w, ∀ m ∈ 𝒰 w, ∀ x : 𝔼 → κ,
    ∑ y ∈ Fintype.piFinset fun e ↦ states f (f (x e)), (∏ e, m e (x e) (y e)) * ψ y = ψ x}
  zero_mem' w m _ x := by simp
  add_mem' {ψ φ} hψ hφ w m hm x := by
    simp only [lp.coeFn_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    rw [hψ w m hm x, hφ w m hm x]
  smul_mem' c ψ hψ w m hm x := by
    simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    rw [← hψ w m hm x, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ ↦ by ring

variable [DecidableEq κ]

/-- **A local symmetry of a planar Hamiltonian** with the bounds `D`: for every `w` a set of
products of matrices on the states of the links in `S_w`. -/
structure IsPlanarSymmetry (D : PlanarBounds) {Λ : Finset (ℤ × ℤ)} (pos : 𝔼 → ↥Λ)
    (T : P → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (f : κ → ℕ) (u : 𝔼 → κ → ℝ) [Fintype W]
    (𝒰 : W → Set (𝔼 → Matrix κ κ ℂ)) (Sg : W → Finset 𝔼) : Prop where
  /-- The matrices preserve the height and the energy. -/
  eq_of_ne_zero : ∀ w, ∀ m ∈ 𝒰 w, ∀ e l l', m e l l' ≠ 0 → f l = f l' ∧ u e l = u e l'
  /-- The matrices are unitary on the states of bounded height. -/
  unitary : ∀ w, ∀ m ∈ 𝒰 w, ∀ e (M : ℕ),
    (restrictMatrix (m e) (states f M))ᴴ * restrictMatrix (m e) (states f M) = 1
  /-- The sets are closed under the adjoint. -/
  star_mem : ∀ w, ∀ m ∈ 𝒰 w, (fun e ↦ (m e)ᴴ) ∈ 𝒰 w
  /-- A member acts on its links only. -/
  eq_one : ∀ w, ∀ m ∈ 𝒰 w, ∀ e ∉ Sg w, m e = 1
  /-- Different members commute as products; the factors at a link need not commute. -/
  commute : ∀ w w', w ≠ w' → ∀ m ∈ 𝒰 w, ∀ m' ∈ 𝒰 w', ∀ M : 𝔼 → ℕ,
    Commute (piKronecker fun e ↦ restrictMatrix (m e) (states f (M e)))
      (piKronecker fun e ↦ restrictMatrix (m' e) (states f (M e)))
  /-- The symmetry commutes with the terms, for every cutoff of the heights. -/
  commute_term : ∀ w, ∀ m ∈ 𝒰 w, ∀ p (M : 𝔼 → ℕ),
    Commute (piKronecker fun e ↦ restrictMatrix (m e) (states f (M e)))
      (compressMatrix (boxConfig fun e ↦ states f (M e)) (T p))
  /-- Every member has a link. -/
  nonempty : ∀ w, (Sg w).Nonempty
  /-- The diameter of a member. -/
  edist_le : ∀ w, ∀ e ∈ Sg w, ∀ e' ∈ Sg w, (planeDomainGraph Λ).edist (pos e) (pos e') ≤ D.R
  /-- The number of members at a link. -/
  card_le : ∀ e, (Finset.univ.filter fun w ↦ e ∈ Sg w).card ≤ D.n

namespace IsPlanarSymmetry

variable [Fintype W] {D : PlanarBounds} {Λ : Finset (ℤ × ℤ)} {pos : 𝔼 → ↥Λ}
  {T : P → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {S : P → Finset 𝔼} {f : κ → ℕ} {u : 𝔼 → κ → ℝ} {o : κ}
  {𝒰 : W → Set (𝔼 → Matrix κ κ ℂ)} {Sg : W → Finset 𝔼}

/-- The symmetry without members. -/
theorem empty : IsPlanarSymmetry D pos T f u (fun _ : PEmpty ↦ (∅ : Set (𝔼 → Matrix κ κ ℂ)))
    fun _ ↦ ∅ where
  eq_of_ne_zero w := w.elim
  unitary w := w.elim
  star_mem w := w.elim
  eq_one w := w.elim
  commute w := w.elim
  commute_term w := w.elim
  nonempty w := w.elim
  edist_le w := w.elim
  card_le e := by simp

variable (hU : IsPlanarSymmetry D pos T f u 𝒰 Sg)

/-- **The symmetry on the functions with the heights at most `M_e`.** -/
def boxSymmetry (M : 𝔼 → ℕ) : LocalSymmetry (fun e ↦ ↥(states f (M e))) W :=
  LocalSymmetry.ofProducts
    (fun w ↦ (fun m e ↦ restrictMatrix (m e) (states f (M e))) '' 𝒰 w) Sg
    (by rintro w _ ⟨m, hm, rfl⟩ e; exact hU.unitary w m hm e _)
    (by rintro w _ ⟨m, hm, rfl⟩; exact ⟨_, hU.star_mem w m hm, rfl⟩)
    (by
      rintro w _ ⟨m, hm, rfl⟩ e he
      change restrictMatrix (m e) _ = 1
      rw [hU.eq_one w m hm e he, restrictMatrix, submatrix_one _ Subtype.val_injective])
    (by
      rintro w w' hw _ ⟨m, hm, rfl⟩ _ ⟨m', hm', rfl⟩
      exact hU.commute w w' hw m hm m' hm' M)

theorem mem_boxSymmetry_carrier {M : 𝔼 → ℕ} {w : W}
    {a : Matrix (Config fun e ↦ ↥(states f (M e))) (Config fun e ↦ ↥(states f (M e))) ℂ} :
    a ∈ (hU.boxSymmetry M).carrier w ↔
      ∃ m ∈ 𝒰 w, piKronecker (fun e ↦ restrictMatrix (m e) (states f (M e))) = a := by
  constructor
  · rintro ⟨_, ⟨m, hm, rfl⟩, rfl⟩
    exact ⟨m, hm, rfl⟩
  · rintro ⟨m, hm, rfl⟩
    exact ⟨_, ⟨m, hm, rfl⟩, rfl⟩

/-- The symmetry commutes with the energy of a set of links. -/
theorem commute_diagonal_energy (M : 𝔼 → ℕ) (B : Finset 𝔼) {w : W}
    {a : Matrix (Config fun e ↦ ↥(states f (M e))) (Config fun e ↦ ↥(states f (M e))) ℂ}
    (ha : a ∈ (hU.boxSymmetry M).carrier w) :
    Commute a (diagonal fun x ↦ ((∑ e ∈ B, u e (x e) : ℝ) : ℂ)) := by
  obtain ⟨m, hm, rfl⟩ := hU.mem_boxSymmetry_carrier.1 ha
  ext x y
  rw [mul_diagonal, diagonal_mul]
  by_cases h0 : piKronecker (fun e ↦ restrictMatrix (m e) (states f (M e))) x y = 0
  · rw [h0, zero_mul, mul_zero]
  · rw [piKronecker_apply, ← ne_eq, Finset.prod_ne_zero_iff] at h0
    rw [mul_comm]
    congr 2
    exact Finset.sum_congr rfl fun e _ ↦
      (hU.eq_of_ne_zero w m hm e _ _ (h0 e (Finset.mem_univ e))).2.symm

variable [Fintype P] (h : IsPlanarHamiltonian D pos T S f u o)

include hU h in
/-- The action on the functions with bounded heights, as a sum over the configurations with the
heights of `x`. -/
theorem piKronecker_restrict_mulVec [Nonempty 𝔼] {M : 𝔼 → ℕ} {w : W} {m : 𝔼 → Matrix κ κ ℂ}
    (hm : m ∈ 𝒰 w) (ψ : (𝔼 → κ) → ℂ) (x : Config fun e ↦ ↥(states f (M e))) :
    (piKronecker (fun e ↦ restrictMatrix (m e) (states f (M e))) *ᵥ
        fun y ↦ ψ (boxConfig (fun e ↦ states f (M e)) y)) x =
      ∑ y ∈ Fintype.piFinset fun e ↦ states f (f (x e)), (∏ e, m e (x e) (y e)) * ψ y := by
  have h1 : (piKronecker (fun e ↦ restrictMatrix (m e) (states f (M e))) *ᵥ
      fun y ↦ ψ (boxConfig (fun e ↦ states f (M e)) y)) x =
      ∑ y ∈ Fintype.piFinset fun e ↦ states f (M e), (∏ e, m e (x e) (y e)) * ψ y := by
    refine Finset.sum_bij (fun y _ ↦ boxConfig (fun e ↦ states f (M e)) y)
      (fun y _ ↦ Fintype.mem_piFinset.2 fun e ↦ (y e).property)
      (fun y _ y' _ hy ↦ (boxConfig fun e ↦ states f (M e)).injective hy)
      (fun y hy ↦ ⟨fun e ↦ ⟨y e, Fintype.mem_piFinset.1 hy e⟩, Finset.mem_univ _, rfl⟩)
      fun y _ ↦ rfl
  rw [h1]
  refine (Finset.sum_subset (fun y hy ↦ ?_) fun y _ hy ↦ ?_).symm
  · rw [Fintype.mem_piFinset] at hy ⊢
    exact fun e ↦ h.mem_states.2 ((h.mem_states.1 (hy e)).trans (h.mem_states.1 (x e).property))
  · by_contra hne
    refine hy (Fintype.mem_piFinset.2 fun e ↦ h.mem_states.2 ?_)
    have h2 : m e (x e) (y e) ≠ 0 := fun h0 ↦
      hne (by rw [Finset.prod_eq_zero (Finset.mem_univ e) h0, zero_mul])
    exact (hU.eq_of_ne_zero w m hm e _ _ h2).1.symm.le

include h in
/-- The restriction of an invariant function to a box of heights is invariant. -/
theorem isInvariantVector_boxRestr [Nonempty 𝔼] (M : 𝔼 → ℕ) {ψ : ConfigL2 𝔼 κ}
    (hψ : ψ ∈ invariantSubspace f 𝒰) :
    (hU.boxSymmetry M).toOnsite.IsInvariantVector
      (boxRestr (boxConfig fun e ↦ states f (M e)) ψ) := fun a ha ↦ by
  obtain ⟨w, hw⟩ := Set.mem_iUnion.1 ha
  obtain ⟨m, hm, rfl⟩ := hU.mem_boxSymmetry_carrier.1 hw
  apply WithLp.ofLp_injective 2
  funext x
  exact (hU.piKronecker_restrict_mulVec h hm (fun y ↦ ψ y) x).trans (hψ w m hm _)

include h in
/-- An invariant function on a box of heights is invariant on `ℓ²`. -/
theorem boxIncl_mem_invariantSubspace [Nonempty 𝔼] (M : 𝔼 → ℕ)
    {v : EuclideanSpace ℂ (Config fun e ↦ ↥(states f (M e)))}
    (hv : (hU.boxSymmetry M).toOnsite.IsInvariantVector v) :
    boxIncl (boxConfig fun e ↦ states f (M e)) v ∈ invariantSubspace f 𝒰 := fun w m hm x ↦ by
  by_cases hx : x ∈ Set.range (boxConfig fun e ↦ states f (M e))
  · obtain ⟨x, rfl⟩ := hx
    have h1 := congrFun (congrArg WithLp.ofLp (hv _ (Set.mem_iUnion.2
      ⟨w, hU.mem_boxSymmetry_carrier.2 ⟨m, hm, rfl⟩⟩))) x
    have h2 := hU.piKronecker_restrict_mulVec h (M := M) hm
      (fun y ↦ boxIncl (boxConfig fun e ↦ states f (M e)) v y) x
    simp only [boxIncl_apply_self] at h2
    rw [boxIncl_apply_self]
    exact h2.symm.trans h1
  · rw [boxIncl_apply_of_notMem _ v hx]
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    by_cases hy : y ∈ Set.range (boxConfig fun e ↦ states f (M e))
    · rw [h.range_boxConfig_states] at hx hy
      obtain ⟨e, he⟩ : ∃ e, ¬f (x e) ≤ M e := by
        by_contra hcon
        push Not at hcon
        exact hx hcon
      have h3 : m e (x e) (y e) = 0 := by
        by_contra h0
        exact he ((hU.eq_of_ne_zero w m hm e _ _ h0).1.trans_le (hy e))
      rw [Finset.prod_eq_zero (Finset.mem_univ e) h3, zero_mul]
    · rw [boxIncl_apply_of_notMem _ v hy, mul_zero]

/-- The symmetry commutes with the truncated Hamiltonian. -/
theorem commute_boxMatrix (M : 𝔼 → ℕ) {w : W}
    {a : Matrix (Config fun e ↦ ↥(states f (M e))) (Config fun e ↦ ↥(states f (M e))) ℂ}
    (ha : a ∈ (hU.boxSymmetry M).carrier w) :
    Commute a (boxMatrix (boxConfig fun e ↦ states f (M e)) (fun k ↦ ∑ e, u e (k e))
      (∑ p, T p)) := by
  have h1 := hU.commute_diagonal_energy M Finset.univ ha
  obtain ⟨m, hm, rfl⟩ := hU.mem_boxSymmetry_carrier.1 ha
  rw [boxMatrix_eq_add_compressMatrix]
  refine h1.add_right ?_
  have h2 : compressMatrix (boxConfig fun e ↦ states f (M e)) (∑ p, T p) =
      ∑ p, compressMatrix (boxConfig fun e ↦ states f (M e)) (T p) := by
    ext x y
    rw [compressMatrix_apply, Matrix.sum_apply, _root_.sum_apply, lp.coeFn_sum, Finset.sum_apply]
    rfl
  rw [h2]
  exact Commute.sum_right _ _ _ fun p _ ↦ hU.commute_term w m hm p M

include h in
/-- **The ground state of the Hamiltonian with a cutoff, from a gap on the invariant functions.**
Let `Ω` be a normalized invariant ground state of `d + Σ_p T_p` with the gap `Δ` on the invariant
functions. Let the weights `‖1_{f(k_e) > M_e} Ω‖` of the links add up to at most `w ≤ 1/2`, with
`4 n τ w ≤ Δ`. The Hamiltonian on the configurations with heights at most `M_e` has a normalized
invariant eigenvector `Φ` with a gap of at least `Δ/2` on the invariant functions, and
`‖Ω - Φ‖ ≤ 2 w + 4 n τ w / Δ`. -/
theorem exists_isInvariantGroundState_of_tails [Nonempty 𝔼] {Ω : ConfigL2 𝔼 κ} {E₀ Δ : ℝ}
    (hΔ : 0 < Δ) (hΩ : IsGappedGroundStateOn (invariantSubspace f 𝒰) (fun k ↦ ∑ e, u e (k e))
      (∑ p, T p) Ω E₀ Δ) {M : 𝔼 → ℕ} {w : ℝ}
    (hw : ∑ e, ‖cut (aboveHeight f M e) Ω‖ ≤ w) (hw2 : w ≤ 1 / 2)
    (hwΔ : 4 * (D.n * D.τ * w) ≤ Δ) :
    ∃ (E₁ : ℝ) (Φ : EuclideanSpace ℂ (Config fun e ↦ ↥(states f (M e)))),
      IsInvariantGroundState (hU.boxSymmetry M)
        (boxMatrix (boxConfig fun e ↦ states f (M e)) (fun k ↦ ∑ e, u e (k e)) (∑ p, T p)) Φ E₁
        (Δ / 2) ∧
      ‖Ω - boxIncl (boxConfig fun e ↦ states f (M e)) Φ‖ ≤ 2 * w + 4 * (D.n * D.τ * w) / Δ := by
  have hT : IsSelfAdjoint (∑ p, T p) :=
    isSelfAdjoint_sum (R := ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) _ fun p _ ↦ h.isSelfAdjoint p
  obtain ⟨hweight, hcross⟩ := norm_cut_compl_le_of_tails (f := f) (M := M) h.mem h.norm_le
    D.τ_nonneg h.card_le hw (boxConfig fun e ↦ states f (M e)) (h.range_boxConfig_states _)
  obtain ⟨Q, hQ, hQ2, hQc, hQfix, hQrange, -⟩ := (hU.boxSymmetry M).exists_projection
  have hinv : ∀ v, toEuclideanLin Q v = v → (hU.boxSymmetry M).toOnsite.IsInvariantVector v :=
    fun v hv ↦ hv ▸ hQrange v
  obtain ⟨E₁, Φ, hΦ, hQΦ, heig, hgap, hdist⟩ := exists_boxGap_on_of_crossing hT hΔ hΩ hQ hQ2
    (hQc _ fun w a ha ↦ (hU.commute_boxMatrix M ha).symm)
    (fun v hv ↦ hU.boxIncl_mem_invariantSubspace h M (hinv v hv))
    (hQfix _ (hU.isInvariantVector_boxRestr h M hΩ.mem)) hweight hw2 hcross hwΔ
  exact ⟨E₁, Φ, ⟨hΦ, hinv Φ hQΦ, heig, fun v hv ↦ hgap v (hQfix v hv)⟩, hdist⟩

end IsPlanarSymmetry

/-! ### The hypotheses on the ground state -/

section GroundState

variable [Fintype P] [Fintype W]

/-- **The hypotheses on the ground state of a planar Hamiltonian.** `Ω` is a normalized eigenvector
of `H = Σ_e u_e(k_e) + Σ_p T_p` that is invariant under a local symmetry of `H`, with a gap `Δ`
**on the invariant functions**, and the heights of the links have exponential tails: for `M ≥ m`,
the part of `Ω` on heights above `M` at a link has norm at most `e^{-p M}`.

Nothing is assumed about the energy of the functions that are not invariant. For a gap on all
functions the tails are a theorem (`LGT.LocalCutoff.exists_isPlanarGroundState`). -/
structure IsPlanarGroundState (D : PlanarBounds) {Λ : Finset (ℤ × ℤ)} (pos : 𝔼 → ↥Λ)
    (T : P → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (f : κ → ℕ) (u : 𝔼 → κ → ℝ)
    (𝒰 : W → Set (𝔼 → Matrix κ κ ℂ)) (Sg : W → Finset 𝔼) (p m : ℕ) (Ω : ConfigL2 𝔼 κ)
    (E₀ Δ : ℝ) : Prop where
  /-- The local symmetry. -/
  symmetry : IsPlanarSymmetry D pos T f u 𝒰 Sg
  /-- The gap on the invariant functions. -/
  ground : IsGappedGroundStateOn (invariantSubspace f 𝒰) (fun k ↦ ∑ e, u e (k e)) (∑ p, T p) Ω E₀ Δ
  /-- The tails of the heights. -/
  norm_cut_le : ∀ (e : 𝔼) (M : ℕ), m ≤ M →
    ‖cut {k : 𝔼 → κ | M < f (k e)} Ω‖ ≤ Real.exp (-((p : ℝ) * M))

/-- **A gap on all functions implies the hypotheses**, for the symmetry without members, with a
threshold of the tails that depends on the bounds of the Hamiltonian and on `p` only. -/
theorem exists_isPlanarGroundState (D : PlanarBounds) (p : ℕ) :
    ∃ m : ℕ, ∀ {𝔼 κ P : Type*} [Fintype 𝔼] [DecidableEq 𝔼] [DecidableEq κ] [Fintype P]
      {Λ : Finset (ℤ × ℤ)} {pos : 𝔼 → ↥Λ} {T : P → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
      {S : P → Finset 𝔼} {f : κ → ℕ} {u : 𝔼 → κ → ℝ} {o : κ} {Ω : ConfigL2 𝔼 κ} {E₀ Δ : ℝ},
      IsPlanarHamiltonian D pos T S f u o → 0 ≤ Δ →
      FluxTail.IsGappedGroundState (fun k ↦ ∑ e, u e (k e)) (∑ p, T p) Ω E₀ Δ →
      IsPlanarGroundState (W := PEmpty.{1}) D pos T f u (fun _ ↦ ∅) (fun _ ↦ ∅) p m Ω E₀ Δ := by
  obtain ⟨M₀, hM₀⟩ := exists_norm_cut_height_le_of_gap D.tendsto_growth 0 D.τ_nonneg D.n (p : ℝ)
  refine ⟨M₀, fun {𝔼 κ P} _ _ _ _ {Λ pos T S f u o Ω E₀ Δ} h hΔ hΩ ↦ ⟨.empty, ?_, fun e M hM ↦ ?_⟩⟩
  · exact ⟨fun w ↦ w.elim, hΩ.norm_eq_one, hΩ.eigen, fun y _ ↦ hΩ.gap y⟩
  · exact hM₀ h.toIsLocalInteraction h.growth_le (fun e ↦ (h.energy_vacuum e).le) hΔ hΩ e _ hM

end GroundState

end LocalCutoff

end LGT

end
