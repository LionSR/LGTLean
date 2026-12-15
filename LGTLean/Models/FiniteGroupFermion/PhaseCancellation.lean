/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.FiniteGroupFermion.Digital
import LGTLean.Reduction.Digital.PhaseCancellation

/-!
# The unphysical phases of the gauge–matter steps on the model

Appendix B of arXiv:1607.08121 shows that the phases `V_{W'}(θ) = e^{-iθ N_k}` that the
implementation adds to the gauge–matter steps have no physical effect. In
`LGTLean.Reduction.Digital.PhaseCancellation` this is proved in a complete normed algebra, with
the relations `N F = F (N + 1)`, `N B = B (N - 1)` of the hops `F`, `B` and the numbers `N` of
fermions as hypotheses. Here these hypotheses are proved for the model
`LGT.FiniteGroupFermion.model` of a finite group with staggered fermions on the `L × L` torus,
and appendix B becomes a statement about the model.

* **Ladder relations.** `N X - X N = c X` (`LGT.IsLadder`) is closed under sums of the
  operators `X` and of the `N`. On any lattice, with fermions of the Jordan–Wigner
  construction whose on-site number operators `ν_v` satisfy `[ν, ψ†] = ψ†`, `[ν, ψ] = -ψ` and
  commute with the string elements, the hop `ψ†_x W(p) ψ_y` along any path shifts
  `Σ_{v ∈ s} ν_v` by `[x ∈ s] - [y ∈ s]`
  (`LGT.GaugeSystem.isLadder_sum_matterEmb_fermionHopping`).
* **Phase relations.** `V X = ζ X V` (`LGT.IsPhased`) is closed in the same way. For on-site
  elements `u_v` with `u ψ† = ζ ψ† u`, `u ψ = ζ' ψ u` commuting with the string elements, the
  product `Π_v u_v` multiplies the hop `ψ†_x W(p) ψ_y` by `ζ_x ζ'_y`
  (`LGT.GaugeSystem.isPhased_jwStringOn_fermionHopping`).
* **The model.** The hops of each of the four link sets, `F_k = λ_GM Σ_e ψ†_x U_e ψ_y` forward and
  `B_k = λ̄_GM Σ_e ψ†_y U_e† ψ_x` back, add up to the gauge–matter part `H_k`
  (`LGT.FiniteGroupFermion.parts_eq_twist`); with `N_e`, `N_o` the numbers of fermions at the
  even and odd vertices they satisfy the charge relations of appendix B
  (`LGT.FiniteGroupFermion.isChargedHopping`), and the total number commutes with the hopping.
  With `u_x^{n_x}` the operator multiplying the occupied state of the vertex `x` by `u_x`,
  `V = Π_x u_x^{n_x}` removes the twists `u_x / u_y` (`LGT.FiniteGroupFermion.isPhaseGauge`).
  In the basis of the configurations `N_e + N_o` and `V` are diagonal: `N_e + N_o` counts the
  occupied vertices and `V` is `Π_x u_x` over the occupied ones
  (`LGT.FiniteGroupFermion.parityNumber_add_parityNumber`,
  `LGT.FiniteGroupFermion.coe_phaseGaugeUnit`).
* **Appendix B on the model.** When `e^{iLθ} = e^{iLθ'} = 1`, the four gauge–matter steps with
  their phases, `W'_{oh} W'_{ov} W'_{eh} W'_{ev}`, act on every state of `N` fermions as
  `e^{-i(2θ+2θ')N} V W_{oh} W_{ov} W_{eh} W_{ev} V⁻¹`, with `V = Π_x u_x^{n_x}` the diagonal
  matrix of `LGT.Digital.phaseGauge` (`LGT.FiniteGroupFermion.phased_gaugeMatter_mul_eq_conj`,
  `LGT.FiniteGroupFermion.phased_gaugeMatter_mulVec_eq`).

Source: Zohar, Farace, Reznik and Cirac, arXiv:1607.08121, `DigSimLong_Final.tex`: the phases
`V_{W'}(θ)` (lines 1290–1353), the steps `W'_k` of the complete sequence (lines 1379–1451), and
appendix B, `App:B` (lines 1758–1819).

**Local fix (twisted phases)** and **Scope restriction (torus):** as in
`LGTLean.Reduction.Digital.PhaseCancellation`, the twists are the corrected ones
(`LGT.Digital.phaseFactor`), and on the `L × L` torus the potential is removed by `V` when its
holonomies `e^{iLθ}`, `e^{iLθ'}` are trivial. **Scope restriction (finite groups,
one-dimensional representation, even torus):** the model is that of
`LGTLean.Models.FiniteGroupFermion.Digital`, with one fermionic mode at every vertex. Both are
documented in `docs/paper-gaps/zfrc16_stator_plaquette.tex`.

`LGT.IsLadder`, `LGT.IsPhased` and their closure lemmas mention no gauge theory and belong in
QICLean; the lemmas on hops of Jordan–Wigner fermions belong in `LGTLean.Gauge.StringEnergy`,
and `LGT.GroupElement.matrixSystem_matterEmb_diagEnd` beside
`LGT.GroupElement.matrixSystem_matterEmb_apply`. They are stated here while their interface is
unsettled, and move when appendix B is stated for matter in representations of dimension greater
than one.

## Main definitions

* `LGT.IsLadder` — `N X - X N = c X`.
* `LGT.IsPhased` — `V X = ζ X V`.
* `LGT.HardCoreBoson.powNumber` — the operator `u^n` of a two-state site.
* `LGT.FiniteGroupFermion.parityNumber` — the numbers `N_e`, `N_o` of fermions.
* `LGT.FiniteGroupFermion.forwardHop`, `LGT.FiniteGroupFermion.backwardHop` — `F_k`, `B_k`.
* `LGT.FiniteGroupFermion.phaseGaugeUnit` — `V = Π_x u_x^{n_x}`.

## Main results

* `LGT.FiniteGroupFermion.isChargedHopping` — the charge relations of the hops of the model.
* `LGT.FiniteGroupFermion.isPhaseGauge` — `V` removes the twists `u_x / u_y`.
* `LGT.FiniteGroupFermion.phased_gaugeMatter_mul_eq_conj` — **appendix B on the model**.
* `LGT.FiniteGroupFermion.phased_gaugeMatter_mulVec_eq` — the same on a state of `N` fermions,
  with `V` the diagonal matrix of `Π_x u_x^{n_x}`.
-/

open Matrix NormedSpace
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace LGT

/-! ### Ladder and phase relations -/

section Relations

variable {𝕜 𝒜 ℬ : Type*} [CommRing 𝕜] [Ring 𝒜] [Algebra 𝕜 𝒜] [Ring ℬ] [Algebra 𝕜 ℬ]

/-- **`X` shifts the eigenvalues of `N` by `c`**: `N X - X N = c X`, equivalently
`N X = X (N + c)`. The creation operator of a vertex shifts the number of fermions there by one,
and the hop `ψ†_x U ψ_y` shifts the number at `x` by one and that at `y` by minus one. Source:
arXiv:1607.08121, lines 1768–1797. -/
def IsLadder (N : 𝒜) (c : 𝕜) (X : 𝒜) : Prop :=
  N * X - X * N = c • X

namespace IsLadder

variable {N N' X Y : 𝒜} {c d : 𝕜}

/-- The ladder relation in the form `N X = X (N + c)` of appendix B. -/
theorem mul_eq (h : IsLadder N c X) : N * X = X * (N + c • 1) := by
  rw [mul_add, mul_smul_comm, mul_one, ← h]
  abel

/-- An operator commuting with `N` shifts its eigenvalues by `0`. -/
theorem of_commute (h : Commute N X) : IsLadder N (0 : 𝕜) X := by
  rw [IsLadder, h.eq, sub_self, zero_smul]

/-- An operator shifting the eigenvalues of `N` by `0` commutes with `N`. -/
theorem commute (h : IsLadder N (0 : 𝕜) X) : Commute N X := by
  rw [IsLadder, zero_smul, sub_eq_zero] at h
  exact h

/-- `0` shifts the eigenvalues of `N` by any amount. -/
theorem zero : IsLadder N c (0 : 𝒜) := by
  simp [IsLadder]

/-- A sum of two ladder operators with the same shift is a ladder operator with that shift. -/
theorem add (hX : IsLadder N c X) (hY : IsLadder N c Y) : IsLadder N c (X + Y) := by
  unfold IsLadder at *
  rw [mul_add, add_mul, smul_add, ← hX, ← hY]
  abel

/-- A multiple of a ladder operator is a ladder operator with the same shift. -/
theorem smul (h : IsLadder N c X) (a : 𝕜) : IsLadder N c (a • X) := by
  unfold IsLadder at *
  rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, h, smul_comm]

/-- A finite sum of ladder operators with the same shift is a ladder operator with that shift.
-/
theorem sum {ι : Type*} (s : Finset ι) {X : ι → 𝒜} (h : ∀ i ∈ s, IsLadder N c (X i)) :
    IsLadder N c (∑ i ∈ s, X i) :=
  Finset.sum_induction _ (IsLadder N c) (fun _ _ ↦ add) zero h

/-- The shifts of `N` and `N'` add up to the shift of `N + N'`. -/
theorem add_left (h : IsLadder N c X) (h' : IsLadder N' d X) : IsLadder (N + N') (c + d) X := by
  unfold IsLadder at *
  rw [add_mul, mul_add, add_smul, ← h, ← h']
  abel

end IsLadder

/-- **Conjugation by `V` multiplies `X` by `ζ`**: `V X = ζ X V`, so that `V X V⁻¹ = ζ X` for an
invertible `V`. For `V = Π_x u_x^{n_x}` the hop `ψ†_x U ψ_y` is multiplied by `u_x / u_y`.
Source: arXiv:1607.08121, lines 1812–1819. -/
def IsPhased (V : 𝒜) (ζ : 𝕜) (X : 𝒜) : Prop :=
  V * X = ζ • (X * V)

namespace IsPhased

variable {V V' X Y : 𝒜} {ζ η θ : 𝕜}

/-- The phase relation in the form `V X V⁻¹ = ζ X`. -/
theorem conj_eq (V : 𝒜ˣ) (h : IsPhased (V : 𝒜) ζ X) : ↑V * X * ↑V⁻¹ = ζ • X := by
  rw [h, smul_mul_assoc, mul_assoc, Units.mul_inv, mul_one]

/-- An operator commuting with `V` has the phase `1`. -/
theorem of_commute (h : Commute V X) : IsPhased V (1 : 𝕜) X := by
  rw [IsPhased, h.eq, one_smul]

/-- An operator with the phase `1` commutes with `V`. -/
theorem commute (h : IsPhased V (1 : 𝕜) X) : Commute V X := by
  rw [IsPhased, one_smul] at h
  exact h

/-- `0` has every phase. -/
theorem zero : IsPhased V ζ (0 : 𝒜) := by
  simp [IsPhased]

/-- A sum of two operators with the same phase has that phase. -/
theorem add (hX : IsPhased V ζ X) (hY : IsPhased V ζ Y) : IsPhased V ζ (X + Y) := by
  unfold IsPhased at *
  rw [mul_add, add_mul, smul_add, hX, hY]

/-- A multiple of an operator with a phase has the same phase. -/
theorem smul (h : IsPhased V ζ X) (a : 𝕜) : IsPhased V ζ (a • X) := by
  unfold IsPhased at *
  rw [mul_smul_comm, h, smul_mul_assoc, smul_comm]

/-- A sum of operators with the same phase has that phase. -/
theorem sum {ι : Type*} (s : Finset ι) {X : ι → 𝒜} (h : ∀ i ∈ s, IsPhased V ζ (X i)) :
    IsPhased V ζ (∑ i ∈ s, X i) :=
  Finset.sum_induction _ (IsPhased V ζ) (fun _ _ ↦ add) zero h

/-- **The phases of a product multiply**: `V (XY) = ζ η (XY) V`. Source: arXiv:1607.08121,
lines 1812–1819. -/
theorem mul (hX : IsPhased V ζ X) (hY : IsPhased V η Y) : IsPhased V (ζ * η) (X * Y) := by
  unfold IsPhased at *
  rw [← mul_assoc, hX, smul_mul_assoc, mul_assoc, hY, mul_smul_comm, smul_smul, mul_assoc]

/-- The phases of `V` and `V'` multiply to the phase of `V V'`. -/
theorem mul_left (h : IsPhased V ζ X) (h' : IsPhased V' η X) : IsPhased (V * V') (ζ * η) X := by
  unfold IsPhased at *
  rw [mul_assoc, h', mul_smul_comm, ← mul_assoc, h, smul_mul_assoc, smul_smul, mul_assoc,
    mul_comm η]

/-- Algebra homomorphisms preserve the phase relation. -/
theorem map (f : 𝒜 →ₐ[𝕜] ℬ) (h : IsPhased V ζ X) : IsPhased (f V) ζ (f X) := by
  unfold IsPhased at *
  rw [← map_mul, ← map_mul, h, map_smul]

/-- A contraction `C ⬝ (W A)` of operators with phases has the product phase. -/
theorem dotProduct_mulVec {n : Type*} [Fintype n] {C A : n → 𝒜} {W : Matrix n n 𝒜}
    (hC : ∀ a, IsPhased V ζ (C a)) (hW : ∀ a b, IsPhased V η (W a b))
    (hA : ∀ b, IsPhased V θ (A b)) : IsPhased V (ζ * (η * θ)) (C ⬝ᵥ (W *ᵥ A)) :=
  show IsPhased V _ (∑ a, C a * ∑ b, W a b * A b) from
    sum _ fun a _ ↦ (hC a).mul (sum _ fun b _ ↦ (hW a b).mul (hA b))

end IsPhased

end Relations

/-! ### Hops of fermions on a lattice -/

namespace GaugeSystem

variable {𝕜 : Type*} [CommRing 𝕜] {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n]
  {V E : Type*} {Λ : Lattice V E} {D : G →* Matrix n n 𝕜} {AL : E → Type*} {AM : V → Type*}
  {𝒜 : Type*} [∀ e, Ring (AL e)] [∀ e, Algebra 𝕜 (AL e)] [∀ v, Ring (AM v)]
  [∀ v, Algebra 𝕜 (AM v)] [Ring 𝒜] [Algebra 𝕜 𝒜] (S : GaugeSystem Λ D AL AM 𝒜) (τ : ∀ v, AM v)

/-- **A product of on-site operators multiplies an operator of a vertex by a phase**: if
`u_x a = ζ a u_x`, then `(Π_{v ∈ s} u_v) a = ζ a (Π_{v ∈ s} u_v)` for `x ∈ s`. -/
theorem isPhased_jwStringOn_matterEmb {s : Finset V} {x : V} (hx : x ∈ s) {a : AM x} {ζ : 𝕜}
    (h : IsPhased (τ x) ζ a) : IsPhased (S.jwStringOn τ s) ζ (S.matterEmb x a) := by
  classical
  have hx' : x ∉ s.erase x := Finset.notMem_erase x s
  rw [← Finset.insert_erase hx, Finset.insert_eq,
    S.jwStringOn_union τ (Finset.disjoint_singleton_left.mpr hx'), jwStringOn_singleton]
  simpa only [mul_one] using (h.map (S.matterEmb x)).mul_left
    (IsPhased.of_commute (S.commute_jwStringOn_matterEmb τ hx' a))

/-- The product of two products of on-site operators is the product of the products at each
vertex. -/
theorem jwStringOn_mul_jwStringOn (τ' : ∀ v, AM v) (s : Finset V) :
    S.jwStringOn τ s * S.jwStringOn τ' s = S.jwStringOn (fun v ↦ τ v * τ' v) s := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [jwStringOn_empty]
  | insert a s ha ih =>
    have hd := Finset.disjoint_singleton_left.mpr ha
    rw [Finset.insert_eq, S.jwStringOn_union τ hd, S.jwStringOn_union τ' hd,
      S.jwStringOn_union _ hd, jwStringOn_singleton, jwStringOn_singleton, jwStringOn_singleton,
      ← ih, map_mul]
    have hc := S.commute_jwStringOn_matterEmb τ ha (τ' a)
    calc S.matterEmb a (τ a) * S.jwStringOn τ s * (S.matterEmb a (τ' a) * S.jwStringOn τ' s)
        = S.matterEmb a (τ a) * (S.jwStringOn τ s * S.matterEmb a (τ' a)) *
            S.jwStringOn τ' s := by noncomm_ring
      _ = S.matterEmb a (τ a) * S.matterEmb a (τ' a) *
            (S.jwStringOn τ s * S.jwStringOn τ' s) := by rw [hc.eq]; noncomm_ring

/-- The product of the units of the vertices is one. -/
theorem jwStringOn_one (s : Finset V) : S.jwStringOn (fun _ ↦ 1) s = 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact S.jwStringOn_empty _
  | insert a s ha ih =>
    rw [Finset.insert_eq, S.jwStringOn_union _ (Finset.disjoint_singleton_left.mpr ha),
      jwStringOn_singleton, ih, map_one, one_mul]

variable [LinearOrder V] [Fintype V]

/-- **A hop shifts the number of fermions** (appendix B): if the on-site operators `ν_v` satisfy
`[ν, ψ†] = ψ†`, `[ν, ψ] = -ψ` and commute with the string elements, the hop `ψ†_x W(p) ψ_y`
along any path from `x` to `y` shifts `Σ_{v ∈ s} ν_v` by `[x ∈ s] - [y ∈ s]`. For the numbers of
fermions this is `N F = F (N + 1)` and `N B = B (N - 1)` of the source. Source:
arXiv:1607.08121, lines 1768–1797. -/
theorem isLadder_sum_matterEmb_fermionHopping (ν : ∀ v, AM v) (hτ : ∀ v, Commute (ν v) (τ v))
    (hψdag : ∀ v a, IsLadder (ν v) (1 : 𝕜) ((S.matter v).ψdag a))
    (hψ : ∀ v a, IsLadder (ν v) (-1 : 𝕜) ((S.matter v).ψ a)) (s : Finset V) {x y : V}
    (p : Λ.Path x y) :
    IsLadder (∑ v ∈ s, S.matterEmb v (ν v))
      ((if x ∈ s then 1 else 0) + (if y ∈ s then -1 else 0) : 𝕜) (S.fermionHopping τ p) := by
  classical
  have h := S.matterNumber_mul_fermionHopping τ ν hτ
    (fun v a ↦ by simpa using (hψdag v a).mul_eq) (fun v a ↦ by
      simpa [sub_eq_add_neg] using (hψ v a).mul_eq) (fun v ↦ if v ∈ s then 1 else 0) p
  have hs : ∑ v, (if v ∈ s then (1 : 𝕜) else 0) • S.matterEmb v (ν v) =
      ∑ v ∈ s, S.matterEmb v (ν v) := by
    simp [ite_smul, Finset.sum_ite_mem]
  rw [hs, Algebra.algebraMap_eq_smul_one, mul_add, mul_smul_comm, mul_one] at h
  rw [IsLadder, h, add_sub_cancel_left]
  congr 1
  split_ifs <;> ring

/-- **The product of on-site operators multiplies a hop by a phase**: if `u_v ψ† = ζ_v ψ† u_v`,
`u_v ψ = ζ'_v ψ u_v` and `u_v` commutes with the string element, then `Π_v u_v` multiplies the
hop `ψ†_x W(p) ψ_y` by `ζ_x ζ'_y`. For `u_v = u_v^{n_v}` this is `ζ_x ζ'_y = u_x / u_y`, the
gauge transformation removing a static `U(1)` potential. Source: arXiv:1607.08121,
lines 1812–1819. -/
theorem isPhased_jwStringOn_fermionHopping (u : ∀ v, AM v) (ζ ζ' : V → 𝕜)
    (hτ : ∀ v, Commute (u v) (τ v))
    (hψdag : ∀ v a, IsPhased (u v) (ζ v) ((S.matter v).ψdag a))
    (hψ : ∀ v a, IsPhased (u v) (ζ' v) ((S.matter v).ψ a)) {x y : V} (p : Λ.Path x y) :
    IsPhased (S.jwStringOn u Finset.univ) (ζ x * ζ' y) (S.fermionHopping τ p) := by
  have hstr : ∀ t, IsPhased (S.jwStringOn u Finset.univ) (1 : 𝕜) (S.jwStringOn τ t) := fun t ↦
    IsPhased.of_commute (Finset.noncommProd_commute _ _ _ _ fun l _ ↦
      (S.commute_matterEmb_jwStringOn u τ (fun v ↦ (hτ v).symm) l _).symm)
  have hW : ∀ a b, IsPhased (S.jwStringOn u Finset.univ) (1 : 𝕜) (S.wilsonLine p a b) :=
    fun a b ↦ IsPhased.of_commute (Finset.noncommProd_commute _ _ _ _ fun l _ ↦
      (S.commute_matterEmb_wilsonLine l (u l) p a b).symm).symm
  have h := IsPhased.dotProduct_mulVec
    (fun a ↦ (hstr (Finset.univ.filter (· < x))).mul
      (S.isPhased_jwStringOn_matterEmb u (Finset.mem_univ x) (hψdag x a))) hW
    (fun b ↦ (hstr (Finset.univ.filter (· < y))).mul
      (S.isPhased_jwStringOn_matterEmb u (Finset.mem_univ y) (hψ y b)))
  simp only [one_mul] at h
  exact h

end GaugeSystem

/-! ### Diagonal operators on the configuration matrices -/

namespace GroupElement

variable {𝕜 : Type*} [CommRing 𝕜] {G : Type*} [Group G] [Fintype G] [DecidableEq G]
  {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n 𝕜} {V E : Type*} [Fintype V]
  [DecidableEq V] [Fintype E] [DecidableEq E] {XM : V → Type*} [∀ v, Fintype (XM v)]
  [∀ v, DecidableEq (XM v)] (Λ : Lattice V E) (matter : ∀ v, Matter D (Module.End 𝕜 (XM v →₀ 𝕜)))

/-- **An operator of a vertex diagonal in its basis is a diagonal matrix**: `diagEnd f` at the
vertex `v` is the diagonal matrix of `(g, m) ↦ f (m v)`. -/
theorem matrixSystem_matterEmb_diagEnd (v : V) (f : XM v → 𝕜) :
    (matrixSystem Λ matter).matterEmb v (diagEnd f) = Matrix.diagonal fun q ↦ f (q.2 v) := by
  ext q q'
  rw [matrixSystem_matterEmb_apply, diagEnd_single, mul_one, Finsupp.single_apply]
  by_cases hq : q = q'
  · subst hq
    simp
  · rw [Matrix.diagonal_apply_ne _ hq]
    split_ifs with h1 h2
    · refine absurd (Prod.ext h1.1 (funext fun w ↦ ?_)) hq
      by_cases hw : w = v
      · subst hw
        exact h2.symm
      · exact h1.2 w hw
    · rfl
    · rfl

/-- **A product of diagonal operators of the vertices is a diagonal matrix**: `Π_{v ∈ s} f_v`
is the diagonal matrix of `(g, m) ↦ Π_{v ∈ s} f_v (m v)`. -/
theorem matrixSystem_jwStringOn_diagEnd (f : ∀ v, XM v → 𝕜) (s : Finset V) :
    (matrixSystem Λ matter).jwStringOn (fun v ↦ diagEnd (f v)) s =
      Matrix.diagonal fun q ↦ ∏ v ∈ s, f v (q.2 v) := by
  induction s using Finset.induction_on with
  | empty => simp [GaugeSystem.jwStringOn_empty]
  | insert a s ha ih =>
    rw [Finset.insert_eq, GaugeSystem.jwStringOn_union _ _ (Finset.disjoint_singleton_left.mpr ha),
      GaugeSystem.jwStringOn_singleton, ih, matrixSystem_matterEmb_diagEnd,
      Matrix.diagonal_mul_diagonal, ← Finset.insert_eq]
    simp only [Finset.prod_insert ha]

end GroupElement

/-! ### The operators of a two-state site -/

namespace HardCoreBoson

variable {𝕜 : Type*} [CommRing 𝕜]

/-- **The number operator raises by one under creation**: `[n, a†] = a†`. Source:
arXiv:1607.08121, lines 1768–1774. -/
theorem isLadder_number_create : IsLadder (number 𝕜) (1 : 𝕜) (create 𝕜) := by
  unfold IsLadder
  exact ext_site fun o ↦ by cases o <;> simp

/-- The number operator lowers by one under annihilation: `[n, a] = -a`. -/
theorem isLadder_number_annihilate : IsLadder (number 𝕜) (-1 : 𝕜) (annihilate 𝕜) := by
  unfold IsLadder
  exact ext_site fun o ↦ by cases o <;> simp

variable (𝕜) in
/-- **The operator `u^n` of a two-state site**: `|empty⟩ ↦ |empty⟩`, `|occupied⟩ ↦ u |occupied⟩`.
For `u = e^{iα}` it is `e^{iα ψ†ψ}`, the phase `V_{W'}` of the source. Source: arXiv:1607.08121,
lines 1328 and 1812–1819. -/
def powNumber (u : 𝕜) : Module.End 𝕜 (Bool →₀ 𝕜) :=
  diagEnd fun o ↦ if o then u else 1

/-- `u^n u'^n = (u u')^n`. -/
theorem powNumber_mul_powNumber (u u' : 𝕜) :
    powNumber 𝕜 u * powNumber 𝕜 u' = powNumber 𝕜 (u * u') := by
  rw [powNumber, powNumber, powNumber, diagEnd_mul]
  congr 1
  funext o
  cases o <;> simp

/-- `1^n = 1`. -/
theorem powNumber_one : powNumber 𝕜 1 = 1 := by
  rw [powNumber, ← diagEnd_one]
  congr 1
  funext o
  cases o <;> rfl

/-- `u^n a† = u a† u^n`. -/
theorem isPhased_powNumber_create (u : 𝕜) : IsPhased (powNumber 𝕜 u) u (create 𝕜) := by
  unfold IsPhased
  exact ext_site fun o ↦ by cases o <;> simp [powNumber]

/-- `u^n a = u' a u^n` when `u' u = 1`. -/
theorem isPhased_powNumber_annihilate {u u' : 𝕜} (h : u' * u = 1) :
    IsPhased (powNumber 𝕜 u) u' (annihilate 𝕜) := by
  unfold IsPhased
  exact ext_site fun o ↦ by cases o <;> simp [powNumber, h]

/-- `u^n` commutes with the parity: both are diagonal. -/
theorem commute_powNumber_parity (u : 𝕜) : Commute (powNumber 𝕜 u) (parity 𝕜) := by
  change diagEnd _ * diagEnd _ = diagEnd _ * diagEnd _
  rw [diagEnd_mul, diagEnd_mul, mul_comm]

end HardCoreBoson

/-! ### Appendix B on the model -/

namespace FiniteGroupFermion

open AbelianFlux HardCoreBoson GaugeSystem Digital DigitalPart

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] (c : G →* ℂˣ) {L : ℕ} [NeZero L]
  (hL : 2 ∣ L)

private theorem zmod_two_eq_zero_or_eq_one (p : ZMod 2) : p = 0 ∨ p = 1 := by
  revert p
  decide

private theorem zmod_two_add_one_ne (p : ZMod 2) : p + 1 ≠ p := by
  revert p
  decide

/-- **The number of fermions at the vertices of a parity**: `N_e = Σ_{x even} ψ†(x) ψ(x)` for
`p = 0` and `N_o = Σ_{x odd} ψ†(x) ψ(x)` for `p = 1`. Source: arXiv:1607.08121,
lines 1768–1797. -/
def parityNumber (p : ZMod 2) :
    Matrix (TorusConfig L G (MatterConfig L)) (TorusConfig L G (MatterConfig L)) ℂ :=
  ∑ v with plaquetteParity hL v = p, (torusSystem c hL).matterEmb v (number ℂ)

/-- **The total number of fermions is diagonal**: `N_e + N_o` is the diagonal matrix of the
number of occupied vertices of a configuration. Source: arXiv:1607.08121, lines 1799–1803. -/
theorem parityNumber_add_parityNumber :
    parityNumber c hL 0 + parityNumber c hL 1 =
      Matrix.diagonal fun q : TorusConfig L G (MatterConfig L) ↦
        ((∑ v, ((q.2 : ZMod L × ZMod L → Bool) v).toNat : ℕ) : ℂ) := by
  have h1 : (Finset.univ.filter fun v ↦ plaquetteParity hL v = 1) =
      Finset.univ.filter fun v ↦ ¬plaquetteParity hL v = 0 :=
    Finset.filter_congr fun v _ ↦ by
      rcases zmod_two_eq_zero_or_eq_one (plaquetteParity hL v) with h | h <;> simp [h]
  rw [parityNumber, parityNumber, h1, Finset.sum_filter_add_sum_filter_not]
  have hv : ∀ v, (torusSystem c hL).matterEmb v (number ℂ) =
      Matrix.diagonal fun q : TorusConfig L G (MatterConfig L) ↦
        if (q.2 : ZMod L × ZMod L → Bool) v then 1 else 0 :=
    fun v ↦ GroupElement.matrixSystem_matterEmb_diagEnd _ _ v _
  rw [Finset.sum_congr rfl fun v _ ↦ hv v]
  ext q q'
  rw [Matrix.sum_apply]
  by_cases hq : q = q'
  · subst hq
    simp only [Matrix.diagonal_apply_eq, Nat.cast_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    cases (q.2 : ZMod L × ZMod L → Bool) v <;> simp
  · simp only [Matrix.diagonal_apply_ne _ hq, Finset.sum_const_zero]

/-- `N_e` and `N_o` commute. -/
theorem commute_parityNumber (p p' : ZMod 2) :
    Commute (parityNumber c hL p) (parityNumber c hL p') :=
  Commute.sum_left _ _ _ fun v _ ↦ Commute.sum_right _ _ _ fun v' _ ↦ by
    by_cases h : v = v'
    · subst h
      exact Commute.refl _
    · exact (torusSystem c hL).matter_commute h _ _

variable [LinearOrder (ZMod L × ZMod L)]

/-- **A hop shifts the numbers of fermions of a parity**: the hop from `x` to `y` shifts the
number of fermions at the vertices of parity `p` by `[x has parity p] - [y has parity p]`.
Source: arXiv:1607.08121, lines 1768–1797. -/
theorem isLadder_parityNumber_fermionHopping (p : ZMod 2) {x y : ZMod L × ZMod L}
    (path : (squareTorus L).Path x y) :
    IsLadder (parityNumber c hL p)
      ((if plaquetteParity hL x = p then 1 else 0) +
        (if plaquetteParity hL y = p then -1 else 0) : ℂ)
      ((torusSystem c hL).fermionHopping (fun _ ↦ parity ℂ) path) := by
  simpa [parityNumber] using
    (torusSystem c hL).isLadder_sum_matterEmb_fermionHopping (fun _ ↦ parity ℂ)
    (fun _ ↦ number ℂ) (fun _ ↦ commute_parity_number.symm)
    (fun _ _ ↦ isLadder_number_create) (fun _ _ ↦ isLadder_number_annihilate)
    (Finset.univ.filter fun v ↦ plaquetteParity hL v = p) path

/-- **The total number of fermions commutes with every hop.** Source: arXiv:1607.08121,
line 1803. -/
theorem commute_totalNumber_fermionHopping {x y : ZMod L × ZMod L}
    (path : (squareTorus L).Path x y) :
    Commute (parityNumber c hL 0 + parityNumber c hL 1)
      ((torusSystem c hL).fermionHopping (fun _ ↦ parity ℂ) path) := by
  refine IsLadder.commute (𝕜 := ℂ) ?_
  have h := (isLadder_parityNumber_fermionHopping c hL 0 path).add_left
    (isLadder_parityNumber_fermionHopping c hL 1 path)
  convert h using 1
  rcases zmod_two_eq_zero_or_eq_one (plaquetteParity hL x) with hx | hx <;>
  rcases zmod_two_eq_zero_or_eq_one (plaquetteParity hL y) with hy | hy <;>
  simp [hx, hy]

variable (lamGM : ℂ)

/-- **The hops forward of a link set**, `F_k = λ_GM Σ_e ψ†_x U_e ψ_y` over the links `e` of the
set `k` from `x` to `y`. Source: arXiv:1607.08121, lines 410–418 and 1764–1797. -/
def forwardHop (k : DigitalPart) :
    Matrix (TorusConfig L G (MatterConfig L)) (TorusConfig L G (MatterConfig L)) ℂ :=
  ∑ e with linkPart hL e = k,
    lamGM • (torusSystem c hL).fermionHopping (fun _ ↦ parity ℂ) (.forward e (.nil _))

/-- **The hops back of a link set**, `B_k = λ̄_GM Σ_e ψ†_y U_e† ψ_x` over the links `e` of the
set `k` from `x` to `y`. Source: arXiv:1607.08121, lines 410–418 and 1764–1797. -/
def backwardHop (k : DigitalPart) :
    Matrix (TorusConfig L G (MatterConfig L)) (TorusConfig L G (MatterConfig L)) ℂ :=
  ∑ e with linkPart hL e = k,
    star lamGM • (torusSystem c hL).fermionHopping (fun _ ↦ parity ℂ) (.backward e (.nil _))

variable (elec : Module.End ℂ (G →₀ ℂ))
  (helec : elec ∈ (GroupElement.gaugeLink (charRep c)).invariants) (lamE lamB m : ℂ)

/-- **The gauge–matter part of a link set is the sum of its hops**: `H_k = F_k + B_k`. Source:
arXiv:1607.08121, lines 433–446 and 1764–1797. -/
theorem parts_eq_twist {k : DigitalPart}
    (hk : k ∈ [evenHorizontal, evenVertical, oddHorizontal, oddVertical]) :
    parts c hL elec helec lamE lamB lamGM m k =
      twist (forwardHop c hL lamGM k) (backwardHop c hL lamGM k) 1 := by
  refine (partHamiltonian_torusPart_linkHopping hL _ _ _ _ _ _ _ _ _ _ hk).trans ?_
  rw [partLinks, Finset.sum_map_toList, twist, one_smul, inv_one, one_smul, forwardHop,
    backwardHop, ← Finset.sum_add_distrib]
  rfl

omit [NeZero L] [LinearOrder (ZMod L × ZMod L)] in
/-- The links of the even sets start at even vertices. Source: arXiv:1607.08121, line 663. -/
theorem plaquetteParity_eq_zero_of_linkPart {k : DigitalPart} (hk : k ∈ [evenHorizontal,
    evenVertical]) {e : (ZMod L × ZMod L) × Bool} (h : linkPart hL e = k) :
    plaquetteParity hL e.1 = 0 := by
  by_contra hne
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  simp only [linkPart, hne, ↓reduceIte] at h
  rcases hk with rfl | rfl <;> split_ifs at h

omit [NeZero L] [LinearOrder (ZMod L × ZMod L)] in
/-- The links of the odd sets start at odd vertices. Source: arXiv:1607.08121, line 663. -/
theorem plaquetteParity_eq_one_of_linkPart {k : DigitalPart} (hk : k ∈ [oddHorizontal,
    oddVertical]) {e : (ZMod L × ZMod L) × Bool} (h : linkPart hL e = k) :
    plaquetteParity hL e.1 = 1 := by
  by_contra hne
  have h0 := (zmod_two_eq_zero_or_eq_one (plaquetteParity hL e.1)).resolve_right hne
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  simp only [linkPart, h0, ↓reduceIte] at h
  rcases hk with rfl | rfl <;> split_ifs at h

/-- The hops forward of a set of links starting at vertices of parity `p` raise the number of
fermions of parity `p` by one. -/
theorem isLadder_forwardHop {k : DigitalPart} {p : ZMod 2}
    (hk : ∀ e, linkPart hL e = k → plaquetteParity hL e.1 = p) :
    IsLadder (parityNumber c hL p) (1 : ℂ) (forwardHop c hL lamGM k) :=
  IsLadder.sum _ fun e he ↦ by
    have hp := hk e (Finset.mem_filter.mp he).2
    have hd : plaquetteParity hL ((squareTorus L).dst e) ≠ p := by
      rw [plaquetteParity_dst, hp]
      exact zmod_two_add_one_ne p
    have hs : plaquetteParity hL ((squareTorus L).src e) = p := hp
    simpa [hs, hd] using (isLadder_parityNumber_fermionHopping c hL p
      (.forward e (.nil ((squareTorus L).dst e)))).smul lamGM

/-- The hops back of a set of links starting at vertices of parity `p` lower the number of
fermions of parity `p` by one. -/
theorem isLadder_backwardHop {k : DigitalPart} {p : ZMod 2}
    (hk : ∀ e, linkPart hL e = k → plaquetteParity hL e.1 = p) :
    IsLadder (parityNumber c hL p) (-1 : ℂ) (backwardHop c hL lamGM k) :=
  IsLadder.sum _ fun e he ↦ by
    have hp := hk e (Finset.mem_filter.mp he).2
    have hd : plaquetteParity hL ((squareTorus L).dst e) ≠ p := by
      rw [plaquetteParity_dst, hp]
      exact zmod_two_add_one_ne p
    have hs : plaquetteParity hL ((squareTorus L).src e) = p := hp
    simpa [hs, hd] using (isLadder_parityNumber_fermionHopping c hL p
      (.backward e (.nil ((squareTorus L).src e)))).smul (star lamGM)

/-- **The charge relations of appendix B hold on the model**: with `N_e`, `N_o` the numbers of
fermions at the even and odd vertices, `N_e F_k = F_k (N_e + 1)` and `N_e B_k = B_k (N_e - 1)`
for the even link sets, the same with `N_o` for the odd ones, and `N_e`, `N_o` commute. Source:
arXiv:1607.08121, lines 1764–1797. -/
theorem isChargedHopping :
    IsChargedHopping (parityNumber c hL 0) (parityNumber c hL 1) (forwardHop c hL lamGM)
      (backwardHop c hL lamGM) where
  even_F k hk := by
    simpa using (isLadder_forwardHop c hL lamGM fun _ ↦
      plaquetteParity_eq_zero_of_linkPart hL hk).mul_eq
  even_B k hk := by
    simpa [sub_eq_add_neg] using (isLadder_backwardHop c hL lamGM fun _ ↦
      plaquetteParity_eq_zero_of_linkPart hL hk).mul_eq
  odd_F k hk := by
    simpa using (isLadder_forwardHop c hL lamGM fun _ ↦
      plaquetteParity_eq_one_of_linkPart hL hk).mul_eq
  odd_B k hk := by
    simpa [sub_eq_add_neg] using (isLadder_backwardHop c hL lamGM fun _ ↦
      plaquetteParity_eq_one_of_linkPart hL hk).mul_eq
  commute := commute_parityNumber c hL 0 1

/-- **The total number of fermions commutes with the hopping** of every link set. Source:
arXiv:1607.08121, line 1803. -/
theorem commute_totalNumber_hops (k : DigitalPart) :
    Commute (parityNumber c hL 0 + parityNumber c hL 1) (forwardHop c hL lamGM k) ∧
      Commute (parityNumber c hL 0 + parityNumber c hL 1) (backwardHop c hL lamGM k) :=
  ⟨Commute.sum_right _ _ _ fun _ _ ↦
      (commute_totalNumber_fermionHopping c hL _).smul_right _,
    Commute.sum_right _ _ _ fun _ _ ↦ (commute_totalNumber_fermionHopping c hL _).smul_right _⟩

omit [LinearOrder (ZMod L × ZMod L)] in
/-- **The gauge transformation `V = Π_x u_x^{n_x}`** of the fermions, for nonzero numbers `u_x`:
it multiplies every configuration by the product of `u_x` over its occupied vertices
(`LGT.FiniteGroupFermion.coe_phaseGaugeUnit`). Source: arXiv:1607.08121, lines 1812–1819. -/
def phaseGaugeUnit (u : ZMod L × ZMod L → ℂ) (hu : ∀ x, u x ≠ 0) :
    (Matrix (TorusConfig L G (MatterConfig L)) (TorusConfig L G (MatterConfig L)) ℂ)ˣ where
  val := (torusSystem c hL).jwStringOn (fun v ↦ powNumber ℂ (u v)) Finset.univ
  inv := (torusSystem c hL).jwStringOn (fun v ↦ powNumber ℂ (u v)⁻¹) Finset.univ
  val_inv := by
    rw [jwStringOn_mul_jwStringOn]
    simp only [powNumber_mul_powNumber, mul_inv_cancel₀ (hu _), powNumber_one, jwStringOn_one]
  inv_val := by
    rw [jwStringOn_mul_jwStringOn]
    simp only [powNumber_mul_powNumber, inv_mul_cancel₀ (hu _), powNumber_one, jwStringOn_one]

omit [LinearOrder (ZMod L × ZMod L)] in
/-- **`V = Π_x u_x^{n_x}` is diagonal**: it is the diagonal matrix of the products of `u_x`
over the occupied vertices `x` of a configuration. -/
theorem coe_phaseGaugeUnit (u : ZMod L × ZMod L → ℂ) (hu : ∀ x, u x ≠ 0) :
    (phaseGaugeUnit c hL u hu : Matrix (TorusConfig L G (MatterConfig L))
        (TorusConfig L G (MatterConfig L)) ℂ) =
      Matrix.diagonal fun q : TorusConfig L G (MatterConfig L) ↦
        ∏ v, if (q.2 : ZMod L × ZMod L → Bool) v then u v else 1 :=
  GroupElement.matrixSystem_jwStringOn_diagEnd _ _ _ _

omit [LinearOrder (ZMod L × ZMod L)] in
/-- `V⁻¹` is the diagonal matrix of the products of `u_x⁻¹` over the occupied vertices. -/
theorem coe_phaseGaugeUnit_inv (u : ZMod L × ZMod L → ℂ) (hu : ∀ x, u x ≠ 0) :
    (↑(phaseGaugeUnit c hL u hu)⁻¹ : Matrix (TorusConfig L G (MatterConfig L))
        (TorusConfig L G (MatterConfig L)) ℂ) =
      Matrix.diagonal fun q : TorusConfig L G (MatterConfig L) ↦
        ∏ v, if (q.2 : ZMod L × ZMod L → Bool) v then (u v)⁻¹ else 1 :=
  GroupElement.matrixSystem_jwStringOn_diagEnd _ _ _ _

/-- `V` multiplies the hop from `x` to `y` by `u_x / u_y`. -/
theorem isPhased_phaseGaugeUnit (u : ZMod L × ZMod L → ℂ) (hu : ∀ x, u x ≠ 0)
    {x y : ZMod L × ZMod L} (path : (squareTorus L).Path x y) :
    IsPhased (phaseGaugeUnit c hL u hu : Matrix (TorusConfig L G (MatterConfig L))
        (TorusConfig L G (MatterConfig L)) ℂ) (u x / u y)
      ((torusSystem c hL).fermionHopping (fun _ ↦ parity ℂ) path) := by
  rw [div_eq_mul_inv]
  exact (torusSystem c hL).isPhased_jwStringOn_fermionHopping _ _ u (fun v ↦ (u v)⁻¹)
    (fun _ ↦ commute_powNumber_parity _) (fun _ _ ↦ isPhased_powNumber_create _)
    (fun v _ ↦ isPhased_powNumber_annihilate (inv_mul_cancel₀ (hu v))) path

/-- **`V = Π_x u_x^{n_x}` removes the twists `ζ_k = u_x / u_y`**: if the twist of the set of
every link from `x` to `y` is `u_x / u_y`, then `V F_k V⁻¹ = ζ_k F_k` and
`V B_k V⁻¹ = ζ_k⁻¹ B_k`. Source: arXiv:1607.08121, lines 1812–1819. -/
theorem isPhaseGauge (u : ZMod L × ZMod L → ℂ) (hu : ∀ x, u x ≠ 0) {ζ : DigitalPart → ℂ}
    (he : ∀ e, ζ (linkPart hL e) = u e.1 / u ((squareTorus L).dst e)) :
    IsPhaseGauge (phaseGaugeUnit c hL u hu) (forwardHop c hL lamGM) (backwardHop c hL lamGM)
      ζ := fun k _ ↦ by
  refine ⟨IsPhased.conj_eq _ (IsPhased.sum _ fun e hek ↦ ?_),
    IsPhased.conj_eq _ (IsPhased.sum _ fun e hek ↦ ?_)⟩
  · rw [← (Finset.mem_filter.mp hek).2, he]
    exact (isPhased_phaseGaugeUnit c hL u hu _).smul _
  · rw [← (Finset.mem_filter.mp hek).2, he, inv_div]
    exact (isPhased_phaseGaugeUnit c hL u hu _).smul _

/-- **The gauge transformation of the corrected twists**: when `ζ^L = ζ'^L = 1`,
`V = Π_x u_x^{n_x}` with `u = LGT.Digital.phaseGauge` removes the twists
`LGT.Digital.phaseFactor ζ ζ'` of appendix B. Source: arXiv:1607.08121, lines 1805–1819. -/
theorem isPhaseGauge_phaseGauge {ζ ζ' : ℂ} (hζ : ζ ≠ 0) (hζ' : ζ' ≠ 0) (h : ζ ^ L = 1)
    (h' : ζ' ^ L = 1) :
    IsPhaseGauge (phaseGaugeUnit c hL (phaseGauge hL ζ ζ') (phaseGauge_ne_zero hL hζ hζ'))
      (forwardHop c hL lamGM) (backwardHop c hL lamGM) (phaseFactor ζ ζ') :=
  isPhaseGauge c hL lamGM _ _ (phaseFactor_linkPart_eq_div hL hζ hζ' h h')

/-- The phased gauge–matter step of a link set, written with the part `H_k` of the model:
`W'_k = e^{w' N} e^{z H_k} e^{w N}`. Source: arXiv:1607.08121, lines 1381–1397. -/
theorem phasedStep_eq (N : Matrix (TorusConfig L G (MatterConfig L))
      (TorusConfig L G (MatterConfig L)) ℂ) (z w w' : ℂ) {k : DigitalPart}
    (hk : k ∈ [evenHorizontal, evenVertical, oddHorizontal, oddVertical]) :
    phasedStep N (forwardHop c hL lamGM) (backwardHop c hL lamGM) z w w' k =
      exp (w' • N) * exp (z • parts c hL elec helec lamE lamB lamGM m k) * exp (w • N) := by
  rw [phasedStep, parts_eq_twist c hL lamGM elec helec lamE lamB m hk]

/-- The untwisted step of a link set is the step `W_k = e^{z H_k}` of the model. -/
theorem twistedStep_one_eq (z : ℂ) {k : DigitalPart}
    (hk : k ∈ [evenHorizontal, evenVertical, oddHorizontal, oddVertical]) :
    twistedStep (forwardHop c hL lamGM) (backwardHop c hL lamGM) z (fun _ ↦ 1) k =
      exp (z • parts c hL elec helec lamE lamB lamGM m k) := by
  rw [twistedStep, parts_eq_twist c hL lamGM elec helec lamE lamB m hk]

/-- **Appendix B on the model**: when `e^{-wL} = e^{-w'L} = 1`, the four gauge–matter steps with
their phases, `W'_{oh} W'_{ov} W'_{eh} W'_{ev}` with `W'_k = e^{w' N_k} e^{z H_k} e^{w N_k}`
(`N_k` the number of fermions at the vertices of the parity of `k`), act on every `Y` with
`(N_e + N_o) Y = N Y` as `e^{(2w+2w')N} V W_{oh} W_{ov} W_{eh} W_{ev} V⁻¹`, with `V = Π_x u_x^{n_x}`
the gauge transformation of `LGT.Digital.phaseGauge`. For `w = -iθ`, `w' = -iθ'` and `z = -iτ`
the phase is `e^{-i(2θ+2θ')N}` and the condition is `e^{iLθ} = e^{iLθ'} = 1`: the phases have no
physical effect. Source: arXiv:1607.08121, lines 1758–1819. -/
theorem phased_gaugeMatter_mul_eq_conj (z w w' : ℂ) (hw : Complex.exp (-w) ^ L = 1)
    (hw' : Complex.exp (-w') ^ L = 1)
    {Y : Matrix (TorusConfig L G (MatterConfig L)) (TorusConfig L G (MatterConfig L)) ℂ} {N : ℂ}
    (hY : (parityNumber c hL 0 + parityNumber c hL 1) * Y = N • Y) :
    exp (w' • parityNumber c hL 1) *
          exp (z • parts c hL elec helec lamE lamB lamGM m oddHorizontal) *
          exp (w • parityNumber c hL 1) *
        (exp (w' • parityNumber c hL 1) *
          exp (z • parts c hL elec helec lamE lamB lamGM m oddVertical) *
          exp (w • parityNumber c hL 1)) *
        (exp (w' • parityNumber c hL 0) *
          exp (z • parts c hL elec helec lamE lamB lamGM m evenHorizontal) *
          exp (w • parityNumber c hL 0)) *
        (exp (w' • parityNumber c hL 0) *
          exp (z • parts c hL elec helec lamE lamB lamGM m evenVertical) *
          exp (w • parityNumber c hL 0)) * Y =
      Complex.exp ((2 * w + 2 * w') * N) •
        ((phaseGaugeUnit c hL (phaseGauge hL (Complex.exp (-w)) (Complex.exp (-w')))
            (phaseGauge_ne_zero hL (Complex.exp_ne_zero _) (Complex.exp_ne_zero _))).val *
          (exp (z • parts c hL elec helec lamE lamB lamGM m oddHorizontal) *
            exp (z • parts c hL elec helec lamE lamB lamGM m oddVertical) *
            exp (z • parts c hL elec helec lamE lamB lamGM m evenHorizontal) *
            exp (z • parts c hL elec helec lamE lamB lamGM m evenVertical)) *
          (phaseGaugeUnit c hL (phaseGauge hL (Complex.exp (-w)) (Complex.exp (-w')))
            (phaseGauge_ne_zero hL (Complex.exp_ne_zero _)
              (Complex.exp_ne_zero _)))⁻¹.val * Y) := by
  have h := phase_product_mul_eq_conj (isChargedHopping c hL lamGM)
    (fun k _ ↦ commute_totalNumber_hops c hL lamGM k) hY z w w' _
    (isPhaseGauge_phaseGauge c hL lamGM (Complex.exp_ne_zero _) (Complex.exp_ne_zero _) hw hw')
  simpa only [phasedStep_eq c hL lamGM elec helec lamE lamB m _ z w w'
      (k := oddHorizontal) (by simp),
    phasedStep_eq c hL lamGM elec helec lamE lamB m _ z w w' (k := oddVertical) (by simp),
    phasedStep_eq c hL lamGM elec helec lamE lamB m _ z w w' (k := evenHorizontal) (by simp),
    phasedStep_eq c hL lamGM elec helec lamE lamB m _ z w w' (k := evenVertical) (by simp),
    twistedStep_one_eq c hL lamGM elec helec lamE lamB m z (k := oddHorizontal) (by simp),
    twistedStep_one_eq c hL lamGM elec helec lamE lamB m z (k := oddVertical) (by simp),
    twistedStep_one_eq c hL lamGM elec helec lamE lamB m z (k := evenHorizontal) (by simp),
    twistedStep_one_eq c hL lamGM elec helec lamE lamB m z (k := evenVertical) (by simp)] using h

/-- **Appendix B on a state of `N` fermions**: when `e^{-wL} = e^{-w'L} = 1`, the four
gauge–matter steps with their phases act on every state `ψ` supported on the configurations
with `N` occupied vertices as `e^{(2w+2w')N} V W_{oh} W_{ov} W_{eh} W_{ev} V⁻¹`, where `V` is the
diagonal matrix of `Π_x u_x^{n_x}`, the product of `u_x` over the occupied vertices, with
`u = LGT.Digital.phaseGauge (e^{-w}) (e^{-w'})`. "Within our Hilbert space (since the total
number of fermions is conserved)" the middle phase is global, and the twists are gauged away.
Source: arXiv:1607.08121, lines 1758–1819. -/
theorem phased_gaugeMatter_mulVec_eq (z w w' : ℂ) (hw : Complex.exp (-w) ^ L = 1)
    (hw' : Complex.exp (-w') ^ L = 1) {N : ℕ} {ψ : TorusConfig L G (MatterConfig L) → ℂ}
    (hψ : ∀ q : TorusConfig L G (MatterConfig L), ψ q ≠ 0 →
      ∑ v, ((q.2 : ZMod L × ZMod L → Bool) v).toNat = N) :
    (exp (w' • parityNumber c hL 1) *
          exp (z • parts c hL elec helec lamE lamB lamGM m oddHorizontal) *
          exp (w • parityNumber c hL 1) *
        (exp (w' • parityNumber c hL 1) *
          exp (z • parts c hL elec helec lamE lamB lamGM m oddVertical) *
          exp (w • parityNumber c hL 1)) *
        (exp (w' • parityNumber c hL 0) *
          exp (z • parts c hL elec helec lamE lamB lamGM m evenHorizontal) *
          exp (w • parityNumber c hL 0)) *
        (exp (w' • parityNumber c hL 0) *
          exp (z • parts c hL elec helec lamE lamB lamGM m evenVertical) *
          exp (w • parityNumber c hL 0))) *ᵥ ψ =
      Complex.exp ((2 * w + 2 * w') * N) •
        ((Matrix.diagonal fun q : TorusConfig L G (MatterConfig L) ↦
              ∏ v, if (q.2 : ZMod L × ZMod L → Bool) v then
                phaseGauge hL (Complex.exp (-w)) (Complex.exp (-w')) v else 1) *
          (exp (z • parts c hL elec helec lamE lamB lamGM m oddHorizontal) *
            exp (z • parts c hL elec helec lamE lamB lamGM m oddVertical) *
            exp (z • parts c hL elec helec lamE lamB lamGM m evenHorizontal) *
            exp (z • parts c hL elec helec lamE lamB lamGM m evenVertical)) *
          Matrix.diagonal fun q : TorusConfig L G (MatterConfig L) ↦
            ∏ v, if (q.2 : ZMod L × ZMod L → Bool) v then
              (phaseGauge hL (Complex.exp (-w)) (Complex.exp (-w')) v)⁻¹
              else 1) *ᵥ ψ := by
  set Y : Matrix (TorusConfig L G (MatterConfig L)) (TorusConfig L G (MatterConfig L)) ℂ :=
    Matrix.of fun i _ ↦ ψ i
  have hcol : ∀ (A : Matrix (TorusConfig L G (MatterConfig L))
      (TorusConfig L G (MatterConfig L)) ℂ) (q : TorusConfig L G (MatterConfig L)),
      (A * Y) q q = (A *ᵥ ψ) q := fun A q ↦ by
    simp [Y, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  have hY : (parityNumber c hL 0 + parityNumber c hL 1) * Y = (N : ℂ) • Y := by
    ext i j
    rw [parityNumber_add_parityNumber, Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul]
    simp only [Y, Matrix.of_apply]
    by_cases h : ψ i = 0
    · simp [h]
    · rw [hψ i h]
  have h := phased_gaugeMatter_mul_eq_conj c hL lamGM elec helec lamE lamB m z w w' hw hw' hY
  funext q
  have hq := congrFun (congrFun h q) q
  rw [Matrix.smul_apply, hcol, hcol, coe_phaseGaugeUnit, coe_phaseGaugeUnit_inv] at hq
  rw [hq, Pi.smul_apply]

end FiniteGroupFermion

end LGT
