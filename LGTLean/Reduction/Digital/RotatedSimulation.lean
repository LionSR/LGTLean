/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Leakage.RotatedSimulation
import LGTLean.Reduction.Digital.ProtectedSimulation

/-!
# Digital simulation of a gauge theory with interlaced gauge transformations

A digital simulation of a lattice gauge theory has terms `T_i` that are not gauge invariant. The
Gauss laws `G_v`, with integer values, can be protected without a term in the Hamiltonian: after
every step `𝒮(t/N)` of a product formula one applies the gauge transformation
`R = e^{(2πi / M₀) Σ_v a_v G_v}` with integers `a_v`. The angles matter only modulo `2π`.

* `LGT.WindowTerms.norm_rotated_formula_pow_sub_starProjection_le`: for a state with `G_v = n₀` the
  part of the simulated state with `G_v ≠ n₀` has norm at most
  `(t / N) (M₀ + 2 γ + t γ (M₀ + 3 γ) z J) (Σ_{i ∈ t₀} c_i) ‖x‖`, where `t₀` contains the terms at
  `v` that change `G_v`, `z` is the number of vertices of one of them, and `J` bounds the terms at a
  vertex.
* The condition on the `a_v` is that every matrix element of a term that changes `G_v` changes
  `Σ_v a_v G_v` by an integer that is not a multiple of `M₀`. It is a condition for every term
  alone, and is satisfied with bounds that depend only on the locality of the terms
  (`LGT.exists_rotation_angles`): `M₀ = (w + 1)^n` for terms on connected sets of at most `z`
  vertices that change every `G_v` by at most `w`, on a lattice whose balls of radius `z - 1` have
  at most `n` vertices. For terms that move one charge along a link of a bipartite lattice, `M₀ = 2`
  and `a_v ∈ {0, 1}` are enough.

**Comparison with a linear energy penalty.** In `LGTLean.Reduction.Digital.ProtectedSimulation` the
Hamiltonian contains `λ Σ_v a_v G_v`. There the number of steps is proportional to `|λ| max a_v` for
every order of the formula, and `λ` grows with the precision, since the violation is of the order
`1 / λ`. Here neither a strength nor the size of the `a_v` enters: the norm of the violating part is
`O(t² / N)`, and its square, the probability, `O(t⁴ / N²)`, for every order. The bound contains no
truncation error, since it is a statement about the simulation with the cutoff.

*Sources.* Gauge transformations between the steps of a product formula: Tran, Su, Carney and
Taylor, arXiv:2006.16248, `main-arxiv.tex`, lines 722–852, with numerical results for the local
transformations. The protection by a linear penalty is that of arXiv:2007.00668. The bounds are not
in these sources.
-/

open Finset ManyBody ProductFormula
open scoped lp

noncomputable section

namespace LGT

namespace WindowTerms

variable {κ M V ι δ τ K : Type*} [AddCommGroup M] [Module ℂ M] [Fintype V] [DecidableEq V]
  {𝔄 : LocalNet ℂ V (Module.End ℂ M)} {b : Module.Basis κ ℂ M} {G : V → Module.End ℂ M}
  {q : V → κ → ℤ} [Fintype δ] [Fintype τ] [Fintype K] [DecidableEq K]
  {S : δ → Finset V} {Ω : δ → Module.End ℂ M} {ω : δ → κ → ℝ} {ε : δ → ℝ} {S' : τ → Finset V}
  {T : τ → Module.End ℂ M} {c : τ → ℝ} {f : ι → κ → ℕ} {D : ι → Finset V} {r : δ → Finset τ}
  {s : ι → Finset τ} {L : ℕ}
  (h : WindowTerms 𝔄 b (fun j ↦ ∀ i, f i j ≤ L) S Ω ω ε S' T c)
  (hG : ∀ v, G v ∈ 𝔄.region {v}) (hGb : ∀ v k, G v (b k) = (q v k : ℂ) • b k)
  (hS : ∀ d, (S d).Nonempty)
  (hr : ∀ d, ∀ i ∉ r d, ∀ k j, b.repr (T i (b k)) j ≠ 0 → ω d j = ω d k)
  (hrS : ∀ d, ∀ i ∈ r d, S d ⊆ S' i) (hD : ∀ i, (D i).Nonempty)
  (hf : ∀ i, IsHeight b T (f i) (s i)) (hs : ∀ i, ∀ a ∈ s i, D i ⊆ S' a)
  {d : δ → ℝ} (hd0 : ∀ i, 0 ≤ d i)
  (hd : ∀ i, ∀ a ∈ r i, ∀ j k, (∀ l, f l j ≤ L) → (∀ l, f l k ≤ L) → b.repr (T a (b k)) j ≠ 0 →
    |ω i j - ω i k| ≤ d i) {J : ℝ}
  (hJ : ∀ x, ∑ i with x ∈ S i, d i + 6 * ∑ i with x ∈ S' i, c i ≤ J)
  (grpD : δ → K) (grp : τ → K) [∀ a, DecidablePred fun j ↦ ∀ i, a ∈ s i → f i j ≤ L]
  {W : K → UnitaryFlow ℓ²(κ, ℂ)}
  (hW : ∀ κ, IsGeneratedBy b (W κ) (∑ d with grpD d = κ, Ω d +
    ∑ i with grp i = κ, ChargeTerms.truncatedTerm b T f s L i))
  {l : List (ℝ × K)} {γ : ℝ} (hγ : 0 ≤ γ) (hl : ∀ k, weight l k ≤ γ) {p : ℕ} (hp : 1 ≤ p)
  (hSp : ∀ A : K → ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ), IsOrder (productFormula A l) (∑ k, A k) p)
include h hG hGb hS hr hrS hD hf hs hd0 hd hJ hW hγ hl hp hSp

/-- **The Gauss law at a vertex in a digital simulation with interlaced gauge transformations.**
Let `H = Σ_d Ω_d + Σ_i T_i` with terms as in `LGT.WindowTerms`, bounded or not, where a term `T_i`
changes `Ω_d` only if its support contains that of `Ω_d`, and raises the height `f_j` only if its
support contains `D_j`. Cut the heights off at `L`, let `𝒮` be a product formula of any order
`p ≥ 1` over any grouping of the terms, with the weights at most `γ`, and after every step apply the
gauge transformation `R = e^{(2πi / M₀) Σ_u a_u G_u}`.

Let the terms outside `t₀` commute with `G_v`, and let every matrix element of a term in `t₀` that
changes the value of `G_v` change `Σ_u a_u G_u` by an integer that is not a multiple of `M₀`. Let
the terms of `t₀` act on at most `z` vertices, let `d_i` be the largest change of `Ω_i` under one
term within the cutoff, and let `Σ_{i : x ∈ S_i} d_i + 6 Σ_{i : x ∈ S'_i} c_i ≤ J` at every vertex.
For a state `x` of heights at most `L` with `G_v = n₀`, and `t ≥ 0`, the part of `(R 𝒮(t/N))^N x`
with `G_v ≠ n₀` has norm at most
`(t / N) (M₀ + 2 γ + t γ (M₀ + 3 γ) z J) (Σ_{i ∈ t₀} c_i) ‖x‖`. Neither the number of vertices nor
the size of the `a_u` enters. -/
theorem norm_rotated_formula_pow_sub_starProjection_le {a : V → ℤ} {M₀ : ℕ} (hM₀ : 0 < M₀) (v : V)
    {t₀ : Finset τ} {z : ℕ} (hz : ∀ i ∈ t₀, #(S' i) ≤ z) (ht₀v : ∀ i ∈ t₀, v ∈ S' i)
    (ht₀ : ∀ i ∉ t₀, Commute (T i) (G v))
    (ha : ∀ i ∈ t₀, ∀ k j, (∀ l, f l k ≤ L) → (∀ l, f l j ≤ L) → b.repr (T i (b k)) j ≠ 0 →
      q v j ≠ q v k → ¬(M₀ : ℤ) ∣ ∑ u, a u * (q u j - q u k))
    {t : ℝ} (ht : 0 ≤ t) {N : ℕ} (hN : 0 < N) {x : ℓ²(κ, ℂ)}
    (hx : ∀ i, x ∈ cutoffSpace fun j ↦ f i j ≤ L) {n₀ : ℤ}
    (hxv : x ∈ cutoffSpace fun j ↦ q v j = n₀) :
    ‖((chargeRotation (2 * Real.pi / M₀) (fun j ↦ ∑ u, a u * q u j) *
          UnitaryFlow.formula W l (t / N)) ^ N) x -
        (cutoffSpace fun j ↦ q v j = n₀).starProjection
          (((chargeRotation (2 * Real.pi / M₀) (fun j ↦ ∑ u, a u * q u j) *
            UnitaryFlow.formula W l (t / N)) ^ N) x)‖ ≤
      t / N * (M₀ + 2 * γ + t * (γ * (M₀ + 3 * γ) * (z * J))) * (∑ i ∈ t₀, c i) * ‖x‖ := by
  classical
  have hq : ∀ {u : V} {i : τ}, u ∉ S' i → ∀ k j, b.repr (T i (b k)) j ≠ 0 → q u j = q u k :=
    fun hu k j hj ↦ h.charge_eq hG hGb hu hj
  have hJ0 : 0 ≤ J := le_trans (add_nonneg (sum_nonneg fun i _ ↦ hd0 i)
    (mul_nonneg (by norm_num) (sum_nonneg fun i _ ↦ h.nonneg i))) (hJ v)
  have hct := (h.chargeTerms hG hGb hS hr hrS hD hf hs 0 0).compEnergy (Sum.inr : δ → V ⊕ δ)
  have hct' : ChargeTerms b Ω T c ω r f s fun i i' ↦ ¬Disjoint (S' i) (S' i') := hct
  -- the sums over the neighbours of a term
  have hsum : ∀ i ∈ t₀, ∑ d' with i ∈ r d', d d' + 6 * ∑ i' with ¬Disjoint (S' i) (S' i'), c i' ≤
      z * J := fun i hi ↦ by
    have h1 : ∑ d' with i ∈ r d', d d' ≤ ∑ x ∈ S' i, ∑ d' with x ∈ S d', d d' := by
      refine le_trans ?_ (sum_meeting_le hd0 (S' i))
      refine sum_le_sum_of_subset_of_nonneg (fun d' hd' ↦ ?_) fun d' _ _ ↦ hd0 d'
      have hd' := (mem_filter.1 hd').2
      obtain ⟨x, hx⟩ := hS d'
      exact mem_filter.2 ⟨mem_univ _, not_disjoint_iff.2 ⟨x, hx, hrS d' i hd' hx⟩⟩
    have h2 : ∑ i' with ¬Disjoint (S' i) (S' i'), c i' ≤
        ∑ x ∈ S' i, ∑ i' with x ∈ S' i', c i' := by
      refine le_trans (le_of_eq ?_) (sum_meeting_le h.nonneg (S' i))
      simp only [disjoint_comm]
    calc _ ≤ ∑ x ∈ S' i, (∑ d' with x ∈ S d', d d' + 6 * ∑ i' with x ∈ S' i', c i') := by
          rw [sum_add_distrib, ← mul_sum]; linarith
      _ ≤ ∑ x ∈ S' i, J := sum_le_sum fun x _ ↦ hJ x
      _ ≤ z * J := by
          rw [sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hz i hi)) hJ0
  have hB : ∀ i, ∃ B, ∀ k, (∀ l, f l k ≤ L) → |ω i k| ≤ B := fun i ↦ by
    obtain ⟨e, he⟩ := h.diag_bound i
    exact ⟨ε i + |e|, fun k hk ↦ by
      have h1 := abs_sub_abs_le_abs_sub (ω i k) e
      linarith [he k hk]⟩
  refine hct'.norm_rotated_formula_pow_sub_starProjection_le hd0 hd hB grpD grp hW hγ hl hp hSp
    (Q := q v) (n₀ := n₀) (t₀ := t₀) (fun i hi k j hj ↦ ?_)
    (fun i hi i' hi' ↦ not_disjoint_iff.2 ⟨v, ht₀v i hi, ht₀v i' hi'⟩) hsum hM₀
    (fun i hi k j hk hj hjk hne hdvd ↦ ha i hi k j hk hj hjk hne ?_) (fun i _ i' hi' ↦ ?_) ht hN hx
    hxv
  · exact_mod_cast Module.Basis.eq_of_commute_of_repr_ne_zero (hGb v) (ht₀ i hi) hj
  · simpa only [mul_sub, sum_sub_distrib] using hdvd
  · -- the charges at the vertices of a term and at the others
    have hi' := not_not.1 hi'
    refine ⟨fun j ↦ ∑ u ∈ (S' i')ᶜ, a u * q u j, fun j ↦ ∑ u ∈ S' i', a u * q u j,
      fun k ↦ (sum_compl_add_sum _ _).symm, fun k j hj ↦ sum_congr rfl fun u hu ↦ ?_,
      fun k j hj ↦ sum_congr rfl fun u hu ↦ ?_⟩
    · rw [hq (mem_compl.1 hu) k j hj]
    · rw [hq (Finset.disjoint_right.1 hi' hu) k j hj]

end WindowTerms

/-- **Angles that protect every local term.** Let commuting Gauss laws `G_v` with integer values
`q_v` be localized at the vertices, and let the balls of radius `z - 1` of the graph `Γ` have at
most `n` vertices. There are integers `1 ≤ a_v ≤ (w + 1)^{n - 1}` such that a matrix element of an
operator localized in a connected set of at most `z` vertices that changes the values of the Gauss
laws, each by at most `w`, changes `Σ_v a_v G_v` by an integer that is not a multiple of
`M₀ = (w + 1)^n`. The bounds do not depend on the number of vertices. -/
theorem exists_rotation_angles {κ M V : Type*} [AddCommGroup M] [Module ℂ M] [Fintype V]
    {𝔄 : LocalNet ℂ V (Module.End ℂ M)} {b : Module.Basis κ ℂ M}
    {G : V → Module.End ℂ M} {q : V → κ → ℤ} (hG : ∀ v, G v ∈ 𝔄.region {v})
    (hGb : ∀ v k, G v (b k) = (q v k : ℂ) • b k) (Γ : SimpleGraph V) {z n : ℕ}
    (hn : ∀ x, #(graphBall Γ x (z - 1)) ≤ n) (w : ℕ) :
    ∃ a : V → ℤ, (∀ v, 1 ≤ a v ∧ a v ≤ ((w : ℤ) + 1) ^ (n - 1)) ∧
      ∀ {Z : Finset V} {X : Module.End ℂ M}, X ∈ 𝔄.region Z → IsConnectedIn Γ Z → #Z ≤ z →
        ∀ k j, b.repr (X (b k)) j ≠ 0 → (∀ u, |q u j - q u k| ≤ w) → ∀ v, q v j ≠ q v k →
          ¬(((w + 1) ^ n : ℕ) : ℤ) ∣ ∑ u, a u * (q u j - q u k) := by
  classical
  obtain ⟨a, ha, key⟩ := exists_angles Γ hn w
  refine ⟨a, ha, fun {Z X} hX hZ hZz k j hj hw v hv ↦
    key Z (fun u ↦ q u j - q u k) hZ hZz (fun u hu ↦ ?_) hw fun h0 ↦
      hv (sub_eq_zero.1 (congrFun h0 v))⟩
  have h0 := 𝔄.commute_of_disjoint (disjoint_singleton_left.2 hu) (hG u) hX
  rw [sub_eq_zero]
  exact_mod_cast Module.Basis.eq_of_commute_of_repr_ne_zero (hGb u) h0.symm hj

end LGT

end
