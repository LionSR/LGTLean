/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SiteProducts
import LGTLean.Reduction.LocalTail
import QICLean.ManyBody.Sites.Lattice.Plane

/-!
# Local Hamiltonians in the plane with infinitely many states of a link

This file fixes the hypotheses under which a gap implies the area law for a Hamiltonian

`H = Σ_e u_e(k_e) + Σ_p T_p` on `ℓ²(𝔼 → κ)`

in two space dimensions, without a cutoff (`LGT.LocalCutoff.exists_configEntropy_le` in
`LGTLean/States/PlanarAreaLaw.lean`; see `docs/conjectures/area_law_general.md`). The hypotheses are
those of a local interaction (`LGT.LocalCutoff.IsLocalInteraction`), together with conditions on the
geometry and on the energies `u_e` (`LGT.LocalCutoff.IsPlanarHamiltonian`).

The elements of `𝔼` are called links. Each has a position `pos e` in a finite region `Λ` of the
plane, and at most `b` links have the same position. For the gauge theories `𝔼` is the set of links
of the lattice, at the position of the vertex where they begin; for a system of rotors `𝔼 = Λ`. The
entropies are those of the sets of links with position in a set of vertices.

The number of products of single-link operators in a term, `ManyBody.HasSiteProducts`, is **not** a
field. It enters only through the initial bound of the entropy of a rectangle.

## Main definitions

* `LGT.LocalCutoff.PlanarBounds` — the numbers on which the constant of the area law may depend.
* `LGT.LocalCutoff.IsPlanarHamiltonian` — **the hypotheses on the Hamiltonian**.
* `LGT.LocalCutoff.states` — the states of a link with height at most `M`, a finite set.

## Main results

* `LGT.LocalCutoff.IsPlanarHamiltonian.finite_height_le` — finitely many states below a height.
* `LGT.LocalCutoff.IsPlanarHamiltonian.log_card_states_le` — the logarithm of their number is at
  most `log Z + β c (1 + M)^a`.

The statements mention no gauge theory; the file moves to QICLean with `LGT.FluxTail`.
-/

open ManyBody Filter
open scoped lp InnerProductSpace

noncomputable section

namespace LGT

namespace LocalCutoff

/-- **A bounded diagonal term may be moved from the energy to the bounded operator.** -/
theorem _root_.LGT.FluxTail.IsGappedGroundState.of_add_diag {X : Type*} {d w : X → ℝ}
    {T W : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} {Ω : ℓ²(X, ℂ)} {E₀ Δ : ℝ}
    (hW : ∀ ψ x, W ψ x = (w x : ℂ) * ψ x)
    (h : FluxTail.IsGappedGroundState (fun x ↦ d x + w x) T Ω E₀ Δ) :
    FluxTail.IsGappedGroundState d (T + W) Ω E₀ Δ where
  norm_eq_one := h.norm_eq_one
  eigen x := by
    have h1 := h.eigen x
    change (d x : ℂ) * Ω x + (T Ω x + W Ω x) = _
    rw [hW, ← h1]
    push_cast
    ring
  gap y hy hy0 := by
    refine (h.gap y hy hy0).trans (le_of_eq ?_)
    have h1 : (⟪y, W y⟫_ℂ).re = ∑' x, w x * ‖y x‖ ^ 2 := by
      rw [lp.inner_eq_tsum, tsum_eq_sum (s := hy.toFinset) fun x hx ↦ ?_,
        tsum_eq_sum (s := hy.toFinset) fun x hx ↦ ?_, Complex.re_sum]
      · refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [hW, RCLike.inner_apply, mul_assoc, Complex.mul_conj, Complex.re_ofReal_mul,
          Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      · have h2 : y x = 0 := by simpa using hx
        rw [h2]
        simp
      · have h2 : y x = 0 := by simpa using hx
        rw [h2]
        simp
    rw [_root_.add_apply, inner_add_right, Complex.add_re, h1]
    simp only [add_mul]
    rw [(summable_diag hy d).tsum_add (summable_diag hy w)]
    ring

/-- **The bounds of a planar Hamiltonian**, the numbers on which constants may depend. -/
structure PlanarBounds where
  /-- the number of links at a position -/
  b : ℕ
  /-- the diameter of a term -/
  R : ℕ
  /-- the number of terms at a link -/
  n : ℕ
  /-- the norm of a term -/
  τ : ℝ
  /-- the growth of the energy with the height -/
  growth : ℕ → ℝ
  /-- the coefficient of the upper bound of the energy -/
  c : ℝ
  /-- the power in the upper bound of the energy -/
  a : ℕ
  /-- the inverse temperature of the partition function of a link -/
  β : ℝ
  /-- a bound of the partition function of a link -/
  Z : ℝ
  tendsto_growth : Tendsto growth atTop atTop
  τ_nonneg : 0 ≤ τ
  c_nonneg : 0 ≤ c
  β_nonneg : 0 ≤ β

variable {𝔼 κ P : Type*} [Fintype 𝔼] [DecidableEq 𝔼] [Fintype P]

/-- **The hypotheses on a Hamiltonian** `Σ_e u_e(k_e) + Σ_p T_p` in the plane, with the bounds `D`.

* `T_p` is a self-adjoint operator on the links in `S_p`, of norm at most `τ`; at most `n` terms act
  on a link, and a term raises the height `f` of a link by at most one (`IsLocalInteraction`);
* the positions of the links of a term are within distance `R` in the graph of the region, and at
  most `b` links have the same position;
* `u_e ≥ 0`, and `u_e` vanishes on the state `o`;
* `growth (f l) ≤ u_e(l) ≤ c (1 + f l)^a`;
* `Σ_l exp (-β u_e(l)) ≤ Z`, in terms of finite sums. -/
structure IsPlanarHamiltonian (D : PlanarBounds) {Λ : Finset (ℤ × ℤ)} (pos : 𝔼 → ↥Λ)
    (T : P → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (S : P → Finset 𝔼) (f : κ → ℕ) (u : 𝔼 → κ → ℝ)
    (o : κ) : Prop extends IsLocalInteraction T S f D.τ D.n where
  /-- The number of links at a position. -/
  card_pos_le : ∀ v, (Finset.univ.filter fun e ↦ pos e = v).card ≤ D.b
  /-- The diameter of a term. -/
  edist_le : ∀ p, ∀ e ∈ S p, ∀ e' ∈ S p, (planeDomainGraph Λ).edist (pos e) (pos e') ≤ D.R
  /-- The energy is nonnegative. -/
  energy_nonneg : ∀ e l, 0 ≤ u e l
  /-- The energy of the state `o`. -/
  energy_vacuum : ∀ e, u e o = 0
  /-- The energy grows with the height. -/
  growth_le : ∀ e l, D.growth (f l) ≤ u e l
  /-- The energy grows at most like a power of the height. -/
  energy_le : ∀ e l, u e l ≤ D.c * (1 + f l) ^ D.a
  /-- The partition function of a link. -/
  sum_exp_le : ∀ e (s : Finset κ), ∑ l ∈ s, Real.exp (-(D.β * u e l)) ≤ D.Z

namespace IsPlanarHamiltonian

variable {D : PlanarBounds} {Λ : Finset (ℤ × ℤ)} {pos : 𝔼 → ↥Λ}
  {T : P → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {S : P → Finset 𝔼} {f : κ → ℕ} {u : 𝔼 → κ → ℝ} {o : κ}

/-- The number of states in a finite set of states with height at most `M`. -/
theorem card_finset_le (h : IsPlanarHamiltonian D pos T S f u o) (e : 𝔼) {M : ℕ} {s : Finset κ}
    (hs : ∀ l ∈ s, f l ≤ M) :
    (s.card : ℝ) ≤ D.Z * Real.exp (D.β * (D.c * (1 + M) ^ D.a)) := by
  have h1 : (s.card : ℝ) * Real.exp (-(D.β * (D.c * (1 + M) ^ D.a))) ≤ D.Z := by
    rw [← nsmul_eq_mul]
    refine le_trans (Finset.card_nsmul_le_sum _ _ _ fun l hl ↦ ?_) (h.sum_exp_le e s)
    have h2 : (f l : ℝ) ≤ M := by exact_mod_cast hs l hl
    have h3 := h.energy_le e l
    have h4 : D.c * (1 + (f l : ℝ)) ^ D.a ≤ D.c * (1 + M) ^ D.a :=
      mul_le_mul_of_nonneg_left (by gcongr) D.c_nonneg
    exact Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left (h3.trans h4) D.β_nonneg))
  rwa [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)] at h1

/-- **Finitely many states have a height of at most `M`.** -/
theorem finite_height_le [Nonempty 𝔼] (h : IsPlanarHamiltonian D pos T S f u o) (M : ℕ) :
    {l | f l ≤ M}.Finite := by
  obtain ⟨e⟩ := ‹Nonempty 𝔼›
  by_contra hinf
  obtain ⟨m, hm⟩ := exists_nat_gt (D.Z * Real.exp (D.β * (D.c * (1 + M) ^ D.a)))
  obtain ⟨s, hs, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf m
  have := h.card_finset_le e (s := s) fun l hl ↦ hs hl
  rw [hcard] at this
  exact absurd hm this.not_gt

/-- The partition function is at least the weight of the vacuum. -/
theorem one_le_Z [Nonempty 𝔼] (h : IsPlanarHamiltonian D pos T S f u o) : 1 ≤ D.Z := by
  obtain ⟨e⟩ := ‹Nonempty 𝔼›
  simpa [h.energy_vacuum] using h.sum_exp_le e {o}

/-- **The logarithm of the number of states** with height at most `M` is at most
`log Z + β c (1 + M)^a`. -/
theorem log_card_le [Nonempty 𝔼] (h : IsPlanarHamiltonian D pos T S f u o) {M : ℕ} {s : Finset κ}
    (hs : ∀ l ∈ s, f l ≤ M) (hne : s.Nonempty) :
    Real.log s.card ≤ Real.log D.Z + D.β * (D.c * (1 + M) ^ D.a) := by
  have hZ := h.one_le_Z
  obtain ⟨e⟩ := ‹Nonempty 𝔼›
  rw [← Real.log_exp (D.β * (D.c * (1 + M) ^ D.a)),
    ← Real.log_mul (by linarith) (Real.exp_pos _).ne']
  exact Real.log_le_log (by exact_mod_cast hne.card_pos) (h.card_finset_le e hs)

end IsPlanarHamiltonian

open Classical in
/-- **The states of a link with height at most `M`**, as a finite set; empty if there are infinitely
many. -/
def states (f : κ → ℕ) (M : ℕ) : Finset κ :=
  if h : {l | f l ≤ M}.Finite then h.toFinset else ∅

namespace IsPlanarHamiltonian

variable {D : PlanarBounds} {Λ : Finset (ℤ × ℤ)} {pos : 𝔼 → ↥Λ}
  {T : P → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {S : P → Finset 𝔼} {f : κ → ℕ} {u : 𝔼 → κ → ℝ} {o : κ}

theorem mem_states [Nonempty 𝔼] (h : IsPlanarHamiltonian D pos T S f u o) {M : ℕ} {l : κ} :
    l ∈ states f M ↔ f l ≤ M := by
  simp [states, h.finite_height_le M]

/-- The logarithm of the number of the states with height at most `M`. It is zero if there are
none. -/
theorem log_card_states_le [Nonempty 𝔼] (h : IsPlanarHamiltonian D pos T S f u o) (M : ℕ) :
    Real.log (states f M).card ≤ Real.log D.Z + D.β * (D.c * (1 + M) ^ D.a) := by
  rcases (states f M).eq_empty_or_nonempty with h0 | hne
  · have h1 := D.c_nonneg
    have h2 := D.β_nonneg
    have h3 := Real.log_nonneg h.one_le_Z
    rw [h0, Finset.card_empty, Nat.cast_zero, Real.log_zero]
    positivity
  · exact h.log_card_le (fun l hl ↦ h.mem_states.1 hl) hne

/-- **The configurations with heights at most `M_e`** are the box of these states. -/
theorem range_boxConfig_states [Nonempty 𝔼] (h : IsPlanarHamiltonian D pos T S f u o)
    (M : 𝔼 → ℕ) : Set.range (boxConfig fun e ↦ states f (M e)) = heightBox f M := by
  ext k
  constructor
  · rintro ⟨x, rfl⟩ e
    exact h.mem_states.1 (x e).property
  · exact fun hk ↦ ⟨fun e ↦ ⟨k e, h.mem_states.2 (hk e)⟩, rfl⟩

end IsPlanarHamiltonian

end LocalCutoff

end LGT
