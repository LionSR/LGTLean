/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Leakage.WindowNet
import LGTLean.Reduction.GaussPenaltyColouring
import LGTLean.Rep.Intertwiner

/-!
# Linear protection of the Gauss laws in a theory with unbounded operators

The results of `LGTLean.Reduction.GaussPenaltyConservation` are estimates in operator norm, for
bounded Hamiltonians. In a theory with an unbounded electric field neither the electric energy nor
the Gauss laws are bounded. This file proves the linear protection for such a theory, for states of
bounded electric field, by comparison with the theory of a window.

The setting is a net `𝔄` of local algebras of operators, which may be unbounded, on a space with a
basis of configurations `κ`, with *heights* `f_i : κ → ℕ`, for `N₀` indices `i`, localized in sets
of vertices (`ManyBody.LocalNet.IsLocalHeight`). The Gauss laws `G_v` are the multiplications by
integer functions `q_v`. The Hamiltonian is
```
H = λ Σ_v a_v G_v + Σ_d Ω_d + Σ_i T_i
```
with local terms `Ω_d`, multiplications by real functions `ω_d`, and local terms `T_i` of norms at
most `c_i` (`LGT.WindowTerms`). Every `f_i` is raised at most by one, and only by terms of total
strength at most `χ`. The hypotheses on the unbounded operators concern only the window of the
configurations with all heights at most `k + m`: there the values of every `q_v` differ by less than
`w`, and `ω_d` differs from a constant by at most `ε_d`. The *oscillation* of `ω_d` enters, not its
size, since a constant has no effect on the evolution.

If every ball of radius `R - 1` of a graph `Γ`, in which the supports of the terms are connected,
has at most `N` vertices, there are integers `1 ≤ a_v ≤ w^{N - 1}` such that for
`ln 2 / 2 ≤ κ' < κ₀` and `λ ≥ κ' (R + 1) λ₁ / ln 2`, `λ₁ = 60 π e^{-κ'} J / (κ₀ - κ')`, for every
state `x` of heights at most `k` and every function `g` with `|g| ≤ 1`
```
‖g(G_v) e^{-itH} x - e^{-itH} g(G_v) x‖
  ≤ 2 ((λ₁ / λ) e^{κ₀ - κ'} + 10 |t| J e^{-κ' (R + 1)} + ε_m(t)) ‖x‖
```
(`LGT.WindowTerms.exists_linear_protection`). Here `J` bounds the sums `Σ e^{κ₀ |Z|} ‖h_Z‖` over the
terms at a vertex, with `ε_d` for `Ω_d` and `c_i` for `T_i`, and `ε_m(t)` is the truncation error
`√N₀ (χ|t|)^{m+1} / (m+1)! + N₀ (χ|t|)^{m+2} / (m+2)!`. For `m + 1 ≥ e² χ|t|` and
`m + 1 ≥ ln (2 N₀ / ε)` it is at most `ε` (`ManyBody.truncationError_le`). If `G_v = n` in the state
`x`, the part of `e^{-itH} x` with `G_v ≠ n` has at most the norm on the right
(`ManyBody.norm_sub_starProjection_le_of_commutator`).

This file mentions no gauge field; the instance is `LGTLean.Models.FluxMatter.GaussProtection`. The
source, arXiv:2007.00668, lines 148–280, considers finite-dimensional links.

## Main definitions

* `LGT.WindowTerms` — the terms of the Hamiltonian.

## Main results

* `LGT.WindowTerms.exists_linear_protection`.
* `LGT.WindowTerms.exists_linear_protection_cutoff` — in the theory with a cutoff, without a
  truncation error.
-/

open Finset NormedSpace
open scoped lp

noncomputable section

namespace LGT

open ManyBody ManyBody.Potential PeriodicAverage

/-- An operator that commutes with a multiplication operator changes the configuration only to those
of the same value. -/
theorem _root_.Module.Basis.eq_of_commute_of_repr_ne_zero {κ M : Type*} [AddCommGroup M]
    [Module ℂ M] {b : Module.Basis κ ℂ M} {X D : Module.End ℂ M} {g : κ → ℂ}
    (hD : ∀ k, D (b k) = g k • b k) (h : Commute X D) {k j : κ} (hj : b.repr (X (b k)) j ≠ 0) :
    g j = g k := by
  have h1 := b.repr_apply_eq_mul_of_apply_eq_smul D g hD (X (b k)) j
  rw [← mul_apply_eq_comp, ← h.eq, mul_apply_eq_comp, hD, map_smul, map_smul,
    Finsupp.smul_apply, smul_eq_mul] at h1
  exact (mul_right_cancel₀ hj h1).symm

variable {κ M : Type*} [AddCommGroup M] [Module ℂ M]
  {V : Type*} [Fintype V] [DecidableEq V] {ι : Type*} [Fintype ι]

/-- **The local terms of a Hamiltonian on a window** `p` of configurations: multiplications `Ω d`
by real functions `ω d` that differ on the window from a constant by at most `ε d`, and symmetric
terms `T i` of norm at most `c i`, with the supports `S d` and `S' i`. -/
structure WindowTerms (𝔄 : LocalNet ℂ V (Module.End ℂ M)) (b : Module.Basis κ ℂ M) (p : κ → Prop)
    {δ τ : Type*} (S : δ → Finset V) (Ω : δ → Module.End ℂ M) (ω : δ → κ → ℝ) (ε : δ → ℝ)
    (S' : τ → Finset V) (T : τ → Module.End ℂ M) (c : τ → ℝ) : Prop where
  /-- The multiplications are localized in `S d`. -/
  diag_mem : ∀ d, Ω d ∈ 𝔄.region (S d)
  /-- `Ω d` is the multiplication by `ω d`. -/
  diag_basis : ∀ d k, Ω d (b k) = (ω d k : ℂ) • b k
  /-- The bounds of the multiplications are nonnegative. -/
  diag_nonneg : ∀ d, 0 ≤ ε d
  /-- The function `ω d` differs from a constant by at most `ε d` on the window. -/
  diag_bound : ∀ d, ∃ e : ℝ, ∀ j, p j → |ω d j - e| ≤ ε d
  /-- The other terms are localized in `S' i`. -/
  mem : ∀ i, T i ∈ 𝔄.region (S' i)
  /-- The bounds of the other terms are nonnegative. -/
  nonneg : ∀ i, 0 ≤ c i
  /-- The other terms are bounded. -/
  bounded : ∀ i, IsL2Bounded b (T i) (c i)
  /-- The other terms are symmetric. -/
  symm : ∀ i x y, basisInner b (T i x) y = basisInner b x (T i y)

namespace WindowTerms

variable {𝔄 : LocalNet ℂ V (Module.End ℂ M)} {b : Module.Basis κ ℂ M} {f : ι → κ → ℕ}
  {D : ι → Finset V} {G : V → Module.End ℂ M} {q : V → κ → ℤ}

omit [Fintype ι] in
private theorem finite_range {p : κ → Prop} {q : κ → ℤ} {w : ℤ}
    (h : ∀ j j', p j → p j' → |q j - q j'| < w) :
    (Set.range fun j : {k // p k} ↦ q j).Finite := by
  rcases isEmpty_or_nonempty {k // p k} with h0 | ⟨⟨j₀⟩⟩
  · rw [Set.range_eq_empty]
    exact Set.finite_empty
  · refine (Set.finite_Icc (q j₀ - w) (q j₀ + w)).subset ?_
    rintro _ ⟨j, rfl⟩
    have h1 := abs_lt.mp (h j j₀ j.property j₀.property)
    exact ⟨by linarith, by linarith⟩

omit [Fintype ι] in
private theorem exists_bound {p : κ → Prop} {q : κ → ℤ} {w : ℤ}
    (h : ∀ j j', p j → p j' → |q j - q j'| < w) : ∃ C : ℝ, 0 ≤ C ∧ ∀ j, p j → |(q j : ℝ)| ≤ C := by
  obtain ⟨C, hC⟩ := ((finite_range h).image fun n : ℤ ↦ |(n : ℝ)|).bddAbove
  exact ⟨max C 0, le_max_right _ _, fun j hj ↦
    (hC ⟨q j, ⟨⟨j, hj⟩, rfl⟩, rfl⟩).trans (le_max_left _ _)⟩

variable (hf : 𝔄.IsLocalHeight b f D) (hG : ∀ v, G v ∈ 𝔄.region {v})
  (hGb : ∀ v k, G v (b k) = (q v k : ℂ) • b k) {k m : ℕ} {w : ℤ}
  (hq : ∀ v j j', (∀ i, f i j ≤ k + m) → (∀ i, f i j' ≤ k + m) → |q v j - q v j'| < w)

section Window

include hG hGb hq

omit [Fintype V] [DecidableEq V] [Fintype ι] in
/-- The Gauss laws on the window. -/
private theorem isGaussFamily_window :
    IsGaussFamily (LocalNet.windowNet hf (k + m))
      fun v ↦ windowDiagonal (fun j ↦ ∀ i, f i j ≤ k + m) fun j ↦ (q v j : ℂ) where
  isSelfAdjoint v := by
    obtain ⟨C, -, hC⟩ := exists_bound (hq v)
    have h := isSelfAdjoint_diagonalL2 (g := fun j : {j // ∀ i, f i j ≤ k + m} ↦ (q v j : ℝ))
      fun j ↦ hC j j.property
    simpa only [windowDiagonal, Complex.ofReal_intCast] using h
  hasIntegerSpectrum v :=
    hasIntegerSpectrum_diagonalL2 (q := fun j : {j // ∀ i, f i j ≤ k + m} ↦ q v j)
      (finite_range (hq v))
  mem_region v := by
    obtain ⟨C, hC0, hC⟩ := exists_bound (hq v)
    rw [← windowOp_eq_diagonalL2 (hGb v)]
    refine LocalNet.windowOp_mem_windowNet hf (hG v) hC0 ?_
    rw [windowEnd_eq_diagonalEnd fun k _ ↦ hGb v k]
    exact isL2Bounded_diagonalEnd hC0 fun j ↦ by
      rw [← Complex.ofReal_intCast, Complex.norm_real]
      exact hC j j.property

end Window

variable {δ τ : Type*} [Fintype δ] [Fintype τ] {S : δ → Finset V} {Ω : δ → Module.End ℂ M}
  {ω : δ → κ → ℝ} {ε : δ → ℝ} {S' : τ → Finset V} {T : τ → Module.End ℂ M} {c : τ → ℝ}

omit [Fintype ι] [DecidableEq V] in
include hGb in
/-- The linear combination of the Gauss laws is a multiplication operator. -/
theorem smul_sum_smul_apply_basis (lam : ℝ) (a : V → ℤ) (j : κ) :
    (lam • ∑ u, (a u : ℝ) • G u) (b j) = ((lam * ∑ u, (a u : ℝ) * q u j : ℝ) : ℂ) • b j := by
  rw [LinearMap.smul_apply, LinearMap.sum_apply]
  simp only [LinearMap.smul_apply, hGb, ← Complex.coe_smul (_ : ℝ), smul_smul, ← sum_smul]
  congr 1
  push_cast
  rfl

omit [Fintype ι] [DecidableEq V] in
include hGb in
/-- The Hamiltonian is a multiplication operator up to the bounded terms. -/
theorem isDiagonalAddTerms {p : κ → Prop} (h : WindowTerms 𝔄 b p S Ω ω ε S' T c) (lam : ℝ)
    (a : V → ℤ) :
    IsDiagonalAddTerms b (lam • ∑ u, (a u : ℝ) • G u + (∑ d, Ω d + ∑ i, T i))
      (fun j ↦ lam * ∑ u, (a u : ℝ) * q u j + ∑ d, ω d j) T c where
  apply_basis j := by
    rw [← add_assoc, LinearMap.add_apply, LinearMap.add_apply, smul_sum_smul_apply_basis hGb,
      LinearMap.sum_apply, LinearMap.sum_apply]
    congr 1
    simp only [h.diag_basis, ← sum_smul, ← add_smul]
    congr 1
    push_cast
    rfl
  nonneg := h.nonneg
  bounded := h.bounded
  symm := h.symm

include hf hG hGb hq

omit [Fintype ι] in
/-- The protection in the bounded theory of the window: the Hamiltonian of the window is, up to a
constant, a bounded operator `B` whose evolution nearly conserves the functions of the charges. -/
private theorem exists_window_protection (hw : 1 ≤ w) (Γ : SimpleGraph V) {R N : ℕ} (hR : 1 ≤ R)
    (hN : ∀ x, #(graphBall Γ x (R - 1)) ≤ N) :
    ∃ a : V → ℤ, (∀ v, 1 ≤ a v ∧ a v ≤ w ^ (N - 1)) ∧
      ∀ {δ τ : Type*} [Fintype δ] [Fintype τ] {S : δ → Finset V} {Ω : δ → Module.End ℂ M}
        {ω : δ → κ → ℝ} {ε : δ → ℝ} {S' : τ → Finset V} {T : τ → Module.End ℂ M} {c : τ → ℝ}
        {κ₀ κ' lam J : ℝ},
        WindowTerms 𝔄 b (fun j ↦ ∀ i, f i j ≤ k + m) S Ω ω ε S' T c →
        (∀ d, IsConnectedIn Γ (S d)) → (∀ i, IsConnectedIn Γ (S' i)) →
        0 < lam → Real.log 2 ≤ 2 * κ' → κ' < κ₀ → 0 ≤ J →
        (∀ x, ∑ d with x ∈ S d, Real.exp (κ₀ * #(S d)) * ε d +
          ∑ i with x ∈ S' i, Real.exp (κ₀ * #(S' i)) * c i ≤ J) →
        κ' * (R + 1) / Real.log 2 * energyScale J κ₀ κ' ≤ lam →
        ∃ (B : _ →L[ℂ] _) (z : ℂ),
          B = extendL2 (windowBasis _) (windowEnd b (fun j ↦ ∀ i, f i j ≤ k + m)
            (lam • ∑ u, (a u : ℝ) • G u + (∑ d, Ω d + ∑ i, T i))) - z • 1 ∧
          (∃ W, 0 ≤ W ∧ ∀ j, (∀ i, f i j ≤ k + m) →
            |lam * ∑ u, (a u : ℝ) * q u j + ∑ d, ω d j| ≤ W) ∧
          ∀ (v : V) {g : ℤ → ℂ}, (∀ n, ‖g n‖ ≤ 1) → ∀ t : ℝ,
            ‖flow B t (windowDiagonal _ fun j ↦ g (q v j)) - windowDiagonal _ fun j ↦ g (q v j)‖ ≤
              2 * (energyScale J κ₀ κ' / lam * Real.exp (κ₀ - κ') +
                10 * |t| * J * Real.exp (-(κ' * (R + 1)))) := by
  classical
  have hGW := isGaussFamily_window hf hG hGb hq
  obtain ⟨a, ha, key⟩ := hGW.exists_linear_protection_of_commute hw
    (fun u μ hμ ν hν ↦ by
      obtain ⟨j, rfl⟩ := exists_eq_of_mem_spectrum_diagonalL2 (finite_range (hq u)) hμ
      obtain ⟨j', rfl⟩ := exists_eq_of_mem_spectrum_diagonalL2 (finite_range (hq u)) hν
      exact_mod_cast hq u j j' j.property j'.property) Γ hR hN
  refine ⟨a, ha, fun {δ τ _ _ S Ω ω ε S' T c κ₀ κ' lam J} h hS hS' hl hκ' hκ hJ0 hJ hlam ↦ ?_⟩
  set p : κ → Prop := fun j ↦ ∀ i, f i j ≤ k + m with hp
  choose e he using h.diag_bound
  choose C hC0 hC using fun v ↦ exists_bound (hq v)
  have hD := h.isDiagonalAddTerms hGb lam a
  -- the diagonal part is bounded on the window
  have hωb : ∀ d j, p j → |ω d j| ≤ ε d + |e d| := fun d j hj ↦ by
    have := abs_sub_abs_le_abs_sub (ω d j) (e d)
    linarith [he d j hj]
  have hωd0 : ∀ d, 0 ≤ ε d + |e d| := fun d ↦ add_nonneg (h.diag_nonneg d) (abs_nonneg _)
  have hWb : ∀ j, p j → |lam * ∑ u, (a u : ℝ) * q u j + ∑ d, ω d j| ≤
      lam * ∑ u, |(a u : ℝ)| * C u + ∑ d, (ε d + |e d|) := fun j hj ↦ by
    refine (abs_add_le _ _).trans (add_le_add ?_ ((abs_sum_le_sum_abs _ _).trans
      (sum_le_sum fun d _ ↦ hωb d j hj)))
    rw [abs_mul, abs_of_pos hl]
    refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans
      (sum_le_sum fun u _ ↦ ?_)) hl.le
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hC u j hj) (abs_nonneg _)
  have hW0 : 0 ≤ lam * ∑ u, |(a u : ℝ)| * C u + ∑ d, (ε d + |e d|) :=
    add_nonneg (mul_nonneg hl.le (sum_nonneg fun u _ ↦ mul_nonneg (abs_nonneg _) (hC0 u)))
      (sum_nonneg fun d _ ↦ hωd0 d)
  -- the terms on the window
  let hd : δ → ℓ²({j // p j}, ℂ) →L[ℂ] ℓ²({j // p j}, ℂ) := fun d ↦
    windowDiagonal p fun j ↦ ((ω d j - e d : ℝ) : ℂ)
  let ht : τ → ℓ²({j // p j}, ℂ) →L[ℂ] ℓ²({j // p j}, ℂ) := fun i ↦ windowOp b p (T i)
  have hdn : ∀ d (j : {j // p j}), ‖((ω d j - e d : ℝ) : ℂ)‖ ≤ ε d := fun d j ↦ by
    rw [Complex.norm_real]
    exact he d j j.property
  have hωc : ∀ d (j : {j // p j}), ‖((ω d j : ℝ) : ℂ)‖ ≤ ε d + |e d| := fun d j ↦ by
    rw [Complex.norm_real]
    exact hωb d j j.property
  have hdeq : ∀ d, hd d = windowOp b p (Ω d) - (e d : ℂ) • 1 := fun d ↦ by
    rw [windowOp_eq_diagonalL2 (h.diag_basis d), eq_sub_iff_add_eq, ← diagonalL2_const,
      diagonalL2_add (hdn d) (C' := |e d|) fun _ ↦ by rw [Complex.norm_real]; exact le_rfl]
    simp
  have hdb : ∀ d, IsL2Bounded (windowBasis p) (windowEnd b p (Ω d)) (ε d + |e d|) := fun d ↦ by
    rw [windowEnd_eq_diagonalEnd fun k _ ↦ h.diag_basis d k]
    exact isL2Bounded_diagonalEnd (hωd0 d) (hωc d)
  have htb : ∀ i, IsL2Bounded (windowBasis p) (windowEnd b p (T i)) (c i) := fun i ↦
    isL2Bounded_windowEnd (h.bounded i)
  have hGn : ∀ u (j : {j // p j}), ‖(q u j : ℂ)‖ ≤ C u := fun u j ↦ by
    rw [← Complex.ofReal_intCast, Complex.norm_real]
    exact hC u j j.property
  have hGb' : ∀ u, IsL2Bounded (windowBasis p) (windowEnd b p (G u)) (C u) := fun u ↦ by
    rw [windowEnd_eq_diagonalEnd fun k _ ↦ hGb u k]
    exact isL2Bounded_diagonalEnd (hC0 u) (hGn u)
  -- the Hamiltonian on the window
  have hB : lam • ∑ u, (a u : ℝ) • windowDiagonal p (fun j ↦ (q u j : ℂ)) +
      ∑ i, Sum.elim hd ht i =
      extendL2 (windowBasis p) (windowEnd b p
        (lam • ∑ u, (a u : ℝ) • G u + (∑ d, Ω d + ∑ i, T i))) - (∑ d, (e d : ℂ)) • 1 := by
    refine clm_ext_basis (windowBasis p) fun j ↦ ?_
    have hG' : ∀ u, windowDiagonal p (fun j ↦ (q u j : ℂ)) = windowOp b p (G u) := fun u ↦
      (windowOp_eq_diagonalL2 (hGb u)).symm
    have h1 := windowOp_toL2_basis (hD.isL2Bounded_window hW0 hWb) j
    rw [windowOp] at h1
    rw [sub_apply]
    refine Eq.trans ?_ (congrArg (· - _) h1.symm)
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, hdeq, hG', add_apply, smul_apply,
      sum_apply, sub_apply, ht, windowOp_toL2_basis (hGb' _) j, windowOp_toL2_basis (hdb _) j,
      windowOp_toL2_basis (htb _) j, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.sum_apply, map_add, map_sum, sum_sub_distrib, sum_smul, one_apply_eq_self,
      ← Complex.coe_smul (_ : ℝ), map_smul]
    have aux : ∀ y₁ y₂ y₃ y₄ : ℓ²({j // p j}, ℂ), y₁ + (y₂ - y₄ + y₃) = y₁ + (y₂ + y₃) - y₄ :=
      fun y₁ y₂ y₃ y₄ ↦ by abel
    exact aux _ _ _ _
  refine ⟨_, _, hB, ⟨_, hW0, hWb⟩, fun v g hg t ↦ ?_⟩
  -- the function of the charge
  let g' : ℂ → ℂ := Function.extend (fun n : ℤ ↦ (n : ℂ)) g 0
  have hg' : ∀ n : ℤ, g' n = g n := fun n ↦
    Function.Injective.extend_apply Int.cast_injective g 0 n
  obtain ⟨P, hP⟩ := exists_aeval_diagonalL2 (g := fun j : {j // p j} ↦ (q v j : ℂ)) (by
    refine ((finite_range (hq v)).image fun n : ℤ ↦ (n : ℂ)).subset ?_
    rintro _ ⟨j, rfl⟩
    exact ⟨q v j, ⟨j, rfl⟩, rfl⟩) g'
  simp only [hg'] at hP
  have hK1 : diagonalL2 (fun j : {j // p j} ↦ g (q v j)) ∈
      Algebra.adjoin ℂ {diagonalL2 fun j : {j // p j} ↦ (q v j : ℂ)} := by
    rw [← hP]
    exact Polynomial.aeval_mem_adjoin_singleton _ _
  have hKn : ‖diagonalL2 (fun j : {j // p j} ↦ g (q v j))‖ ≤ 1 :=
    norm_diagonalL2_le zero_le_one fun j ↦ hg _
  have h1 := key (T := Sum.elim S S') (h := Sum.elim hd ht) (κ₀ := κ₀) (κ' := κ') (lam := lam)
    (J := J) (star_gather (Equiv.refl _) (fun _ ↦ rfl) (by
      rintro (d | i)
      · exact (isSelfAdjoint_diagonalL2 (g := fun j : {j // p j} ↦ ω d j - e d)
          fun j ↦ he d j j.property).star_eq.symm
      · exact (isSelfAdjoint_extendL2 (htb i) (basisInner_windowEnd (h.symm i))).star_eq.symm))
    (by
      rintro (d | i)
      · change hd d ∈ _
        rw [hdeq]
        exact sub_mem (LocalNet.windowOp_mem_windowNet hf (h.diag_mem d) (hωd0 d) (hdb d))
          (Subalgebra.smul_mem _ (one_mem _) _)
      · exact LocalNet.windowOp_mem_windowNet hf (h.mem i) (h.nonneg i) (htb i))
    (by rintro (d | i); exacts [hS d, hS' i]) hl hκ' hκ hJ0
    (fun x ↦ by
      refine le_trans ?_ (hJ x)
      simp only [sum_filter, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
      refine add_le_add (sum_le_sum fun d _ ↦ ?_) (sum_le_sum fun i _ ↦ ?_)
      · by_cases h0 : x ∈ S d
        · exact (ite_eq_left h0).trans_le ((mul_le_mul_of_nonneg_left
            (norm_diagonalL2_le (h.diag_nonneg d) (hdn d)) (Real.exp_pos _).le).trans_eq
              (ite_eq_left h0).symm)
        · exact ((ite_eq_right h0).trans (ite_eq_right h0).symm).le
      · by_cases h0 : x ∈ S' i
        · exact (ite_eq_left h0).trans_le ((mul_le_mul_of_nonneg_left
            (norm_extendL2_le (h.nonneg i) (htb i)) (Real.exp_pos _).le).trans_eq
              (ite_eq_left h0).symm)
        · exact ((ite_eq_right h0).trans (ite_eq_right h0).symm).le)
    hlam (Algebra.adjoin_le (Set.singleton_subset_iff.mpr (hGW.mem_region v)) hK1)
    (fun X hX ↦ Algebra.commute_of_mem_adjoin_singleton_of_commute hK1 hX) t
  have hE : 0 ≤ energyScale J κ₀ κ' := by
    have := sub_pos.mpr hκ
    rw [energyScale]
    positivity
  refine h1.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  linarith

/-- **Linear protection of the Gauss laws in a theory with unbounded operators.** Let the heights
`f i` be localized, and on the window of the configurations of heights at most `k + m` let the
values of every charge `q v` lie in an interval of length less than `w`. Let every ball of radius
`R - 1` of the graph `Γ` have at most `N` vertices, `R ≥ 1`. There are integers
`1 ≤ a_v ≤ w^{N - 1}` with the following property. Let `H = λ Σ_v a_v G_v + Σ_d Ω_d + Σ_i T_i` with
terms as in `LGT.WindowTerms` whose supports are connected in `Γ`, with
`Σ_{d : x ∈ S_d} e^{κ₀ |S_d|} ε_d + Σ_{i : x ∈ S'_i} e^{κ₀ |S'_i|} c_i ≤ J` at every vertex `x`,
`ln 2 / 2 ≤ κ' < κ₀` and `λ ≥ κ' (R + 1) λ₁ / ln 2`, `λ₁ = 60 π e^{-κ'} J / (κ₀ - κ')`, and let
every `f i` be raised only by terms with `Σ c_i ≤ χ`, by at most one. Then for the unitary group `U`
generated by `H`, every state `x` of heights at most `k`, every vertex `v`, every function `g` with
`|g| ≤ 1` and all times `t`
`‖g(G_v) U(t) x - U(t) g(G_v) x‖ ≤`
`(2 ((λ₁ / λ) e^{κ₀ - κ'} + 10 |t| J e^{-κ' (R + 1)}) + 2 ε_m(t)) ‖x‖`. -/
theorem exists_linear_protection (hw : 1 ≤ w) (Γ : SimpleGraph V) {R N : ℕ} (hR : 1 ≤ R)
    (hN : ∀ x, #(graphBall Γ x (R - 1)) ≤ N) :
    ∃ a : V → ℤ, (∀ v, 1 ≤ a v ∧ a v ≤ w ^ (N - 1)) ∧
      ∀ {δ τ : Type*} [Fintype δ] [Fintype τ] {S : δ → Finset V} {Ω : δ → Module.End ℂ M}
        {ω : δ → κ → ℝ} {ε : δ → ℝ} {S' : τ → Finset V} {T : τ → Module.End ℂ M} {c : τ → ℝ}
        {κ₀ κ' lam J χ : ℝ} {s : ι → Finset τ} {U : UnitaryFlow ℓ²(κ, ℂ)},
        WindowTerms 𝔄 b (fun j ↦ ∀ i, f i j ≤ k + m) S Ω ω ε S' T c →
        (∀ d, IsConnectedIn Γ (S d)) → (∀ i, IsConnectedIn Γ (S' i)) →
        0 < lam → Real.log 2 ≤ 2 * κ' → κ' < κ₀ → 0 ≤ J →
        (∀ x, ∑ d with x ∈ S d, Real.exp (κ₀ * #(S d)) * ε d +
          ∑ i with x ∈ S' i, Real.exp (κ₀ * #(S' i)) * c i ≤ J) →
        κ' * (R + 1) / Real.log 2 * energyScale J κ₀ κ' ≤ lam →
        (∀ i, IsHeight b T (f i) (s i)) → 0 ≤ χ → (∀ i, ∑ l ∈ s i, c l ≤ χ) →
        IsGeneratedBy b U (lam • ∑ u, (a u : ℝ) • G u + (∑ d, Ω d + ∑ i, T i)) →
        ∀ (v : V) {g : ℤ → ℂ}, (∀ n, ‖g n‖ ≤ 1) → ∀ {x : ℓ²(κ, ℂ)},
        (∀ i, x ∈ cutoffSpace fun j ↦ f i j ≤ k) → ∀ t : ℝ,
        ‖diagonalL2 (fun j ↦ g (q v j)) (U t x) - U t (diagonalL2 (fun j ↦ g (q v j)) x)‖ ≤
          (2 * (energyScale J κ₀ κ' / lam * Real.exp (κ₀ - κ') +
              10 * |t| * J * Real.exp (-(κ' * (R + 1)))) +
            2 * truncationError (Fintype.card ι) χ m t) * ‖x‖ := by
  obtain ⟨a, ha, key⟩ := exists_window_protection hf hG hGb hq hw Γ hR hN
  refine ⟨a, ha, fun h hS hS' hl hκ' hκ hJ0 hJ hlam hh hχ0 hχ hU v g hg x hx t ↦ ?_⟩
  obtain ⟨B, z, hB, ⟨W, hW0, hWb⟩, h1⟩ := key h hS hS' hl hκ' hκ hJ0 hJ hlam
  refine (hU.norm_diagonal_commutator_le (h.isDiagonalAddTerms hGb _ a) hh hχ0 hχ (k := k) (m := m)
    hW0 hWb (g := fun j ↦ g (q v j)) (fun j ↦ hg _) hB hx t).trans
      (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  rw [mul_one]
  exact add_le_add (h1 v hg t) le_rfl

omit [Fintype ι] hq in
/-- **Linear protection of the Gauss laws in the theory with a cutoff, without a truncation error.**
In the situation of `LGT.WindowTerms.exists_linear_protection`, with heights at most `L` in place of
`k + m`, replace every `T_i` by a term `T'_i` of norm at most `c_i` with the same matrix elements
between configurations of heights at most `L`, that does not lead out of these configurations, such
as `P_i T_i P_i` with the projection `P_i` onto the heights at most `L` among those that `T_i`
changes. Then for every state `x` of heights at most `L` and all times `t`
`‖g(G_v) U'(t) x - U'(t) g(G_v) x‖ ≤ 2 ((λ₁ / λ) e^{κ₀ - κ'} + 10 |t| J e^{-κ' (R + 1)}) ‖x‖`. The
number of heights does not enter, and no strength of the terms that raise a height. -/
theorem exists_linear_protection_cutoff {L : ℕ}
    (hq : ∀ v j j', (∀ i, f i j ≤ L) → (∀ i, f i j' ≤ L) → |q v j - q v j'| < w) (hw : 1 ≤ w)
    (Γ : SimpleGraph V) {R N : ℕ} (hR : 1 ≤ R) (hN : ∀ x, #(graphBall Γ x (R - 1)) ≤ N) :
    ∃ a : V → ℤ, (∀ v, 1 ≤ a v ∧ a v ≤ w ^ (N - 1)) ∧
      ∀ {δ τ : Type*} [Fintype δ] [Fintype τ] {S : δ → Finset V} {Ω : δ → Module.End ℂ M}
        {ω : δ → κ → ℝ} {ε : δ → ℝ} {S' : τ → Finset V} {T T' : τ → Module.End ℂ M} {c : τ → ℝ}
        {κ₀ κ' lam J : ℝ} {U : UnitaryFlow ℓ²(κ, ℂ)},
        WindowTerms 𝔄 b (fun j ↦ ∀ i, f i j ≤ L) S Ω ω ε S' T c →
        (∀ d, IsConnectedIn Γ (S d)) → (∀ i, IsConnectedIn Γ (S' i)) →
        0 < lam → Real.log 2 ≤ 2 * κ' → κ' < κ₀ → 0 ≤ J →
        (∀ x, ∑ d with x ∈ S d, Real.exp (κ₀ * #(S d)) * ε d +
          ∑ i with x ∈ S' i, Real.exp (κ₀ * #(S' i)) * c i ≤ J) →
        κ' * (R + 1) / Real.log 2 * energyScale J κ₀ κ' ≤ lam →
        (∀ i, IsL2Bounded b (T' i) (c i)) →
        (∀ i x y, basisInner b (T' i x) y = basisInner b x (T' i y)) →
        (∀ i k j, (∀ l, f l k ≤ L) → (∀ l, f l j ≤ L) →
          b.repr (T' i (b k)) j = b.repr (T i (b k)) j) →
        (∀ i k j, b.repr (T' i (b k)) j ≠ 0 → (∀ l, f l k ≤ L) → ∀ l, f l j ≤ L) →
        IsGeneratedBy b U (lam • ∑ u, (a u : ℝ) • G u + (∑ d, Ω d + ∑ i, T' i)) →
        ∀ (v : V) {g : ℤ → ℂ}, (∀ n, ‖g n‖ ≤ 1) → ∀ {x : ℓ²(κ, ℂ)},
        (∀ i, x ∈ cutoffSpace fun j ↦ f i j ≤ L) → ∀ t : ℝ,
        ‖diagonalL2 (fun j ↦ g (q v j)) (U t x) - U t (diagonalL2 (fun j ↦ g (q v j)) x)‖ ≤
          2 * (energyScale J κ₀ κ' / lam * Real.exp (κ₀ - κ') +
            10 * |t| * J * Real.exp (-(κ' * (R + 1)))) * ‖x‖ := by
  obtain ⟨a, ha, key⟩ := exists_window_protection hf hG hGb (k := L) (m := 0) hq hw Γ hR hN
  refine ⟨a, ha, fun {δ τ _ _ S Ω ω ε S' T T' c κ₀ κ' lam J U} h hS hS' hl hκ' hκ hJ0 hJ hlam hTb
    hTs hTT hTp hU v g hg x hx t ↦ ?_⟩
  obtain ⟨B, z, hB, ⟨W, hW0, hWb⟩, h1⟩ := key h hS hS' hl hκ' hκ hJ0 hJ hlam
  have hD : IsDiagonalAddTerms b (lam • ∑ u, (a u : ℝ) • G u + (∑ d, Ω d + ∑ i, T' i))
      (fun j ↦ lam * ∑ u, (a u : ℝ) * q u j + ∑ d, ω d j) T' c :=
    { apply_basis := fun j ↦ by
        have h2 := (h.isDiagonalAddTerms hGb lam a).apply_basis j
        rw [← add_assoc, LinearMap.add_apply, LinearMap.sum_apply univ T] at h2
        rw [← add_assoc, LinearMap.add_apply, LinearMap.sum_apply univ T']
        exact congrArg (· + _) (add_right_cancel h2)
      nonneg := h.nonneg
      bounded := hTb
      symm := hTs }
  have hE : windowEnd b (fun j ↦ ∀ i, f i j ≤ L + 0)
        (lam • ∑ u, (a u : ℝ) • G u + (∑ d, Ω d + ∑ i, T i)) =
      windowEnd b (fun j ↦ ∀ i, f i j ≤ L + 0)
        (lam • ∑ u, (a u : ℝ) • G u + (∑ d, Ω d + ∑ i, T' i)) := by
    rw [← add_assoc, ← add_assoc, windowEnd_add, windowEnd_add _ (∑ i, T' i), windowEnd_sum,
      windowEnd_sum]
    congr 1
    refine sum_congr rfl fun i _ ↦ (windowBasis _).ext fun j ↦ (windowBasis _).repr.injective <|
      Finsupp.ext fun j' ↦ ?_
    rw [windowEnd_apply, windowEnd_apply, hTT i j j' j.property j'.property]
  rw [hE] at hB
  have hx' : x ∈ cutoffSpace fun j ↦ ∀ i, f i j ≤ L + 0 := by
    rw [← iInf_cutoffSpace fun i j ↦ f i j ≤ L + 0, Submodule.mem_iInf]
    exact hx
  exact (hU.norm_diagonal_commutator_le_of_invariant hD hTp hW0 hWb (g := fun j ↦ g (q v j))
    (fun j ↦ hg _) hB hx' t).trans (mul_le_mul_of_nonneg_right (h1 v hg t) (norm_nonneg _))

end WindowTerms

end LGT

end
