/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.LocalNetPropagation
import LGTLean.Reduction.FluxSpread
import LGTLean.Reduction.FluxTailShift
import LGTLean.Reduction.LocalObservable
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Topology.Algebra.Order.Floor

/-!
# Local observables of a truncated and noisy simulator

Let `H = Σ_e φ_e(m_e) + Σ_k h_k` act on `ℓ²(X)`, where the `m_e` are integer-valued functions of the
configuration, such as the electric fluxes of the links and the occupations of the vertices, the
`φ_e` are arbitrary functions, unbounded in general, and each `h_k = A_k + A_k†` is a bounded
hopping term that changes the `m_e` with `e ∈ S(k)` by at most one and no other. The locality of
the terms is stated in a net of local algebras of bounded operators on `ℓ²(X)`
(`LGT.FluxTail.IsLocalHop`).

A simulator with finitely many levels for every `e` has the Hamiltonian

`T = Σ_e 1_{|m_e| < M} φ_e(m_e) + Σ_k P_k (h_k + N_k) P_k`, `P_k = 1{|m_e| < M for e ∈ S(k)}`,

(`LGT.FluxTail.simulator`), where the `N_k` are errors of the terms, arbitrary self-adjoint
operators localized in `S(k)` with `‖N_k‖ ≤ δ`; they may break every symmetry of `H`, a gauge
symmetry in particular. `T` preserves the register of the configurations with all `|m_e| < M`
(`LGT.FluxTail.commute_cut_simulator`).

For a solution `u` of `u' = -i H u` that starts in the configurations with `|m_e| < a` for all `e`,
and an observable `O` localized in `Y`, the simulator with `M = a + D + 1` reproduces the
expectation value of `O` with the error

`‖O‖ ‖u(0)‖² (2 √(2|Y|) e^{w - D} + |t| N₀ (8 J √q e^{2 b³ (J + δ) |t| + (w - D)/2}
  + 2 δ e^{2 b² (J + δ) |t|}))`, `w = sinh(1) b J |t|`

(`LGT.FluxTail.norm_local_observable_sub_le`). Here `‖h_k‖ ≤ J`, every support meets at most `b`
supports and has at most `q` elements, and `N₀` terms touch `Y`. **The number of sites, links and
terms of the lattice does not enter**, nor do the functions `φ_e`: for a fixed time and accuracy the
number of levels for each link is fixed, `D = O(t + log(1/ε))`, and errors `δ` of the terms do not
accumulate with the volume.

That the errors of an analogue simulator do not accumulate with the volume in local observables of
spin systems is known (Trivedi, Franco Rubio and Cirac, arXiv:2212.04924); here the target is the
theory with unbounded electric energies, and the truncation of the links and the errors of the terms
are treated together. For the truncation alone, a cutoff that grows with the logarithm of the volume
is known for the whole state (arXiv:2110.06942), whose outlook asks for a bound for local
observables that respects the locality of the dynamics; this is such a bound, with another proof.
The constants are those of the proof and are not optimized.

The statements mention no gauge theory; the file moves to QICLean with `LGT.FluxTail`.

## Main definitions

* `LGT.FluxTail.hop` — a hopping term `A_k + A_k†`.
* `LGT.FluxTail.IsLocalHop` — the locality of a Hamiltonian in a net of local algebras.
* `LGT.FluxTail.simulator` — the Hamiltonian of the simulator.
* `LGT.FluxTail.registerHamiltonian` — the simulator without errors of the terms.

## Main results

* `LGT.FluxTail.commute_cut_simulator` — the simulator needs finitely many levels.
* `LGT.FluxTail.norm_local_observable_sub_le_of_tail` — the error for a given flux tail.
* `LGT.FluxTail.norm_local_observable_sub_le` — **the error is independent of the volume**.
* `LGT.FluxTail.norm_local_observable_sub_le_of_register` — **the number of levels for a given
  accuracy is independent of the volume**.
-/

open Filter Finset ManyBody
open LGT.PeriodicAverage (flow)
open scoped ComplexConjugate lp Topology

noncomputable section

namespace LGT

namespace FluxTail

variable {X E K : Type*}

/-! ### Diagonal operators -/

theorem commute_mulOp (G G' : X → ℝ) {C C' : ℝ} (hG : ∀ x, |G x| ≤ C) (hG' : ∀ x, |G' x| ≤ C') :
    Commute (mulOp G C hG) (mulOp G' C' hG') := by
  refine ContinuousLinearMap.ext fun ψ ↦ lp.ext <| funext fun x ↦ ?_
  change (G x : ℂ) * ((G' x : ℂ) * ψ x) = (G' x : ℂ) * ((G x : ℂ) * ψ x)
  ring

/-- The configurations with `|m_e| < M` for `e ∈ Y`. -/
def localBox (m : E → X → ℤ) (Y : Finset E) (M : ℕ) : Set X :=
  {x | ∀ e ∈ Y, |m e x| < M}

/-- Two bounded functions that agree on `B` agree as operators on the functions supported on `B`. -/
theorem mulOp_mul_cut {G G' : X → ℝ} {C C' : ℝ} (hG : ∀ x, |G x| ≤ C) (hG' : ∀ x, |G' x| ≤ C')
    {B : Set X} (h : ∀ x ∈ B, G x = G' x) :
    mulOp G C hG * cut B = mulOp G' C' hG' * cut B := by
  refine ContinuousLinearMap.ext fun ψ ↦ lp.ext <| funext fun x ↦ ?_
  change (G x : ℂ) * cut B ψ x = (G' x : ℂ) * cut B ψ x
  by_cases hx : x ∈ B
  · rw [h x hx]
  · rw [cut_apply_of_notMem hx, mul_zero, mul_zero]

/-- A function `G` that agrees on `B` with a function `G'` commuting with `A` commutes with
`1_B A 1_B`. -/
theorem commute_mulOp_conj {G G' : X → ℝ} {C C' : ℝ} (hG : ∀ x, |G x| ≤ C)
    (hG' : ∀ x, |G' x| ≤ C') {B : Set X} (h : ∀ x ∈ B, G x = G' x) {A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)}
    (hA : Commute (mulOp G' C' hG') A) : Commute (mulOp G C hG) (cut B * A * cut B) := by
  have h1 := mulOp_mul_cut hG hG' h
  have h2 : cut B * mulOp G C hG = cut B * mulOp G' C' hG' := by
    rw [show cut B * mulOp G C hG = mulOp G C hG * cut B from commute_mulOp _ _ _ _, h1]
    exact commute_mulOp _ _ _ _
  have h3 : cut B * mulOp G' C' hG' = mulOp G' C' hG' * cut B := commute_mulOp _ _ _ _
  change mulOp G C hG * (cut B * A * cut B) = cut B * A * cut B * mulOp G C hG
  calc mulOp G C hG * (cut B * A * cut B) = mulOp G C hG * cut B * A * cut B := by
        simp only [mul_assoc]
    _ = cut B * (mulOp G' C' hG' * A) * cut B := by rw [h1, ← h3]; simp only [mul_assoc]
    _ = cut B * A * (cut B * mulOp G' C' hG') := by rw [hA.eq, h3]; simp only [mul_assoc]
    _ = _ := by rw [← h2]; simp only [mul_assoc]

/-- A real function restricted to finitely many of its values. -/
def finVal (W : X → ℝ) (F : Finset ℝ) (x : X) : ℝ :=
  open Classical in if W x ∈ F then W x else 0

theorem abs_finVal_le (W : X → ℝ) (F : Finset ℝ) (x : X) : |finVal W F x| ≤ ∑ z ∈ F, |z| := by
  rw [finVal]
  split_ifs with h
  · exact single_le_sum (f := fun z : ℝ ↦ |z|) (fun _ _ ↦ abs_nonneg _) h
  · rw [abs_zero]
    exact sum_nonneg fun _ _ ↦ abs_nonneg _

/-- **An unbounded diagonal term that commutes with `Z`** does not contribute to the difference
`⟨W u, Z u⟩ - ⟨u, Z W u⟩`, for `u` in its domain. -/
theorem inner_diag_comm {W : X → ℝ} {Z : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)}
    (hZ : ∀ F : Finset ℝ, Commute (mulOp (finVal W F) _ (abs_finVal_le W F)) Z)
    {u w : ℓ²(X, ℂ)} (hw : ∀ x, w x = W x * u x) : inner ℂ w (Z u) = inner ℂ u (Z w) := by
  classical
  set wS : Finset X → ℓ²(X, ℂ) := fun S ↦ mulOp _ _ (abs_finVal_le W (S.image W)) u with hwS
  have hlim : Tendsto wS atTop (𝓝 w) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h0 := (tendsto_iff_norm_sub_tendsto_zero.1 (tendsto_cut w))
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun S ↦ ?_) h0
    have h1 : wS S - w = cut {x | W x ∉ S.image W} (cut (S : Set X) w - w) := by
      refine lp.ext <| funext fun x ↦ ?_
      change (finVal W (S.image W) x : ℂ) * u x - w x = _
      by_cases hx : W x ∈ S.image W
      · rw [cut_apply_of_notMem (by simpa using hx), finVal, ite_eq_left hx, hw, sub_self]
      · have hxS : x ∉ (S : Set X) := fun h ↦ hx (mem_image_of_mem W (by simpa using h))
        rw [cut_apply_of_mem (by simpa using hx), lp.coeFn_sub, Pi.sub_apply,
          cut_apply_of_notMem hxS, finVal, ite_eq_right hx, Complex.ofReal_zero, zero_mul]
    rw [h1]
    exact norm_cut_apply_le _ _
  have key : ∀ T : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ), IsSelfAdjoint T → Commute T Z →
      inner ℂ (T u) (Z u) = inner ℂ u (Z (T u)) := fun T hT hTZ ↦ by
    have h1 : inner ℂ (T u) (Z u) = inner ℂ u (T (Z u)) :=
      ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 hT u (Z u)
    have h2 : T (Z u) = Z (T u) := DFunLike.congr_fun hTZ.eq u
    rw [h1, h2]
  have h1 : ∀ S, inner ℂ (wS S) (Z u) = inner ℂ u (Z (wS S)) := fun S ↦
    key _ (isSelfAdjoint_mulOp _ _ _) (hZ (S.image W))
  have h2 : Tendsto (fun S ↦ inner ℂ (wS S) (Z u)) atTop (𝓝 (inner ℂ w (Z u))) :=
    hlim.inner tendsto_const_nhds
  have h3 : Tendsto (fun S ↦ inner ℂ (wS S) (Z u)) atTop (𝓝 (inner ℂ u (Z w))) := by
    simp only [h1]
    exact tendsto_const_nhds.inner ((Z.continuous.tendsto w).comp hlim)
  exact tendsto_nhds_unique h2 h3

/-! ### Local Hamiltonians -/

variable [Fintype E] [DecidableEq E] [Fintype K]

omit [Fintype K] in
/-- The hopping term `A_k + A_k†`, `(A_k ψ)(x) = c_k(x) ψ(σ_k x)`. -/
def hop (𝓗 : HopData X K) (k : K) : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ) :=
  hopOp (𝓗.coeff k) (𝓗.norm_coeff_le k) (𝓗.perm k) +
    ContinuousLinearMap.adjoint (hopOp (𝓗.coeff k) (𝓗.norm_coeff_le k) (𝓗.perm k))

theorem hoppingPart_eq_sum_hop (𝓗 : HopData X K) : hoppingPart 𝓗 = ∑ k, hop 𝓗 k :=
  rfl

omit [Fintype K] in
theorem isSelfAdjoint_hop (𝓗 : HopData X K) (k : K) : IsSelfAdjoint (hop 𝓗 k) :=
  IsSelfAdjoint.add_star_self _

omit [Fintype K] in
theorem norm_hop_le (𝓗 : HopData X K) (k : K) : ‖hop 𝓗 k‖ ≤ 2 * |𝓗.bound k| := by
  refine (norm_add_le _ _).trans ?_
  rw [LinearIsometryEquiv.norm_map, ← two_mul]
  exact mul_le_mul_of_nonneg_left (norm_hopOp_le _ _ _) zero_le_two

omit [Fintype K] in
theorem hop_apply (𝓗 : HopData X K) (k : K) (ψ : ℓ²(X, ℂ)) (x : X) :
    hop 𝓗 k ψ x = 𝓗.coeff k x * ψ (𝓗.perm k x) +
      conj (𝓗.coeff k ((𝓗.perm k).symm x)) * ψ ((𝓗.perm k).symm x) := by
  rw [hop, adjoint_hopOp]
  rfl

omit [Fintype K] in
/-- **The locality of a Hamiltonian** `Σ_e φ_e(m_e) + Σ_k (A_k + A_k†)` on `ℓ²(X)` in a net `𝔄` of
local algebras of bounded operators over the index set `E` of the integer-valued functions `m_e` of
the configuration: the diagonal term is a sum of functions of the single `m_e`, the hopping term `k`
changes the `m_e` with `e ∈ S(k)` by at most one and no other, the bounded functions of the `m_e`
with `e ∈ Y` are localized in `Y`, and the hopping term `k` is localized in `S(k)`. -/
structure IsLocalHop (𝔄 : LocalNet ℂ E (ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ))) (𝓗 : HopData X K)
    (m : E → X → ℤ) (φ : E → ℤ → ℝ) (S : K → Finset E) : Prop where
  diag_eq : ∀ x, 𝓗.diag x = ∑ e, φ e (m e x)
  abs_sub_le : ∀ k e x, |m e (𝓗.perm k x) - m e x| ≤ 1
  eq_of_notMem : ∀ k, ∀ e ∉ S k, ∀ x, m e (𝓗.perm k x) = m e x
  mulOp_mem : ∀ (Y : Finset E) (G : X → ℝ) (C : ℝ) (hG : ∀ x, |G x| ≤ C),
    (∀ x y, (∀ e ∈ Y, m e x = m e y) → G x = G y) → mulOp G C hG ∈ 𝔄.region Y
  hop_mem : ∀ k, hop 𝓗 k ∈ 𝔄.region (S k)

variable {𝔄 : LocalNet ℂ E (ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ))} {𝓗 : HopData X K} {m : E → X → ℤ}
  {φ : E → ℤ → ℝ} {S : K → Finset E} {N : K → ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} {M : ℕ}

omit [Fintype E] [DecidableEq E] [Fintype K] in
theorem IsLocalHop.cut_mem [Fintype E] (h : IsLocalHop 𝔄 𝓗 m φ S) (Y : Finset E) (M : ℕ) :
    cut (localBox m Y M) ∈ 𝔄.region Y :=
  h.mulOp_mem Y _ _ _ fun x y hxy ↦ by
    have h1 : x ∈ localBox m Y M ↔ y ∈ localBox m Y M :=
      forall₂_congr fun e he ↦ by rw [hxy e he]
    by_cases hx : x ∈ localBox m Y M
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (h1.1 hx), Pi.one_apply, Pi.one_apply]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem fun h ↦ hx (h1.2 h)]

/-! ### The simulator -/

/-- The energy `φ_e(m_e)` restricted to `|m_e| < M`. -/
def siteEnergy (m : E → X → ℤ) (φ : E → ℤ → ℝ) (M : ℕ) (e : E) (x : X) : ℝ :=
  if |m e x| < M then φ e (m e x) else 0

omit [Fintype E] [DecidableEq E] in
theorem abs_siteEnergy_le (m : E → X → ℤ) (φ : E → ℤ → ℝ) (M : ℕ) (e : E) (x : X) :
    |siteEnergy m φ M e x| ≤ ∑ z ∈ Icc (-(M : ℤ)) M, |φ e z| := by
  rw [siteEnergy]
  split_ifs with h
  · obtain ⟨h1, h2⟩ := abs_lt.1 h
    exact single_le_sum (f := fun z ↦ |φ e z|) (fun _ _ ↦ abs_nonneg _)
      (mem_Icc.2 ⟨h1.le, h2.le⟩)
  · rw [abs_zero]
    exact sum_nonneg fun _ _ ↦ abs_nonneg _

/-- The energy `1_{|m_e| < M} φ_e(m_e)` as an operator. -/
def siteOp (m : E → X → ℤ) (φ : E → ℤ → ℝ) (M : ℕ) (e : E) : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ) :=
  mulOp (siteEnergy m φ M e) _ (abs_siteEnergy_le m φ M e)

omit [DecidableEq E] [Fintype K] in
theorem IsLocalHop.siteOp_mem (h : IsLocalHop 𝔄 𝓗 m φ S) {ψ : E → ℤ → ℝ} (M : ℕ) (e : E) :
    siteOp m ψ M e ∈ 𝔄.region {e} :=
  h.mulOp_mem {e} _ _ _ fun x y hxy ↦ by
    rw [siteEnergy, siteEnergy, hxy e (mem_singleton_self e)]

/-- The terms of the simulator: `P_k (h_k + N_k) P_k`, `P_k = 1{|m_e| < M for e ∈ S(k)}`. -/
def simTerms (h : IsLocalHop 𝔄 𝓗 m φ S) (hN : ∀ k, N k ∈ 𝔄.region (S k)) (M : ℕ) :
    𝔄.Interaction S where
  term k := cut (localBox m (S k) M) * (hop 𝓗 k + N k) * cut (localBox m (S k) M)
  mem k := mul_mem (mul_mem (h.cut_mem _ _) (add_mem (h.hop_mem k) (hN k))) (h.cut_mem _ _)

/-- **The Hamiltonian of a simulator** with the levels `|m_e| < M` and the errors `N_k` of the
terms: `T = Σ_e 1_{|m_e| < M} φ_e(m_e) + Σ_k P_k (h_k + N_k) P_k`. -/
def simulator (h : IsLocalHop 𝔄 𝓗 m φ S) (hN : ∀ k, N k ∈ 𝔄.region (S k)) (M : ℕ) :
    ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ) :=
  ∑ e, siteOp m φ M e + (simTerms h hN M).hamiltonian

omit [DecidableEq E] [Fintype K] in
theorem isSelfAdjoint_simTerms (h : IsLocalHop 𝔄 𝓗 m φ S) (hN : ∀ k, N k ∈ 𝔄.region (S k))
    (hNs : ∀ k, IsSelfAdjoint (N k)) (M : ℕ) (k : K) :
    IsSelfAdjoint ((simTerms h hN M).term k) := by
  have h1 := ((isSelfAdjoint_hop 𝓗 k).add (hNs k)).conjugate (cut (localBox m (S k) M))
  have hs : star (cut (localBox m (S k) M)) = cut (localBox m (S k) M) := isSelfAdjoint_mulOp _ _ _
  rwa [hs] at h1

omit [DecidableEq E] in
theorem isSelfAdjoint_simulator (h : IsLocalHop 𝔄 𝓗 m φ S) (hN : ∀ k, N k ∈ 𝔄.region (S k))
    (hNs : ∀ k, IsSelfAdjoint (N k)) (M : ℕ) : IsSelfAdjoint (simulator h hN M) :=
  (isSelfAdjoint_sum _ fun _ _ ↦ isSelfAdjoint_mulOp _ _ _).add
    (isSelfAdjoint_sum _ fun k _ ↦ isSelfAdjoint_simTerms h hN hNs M k)

omit [DecidableEq E] [Fintype K] in
/-- A truncated local operator `P_Y A P_Y`, `A` localized in `Y`, preserves the configurations with
`|m_e| < M` for all `e`. -/
theorem IsLocalHop.commute_cut_conj (h : IsLocalHop 𝔄 𝓗 m φ S) (M : ℕ) {Y : Finset E}
    {A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} (hA : A ∈ 𝔄.region Y) :
    Commute (cut (localBox m univ M)) (cut (localBox m Y M) * A * cut (localBox m Y M)) := by
  classical
  refine commute_mulOp_conj (G' := (localBox m Yᶜ M).indicator 1) (C' := 1) _
    (fun x ↦ by by_cases hx : x ∈ localBox m Yᶜ M <;> simp [hx]) (fun x hx ↦ ?_)
    (𝔄.commute_of_disjoint disjoint_compl_left (h.cut_mem Yᶜ M) hA)
  have h1 : x ∈ localBox m univ M ↔ x ∈ localBox m Yᶜ M :=
    ⟨fun h e _ ↦ h e (mem_univ e), fun h e _ ↦ by
      by_cases he : e ∈ Y
      · exact hx e he
      · exact h e (mem_compl.2 he)⟩
  by_cases hx1 : x ∈ localBox m univ M
  · rw [Set.indicator_of_mem hx1, Set.indicator_of_mem (h1.1 hx1)]
  · rw [Set.indicator_of_notMem hx1, Set.indicator_of_notMem fun h ↦ hx1 (h1.2 h)]

omit [DecidableEq E] in
/-- **The register**: the simulator preserves the configurations with `|m_e| < M` for all `e`. -/
theorem commute_cut_simulator (h : IsLocalHop 𝔄 𝓗 m φ S) (hN : ∀ k, N k ∈ 𝔄.region (S k))
    (M : ℕ) : Commute (cut (localBox m univ M)) (simulator h hN M) :=
  (Commute.sum_right _ _ _ fun _ _ ↦ commute_mulOp _ _ _ _).add_right
    (Commute.sum_right _ _ _ fun k _ ↦ h.commute_cut_conj M (add_mem (h.hop_mem k) (hN k)))

/-- **The truncated Hamiltonian** `Σ_e 1_{|m_e| < M} φ_e(m_e) + Σ_k P_k h_k P_k`, the simulator
without errors of the terms. -/
def registerHamiltonian (𝓗 : HopData X K) (m : E → X → ℤ) (φ : E → ℤ → ℝ) (S : K → Finset E)
    (M : ℕ) : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ) :=
  ∑ e, siteOp m φ M e + ∑ k, cut (localBox m (S k) M) * hop 𝓗 k * cut (localBox m (S k) M)

omit [DecidableEq E] in
theorem simulator_zero_eq (h : IsLocalHop 𝔄 𝓗 m φ S) (M : ℕ) :
    simulator h (N := fun _ ↦ 0) (fun _ ↦ zero_mem _) M = registerHamiltonian 𝓗 m φ S M := by
  rw [simulator, LocalNet.Interaction.hamiltonian, registerHamiltonian]
  congr 1
  refine sum_congr rfl fun k _ ↦ ?_
  change cut _ * (hop 𝓗 k + 0) * cut _ = _
  rw [add_zero]

/-! ### The energy outside the register -/

/-- The energy `Σ_e 1_{|m_e| ≥ M} φ_e(m_e)` of the levels that the simulator does not have. -/
def frozenEnergy (m : E → X → ℤ) (φ : E → ℤ → ℝ) (M : ℕ) (x : X) : ℝ :=
  ∑ e, if |m e x| < M then 0 else φ e (m e x)

omit [DecidableEq E] [Fintype K] in
theorem sum_siteEnergy_add_frozenEnergy (m : E → X → ℤ) (φ : E → ℤ → ℝ) (M : ℕ) (x : X) :
    ∑ e, siteEnergy m φ M e x + frozenEnergy m φ M x = ∑ e, φ e (m e x) := by
  rw [frozenEnergy, ← sum_add_distrib]
  refine sum_congr rfl fun e _ ↦ ?_
  rw [siteEnergy]
  split_ifs <;> simp

omit [Fintype K] [DecidableEq E] in
/-- **The energy outside the register commutes** with the truncated operators `P_Y A P_Y`, `A`
localized in `Y`. -/
theorem IsLocalHop.commute_frozenEnergy (h : IsLocalHop 𝔄 𝓗 m φ S) (F : Finset ℝ) (M : ℕ)
    {Y : Finset E} {A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} (hA : A ∈ 𝔄.region Y) :
    Commute (mulOp (finVal (frozenEnergy m φ M) F) _ (abs_finVal_le _ F))
      (cut (localBox m Y M) * A * cut (localBox m Y M)) := by
  classical
  set W : X → ℝ := fun x ↦ ∑ e ∈ Yᶜ, if |m e x| < M then 0 else φ e (m e x) with hW
  refine commute_mulOp_conj _ (abs_finVal_le W F) (fun x hx ↦ ?_)
    (𝔄.commute_of_disjoint disjoint_compl_left (h.mulOp_mem Yᶜ _ _ _ fun x y hxy ↦ ?_) hA)
  · have h1 : frozenEnergy m φ M x = W x := by
      rw [frozenEnergy, ← sum_add_sum_compl Y, sum_eq_zero fun e he ↦ ite_eq_left (hx e he),
        zero_add]
    rw [finVal, finVal, h1]
  · have h1 : W x = W y := sum_congr rfl fun e he ↦ by rw [hxy e he]
    rw [finVal, finVal, h1]

omit [DecidableEq E] in
/-- The energy outside the register commutes with the simulator. -/
theorem commute_frozenEnergy_simulator (h : IsLocalHop 𝔄 𝓗 m φ S)
    (hN : ∀ k, N k ∈ 𝔄.region (S k)) (F : Finset ℝ) (M : ℕ) :
    Commute (mulOp (finVal (frozenEnergy m φ M) F) _ (abs_finVal_le _ F)) (simulator h hN M) :=
  (Commute.sum_right _ _ _ fun _ _ ↦ commute_mulOp _ _ _ _).add_right
    (Commute.sum_right _ _ _ fun k _ ↦ h.commute_frozenEnergy F M (add_mem (h.hop_mem k) (hN k)))

/-! ### The tail of a term -/

omit [Fintype E] [DecidableEq E] in
/-- The weight of a set on which some `|m_e|` with `e ∈ Y` is at least `M - 1`. -/
theorem norm_cut_le_sqrt_card_mul {B : Set X} {Y : Finset E} {a : ℤ}
    (hB : ∀ x ∈ B, ∃ e ∈ Y, a ≤ |m e x|) {ψ : ℓ²(X, ℂ)} {η : ℝ} (hη0 : 0 ≤ η)
    (hη : ∀ e, ‖cut {x | a ≤ |m e x|} ψ‖ ≤ η) {q : ℕ} (hq : Y.card ≤ q) :
    ‖cut B ψ‖ ≤ √q * η := by
  have h1 := norm_sq_cut_le_sum (L := Y) (S := fun e ↦ {x | a ≤ |m e x|})
    (fun x hx ↦ (hB x hx).elim fun e he ↦ ⟨⟨e, he.1⟩, he.2⟩) ψ
  have h2 : ∑ e : Y, ‖cut {x | a ≤ |m e x|} ψ‖ ^ 2 ≤ q * η ^ 2 :=
    calc _ ≤ ∑ _e : Y, η ^ 2 := sum_le_sum fun e _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hη e) 2
      _ = Y.card * η ^ 2 := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hq) (by positivity)
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg q)]
  exact h1.trans h2

omit [DecidableEq E] [Fintype K] in
/-- **The truncation of a hopping term is not seen by a state with small tails.** If the part of
`ψ` with `|m_e| ≥ M - 1` has norm at most `η` for every `e`, `|S(k)| ≤ q` and `‖h_k‖ ≤ J`, then
`‖(h_k - P_k h_k P_k) ψ‖ ≤ 2 J √q η`. -/
theorem IsLocalHop.norm_hop_sub_apply_le (h : IsLocalHop 𝔄 𝓗 m φ S) {J : ℝ} {k : K}
    (hJ : ‖hop 𝓗 k‖ ≤ J) {q : ℕ} (hq : (S k).card ≤ q) (M : ℕ) {ψ : ℓ²(X, ℂ)} {η : ℝ}
    (hη0 : 0 ≤ η) (hη : ∀ e, ‖cut {x | (M : ℤ) - 1 ≤ |m e x|} ψ‖ ≤ η) :
    ‖(hop 𝓗 k - cut (localBox m (S k) M) * hop 𝓗 k * cut (localBox m (S k) M)) ψ‖ ≤
      2 * J * (√q * η) := by
  set B := localBox m (S k) M with hB
  set Q : Set X := {x | ∃ e ∈ S k, (M : ℤ) - 1 ≤ |m e x|} with hQ
  have hBQ : ∀ x ∈ Bᶜ, ∃ e ∈ S k, (M : ℤ) - 1 ≤ |m e x| := fun x hx ↦ by
    simp only [hB, localBox, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_lt] at hx
    obtain ⟨e, he, h1⟩ := hx
    exact ⟨e, he, by linarith⟩
  have h1 : ‖cut Bᶜ ψ‖ ≤ √q * η := norm_cut_le_sqrt_card_mul hBQ hη0 hη hq
  have h2 : ‖cut Q ψ‖ ≤ √q * η := norm_cut_le_sqrt_card_mul (fun x hx ↦ hx) hη0 hη hq
  have hJ0 : 0 ≤ J := (norm_nonneg _).trans hJ
  -- a hop out of the box starts near its boundary
  have hstep : ∀ x ∉ B, ∀ y, (∀ e, |m e y - m e x| ≤ 1) → y ∈ Q := fun x hx y hy ↦ by
    simp only [hB, localBox, Set.mem_ofPred_eq, not_forall, not_lt] at hx
    obtain ⟨e, he, h3⟩ := hx
    refine ⟨e, he, ?_⟩
    have h4 := abs_sub_abs_le_abs_sub (m e x) (m e y)
    have h5 := hy e
    rw [abs_sub_comm] at h5
    linarith
  have h3 : cut Bᶜ (hop 𝓗 k (cut B ψ)) = cut Bᶜ (hop 𝓗 k (cut B (cut Q ψ))) := by
    refine lp.ext <| funext fun x ↦ ?_
    by_cases hx : x ∈ B
    · rw [cut_apply_of_notMem (by simpa using hx), cut_apply_of_notMem (by simpa using hx)]
    · rw [cut_apply_of_mem hx, cut_apply_of_mem hx, hop_apply, hop_apply]
      have h4 : 𝓗.perm k x ∈ Q := hstep x hx _ fun e ↦ h.abs_sub_le k e x
      have h5 : (𝓗.perm k).symm x ∈ Q := hstep x hx _ fun e ↦ by
        have := h.abs_sub_le k e ((𝓗.perm k).symm x)
        rwa [Equiv.apply_symm_apply, abs_sub_comm] at this
      have h6 : ∀ y ∈ Q, cut B ψ y = cut B (cut Q ψ) y := fun y hy ↦ by
        by_cases hyB : y ∈ B
        · rw [cut_apply_of_mem hyB, cut_apply_of_mem hyB, cut_apply_of_mem hy]
        · rw [cut_apply_of_notMem hyB, cut_apply_of_notMem hyB]
      rw [h6 _ h4, h6 _ h5]
  have h4 : (hop 𝓗 k - cut B * hop 𝓗 k * cut B) ψ =
      hop 𝓗 k (cut Bᶜ ψ) + cut Bᶜ (hop 𝓗 k (cut B (cut Q ψ))) := by
    rw [← h3, ← sub_cut_apply, ← sub_cut_apply, map_sub]
    change hop 𝓗 k ψ - cut B (hop 𝓗 k (cut B ψ)) = _
    abel
  rw [h4]
  have h5 : ‖hop 𝓗 k (cut Bᶜ ψ)‖ ≤ J * (√q * η) :=
    ((hop 𝓗 k).le_opNorm _).trans (mul_le_mul hJ h1 (norm_nonneg _) hJ0)
  have h6 : ‖cut Bᶜ (hop 𝓗 k (cut B (cut Q ψ)))‖ ≤ J * (√q * η) :=
    (norm_cut_apply_le _ _).trans (((hop 𝓗 k).le_opNorm _).trans
      (mul_le_mul hJ ((norm_cut_apply_le _ _).trans h2) (norm_nonneg _) hJ0))
  refine (norm_add_le _ _).trans ((add_le_add h5 h6).trans (le_of_eq ?_))
  ring

/-! ### The error of a local observable -/

variable [DecidableEq K]

theorem norm_cut_le_one (B : Set X) : ‖cut B‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ψ ↦ by
    rw [one_mul]
    exact norm_cut_apply_le B ψ

theorem norm_conj_cut_le (B : Set X) (A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) :
    ‖cut B * A * cut B‖ ≤ ‖A‖ := by
  have h1 := norm_cut_le_one (X := X) B
  calc ‖cut B * A * cut B‖ ≤ ‖cut B‖ * ‖A‖ * ‖cut B‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ 1 * ‖A‖ * 1 := by gcongr
    _ = ‖A‖ := by ring

omit [DecidableEq E] [DecidableEq K] in
/-- The Hamiltonian minus the simulator is a sum of local terms and the energy outside the
register. -/
theorem simulator_add_sum (h : IsLocalHop 𝔄 𝓗 m φ S) (hN : ∀ k, N k ∈ 𝔄.region (S k)) (M : ℕ) :
    simulator h hN M + ∑ j : K ⊕ K, Sum.elim
        (fun k ↦ hop 𝓗 k - cut (localBox m (S k) M) * hop 𝓗 k * cut (localBox m (S k) M))
        (fun k ↦ -(cut (localBox m (S k) M) * N k * cut (localBox m (S k) M))) j =
      ∑ e, siteOp m φ M e + hoppingPart 𝓗 := by
  rw [simulator, Fintype.sum_sum_type, hoppingPart_eq_sum_hop, LocalNet.Interaction.hamiltonian,
    add_assoc, ← sum_add_distrib, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun k _ ↦ ?_
  simp only [simTerms, Sum.elim_inl, Sum.elim_inr, mul_add, add_mul]
  abel

omit [DecidableEq E] [DecidableEq K] in
theorem act_sub_eq_frozenEnergy (h : IsLocalHop 𝔄 𝓗 m φ S) (M : ℕ) {ψ χ : ℓ²(X, ℂ)}
    (hχ : ∀ x, χ x = 𝓗.act ψ x) (x : X) :
    (χ - (∑ e, siteOp m φ M e + hoppingPart 𝓗) ψ) x = frozenEnergy m φ M x * ψ x := by
  have h1 : ((∑ e, siteOp m φ M e) ψ) x = ((∑ e, siteEnergy m φ M e x : ℝ) : ℂ) * ψ x := by
    rw [_root_.sum_apply, lp.coeFn_sum, Finset.sum_apply, Complex.ofReal_sum, sum_mul]
    rfl
  rw [lp.coeFn_sub, Pi.sub_apply, add_apply, lp.coeFn_add, Pi.add_apply, h1, hχ, act_eq, h.diag_eq,
    ← sum_siteEnergy_add_frozenEnergy m φ M x, Complex.ofReal_add]
  ring

omit [DecidableEq E] in
/-- The error for a given tail, with the distances cut off at `R`. -/
private theorem error_aux (h : IsLocalHop 𝔄 𝓗 m φ S) (hN : ∀ k, N k ∈ 𝔄.region (S k))
    (hNs : ∀ k, IsSelfAdjoint (N k)) {J δ : ℝ} (hJ : ∀ k, ‖hop 𝓗 k‖ ≤ J) (hδ0 : 0 ≤ δ)
    (hJ0 : 0 ≤ J) (hδ : ∀ k, ‖N k‖ ≤ δ) {q b : ℕ} (hq : ∀ k, (S k).card ≤ q)
    (hb : ∀ k, (near S k).card ≤ b) (M : ℕ) {u g : ℝ → ℓ²(X, ℂ)}
    (hu : ∀ t, HasDerivAt u (-Complex.I • g t) t) (hg : ∀ t x, g t x = 𝓗.act (u t) x)
    {U : ℝ} (hU : ∀ s, ‖u s‖ ≤ U) {t θ η : ℝ} (hθ : 0 ≤ θ) (hη0 : 0 ≤ η)
    (hη : ∀ s ∈ Set.uIcc 0 t, ∀ e, ‖cut {x | (M : ℤ) - 1 ≤ |m e x|} (u s)‖ ≤ η)
    (hηθ : √q * η ≤ θ ^ 2 * U)
    {Y : Finset E} {O : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} (hO : O ∈ 𝔄.region Y) (R : ℕ) :
    ‖inner ℂ (u t) ((cut (localBox m Y M) * O * cut (localBox m Y M)) (u t)) -
        inner ℂ (u 0) (flow (simulator h hN M) t
          (cut (localBox m Y M) * O * cut (localBox m Y M)) (u 0))‖ ≤
      |t| * (4 * J * ‖O‖ * U ^ 2 * θ *
          ((reach S Y 0).card * (√2 * Real.exp (b ^ 2 * (2 * (b * (J + δ)) * |t|))) +
            Fintype.card K * √((2 * (b * (J + δ)) * |t|) ^ R / R.factorial)) +
        2 * δ * ‖O‖ * U ^ 2 *
          ((reach S Y 0).card * Real.exp (b * (2 * (b * (J + δ)) * |t|)) +
            Fintype.card K * ((2 * (b * (J + δ)) * |t|) ^ R / R.factorial))) := by
  have hU0 : 0 ≤ U := (norm_nonneg _).trans (hU 0)
  set O' := cut (localBox m Y M) * O * cut (localBox m Y M) with hO'
  have hO'n : ‖O'‖ ≤ ‖O‖ := norm_conj_cut_le _ _
  have hO'm : O' ∈ 𝔄.region Y := mul_mem (mul_mem (h.cut_mem _ _) hO) (h.cut_mem _ _)
  set T := simulator h hN M with hT
  have hTs : IsSelfAdjoint T := isSelfAdjoint_simulator h hN hNs M
  set P := fun k ↦ cut (localBox m (S k) M) with hP
  set V : K ⊕ K → ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ) := Sum.elim (fun k ↦ hop 𝓗 k - P k * hop 𝓗 k * P k)
    (fun k ↦ -(P k * N k * P k)) with hV
  set x := 2 * (b * (J + δ)) * |t| with hx
  have hx0 : 0 ≤ x := by positivity
  set y : K → ℝ := fun k ↦ x ^ depth S Y R k / (depth S Y R k).factorial with hy
  have hy0 : ∀ k, 0 ≤ y k := fun k ↦ by positivity
  -- the propagation of the observable under the simulator
  have hspeed : ∀ j, ∑ k ∈ near S j, ‖(simTerms h hN M).term k‖ ≤ b * (J + δ) := fun j ↦
    calc _ ≤ ∑ k ∈ near S j, (J + δ) := sum_le_sum fun k _ ↦ (norm_conj_cut_le _ _).trans
          ((norm_add_le _ _).trans (add_le_add (hJ k) (hδ k)))
      _ = (near S j).card * (J + δ) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hb j) (by positivity)
  have hLR : ∀ k (A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)), A ∈ 𝔄.region (S k) → ∀ s ∈ Set.uIcc 0 t,
      ‖⁅A, flow T (t - s) O'⁆‖ ≤ 2 * ‖A‖ * ‖O‖ * y k := fun k A hA s hs ↦ by
    have h1 := (simTerms h hN M).norm_lie_flow_le (isSelfAdjoint_simTerms h hN hNs M)
      (h.siteOp_mem (ψ := φ) M) (fun e ↦ isSelfAdjoint_mulOp _ _ _) hspeed hA hO'm R (t - s)
    refine h1.trans (mul_le_mul (mul_le_mul_of_nonneg_left hO'n (by positivity)) ?_
      (by positivity) (by positivity))
    have h2 : |t - s| ≤ |t| := by
      have h3 := Set.abs_sub_right_of_mem_uIcc hs
      simpa using h3
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left h2 (by positivity)) _) (by positivity)
  -- the defect
  have hk : ∀ s, g s = T (u s) + (∑ j, V j (u s) +
      (g s - (∑ e, siteOp m φ M e + hoppingPart 𝓗) (u s))) := fun s ↦ by
    have h1 := congrArg (fun A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ) ↦ A (u s)) (simulator_add_sum h hN M)
    have h2 : T (u s) + ∑ j, V j (u s) = (∑ e, siteOp m φ M e + hoppingPart 𝓗) (u s) := by
      rw [← h1, add_apply, _root_.sum_apply]
    rw [← add_assoc, h2, add_sub_cancel]
  have hw : ∀ s, inner ℂ (g s - (∑ e, siteOp m φ M e + hoppingPart 𝓗) (u s))
      (flow T (t - s) O' (u s)) = inner ℂ (u s) (flow T (t - s) O'
        (g s - (∑ e, siteOp m φ M e + hoppingPart 𝓗) (u s))) := fun s ↦
    inner_diag_comm (W := frozenEnergy m φ M) (fun F ↦ commute_flow_of_commute
      (commute_frozenEnergy_simulator h hN F M) (h.commute_frozenEnergy F M hO) _)
      (act_sub_eq_frozenEnergy h M (hg s))
  have hVs : ∀ j, IsSelfAdjoint (V j) := by
    have h1 : ∀ k (A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)), IsSelfAdjoint A → IsSelfAdjoint (P k * A * P k) :=
      fun k A hA ↦ by
        have h2 := hA.conjugate (P k)
        have hs : star (P k) = P k := isSelfAdjoint_mulOp _ _ _
        rwa [hs] at h2
    rintro (k | k)
    · exact (isSelfAdjoint_hop 𝓗 k).sub (h1 k _ (isSelfAdjoint_hop 𝓗 k))
    · exact (h1 k _ (hNs k)).neg
  have hPm : ∀ k, P k ∈ 𝔄.region (S k) := fun k ↦ h.cut_mem _ _
  refine (norm_inner_sub_flow_le_sum O' hTs hu hU hVs hk hw
    (c := Sum.elim (fun k ↦ 4 * J * ‖O‖ * U ^ 2 * θ * √(y k))
      (fun k ↦ 2 * δ * ‖O‖ * U ^ 2 * y k)) ?_).trans ?_
  · rintro (k | k)
    · have hy2 : √(y k) * √(y k) = y k := Real.mul_self_sqrt (hy0 k)
      rcases le_total √(y k) θ with hle | hle
      · refine Or.inl fun s hs ↦ ?_
        have hVn : ‖V (Sum.inl k)‖ ≤ 2 * J := by
          refine (norm_sub_le _ _).trans ?_
          have := norm_conj_cut_le (localBox m (S k) M) (hop 𝓗 k)
          linarith [hJ k]
        have h1 := hLR k (V (Sum.inl k))
          (sub_mem (h.hop_mem k) (mul_mem (mul_mem (hPm k) (h.hop_mem k)) (hPm k))) s hs
        calc ‖⁅V (Sum.inl k), flow T (t - s) O'⁆‖ * U ^ 2
            ≤ 2 * (2 * J) * ‖O‖ * y k * U ^ 2 := by
              refine mul_le_mul_of_nonneg_right (h1.trans ?_) (by positivity)
              have := hy0 k
              gcongr
          _ = 4 * J * ‖O‖ * U ^ 2 * (√(y k) * √(y k)) := by rw [hy2]; ring
          _ ≤ 4 * J * ‖O‖ * U ^ 2 * (θ * √(y k)) := by gcongr
          _ = _ := by simp only [Sum.elim_inl]; ring
      · refine Or.inr fun s hs ↦ ?_
        have h1 : ‖V (Sum.inl k) (u s)‖ ≤ 2 * J * (θ ^ 2 * U) :=
          (h.norm_hop_sub_apply_le (hJ k) (hq k) M hη0 (hη s hs)).trans
            (mul_le_mul_of_nonneg_left hηθ (by positivity))
        calc 2 * ‖O'‖ * ‖V (Sum.inl k) (u s)‖ * U
            ≤ 2 * ‖O‖ * (2 * J * (θ ^ 2 * U)) * U := by gcongr
          _ = 4 * J * ‖O‖ * U ^ 2 * (θ * θ) := by ring
          _ ≤ 4 * J * ‖O‖ * U ^ 2 * (θ * √(y k)) := by gcongr
          _ = _ := by simp only [Sum.elim_inl]; ring
    · refine Or.inl fun s hs ↦ ?_
      have hVn : ‖V (Sum.inr k)‖ ≤ δ := by
        rw [hV, Sum.elim_inr, norm_neg]
        exact (norm_conj_cut_le _ _).trans (hδ k)
      have h1 := hLR k (V (Sum.inr k)) (neg_mem (mul_mem (mul_mem (hPm k) (hN k)) (hPm k))) s hs
      calc ‖⁅V (Sum.inr k), flow T (t - s) O'⁆‖ * U ^ 2
          ≤ 2 * δ * ‖O‖ * y k * U ^ 2 := by
            refine mul_le_mul_of_nonneg_right (h1.trans ?_) (by positivity)
            have := hy0 k
            gcongr
        _ = _ := by simp only [Sum.elim_inr]; ring
  · refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg t)
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [← mul_sum, ← mul_sum]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (sum_sqrt_pow_div_factorial_depth_le hb hx0 R) (by positivity))
      (mul_le_mul_of_nonneg_left (sum_pow_div_factorial_depth_le hb hx0 R) (by positivity))

omit [DecidableEq E] in
/-- **The error of a local observable for a given flux tail.** Let `u' = -i H u` with `‖u(s)‖ ≤ U`,
and let the part of `u(s)` with `|m_e| ≥ M - 1` have norm at most `η` for every `e` and every `s`
between `0` and `t`, with `√q η ≤ θ² U`. Then the simulator `T` with the levels `|m_e| < M` and
errors of the terms of norm at most `δ` satisfies, for `O` localized in `Y` and
`O_M = P_Y O P_Y`,

`|⟨u(t), O u(t)⟩ - ⟨u(0), e^{itT} O_M e^{-itT} u(0)⟩| ≤ ‖O‖ (2 √|Y| η U +
  |t| N₀ U² (4 √2 J θ e^{2 b³ (J + δ) |t|} + 2 δ e^{2 b² (J + δ) |t|}))`. -/
theorem norm_local_observable_sub_le_of_tail (h : IsLocalHop 𝔄 𝓗 m φ S)
    (hN : ∀ k, N k ∈ 𝔄.region (S k)) (hNs : ∀ k, IsSelfAdjoint (N k)) {J δ : ℝ}
    (hJ : ∀ k, ‖hop 𝓗 k‖ ≤ J) (hδ0 : 0 ≤ δ) (hJ0 : 0 ≤ J) (hδ : ∀ k, ‖N k‖ ≤ δ) {q b : ℕ}
    (hq : ∀ k, (S k).card ≤ q) (hb : ∀ k, (near S k).card ≤ b) (M : ℕ) {u g : ℝ → ℓ²(X, ℂ)}
    (hu : ∀ t, HasDerivAt u (-Complex.I • g t) t) (hg : ∀ t x, g t x = 𝓗.act (u t) x)
    {U : ℝ} (hU : ∀ s, ‖u s‖ ≤ U) {t θ η : ℝ} (hθ : 0 ≤ θ) (hη0 : 0 ≤ η)
    (hη : ∀ s ∈ Set.uIcc 0 t, ∀ e, ‖cut {x | (M : ℤ) - 1 ≤ |m e x|} (u s)‖ ≤ η)
    (hηθ : √q * η ≤ θ ^ 2 * U)
    {Y : Finset E} {O : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} (hO : O ∈ 𝔄.region Y) :
    ‖inner ℂ (u t) (O (u t)) - inner ℂ (u 0) (flow (simulator h hN M) t
        (cut (localBox m Y M) * O * cut (localBox m Y M)) (u 0))‖ ≤
      ‖O‖ * (2 * (√Y.card * η) * U + |t| * (reach S Y 0).card * U ^ 2 *
        (4 * √2 * J * θ * Real.exp (2 * b ^ 3 * (J + δ) * |t|) +
          2 * δ * Real.exp (2 * b ^ 2 * (J + δ) * |t|))) := by
  have hU0 : 0 ≤ U := (norm_nonneg _).trans (hU 0)
  -- the truncation of the observable
  have h1 : ‖inner ℂ (u t) (O (u t)) -
      inner ℂ (u t) ((cut (localBox m Y M) * O * cut (localBox m Y M)) (u t))‖ ≤
        ‖O‖ * (2 * (√Y.card * η) * U) := by
    set B := localBox m Y M with hB
    have hc : ‖cut Bᶜ (u t)‖ ≤ √Y.card * η :=
      norm_cut_le_sqrt_card_mul (a := M - 1) (fun x hx ↦ by
        simp only [hB, localBox, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_lt] at hx
        obtain ⟨e, he, h1⟩ := hx
        exact ⟨e, he, by linarith⟩) hη0 (hη t Set.right_mem_uIcc) le_rfl
    have h2 : O (u t) - (cut B * O * cut B) (u t) =
        cut Bᶜ (O (u t)) + cut B (O (cut Bᶜ (u t))) := by
      rw [← sub_cut_apply, ← sub_cut_apply, map_sub, map_sub]
      change O (u t) - cut B (O (cut B (u t))) = _
      abel
    have h3 : inner ℂ (u t) (cut Bᶜ (O (u t))) = inner ℂ (cut Bᶜ (u t)) (O (u t)) :=
      ((ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 (isSelfAdjoint_mulOp _ _ _))
        (u t) (O (u t))).symm
    rw [← inner_sub_right, h2, inner_add_right, h3]
    have h4 : ‖inner ℂ (cut Bᶜ (u t)) (O (u t))‖ ≤ (√Y.card * η) * (‖O‖ * U) :=
      (norm_inner_le_norm _ _).trans (mul_le_mul hc ((O.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (hU t) (norm_nonneg _))) (norm_nonneg _) (by positivity))
    have h5 : ‖inner ℂ (u t) (cut B (O (cut Bᶜ (u t))))‖ ≤ U * (‖O‖ * (√Y.card * η)) :=
      (norm_inner_le_norm _ _).trans (mul_le_mul (hU t) ((norm_cut_apply_le _ _).trans
        ((O.le_opNorm _).trans (mul_le_mul_of_nonneg_left hc (norm_nonneg _)))) (norm_nonneg _) hU0)
    refine (norm_add_le _ _).trans ((add_le_add h4 h5).trans (le_of_eq ?_))
    ring
  -- the dynamics
  set x := 2 * (b * (J + δ)) * |t| with hx
  have hz : Tendsto (fun R : ℕ ↦ x ^ R / R.factorial) atTop (𝓝 0) :=
    FloorSemiring.tendsto_pow_div_factorial_atTop x
  have hz' : Tendsto (fun R : ℕ ↦ √(x ^ R / R.factorial)) atTop (𝓝 0) := by
    simpa using hz.sqrt
  have h2 := ge_of_tendsto' ((((((hz'.const_mul (Fintype.card K : ℝ)).const_add
    ((reach S Y 0).card * (√2 * Real.exp (b ^ 2 * x)))).const_mul (4 * J * ‖O‖ * U ^ 2 * θ)).add
      (((hz.const_mul (Fintype.card K : ℝ)).const_add
        ((reach S Y 0).card * Real.exp (b * x))).const_mul (2 * δ * ‖O‖ * U ^ 2)))).const_mul |t|)
    fun R ↦ error_aux h hN hNs hJ hδ0 hJ0 hδ hq hb M hu hg hU hθ hη0 hη hηθ hO R
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add h1 h2).trans (le_of_eq ?_))
  rw [show 2 * (b : ℝ) ^ 3 * (J + δ) * |t| = b ^ 2 * x by rw [hx]; ring,
    show 2 * (b : ℝ) ^ 2 * (J + δ) * |t| = b * x by rw [hx]; ring]
  ring

omit [DecidableEq E] in
/-- **The error of a local observable does not depend on the volume.** Let `u' = -i H u` in
`ℓ²(X)`, let `u(0)` be supported on the configurations with `|m_e| < a` for all `e`, and let
`‖h_k‖ ≤ J`, where `H = Σ_e φ_e(m_e) + Σ_k h_k` has the locality of `LGT.FluxTail.IsLocalHop`, every
support has at most `q` elements and meets at most `b` supports. Let `T` be the simulator with the
levels `|m_e| < a + D + 1` and errors of the terms of norm at most `δ`, let `O` be localized in `Y`,
let `N₀` terms touch `Y`, and let `w = sinh(1) b J |t|`. Then

`|⟨u(t), O u(t)⟩ - ⟨u(0), e^{itT} O_M e^{-itT} u(0)⟩| ≤ ‖O‖ ‖u(0)‖² (2 √(2|Y|) e^{w - D} +
  |t| N₀ (8 J √q e^{2 b³ (J + δ) |t| + (w - D)/2} + 2 δ e^{2 b² (J + δ) |t|}))`. -/
theorem norm_local_observable_sub_le (h : IsLocalHop 𝔄 𝓗 m φ S)
    (hN : ∀ k, N k ∈ 𝔄.region (S k)) (hNs : ∀ k, IsSelfAdjoint (N k)) {J δ : ℝ}
    (hJ : ∀ k, 2 * |𝓗.bound k| ≤ J) (hδ0 : 0 ≤ δ) (hJ0 : 0 ≤ J) (hδ : ∀ k, ‖N k‖ ≤ δ) {q b : ℕ}
    (hq : ∀ k, (S k).card ≤ q) (hb : ∀ k, (near S k).card ≤ b) {u g : ℝ → ℓ²(X, ℂ)}
    (hu : ∀ t, HasDerivAt u (-Complex.I • g t) t) (hg : ∀ t x, g t x = 𝓗.act (u t) x) {a : ℕ}
    (h0 : ∀ e x, (a : ℤ) ≤ |m e x| → u 0 x = 0) (D : ℕ)
    {Y : Finset E} {O : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} (hO : O ∈ 𝔄.region Y) (t : ℝ) :
    ‖inner ℂ (u t) (O (u t)) - inner ℂ (u 0) (flow (simulator h hN (a + D + 1)) t
        (cut (localBox m Y (a + D + 1)) * O * cut (localBox m Y (a + D + 1))) (u 0))‖ ≤
      ‖O‖ * ‖u 0‖ ^ 2 * (2 * √(2 * Y.card) * Real.exp (Real.sinh 1 * b * J * |t| - D) +
        |t| * (reach S Y 0).card *
          (8 * J * √q * Real.exp (2 * b ^ 3 * (J + δ) * |t| +
              (Real.sinh 1 * b * J * |t| - D) / 2) +
            2 * δ * Real.exp (2 * b ^ 2 * (J + δ) * |t|))) := by
  classical
  -- the norm is conserved
  have hU : ∀ s, ‖u s‖ ≤ ‖u 0‖ := fun s ↦ by
    have h1 := norm_weight_le 𝓗 (f := fun _ ↦ 0) (C := 0) (fun _ ↦ le_rfl) (w := fun _ ↦ 0)
      (fun _ _ ↦ by simp) hu hg s
    have h2 : ∀ ψ : ℓ²(X, ℂ), weight (fun _ : X ↦ (0 : ℝ)) (C := 0) (fun _ ↦ le_rfl) ψ = ψ :=
      fun ψ ↦ lp.ext <| funext fun x ↦ by simp
    simpa [h2] using h1
  -- the flux tail
  set w := Real.sinh 1 * b * J * |t| with hw
  have hsinh : 0 < Real.sinh 1 := Real.sinh_pos_iff.2 one_pos
  have hη : ∀ s ∈ Set.uIcc 0 t, ∀ e,
      ‖cut {x | ((a + D + 1 : ℕ) : ℤ) - 1 ≤ |m e x|} (u s)‖ ≤ √2 * Real.exp (w - D) * ‖u 0‖ := by
    intro s hs e
    -- the terms at `e`
    have hspeed : ∑ k ∈ univ.filter (fun k ↦ e ∈ S k), |𝓗.bound k| ≤ b * J / 2 := by
      rcases (univ.filter fun k ↦ e ∈ S k).eq_empty_or_nonempty with h1 | ⟨j, hj⟩
      · rw [h1, sum_empty]
        positivity
      · have h2 : (univ.filter fun k ↦ e ∈ S k).card ≤ b := (card_le_card fun k hk ↦
          mem_near.2 (not_disjoint_iff.2 ⟨e, (mem_filter.1 hj).2, (mem_filter.1 hk).2⟩)).trans
            (hb j)
        calc _ ≤ ∑ k ∈ univ.filter (fun k ↦ e ∈ S k), J / 2 :=
              sum_le_sum fun k _ ↦ by linarith [hJ k]
          _ = (univ.filter fun k ↦ e ∈ S k).card * (J / 2) := by rw [sum_const, nsmul_eq_mul]
          _ ≤ b * (J / 2) := mul_le_mul_of_nonneg_right (by exact_mod_cast h2) (by positivity)
          _ = _ := by ring
    have hst : |s| ≤ |t| := by
      have h3 := Set.abs_sub_left_of_mem_uIcc hs
      simpa using h3
    have hexp : Real.exp (2 * Real.sinh 1 * (b * J / 2) * |s| - D) ≤ Real.exp (w - D) := by
      refine Real.exp_le_exp.2 (sub_le_sub_right ?_ _)
      calc 2 * Real.sinh 1 * (b * J / 2) * |s| = Real.sinh 1 * b * J * |s| := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hst (by positivity)
    have hbound : ∀ n : X → ℤ, (∀ k x, |n (𝓗.perm k x) - n x| ≤ 1) →
        (∀ k, e ∉ S k → ∀ x, n (𝓗.perm k x) = n x) → (∀ x, (a : ℤ) ≤ n x → u 0 x = 0) →
          ‖cut {x | (a : ℤ) + D ≤ n x} (u s)‖ ≤ Real.exp (w - D) * ‖u 0‖ := fun n h1 h2 h3 ↦
      (norm_cut_le_of_support 𝓗 h1 (fun k hk ↦ h2 k (by simpa using hk)) hspeed hu hg h3 D
        s).trans (mul_le_mul_of_nonneg_right hexp (norm_nonneg _))
    have hp := hbound (m e) (fun k x ↦ h.abs_sub_le k e x) (fun k hk x ↦ h.eq_of_notMem k e hk x)
      fun x hx ↦ h0 e x (hx.trans (le_abs_self _))
    have hm := hbound (fun x ↦ -m e x) (fun k x ↦ by
        have := h.abs_sub_le k e x
        rwa [← abs_neg, show -(-m e (𝓗.perm k x) - -m e x) = m e (𝓗.perm k x) - m e x by ring])
      (fun k hk x ↦ by rw [h.eq_of_notMem k e hk x])
      fun x hx ↦ h0 e x (hx.trans (neg_le_abs _))
    have hsq := norm_sq_cut_le_sum (L := Bool) (B := {x | ((a + D + 1 : ℕ) : ℤ) - 1 ≤ |m e x|})
      (S := fun i ↦ {x | (a : ℤ) + D ≤ if i then m e x else -m e x}) (fun x hx ↦ by
        have hx' : (a : ℤ) + D ≤ |m e x| := by
          have h1 : ((a + D + 1 : ℕ) : ℤ) - 1 ≤ |m e x| := hx
          push_cast at h1
          linarith
        rcases le_abs.1 hx' with h1 | h1
        · exact ⟨true, by simpa using h1⟩
        · exact ⟨false, by simpa using h1⟩) (u s)
    rw [Fintype.sum_bool] at hsq
    simp only [ite_true, Bool.false_eq_true, ite_false] at hsq
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [mul_pow, mul_pow, Real.sq_sqrt zero_le_two]
    have h4 := pow_le_pow_left₀ (norm_nonneg _) hp 2
    have h5 := pow_le_pow_left₀ (norm_nonneg _) hm 2
    rw [mul_pow] at h4 h5
    linarith
  have hθ : √q * (√2 * Real.exp (w - D) * ‖u 0‖) ≤
      (√(2 * q) * Real.exp ((w - D) / 2)) ^ 2 * ‖u 0‖ := by
    rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_natCast_mul,
      show ((2 : ℕ) : ℝ) * ((w - D) / 2) = w - D by push_cast; ring]
    have h1 : √q * √2 ≤ 2 * q := by
      have h2 : √(q : ℝ) ≤ q := by
        rcases Nat.eq_zero_or_pos q with h3 | h3
        · simp [h3]
        · have h4 : (1 : ℝ) ≤ q := by exact_mod_cast h3
          exact Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
      have h3 : √2 ≤ 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
      calc √q * √2 ≤ q * 2 := mul_le_mul h2 h3 (Real.sqrt_nonneg _) (Nat.cast_nonneg _)
        _ = _ := by ring
    calc √q * (√2 * Real.exp (w - D) * ‖u 0‖) = √q * √2 * (Real.exp (w - D) * ‖u 0‖) := by ring
      _ ≤ 2 * q * (Real.exp (w - D) * ‖u 0‖) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = _ := by ring
  refine (norm_local_observable_sub_le_of_tail h hN hNs
    (fun k ↦ (norm_hop_le 𝓗 k).trans (hJ k)) hδ0 hJ0 hδ hq hb (a + D + 1) hu hg hU
    (by positivity) (by positivity) hη hθ hO).trans (le_of_eq ?_)
  have h6 : √(2 * (Y.card : ℝ)) = √2 * √Y.card := Real.sqrt_mul zero_le_two _
  have h7 : √(2 * (q : ℝ)) = √2 * √q := Real.sqrt_mul zero_le_two _
  have h8 : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt zero_le_two
  rw [h6, h7, Real.exp_add]
  linear_combination (4 * ‖O‖ * |t| * (reach S Y 0).card * ‖u 0‖ ^ 2 * J * √q *
    Real.exp ((w - D) / 2) * Real.exp (2 * b ^ 3 * (J + δ) * |t|)) * h8

omit [DecidableEq K] in
/-- The bound of `LGT.FluxTail.norm_local_observable_sub_le` in terms of local data of the lattice:
every `e` belongs to at most `n` supports, and every support has at most `q` elements. -/
theorem norm_local_observable_sub_le_of_sparse (h : IsLocalHop 𝔄 𝓗 m φ S)
    (hN : ∀ k, N k ∈ 𝔄.region (S k)) (hNs : ∀ k, IsSelfAdjoint (N k)) {J δ : ℝ}
    (hJ : ∀ k, 2 * |𝓗.bound k| ≤ J) (hδ0 : 0 ≤ δ) (hJ0 : 0 ≤ J) (hδ : ∀ k, ‖N k‖ ≤ δ) {n q : ℕ}
    (hn : ∀ e, (univ.filter fun k ↦ e ∈ S k).card ≤ n) (hq : ∀ k, (S k).card ≤ q)
    {u g : ℝ → ℓ²(X, ℂ)}
    (hu : ∀ t, HasDerivAt u (-Complex.I • g t) t) (hg : ∀ t x, g t x = 𝓗.act (u t) x) {a : ℕ}
    (h0 : ∀ e x, (a : ℤ) ≤ |m e x| → u 0 x = 0) (D : ℕ)
    {Y : Finset E} {O : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} (hO : O ∈ 𝔄.region Y) (t : ℝ) :
    ‖inner ℂ (u t) (O (u t)) - inner ℂ (u 0) (flow (simulator h hN (a + D + 1)) t
        (cut (localBox m Y (a + D + 1)) * O * cut (localBox m Y (a + D + 1))) (u 0))‖ ≤
      ‖O‖ * ‖u 0‖ ^ 2 * (2 * √(2 * Y.card) * Real.exp (Real.sinh 1 * (q * n) * J * |t| - D) +
        |t| * (Y.card * n) *
          (8 * J * √q * Real.exp (2 * (q * n) ^ 3 * (J + δ) * |t| +
              (Real.sinh 1 * (q * n) * J * |t| - D) / 2) +
            2 * δ * Real.exp (2 * (q * n) ^ 2 * (J + δ) * |t|))) := by
  classical
  have h1 := norm_local_observable_sub_le h hN hNs hJ hδ0 hJ0 hδ hq (card_near_support_le hn hq)
    hu hg h0 D hO t
  push_cast at h1
  have h2 : ((reach S Y 0).card : ℝ) ≤ Y.card * n := by exact_mod_cast card_reach_zero_le hn Y
  refine h1.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (abs_nonneg t)) ?_)) (by positivity))
  positivity

/-- The number of levels for the accuracy `ε`, in the bound of
`LGT.FluxTail.norm_local_observable_sub_le_of_sparse`. -/
theorem register_bound {b y N p s ε D : ℝ} (hb0 : 0 ≤ b) (hN : 0 ≤ N) (hp : 0 ≤ p) (hs0 : 0 ≤ s)
    (hε : 0 < ε)
    (hD : (4 * b ^ 3 + 2 * b) * s + 2 * Real.log (1 + (2 * √(2 * y) + 8 * N * p * s) / ε) ≤ D) :
    2 * √(2 * y) * Real.exp (Real.sinh 1 * b * s - D) +
      8 * N * p * s * Real.exp (2 * b ^ 3 * s + (Real.sinh 1 * b * s - D) / 2) ≤ ε := by
  set κ : ℝ := 2 * √(2 * y) + 8 * N * p * s with hκ
  have hκ0 : 0 ≤ κ := by positivity
  set L := Real.log (1 + κ / ε) with hL
  have hL0 : 0 ≤ L := Real.log_nonneg (by linarith [show 0 ≤ κ / ε by positivity])
  have hexpL : Real.exp (-L) * (1 + κ / ε) = 1 := by
    rw [hL, Real.exp_neg, Real.exp_log (by positivity), inv_mul_cancel₀ (by positivity)]
  have hsinh : Real.sinh 1 ≤ 2 := by
    rw [Real.sinh_eq]
    linarith [Real.exp_one_lt_three, Real.exp_pos (-1)]
  have hw : Real.sinh 1 * b * s ≤ 2 * b * s := by gcongr
  have hb3 : 0 ≤ b ^ 3 * s := by positivity
  have h2 : Real.exp (Real.sinh 1 * b * s - D) ≤ Real.exp (-L) := Real.exp_le_exp.2 (by linarith)
  have h3 : Real.exp (2 * b ^ 3 * s + (Real.sinh 1 * b * s - D) / 2) ≤ Real.exp (-L) :=
    Real.exp_le_exp.2 (by linarith)
  calc _ ≤ 2 * √(2 * y) * Real.exp (-L) + 8 * N * p * s * Real.exp (-L) := by gcongr
    _ = κ * Real.exp (-L) := by rw [hκ]; ring
    _ ≤ ε := by
        have h4 : ε * Real.exp (-L) + κ * Real.exp (-L) = ε := by
          have h5 : ε * (Real.exp (-L) * (1 + κ / ε)) = ε := by rw [hexpL, mul_one]
          field_simp at h5
          linarith
        have := Real.exp_pos (-L)
        nlinarith

omit [DecidableEq K] in
/-- **The number of levels for a given accuracy does not depend on the volume.** Let `u' = -i H u`
in `ℓ²(X)` with `u(0)` supported on `|m_e| < a`, let every `e` belong to at most `n` supports and
every support have at most `q` elements, and let `‖h_k‖ ≤ J`. For `ε > 0` and

`D ≥ (4 (qn)³ + 2 qn) J |t| + 2 log(1 + κ/ε)`, `κ = 2 √(2|Y|) + 8 n |Y| √q J |t|`,

the simulator with the levels `|m_e| < a + D + 1` reproduces the expectation value of `O` at the
time `t` up to `ε ‖O‖ ‖u(0)‖²`. -/
theorem norm_local_observable_sub_le_of_register (h : IsLocalHop 𝔄 𝓗 m φ S) {J : ℝ}
    (hJ : ∀ k, 2 * |𝓗.bound k| ≤ J) (hJ0 : 0 ≤ J) {n q : ℕ}
    (hn : ∀ e, (univ.filter fun k ↦ e ∈ S k).card ≤ n) (hq : ∀ k, (S k).card ≤ q)
    {u g : ℝ → ℓ²(X, ℂ)}
    (hu : ∀ t, HasDerivAt u (-Complex.I • g t) t) (hg : ∀ t x, g t x = 𝓗.act (u t) x) {a : ℕ}
    (h0 : ∀ e x, (a : ℤ) ≤ |m e x| → u 0 x = 0)
    {Y : Finset E} {O : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} (hO : O ∈ 𝔄.region Y) (t : ℝ) {ε : ℝ}
    (hε : 0 < ε) {D : ℕ} (hD : (4 * (q * n) ^ 3 + 2 * (q * n)) * (J * |t|) + 2 * Real.log
      (1 + (2 * √(2 * Y.card) + 8 * (Y.card * n) * √q * (J * |t|)) / ε) ≤ D) :
    ‖inner ℂ (u t) (O (u t)) - inner ℂ (u 0) (flow
        (simulator h (N := fun _ ↦ 0) (fun _ ↦ zero_mem _) (a + D + 1)) t
        (cut (localBox m Y (a + D + 1)) * O * cut (localBox m Y (a + D + 1))) (u 0))‖ ≤
      ε * (‖O‖ * ‖u 0‖ ^ 2) := by
  have h1 := norm_local_observable_sub_le_of_sparse h (N := fun _ ↦ 0) (fun _ ↦ zero_mem _)
    (fun _ ↦ IsSelfAdjoint.zero _) hJ le_rfl hJ0 (fun _ ↦ norm_zero.le) hn hq hu hg h0 D hO t
  refine h1.trans ?_
  rw [mul_comm ε]
  refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) (register_bound (b := q * n)
    (N := Y.card * n) (by positivity) (by positivity) (Real.sqrt_nonneg q)
    (by positivity : 0 ≤ J * |t|) hε hD)) (by positivity)
  simp only [mul_zero, zero_mul, add_zero, ← mul_assoc]
  ring

end FluxTail

end LGT
