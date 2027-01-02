/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Routing.Fit
import LGTLean.Net.Crossing.Mixture

/-!
# The number of gates needed to prepare a state in a subspace, with bounded memory

Let `S` be a finite set of sites and `G` a finite alphabet, and let `W` be a subspace of the
Hilbert space with orthonormal basis `S → G`. The proposition `CanReach W b F post w` says that a
circuit of two-site gates, given by trace preserving Kraus families, prepares a state with weight
at least `F` in `W` at cost `w`:

* the initial state is a normalized finite mixture of product states, with arbitrary finite label
  sets at the sites;
* a set `A` of branches, that is, of sequences of outcomes, is selected, with positive total
  probability, and the weight is that of the normalized selected state;
* along every selected branch each gate has at most two sites and after every layer the dimension
  at a site is at most `|G| ^ b`;
* along every selected branch the sum of (number of sites minus one) over the gates is at most
  `w`;
* if `post = false`, then all branches are selected and the gate count of the circuit is at most
  `w`.

No lower bound on the probability of the selected branches is imposed.

Two results relate this definition to concrete data. If a unitary circuit of at most `w` two-site
gates on registers of `d ≤ b` symbols maps a product state to a unit vector of `W`, with the
auxiliary symbols reset to `1`, then `CanReach W b F post w` holds for every `F ≤ 1`. Conversely,
let `B ≥ 0` be a bound on `‖⟪u, v⟫‖ ^ 2` for all unit vectors `v ∈ W` and all normalized outputs `u`
on product vectors of single branches that satisfy the bounds on gates, dimensions and cost. Then
`CanReach W b F post w` implies `F ≤ B`.

## Main definitions

* `ManyBody.Routing.CanReach`.

## Main results

* `ManyBody.Routing.CanReach.of_clean`: the construction.
* `ManyBody.Routing.CanReach.fidelity`: the upper bound.
-/

open Finset Matrix QuantumCircuit ManyBody.Reversible
open QuantumCircuit.Wiring QuantumCircuit.Cut ManyBody.Crossing
open scoped InnerProductSpace Matrix.Norms.L2Operator

noncomputable section

namespace ManyBody.Routing

variable {S G : Type} [Fintype S] [DecidableEq S] [Fintype G] [DecidableEq G]
  {b w : ℕ} {F : ℝ} {post : Bool}
  {W : Submodule ℂ (EuclideanSpace ℂ (S → G))}

local notation "𝕏" => (fun _ : S ↦ G)

/-- A circuit of trace preserving gates on at most two sites prepares from a mixture of product
states a state of weight at least `F` in `W`, with at most `b` symbols of memory per site and at
cost at most `w`. If `post` is true, a set of outcomes of positive probability may be selected,
and the bounds on memory and cost concern the selected branches; otherwise all outcomes are kept
and the gate count is also at most `w`. The initial dimension at a site is not bounded. -/
inductive CanReach (W : Submodule ℂ (EuclideanSpace ℂ (S → G)))
    (b : ℕ) (F : ℝ) (post : Bool) (w : ℕ) : Prop where
  /-- The data of a preparation: the circuit `c`, the selected branches `A` and the initial state
  `ρ`. The last inequality compares the weight in `W` of the unnormalized selected state with `F`
  times its trace. -/
  | of_circuit {X : S → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
      (c : Circuit (pairs S) KrausGate X 𝕏) (A : Finset c.Index)
      {ρ : Matrix (Config X) (Config X) ℂ} (ht : c.Forall KrausGate.ev KrausFamily.IsTP)
      (hin : ProductMixture X ρ) (hn : ρ.trace = 1)
      (hfit : ∀ z ∈ A, Fits 2 (Fintype.card G ^ b) c z)
      (hw : ∀ z ∈ A, work (joinCost (pairs S)) c z ≤ w)
      (hall : post = false → A = univ ∧ c.gateCount ≤ w)
      (hp : 0 < (selectBranches KrausGate.ev c A ρ).trace.re)
      (hf : F * (selectBranches KrausGate.ev c A ρ).trace.re ≤
        (W.starProjectionMatrix * selectBranches KrausGate.ev c A ρ).trace.re) :
      CanReach W b F post w

omit [DecidableEq S] in
/-- The projection onto the product vector with amplitudes inserted at one site is a mixture of
product states with one term. -/
theorem product_mixture {Ω T R : Type} (X : Ω → S → R) (o : S) (read : Ω → T) (f : T → ℂ) :
    ProductMixture (fun _ : S ↦ R)
      (vecMulVec (product X o read f) (star (product X o read f))) := by
  refine ⟨1, fun _ ↦ 1, fun _ ↦ factor X o read f, ?_⟩
  rw [Fintype.sum_unique, one_smul]
  rfl

omit [DecidableEq G] in
/-- The projection onto a unit vector has trace one. -/
theorem trace_pure {v : EuclideanSpace ℂ (S → G)} (hv : ‖v‖ = 1) :
    (vecMulVec v.ofLp (star v.ofLp)).trace = 1 := by
  rw [trace_vecMulVec]
  change ⟪v, v⟫_ℂ = 1
  simp [inner_self_eq_norm_sq_to_K, hv]

/-- A unit vector of `W` has weight one in `W`. -/
theorem weight_pure {v : EuclideanSpace ℂ (S → G)} (h : v ∈ W) (hv : ‖v‖ = 1) :
    (W.starProjectionMatrix * vecMulVec v.ofLp (star v.ofLp)).trace = 1 := by
  rw [mul_vecMulVec, trace_vecMulVec]
  change ⟪v, toEuclideanLin W.starProjectionMatrix v⟫_ℂ = 1
  rw [Submodule.toEuclideanLin_starProjectionMatrix, ContinuousLinearMap.coe_coe,
    W.starProjection_eq_self_iff.2 h, inner_self_eq_norm_sq_to_K, hv]
  simp

variable [One G] {d : ℕ}

local notation "𝕐" => (fun _ : S ↦ Fin d → G)

/-- Let a unitary circuit of at most `w` two-site gates, on registers of `d` symbols with
`1 ≤ d ≤ b`, map a product state to a unit vector `v ∈ W` in the slots zero and the symbol `1` in
all other slots. Then the weight `F` in `W` is reached at cost `w` for every `F ≤ 1`, with and
without the selection of outcomes. -/
theorem CanReach.of_clean (hd : 0 < d) (hb : d ≤ b) (hF : F ≤ 1)
    {c : UnitaryCircuit (pairs S) 𝕐} (hc : c.gateCount ≤ w)
    {x : (S → Fin d → G) → ℂ} (hx : ProductMixture 𝕐 (vecMulVec x (star x)))
    {v : EuclideanSpace ℂ (S → G)} (hv : v ∈ W) (hn : ‖v‖ = 1)
    (he : c.op *ᵥ x = clean d v.ofLp) : CanReach W b F post w := by
  let C := terminal hd c
  let ρ := vecMulVec x (star x)
  have ht := terminal_tp hd c
  have hi : C.map KrausGate.ev ρ = vecMulVec v.ofLp (star v.ofLp) :=
    terminal_map hd c he he
  have htr : ρ.trace = 1 := by
    rw [← C.trace_map KrausGate.ev ht, hi, trace_pure hn]
  have hh : C.gateCount ≤ w := (terminal_count hd c).trans hc
  have hq : 0 < Fintype.card G := Fintype.card_pos
  refine .of_circuit C univ ht hx htr
    (fun z _ ↦ terminal_fits hd (Nat.pow_le_pow_right hq hb) c z) ?_
    (fun _ ↦ ⟨rfl, hh⟩) ?_ ?_
  · intro z _
    have hj := work_le_gateCount (w := joinCost (pairs S)) (t := 1)
      (fun j ↦ Nat.sub_le_iff_le_add.2 (pairs_charge j)) C z
    rw [mul_one] at hj
    exact hj.trans hh
  · rw [selectBranches_univ, hi, trace_pure hn]
    exact zero_lt_one
  rw [selectBranches_univ, hi, trace_pure hn, weight_pure hv hn, Complex.one_re, mul_one]
  exact hF


omit [One G] in
/-- Let `B ≥ 0`. Suppose that for every branch of a circuit that has gates on at most two sites,
dimension at most `|G| ^ b` at each site after every layer, and cost at most `w`, the normalized
output `u` on a product vector satisfies `‖⟪u, v⟫‖ ^ 2 ≤ B` for all unit vectors `v ∈ W`. Then a
weight `F` in `W` reached at cost `w` is at most `B`. -/
theorem CanReach.fidelity (h : CanReach W b F post w) {B : ℝ} (hb : 0 ≤ B)
    (hbranch : ∀ {X : S → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
      (c : Circuit (pairs S) KrausGate X 𝕏) (z : c.Index),
      Fits 2 (Fintype.card G ^ b) c z → work (joinCost (pairs S)) c z ≤ w →
      ∀ (α : ℂ) (f : ∀ i, X i → ℂ) (u : EuclideanSpace ℂ (S → G)),
        u.ofLp = α • (c.kraus KrausGate.ev z *ᵥ fun x ↦ ∏ i, f i (x i)) → ‖u‖ = 1 →
        ∀ v ∈ W, ‖v‖ = 1 → ‖⟪u, v⟫_ℂ‖ ^ 2 ≤ B) :
    F ≤ B := by
  cases h with
  | of_circuit c A _ hin _ hfit hw _ hp hf =>
    have hh := BandWeightLE.of_branches (W := W) hb KrausGate.ev c A hin
      fun z hz ↦ hbranch c z (hfit z hz) (hw z hz)
    exact le_of_mul_le_mul_right (hf.trans hh) hp

end ManyBody.Routing

end
