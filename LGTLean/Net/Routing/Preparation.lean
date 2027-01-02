/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Routing.Fit
import LGTLean.Net.Crossing.Mixture

/-!
# Preparation cost with a bound on local memory

The sites start in an arbitrary separable mixture. At every layer
boundary a wire can store up to `b` output symbols. With postselection
we only charge the selected paths, even for vanishingly small positive
success probability. With no postselection we impose the full gate
budget. Both models contain the clean unitary constructions.

This finite-register construction belongs with the unitary circuit model in QICLean.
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

/-- A two-site implementation at specified fidelity, with or without
postselection. An input wire need not itself be small. -/
inductive CanReach (W : Submodule ℂ (EuclideanSpace ℂ (S → G)))
    (b : ℕ) (F : ℝ) (post : Bool) (w : ℕ) : Prop where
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
theorem product_mixture {Ω T R : Type} (X : Ω → S → R) (o : S) (read : Ω → T) (f : T → ℂ) :
    ProductMixture (fun _ : S ↦ R)
      (vecMulVec (product X o read f) (star (product X o read f))) := by
  refine ⟨1, fun _ ↦ 1, fun _ ↦ factor X o read f, ?_⟩
  rw [Fintype.sum_unique, one_smul]
  rfl

omit [DecidableEq G] in
theorem trace_pure {v : EuclideanSpace ℂ (S → G)} (hv : ‖v‖ = 1) :
    (vecMulVec v.ofLp (star v.ofLp)).trace = 1 := by
  rw [trace_vecMulVec]
  change ⟪v, v⟫_ℂ = 1
  simp [inner_self_eq_norm_sq_to_K, hv]

theorem weight_pure {v : EuclideanSpace ℂ (S → G)} (h : v ∈ W) (hv : ‖v‖ = 1) :
    (W.starProjectionMatrix * vecMulVec v.ofLp (star v.ofLp)).trace = 1 := by
  rw [mul_vecMulVec, trace_vecMulVec]
  change ⟪v, toEuclideanLin W.starProjectionMatrix v⟫_ℂ = 1
  rw [Submodule.toEuclideanLin_starProjectionMatrix, ContinuousLinearMap.coe_coe,
    W.starProjection_eq_self_iff.2 h, inner_self_eq_norm_sq_to_K, hv]
  simp

variable [One G] {d : ℕ}

local notation "𝕐" => (fun _ : S ↦ Fin d → G)

/-- Exact deterministic encoding implies feasibility at every lower
fidelity in either model. -/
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
/-- Upper bound the attainable conditional fidelity by bounding the
normalized pure outputs individually. -/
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
