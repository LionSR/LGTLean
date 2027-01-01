/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.ProductVacuum.ExchangeDressing

/-!
# The dressing of a product vacuum is analytic in the couplings

Let `H(c) = Σ_e ε_e + Σ_i c_i V_i` with a complex coupling `c_i` for every term, and let the terms
`V_i` satisfy the weak-coupling condition (`LGT.ProductVacuum.IsWeakPerturbationIn`). For
`|c_i| ≤ 1` the interaction with the terms `c_i V_i` satisfies the same condition, so the iterates

`T₀ = 0`, `T_{n+1}(x) = - ⟨x| e^{-T_n} (Σ_i c_i V_i) e^{T_n} |o⟩ / ε(x)`

of the cluster equation stay in the ball of radius `1/(2k)`. The difference `T_{n+1} - T_n` vanishes
to the order `n + 1` at `c = 0`, since the cluster map is linear in `c`, and so the Schwarz lemma of
order `n + 1` gives

`|T_{n+1}(x) - T_n(x)| ≤ (1/k) ‖c‖^{n+1}`, `‖c‖ = max_i |c_i| < 1`.

Hence the iterates converge, uniformly for `‖c‖ ≤ ρ < 1`, and the limit `T(c)` is an analytic
solution of the cluster equation. No contraction estimate is needed, and the couplings may differ
from term to term; this is used in `LGTLean/Reduction/ProductVacuum/Locality.lean` to switch off the
terms on a shell.

The proofs are in `LGTLean/Reduction/ProductVacuum/ExchangeDressing.lean`, for terms that are local
for an exchange factor, such as those of fermions. The definitions here are the case of the trivial
exchange factor.

This file mentions no gauge theory; it belongs in QICLean.

## Main definitions

* `LGT.ProductVacuum.coupled` — the interaction with the terms `c_i V_i`.
* `LGT.ProductVacuum.clusterIterate`, `LGT.ProductVacuum.dressing` — the iterates and their limit.

## Main results

* `LGT.ProductVacuum.IsWeakPerturbationIn.norm_clusterIterate_succ_sub_le` — the rate.
* `LGT.ProductVacuum.IsWeakPerturbationIn.dressing_eq` — the cluster equation of the limit.
* `LGT.ProductVacuum.IsWeakPerturbationIn.differentiableOn_dressing` — analyticity.
-/

open ManyBody Filter Topology Metric
open scoped ENNReal Matrix

noncomputable section

namespace LGT

namespace ProductVacuum

open ExchangeFactor

variable {E : Type*} [Fintype E] [DecidableEq E] {X : E → Type*} [∀ e, Fintype (X e)]
  [∀ e, DecidableEq (X e)] {o : Config X} {ι : Type*} {S : ι → Finset E}

/-! ### Interactions with couplings -/

/-- The interaction with the terms `c_i V_i`. -/
def coupled (Φ : Interaction X S) (c : ι → ℂ) : Interaction X S where
  term i := c i • Φ.term i
  mem i := Subalgebra.smul_mem _ (Φ.mem i) (c i)

@[simp]
theorem coupled_term (Φ : Interaction X S) (c : ι → ℂ) (i : ι) :
    (coupled Φ c).term i = c i • Φ.term i :=
  rfl

variable [Fintype ι] {ε : ∀ e, X e → ℝ} {Φ : Interaction X S} {Δ v : ℝ} {k d : ℕ} {p : ℝ≥0∞}
  [Fact (1 ≤ p)]

/-- Couplings of absolute value at most one keep the perturbation weak. -/
theorem IsWeakPerturbationIn.withCouplings
    (h : IsWeakPerturbationIn (.trivial o) p ε S Φ.term Δ v k d) {c : ι → ℂ} (hc : ‖c‖ ≤ 1) :
    IsWeakPerturbationIn (.trivial o) p ε S (coupled Φ c).term Δ v k d :=
  h.smul hc

/-- The cluster map with couplings is linear in the couplings. -/
theorem clusterStep_coupled (Φ : Interaction X S) (c : ι → ℂ) (T : Config X → ℂ) (x : Config X) :
    clusterStep ε (.trivial o) (coupled Φ c).term T x =
      -(∑ i, c i * conjExp (creation (.trivial o) T) (ofMatrix (Φ.term i)) (ket o) x) /
        (energy ε x : ℂ) :=
  clusterStep_smul c T x

/-! ### Differentiability in finite dimension -/

theorem differentiable_creation (o : Config X) :
    Differentiable ℂ (creation (.trivial o)) :=
  differentiable_creationWith _

variable (o ε) in
/-- The cluster map is smooth. -/
theorem contDiff_clusterStep (Ψ : Interaction X S) :
    ContDiff ℂ 1 (clusterStep ε (.trivial o) Ψ.term) :=
  contDiff_clusterStepWith _ ε _

/-- The cluster map is the combination, with the couplings, of the cluster maps of the terms. -/
theorem clusterStep_coupled_eq_sum [DecidableEq ι] (c : ι → ℂ) (T : Config X → ℂ) :
    clusterStep ε (.trivial o) (coupled Φ c).term T =
      ∑ i, c i • clusterStep ε (.trivial o) (coupled Φ (Pi.single i 1)).term T :=
  clusterStep_smul_eq_sum c T

/-! ### The iterates -/

variable (o ε Φ) in
/-- The iterates of the cluster map with the couplings `c`, from zero. -/
def clusterIterate (n : ℕ) (c : ι → ℂ) : Config X → ℂ :=
  clusterIterateWith (.trivial o) ε Φ.term n c

@[simp]
theorem clusterIterate_zero (c : ι → ℂ) : clusterIterate o ε Φ 0 c = 0 :=
  rfl

theorem clusterIterate_succ (n : ℕ) (c : ι → ℂ) :
    clusterIterate o ε Φ (n + 1) c =
      clusterStep ε (.trivial o) (coupled Φ c).term (clusterIterate o ε Φ n c) :=
  clusterIterateWith_succ n c

theorem clusterIterate_couplings_zero (n : ℕ) : clusterIterate o ε Φ n 0 = 0 :=
  clusterIterateWith_couplings_zero n

theorem differentiable_clusterIterate (n : ℕ) : Differentiable ℂ (clusterIterate o ε Φ n) :=
  differentiable_clusterIterateWith n

variable (o ε Φ) in
/-- The dressing `T(c)`: the limit of the iterates of the cluster equation. -/
def dressing (c : ι → ℂ) : Config X → ℂ :=
  dressingWith (.trivial o) ε Φ.term c

/-- The dressing is the sum of the differences of the iterates. -/
theorem dressing_eq_tsum (c : ι → ℂ) : dressing o ε Φ c =
    ∑' n, (clusterIterate o ε Φ (n + 1) c - clusterIterate o ε Φ n c) :=
  rfl

namespace IsWeakPerturbationIn

/-- The iterates stay in the ball of the cluster equation and have no vacuum component. -/
theorem clusterIterate_mem (h : IsWeakPerturbationIn (.trivial o) p ε S Φ.term Δ v k d) {c : ι → ℂ}
    (hc : ‖c‖ ≤ 1)
    (n : ℕ) : clusterIterate o ε Φ n c o = 0 ∧
      ∀ e, siteNorm o p (clusterIterate o ε Φ n c) e ≤ 1 / (2 * k) :=
  h.clusterIterateWith_mem (isCentralCharge_trivial _) hc n

/-- The difference of consecutive iterates vanishes to the order `n + 1` in the couplings. -/
theorem _root_.LGT.ProductVacuum.isBigO_clusterIterate_succ_sub (n : ℕ) :
    (fun c ↦ clusterIterate o ε Φ (n + 1) c - clusterIterate o ε Φ n c) =O[𝓝 0]
      fun c : ι → ℂ ↦ ‖c‖ ^ (n + 1) :=
  isBigO_clusterIterateWith_succ_sub n

/-- **The rate of the iteration**: `|T_{n+1} - T_n| ≤ (1/k) ‖c‖^{n+1}`, by the Schwarz lemma of
order `n + 1`. -/
theorem norm_clusterIterate_succ_sub_le (h : IsWeakPerturbationIn (.trivial o) p ε S Φ.term Δ v k d)
    {c : ι → ℂ}
    (hc : ‖c‖ < 1) (n : ℕ) :
    ‖clusterIterate o ε Φ (n + 1) c - clusterIterate o ε Φ n c‖ ≤ 1 / k * ‖c‖ ^ (n + 1) :=
  h.norm_clusterIterateWith_succ_sub_le (isCentralCharge_trivial _) hc n

/-- The iterates converge uniformly for couplings of absolute value at most `ρ < 1`. -/
theorem tendstoUniformlyOn_clusterIterate
    (h : IsWeakPerturbationIn (.trivial o) p ε S Φ.term Δ v k d) {ρ : ℝ}
    (hρ : ρ < 1) : TendstoUniformlyOn (clusterIterate o ε Φ) (dressing o ε Φ) atTop
      (closedBall (0 : ι → ℂ) ρ) :=
  h.tendstoUniformlyOn_clusterIterateWith (isCentralCharge_trivial _) hρ

theorem tendsto_clusterIterate (h : IsWeakPerturbationIn (.trivial o) p ε S Φ.term Δ v k d)
    {c : ι → ℂ}
    (hc : ‖c‖ < 1) :
    Tendsto (fun n ↦ clusterIterate o ε Φ n c) atTop (𝓝 (dressing o ε Φ c)) :=
  h.tendsto_clusterIterateWith (isCentralCharge_trivial _) hc

/-- The dressing has no vacuum component and lies in the ball of the cluster equation. -/
theorem dressing_mem (h : IsWeakPerturbationIn (.trivial o) p ε S Φ.term Δ v k d) {c : ι → ℂ}
    (hc : ‖c‖ < 1) :
    dressing o ε Φ c o = 0 ∧ ∀ e, siteNorm o p (dressing o ε Φ c) e ≤ 1 / (2 * k) :=
  h.dressingWith_mem (isCentralCharge_trivial _) hc

/-- **The dressing solves the cluster equation.** -/
theorem dressing_eq (h : IsWeakPerturbationIn (.trivial o) p ε S Φ.term Δ v k d) {c : ι → ℂ}
    (hc : ‖c‖ < 1) :
    clusterStep ε (.trivial o) (coupled Φ c).term (dressing o ε Φ c) = dressing o ε Φ c :=
  h.dressingWith_eq (isCentralCharge_trivial _) hc

/-- The cluster equation of the dressing, multiplied by the energy. -/
theorem energy_mul_dressing (h : IsWeakPerturbationIn (.trivial o) p ε S Φ.term Δ v k d) {c : ι → ℂ}
    (hc : ‖c‖ < 1)
    {x : Config X} (hx : x ≠ o) : (energy ε x : ℂ) * dressing o ε Φ c x =
      -(conjExp (creation (.trivial o) (dressing o ε Φ c)) (ofMatrix (coupled Φ c).hamiltonian)
        (ket o) x) :=
  h.energy_mul_dressingWith (isCentralCharge_trivial _) hc hx

/-- **The dressing is analytic in the couplings**: along every analytic family of couplings of
absolute value less than one it is analytic. -/
theorem differentiableOn_dressing (h : IsWeakPerturbationIn (.trivial o) p ε S Φ.term Δ v k d)
    {U : Set ℂ}
    (hU : IsOpen U) {γ : ℂ → ι → ℂ} (hγ : DifferentiableOn ℂ γ U) (hγ1 : ∀ z ∈ U, ‖γ z‖ < 1) :
    DifferentiableOn ℂ (fun z ↦ dressing o ε Φ (γ z)) U :=
  h.differentiableOn_dressingWith (isCentralCharge_trivial _) hU hγ hγ1

end IsWeakPerturbationIn

end ProductVacuum

end LGT

end
