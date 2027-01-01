/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ProductFormula.NestedOverlap
import LGTLean.Reduction.Digital.TermNorms
import LGTLean.Reduction.UniformTrotter.ProductFormula

/-!
# The hopping terms as a circuit of gates

In the product formula of `LGTLean/Reduction/UniformTrotter/ProductFormula.lean` every step contains
the evolution `e^{-i τ K}` of the sum `K = Σ_e k_e` of one bounded hopping term for every link. This
file replaces it by the gates `e^{-i s k_e}` of single links, in any order `e_1, …, e_N`,

`e^{-i τ k_1 / 2} ⋯ e^{-i τ k_N / 2} e^{-i τ k_N / 2} ⋯ e^{-i τ k_1 / 2}`

(`LGT.UniformTrotter.FluxHopping.hopCircuit`). Let the amplitudes be at most `κ` and let every
hopping term commute with all but `D` others. The second-order product formula in nested commutators
(`ProductFormula.norm_symmStep_sub_exp_le_nested_of_contractive`) then has the error

`‖hopCircuit(τ) - e^{-i τ K}‖ ≤ (2/3) |E| D² κ³ |τ|³`

in the operator norm (`LGT.UniformTrotter.FluxHopping.norm_hopCircuit_sub_le`): of the nested
commutators `[[k_a, k_b], k_c]` only those remain in which `b` is one of the `D` neighbours of `a`,
and `c` one of the `2D` neighbours of `a` or `b`. The translations of the fluxes and the coupling do
not enter.

The gate of one link rotates pairs of configurations
(`LGT.UniformTrotter.FluxHopping.hopGate_apply`). Gates of commuting terms, such as the magnetic
energies of the loops or the parts of the diagonal energy, multiply exactly
(`LGT.UniformTrotter.expI_sum`, `LGT.UniformTrotter.phase_sum`).

The statements mention no gauge theory; the file moves to QICLean with `LGT.FluxTail`.

## Main definitions

* `LGT.UniformTrotter.FluxHopping.hopGate`, `LGT.UniformTrotter.FluxHopping.hopCircuit` — the gate
  of one hopping term, and the circuit of all of them.

## Main results

* `ProductFormula.nestedSum_le_of_degree` — the nested commutators of a list of local terms.
* `LGT.UniformTrotter.expI_sum`, `LGT.UniformTrotter.phase_sum` — circuits of commuting gates.
* `LGT.UniformTrotter.FluxHopping.hopGate_apply` — the action of the gate of a hop.
* `LGT.UniformTrotter.FluxHopping.norm_hopCircuit_sub_le` — **the error of the circuit**.
* `LGT.UniformTrotter.FluxHopping.norm_pow_hopCircuit_sub_le` — the error in `r` steps.
-/

open scoped ComplexConjugate lp

noncomputable section

namespace ProductFormula

/-- **The nested commutators of local terms in a list.** Let the terms `A k` have norm at most `ω`,
let `A a` and `A b` commute unless `r a b`, and let every `a` be related to at most `Δ` terms. For
a list `l` of different terms, in any order, the sum over the terms of
`‖[[A_k, R_k], R_k]‖ + ½ ‖[[A_k, R_k], A_k]‖`, `R_k` the sum of the later ones, is at most
`8 ω³ Δ²` for each term of the list. -/
theorem nestedSum_le_of_degree {R κ : Type*} [NormedRing R] [Fintype κ] (A : κ → R)
    (r : κ → κ → Prop) [DecidableRel r] (hc : ∀ a b, ¬r a b → Commute (A a) (A b)) {ω : ℝ}
    (hω0 : 0 ≤ ω) (hω : ∀ k, ‖A k‖ ≤ ω) {Δ : ℕ} (hΔ : ∀ a, (Finset.univ.filter (r a)).card ≤ Δ)
    {l : List κ} (hl : l.Nodup) : nestedSum A l ≤ 8 * ω ^ 3 * Δ ^ 2 * l.length := by
  have h := nestedOverlapSum_le (id : Fin l.length → Fin l.length) (fun i j ↦ r (l.get i) (l.get j))
    (w := fun _ ↦ ω) (fun _ ↦ hω0) (fun _ ↦ le_rfl) (Δ := Δ) fun i ↦ by
      refine le_trans ?_ (hΔ (l.get i))
      rw [← Finset.card_map ⟨l.get, List.nodup_iff_injective_get.1 hl⟩]
      refine Finset.card_le_card fun k hk ↦ ?_
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      obtain ⟨j, hj, rfl⟩ := hk
      exact hj
  rw [Fintype.card_fin] at h
  refine le_trans ?_ h
  conv_lhs => rw [← List.ofFn_get l]
  rw [nestedSum_ofFn, nestedOverlapSum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have h0 : ∀ a b c : κ, ‖⁅⁅A a, A b⁆, A c⁆‖ ≤ 4 * ω * ω * ω := fun a b c ↦ by
    have h1 : ∀ x y : R, ‖⁅x, y⁆‖ ≤ 2 * ‖x‖ * ‖y‖ := norm_mul_sub_mul_le
    calc _ ≤ 2 * (2 * ‖A a‖ * ‖A b‖) * ‖A c‖ := (h1 _ _).trans (by gcongr; exact h1 _ _)
      _ ≤ 2 * (2 * ω * ω) * ω := by gcongr <;> exact hω _
      _ = _ := by ring
  have h1 : ∀ s₁ s₂ s₃ : Finset (Fin l.length),
      ‖⁅⁅∑ a ∈ s₁, A (l.get a), ∑ b ∈ s₂, A (l.get b)⁆, ∑ c ∈ s₃, A (l.get c)⁆‖ ≤
        ∑ a ∈ s₁, ∑ b ∈ s₂ with r (l.get a) (l.get b),
          ∑ c ∈ s₃ with r (l.get a) (l.get c) ∨ r (l.get b) (l.get c), 4 * ω * ω * ω :=
    fun s₁ s₂ s₃ ↦ (norm_lie_lie_sum_le (fun i ↦ A (l.get i))
      (fun i j ↦ r (l.get i) (l.get j)) (fun _ _ ↦ hc _ _) s₁ s₂ s₃).trans
        (Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦
          h0 _ _ _)
  have h2 := h1 (Finset.univ.filter (id · = k)) (Finset.univ.filter (k < ·))
    (Finset.univ.filter (k < ·))
  have h3 := h1 (Finset.univ.filter (id · = k)) (Finset.univ.filter (k < ·))
    (Finset.univ.filter (id · = k))
  have h4 : ∑ a with id a = k, A (l.get a) = A (l.get k) := by
    rw [Finset.sum_filter]
    exact (Finset.sum_ite_eq' _ _ _).trans (ite_eq_left (Finset.mem_univ k))
  simp only [Finset.filter_filter, Ring.lie_def, h4] at h2 h3
  simp only [id_eq] at h2 h3 ⊢
  linarith

end ProductFormula

namespace LGT

namespace UniformTrotter

open ProductFormula

/-! ### Products of commuting gates -/

section Commuting

variable {X κ : Type*} [Fintype κ]

private theorem sum_eq_sum_map {M : Type*} [AddCommMonoid M] (A : κ → M) {l : List κ}
    (hl : l.Nodup) (hl' : ∀ k, k ∈ l) : ∑ k, A k = (l.map A).sum := by
  classical
  rw [← List.sum_toFinset A hl]
  exact Finset.sum_congr (Finset.ext fun k ↦ by simp [hl' k]) fun _ _ ↦ rfl

/-- **The exponential of a sum of commuting terms is a circuit** of their gates, in any order. -/
theorem expI_sum {A : κ → ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} (h : ∀ a b, Commute (A a) (A b)) (t : ℝ)
    {l : List κ} (hl : l.Nodup) (hl' : ∀ k, k ∈ l) :
    expI (∑ k, A k) t = (l.map fun k ↦ expI (A k) t).prod := by
  rw [sum_eq_sum_map A hl hl']
  clear hl hl'
  induction l with
  | nil => simp [expI]
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, expI_add, ih, List.map_cons, List.prod_cons]
    refine Commute.list_sum_right _ _ fun b hb ↦ ?_
    obtain ⟨b, -, rfl⟩ := List.mem_map.1 hb
    exact h a b

/-- **The phase of a sum is a circuit** of the phases of its terms, in any order. -/
theorem phase_sum (f : κ → X → ℝ) (s : ℝ) {l : List κ} (hl : l.Nodup) (hl' : ∀ k, k ∈ l) :
    phase (fun x ↦ ∑ k, f k x) s = (l.map fun k ↦ phase (f k) s).prod := by
  have h : (fun x ↦ ∑ k, f k x) = fun x ↦ (l.map fun k ↦ f k x).sum :=
    funext fun x ↦ sum_eq_sum_map _ hl hl'
  rw [h]
  clear h hl hl'
  induction l with
  | nil =>
    refine ContinuousLinearMap.ext fun ψ ↦ lp.ext <| funext fun x ↦ ?_
    simp [phase_apply]
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, ← ih]
    exact phase_add _ _ _

end Commuting

/-! ### The circuit of the hopping gates -/

namespace FluxHopping

variable {E X : Type*} [FluxSpace E X] (𝓚 : FluxHopping E X)

/-- **The gate of the hopping term of one link**, `e^{-i s k_e}`. -/
def hopGate (e : E) (s : ℝ) : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ) :=
  expI (𝓚.hop e) s

/-- **The circuit of the hopping gates** in the order `e_1, …, e_N` of the list: the gates of time
`τ/2` in one direction and back,
`e^{-i τ k_1 / 2} ⋯ e^{-i τ k_N / 2} e^{-i τ k_N / 2} ⋯ e^{-i τ k_1 / 2}`. -/
def hopCircuit (l : List E) (τ : ℝ) : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ) :=
  (l.map fun e ↦ 𝓚.hopGate e (τ / 2)).prod * (l.map fun e ↦ 𝓚.hopGate e (τ / 2)).reverse.prod

/-- **The gate of a hop is a rotation of pairs of configurations.** If the amplitude `c_e(x)` of the
hop is zero or has the absolute value `a > 0`, then `e^{-i s k_e}` leaves the configurations with
`c_e(x) = 0` alone, and rotates every other pair `x`, `σ_e x` by the angle `a s`. -/
theorem hopGate_apply {e : E} {a : ℝ} (ha : a ≠ 0)
    (h : ∀ x, 𝓚.coeff e x = 0 ∨ ‖𝓚.coeff e x‖ = a) (s : ℝ) (ψ : ℓ²(X, ℂ)) (x : X) :
    𝓚.hopGate e s ψ x = if 𝓚.coeff e x = 0 then ψ x else
      Real.cos (a * s) * ψ x -
        Complex.I * (Real.sin (a * s) / a) * (𝓚.coeff e x * ψ (𝓚.perm e x)) := by
  set k := 𝓚.hop e with hk
  have hk2 : ∀ (φ : ℓ²(X, ℂ)) (x : X), k (k φ) x = (‖𝓚.coeff e x‖ ^ 2 : ℝ) * φ x := fun φ x ↦ by
    have hc : 𝓚.coeff e (𝓚.perm e x) = conj (𝓚.coeff e x) := by
      rw [← 𝓚.conj_coeff_perm e x, Complex.conj_conj]
    rw [hop_apply, hop_apply, 𝓚.perm_perm, hc, ← mul_assoc, Complex.mul_conj,
      Complex.normSq_eq_norm_sq]
  have hk3 : k (k (k ψ)) = ((a ^ 2 : ℝ) : ℂ) • k ψ := lp.ext <| funext fun x ↦ by
    rw [hk2, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    rcases h x with h0 | h0
    · rw [hop_apply, h0, zero_mul, mul_zero, mul_zero]
    · rw [h0]
  set u : ℝ → ℓ²(X, ℂ) := fun s ↦ ψ + (((Real.cos (a * s) - 1) / a ^ 2 : ℝ) : ℂ) • k (k ψ) +
    (((Real.sin (a * s) / a : ℝ) : ℂ) * -Complex.I) • k ψ with hu
  have hderiv : ∀ s, HasDerivAt u (-Complex.I • k (u s)) s := fun s ↦ by
    have h1 : HasDerivAt (fun s ↦ (((Real.cos (a * s) - 1) / a ^ 2 : ℝ) : ℂ))
        ((-(Real.sin (a * s) / a) : ℝ) : ℂ) s := by
      refine HasDerivAt.ofReal_comp ?_
      refine ((((Real.hasDerivAt_cos _).comp s ((hasDerivAt_id s).const_mul a)).sub_const
        1).div_const (a ^ 2)).congr_deriv ?_
      rw [id_eq]
      field_simp
    have h2 : HasDerivAt (fun s ↦ ((Real.sin (a * s) / a : ℝ) : ℂ))
        ((Real.cos (a * s) : ℝ) : ℂ) s := by
      refine HasDerivAt.ofReal_comp ?_
      refine (((Real.hasDerivAt_sin _).comp s ((hasDerivAt_id s).const_mul a)).div_const
        a).congr_deriv ?_
      rw [id_eq]
      field_simp
    refine (((h1.smul_const (k (k ψ))).const_add ψ).add
      ((h2.mul_const (-Complex.I)).smul_const (k ψ))).congr_deriv ?_
    have h3 : (((Real.cos (a * s) - 1) / a ^ 2 : ℝ) : ℂ) * ((a ^ 2 : ℝ) : ℂ) =
        ((Real.cos (a * s) : ℝ) : ℂ) - 1 := by
      rw [← Complex.ofReal_mul, div_mul_cancel₀ _ (pow_ne_zero 2 ha), Complex.ofReal_sub,
        Complex.ofReal_one]
    have h4 : -Complex.I * (((Real.sin (a * s) / a : ℝ) : ℂ) * -Complex.I) =
        ((-(Real.sin (a * s) / a) : ℝ) : ℂ) := by
      rw [mul_left_comm, neg_mul_neg, Complex.I_mul_I, Complex.ofReal_neg, mul_neg_one]
    simp only [hu, map_add, map_smul, hk3, smul_smul, h3, smul_add, h4]
    module
  have h1 : ‖u s - expI k s (u 0)‖ ≤ 0 * |s| :=
    FluxTail.norm_sub_exp_le_of_uIcc (𝓚.isSelfAdjoint_hop e) hderiv fun s _ ↦ by
      rw [sub_self, norm_zero]
  have hu0 : u 0 = ψ := by simp [hu]
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero, hu0] at h1
  rw [hopGate, ← hk, ← h1]
  simp only [hu, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hk2]
  rw [hk, hop_apply]
  rcases h x with h0 | h0
  · simp [h0]
  · have h2 : 𝓚.coeff e x ≠ 0 := fun h2 ↦ ha (by rw [← h0, h2, norm_zero])
    have h3 : (a : ℂ) ≠ 0 := by exact_mod_cast ha
    rw [ite_eq_right h2, h0]
    push_cast
    field_simp
    ring

/-- The gates of hopping terms that commute as weighted permutations commute: they can be applied at
the same time. -/
theorem commute_hopGate {e e' : E} (h : ∀ x, 𝓚.perm e (𝓚.perm e' x) = 𝓚.perm e' (𝓚.perm e x) ∧
    𝓚.coeff e' x * 𝓚.coeff e (𝓚.perm e' x) = 𝓚.coeff e x * 𝓚.coeff e' (𝓚.perm e x)) (s s' : ℝ) :
    Commute (𝓚.hopGate e s) (𝓚.hopGate e' s') := by
  let : NormedAlgebra ℚ (ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) := .restrictScalars ℚ ℂ _
  exact ((((𝓚.commute_hop h).smul_left _).smul_right _).smul_left _ |>.smul_right _).exp

theorem norm_hopGate_apply (e : E) (s : ℝ) (ψ : ℓ²(X, ℂ)) : ‖𝓚.hopGate e s ψ‖ = ‖ψ‖ :=
  norm_expI_apply (𝓚.isSelfAdjoint_hop e) s ψ

private theorem hopCircuit_eq_symmStep (l : List E) (τ : ℝ) :
    𝓚.hopCircuit l τ = symmStep (fun e ↦ Complex.I • 𝓚.hop e) l ((-τ : ℝ) : ℂ) := by
  have h : ((-τ : ℝ) : ℂ) / 2 = -((τ / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [hopCircuit, symmStep, step, step, h, List.map_reverse, List.reverse_reverse]
  rfl

theorem norm_hopCircuit_apply (l : List E) (τ : ℝ) (ψ : ℓ²(X, ℂ)) :
    ‖𝓚.hopCircuit l τ ψ‖ = ‖ψ‖ := by
  have h : ∀ (L : List (ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ))), (∀ A ∈ L, ∀ φ, ‖A φ‖ = ‖φ‖) →
      ∀ φ, ‖L.prod φ‖ = ‖φ‖ := fun L hL ↦ by
    induction L with
    | nil => exact fun φ ↦ rfl
    | cons A L ih =>
      intro φ
      rw [List.prod_cons, mul_apply_eq_comp, hL A List.mem_cons_self,
        ih fun B hB ↦ hL B (List.mem_cons_of_mem _ hB)]
  have h1 : ∀ A ∈ l.map fun e ↦ 𝓚.hopGate e (τ / 2), ∀ φ, ‖A φ‖ = ‖φ‖ := fun A hA φ ↦ by
    obtain ⟨e, -, rfl⟩ := List.mem_map.1 hA
    exact 𝓚.norm_hopGate_apply e _ φ
  rw [hopCircuit, mul_apply_eq_comp, h _ h1, h _ fun A hA ↦ h1 A (List.mem_reverse.1 hA)]

variable [Fintype E]

/-- **The error of the circuit of the hopping gates.** If every hopping term commutes with all but
`D` others and the amplitudes are at most `κ`, the circuit of the gates of all links, in any order,
differs from `e^{-i τ K}` by at most `(2/3) |E| D² κ³ τ³`. -/
theorem norm_hopCircuit_sub_le {D : ℕ} (h𝓚 : 𝓚.IsLocal D) {l : List E} (hl : l.Nodup)
    (hl' : ∀ e, e ∈ l) (τ : ℝ) :
    ‖𝓚.hopCircuit l τ - expI 𝓚.op τ‖ ≤
      2 / 3 * Fintype.card E * D ^ 2 * 𝓚.bound ^ 3 * |τ| ^ 3 := by
  classical
  choose S hS h using h𝓚
  have hgen : ∀ l : List E, gen (fun e ↦ Complex.I • 𝓚.hop e) l =
      Complex.I • gen (fun e ↦ 𝓚.hop e) l := fun l ↦ gen_smul _ _ _
  have hsa : ∀ l : List E, IsSelfAdjoint (gen (fun e ↦ 𝓚.hop e) l) := fun l ↦ by
    induction l with
    | nil => exact IsSelfAdjoint.zero _
    | cons a l ih => rw [gen_cons]; exact (𝓚.isSelfAdjoint_hop a).add ih
  have hop : gen (fun e ↦ 𝓚.hop e) l = 𝓚.op := by
    rw [gen, ← sum_eq_sum_map _ hl hl', op]
  have h1 := norm_symmStep_sub_exp_le_nested_of_contractive (A := fun e ↦ Complex.I • 𝓚.hop e) (fun l u ↦
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ψ ↦ by
      rw [hgen, FluxTail.norm_exp_smul_apply (hsa l), one_mul]) (-τ) l
  have h2 := nestedSum_le_of_degree (fun e ↦ Complex.I • 𝓚.hop e) (fun e e' ↦ e' ∈ S e)
    (fun e e' he ↦ ((𝓚.commute_hop fun x ↦ ⟨((h e e' he).2 x).1, ((h e e' he).2 x).2.1⟩).smul_left
      _).smul_right _) 𝓚.bound_nonneg (fun e ↦ by
        rw [norm_smul, Complex.norm_I, one_mul]
        exact ContinuousLinearMap.opNorm_le_bound _ 𝓚.bound_nonneg (𝓚.norm_hop_apply_le e))
    (Δ := D) (fun e ↦ by simpa using hS e) hl
  have hlen : l.length = Fintype.card E := by
    rw [← List.toFinset_card_of_nodup hl, ← Finset.card_univ]
    exact congrArg _ (Finset.ext fun e ↦ by simp [hl' e])
  rw [hgen, hop, ← hopCircuit_eq_symmStep, Complex.ofReal_neg, ← expI, abs_neg] at h1
  rw [hlen] at h2
  refine h1.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans (le_of_eq ?_))
  ring

/-- **The error of the circuit in `r` steps.** In the step
`S(τ) = e^{-i τ F / 2} G e^{-i τ K} e^{-i τ F / 2}`, `F` a real function and `G` an isometry,
replace `e^{-i τ K}` by the circuit of the hopping gates. The error of `r` steps is at most `r`
times that of one circuit. -/
theorem norm_pow_hopCircuit_sub_le {D : ℕ} (h𝓚 : 𝓚.IsLocal D) {l : List E} (hl : l.Nodup)
    (hl' : ∀ e, e ∈ l) (F : X → ℝ) {G : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} (hG : ∀ ψ, ‖G ψ‖ = ‖ψ‖) (τ : ℝ)
    (r : ℕ) (ψ : ℓ²(X, ℂ)) :
    ‖((phase F (τ / 2) * (G * 𝓚.hopCircuit l τ) * phase F (τ / 2)) ^ r) ψ -
        ((phase F (τ / 2) * (G * expI 𝓚.op τ) * phase F (τ / 2)) ^ r) ψ‖ ≤
      r * (2 / 3 * Fintype.card E * D ^ 2 * 𝓚.bound ^ 3 * |τ| ^ 3) * ‖ψ‖ := by
  set δ := 2 / 3 * Fintype.card E * D ^ 2 * 𝓚.bound ^ 3 * |τ| ^ 3 with hδ
  have h1 : ∀ {U : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)}, (∀ φ, ‖U φ‖ = ‖φ‖) →
      ‖phase F (τ / 2) * (G * U) * phase F (τ / 2)‖ ≤ 1 := fun {U} hU ↦
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun φ ↦ by
      simp only [mul_apply_eq_comp, norm_phase_apply, hG, hU, one_mul, le_refl]
  have h2 : ‖phase F (τ / 2) * (G * 𝓚.hopCircuit l τ) * phase F (τ / 2) -
      phase F (τ / 2) * (G * expI 𝓚.op τ) * phase F (τ / 2)‖ ≤ δ := by
    rw [← sub_mul, ← mul_sub, ← mul_sub]
    refine ContinuousLinearMap.opNorm_le_bound _ (by have := 𝓚.bound_nonneg; positivity) fun φ ↦ ?_
    rw [mul_apply_eq_comp, mul_apply_eq_comp, mul_apply_eq_comp, norm_phase_apply, hG]
    refine (ContinuousLinearMap.le_of_opNorm_le _ (𝓚.norm_hopCircuit_sub_le h𝓚 hl hl' τ)
      _).trans_eq ?_
    rw [norm_phase_apply]
  have h3 := norm_pow_sub_pow_le (h1 (𝓚.norm_hopCircuit_apply l τ))
    (h1 (norm_expI_apply 𝓚.isSelfAdjoint_op τ)) r
  rw [one_pow, mul_one] at h3
  rw [← sub_apply]
  exact ContinuousLinearMap.le_of_opNorm_le _
    (h3.trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg r))) ψ

end FluxHopping

end UniformTrotter

end LGT

end
