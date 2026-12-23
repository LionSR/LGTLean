/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.Schwinger.Flux
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.LinearAlgebra.LinearIndependent.Defs

/-!
# Elimination of the gauge field on an open chain for arbitrary matter

On an open chain the configuration `s` of the matter determines the fluxes, by the charges
`Q s` of the sites and the Gauss law. The map `W` sends `s` to the state with that configuration
and these fluxes. This file proves that an operator of the gauge theory satisfies `K ∘ W = W ∘ T`,
with `T` an operator of the matter alone, as soon as the change of the fluxes by `K` is the one
that the Gauss law requires for the charge moved by `T`. The matter is an arbitrary set of
configurations with integer charges, the fluxes lie in any additive group, and no property of
the coefficients is used. The hard-core bosons of `LGT.Schwinger.hamiltonian_comp_embed` and the
fermions with any number of flavours of `LGT.Schwinger.speciesHamiltonian_comp_speciesEmbed` are
instances.

Source: Bañuls, Cichy, Cirac and Jansen, arXiv:1305.3765v2, lines 277–285 (one flavour);
Bañuls, Cichy, Cirac, Jansen and Kühn, arXiv:1611.00705, the elimination leading to
`spin_hamiltonian_raw` (several flavours).

## Main definitions

* `LGT.Schwinger.gaussEmbed` — the map `W`.
* `LGT.Schwinger.Transports` — an operator of the matter that changes the charges by `δ`.
* `LGT.Schwinger.Lifts` — an operator of the gauge theory that acts on the matter as `T` and on
  the fluxes by a map.

## Main results

* `LGT.diagEnd_sum` — the diagonal operator of a sum of functions.
* `LGT.Schwinger.comp_gaussEmbed_of_neutral`, `LGT.Schwinger.comp_gaussEmbed_forward`,
  `LGT.Schwinger.comp_gaussEmbed_backward` — **`K ∘ W = W ∘ T`** for neutral operators and for
  the two directions of hopping.
-/

noncomputable section

namespace LGT

namespace Schwinger

variable {𝕜 : Type*} [CommRing 𝕜] {Λ : Type*} {L : ℕ} {S H : Type*}

omit [CommRing 𝕜] in
/-- The diagonal operator of a sum of functions is the sum of their diagonal operators. -/
theorem _root_.LGT.diagEnd_sum [CommSemiring 𝕜] {ι : Type*} (J : Finset ι) (f : ι → S → 𝕜) :
    diagEnd (fun s ↦ ∑ i ∈ J, f i s) = ∑ i ∈ J, diagEnd (f i) :=
  Finsupp.lhom_ext fun s a ↦ by
    rw [diagEnd_single, LinearMap.sum_apply, Finset.sum_mul, Finsupp.single_finsetSum]
    simp only [diagEnd_single]

/-! ### Operators of the matter that move charge -/

/-- The operator `T` changes the charge `Q` of the basis states by `δ`: its matrix element between
two basis states vanishes unless their charges differ by `δ`. The charge may be an integer, as for
one site, or the integers of all sites. -/
def Transports {A : Type*} [AddCommGroup A] (Q : S → A) (δ : A) (T : Module.End 𝕜 (S →₀ 𝕜)) :
    Prop :=
  ∀ s s', T (Finsupp.single s 1) s' ≠ 0 → Q s' = Q s + δ

namespace Transports

variable {A : Type*} [AddCommGroup A] {Q : S → A} {δ δ' : A} {T T' : Module.End 𝕜 (S →₀ 𝕜)}

theorem mul (hT : Transports Q δ T) (hT' : Transports Q δ' T') :
    Transports Q (δ + δ') (T * T') := by
  intro s s' h
  have hexp : T (T' (Finsupp.single s 1)) =
      (T' (Finsupp.single s 1)).sum fun t a ↦ a • T (Finsupp.single t 1) := by
    conv_lhs => rw [← Finsupp.sum_single (T' (Finsupp.single s 1))]
    rw [map_finsuppSum]
    exact Finsupp.sum_congr fun t _ ↦ by rw [← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [Module.End.mul_apply, hexp, Finsupp.sum_apply, Finsupp.sum] at h
  obtain ⟨t, _, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [Finsupp.smul_apply, smul_eq_mul] at ht
  rw [hT t s' (right_ne_zero_of_mul ht), hT' s t (left_ne_zero_of_mul ht)]
  abel

theorem smul (hT : Transports Q δ T) (a : 𝕜) : Transports Q δ (a • T) := fun s s' h ↦
  hT s s' (right_ne_zero_of_mul (by simpa using h))

theorem sum {ι : Type*} (J : Finset ι) {T : ι → Module.End 𝕜 (S →₀ 𝕜)}
    (hT : ∀ i ∈ J, Transports Q δ (T i)) : Transports Q δ (∑ i ∈ J, T i) := by
  intro s s' h
  rw [LinearMap.sum_apply, Finsupp.finsetSum_apply] at h
  obtain ⟨i, hi, h'⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact hT i hi s s' h'

theorem one : Transports Q 0 (1 : Module.End 𝕜 (S →₀ 𝕜)) := by
  classical
  intro s s' h
  rw [Module.End.one_apply, Finsupp.single_apply] at h
  rw [add_zero, (ite_ne_right_iff.mp h).1]

/-- A diagonal operator preserves every charge. -/
theorem diagEnd (g : S → 𝕜) : Transports Q 0 (LGT.diagEnd g) := by
  classical
  intro s s' h
  rw [diagEnd_single, Finsupp.single_apply] at h
  rw [add_zero, (ite_ne_right_iff.mp h).1]

/-- A product of commuting neutral operators is neutral. -/
theorem noncommProd {ι : Type*} (J : Finset ι) {T : ι → Module.End 𝕜 (S →₀ 𝕜)}
    (hc : (J : Set ι).Pairwise fun i j ↦ Commute (T i) (T j))
    (hT : ∀ i ∈ J, Transports Q 0 (T i)) : Transports Q 0 (J.noncommProd T hc) :=
  Finset.noncommProd_induction J T hc (Transports Q 0)
    (fun _ _ h h' ↦ by simpa using h.mul h') one hT

end Transports

/-! ### Operators of the gauge theory -/

variable [AddCommGroup H] [Module 𝕜 H] (b : S → (Fin L → Λ) → H)

/-- The operator `K` of the gauge theory acts on the states `b s l`, with matter configuration `s`
and fluxes `l`, as the operator `T` on the matter and as the map `σ` on the fluxes. -/
def Lifts (σ : (Fin L → Λ) → Fin L → Λ) (K : Module.End 𝕜 H) (T : Module.End 𝕜 (S →₀ 𝕜)) :
    Prop :=
  ∀ s l, K (b s l) = Finsupp.linearCombination 𝕜 (fun s' ↦ b s' (σ l)) (T (Finsupp.single s 1))

namespace Lifts

variable {b} {σ σ' : (Fin L → Λ) → Fin L → Λ} {K K' : Module.End 𝕜 H}
  {T T' : Module.End 𝕜 (S →₀ 𝕜)}

theorem mul (h : Lifts b σ K T) (h' : Lifts b σ' K' T') :
    Lifts b (σ ∘ σ') (K * K') (T * T') := by
  intro s l
  rw [Module.End.mul_apply, h' s l, Module.End.mul_apply]
  generalize T' (Finsupp.single s 1) = ψ
  induction ψ using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single t a =>
    rw [Finsupp.linearCombination_single, map_smul, h t (σ' l), ← map_smul, ← map_smul,
      Finsupp.smul_single, smul_eq_mul, mul_one]
    rfl

theorem smul (h : Lifts b σ K T) (a : 𝕜) : Lifts b σ (a • K) (a • T) := fun s l ↦ by
  rw [LinearMap.smul_apply, h s l, LinearMap.smul_apply, map_smul]

theorem sum {ι : Type*} (J : Finset ι) {K : ι → Module.End 𝕜 H}
    {T : ι → Module.End 𝕜 (S →₀ 𝕜)} (h : ∀ i ∈ J, Lifts b σ (K i) (T i)) :
    Lifts b σ (∑ i ∈ J, K i) (∑ i ∈ J, T i) := fun s l ↦ by
  rw [LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
  exact Finset.sum_congr rfl fun i hi ↦ h i hi s l

end Lifts

/-! ### The states determined by the Gauss law -/

variable [AddCommGroup Λ] (Q : S → Fin (L + 1) → ℤ) (u : Λ)

/-- **The map `W` from the matter alone to the gauge theory**: the configuration `s` goes to the
state `b s l` with the fluxes `l` that the Gauss law determines from the charges of `s`, in units
of `u`. -/
def gaussEmbed : (S →₀ 𝕜) →ₗ[𝕜] H :=
  Finsupp.linearCombination 𝕜 fun s ↦ b s fun e ↦ gaussFlux (Q s) e • u

theorem gaussEmbed_single (s : S) (a : 𝕜) :
    gaussEmbed b Q u (Finsupp.single s a) = a • b s fun e ↦ gaussFlux (Q s) e • u := by
  rw [gaussEmbed, Finsupp.linearCombination_single]

/-- `W` is injective when the states `b s l` are linearly independent. -/
theorem gaussEmbed_injective (hb : LinearIndependent 𝕜 fun p : S × (Fin L → Λ) ↦ b p.1 p.2) :
    Function.Injective (gaussEmbed (𝕜 := 𝕜) b Q u) :=
  hb.comp (fun s ↦ (s, fun e ↦ gaussFlux (Q s) e • u)) fun _ _ h ↦ congrArg Prod.fst h

variable {b Q u} {σ : (Fin L → Λ) → Fin L → Λ} {K : Module.End 𝕜 H} {T : Module.End 𝕜 (S →₀ 𝕜)}

/-- **`K ∘ W = W ∘ T`** when the change of the fluxes by `K` is the change of the fluxes of the
Gauss law between the configurations connected by `T`. -/
theorem comp_gaussEmbed (hK : Lifts b σ K T)
    (hσ : ∀ s s', T (Finsupp.single s 1) s' ≠ 0 →
      (σ fun e ↦ gaussFlux (Q s) e • u) = fun e ↦ gaussFlux (Q s') e • u) :
    K ∘ₗ gaussEmbed b Q u = gaussEmbed b Q u ∘ₗ T := by
  refine Finsupp.lhom_ext fun s a ↦ ?_
  have ha : (Finsupp.single s a : S →₀ 𝕜) = a • Finsupp.single s 1 := by simp
  rw [LinearMap.comp_apply, LinearMap.comp_apply, ha, map_smul, map_smul, map_smul, map_smul]
  congr 1
  rw [gaussEmbed_single, one_smul, hK, gaussEmbed, Finsupp.linearCombination_apply,
    Finsupp.linearCombination_apply]
  exact Finsupp.sum_congr fun s' hs' ↦ by rw [hσ s s' (Finsupp.mem_support_iff.mp hs')]

section Intertwine

variable {W : (S →₀ 𝕜) →ₗ[𝕜] H} {K' : Module.End 𝕜 H} {T' : Module.End 𝕜 (S →₀ 𝕜)}

omit [AddCommGroup Λ] in
theorem intertwine_add (h : K ∘ₗ W = W ∘ₗ T) (h' : K' ∘ₗ W = W ∘ₗ T') :
    (K + K') ∘ₗ W = W ∘ₗ (T + T') := by
  rw [LinearMap.add_comp, LinearMap.comp_add, h, h']

omit [AddCommGroup Λ] in
theorem intertwine_sum {ι : Type*} (J : Finset ι) {K : ι → Module.End 𝕜 H}
    {T : ι → Module.End 𝕜 (S →₀ 𝕜)} (h : ∀ i ∈ J, K i ∘ₗ W = W ∘ₗ T i) :
    (∑ i ∈ J, K i) ∘ₗ W = W ∘ₗ ∑ i ∈ J, T i := by
  refine LinearMap.ext fun ψ ↦ ?_
  simp only [LinearMap.comp_apply, LinearMap.sum_apply, map_sum]
  exact Finset.sum_congr rfl fun i hi ↦ LinearMap.congr_fun (h i hi) ψ

end Intertwine

/-- An operator that changes neither the charges nor the fluxes. -/
theorem comp_gaussEmbed_of_neutral (hK : Lifts b id K T) (hT : Transports Q 0 T) :
    K ∘ₗ gaussEmbed b Q u = gaussEmbed b Q u ∘ₗ T :=
  comp_gaussEmbed hK fun s s' h ↦ by rw [hT s s' h, add_zero]; rfl

/-- A function of the fluxes acts on the states of the Gauss law as the function of the fluxes
that the charges determine, a long-range interaction of the charges. -/
theorem comp_gaussEmbed_flux {f : (Fin L → Λ) → 𝕜} (hK : ∀ s l, K (b s l) = f l • b s l) :
    K ∘ₗ gaussEmbed b Q u =
      gaussEmbed b Q u ∘ₗ diagEnd fun s ↦ f fun e ↦ gaussFlux (Q s) e • u := by
  refine Finsupp.lhom_ext fun s a ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, diagEnd_single, gaussEmbed_single,
    gaussEmbed_single, map_smul, hK, smul_smul, mul_comm]

/-- **A hop along the link `e` from its target to its source**, which raises the flux on `e`. -/
theorem comp_gaussEmbed_forward {e : Fin L}
    (hK : Lifts b (fun l ↦ Function.update l e (l e + u)) K T)
    (hT : Transports Q (Pi.single (Fin.castSucc e) 1 - Pi.single (Fin.succ e) 1) T) :
    K ∘ₗ gaussEmbed b Q u = gaussEmbed b Q u ∘ₗ T :=
  comp_gaussEmbed hK fun s s' h ↦ by
    rw [hT s s' h, ← add_sub_assoc, gaussFlux_hopForward]
    funext e'
    by_cases he : e' = e
    · subst he
      simp [add_smul]
    · simp [he]

/-- **A hop against the link `e` from its source to its target**, which lowers the flux on
`e`. -/
theorem comp_gaussEmbed_backward {e : Fin L}
    (hK : Lifts b (fun l ↦ Function.update l e (l e - u)) K T)
    (hT : Transports Q (Pi.single (Fin.succ e) 1 - Pi.single (Fin.castSucc e) 1) T) :
    K ∘ₗ gaussEmbed b Q u = gaussEmbed b Q u ∘ₗ T :=
  comp_gaussEmbed hK fun s s' h ↦ by
    rw [hT s s' h, ← add_sub_assoc, gaussFlux_hopBackward]
    funext e'
    by_cases he : e' = e
    · subst he
      simp [sub_smul]
    · simp [he]

end Schwinger

end LGT

end
