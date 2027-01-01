/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.ConstrainedGap
import LGTLean.Reduction.GroundStateBox
import LGTLean.States.GroundStateMPS.LocalConstraint
import LGTLean.States.GroundStateMPS.OnsiteBond

/-!
# Matrix product states for the ground state of a constrained chain

Let `H = d + T` on `ℓ²(X)` have a normalized ground state `Ω` with gap `Δ`, where `d` is an
unbounded diagonal term and `T` is bounded and self-adjoint, `‖T‖ ≤ τ`. Let the weight of `Ω`
outside a finite box of configurations be at most `η²`. Let the configurations of the box be those
of an open chain of `L + 1` sites with local dimension `q` that satisfy a condition on every digit
and an equality `x_l = y_{l+1}` of labels with `F` values on every link. Let the matrix of `H` on
the box be the restriction of a sum of on-site terms and of terms `b_l`, `‖b_l‖ ≤ J`, on the links,
which change the label of their link and keep the labels of the neighbouring links. If
`8 η (1 + 2 τ/Δ) ≤ ε ≤ 1`, there is a function `Ψ` on `X`, `‖Ψ‖ = 1`, that vanishes outside the box,
is a matrix product state on the chain of bond dimension

`F ⌊exp(C(q) (2 + 2J/Δ) + 64 √((2 + 2J/Δ) B(q)) log(8 (L + 1) c / ε))⌋`

and satisfies `‖Ψ - Ω‖ ≤ ε` (`LGT.GroundStateMPS.exists_isOpenMPS_of_constraints`). In a lattice
gauge theory the box consists of the configurations that satisfy Gauss' law and have bounded fluxes.
The terms on the chain between configurations that violate the constraints are arbitrary, and the
on-site terms do not enter the bond dimension.

**The proof.**

1. The matrix of `H` on the box has a unique ground state with gap `Δ/2`, close to `Ω`
   (`LGT.FluxTail.exists_isGapped_boxMatrix`).
2. The ground state on the box is the gapped ground state of a chain without constraints, whose
   terms on the links have norm at most `J + Δ/2`
   (`LGT.FluxPotential.exists_isGapped_of_constraints`).
3. The area law gives a matrix product state near it
   (`LGT.GroundStateMPS.exists_isOpenMPS_of_onsite_add_bond`).
4. The indicator of the constraints is a matrix product state of bond dimension `F`
   (`LGT.GroundStateMPS.isOpenMPS_constraints`). The product of the two satisfies the constraints
   exactly and is not farther from `Ω`.

A configuration of the box may be the image of several configurations of the chain, if some digits
are not used: in an open chain with a link variable to the right of every site, the last site has no
link. The maps `reset` of the digits choose one of them.

The statements mention no gauge theory; they move to TNLean.

## Main results

* `LGT.GroundStateMPS.isOpenMPS_constraints` — the constraints are a matrix product state.
* `LGT.GroundStateMPS.exists_isOpenMPS_of_constraints` — **matrix product states for the ground
  state of a constrained chain**.
-/

open Matrix ManyBody
open scoped Matrix.Norms.L2Operator lp InnerProductSpace

noncomputable section

namespace LGT

namespace GroundStateMPS

open FluxTail FluxPotential TNLean.MPS.AreaLaw

variable {L q F : ℕ} {Y : Type*} [DecidableEq Y]

/-- **The constraints of a chain are a matrix product state** of bond dimension `F`, the number of
values of the labels: the indicator of the configurations with a condition `G_v` on every digit and
with equal labels `x_l = y_{l+1}` on every link. -/
theorem isOpenMPS_constraints {x y : Fin (L + 1) → Fin q → Y} {value : Fin F → Y}
    (hx : ∀ v p, x v p ∈ Set.range value) (G : Fin (L + 1) → Fin q → Prop)
    [∀ v p, Decidable (G v p)] :
    IsOpenMPS (L + 1) q F fun c ↦
      if (∀ v, G v (c v)) ∧ ∀ l, Matched x y l c then 1 else 0 := by
  choose label hlabel using hx
  refine isOpenMPS_of_prevLabel label (fun v f p ↦ if G v p ∧ ∀ f' ∈ f, value f' = y v p then 1
    else 0) fun c ↦ ?_
  have key : ((∀ v, G v (c v)) ∧ ∀ l, Matched x y l c) ↔
      ∀ v, G v (c v) ∧ ∀ f' ∈ prevLabel label c v, value f' = y v (c v) := by
    constructor
    · rintro ⟨h1, h2⟩ v
      refine ⟨h1 v, fun f' hf' ↦ ?_⟩
      rw [prevLabel] at hf'
      split_ifs at hf' with hv
      · obtain rfl : _ = f' := Option.some.inj hf'
        have h3 := h2 ⟨v.val - 1, by omega⟩
        have h4 : (⟨v.val - 1, by omega⟩ : Fin L).succ = v := Fin.ext (by simp; omega)
        rw [Matched, h4] at h3
        rw [hlabel]
        exact h3
      · exact absurd hf' (by simp)
    · intro h
      refine ⟨fun v ↦ (h v).1, fun l ↦ ?_⟩
      have h1 := (h l.succ).2 (label l.castSucc (c l.castSucc)) (by
        rw [prevLabel, dite_eq_left (by simp : 0 < l.succ.val)]
        rfl)
      rw [hlabel] at h1
      exact h1
  by_cases hc : (∀ v, G v (c v)) ∧ ∀ l, Matched x y l c
  · rw [ite_eq_left hc]
    exact (Finset.prod_eq_one fun v _ ↦ ite_eq_left (key.1 hc v)).symm
  · rw [ite_eq_right hc]
    obtain ⟨v, hv⟩ := not_forall.1 (mt key.2 hc)
    exact (Finset.prod_eq_zero (Finset.mem_univ v) (ite_eq_right hv)).symm

variable {X I : Type*} [Fintype I] [DecidableEq I] {e : I ↪ X} {d : X → ℝ}
  {T : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)}

omit [DecidableEq Y] in
/-- **Matrix product states for the ground state of a Hamiltonian that is a constrained chain on a
finite box.** Let `Ω` be a normalized ground state of `H = d + T` on `ℓ²(X)` with energy `E₀` and
gap `Δ > 0`, `d` a diagonal term and `T` bounded and self-adjoint with `‖T‖ ≤ τ`. Let `e` be the
inclusion of a finite box, and assume the following.

* The weight of `Ω` outside the box is at most `η²`, and `8 η (1 + 2 τ/Δ) ≤ ε ≤ 1`.
* `j` identifies the box with the configurations of a chain of `L + 1` sites with `q` levels that
  satisfy a condition `G_v` on every digit and `x_l = y_{l+1}` on every link; the labels `x` have at
  most `F` values. `code` is a map of all configurations of the chain to `X` that extends `e ∘ j⁻¹`,
  is invariant under the map `reset` of the digits, and takes values in the box only at
  configurations that `reset` maps to the range of `j`.
* The matrix of `H` on the box is that of `Σ_v u_v + Σ_l b_l`, with functions `u_v` of the digits
  and Hermitian terms `b_l` on the links, `‖b_l‖ ≤ J`, which, between configurations that satisfy
  the constraint of the link, change its label and keep the labels of the neighbouring links and the
  conditions `G`.

Then there is `Ψ ∈ ℓ²(X)` with `‖Ψ‖ = 1` and `‖Ψ - Ω‖ ≤ ε` that vanishes outside the box and is, on
the chain, a matrix product state of bond dimension
`F · areaLawBondDim (L + 1) q (2J/Δ + 1) (ε/4)`. -/
theorem exists_isOpenMPS_of_constraints (hT : IsSelfAdjoint T) {τ : ℝ} (hτ : ‖T‖ ≤ τ)
    {Ω : ℓ²(X, ℂ)} {E₀ Δ : ℝ} (hΔ : 0 < Δ) (hΩ : IsGappedGroundState d T Ω E₀ Δ) {η ε : ℝ}
    (hη : ‖cut (Set.range e)ᶜ Ω‖ ≤ η) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hηε : 8 * η * (1 + 2 * τ / Δ) ≤ ε) (hq : 1 ≤ q) {x y : Fin (L + 1) → Fin q → Y}
    {value : Fin F → Y} (hx : ∀ v p, x v p ∈ Set.range value) {G : Fin (L + 1) → Fin q → Prop}
    {j : I → Fin (L + 1) → Fin q} (hj : Function.Injective j)
    (hjC : ∀ c, c ∈ Set.range j ↔ (∀ v, G v (c v)) ∧ ∀ l, Matched x y l c)
    {code : (Fin (L + 1) → Fin q) → X} (hcode : ∀ i, code (j i) = e i)
    {reset : Fin (L + 1) → Fin q → Fin q} (hreset : ∀ c, code (fun v ↦ reset v (c v)) = code c)
    (hrange : ∀ c, code c ∈ Set.range e → (fun v ↦ reset v (c v)) ∈ Set.range j)
    {u : Fin (L + 1) → Fin q → ℝ}
    {b : Fin L → Matrix (Fin (L + 1) → Fin q) (Fin (L + 1) → Fin q) ℂ}
    (hbS : ∀ l, IsSupportedOn (X := fun _ ↦ Fin q) (b l) {l.castSucc, l.succ})
    (hbH : ∀ l, (b l).IsHermitian) {J : ℝ} (hJ : 0 < J) (hbJ : ∀ l, ‖b l‖ ≤ J)
    (hb : ∀ l c c', Matched x y l c → Matched x y l c' → b l c c' ≠ 0 →
      y l.castSucc (c l.castSucc) = y l.castSucc (c' l.castSucc) ∧
        x l.succ (c l.succ) = x l.succ (c' l.succ) ∧
          x l.castSucc (c l.castSucc) ≠ x l.castSucc (c' l.castSucc))
    (hG : ∀ l c c', Matched x y l c → Matched x y l c' → b l c c' ≠ 0 →
      ((∀ v, G v (c v)) ↔ ∀ v, G v (c' v)))
    (hH : ∀ i i', boxMatrix e d T i i' = (diagonal (fun c : Fin (L + 1) → Fin q ↦
      ((∑ v, u v (c v) : ℝ) : ℂ)) + ∑ l, b l) (j i) (j i')) :
    ∃ Ψ : ℓ²(X, ℂ), ‖Ψ‖ = 1 ∧ ‖Ψ - Ω‖ ≤ ε ∧ (∀ z ∉ Set.range e, Ψ z = 0) ∧
      IsOpenMPS (L + 1) q (F * areaLawBondDim (L + 1) q (2 * J / Δ + 1) (ε / 4))
        (fun c ↦ Ψ (code c)) := by
  classical
  have hη0 : 0 ≤ η := (norm_nonneg _).trans hη
  have hτ0 : 0 ≤ τ := (norm_nonneg _).trans hτ
  have hτη : 0 ≤ η * (2 * τ / Δ) := mul_nonneg hη0 (by positivity)
  -- the ground state on the box
  obtain ⟨E, Φ, -, hΦ, hgap, hspan, hdist⟩ :=
    exists_isGapped_boxMatrix (e := e) hT hτ hΔ hΩ hη (by nlinarith) (by
      have h1 : 16 * (η * τ) ≤ Δ := by
        have h2 : 8 * (η * (2 * τ / Δ)) ≤ 1 := by nlinarith
        rwa [show 8 * (η * (2 * τ / Δ)) = 16 * (η * τ) / Δ by ring, div_le_one hΔ] at h2
      nlinarith [mul_nonneg hη0 hτ0])
  -- the ground state on the chain, without constraints
  set Ω' : EuclideanSpace ℂ (Fin (L + 1) → Fin q) :=
    WithLp.toLp 2 (Function.extend j (fun i ↦ Φ i) fun _ ↦ 0) with hΩ'def
  have hΩ' (i : I) : Ω' (j i) = Φ i := hj.extend_apply (fun i ↦ Φ i) (fun _ ↦ 0) i
  have hΩ'0 (c) (hc : c ∉ Set.range j) : Ω' c = 0 :=
    Function.extend_apply' (fun i ↦ Φ i) (fun _ ↦ 0) c hc
  have hsum (Θ : EuclideanSpace ℂ (Fin (L + 1) → Fin q)) :
      ∑ i, ‖Θ (j i)‖ ^ 2 ≤ ‖Θ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, ← Finset.sum_image (f := fun c ↦ ‖Θ c‖ ^ 2) (g := j)
      fun i _ i' _ h ↦ hj h]
    exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
  have hΩ'n : ‖Ω'‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 ?_
    rw [EuclideanSpace.norm_sq_eq, sum_norm_sq_eq_of_injective hj hΩ'0]
    simp only [hΩ']
    rw [← EuclideanSpace.norm_sq_eq, hΦ]
  obtain ⟨a, hgap', hspan'⟩ := exists_isGapped_of_constraints (G := G) u hbH hbS hb hG hj hjC hH
    (half_pos hΔ) hΦ hgap hspan hΩ' hΩ'0
  have hdiag : diagonal (fun c : Fin (L + 1) → Fin q ↦ ((∑ v, a v (c v) : ℝ) : ℂ)) =
      ∑ v, diagonal fun c : Fin (L + 1) → Fin q ↦ ((a v (c v) : ℝ) : ℂ) := by
    ext c c'
    rw [Matrix.sum_apply]
    by_cases hcc : c = c'
    · subst hcc
      simp
    · simp [diagonal_apply_ne _ hcc]
  rw [hdiag] at hgap' hspan'
  -- the matrix product state on the chain
  obtain ⟨Φ', -, hΦ'M, hΦ'd⟩ := exists_isOpenMPS_of_onsite_add_bond hq (J := J + Δ / 2)
    (by positivity) (half_pos hΔ)
    (fun v ↦ diagonal_mem_supportedOperators (X := fun _ : Fin (L + 1) ↦ Fin q) (D := {v})
      fun c c' h ↦ by rw [h v (Finset.mem_singleton_self _)])
    (fun v ↦ isHermitian_diagonal_of_self_adjoint _ (funext fun _ ↦ Complex.conj_ofReal _))
    (fun l ↦ isSupportedOn_constrainedTerm (hbS l)) (fun l ↦ isHermitian_constrainedTerm (hbH l))
    (fun l ↦ (norm_constrainedTerm_le (half_pos hΔ).le).trans (add_le_add_left (hbJ l) _)) hΩ'n
    hgap' hspan' (ε := ε / 4) (by positivity) (by linarith)
  rw [show (J + Δ / 2) / (Δ / 2) = 2 * J / Δ + 1 by field_simp] at hΦ'M
  -- the state on the box
  set Φ'' : EuclideanSpace ℂ I := WithLp.toLp 2 fun i ↦ Φ' (j i) with hΦ''
  have hΦ''d : ‖Φ'' - Φ‖ ≤ ε / 4 := by
    refine le_trans ?_ hΦ'd
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [EuclideanSpace.norm_sq_eq]
    refine le_trans (le_of_eq ?_) (hsum _)
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change ‖Φ' (j i) - Φ i‖ ^ 2 = ‖Φ' (j i) - Ω' (j i)‖ ^ 2
    rw [hΩ']
  set Ψ₁ : ℓ²(X, ℂ) := boxIncl e Φ'' with hΨ₁
  have hΨ₁d : ‖Ψ₁ - Ω‖ ≤ ε / 2 := by
    calc ‖boxIncl e Φ'' - Ω‖
        ≤ ‖boxIncl e Φ'' - boxIncl e Φ‖ + ‖boxIncl e Φ - Ω‖ := norm_sub_le_norm_sub_add_norm_sub ..
      _ ≤ ε / 4 + ε / 4 := by
        rw [← map_sub, LinearIsometry.norm_map, norm_sub_rev (boxIncl e Φ)]
        exact add_le_add hΦ''d (hdist.trans (by linarith))
      _ = ε / 2 := by ring
  have hΨ₁0 : Ψ₁ ≠ 0 := fun h ↦ by
    rw [h, zero_sub, norm_neg, hΩ.norm_eq_one] at hΨ₁d
    linarith
  have hval (z : X) : ((‖Ψ₁‖ : ℂ)⁻¹ • Ψ₁) z = (‖Ψ₁‖ : ℂ)⁻¹ * Ψ₁ z := rfl
  refine ⟨(‖Ψ₁‖ : ℂ)⁻¹ • Ψ₁, ?_, ?_, fun z hz ↦ ?_, ?_⟩
  · rw [norm_smul, norm_inv, Complex.norm_real, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hΨ₁0)]
  · exact (norm_inv_norm_smul_sub_le_two_mul hΩ.norm_eq_one hΨ₁0).trans (by linarith)
  · rw [hval, hΨ₁, boxIncl_apply_of_notMem e _ hz, mul_zero]
  · have h1 := (((isOpenMPS_constraints (y := y) hx G).mul hΦ'M).comp_site reset).smul
      (‖Ψ₁‖ : ℂ)⁻¹
    refine (iff_of_eq (congrArg _ (funext fun c ↦ ?_))).2 h1
    rw [hval]
    congr 1
    by_cases hc : (fun v ↦ reset v (c v)) ∈ Set.range j
    · rw [ite_eq_left ((hjC _).1 hc), one_mul]
      obtain ⟨i, hi⟩ := hc
      rw [← hreset c, ← hi, hcode, hΨ₁, boxIncl_apply_self]
    · rw [ite_eq_right (mt (hjC _).2 hc), zero_mul, hΨ₁,
        boxIncl_apply_of_notMem e _ fun h ↦ hc (hrange c h)]

end GroundStateMPS

end LGT
