/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import QICLean.ManyBody.Hamiltonian.Constraint.CrossingBudget
import QICLean.ManyBody.Hamiltonian.Constraint.FiniteSetTruncationGap

/-!
# Truncation of positive constraints whose number grows with the distance

Let `k_i` be positive contractions on finitely many sites, each localized near its anchor `a_i`,
with `k_i Ω = 0` and `∑_i k_i ≥ g (1 - |Ω⟩⟨Ω|)`. Proposition 4.5 of the area-law manuscript, in
QICLean `ManyBody.exists_finiteSetTruncation`, replaces them near a set `S₀` of sites by operators
on balls, and keeps a gap `g/2` and a ground state close to `Ω`. It assumes that all sites have the
same finite dimension and that every site anchors at most `μ` constraints.

Here the sites may have different dimensions, and a site at distance `d` from `S₀` may anchor up to
`μ (d + 1)²` constraints (`LGT.ProductTerms.exists_truncation`). This is the situation of
`LGT.ProductTerms.exists_positiveConstraints_onsite` for a Hamiltonian with large on-site terms that
is cut off at a height which grows with the logarithm of the distance from `S₀`: an on-site term of
norm `J m` has about `m` constraints. The radius of the balls near `S₀` is `⌈C₁ (log n)²⌉` as soon
as `μ |S₀| ≤ C₀ n²`, so that a `μ` that is a power of `log |S₀|` changes the constant only.

The proof is that of QICLean. The number of constraints at distance `d` is at most
`μ |S₀| K_b (d + 1)⁴` in place of `μ |S₀| K_b (d + 1)²`, and the tails `e^{-c √d}` control both.

The statements mention no gauge theory and belong in QICLean.

## Main definitions

* `LGT.ProductTerms.truncConstraint` — the expectation onto a ball whose radius grows with the
  distance from `S₀`; for sites of equal dimension it is `ManyBody.truncatedConstraint`
  (`LGT.ProductTerms.truncConstraint_eq`).

## Main results

* `LGT.ProductTerms.norm_sum_truncConstraint_sub_le` — the error of the truncation, without the
  number of sites.
* `LGT.ProductTerms.exists_truncation` — **the truncated constraints have a gapped ground state
  close to `Ω`**.
* `LGT.ProductTerms.truncConstraint_mem_supportedOperators` — the support of a truncated constraint.

## References

* OpenAI, *A two-dimensional area law from a global spectral gap*, September 24, 2026,
  Proposition 4.5, as formalized in QICLean. The manuscript was not consulted for this file; the
  number is that recorded in QICLean.
-/

open Matrix ManyBody
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

noncomputable section

namespace LGT

namespace ProductTerms

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
  [∀ v, DecidableEq (X v)] {κ : Type*} [Fintype κ]

/-- **The truncated constraint**: the expectation of `k` onto the ball of radius `max {r₀, ⌊d/2⌋}`
about the anchor `a`, `d` the distance of `a` from `S₀`, and `k` itself if `a` does not reach
`S₀`. -/
def truncConstraint (G : SimpleGraph V) (S₀ : Finset V) (r₀ : ℕ) (a : V)
    (k : Matrix (Config X) (Config X) ℂ) : Matrix (Config X) (Config X) ℂ :=
  if setEdist G S₀ a = ⊤ then k
  else regionExpectation (graphBall G a (truncationRadius r₀ (setEdist G S₀ a).toNat)) k

/-- For sites of equal dimension this is the definition of QICLean. -/
theorem truncConstraint_eq {q : ℕ} (G : SimpleGraph V) (S₀ : Finset V) (r₀ : ℕ) (a : V)
    (k : Matrix (V → Fin q) (V → Fin q) ℂ) :
    truncConstraint (X := fun _ ↦ Fin q) G S₀ r₀ a k = truncatedConstraint q G S₀ r₀ a k :=
  rfl

/-- A truncated constraint is a positive contraction. -/
theorem truncConstraint_mem_Icc (G : SimpleGraph V) (S₀ : Finset V) (r₀ : ℕ) (a : V)
    {k : Matrix (Config X) (Config X) ℂ} (hk₀ : 0 ≤ k) (hk₁ : k ≤ 1) :
    0 ≤ truncConstraint G S₀ r₀ a k ∧ truncConstraint G S₀ r₀ a k ≤ 1 := by
  unfold truncConstraint
  split_ifs
  · exact ⟨hk₀, hk₁⟩
  · exact ⟨nonneg_iff_posSemidef.2 (posSemidef_regionExpectation (nonneg_iff_posSemidef.1 hk₀)),
      (regionExpectation_mono hk₁).trans_eq regionExpectation_one⟩

open Classical in
/-- A truncated constraint acts on its designated support: a ball, or the component of the
anchor. -/
theorem truncConstraint_mem_supportedOperators (G : SimpleGraph V) (S₀ : Finset V) (r₀ : ℕ)
    (a : V) {k : Matrix (Config X) (Config X) ℂ}
    (hk : k ∈ supportedOperators X (Finset.univ.filter fun x ↦ G.Reachable a x)) :
    truncConstraint G S₀ r₀ a k ∈ supportedOperators X (designatedSupport G S₀ r₀ a) := by
  unfold truncConstraint designatedSupport
  split_ifs with h
  · unfold componentFinset
    convert hk
  · exact regionExpectation_mem_supportedOperators _ k

/-- **The number of labels at distance `d`** from `S₀`, if a site at this distance anchors at most
`μ (d + 1)²` of them. -/
theorem card_label_shell_le_of_growth (G : SimpleGraph V) (S₀ : Finset V) (a : κ → V) {Kb μ : ℝ}
    (hμ : 0 ≤ μ)
    (hBall : ∀ x (d : ℕ), ((graphBall G x d).card : ℝ) ≤ Kb * ((d : ℝ) + 1) ^ 2)
    (hMult : ∀ x, setEdist G S₀ x ≠ ⊤ → ((Finset.univ.filter fun i ↦ a i = x).card : ℝ) ≤
      μ * (((setEdist G S₀ x).toNat : ℝ) + 1) ^ 2) (d : ℕ) :
    ((Finset.univ.filter fun i ↦ setEdist G S₀ (a i) = d).card : ℝ) ≤
      μ * Kb * S₀.card * ((d : ℝ) + 1) ^ 4 := by
  classical
  set Y := Finset.univ.filter fun x ↦ setEdist G S₀ x = d with hY
  have h1 : (Y.card : ℝ) ≤ S₀.card * (Kb * ((d : ℝ) + 1) ^ 2) := by
    have h := card_label_shell_le G S₀ (id : V → V) (μ := 1) hBall (fun x ↦ by
      have : (Finset.univ.filter fun i : V ↦ id i = x) = {x} := by ext; simp
      rw [this]; simp) d
    rw [one_mul] at h
    exact h
  have h2 : (Finset.univ.filter fun i ↦ setEdist G S₀ (a i) = d) =
      Y.biUnion fun x ↦ Finset.univ.filter fun i ↦ a i = x := by
    ext i; simp [Y]
  rw [h2]
  calc _ ≤ ∑ x ∈ Y, ((Finset.univ.filter fun i ↦ a i = x).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _x ∈ Y, μ * ((d : ℝ) + 1) ^ 2 := Finset.sum_le_sum fun x hx ↦ by
        have h3 : setEdist G S₀ x = d := (Finset.mem_filter.1 hx).2
        have h4 := hMult x (by rw [h3]; exact ENat.natCast_ne_top d)
        rwa [h3, ENat.toNat_natCast] at h4
    _ = Y.card * (μ * ((d : ℝ) + 1) ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ S₀.card * (Kb * ((d : ℝ) + 1) ^ 2) * (μ * ((d : ℝ) + 1) ^ 2) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = _ := by ring

/-- The constant of the series over the distance with the weights `(d + 1)⁴`. -/
def shellConstant (c : ℝ) : ℝ :=
  4 * Real.stretchedPolynomialBound (c / 2) (1 / 2) 2 * Real.shellSeriesConstant (c / 2) (1 / 2)

theorem shellConstant_nonneg (c : ℝ) : 0 ≤ shellConstant c :=
  mul_nonneg (mul_nonneg (by norm_num) (Real.stretchedPolynomialBound_nonneg _ _ _))
    (Real.shellSeriesConstant_nonneg _ _)

/-- The tails control the weights `(d + 1)⁴`. -/
theorem sum_shell_pow_four_le {c : ℝ} (hc : 0 < c) (r₀ N : ℕ) :
    ∑ d ∈ Finset.range N, ((d : ℝ) + 1) ^ 4 *
        Real.exp (-(c * ((max r₀ (d / 2) : ℕ) : ℝ) ^ (1 / 2 : ℝ))) ≤
      shellConstant c * Real.exp (-(c / 2 / 2 * (r₀ : ℝ) ^ (1 / 2 : ℝ))) := by
  set M := Real.stretchedPolynomialBound (c / 2) (1 / 2) 2
  have hM : 0 ≤ M := Real.stretchedPolynomialBound_nonneg _ _ _
  have h1 : ∀ d : ℕ, ((d : ℝ) + 1) ^ 4 *
      Real.exp (-(c * ((max r₀ (d / 2) : ℕ) : ℝ) ^ (1 / 2 : ℝ))) ≤
      4 * M * (((d : ℝ) + 1) ^ 2 *
        Real.exp (-(c / 2 * ((max r₀ (d / 2) : ℕ) : ℝ) ^ (1 / 2 : ℝ)))) := fun d ↦ by
    set m : ℕ := max r₀ (d / 2) with hm
    have h2 : ((d : ℝ) + 1) ≤ 2 * ((m : ℝ) + 1) := by
      have : d + 1 ≤ 2 * (m + 1) := by have := le_max_right r₀ (d / 2); omega
      exact_mod_cast this
    have h3 := Real.one_add_pow_mul_exp_neg_rpow_le (half_pos hc) (by norm_num : (0 : ℝ) < 1 / 2) 2
      (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
    set E := Real.exp (-(c / 2 * (m : ℝ) ^ (1 / 2 : ℝ))) with hE
    have hE0 : 0 ≤ E := (Real.exp_pos _).le
    have h4 : Real.exp (-(c * (m : ℝ) ^ (1 / 2 : ℝ))) = E * E := by
      rw [hE, ← Real.exp_add]; congr 1; ring
    have h5 : ((d : ℝ) + 1) ^ 2 * E ≤ 4 * M := by
      calc _ ≤ (2 * ((m : ℝ) + 1)) ^ 2 * E := by gcongr
        _ = 4 * (((m : ℝ) + 1) ^ 2 * E) := by ring
        _ ≤ _ := by gcongr
    rw [h4]
    calc _ = ((d : ℝ) + 1) ^ 2 * E * (((d : ℝ) + 1) ^ 2 * E) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h5 (by positivity)
  refine (Finset.sum_le_sum fun d _ ↦ h1 d).trans ?_
  rw [← Finset.mul_sum, shellConstant, mul_assoc (4 * M)]
  exact mul_le_mul_of_nonneg_left (Real.sum_shell_le (half_pos hc) (by norm_num) r₀ N)
    (by positivity)

/-- **The error of the truncation, without the number of sites.** The constraints `k_i` are
localized at their anchors with tails `C e^{-c √l}`, and a site at distance `d` from `S₀` anchors at
most `μ (d + 1)²` of them. -/
theorem norm_sum_truncConstraint_sub_le (G : SimpleGraph V) (S₀ : Finset V) (a : κ → V)
    (k : κ → Matrix (Config X) (Config X) ℂ) {C c Kb μ : ℝ} (hC : 0 ≤ C) (hc : 0 < c)
    (hKb : 0 ≤ Kb) (hμ : 0 ≤ μ)
    (htail : ∀ i (l : ℕ), ‖k i - regionExpectation (graphBall G (a i) l) (k i)‖ ≤
      C * Real.exp (-(c * (l : ℝ) ^ (1 / 2 : ℝ))))
    (hBall : ∀ x (d : ℕ), ((graphBall G x d).card : ℝ) ≤ Kb * ((d : ℝ) + 1) ^ 2)
    (hMult : ∀ x, setEdist G S₀ x ≠ ⊤ → ((Finset.univ.filter fun i ↦ a i = x).card : ℝ) ≤
      μ * (((setEdist G S₀ x).toNat : ℝ) + 1) ^ 2) (r₀ : ℕ) :
    ‖∑ i, truncConstraint G S₀ r₀ (a i) (k i) - ∑ i, k i‖ ≤
      C * Kb * shellConstant c * (μ * S₀.card) *
        Real.exp (-(c / 2 / 2 * (r₀ : ℝ) ^ (1 / 2 : ℝ))) := by
  classical
  set D : κ → ℕ := fun i ↦ (setEdist G S₀ (a i)).toNat
  set F := Finset.univ.filter fun i ↦ setEdist G S₀ (a i) ≠ ⊤
  set f : ℕ → ℝ := fun d ↦ C * Real.exp (-(c * ((max r₀ (d / 2) : ℕ) : ℝ) ^ (1 / 2 : ℝ)))
  have hterm : ∀ i, ‖truncConstraint G S₀ r₀ (a i) (k i) - k i‖ ≤
      if setEdist G S₀ (a i) ≠ ⊤ then f (D i) else 0 := fun i ↦ by
    by_cases hi : setEdist G S₀ (a i) = ⊤
    · simp [truncConstraint, hi]
    · simp only [truncConstraint, hi, ite_false, ne_eq, not_false_eq_true, ite_true]
      rw [norm_sub_rev]
      exact htail i _
  calc ‖∑ i, truncConstraint G S₀ r₀ (a i) (k i) - ∑ i, k i‖
      ≤ ∑ i, ‖truncConstraint G S₀ r₀ (a i) (k i) - k i‖ := by
        rw [← Finset.sum_sub_distrib]
        exact norm_sum_le _ _
    _ ≤ ∑ i ∈ F, f (D i) := by
        rw [Finset.sum_filter]
        exact Finset.sum_le_sum fun i _ ↦ hterm i
    _ = ∑ d ∈ F.image D, ((F.filter fun i ↦ D i = d).card : ℝ) * f d := by
        rw [Finset.sum_comp]; simp [nsmul_eq_mul]
    _ ≤ ∑ d ∈ Finset.range ((F.image D).sup id + 1),
          μ * Kb * S₀.card * ((d : ℝ) + 1) ^ 4 * f d := by
        refine (Finset.sum_le_sum fun d _ ↦ ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg
          (fun d hd ↦ Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := id) hd)))
          fun d _ _ ↦ by positivity)
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        refine le_trans ?_ (card_label_shell_le_of_growth G S₀ a hμ hBall hMult d)
        exact_mod_cast Finset.card_le_card fun i hi ↦ by
          simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          rw [← hi.2]
          exact (ENat.natCast_toNat hi.1).symm
    _ = C * μ * Kb * S₀.card * ∑ d ∈ Finset.range ((F.image D).sup id + 1),
          ((d : ℝ) + 1) ^ 4 * Real.exp (-(c * ((max r₀ (d / 2) : ℕ) : ℝ) ^ (1 / 2 : ℝ))) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun d _ ↦ by simp only [f]; ring
    _ ≤ C * μ * Kb * S₀.card *
          (shellConstant c * Real.exp (-(c / 2 / 2 * (r₀ : ℝ) ^ (1 / 2 : ℝ)))) := by
        gcongr
        exact sum_shell_pow_four_le hc r₀ _
    _ = _ := by ring

/-- **Truncation of constraints whose number grows with the distance.** Let `k_i` be positive
contractions with `k_i Ω = 0` and `∑_i k_i ≥ g (1 - |Ω⟩⟨Ω|)`, localized at their anchors with tails
`C e^{-c √l}`, on a graph whose balls of radius `d` have at most `K_b (d + 1)²` sites. There is
`C₁ > 0`, **a function of `C`, `c`, `g`, `K_b` and `C₀` only**, with the following property. Let
`S₀` be a set of sites such that a site at distance `d` from `S₀` anchors at most `μ (d + 1)²`
constraints, let `n ≥ 2` and `μ |S₀| ≤ C₀ n²`. Truncate the constraints with the radius
`r₀ = ⌈C₁ (log n)²⌉` and put `ε = min {n^{-1000}, g/4}`. Then the truncated constraints are positive
contractions, their sum differs by at most `ε`, and it has a ground state `Ω₀` of energy at most `ε`
with gap `g/2` and `‖Ω₀ - e^{iθ} Ω‖ ≤ 2 √(ε/g)`. The spaces of the sites are arbitrary. -/
theorem exists_truncation {C c g Kb C₀ : ℝ} (hC : 0 ≤ C) (hc : 0 < c) (hg : 0 < g) (hKb : 0 ≤ Kb)
    (hC₀ : 0 ≤ C₀) :
    ∃ C₁ : ℝ, 0 < C₁ ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
        [∀ v, DecidableEq (X v)] {κ : Type*} [Fintype κ] (G : SimpleGraph V) (a : κ → V)
        (k : κ → Matrix (Config X) (Config X) ℂ) (Ω : EuclideanSpace ℂ (Config X)), ‖Ω‖ = 1 →
        (∀ i, 0 ≤ k i ∧ k i ≤ 1 ∧ k i *ᵥ WithLp.ofLp Ω = 0) →
        ((g : ℂ) • (1 - vecMulVec (WithLp.ofLp Ω) (star (WithLp.ofLp Ω))) ≤ ∑ i, k i) →
        (∀ i (l : ℕ), ‖k i - regionExpectation (graphBall G (a i) l) (k i)‖ ≤
          C * Real.exp (-(c * (l : ℝ) ^ (1 / 2 : ℝ)))) →
        (∀ x (d : ℕ), ((graphBall G x d).card : ℝ) ≤ Kb * ((d : ℝ) + 1) ^ 2) →
        ∀ (S₀ : Finset V) (μ : ℝ), 0 ≤ μ →
        (∀ x, setEdist G S₀ x ≠ ⊤ → ((Finset.univ.filter fun i ↦ a i = x).card : ℝ) ≤
          μ * (((setEdist G S₀ x).toNat : ℝ) + 1) ^ 2) →
        ∀ n : ℝ, 2 ≤ n → μ * S₀.card ≤ C₀ * n ^ 2 →
        let r₀ := ⌈C₁ * Real.log n ^ 2⌉₊
        let ε := min (n ^ (-1000 : ℝ)) (g / 4)
        let Ht := ∑ i, truncConstraint G S₀ r₀ (a i) (k i)
        (∀ i, 0 ≤ truncConstraint G S₀ r₀ (a i) (k i) ∧
          truncConstraint G S₀ r₀ (a i) (k i) ≤ 1) ∧
        ‖Ht - ∑ i, k i‖ ≤ ε ∧
        ∃ (e : ℝ) (Ω₀ : EuclideanSpace ℂ (Config X)), ‖Ω₀‖ = 1 ∧
          Ht *ᵥ WithLp.ofLp Ω₀ = (e : ℂ) • WithLp.ofLp Ω₀ ∧ 0 ≤ e ∧ e ≤ ε ∧
          (Ht - (e : ℂ) • 1 - ((g / 2 : ℝ) : ℂ) •
            (1 - vecMulVec (WithLp.ofLp Ω₀) (star (WithLp.ofLp Ω₀)))).PosSemidef ∧
          (∃ θ : ℝ, ‖Ω₀ - Complex.exp (θ * Complex.I) • Ω‖ ≤ 2 * Real.sqrt (ε / g)) ∧
          traceDistance (vecMulVec (WithLp.ofLp Ω₀) (star (WithLp.ofLp Ω₀)))
              (vecMulVec (WithLp.ofLp Ω) (star (WithLp.ofLp Ω))) ≤ Real.sqrt (2 * ε / g) := by
  have hB : 0 ≤ C * Kb * shellConstant c := mul_nonneg (by positivity) (shellConstant_nonneg c)
  refine ⟨Real.truncationRadiusConstant (C * Kb * shellConstant c) C₀ (c / 2) g,
    Real.truncationRadiusConstant_pos hB hC₀ (half_pos hc) hg, ?_⟩
  intro V _ _ X _ _ κ _ G a k Ω hΩ hk hgap htail hBall S₀ μ hμ hMult n hn hS₀ r₀ ε Ht
  have hIcc := fun i ↦ truncConstraint_mem_Icc G S₀ r₀ (a i) (hk i).1 (hk i).2.1
  have herr : ‖Ht - ∑ i, k i‖ ≤ ε :=
    (norm_sum_truncConstraint_sub_le G S₀ a k hC hc hKb hμ htail hBall hMult r₀).trans
      (Real.mul_exp_neg_truncationRadiusConstant_le hB hC₀ (half_pos hc) hg hn hS₀)
  refine ⟨hIcc, herr, ?_⟩
  have h1 : (∑ i, k i) *ᵥ WithLp.ofLp Ω = 0 := by
    rw [Matrix.sum_mulVec]
    exact Finset.sum_eq_zero fun i _ ↦ (hk i).2.2
  exact exists_posSemidef_gap_of_norm_sub_le hΩ hg (min_le_right _ _) (Matrix.le_iff.1 hgap) h1
    (nonneg_iff_posSemidef.1 (Finset.sum_nonneg fun i _ ↦ (hIcc i).1)) herr

end ProductTerms

end LGT
