/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.InvariantConstraints
import LGTLean.Net.LiebRobinson
import LGTLean.Net.MatrixNet
import QICLean.ManyBody.Hamiltonian.Constraint.PositiveConstraints

/-!
# Positive constraints in the presence of large on-site terms

Let `H = ∑_x K_x + ∑_j h_j` be a Hamiltonian on finitely many sites of a graph, with on-site terms
`K_x` of any size and terms `h_j` of norm at most `J`, and let `Ω` be its ground state, with a gap
`Δ`. Proposition 4.3 of the area-law manuscript, in QICLean
`ManyBody.exists_positiveQuasilocalConstraints`, replaces `H` by a sum of positive contractions
`k_i` with `k_i Ω = 0` and `∑_i k_i ≥ (Δ / c) (1 - |Ω⟩⟨Ω|)`. There `c` is of the order of the
largest norm of a term, the on-site terms included, so that the gap `Δ / c` degenerates when these
grow, and so does the velocity in the tails of the `k_i`.

Here `c`, and the constants of the tails, are those of the terms `h_j` alone
(`LGT.ProductTerms.exists_positiveConstraints_onsite`). There are two reasons.

* An on-site term `K_x` is replaced by `m_x = ⌈‖K_x‖ / J⌉ + 1` copies of `K_x / m_x`. Each is a term
  of norm at most `J`, and each has its own constraint. The price is their number `m_x` at the site.
* The evolution of a local operator does not see the on-site terms: the Lieb–Robinson bound
  `ManyBody.norm_lie_flow_onSite_le`.

The spaces of the sites may differ. So the statement applies to a Hamiltonian that is cut off at a
height that grows with the distance from a region, see
`LGTLean/Examples/CompactQEDLocalCutoff.lean`.

The statements mention no gauge theory and belong in QICLean.

## Main results

* `LGT.ProductTerms.norm_heisenberg_sub_regionExpectation_le_onsite` — an evolved local operator is
  localized in a ball, with constants that do not depend on the on-site terms.
* `LGT.ProductTerms.copies_le` — the number of constraints at a site, for a cutoff that grows with
  the logarithm of the distance.
* `LGT.ProductTerms.exists_positiveConstraints_onsite` — **the positive constraints**.
* `LGT.ProductTerms.exists_positiveConstraints_onsite_of_commute` — the constraints from a gap on
  the range of a projection that commutes with all terms, such as that onto the gauge-invariant
  states.

## References

* OpenAI, *A two-dimensional area law from a global spectral gap*, September 24, 2026,
  Proposition 4.3, as formalized in QICLean. The manuscript was not consulted for this file; the
  number is that recorded in QICLean.
-/

open Matrix ManyBody SpectralFilter LGT.PeriodicAverage
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Nat

noncomputable section

namespace LGT

namespace ProductTerms

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
  [∀ v, DecidableEq (X v)] {κ : Type*} [Fintype κ] {T : κ → Finset V}

variable (G : SimpleGraph V) (R : ℕ) (a : V)

/-- The weight `e^{R - d(a, x)}`, zero for the sites that `a` does not reach. -/
def distWeight (x : V) : ℝ :=
  if G.edist a x = ⊤ then 0 else Real.exp (R - ((G.edist a x).toNat : ℝ))

omit [Fintype V] [DecidableEq V] in
theorem distWeight_nonneg (x : V) : 0 ≤ distWeight G R a x := by
  unfold distWeight
  split_ifs <;> positivity

variable {G R a}

omit [Fintype V] [DecidableEq V] in
theorem one_le_distWeight {x : V} (hx : G.edist a x ≤ R) : 1 ≤ distWeight G R a x := by
  have h1 : G.edist a x ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top R) hx
  simp only [distWeight, h1, ite_false]
  refine Real.one_le_exp ?_
  have h2 := hx
  rw [← ENat.natCast_toNat h1] at h2
  have h3 : ((G.edist a x).toNat : ℝ) ≤ R := by exact_mod_cast h2
  linarith

omit [Fintype V] [DecidableEq V] in
theorem distWeight_le {x y : V} (h1 : G.edist y x ≤ R) :
    distWeight G R a y ≤ Real.exp R * distWeight G R a x := by
  have h2 : G.edist a x ≤ G.edist a y + G.edist y x := G.edist_triangle
  have hyx : G.edist y x ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top R) h1
  by_cases hty : G.edist a y = ⊤
  · simp only [distWeight, hty, ite_true]
    exact mul_nonneg (Real.exp_pos _).le (distWeight_nonneg G R a x)
  · have htx : G.edist a x ≠ ⊤ :=
      ne_top_of_le_ne_top (WithTop.add_ne_top.2 ⟨hty, hyx⟩) h2
    simp only [distWeight, hty, htx, ite_false]
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h3 : (G.edist a x).toNat ≤ (G.edist a y).toNat + R := by
      have h4 := h2.trans (add_le_add_right h1 _)
      rw [← ENat.natCast_toNat htx, ← ENat.natCast_toNat hty] at h4
      exact_mod_cast h4
    have h5 : ((G.edist a x).toNat : ℝ) ≤ (G.edist a y).toNat + R := by exact_mod_cast h3
    linarith

/-- The weight changes at a rate that is bounded by the norms of the terms at a site. -/
theorem sum_norm_mul_distWeight_le (Φ : Interaction X T)
    (hDiam : ∀ k, ∀ x ∈ T k, ∀ z ∈ T k, G.edist x z ≤ R) {vR : ℕ}
    (hCard : ∀ k, (T k).card ≤ vR) {b₀ : ℝ}
    (hBudget : ∀ x, ∑ j ∈ Finset.univ.filter (fun j ↦ x ∈ T j), ‖Φ.term j‖ ≤ b₀) (x : V) :
    ∑ Y ∈ (Finset.univ : Finset V).powerset with x ∈ Y,
        ‖∑ k with T k = Y, Φ.term k‖ * ∑ y ∈ Y, distWeight G R a y ≤
      (vR * b₀ * Real.exp R) * distWeight G R a x := by
  classical
  set ω := distWeight G R a
  have hω0 : ∀ x, 0 ≤ ω x := distWeight_nonneg G R a
  have h1 : ∀ Y, x ∈ Y → ‖∑ k with T k = Y, Φ.term k‖ * ∑ y ∈ Y, ω y ≤
      ∑ k with T k = Y, ‖Φ.term k‖ * (vR * (Real.exp R * ω x)) := fun Y hx ↦ by
    refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _)
      (Finset.sum_nonneg fun y _ ↦ hω0 y)).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    obtain rfl := (Finset.mem_filter.1 hk).2
    refine (Finset.sum_le_card_nsmul _ _ _ fun y hy ↦ distWeight_le (hDiam k y hy x hx)).trans ?_
    rw [nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right (by exact_mod_cast hCard k)
      (mul_nonneg (Real.exp_pos _).le (hω0 x))
  calc _ ≤ ∑ Y ∈ (Finset.univ : Finset V).powerset with x ∈ Y,
        ∑ k with T k = Y, ‖Φ.term k‖ * (vR * (Real.exp R * ω x)) :=
        Finset.sum_le_sum fun Y hY ↦ h1 Y (Finset.mem_filter.1 hY).2
    _ = ∑ k with x ∈ T k, ‖Φ.term k‖ * (vR * (Real.exp R * ω x)) := by
        rw [Finset.powerset_univ, Finset.sum_filter, Finset.sum_filter,
          ← Finset.sum_fiberwise Finset.univ T]
        refine Finset.sum_congr rfl fun Y _ ↦ ?_
        split_ifs with h
        · exact Finset.sum_congr rfl fun k hk ↦ by rw [ite_eq_left ((Finset.mem_filter.1 hk).2 ▸ h)]
        · refine (Finset.sum_eq_zero fun k hk ↦ ?_).symm
          rw [Finset.mem_filter] at hk
          rw [hk.2, ite_eq_right h]
    _ ≤ b₀ * (vR * (Real.exp R * ω x)) := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (hBudget x)
          (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Real.exp_pos _).le (hω0 x)))
    _ = _ := by ring

/-- **An evolved local operator is localized in a ball, with constants that do not depend on the
on-site terms.** Let `H = ∑_x K_x + ∑_j h_j`, where `h_j` acts on a set of at most `v` sites of
diameter at most `R`, and the norms of the `h_j` at a site add up to at most `b₀`. Let `A` act on
sites within distance `R` of `a`. Then `e^{itH} A e^{-itH}` differs from its expectation onto the
ball of radius `l` about `a` by at most
`‖A‖ min {2, C e^{(2 v b₀ e^{2R} + 1) |t| - l/2}}`, with `C` a function of `R` and of the growth of
the graph. The `K_x` are arbitrary Hermitian operators at the sites. -/
theorem norm_heisenberg_sub_regionExpectation_le_onsite (Φ : Interaction X T)
    (hHerm : ∀ k, (Φ.term k).IsHermitian)
    (hDiam : ∀ k, ∀ x ∈ T k, ∀ z ∈ T k, G.edist x z ≤ R) {vR : ℕ}
    (hCard : ∀ k, (T k).card ≤ vR) {b₀ : ℝ}
    (hBudget : ∀ x, ∑ j ∈ Finset.univ.filter (fun j ↦ x ∈ T j), ‖Φ.term j‖ ≤ b₀) {Kg : ℝ} {kg : ℕ}
    (hGrowth : ∀ x (d : ℕ),
      ((Finset.univ.filter fun y ↦ G.edist x y = d).card : ℝ) ≤ Kg * ((d : ℝ) + 1) ^ kg)
    {K : V → Matrix (Config X) (Config X) ℂ} (hK : ∀ x, K x ∈ supportedOperators X {x})
    (hKs : ∀ x, (K x).IsHermitian) {S : Finset V} (hS : ∀ x ∈ S, G.edist a x ≤ R)
    {A : Matrix (Config X) (Config X) ℂ} (hA : A ∈ supportedOperators X S) (l : ℕ) (t : ℝ) :
    ‖hermitianUnitaryPath (∑ x, K x + ∑ k, Φ.term k) t * A *
          hermitianUnitaryPath (∑ x, K x + ∑ k, Φ.term k) (-t) -
        regionExpectation (graphBall G a l) (hermitianUnitaryPath (∑ x, K x + ∑ k, Φ.term k) t * A *
          hermitianUnitaryPath (∑ x, K x + ∑ k, Φ.term k) (-t))‖ ≤
      ‖A‖ * min 2 (localizationPrefactor R Kg kg *
        Real.exp (localizationVelocity R vR b₀ * |t| - 1 / 2 * l)) := by
  classical
  set H := ∑ x, K x + ∑ k, Φ.term k with hH
  set τA := hermitianUnitaryPath H t * A * hermitianUnitaryPath H (-t) with hτA
  have hHh : H.IsHermitian := by
    rw [hH, IsHermitian, conjTranspose_add, conjTranspose_sum, conjTranspose_sum]
    exact congrArg₂ _ (Finset.sum_congr rfl fun x _ ↦ hKs x)
      (Finset.sum_congr rfl fun k _ ↦ hHerm k)
  have hτ : ‖τA‖ = ‖A‖ := norm_hermitianUnitaryPath_conj hHh hHh A t
  -- the terms as a potential
  set Ψ : Finset V → Matrix (Config X) (Config X) ℂ := fun Y ↦ ∑ k with T k = Y, Φ.term k with hΨ
  have hloc : Potential.IsLocal (matrixNet X) Ψ := fun Y ↦ sum_mem fun k hk ↦ by
    rw [mem_matrixNet_region, ← (Finset.mem_filter.1 hk).2]
    exact Φ.mem k
  have hstar : star Ψ = Ψ := funext fun Y ↦ by
    rw [Pi.star_apply, star_eq_conjTranspose, hΨ]
    simp only [conjTranspose_sum]
    exact Finset.sum_congr rfl fun k _ ↦ hHerm k
  have htot : ∑ x ∈ Finset.univ, K x + Potential.totalOn Finset.univ Ψ = H := by
    rw [hH, Potential.totalOn, Finset.powerset_univ]
    congr 1
    exact Finset.sum_fiberwise Finset.univ T Φ.term
  -- the weight
  set ω : V → ℝ := distWeight G R a with hω
  have hω0 : ∀ x, 0 ≤ ω x := distWeight_nonneg G R a
  have hb₀ : 0 ≤ b₀ := (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _).trans (hBudget a)
  have hωJ : ∀ x, ∑ Y ∈ (Finset.univ : Finset V).powerset with x ∈ Y, ‖Ψ Y‖ * ∑ y ∈ Y, ω y ≤
      (vR * b₀ * Real.exp R) * ω x := sum_norm_mul_distWeight_le Φ hDiam hCard hBudget
  have hωS : ∀ x ∈ S, 1 ≤ ω x := fun x hx ↦ one_le_distWeight (hS x hx)
  -- the commutators with the unitaries at the sites
  set v := localizationVelocity R vR b₀ with hv
  have hve : 2 * (vR * b₀ * Real.exp R) ≤ v := by
    have h1 := le_abs_self (2 * vR * b₀ * Real.exp (2 * R))
    have h2 : Real.exp R ≤ Real.exp (2 * R) :=
      Real.exp_le_exp.2 (by linarith [(Nat.cast_nonneg R : (0 : ℝ) ≤ R)])
    have h3 : 2 * (vR * b₀ * Real.exp R) ≤ 2 * vR * b₀ * Real.exp (2 * R) := by
      rw [show 2 * (vR * b₀ * Real.exp R) = 2 * vR * b₀ * Real.exp R by ring]
      gcongr
    simp only [hv, localizationVelocity]
    linarith
  set ε : V → ℝ := fun y ↦ 2 * ‖A‖ * (Real.exp (v * |t|) * ω y) with hε
  have hcomm : ∀ y ∉ graphBall G a l, ∀ U ∈ supportedOperators X ({y} : Finset V),
      U ∈ unitary (Matrix (Config X) (Config X) ℂ) → ‖τA * U - U * τA‖ ≤ ε y := by
    intro y _ U hU hUu
    have hUn : ‖U‖ ≤ 1 := CStarRing.norm_le_one_of_mem_unitary hUu
    have h1 := norm_lie_flow_onSite_le (𝔄 := matrixNet X) hloc hstar (Λ := Finset.univ) hω0 hωJ
      hωS (mem_matrixNet_region.2 hA) (K := K) (fun x ↦ mem_matrixNet_region.2 (hK x))
      (fun x ↦ (hKs x).isSelfAdjoint) (mem_matrixNet_region.2 hU) t
    rw [htot, Finset.sum_singleton] at h1
    have h2 : flow H t A = τA := rfl
    rw [h2, Ring.lie_def, norm_sub_rev] at h1
    refine h1.trans ?_
    have h3 : Real.exp (2 * (vR * b₀ * Real.exp R) * |t|) ≤ Real.exp (v * |t|) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hve (abs_nonneg t))
    have h4 := hω0 y
    calc _ ≤ 2 * 1 * ‖A‖ * (Real.exp (v * |t|) * ω y) := by gcongr
      _ = _ := by rw [hε]; ring
  have hLoc := norm_sub_regionExpectation_le (graphBall G a l) τA ε hcomm
  -- the sum over the distance
  have hsum : ∑ y ∈ (graphBall G a l)ᶜ, ε y = 2 * Real.exp R * ‖A‖ * Real.exp (v * |t|) *
      ∑ y ∈ (graphBall G a l)ᶜ.filter fun y ↦ G.edist a y ≠ ⊤,
        Real.exp (-((G.edist a y).toNat : ℝ)) := by
    rw [Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hy : G.edist a y = ⊤
    · simp [hε, hω, distWeight, hy]
    · simp only [hε, hω, distWeight, hy, ite_false, ne_eq, not_false_eq_true, ite_true]
      rw [sub_eq_add_neg, Real.exp_add]
      ring
  have hshell := sum_exp_neg_edist_compl_graphBall_le G a Kg kg (hGrowth a) l
  have hpos : 0 < 1 - Real.exp (-(1 / 2) : ℝ) := by
    have := Real.exp_lt_one_iff.mpr (by norm_num : (-(1 / 2) : ℝ) < 0); linarith
  have hexp : ‖τA - regionExpectation (graphBall G a l) τA‖ ≤
      ‖A‖ * (localizationPrefactor R Kg kg * Real.exp (v * |t| - 1 / 2 * l)) := by
    refine hLoc.trans ?_
    rw [hsum]
    refine (mul_le_mul_of_nonneg_left hshell (by positivity)).trans ?_
    have h1 : Kg * (2 ^ kg * kg ! * Real.exp (1 / 2) / (1 - Real.exp (-(1 / 2)))) *
        Real.exp (-(l : ℝ) / 2) ≤ |Kg| * (2 ^ kg * kg ! * Real.exp (1 / 2) /
          (1 - Real.exp (-(1 / 2)))) * Real.exp (-(l : ℝ) / 2) := by
      gcongr
      exact le_abs_self Kg
    refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq ?_
    rw [show v * |t| - 1 / 2 * (l : ℝ) = v * |t| + (-(l : ℝ) / 2) by ring, Real.exp_add,
      localizationPrefactor]
    ring
  have htwo : ‖τA - regionExpectation (graphBall G a l) τA‖ ≤ ‖A‖ * 2 := by
    refine (norm_sub_le _ _).trans ?_
    have := norm_regionExpectation_le (D := graphBall G a l) τA
    linarith
  exact (le_min htwo hexp).trans_eq (mul_min_of_nonneg _ _ (norm_nonneg A)).symm

/-- The number of copies of an on-site term. -/
def copies (K : V → Matrix (Config X) (Config X) ℂ) (J : ℝ) (x : V) : ℕ := ⌈‖K x‖ / J⌉₊ + 1

/-- **The number of copies for a cutoff that grows with the logarithm of the distance.** If the norm
of `K_x` is at most `v h²` for a height `h = ⌈log (n + D)⌉`, `D ≤ b n + d`, then the number of
copies is at most `(v (1 + b)² / J + 2) (1 + log n)² (d + 1)²`. Here `d` is the distance of `x` from
a region of size `n`, and `D` the distance from a point of the region. This is the hypothesis on the
number of constraints in `LGT.ProductTerms.exists_truncation`. -/
theorem copies_le {K : V → Matrix (Config X) (Config X) ℂ} {J v b d D : ℝ} {n : ℕ} (hJ : 0 < J)
    (hv : 0 ≤ v) (hb : 0 ≤ b) (hd : 0 ≤ d) (hD0 : 0 ≤ D) (hD : D ≤ b * n + d) (hn : 1 ≤ n) {x : V}
    (hK : ‖K x‖ ≤ v * (⌈Real.log (n + D)⌉₊ : ℝ) ^ 2) :
    (copies K J x : ℝ) ≤ (v * (1 + b) ^ 2 / J + 2) * (1 + Real.log n) ^ 2 * (d + 1) ^ 2 := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hL : 0 ≤ Real.log n := Real.log_nonneg hn1
  have hlog : Real.log (n + D) ≤ Real.log n + b + d := by
    have h1 : (n : ℝ) + D ≤ n * ((1 + b) * (1 + d)) := by
      nlinarith [mul_nonneg hb hd, mul_nonneg (mul_nonneg hb hd) (by linarith : (0 : ℝ) ≤ n)]
    refine (Real.log_le_log (by linarith) h1).trans ?_
    rw [Real.log_mul (by linarith) (by positivity), Real.log_mul (by positivity) (by positivity)]
    have h2 := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + b)
    have h3 := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + d)
    linarith
  have hh : (⌈Real.log (n + D)⌉₊ : ℝ) ≤ (1 + b) * (1 + Real.log n) * (d + 1) := by
    have h1 := Nat.ceil_lt_add_one (Real.log_nonneg (by linarith : (1 : ℝ) ≤ n + D))
    nlinarith [mul_nonneg hb hL, mul_nonneg hb hd, mul_nonneg hL hd,
      mul_nonneg (mul_nonneg hb hL) hd]
  set P := (1 + Real.log n) ^ 2 * (d + 1) ^ 2 with hP
  have hP1 : 1 ≤ P := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith))
    (one_le_pow₀ (by linarith))
  have h4 : ‖K x‖ / J ≤ v * (1 + b) ^ 2 / J * P := by
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hJ]
    refine hK.trans ?_
    calc _ ≤ v * ((1 + b) * (1 + Real.log n) * (d + 1)) ^ 2 := by gcongr
      _ = _ := by rw [hP]; ring
  have h5 := Nat.ceil_lt_add_one (div_nonneg (norm_nonneg (K x)) hJ.le)
  rw [copies]
  push_cast
  calc _ ≤ v * (1 + b) ^ 2 / J * P + 2 * P := by linarith
    _ = _ := by rw [hP]; ring

/-- **Positive constraints in the presence of large on-site terms, from a gap on a subspace.** Let
`H = ∑_x K_x + ∑_j h_j` be as in
`LGT.ProductTerms.norm_heisenberg_sub_regionExpectation_le_onsite`, with `‖h_j‖ ≤ J`, and let `Ω` be
a unit vector with `H Ω = E₀ Ω`. Let `P` be a projection that commutes with all `K_x` and `h_j`,
with `P Ω = Ω`, and let `H - E₀ ≥ Δ (1 - |Ω⟩⟨Ω|)` **on the range of `P`**. Then there are
`m_x = ⌈‖K_x‖ / J⌉ + 1` operators for every site `x` and one for every `j` with the following
properties.

* They are positive, at most one, and annihilate `Ω`.
* Their sum is at least `(H - E₀) / c`, with `c = positiveNormalization p (Δ/2) J`.
* For every operator `W` with `1 - P ≤ W`, their sum and `W` add up to at least
  `min (Δ / c) 1 · (1 - |Ω⟩⟨Ω|)` on all states.
* They are localized near `x`, and near the anchor `a_j`, up to `C₃ e^{-c₃ l^α}` at the radius `l`.

**The constants `c`, `C₃` and `c₃` do not depend on the `K_x`**, which enter through the number
`m_x` of operators at a site only. -/
theorem exists_positiveConstraints_onsite_of_commute {p : ℕ} (hp : 1 ≤ p) {J Δ : ℝ} (hJ : 0 < J)
    (hΔ : 0 < Δ)
    {G : SimpleGraph V} (Φ : Interaction X T) (hHerm : ∀ k, (Φ.term k).IsHermitian)
    (a : κ → V) (ha : ∀ k, a k ∈ T k) {R : ℕ}
    (hDiam : ∀ k, ∀ x ∈ T k, ∀ z ∈ T k, G.edist x z ≤ R) {vR : ℕ}
    (hCard : ∀ k, (T k).card ≤ vR) {b₀ : ℝ}
    (hBudget : ∀ x, ∑ j ∈ Finset.univ.filter (fun j ↦ x ∈ T j), ‖Φ.term j‖ ≤ b₀) {Kg : ℝ} {kg : ℕ}
    (hGrowth : ∀ x (d : ℕ),
      ((Finset.univ.filter fun y ↦ G.edist x y = d).card : ℝ) ≤ Kg * ((d : ℝ) + 1) ^ kg)
    (hΦJ : ∀ k, ‖Φ.term k‖ ≤ J)
    {K : V → Matrix (Config X) (Config X) ℂ} (hK : ∀ x, K x ∈ supportedOperators X {x})
    (hKs : ∀ x, (K x).IsHermitian) {E₀ : ℝ} {Ω : EuclideanSpace ℂ (Config X)} (hΩ : ‖Ω‖ = 1)
    (hHΩ : (∑ x, K x + ∑ k, Φ.term k) *ᵥ WithLp.ofLp Ω = (E₀ : ℂ) • WithLp.ofLp Ω)
    {P : Matrix (Config X) (Config X) ℂ} (hP : P.IsHermitian) (hP2 : P * P = P)
    (hPΩ : P *ᵥ WithLp.ofLp Ω = WithLp.ofLp Ω) (hKP : ∀ x, Commute (K x) P)
    (hΦP : ∀ k, Commute (Φ.term k) P)
    (hgap : (P * ((∑ x, K x + ∑ k, Φ.term k) - (E₀ : ℂ) • 1 -
      (Δ : ℂ) • (1 - vecMulVec (WithLp.ofLp Ω) (star (WithLp.ofLp Ω)))) * P).PosSemidef) :
    ∃ k : (Σ x, Fin (copies K J x)) ⊕ κ → Matrix (Config X) (Config X) ℂ,
      (∀ i, 0 ≤ k i ∧ k i ≤ 1 ∧ k i *ᵥ WithLp.ofLp Ω = 0) ∧
      (positiveNormalization p (Δ / 2) J)⁻¹ • ((∑ x, K x + ∑ k, Φ.term k) - (E₀ : ℂ) • 1) ≤
        ∑ i, k i ∧
      (∀ W, 1 - P ≤ W → ((min (Δ / positiveNormalization p (Δ / 2) J) 1 : ℝ) : ℂ) •
        (1 - vecMulVec (WithLp.ofLp Ω) (star (WithLp.ofLp Ω))) ≤ ∑ i, k i + W) ∧
      ∀ i (l : ℕ), ‖k i - regionExpectation
          (graphBall G (Sum.elim (fun y ↦ y.1) a i) l) (k i)‖ ≤
        positiveConstraintLocalityConst p Δ J (localizationPrefactor R Kg kg) (1 / 2) *
          Real.exp (-(positiveConstraintLocalityRate p Δ (localizationVelocity R vR b₀) (1 / 2) *
            (l : ℝ) ^ kernelExponent p)) := by
  classical
  set H := ∑ x, K x + ∑ k, Φ.term k with hH
  set m := copies K J with hm
  have hm0 : ∀ x, 0 < (m x : ℝ) := fun x ↦ by simp only [hm, copies]; positivity
  -- the terms, the on-site terms in copies
  set h : (Σ x, Fin (m x)) ⊕ κ → Matrix (Config X) (Config X) ℂ :=
    Sum.elim (fun y ↦ ((m y.1 : ℝ)⁻¹ : ℝ) • K y.1) Φ.term with hh
  have hhh : ∀ i, (h i).IsHermitian := by
    rintro (y | k)
    · exact (hKs y.1).smul (IsSelfAdjoint.all _)
    · exact hHerm k
  have hhJ : ∀ i, ‖h i‖ ≤ J := by
    rintro (y | k)
    · change ‖((m y.1 : ℝ)⁻¹ : ℝ) • K y.1‖ ≤ J
      rw [norm_smul, norm_inv, Real.norm_of_nonneg (hm0 _).le, inv_mul_le_iff₀ (hm0 _),
        ← div_le_iff₀ hJ]
      refine (Nat.le_ceil _).trans ?_
      simp only [hm, copies]
      push_cast
      linarith
    · exact hΦJ k
  have hsum : ∑ i, h i = H := by
    rw [Fintype.sum_sum_type, hH]
    congr 1
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [hh, Sum.elim_inl, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ (hm0 x).ne', one_smul]
  have hHh : H.IsHermitian := by
    rw [← hsum, IsHermitian, conjTranspose_sum]
    exact Finset.sum_congr rfl fun i _ ↦ hhh i
  have hhP : ∀ i, Commute (h i) P := by
    rintro (y | k)
    · exact (hKP y.1).smul_left _
    · exact hΦP k
  obtain ⟨hk, hle⟩ := positive_replacement_of_commute hp hΔ hΩ hHΩ hP hP2 hPΩ hgap h hhh hhJ hsum
    hhP
  refine ⟨_, fun i ↦ ⟨(hk i).1, (hk i).2.1, (hk i).2.2.1⟩, hle, fun W hW ↦
    smul_one_sub_le_sum_add hP hP2 hPΩ hΩ (positiveNormalization_pos p (Δ / 2) J) hgap
      (Finset.sum_nonneg fun i _ ↦ (hk i).1) (Commute.sum_left _ _ _ fun i _ ↦ (hk i).2.2.2) hle hW,
    fun i l ↦ ?_⟩
  -- the sites of a term
  obtain ⟨S, hS, hhS⟩ : ∃ S : Finset V, (∀ x ∈ S, G.edist (Sum.elim (fun y ↦ y.1) a i) x ≤ R) ∧
      h i ∈ supportedOperators X S := by
    rcases i with y | k
    · refine ⟨{y.1}, fun x hx ↦ ?_, ?_⟩
      · rw [Finset.mem_singleton.1 hx]
        simp
      · change ((m y.1 : ℝ)⁻¹ : ℝ) • K y.1 ∈ _
        rw [← Complex.coe_smul]
        exact (supportedOperators X {y.1}).smul_mem (hK y.1) _
    · exact ⟨T k, fun x hx ↦ hDiam k _ (ha k) x hx, Φ.mem k⟩
  set B := graphBall G (Sum.elim (fun y ↦ y.1) a i) l with hB
  have hfix : regionExpectationLM B (CFC.abs (regionExpectationLM B
      (centeredFilter p (Δ / 2) H Ω (h i)))) =
      CFC.abs (regionExpectationLM B (centeredFilter p (Δ / 2) H Ω (h i))) := by
    simp only [regionExpectationLM_apply]
    exact regionExpectation_of_mem_supportedOperators (D := B)
      (abs_mem_supportedOperators (regionExpectation_mem_supportedOperators B _))
  exact norm_positiveConstraint_sub_map_le hp hΔ hJ.le (localizationPrefactor_nonneg R Kg kg)
    (localizationVelocity_pos R vR b₀) one_half_pos hHh hΩ (hhh i) (hhJ i) (regionExpectationLM B)
    (fun Y ↦ norm_regionExpectation_le Y) (regionExpectation_one (D := B))
    (fun Y hY ↦ isHermitian_regionExpectation (D := B) hY) hfix (Nat.cast_nonneg l)
    fun t ↦ norm_heisenberg_sub_regionExpectation_le_onsite Φ hHerm hDiam hCard hBudget hGrowth
      hK hKs hS hhS l t

/-- **Positive constraints in the presence of large on-site terms.** Let `H = ∑_x K_x + ∑_j h_j` be
as in `LGT.ProductTerms.norm_heisenberg_sub_regionExpectation_le_onsite`, with `‖h_j‖ ≤ J`, and let
`Ω` be a unit vector with `H Ω = E₀ Ω` and `H - E₀ ≥ Δ (1 - |Ω⟩⟨Ω|)`. Then there are
`m_x = ⌈‖K_x‖ / J⌉ + 1` operators for every site `x` and one for every `j` with the following
properties.

* They are positive, at most one, and annihilate `Ω`.
* Their sum is at least `(Δ / c) (1 - |Ω⟩⟨Ω|)`, with `c = positiveNormalization p (Δ/2) J`.
* They are localized near `x`, and near the anchor `a_j`, up to `C₃ e^{-c₃ l^α}` at the radius `l`.

**The constants `c`, `C₃` and `c₃` do not depend on the `K_x`**, which enter through the number
`m_x` of operators at a site only. -/
theorem exists_positiveConstraints_onsite {p : ℕ} (hp : 1 ≤ p) {J Δ : ℝ} (hJ : 0 < J) (hΔ : 0 < Δ)
    {G : SimpleGraph V} (Φ : Interaction X T) (hHerm : ∀ k, (Φ.term k).IsHermitian)
    (a : κ → V) (ha : ∀ k, a k ∈ T k) {R : ℕ}
    (hDiam : ∀ k, ∀ x ∈ T k, ∀ z ∈ T k, G.edist x z ≤ R) {vR : ℕ}
    (hCard : ∀ k, (T k).card ≤ vR) {b₀ : ℝ}
    (hBudget : ∀ x, ∑ j ∈ Finset.univ.filter (fun j ↦ x ∈ T j), ‖Φ.term j‖ ≤ b₀) {Kg : ℝ} {kg : ℕ}
    (hGrowth : ∀ x (d : ℕ),
      ((Finset.univ.filter fun y ↦ G.edist x y = d).card : ℝ) ≤ Kg * ((d : ℝ) + 1) ^ kg)
    (hΦJ : ∀ k, ‖Φ.term k‖ ≤ J)
    {K : V → Matrix (Config X) (Config X) ℂ} (hK : ∀ x, K x ∈ supportedOperators X {x})
    (hKs : ∀ x, (K x).IsHermitian) {E₀ : ℝ} {Ω : EuclideanSpace ℂ (Config X)} (hΩ : ‖Ω‖ = 1)
    (hHΩ : (∑ x, K x + ∑ k, Φ.term k) *ᵥ WithLp.ofLp Ω = (E₀ : ℂ) • WithLp.ofLp Ω)
    (hgap : ((∑ x, K x + ∑ k, Φ.term k) - (E₀ : ℂ) • 1 -
      (Δ : ℂ) • (1 - vecMulVec (WithLp.ofLp Ω) (star (WithLp.ofLp Ω)))).PosSemidef) :
    ∃ k : (Σ x, Fin (copies K J x)) ⊕ κ → Matrix (Config X) (Config X) ℂ,
      (∀ i, 0 ≤ k i ∧ k i ≤ 1 ∧ k i *ᵥ WithLp.ofLp Ω = 0) ∧
      ((Δ / positiveNormalization p (Δ / 2) J : ℝ) : ℂ) •
        (1 - vecMulVec (WithLp.ofLp Ω) (star (WithLp.ofLp Ω))) ≤ ∑ i, k i ∧
      ∀ i (l : ℕ), ‖k i - regionExpectation
          (graphBall G (Sum.elim (fun y ↦ y.1) a i) l) (k i)‖ ≤
        positiveConstraintLocalityConst p Δ J (localizationPrefactor R Kg kg) (1 / 2) *
          Real.exp (-(positiveConstraintLocalityRate p Δ (localizationVelocity R vR b₀) (1 / 2) *
            (l : ℝ) ^ kernelExponent p)) := by
  obtain ⟨k, hk, hle, -, htail⟩ := exists_positiveConstraints_onsite_of_commute hp hJ hΔ Φ hHerm
    a ha hDiam hCard hBudget hGrowth hΦJ hK hKs hΩ hHΩ isHermitian_one (Matrix.one_mul 1)
    (Matrix.one_mulVec _) (fun x ↦ Commute.one_right _) (fun j ↦ Commute.one_right _)
    (by rwa [Matrix.one_mul, Matrix.mul_one])
  refine ⟨k, hk, le_trans ?_ hle, htail⟩
  have hc := positiveNormalization_pos p (Δ / 2) J
  have h1 := smul_le_smul_of_nonneg_left (Matrix.le_iff.2 hgap) (inv_nonneg.2 hc.le)
  convert h1 using 1
  rw [← Complex.coe_smul, smul_smul, ← Complex.ofReal_mul, inv_mul_eq_div]

end ProductTerms

end LGT
