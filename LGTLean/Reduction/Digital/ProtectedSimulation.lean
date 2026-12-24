/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Leakage.TotalError
import LGTLean.Reduction.GaussPenaltyWindow

/-!
# Digital simulation of a gauge theory with protected Gauss laws

Let `H = λ Σ_v a_v G_v + Σ_d Ω_d + Σ_i T_i` be the Hamiltonian of a simulator of a lattice gauge
theory, with terms `T_i` that need not be gauge invariant and a linear protection of the Gauss laws
`G_v`, as in `LGTLean.Reduction.GaussPenaltyWindow`: the `G_v` and `Ω_d` are multiplications by
integer and real functions of the configuration, unbounded without a cutoff, and the `T_i` are
bounded. The evolution is simulated with the heights cut off at `L` and `N` steps of a product
formula `𝒮` of order `p` over any grouping of the terms. If the part with `G_v ≠ n₀` of the state
evolved with the cutoff has norm at most `η ‖x‖`, that of the simulated state has the squared norm
at most `(η² + ε) ‖x‖²` with the error `ε` of the product formula at `v`, which does not depend on
the number of vertices, and there is no condition on the cutoff
(`LGT.WindowTerms.norm_sub_starProjection_formula_pow_sq_le`).

For the evolution with the cutoff the linear protection has no truncation error
(`LGT.WindowTerms.exists_linear_protection_truncated`):
`η = 2 ((λ₁ / λ) e^{κ₀ - κ'} + 10 |t| J e^{-κ' (R + 1)})`. This gives

* the violation in the digital simulation, `LGT.WindowTerms.exists_linear_protection_formula`;
* the violation in the theory without a cutoff, `LGT.WindowTerms.exists_linear_protection_local`:
  the squared norm is at most `(η² + ε) ‖x‖²`, where `ε` is the truncation error of the violation as
  a local observable, in place of the truncation error of the whole state in
  `LGT.WindowTerms.exists_linear_protection`, which grows with the volume.

Neither statement depends on the volume, in the bounds, the cutoff or the integers `a_v`.

Let every term act on at most `z` vertices, let the terms at a vertex have total strength at most
`J`, let the values of a charge change by at most `w` under one term, and let `|a_v| ≤ A`. The bound
of the number of steps is that of `LGTLean.Net.Leakage.DigitalLocalObservable` with `g = z J` and
`δ = z (|λ| A w + 2 J)`: the protection enters the number of steps like `N ∼ |λ| A`, for every order
`p`, since the nested commutators of the terms with the protection are of order `(|λ| A)^p`.

*Sources.* The protection is that of arXiv:2007.00668; the truncation and the product formula are
treated in arXiv:2110.06942 and arXiv:1912.08854. The combination is not in these sources.
-/

open Finset ManyBody ProductFormula
open scoped lp Nat

noncomputable section

namespace LGT

/-- The sum over the sets that meet `Z` is at most the sum over the points of `Z` of the sums over
the sets at a point, for a family of sets. -/
theorem sum_meeting_le {V ν : Type*} [DecidableEq V] [Fintype ν] {S : ν → Finset V}
    {c : ν → ℝ} (hc : ∀ i, 0 ≤ c i) (Z : Finset V) :
    ∑ i with ¬Disjoint (S i) Z, c i ≤ ∑ x ∈ Z, ∑ i with x ∈ S i, c i := by
  have h0 : ∀ i x, 0 ≤ if x ∈ S i then c i else 0 := fun i x ↦ by
    split_ifs
    exacts [hc i, le_rfl]
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_le_sum fun i _ ↦ ?_
  by_cases h : Disjoint (S i) Z
  · simpa [h] using sum_nonneg fun x _ ↦ h0 i x
  · obtain ⟨x, h1, h2⟩ := not_disjoint_iff.1 h
    refine le_trans (le_of_eq ?_) (single_le_sum (fun x _ ↦ h0 i x) h2)
    simp [h, h1]

namespace WindowTerms

variable {κ M V ι δ τ : Type*} [AddCommGroup M] [Module ℂ M] [Fintype V] [DecidableEq V]
  {𝔄 : LocalNet ℂ V (Module.End ℂ M)} {b : Module.Basis κ ℂ M} {G : V → Module.End ℂ M}
  {q : V → κ → ℤ} {p₀ : κ → Prop} [Fintype τ] {S : δ → Finset V} {Ω : δ → Module.End ℂ M}
  {ω : δ → κ → ℝ} {ε : δ → ℝ} {S' : τ → Finset V} {T : τ → Module.End ℂ M} {c : τ → ℝ}
  {f : ι → κ → ℕ} {D : ι → Finset V} {r : δ → Finset τ} {s : ι → Finset τ}

omit [Fintype V] [DecidableEq V] [Fintype τ] in
/-- A term changes the values of the Gauss laws only at the vertices of its support. -/
theorem charge_eq (h : WindowTerms 𝔄 b p₀ S Ω ω ε S' T c) (hG : ∀ v, G v ∈ 𝔄.region {v})
    (hGb : ∀ v k, G v (b k) = (q v k : ℂ) • b k) {v : V} {i : τ} (hv : v ∉ S' i) {k j : κ}
    (hj : b.repr (T i (b k)) j ≠ 0) : q v j = q v k := by
  classical
  have h0 := 𝔄.commute_of_disjoint (disjoint_singleton_left.2 hv) (hG v) (h.mem i)
  exact_mod_cast Module.Basis.eq_of_commute_of_repr_ne_zero (hGb v) h0.symm hj

variable (h : WindowTerms 𝔄 b p₀ S Ω ω ε S' T c) (hG : ∀ v, G v ∈ 𝔄.region {v})
  (hGb : ∀ v k, G v (b k) = (q v k : ℂ) • b k) (hS : ∀ d, (S d).Nonempty)
  (hr : ∀ d, ∀ i ∉ r d, ∀ k j, b.repr (T i (b k)) j ≠ 0 → ω d j = ω d k)
  (hrS : ∀ d, ∀ i ∈ r d, S d ⊆ S' i) (hD : ∀ i, (D i).Nonempty)
  (hf : ∀ i, IsHeight b T (f i) (s i)) (hs : ∀ i, ∀ a ∈ s i, D i ⊆ S' a)
include h hG hGb hS hr hrS hD hf hs

omit [Fintype V] in
/-- **The terms of a protected Hamiltonian**: the diagonal terms are the protection at every vertex
and the multiplications `Ω d`, and two terms with disjoint supports are unrelated. -/
theorem chargeTerms (lam : ℝ) (a : V → ℤ) :
    ChargeTerms b (Sum.elim (fun v ↦ lam • (a v : ℝ) • G v) Ω) T c
      (Sum.elim (fun v j ↦ lam * (a v * q v j)) ω)
      (Sum.elim (fun v ↦ univ.filter fun i ↦ v ∈ S' i) r) f s
      fun i i' ↦ ¬Disjoint (S' i) (S' i') where
  diag := by
    rintro (v | d) k
    · simp only [Sum.elim_inl, LinearMap.smul_apply, hGb, ← Complex.coe_smul (_ : ℝ), smul_smul]
      push_cast
      ring_nf
    · exact h.diag_basis d k
  nonneg := h.nonneg
  bounded := h.bounded
  symm := h.symm
  energy_eq := by
    rintro (v | d) i hi k j hj
    · simp only [Sum.elim_inl, h.charge_eq hG hGb (v := v) (i := i) (by simpa using hi) hj]
    · exact hr d i hi k j hj
  height := hf
  commute i i' hi := 𝔄.commute_of_disjoint (not_not.1 hi) (h.mem i) (h.mem i')
  notMem_energy i i' hi := by
    have hi := not_not.1 hi
    rintro (v | d) h1 h2
    · exact Finset.disjoint_left.1 hi (by simpa using h1) (by simpa using h2)
    · obtain ⟨x, hx⟩ := hS d
      exact Finset.disjoint_left.1 hi (hrS d i h1 hx) (hrS d i' h2 hx)
  notMem_height i i' hi j h1 h2 := by
    obtain ⟨x, hx⟩ := hD j
    exact Finset.disjoint_left.1 (not_not.1 hi) (hs j i h1 hx) (hs j i' h2 hx)

end WindowTerms

namespace WindowTerms

variable {κ M V ι δ τ K : Type*} [AddCommGroup M] [Module ℂ M] [Fintype V] [DecidableEq V]
  {𝔄 : LocalNet ℂ V (Module.End ℂ M)} {b : Module.Basis κ ℂ M} {G : V → Module.End ℂ M}
  {q : V → κ → ℤ} [Fintype δ] [Fintype τ] [Fintype K] [DecidableEq K]
  {S : δ → Finset V} {Ω : δ → Module.End ℂ M} {ω : δ → κ → ℝ} {ε : δ → ℝ} {S' : τ → Finset V}
  {T : τ → Module.End ℂ M} {c : τ → ℝ} {f : ι → κ → ℕ} {D : ι → Finset V} {r : δ → Finset τ}
  {s : ι → Finset τ} {L : ℕ}
  (h : WindowTerms 𝔄 b (fun j ↦ ∀ i, f i j ≤ L) S Ω ω ε S' T c)
  (hG : ∀ v, G v ∈ 𝔄.region {v}) (hGb : ∀ v k, G v (b k) = (q v k : ℂ) • b k)
  (hS : ∀ d, (S d).Nonempty)
  (hr : ∀ d, ∀ i ∉ r d, ∀ k j, b.repr (T i (b k)) j ≠ 0 → ω d j = ω d k)
  (hrS : ∀ d, ∀ i ∈ r d, S d ⊆ S' i) (hD : ∀ i, (D i).Nonempty)
  (hf : ∀ i, IsHeight b T (f i) (s i)) (hs : ∀ i, ∀ a ∈ s i, D i ⊆ S' a)
  {z : ℕ} (hz : ∀ i, #(S' i) ≤ z) {J : ℝ} (hJ0 : 0 ≤ J)
  (hJ : ∀ x, ∑ d with x ∈ S d, ε d + ∑ i with x ∈ S' i, c i ≤ J)
  {w : ℝ} (hw0 : 0 ≤ w)
  (hw : ∀ v i j j', (∀ i, f i j ≤ L) → (∀ i, f i j' ≤ L) → b.repr (T i (b j')) j ≠ 0 →
    |(q v j : ℝ) - q v j'| ≤ w)
  {lam A : ℝ} (hA0 : 0 ≤ A) {a : V → ℤ} (ha : ∀ v, |(a v : ℝ)| ≤ A)

include h hz hJ0 hJ in
omit [Fintype V] in
/-- The terms that meet a given one have total norm at most `z J`. -/
private theorem sum_meeting_term_le (i : τ) :
    ∑ i' with ¬Disjoint (S' i) (S' i'), c i' ≤ z * J := by
  calc _ ≤ ∑ x ∈ S' i, ∑ i' with x ∈ S' i', c i' := by
          refine le_of_eq_of_le ?_ (sum_meeting_le h.nonneg (S' i))
          exact sum_congr (by ext; simp [disjoint_comm]) fun _ _ ↦ rfl
      _ ≤ ∑ x ∈ S' i, J := sum_le_sum fun x _ ↦ by
          have h3 : 0 ≤ ∑ d with x ∈ S d, ε d := sum_nonneg fun d _ ↦ h.diag_nonneg d
          linarith [hJ x]
      _ ≤ z * J := by
          rw [sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hz i)) hJ0

include h hrS hz hJ0 hJ hA0 hw0 hS in
/-- The changes of the diagonal terms under one term: `z (|λ| A w + 2 J)`. -/
private theorem sum_change_le [DecidableEq τ] (i : τ) :
    ∑ d : V ⊕ δ with i ∈ (Sum.elim (fun v ↦ univ.filter fun i ↦ v ∈ S' i) r : V ⊕ δ → Finset τ) d,
      (Sum.elim (fun _ ↦ |lam| * A * w) (fun d ↦ 2 * ε d) : V ⊕ δ → ℝ) d ≤
        z * (|lam| * A * w + 2 * J) := by
  classical
  have hz' : (#(S' i) : ℝ) ≤ z := Nat.cast_le.2 (hz i)
  rw [sum_filter, Fintype.sum_sum_type, ← sum_filter, ← sum_filter]
  have h1 : ∑ v with i ∈ univ.filter (fun i ↦ v ∈ S' i), |lam| * A * w ≤ z * (|lam| * A * w) := by
    rw [sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right (le_of_eq_of_le ?_ hz') (by positivity)
    congr 2; ext v; simp
  have h2 : ∑ d with i ∈ r d, 2 * ε d ≤ z * (2 * J) := by
    calc _ ≤ ∑ d with ¬Disjoint (S d) (S' i), 2 * ε d := by
          refine sum_le_sum_of_subset_of_nonneg (fun d hd ↦ ?_) fun d _ _ ↦
            mul_nonneg zero_le_two (h.diag_nonneg d)
          have hd := (mem_filter.1 hd).2
          obtain ⟨x, hx⟩ := hS d
          exact mem_filter.2 ⟨mem_univ _, not_disjoint_iff.2 ⟨x, hx, hrS d i hd hx⟩⟩
      _ ≤ ∑ x ∈ S' i, ∑ d with x ∈ S d, 2 * ε d :=
          sum_meeting_le (fun d ↦ mul_nonneg zero_le_two (h.diag_nonneg d)) _
      _ ≤ ∑ x ∈ S' i, 2 * J := sum_le_sum fun x _ ↦ by
          rw [← mul_sum]
          have h3 : 0 ≤ ∑ i with x ∈ S' i, c i := sum_nonneg fun i _ ↦ h.nonneg i
          linarith [hJ x]
      _ ≤ z * (2 * J) := by
          rw [sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right hz' (by positivity)
  exact (add_le_add h1 h2).trans_eq (by ring)

variable {v : V} (grpD : V ⊕ δ → K) (grp : τ → K)
  [∀ a, DecidablePred fun j ↦ ∀ i, a ∈ s i → f i j ≤ L] {W : K → UnitaryFlow ℓ²(κ, ℂ)}
  (hW : ∀ κ, IsGeneratedBy b (W κ)
    (∑ d with grpD d = κ, (Sum.elim (fun v ↦ lam • (a v : ℝ) • G v) Ω : V ⊕ δ → _) d +
      ∑ i with grp i = κ, ChargeTerms.truncatedTerm b T f s L i))
  {l : List (ℝ × K)} {γ : ℝ} (hγ : 0 ≤ γ) (hl : ∀ k, weight l k ≤ γ) {p : ℕ} (hp : 1 ≤ p)
  (hSp : ∀ A : K → ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ), IsOrder (productFormula A l) (∑ k, A k) p)
  {U' : UnitaryFlow ℓ²(κ, ℂ)}
  (hU' : IsGeneratedBy b U' (lam • ∑ u, (a u : ℝ) • G u +
    (∑ d, Ω d + ∑ i, ChargeTerms.truncatedTerm b T f s L i)))
  {x : ℓ²(κ, ℂ)} (hx : ∀ i, x ∈ cutoffSpace fun j ↦ f i j ≤ L)
  {t : ℝ} {N : ℕ} (hN : 0 < N) (hN' : 8 * (z * J) * γ * |t| ≤ N)
include h hG hGb hS hr hrS hD hf hs hz hJ0 hJ hw0 hw hA0 ha hW hγ hl hp hSp hU' hx hN hN'

/-- **The Gauss law at a vertex in a digital simulation with protection, independent of the
volume.** Let `H = λ Σ_v a_v G_v + Σ_d Ω_d + Σ_i T_i` with terms as in `LGT.WindowTerms`, where a
term `T_i` changes the energy `Ω_d` only if its support contains that of `Ω_d`, and raises the
height `f_j` only if its support contains `D_j`. Let every term act on at most `z` vertices, let the
strength of the terms at a vertex be at most `J`, let `G_v` change by at most `w` under one term
between configurations of heights at most `L`, and let `|a_v| ≤ A`. Let `U'` be the evolution with
the heights cut off at `L`, and let the part of `U'(t) x` with `G_v ≠ n₀` have norm at most `η ‖x‖`,
for a state `x` of heights at most `L`. Let `𝒮` be a product formula of order `p` over any grouping
of the terms. For `N ≥ 8 z J γ |t|` the part of `𝒮(t/N)^N x` with `G_v ≠ n₀` has the squared norm at
most `(η² + 2 γ p! (2 z (|λ| A w + 3 J) γ)^p |t|^{p+1}/N^p e^{8zJγ|t|} ∑_{i : v ∈ S_i} c_i) ‖x‖²`,
with no condition on the cutoff. -/
theorem norm_sub_starProjection_formula_pow_sq_le {n₀ : ℤ} {η : ℝ}
    (hη : ‖U' t x - (cutoffSpace fun j ↦ q v j = n₀).starProjection (U' t x)‖ ≤ η * ‖x‖) :
    ‖(UnitaryFlow.formula W l (t / N) ^ N) x - (cutoffSpace fun j ↦ q v j = n₀).starProjection
        ((UnitaryFlow.formula W l (t / N) ^ N) x)‖ ^ 2 ≤
      (η ^ 2 + 2 * γ * p ! * (2 * (z * J + z * (|lam| * A * w + 2 * J)) * γ) ^ p *
        (|t| ^ (p + 1) / N ^ p) * Real.exp (8 * (z * J) * γ * |t|) * ∑ i with v ∈ S' i, c i) *
          ‖x‖ ^ 2 := by
  classical
  have hT := h.chargeTerms hG hGb hS hr hrS hD hf hs lam a
  have hU'' : IsGeneratedBy b U' (∑ d, (Sum.elim (fun v ↦ lam • (a v : ℝ) • G v) Ω : V ⊕ δ → _) d +
      ∑ i, ChargeTerms.truncatedTerm b T f s L i) := by
    rw [Fintype.sum_sum_type]
    simpa only [Sum.elim_inl, Sum.elim_inr, smul_sum, add_assoc] using hU'
  refine hT.norm_sub_starProjection_formula_pow_sq_le (g := z * J) (t₀ := {i | v ∈ S' i})
    (d := Sum.elim (fun _ ↦ |lam| * A * w) fun d ↦ 2 * ε d) (fun i i' hi h1 ↦ hi h1.symm)
    (h.sum_meeting_term_le hz hJ0 hJ) (fun i hi j j' hj ↦ h.charge_eq hG hGb hi hj) hη ?_ ?_
    (sum_change_le h hS hrS hz hJ0 hJ hw0 hA0) grpD grp hW hU'' hγ hl hp hSp hN hN' hx
  · rintro (v | d)
    · exact mul_nonneg (mul_nonneg (abs_nonneg _) hA0) hw0
    · exact mul_nonneg zero_le_two (h.diag_nonneg d)
  · rintro (u | d) i - j j' hj hj' h1
    · simp only [Sum.elim_inl]
      rw [← mul_sub, ← mul_sub, abs_mul, abs_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (ha u) (hw u i j j' hj hj' h1) (abs_nonneg _) hA0)
        (abs_nonneg _)
    · obtain ⟨e, he⟩ := h.diag_bound d
      have h2 := abs_le.1 (he j hj)
      have h3 := abs_le.1 (he j' hj')
      simp only [Sum.elim_inr]
      rw [abs_le]
      constructor <;> linarith

end WindowTerms

namespace WindowTerms

variable {κ M V ι : Type*} [AddCommGroup M] [Module ℂ M] [Fintype V] [DecidableEq V]
  {𝔄 : LocalNet ℂ V (Module.End ℂ M)} {b : Module.Basis κ ℂ M} {f : ι → κ → ℕ} {D : ι → Finset V}
  {G : V → Module.End ℂ M} {q : V → κ → ℤ} (hf : 𝔄.IsLocalHeight b f D)
  (hG : ∀ v, G v ∈ 𝔄.region {v}) (hGb : ∀ v k, G v (b k) = (q v k : ℂ) • b k) {L : ℕ} {w : ℤ}
  (hq : ∀ v j j', (∀ i, f i j ≤ L) → (∀ i, f i j' ≤ L) → |q v j - q v j'| < w)
include hf hG hGb hq

/-- **Linear protection of the Gauss laws in the theory with a cutoff.** The theorem
`LGT.WindowTerms.exists_linear_protection_cutoff` for the terms `P_i T_i P_i` with the projections
`P_i` onto the heights at most `L` among those that `T_i` changes: for a state `x` of heights at
most `L` in which the Gauss law at the vertex `v` has the value `n₀`, the part of `U'(t) x` with
`G_v ≠ n₀` has norm at most `2 ((λ₁ / λ) e^{κ₀ - κ'} + 10 |t| J e^{-κ' (R + 1)}) ‖x‖`. -/
theorem exists_linear_protection_truncated (hw : 1 ≤ w) (Γ : SimpleGraph V) {R N₀ : ℕ} (hR : 1 ≤ R)
    (hN₀ : ∀ x, #(graphBall Γ x (R - 1)) ≤ N₀) :
    ∃ a : V → ℤ, (∀ v, 1 ≤ a v ∧ a v ≤ w ^ (N₀ - 1)) ∧
      ∀ {δ τ : Type*} [Fintype δ] [Fintype τ] {S : δ → Finset V}
        {Ω : δ → Module.End ℂ M} {ω : δ → κ → ℝ} {ε : δ → ℝ} {S' : τ → Finset V}
        {T : τ → Module.End ℂ M} {c : τ → ℝ} {s : ι → Finset τ}
        [∀ a, DecidablePred fun j ↦ ∀ i, a ∈ s i → f i j ≤ L]
        {κ₀ κ' lam J : ℝ} {U' : UnitaryFlow ℓ²(κ, ℂ)},
        WindowTerms 𝔄 b (fun j ↦ ∀ i, f i j ≤ L) S Ω ω ε S' T c →
        (∀ d, IsConnectedIn Γ (S d)) → (∀ i, IsConnectedIn Γ (S' i)) →
        0 < lam → Real.log 2 ≤ 2 * κ' → κ' < κ₀ → 0 ≤ J →
        (∀ x, ∑ d with x ∈ S d, Real.exp (κ₀ * #(S d)) * ε d +
          ∑ i with x ∈ S' i, Real.exp (κ₀ * #(S' i)) * c i ≤ J) →
        κ' * (R + 1) / Real.log 2 * energyScale J κ₀ κ' ≤ lam →
        (∀ i, ∀ a ∉ s i, ∀ k j, b.repr (T a (b k)) j ≠ 0 → f i j ≤ f i k) →
        IsGeneratedBy b U' (lam • ∑ u, (a u : ℝ) • G u +
          (∑ d, Ω d + ∑ i, ChargeTerms.truncatedTerm b T f s L i)) →
        ∀ (v : V) {n₀ : ℤ} {x : ℓ²(κ, ℂ)}, (∀ i, x ∈ cutoffSpace fun j ↦ f i j ≤ L) →
        x ∈ cutoffSpace (fun j ↦ q v j = n₀) → ∀ t : ℝ,
        ‖U' t x - (cutoffSpace fun j ↦ q v j = n₀).starProjection (U' t x)‖ ≤
          2 * (energyScale J κ₀ κ' / lam * Real.exp (κ₀ - κ') +
            10 * |t| * J * Real.exp (-(κ' * (R + 1)))) * ‖x‖ := by
  obtain ⟨a, ha, key⟩ := exists_linear_protection_cutoff hf hG hGb hq hw Γ hR hN₀
  refine ⟨a, ha, fun {δ τ _ _ S Ω ω ε S' T c s _ κ₀ κ' lam J U'} h hS hS' hl hκ' hκ hJ0 hJ hlam hs
    hU' v n₀ x hx hxn t ↦ norm_sub_starProjection_le_of_commutator hxn fun g hg ↦
      key h hS hS' hl hκ' hκ hJ0 hJ hlam (fun i ↦ (h.bounded i).cutoff _ (h.nonneg i))
        (fun i ↦ basisInner_cutoff _ (h.symm i)) (fun i k j hk hj ↦ ?_) (fun i k j hj hk l ↦ ?_)
        hU' v hg hx t⟩
  · rw [repr_cutoffEnd_mul_mul, ite_eq_left fun l _ ↦ hj l,
      ite_eq_left fun l _ ↦ hk l]
  · by_cases hl : i ∈ s l
    · rw [repr_cutoffEnd_mul_mul] at hj
      exact (ite_ne_right_iff.1 hj).1 l hl
    · exact (hs l i hl k j (ChargeTerms.repr_truncatedTerm_ne_zero L hj)).trans (hk l)

/-- **Digital simulation with a linear protection of the Gauss laws.** Let the heights be localized,
and let the values of every charge lie in an interval of length less than `w` on the configurations
of heights at most `L`. For a graph `Γ` whose balls of radius `R - 1` have at most `N₀` vertices
there are integers `1 ≤ a_v ≤ w^{N₀ - 1}` with the following property. Let
`H = λ Σ_v a_v G_v + Σ_d Ω_d + Σ_i T_i` satisfy the assumptions of
`LGT.WindowTerms.exists_linear_protection_truncated` and of
`LGT.WindowTerms.norm_sub_starProjection_formula_pow_sq_le`. Let `x` be a state of heights at most
`L` in which the Gauss law at the vertex `v` has the value `n₀`. After `N ≥ 8 z J γ |t|` steps of a
product formula of order `p` for the terms with the heights cut off at `L`, the part of the result
with `G_v ≠ n₀` has the squared norm at most `(η² + ε) ‖x‖²` with
`η = 2 ((λ₁ / λ) e^{κ₀ - κ'} + 10 |t| J e^{-κ' (R + 1)})` and
`ε = 2 γ p! (2 z (|λ| w^{N₀} + 3 J) γ)^p |t|^{p+1}/N^p e^{8zJγ|t|} ∑_{i : v ∈ S_i} c_i`.
Neither the number of vertices nor that of the heights enters, and any cutoff is allowed; it enters
through `w` and through the oscillations of the `Ω_d` in `J`. -/
theorem exists_linear_protection_formula (hw : 1 ≤ w) (Γ : SimpleGraph V) {R N₀ : ℕ} (hR : 1 ≤ R)
    (hN₀ : ∀ x, #(graphBall Γ x (R - 1)) ≤ N₀) :
    ∃ a : V → ℤ, (∀ v, 1 ≤ a v ∧ a v ≤ w ^ (N₀ - 1)) ∧
      ∀ {δ τ K : Type*} [Fintype δ] [Fintype τ] [Fintype K] [DecidableEq K] {S : δ → Finset V}
        {Ω : δ → Module.End ℂ M} {ω : δ → κ → ℝ} {ε : δ → ℝ} {S' : τ → Finset V}
        {T : τ → Module.End ℂ M} {c : τ → ℝ} {r : δ → Finset τ} {s : ι → Finset τ}
        [∀ a, DecidablePred fun j ↦ ∀ i, a ∈ s i → f i j ≤ L]
        {κ₀ κ' lam J : ℝ} {z : ℕ} {v : V} {W : K → UnitaryFlow ℓ²(κ, ℂ)}
        {l : List (ℝ × K)} {γ : ℝ} {p : ℕ} {x : ℓ²(κ, ℂ)} {N : ℕ} {t : ℝ} {n₀ : ℤ},
        WindowTerms 𝔄 b (fun j ↦ ∀ i, f i j ≤ L) S Ω ω ε S' T c →
        -- the supports of the terms
        (∀ d, (S d).Nonempty) → (∀ i, #(S' i) ≤ z) →
        (∀ d, IsConnectedIn Γ (S d)) → (∀ i, IsConnectedIn Γ (S' i)) →
        (∀ d, ∀ i ∉ r d, ∀ k j, b.repr (T i (b k)) j ≠ 0 → ω d j = ω d k) →
        (∀ d, ∀ i ∈ r d, S d ⊆ S' i) → (∀ i, ∀ a ∈ s i, D i ⊆ S' a) →
        -- their strength and that of the protection
        0 < lam → Real.log 2 ≤ 2 * κ' → κ' < κ₀ → 0 ≤ J →
        (∀ x, ∑ d with x ∈ S d, Real.exp (κ₀ * #(S d)) * ε d +
          ∑ i with x ∈ S' i, Real.exp (κ₀ * #(S' i)) * c i ≤ J) →
        κ' * (R + 1) / Real.log 2 * energyScale J κ₀ κ' ≤ lam →
        (∀ i, IsHeight b T (f i) (s i)) →
        -- the product formula
        ∀ (grpD : V ⊕ δ → K) (grp : τ → K),
        (∀ κ, IsGeneratedBy b (W κ)
          (∑ d with grpD d = κ, (Sum.elim (fun v ↦ lam • (a v : ℝ) • G v) Ω : V ⊕ δ → _) d +
            ∑ i with grp i = κ, ChargeTerms.truncatedTerm b T f s L i)) →
        0 ≤ γ → (∀ k, weight l k ≤ γ) → 1 ≤ p →
        (∀ A : K → ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ), IsOrder (productFormula A l) (∑ k, A k) p) →
        -- the initial state and the number of steps
        (∀ i, x ∈ cutoffSpace fun j ↦ f i j ≤ L) → x ∈ cutoffSpace (fun j ↦ q v j = n₀) →
        0 < N → 8 * (z * J) * γ * |t| ≤ N →
        ‖(UnitaryFlow.formula W l (t / N) ^ N) x - (cutoffSpace fun j ↦ q v j = n₀).starProjection
            ((UnitaryFlow.formula W l (t / N) ^ N) x)‖ ^ 2 ≤
          ((2 * (energyScale J κ₀ κ' / lam * Real.exp (κ₀ - κ') +
              10 * |t| * J * Real.exp (-(κ' * (R + 1))))) ^ 2 +
            2 * γ * p ! * (2 * (z * (lam * w ^ N₀ + 3 * J)) * γ) ^ p *
              (|t| ^ (p + 1) / N ^ p) * Real.exp (8 * (z * J) * γ * |t|) *
                ∑ i with v ∈ S' i, c i) * ‖x‖ ^ 2 := by
  obtain ⟨a, ha, key⟩ := exists_linear_protection_truncated hf hG hGb hq hw Γ hR hN₀
  refine ⟨a, ha, fun {δ τ K _ _ _ _ S Ω ω ε S' T c r s _ κ₀ κ' lam J z v W l γ p x N t n₀} h hS hz
    hSc hS'c hr hrS hs hl hκ' hκ hJ0 hJ hlam hh grpD grp hW hγ hwt hp hSp hx hxn hN hN' ↦ ?_⟩
  have hN₀' : 1 ≤ N₀ := (card_pos.mpr ⟨v, mem_graphBall.mpr (by simp)⟩).trans_le (hN₀ v)
  have hw0 : (0 : ℝ) ≤ w := by exact_mod_cast zero_le_one.trans hw
  have hκ0 : 0 ≤ κ₀ := by linarith [Real.log_nonneg one_le_two]
  have hJ' : ∀ x, ∑ d with x ∈ S d, ε d + ∑ i with x ∈ S' i, c i ≤ J := fun x ↦
    (add_le_add
      (sum_le_sum fun d _ ↦ le_mul_of_one_le_left (h.diag_nonneg d)
        (Real.one_le_exp (mul_nonneg hκ0 (Nat.cast_nonneg _))))
      (sum_le_sum fun i _ ↦ le_mul_of_one_le_left (h.nonneg i)
        (Real.one_le_exp (mul_nonneg hκ0 (Nat.cast_nonneg _))))).trans (hJ x)
  have hD : ∀ j, (lam • ∑ u, (a u : ℝ) • G u + ∑ d, Ω d) (b j) =
      ((lam * ∑ u, (a u : ℝ) * q u j + ∑ d, ω d j : ℝ) : ℂ) • b j := fun j ↦ by
    have h2 := (h.isDiagonalAddTerms hGb lam a).apply_basis j
    rw [← add_assoc, LinearMap.add_apply, LinearMap.sum_apply univ T] at h2
    exact add_right_cancel h2
  obtain ⟨U', hU', -⟩ := ((h.isDiagonalAddTerms hGb lam a).cutoffTerms hD
    fun a j ↦ ∀ i, a ∈ s i → f i j ≤ L).existsUnique_isGeneratedBy
  rw [add_assoc] at hU'
  have h1 := h.norm_sub_starProjection_formula_pow_sq_le hG hGb hS hr hrS hf.nonempty hh hs hz hJ0
    hJ' hw0 (fun v i j j' hj hj' _ ↦ ?_) (pow_nonneg hw0 (N₀ - 1)) (fun v ↦ ?_) grpD grp hW hγ hwt
    hp hSp hU' hx hN hN' (key h hSc hS'c hl hκ' hκ hJ0 hJ hlam (fun i ↦ (hh i).le_of_notMem) hU' v
      hx hxn t)
  · have h2 : (z * J + z * (|lam| * w ^ (N₀ - 1) * w + 2 * J) : ℝ) =
        z * (lam * w ^ N₀ + 3 * J) := by
      rw [abs_of_pos hl, mul_assoc lam, ← pow_succ, Nat.sub_add_cancel hN₀']
      ring
    rwa [h2] at h1
  · exact_mod_cast (hq v j j' hj hj').le
  · rw [abs_of_nonneg (by exact_mod_cast zero_le_one.trans (ha v).1)]
    exact_mod_cast (ha v).2

/-- **Linear protection of the Gauss laws without a cutoff, independent of the volume.** In the
situation of `LGT.WindowTerms.exists_linear_protection_truncated` with `L = k + m`, let `U` be the
evolution without a cutoff, let the terms that raise a height have total norm at most `χ`, let a
term change at most `n` heights and act on at most `z` vertices, and let `ℓ` be a distance of the
terms from `v`. Let `x` be a state of heights at most `k` in which the Gauss law at `v` has the
value `n₀`. If

* `ρ ≥ 2(1 + e) z J|t| + log(8 ∑_{i : v ∈ S_i} c_i |t| / ε)`;
* `m ≥ e² χ|t|` and `m ≥ log(8 √n ∑_{ℓ_i < ρ} c_i |t| / ε)`,

then the part of `U(t) x` with `G_v ≠ n₀` has norm at most `(η² + ε)^{1/2} ‖x‖` with
`η = 2 ((λ₁ / λ) e^{κ₀ - κ'} + 10 |t| J e^{-κ' (R + 1)})`. In contrast to
`LGT.WindowTerms.exists_linear_protection` the number of heights does not enter: neither the bound
nor the cutoff `k + m`, and with it `w` and the bound of the `a_v`, depends on the volume. -/
theorem exists_linear_protection_local [Finite ι] {k m : ℕ} (hL : L = k + m) (hw : 1 ≤ w)
    (Γ : SimpleGraph V) {R N₀ : ℕ} (hR : 1 ≤ R) (hN₀ : ∀ x, #(graphBall Γ x (R - 1)) ≤ N₀) :
    ∃ a : V → ℤ, (∀ v, 1 ≤ a v ∧ a v ≤ w ^ (N₀ - 1)) ∧
      ∀ {δ τ : Type*} [Fintype δ] [Fintype τ] {S : δ → Finset V}
        {Ω : δ → Module.End ℂ M} {ω : δ → κ → ℝ} {ε : δ → ℝ} {S' : τ → Finset V}
        {T : τ → Module.End ℂ M} {c : τ → ℝ} {r : δ → Finset τ} {s : ι → Finset τ}
        {κ₀ κ' lam J χ : ℝ} {z n : ℕ} {v : V} {ℓ : τ → ℕ} {U : UnitaryFlow ℓ²(κ, ℂ)}
        {x : ℓ²(κ, ℂ)} {ρ : ℕ} {t : ℝ} {n₀ : ℤ} {ε' : ℝ},
        WindowTerms 𝔄 b (fun j ↦ ∀ i, f i j ≤ L) S Ω ω ε S' T c →
        -- the supports of the terms
        (∀ d, (S d).Nonempty) → (∀ i, #(S' i) ≤ z) →
        (∀ d, IsConnectedIn Γ (S d)) → (∀ i, IsConnectedIn Γ (S' i)) →
        (∀ d, ∀ i ∉ r d, ∀ k j, b.repr (T i (b k)) j ≠ 0 → ω d j = ω d k) →
        (∀ d, ∀ i ∈ r d, S d ⊆ S' i) → (∀ i, ∀ a ∈ s i, D i ⊆ S' a) →
        (∀ i i', ¬Disjoint (S' i) (S' i') → ℓ i' ≤ ℓ i + 1) → (∀ i, v ∈ S' i → ℓ i = 0) →
        -- their strength and that of the protection
        0 < lam → Real.log 2 ≤ 2 * κ' → κ' < κ₀ → 0 ≤ J →
        (∀ x, ∑ d with x ∈ S d, Real.exp (κ₀ * #(S d)) * ε d +
          ∑ i with x ∈ S' i, Real.exp (κ₀ * #(S' i)) * c i ≤ J) →
        κ' * (R + 1) / Real.log 2 * energyScale J κ₀ κ' ≤ lam →
        -- the heights
        (∀ i, IsHeight b T (f i) (s i)) → 0 ≤ χ → (∀ i, ∑ a ∈ s i, c a ≤ χ) →
        (∀ a, {i | a ∈ s i}.ncard ≤ n) →
        -- the evolution and the initial state
        IsGeneratedBy b U (lam • ∑ u, (a u : ℝ) • G u + (∑ d, Ω d + ∑ i, T i)) →
        (∀ i, x ∈ cutoffSpace fun j ↦ f i j ≤ k) → x ∈ cutoffSpace (fun j ↦ q v j = n₀) →
        -- the radius and the cutoff
        0 < ε' →
        2 * (1 + Real.exp 1) * (z * J) * |t| +
          Real.log (8 * (∑ i with v ∈ S' i, c i) * |t| / ε') ≤ ρ →
        Real.exp 2 * (χ * |t|) ≤ m →
        Real.log (8 * √n * (∑ i with ℓ i < ρ, c i) * |t| / ε') ≤ m →
        ‖U t x - (cutoffSpace fun j ↦ q v j = n₀).starProjection (U t x)‖ ^ 2 ≤
          ((2 * (energyScale J κ₀ κ' / lam * Real.exp (κ₀ - κ') +
              10 * |t| * J * Real.exp (-(κ' * (R + 1))))) ^ 2 + ε') * ‖x‖ ^ 2 := by
  classical
  subst hL
  obtain ⟨a, ha, key⟩ := exists_linear_protection_truncated hf hG hGb hq hw Γ hR hN₀
  refine ⟨a, ha, fun {δ τ _ _ S Ω ω ε S' T c r s κ₀ κ' lam J χ z n v ℓ U x ρ t n₀ ε'} h hS hz hSc
    hS'c hr hrS hs hℓ hℓ₀ hl hκ' hκ hJ0 hJ hlam hh hχ0 hχ hn hU hx hxn hε hρ hm hm' ↦ ?_⟩
  have hκ0 : 0 ≤ κ₀ := by linarith [Real.log_nonneg one_le_two]
  have hJ' : ∀ x, ∑ d with x ∈ S d, ε d + ∑ i with x ∈ S' i, c i ≤ J := fun x ↦
    (add_le_add
      (sum_le_sum fun d _ ↦ le_mul_of_one_le_left (h.diag_nonneg d)
        (Real.one_le_exp (mul_nonneg hκ0 (Nat.cast_nonneg _))))
      (sum_le_sum fun i _ ↦ le_mul_of_one_le_left (h.nonneg i)
        (Real.one_le_exp (mul_nonneg hκ0 (Nat.cast_nonneg _))))).trans (hJ x)
  have hT := h.chargeTerms hG hGb hS hr hrS hf.nonempty hh hs lam a
  have hdiag : ∀ j, (∑ d, (Sum.elim (fun v ↦ lam • (a v : ℝ) • G v) Ω : V ⊕ δ → _) d) (b j) =
      ((∑ d, (Sum.elim (fun v j ↦ lam * (a v * q v j)) ω : V ⊕ δ → κ → ℝ) d j : ℝ) : ℂ) • b j :=
    fun j ↦ by simp only [LinearMap.sum_apply, hT.diag, sum_smul, Complex.ofReal_sum]
  obtain ⟨U', hU', -⟩ := (hT.isDiagonalAddTerms.cutoffTerms hdiag
    fun a j ↦ ∀ i, a ∈ s i → f i j ≤ k + m).existsUnique_isGeneratedBy
  have hsum : ∀ X : Module.End ℂ M,
      ∑ d, (Sum.elim (fun v ↦ lam • (a v : ℝ) • G v) Ω : V ⊕ δ → _) d + X =
        lam • ∑ u, (a u : ℝ) • G u + (∑ d, Ω d + X) := fun X ↦ by
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, smul_sum, add_assoc]
  refine IsGeneratedBy.norm_sub_starProjection_sq_le_of_le (R := ρ) (n := n) (g := z * J)
    (t₀ := {i | v ∈ S' i}) hT (fun i i' hi h1 ↦ hi h1.symm) (h.sum_meeting_term_le hz hJ0 hJ')
    (fun i hi j j' hj ↦ h.charge_eq hG hGb hi hj)
    (key h hSc hS'c hl hκ' hκ hJ0 hJ hlam (fun i ↦ (hh i).le_of_notMem) (by
      rw [← hsum]; exact hU') v
        (fun i ↦ monotone_cutoffSpace (f i) (Nat.le_add_right k m) (hx i)) hxn t)
    (by rw [hsum]; exact hU) hU' hχ0 hχ hn (by positivity) hℓ hℓ₀ hx hε hρ hm hm'

end WindowTerms

end LGT

end
