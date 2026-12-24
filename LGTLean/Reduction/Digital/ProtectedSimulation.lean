/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Leakage.TotalError
import LGTLean.Reduction.GaussPenaltyWindow
import LGTLean.Rep.Intertwiner

/-!
# Digital simulation of a gauge theory with protected Gauss laws

Let `H = λ Σ_v a_v G_v + Σ_d Ω_d + Σ_i T_i` be the Hamiltonian of a simulator of a lattice gauge
theory, with terms `T_i` that need not be gauge invariant and a linear protection of the Gauss laws
`G_v`, as in `LGTLean.Reduction.GaussPenaltyWindow`: the `G_v` and `Ω_d` are multiplications by
integer and real functions of the configuration, unbounded without a cutoff, and the `T_i` are
bounded. The evolution is simulated with the heights cut off at `k + m` and `N` steps of a product
formula `𝒮` of order `p` over any grouping of the terms. If the part of the exactly evolved state
with `G_v ≠ n₀` has norm at most `η ‖x‖`, that of the simulated state has norm at most
`(η² + ε)^{1/2} ‖x‖` for a cutoff and a number of steps that do not depend on the number of vertices
(`LGT.WindowTerms.norm_sub_starProjection_formula_pow_sq_le_of_le`). With the bound `η` of
`LGT.WindowTerms.exists_linear_protection` this is
`LGT.WindowTerms.exists_linear_protection_formula`. That `η` contains the truncation error of the
whole state, which depends on the logarithm of the volume.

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
private theorem sum_meeting_le {V ν : Type*} [DecidableEq V] [Fintype ν] {S : ν → Finset V}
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
  have h1 := b.repr_apply_eq_mul_of_apply_eq_smul (G v) (fun k ↦ (q v k : ℂ)) (hGb v) (T i (b k)) j
  rw [← mul_apply_eq_comp, h0.eq, mul_apply_eq_comp, hGb, map_smul, map_smul,
    Finsupp.smul_apply, smul_eq_mul] at h1
  exact_mod_cast (mul_right_cancel₀ hj h1).symm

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
  {q : V → κ → ℤ} [Finite ι] [Fintype δ] [Fintype τ] [Fintype K] [DecidableEq K]
  {S : δ → Finset V} {Ω : δ → Module.End ℂ M} {ω : δ → κ → ℝ} {ε : δ → ℝ} {S' : τ → Finset V}
  {T : τ → Module.End ℂ M} {c : τ → ℝ} {f : ι → κ → ℕ} {D : ι → Finset V} {r : δ → Finset τ}
  {s : ι → Finset τ} {k m : ℕ}
  (h : WindowTerms 𝔄 b (fun j ↦ ∀ i, f i j ≤ k + m) S Ω ω ε S' T c)
  (hG : ∀ v, G v ∈ 𝔄.region {v}) (hGb : ∀ v k, G v (b k) = (q v k : ℂ) • b k)
  (hS : ∀ d, (S d).Nonempty)
  (hr : ∀ d, ∀ i ∉ r d, ∀ k j, b.repr (T i (b k)) j ≠ 0 → ω d j = ω d k)
  (hrS : ∀ d, ∀ i ∈ r d, S d ⊆ S' i) (hD : ∀ i, (D i).Nonempty)
  (hf : ∀ i, IsHeight b T (f i) (s i)) (hs : ∀ i, ∀ a ∈ s i, D i ⊆ S' a)
  {z : ℕ} (hz : ∀ i, #(S' i) ≤ z) {J : ℝ} (hJ0 : 0 ≤ J)
  (hJ : ∀ x, ∑ d with x ∈ S d, ε d + ∑ i with x ∈ S' i, c i ≤ J)
  {w : ℝ} (hw0 : 0 ≤ w)
  (hw : ∀ v i j j', (∀ i, f i j ≤ k + m) → (∀ i, f i j' ≤ k + m) → b.repr (T i (b j')) j ≠ 0 →
    |(q v j : ℝ) - q v j'| ≤ w)
  {lam A : ℝ} (hA0 : 0 ≤ A) {a : V → ℤ} (ha : ∀ v, |(a v : ℝ)| ≤ A)

include h hrS hz hJ0 hJ hA0 hw0 hS in
omit [Finite ι] in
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

variable {χ : ℝ} (hχ0 : 0 ≤ χ) (hχ : ∀ i, ∑ a ∈ s i, c a ≤ χ) {n : ℕ}
  (hn : ∀ a, {i | a ∈ s i}.ncard ≤ n) {v : V} {ℓ : τ → ℕ}
  (hℓ : ∀ i i', ¬Disjoint (S' i) (S' i') → ℓ i' ≤ ℓ i + 1) (hℓ₀ : ∀ i, v ∈ S' i → ℓ i = 0)
  (grpD : V ⊕ δ → K) (grp : τ → K) [∀ a, DecidablePred fun j ↦ ∀ i, a ∈ s i → f i j ≤ k + m]
  {W : K → UnitaryFlow ℓ²(κ, ℂ)}
  (hW : ∀ κ, IsGeneratedBy b (W κ)
    (∑ d with grpD d = κ, (Sum.elim (fun v ↦ lam • (a v : ℝ) • G v) Ω : V ⊕ δ → _) d +
      ∑ i with grp i = κ, ChargeTerms.truncatedTerm b T f s (k + m) i))
  {l : List (ℝ × K)} {γ : ℝ} (hγ : 0 ≤ γ) (hl : ∀ k, weight l k ≤ γ) {p : ℕ} (hp : 1 ≤ p)
  (hSp : ∀ A : K → ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ), IsOrder (productFormula A l) (∑ k, A k) p)
  {U : UnitaryFlow ℓ²(κ, ℂ)}
  (hU : IsGeneratedBy b U (lam • ∑ u, (a u : ℝ) • G u + (∑ d, Ω d + ∑ i, T i)))
  {x : ℓ²(κ, ℂ)} (hx : ∀ i, x ∈ cutoffSpace fun j ↦ f i j ≤ k)
  {R : ℕ} {t : ℝ} {N : ℕ} (hN : 0 < N) (hN' : 8 * (z * J) * γ * |t| ≤ N)
include h hG hGb hS hr hrS hD hf hs hz hJ0 hJ hw0 hw hA0 ha hχ0 hχ hn hℓ hℓ₀ hW hγ hl hp hSp hU hx
  hN hN'

/-- **The Gauss law at a vertex in a digital simulation with protection, independent of the
volume.** Let `H = λ Σ_v a_v G_v + Σ_d Ω_d + Σ_i T_i` with terms as in `LGT.WindowTerms`, where a
term `T_i` changes the energy `Ω_d` only if its support contains that of `Ω_d`, and raises the
height `f_j` only if its support contains `D_j`. Let every term act on at most `z` vertices, let the
strength of the terms at a vertex be at most `J`, let `G_v` change by at most `w` under one term
between configurations of heights at most `k + m`, and let `|a_v| ≤ A`. Let the part of
`e^{-itH} x` with `G_v ≠ n₀` have norm at most `η ‖x‖`, for a state `x` of heights at most `k`. Cut
the heights off at `k + m` and let `𝒮` be a product formula of order `p` over any grouping of the
terms. If

* `R ≥ 2(1 + e) z J|t| + log(16 ∑_{i : v ∈ S_i} c_i |t| / ε)`;
* `m ≥ e² χ|t|` and `m ≥ log(16 √n ∑_{ℓ_i < R} c_i |t| / ε)`;
* `N ≥ 8 z J γ |t|` and `N ≥ (2 C |t|^{p+1} / ε)^{1/p}` with
  `C = 2 γ p! (2 z (|λ| A w + 3 J) γ)^p e^{8zJγ|t|} ∑_{i : v ∈ S_i} c_i`,

then the part of `𝒮(t/N)^N x` with `G_v ≠ n₀` has norm at most `(η² + ε)^{1/2} ‖x‖`. -/
theorem norm_sub_starProjection_formula_pow_sq_le_of_le {n₀ : ℤ} {η : ℝ}
    (hη : ‖U t x - (cutoffSpace fun j ↦ q v j = n₀).starProjection (U t x)‖ ≤ η * ‖x‖) {ε' : ℝ}
    (hε : 0 < ε')
    (hR : 2 * (1 + Real.exp 1) * (z * J) * |t| +
      Real.log (16 * (∑ i with v ∈ S' i, c i) * |t| / ε') ≤ R)
    (hm : Real.exp 2 * (χ * |t|) ≤ m)
    (hm' : Real.log (16 * √n * (∑ i with ℓ i < R, c i) * |t| / ε') ≤ m)
    (hNε : (2 * (2 * γ * p ! * (2 * (z * J + z * (|lam| * A * w + 2 * J)) * γ) ^ p *
      Real.exp (8 * (z * J) * γ * |t|) * ∑ i with v ∈ S' i, c i) * |t| ^ (p + 1) / ε') ^
        (1 / (p : ℝ)) ≤ N) :
    ‖(UnitaryFlow.formula W l (t / N) ^ N) x - (cutoffSpace fun j ↦ q v j = n₀).starProjection
        ((UnitaryFlow.formula W l (t / N) ^ N) x)‖ ^ 2 ≤ (η ^ 2 + ε') * ‖x‖ ^ 2 := by
  classical
  have hT := h.chargeTerms hG hGb hS hr hrS hD hf hs lam a
  have hU' : IsGeneratedBy b U
      (∑ d, (Sum.elim (fun v ↦ lam • (a v : ℝ) • G v) Ω : V ⊕ δ → _) d + ∑ i, T i) := by
    rw [Fintype.sum_sum_type]
    simpa only [Sum.elim_inl, Sum.elim_inr, smul_sum, add_assoc] using hU
  refine hU'.norm_sub_starProjection_formula_pow_sq_le_of_le (R := R) (n := n) (g := z * J)
    (t₀ := {i | v ∈ S' i}) (d := Sum.elim (fun _ ↦ |lam| * A * w) fun d ↦ 2 * ε d) hT hχ0 hχ hn
    (fun i i' hi h1 ↦ hi h1.symm) (by positivity) (fun i ↦ ?_) hℓ hℓ₀ ?_ ?_
    (sum_change_le h hS hrS hz hJ0 hJ hw0 hA0) grpD grp hW hγ hl hp hSp hx hN hN'
    (fun i hi j j' hj ↦ h.charge_eq hG hGb hi hj) hη hε hR hm hm' hNε
  · calc _ ≤ ∑ x ∈ S' i, ∑ i' with x ∈ S' i', c i' := by
          refine le_of_eq_of_le ?_ (sum_meeting_le h.nonneg (S' i))
          exact sum_congr (by ext; simp [disjoint_comm]) fun _ _ ↦ rfl
      _ ≤ ∑ x ∈ S' i, J := sum_le_sum fun x _ ↦ by
          have h3 : 0 ≤ ∑ d with x ∈ S d, ε d := sum_nonneg fun d _ ↦ h.diag_nonneg d
          linarith [hJ x]
      _ ≤ z * J := by
          rw [sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hz i)) hJ0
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

variable {κ M V ι : Type*} [AddCommGroup M] [Module ℂ M] [Fintype V] [DecidableEq V] [Fintype ι]
  {𝔄 : LocalNet ℂ V (Module.End ℂ M)} {b : Module.Basis κ ℂ M} {f : ι → κ → ℕ} {D : ι → Finset V}
  {G : V → Module.End ℂ M} {q : V → κ → ℤ} (hf : 𝔄.IsLocalHeight b f D)
  (hG : ∀ v, G v ∈ 𝔄.region {v}) (hGb : ∀ v k, G v (b k) = (q v k : ℂ) • b k) {k m : ℕ} {w : ℤ}
  (hq : ∀ v j j', (∀ i, f i j ≤ k + m) → (∀ i, f i j' ≤ k + m) → |q v j - q v j'| < w)
include hf hG hGb hq

/-- **Digital simulation with a linear protection of the Gauss laws.** Let the heights be localized,
and let the values of every charge lie in an interval of length less than `w` on the configurations
of heights at most `k + m`. For a graph `Γ` whose balls of radius `L - 1` have at most `N₀` vertices
there are integers `1 ≤ a_v ≤ w^{N₀ - 1}` with the following property. Let
`H = λ Σ_v a_v G_v + Σ_d Ω_d + Σ_i T_i` satisfy the assumptions of
`LGT.WindowTerms.exists_linear_protection` and of
`LGT.WindowTerms.norm_sub_starProjection_formula_pow_sq_le_of_le`. Let `x` be a state of heights at
most `k` in which the Gauss law at the vertex `v` has the value `n₀`. Simulate `e^{-itH} x` with the
heights cut off at `k + m` and `N` steps of a product formula of order `p`. For the cutoff and the
number of steps of the latter theorem, the part of the result with `G_v ≠ n₀` has norm at most
`(η² + ε)^{1/2} ‖x‖`, with the error of the protection
`η = 2 ((λ₁ / λ) e^{κ₀ - κ'} + 10 |t| J e^{-κ' (L + 1)}) + 2 ε_m(t)`.

The number `ε_m(t)` is the truncation error of the whole state, which contains the number of
heights. It is small for `m` larger than a multiple of `χ|t|` and of the logarithm of that number;
`w`, and with it the bound of the `a_v`, may grow with `m`. -/
theorem exists_linear_protection_formula (hw : 1 ≤ w) (Γ : SimpleGraph V) {L N₀ : ℕ} (hL : 1 ≤ L)
    (hN₀ : ∀ x, #(graphBall Γ x (L - 1)) ≤ N₀) :
    ∃ a : V → ℤ, (∀ v, 1 ≤ a v ∧ a v ≤ w ^ (N₀ - 1)) ∧
      ∀ {δ τ K : Type*} [Fintype δ] [Fintype τ] [Fintype K] [DecidableEq K] {S : δ → Finset V}
        {Ω : δ → Module.End ℂ M} {ω : δ → κ → ℝ} {ε : δ → ℝ} {S' : τ → Finset V}
        {T : τ → Module.End ℂ M} {c : τ → ℝ} {r : δ → Finset τ} {s : ι → Finset τ}
        [∀ a, DecidablePred fun j ↦ ∀ i, a ∈ s i → f i j ≤ k + m]
        {κ₀ κ' lam J χ : ℝ} {z n : ℕ} {v : V} {ℓ : τ → ℕ} {W : K → UnitaryFlow ℓ²(κ, ℂ)}
        {l : List (ℝ × K)} {γ : ℝ} {p : ℕ} {U : UnitaryFlow ℓ²(κ, ℂ)} {x : ℓ²(κ, ℂ)} {R N : ℕ}
        {t : ℝ} {n₀ : ℤ} {ε' : ℝ},
        WindowTerms 𝔄 b (fun j ↦ ∀ i, f i j ≤ k + m) S Ω ω ε S' T c →
        -- the supports of the terms
        (∀ d, (S d).Nonempty) → (∀ i, (D i).Nonempty) → (∀ i, #(S' i) ≤ z) →
        (∀ d, IsConnectedIn Γ (S d)) → (∀ i, IsConnectedIn Γ (S' i)) →
        (∀ d, ∀ i ∉ r d, ∀ k j, b.repr (T i (b k)) j ≠ 0 → ω d j = ω d k) →
        (∀ d, ∀ i ∈ r d, S d ⊆ S' i) → (∀ i, ∀ a ∈ s i, D i ⊆ S' a) →
        (∀ i i', ¬Disjoint (S' i) (S' i') → ℓ i' ≤ ℓ i + 1) → (∀ i, v ∈ S' i → ℓ i = 0) →
        -- their strength and that of the protection
        0 < lam → Real.log 2 ≤ 2 * κ' → κ' < κ₀ → 0 ≤ J →
        (∀ x, ∑ d with x ∈ S d, Real.exp (κ₀ * #(S d)) * ε d +
          ∑ i with x ∈ S' i, Real.exp (κ₀ * #(S' i)) * c i ≤ J) →
        κ' * (L + 1) / Real.log 2 * energyScale J κ₀ κ' ≤ lam →
        -- the heights
        (∀ i, IsHeight b T (f i) (s i)) → 0 ≤ χ → (∀ i, ∑ a ∈ s i, c a ≤ χ) →
        (∀ a, {i | a ∈ s i}.ncard ≤ n) →
        -- the evolution and the product formula
        IsGeneratedBy b U (lam • ∑ u, (a u : ℝ) • G u + (∑ d, Ω d + ∑ i, T i)) →
        ∀ (grpD : V ⊕ δ → K) (grp : τ → K),
        (∀ κ, IsGeneratedBy b (W κ)
          (∑ d with grpD d = κ, (Sum.elim (fun v ↦ lam • (a v : ℝ) • G v) Ω : V ⊕ δ → _) d +
            ∑ i with grp i = κ, ChargeTerms.truncatedTerm b T f s (k + m) i)) →
        0 ≤ γ → (∀ k, weight l k ≤ γ) → 1 ≤ p →
        (∀ A : K → ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ), IsOrder (productFormula A l) (∑ k, A k) p) →
        -- the initial state
        (∀ i, x ∈ cutoffSpace fun j ↦ f i j ≤ k) → x ∈ cutoffSpace (fun j ↦ q v j = n₀) →
        -- the radius, the cutoff and the number of steps
        0 < N → 8 * (z * J) * γ * |t| ≤ N → 0 < ε' →
        2 * (1 + Real.exp 1) * (z * J) * |t| +
          Real.log (16 * (∑ i with v ∈ S' i, c i) * |t| / ε') ≤ R →
        Real.exp 2 * (χ * |t|) ≤ m →
        Real.log (16 * √n * (∑ i with ℓ i < R, c i) * |t| / ε') ≤ m →
        (2 * (2 * γ * p ! * (2 * (z * J + z * (|lam| * w ^ (N₀ - 1) * w + 2 * J)) * γ) ^ p *
          Real.exp (8 * (z * J) * γ * |t|) * ∑ i with v ∈ S' i, c i) * |t| ^ (p + 1) / ε') ^
            (1 / (p : ℝ)) ≤ N →
        ‖(UnitaryFlow.formula W l (t / N) ^ N) x - (cutoffSpace fun j ↦ q v j = n₀).starProjection
            ((UnitaryFlow.formula W l (t / N) ^ N) x)‖ ^ 2 ≤
          ((2 * (energyScale J κ₀ κ' / lam * Real.exp (κ₀ - κ') +
              10 * |t| * J * Real.exp (-(κ' * (L + 1)))) +
            2 * truncationError (Fintype.card ι) χ m t) ^ 2 + ε') * ‖x‖ ^ 2 := by
  obtain ⟨a, ha, key⟩ := exists_linear_protection hf hG hGb hq hw Γ hL hN₀
  refine ⟨a, ha, fun {δ τ K _ _ _ _ S Ω ω ε S' T c r s _ κ₀ κ' lam J χ z n v ℓ W l γ p U x R N t n₀
    ε'} h hS hD hz hSc hS'c hr hrS hs hℓ hℓ₀ hl hκ' hκ hJ0 hJ hlam hh hχ0 hχ hn hU grpD grp hW hγ
    hwt hp hSp hx hxn hN hN' hε hR hm hm' hNε ↦ ?_⟩
  have hw0 : (0 : ℝ) ≤ w := by exact_mod_cast zero_le_one.trans hw
  have hκ0 : 0 ≤ κ₀ := by linarith [Real.log_nonneg one_le_two]
  have hJ' : ∀ x, ∑ d with x ∈ S d, ε d + ∑ i with x ∈ S' i, c i ≤ J := fun x ↦
    (add_le_add
      (sum_le_sum fun d _ ↦ le_mul_of_one_le_left (h.diag_nonneg d)
        (Real.one_le_exp (mul_nonneg hκ0 (Nat.cast_nonneg _))))
      (sum_le_sum fun i _ ↦ le_mul_of_one_le_left (h.nonneg i)
        (Real.one_le_exp (mul_nonneg hκ0 (Nat.cast_nonneg _))))).trans (hJ x)
  refine h.norm_sub_starProjection_formula_pow_sq_le_of_le hG hGb hS hr hrS hD hh hs hz hJ0 hJ' hw0
    (fun v i j j' hj hj' _ ↦ ?_) (pow_nonneg hw0 _) (fun v ↦ ?_) hχ0 hχ hn hℓ hℓ₀ grpD grp hW hγ
    hwt hp hSp hU hx hN hN' ?_ hε hR hm hm' hNε
  · exact_mod_cast (hq v j j' hj hj').le
  · rw [abs_of_nonneg (by exact_mod_cast zero_le_one.trans (ha v).1)]
    exact_mod_cast (ha v).2
  · exact norm_sub_starProjection_le_of_commutator hxn fun g hg ↦
      key h hSc hS'c hl hκ' hκ hJ0 hJ hlam hh hχ0 hχ hU v hg hx t

end WindowTerms

end LGT

end
