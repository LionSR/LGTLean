/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.States.ThermalState.ClusterNetwork
import LGTLean.States.ThermalState.ProjectedGibbs

/-!
# Thermal states restricted to a conserved local constraint are tensor networks

Let `H = Σ_k h_k` be a Hamiltonian on finitely many finite registers which sit on the vertices of a
finite graph, and let `P` be a projection that commutes with every term and is itself given by a
tensor network on the graph, for example the projection to the configurations which obey a condition
at every vertex. In a lattice gauge theory `P` is the projection to the solutions of Gauss' law, and

`ρ_β = P e^{-βH} / Tr (P e^{-βH})`

is the thermal state of the gauge theory: the state of the system which has gauge-invariant states
only.

**Theorem** (`TNLean.Network.exists_isNetworkOperator_projected_gibbs`). For every `β ≥ 0` and
`0 < ε ≤ 1` there is a density matrix `σ` with `P σ = σ = σ P` and `‖σ - ρ_β‖₁ ≤ ε` which is a
tensor network on the links of the graph. Its bond dimension is at most `b (K ^ l) ^ n`, where `b`
is the bond dimension of `P`, the constant `K` depends on the range of the terms and on the
dimensions of the registers, and

`n ≤ 12 (Δ + 1)² J β + 4`,  `2 ^ l ≤ 8 n N / ε`

for `N` terms of norm at most `J` each of which meets at most `Δ` others. In particular
(`TNLean.Network.exists_isNetworkOperator_projected_gibbs_rpow`) the bond dimension is at most
`(C (1 + β) N / ε) ^ (C (1 + β))` with a constant `C` that does not depend on the size of the
system, on `β` or on `ε`: it is **polynomial in the volume and in the inverse of the error at a
fixed temperature**, in every dimension. There is no assumption on a gap, on the strength of the
terms or on the temperature. The state `σ` commutes with every operator that commutes with `P` and
with the terms of the Hamiltonian, so further symmetries of the terms are preserved.

**The point of the theorem.** Multiplying a network for `e^{-βH}` by the network for `P` does not
suffice, since the error of the former is small relative to `Tr e^{-βH}`, which exceeds
`Tr (P e^{-βH})` by a factor exponential in the volume. The truncated cluster expansion is therefore
compared with the thermal state after compression to the range of `P`
(`LGTLean/States/ThermalState/ProjectedGibbs.lean`), and it is a network before the compression
(`LGTLean/States/ThermalState/ClusterNetwork.lean`).

**Sources.** The cluster expansion and its error bound are those of M. B. Hastings,
arXiv:cond-mat/0508554. Polynomial bond dimension for thermal states of local Hamiltonians without a
constraint is the theorem of A. Molnar, N. Schuch, F. Verstraete and J. I. Cirac, arXiv:1406.2973.
The projected version, with the error relative to the partition function of the range of `P`, is the
library's own. The statements mention no gauge theory; the file moves to TNLean.
-/

open Finset Matrix SimpleGraph ManyBody ClusterExpansion
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

noncomputable section

namespace TNLean.Network

universe u

variable {V E I κ : Type*} {X : I → Type u} [Fintype V] [DecidableEq V] [Nonempty V] [Fintype E]
  [DecidableEq E] [Fintype I] [DecidableEq I] [Fintype κ] [DecidableEq κ] [∀ i, Fintype (X i)]
  [∀ i, DecidableEq (X i)] {tail head : E → V} {pos : I → V} {reg : κ → Finset V}
  {T : κ → Finset I} {Δ q s : ℕ}

/-- **The thermal state restricted to the range of a conserved projection is a tensor network.** Let
the terms of an interaction be Hermitian with norm at most `J ≥ 0` and supported over connected
regions of the graph with the links `E`, with at most `s` sites of dimension at most `q` over each
region, and let every region meet at most `Δ` others; let `N ≥ 1` bound the number of terms. Let the
projection `P ≠ 0` commute with every term and be a network of bond dimension `b`. For every inverse
temperature `β ≥ 0` and `0 < ε ≤ 1` there is a density matrix `σ` on the range of `P` within `ε` of
`P e^{-βH} / Tr (P e^{-βH})` in trace norm, which is a tensor network of bond dimension at most
`b ((2 (Δ + 2)³ q^{2s}) ^ l) ^ n` with `n ≤ 12 (Δ + 1)² J β + 4` and `2 ^ l ≤ 8 n N / ε`; it
commutes with every operator that commutes with `P` and with the terms. -/
theorem exists_isNetworkOperator_projected_gibbs (Φ : Interaction X T)
    (hΦ : ∀ k, (Φ.term k).IsHermitian) {J : ℝ} (hJ0 : 0 ≤ J) (hJ : ∀ k, ‖Φ.term k‖ ≤ J)
    (hT : ∀ k, ∀ i ∈ T k, pos i ∈ reg k)
    (hreg : ∀ k, ((linkGraph tail head).induce (reg k : Set V)).Connected)
    (hΔ : ∀ k, (overlapGraph reg).degree k ≤ Δ) (hq0 : 1 ≤ q) (hq : ∀ i, Fintype.card (X i) ≤ q)
    (hs : ∀ k, #(sitesOver pos (reg k)) ≤ s) {N : ℝ} (hN1 : 1 ≤ N) (hN : Fintype.card κ ≤ N)
    {P : Matrix (Config X) (Config X) ℂ} (hP : IsOrthogonalProjection P) (hP0 : P ≠ 0)
    (hcomm : ∀ k, Commute P (Φ.term k)) {b : ℝ} (hb : IsNetworkOperator tail head pos b P)
    {β : ℝ} (hβ : 0 ≤ β) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ (n l : ℕ) (σ : Matrix (Config X) (Config X) ℂ),
      (n : ℝ) ≤ 12 * (Δ + 1) ^ 2 * J * β + 4 ∧ (2 : ℝ) ^ l ≤ 8 * n * N / ε ∧
      IsNetworkOperator tail head pos (b * ((2 * (Δ + 2) ^ 3 * q ^ (2 * s) : ℝ) ^ l) ^ n) σ ∧
      σ.PosSemidef ∧ σ.trace = 1 ∧ P * σ = σ ∧ σ * P = σ ∧
      (∀ O, Commute O P → (∀ k, Commute O (Φ.term k)) → Commute O σ) ∧
      rectangularTraceNorm (σ - (P * NormedSpace.exp (-(β • Φ.hamiltonian))).trace⁻¹ •
        (P * NormedSpace.exp (-(β • Φ.hamiltonian)))) ≤ ε := by
  -- the number of factors
  let n : ℕ := 2 * (⌈6 * ((Δ : ℝ) + 1) ^ 2 * J * β⌉₊ + 1)
  have hn : 0 < n := by positivity
  have hn2 : Even n := even_two_mul _
  have hn3 : (n : ℝ) = 2 * (⌈6 * ((Δ : ℝ) + 1) ^ 2 * J * β⌉₊ + 1) := by simp [n]
  have hnβ : 12 * ((Δ : ℝ) + 1) ^ 2 * J * β ≤ n := by
    have := Nat.le_ceil (6 * ((Δ : ℝ) + 1) ^ 2 * J * β)
    linarith
  have hnβ' : (n : ℝ) ≤ 12 * (Δ + 1) ^ 2 * J * β + 4 := by
    have := Nat.ceil_lt_add_one (by positivity : 0 ≤ 6 * ((Δ : ℝ) + 1) ^ 2 * J * β)
    linarith
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  -- the size of the clusters
  have hz : 1 ≤ 4 * n * N / ε := by
    rw [le_div_iff₀ hε]
    nlinarith
  obtain ⟨l, hl, hl'⟩ := exists_nat_pow_near hz one_lt_two
  have hl1 : 4 * (n : ℝ) * Fintype.card κ ≤ ε * 2 ^ (l + 1) := by
    rw [div_lt_iff₀ hε] at hl'
    calc 4 * (n : ℝ) * Fintype.card κ ≤ 4 * n * N := by gcongr
      _ ≤ _ := by linarith
  have hl2 : (2 : ℝ) ^ (l + 1) ≤ 8 * n * N / ε := by
    rw [pow_succ]
    calc _ ≤ 4 * n * N / ε * 2 := by gcongr
      _ = _ := by ring
  obtain ⟨h1, h2, h3⟩ := rectangularTraceNorm_projected_sub_le_of_le (overlapGraph reg) hΔ hΦ hJ0
    hJ hP hP0 hcomm hβ hn hn2 hnβ hε1 hl1
  -- the operator
  have hcomm' (O : Matrix (Config X) (Config X) ℂ) (hO : ∀ k, Commute O (Φ.term k)) :
      Commute O (truncatedExp (overlapGraph reg) (fun C ↦ l + 1 < #C) Φ.term (β / n) ^ n) := by
    refine Commute.pow_right ?_ n
    exact (truncatedExp_mul_of_mul_eq _ _ (fun k ↦ (hO k).eq.symm) _).symm
  have h4 (c : ℂ) : c • (P * truncatedExp (overlapGraph reg) (fun C ↦ l + 1 < #C) Φ.term
      (β / n) ^ n) * P = c • (P * truncatedExp (overlapGraph reg) (fun C ↦ l + 1 < #C) Φ.term
      (β / n) ^ n) := by
    rw [Matrix.smul_mul, Matrix.mul_assoc, ← (hcomm' P hcomm).eq, ← Matrix.mul_assoc, hP.2]
  refine ⟨n, l + 1, (P * truncatedExp (overlapGraph reg) (fun C ↦ l + 1 < #C) Φ.term
    (β / n) ^ n).trace⁻¹ • (P * truncatedExp (overlapGraph reg) (fun C ↦ l + 1 < #C) Φ.term
      (β / n) ^ n), hnβ', hl2,
    (hb.mul ((isNetworkOperator_truncatedExp Φ hT hreg hΔ hq0 hq hs _ _).pow n)).smul _,
    h1.smul (inv_nonneg.2 h1.trace_nonneg), ?_, ?_, h4 _, fun O hO hO' ↦ ?_, ?_⟩
  · rw [trace_smul, smul_eq_mul, inv_mul_cancel₀ h2]
  · rw [Matrix.mul_smul, ← Matrix.mul_assoc, hP.2]
  · exact (hO.mul_right (hcomm' O hO')).smul_right _
  · rwa [← neg_sub, ← neg_one_smul ℂ, rectangularTraceNorm_smul, norm_neg, norm_one, one_mul]

/-- The constant of `TNLean.Network.exists_isNetworkOperator_projected_gibbs_rpow`: it depends on
the number `Δ` of the neighbours of a term, on the number `s` of the sites over the region of a term
and their dimension `q`, on the bound `J` of the terms and on the bond dimension `b` of the
projection. -/
def thermalConst (Δ q s : ℕ) (J b : ℝ) : ℝ :=
  (2 * (Δ + 2) ^ 3 * q ^ (2 * s) + 8) * (12 * (Δ + 1) ^ 2 * J + 4) + max b 1

theorem thermalConst_pos (Δ q s : ℕ) {J : ℝ} (hJ : 0 ≤ J) (b : ℝ) : 0 < thermalConst Δ q s J b := by
  have := le_max_right b 1
  unfold thermalConst
  positivity

/-- The bond dimension of `TNLean.Network.exists_isNetworkOperator_projected_gibbs` is a power of
`N / ε`, for `β` fixed. -/
theorem mul_pow_pow_le_rpow_thermalConst {J : ℝ} (hJ : 0 ≤ J) (b : ℝ) {β : ℝ} (hβ : 0 ≤ β) {N ε : ℝ}
    (hN : 1 ≤ N) (hε : 0 < ε) (hε1 : ε ≤ 1) {n l : ℕ}
    (hn : (n : ℝ) ≤ 12 * (Δ + 1) ^ 2 * J * β + 4) (hl : (2 : ℝ) ^ l ≤ 8 * n * N / ε) :
    b * ((2 * (Δ + 2) ^ 3 * q ^ (2 * s) : ℝ) ^ l) ^ n ≤
      (thermalConst Δ q s J b * (1 + β) * N / ε) ^ (thermalConst Δ q s J b * (1 + β)) := by
  set K : ℕ := 2 * (Δ + 2) ^ 3 * q ^ (2 * s) with hK
  have hK' : (2 * (Δ + 2) ^ 3 * q ^ (2 * s) : ℝ) = K := by rw [hK]; push_cast; ring
  set c : ℝ := 12 * (Δ + 1) ^ 2 * J + 4 with hc
  have hc4 : 4 ≤ c := by
    have : 0 ≤ 12 * ((Δ : ℝ) + 1) ^ 2 * J := by positivity
    linarith
  set B : ℝ := max b 1 with hB
  have hB1 : 1 ≤ B := le_max_right b 1
  have hC : thermalConst Δ q s J b = (K + 8) * c + B := by rw [thermalConst, hK']
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  have hn' : (n : ℝ) ≤ c * (1 + β) := by
    have : 0 ≤ 12 * ((Δ : ℝ) + 1) ^ 2 * J := by positivity
    rw [hc]
    nlinarith
  set w : ℝ := thermalConst Δ q s J b * (1 + β) * N / ε with hw
  have h8 : 8 * c ≤ thermalConst Δ q s J b := by rw [hC]; nlinarith
  have hw8 : 8 * n * N / ε ≤ w := by
    rw [hw]
    have h1 : 8 * (n : ℝ) ≤ thermalConst Δ q s J b * (1 + β) :=
      calc 8 * (n : ℝ) ≤ 8 * (c * (1 + β)) := by linarith
        _ = 8 * c * (1 + β) := by ring
        _ ≤ _ := by gcongr
    gcongr
  have hw2 : 2 ≤ w := by
    rw [hw, le_div_iff₀ hε]
    have h1 : 32 ≤ thermalConst Δ q s J b := by linarith
    have h2 : 32 ≤ thermalConst Δ q s J b * (1 + β) := by nlinarith
    have h3 : 32 ≤ thermalConst Δ q s J b * (1 + β) * N := by nlinarith
    linarith
  have hw0 : 0 < w := by linarith
  have h1 : ((K : ℝ) ^ l) ^ n ≤ w ^ ((K : ℝ) * n) := by
    have h2 : (K : ℝ) ≤ 2 ^ K := by exact_mod_cast Nat.lt_two_pow_self.le
    calc ((K : ℝ) ^ l) ^ n ≤ (((2 : ℝ) ^ K) ^ l) ^ n := by gcongr
      _ = ((2 : ℝ) ^ l) ^ (K * n) := by rw [← pow_mul, ← pow_mul, ← pow_mul]; ring_nf
      _ ≤ w ^ (K * n) := by
          gcongr
          exact hl.trans hw8
      _ = _ := by rw [← Real.rpow_natCast]; push_cast; rfl
  have h2 : b ≤ w ^ B := by
    have h3 := one_add_mul_self_le_rpow_one_add (by norm_num : (-1 : ℝ) ≤ 1) hB1
    calc b ≤ B := le_max_left b 1
      _ ≤ (1 + 1) ^ B := by linarith
      _ ≤ w ^ B := Real.rpow_le_rpow (by norm_num) (by linarith) (by linarith)
  rw [hK']
  calc b * ((K : ℝ) ^ l) ^ n ≤ w ^ B * w ^ ((K : ℝ) * n) := by gcongr
    _ = w ^ (B + K * n) := (Real.rpow_add hw0 _ _).symm
    _ ≤ w ^ (thermalConst Δ q s J b * (1 + β)) := by
        refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
        have h3 : (K : ℝ) * n ≤ K * (c * (1 + β)) := by gcongr
        have h4 : B ≤ B * (1 + β) := by nlinarith
        have h5 : 0 ≤ 8 * c * (1 + β) := by positivity
        rw [hC]
        linarith

/-- **The thermal state restricted to the range of a conserved projection is a tensor network of
polynomial bond dimension.** Under the hypotheses of
`TNLean.Network.exists_isNetworkOperator_projected_gibbs`, the bond dimension of the network is at
most `(C (1 + β) N / ε) ^ (C (1 + β))` with the constant
`C = TNLean.Network.thermalConst Δ q s J b`, which does not depend on the number of the vertices, on
the number `N ≥ 1` of the terms, on the inverse temperature `β ≥ 0` or on the error
`0 < ε ≤ 1`. -/
theorem exists_isNetworkOperator_projected_gibbs_rpow (Φ : Interaction X T)
    (hΦ : ∀ k, (Φ.term k).IsHermitian) {J : ℝ} (hJ0 : 0 ≤ J) (hJ : ∀ k, ‖Φ.term k‖ ≤ J)
    (hT : ∀ k, ∀ i ∈ T k, pos i ∈ reg k)
    (hreg : ∀ k, ((linkGraph tail head).induce (reg k : Set V)).Connected)
    (hΔ : ∀ k, (overlapGraph reg).degree k ≤ Δ) (hq0 : 1 ≤ q) (hq : ∀ i, Fintype.card (X i) ≤ q)
    (hs : ∀ k, #(sitesOver pos (reg k)) ≤ s) {N : ℝ} (hN1 : 1 ≤ N) (hN : Fintype.card κ ≤ N)
    {P : Matrix (Config X) (Config X) ℂ} (hP : IsOrthogonalProjection P) (hP0 : P ≠ 0)
    (hcomm : ∀ k, Commute P (Φ.term k)) {b : ℝ} (hb : IsNetworkOperator tail head pos b P)
    {β : ℝ} (hβ : 0 ≤ β) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ σ : Matrix (Config X) (Config X) ℂ,
      IsNetworkOperator tail head pos
        ((thermalConst Δ q s J b * (1 + β) * N / ε) ^ (thermalConst Δ q s J b * (1 + β))) σ ∧
      σ.PosSemidef ∧ σ.trace = 1 ∧ P * σ = σ ∧ σ * P = σ ∧
      (∀ O, Commute O P → (∀ k, Commute O (Φ.term k)) → Commute O σ) ∧
      rectangularTraceNorm (σ - (P * NormedSpace.exp (-(β • Φ.hamiltonian))).trace⁻¹ •
        (P * NormedSpace.exp (-(β • Φ.hamiltonian)))) ≤ ε :=
  let ⟨_, _, σ, hn, hl, h1, h2⟩ := exists_isNetworkOperator_projected_gibbs Φ hΦ hJ0 hJ hT hreg hΔ
    hq0 hq hs hN1 hN hP hP0 hcomm hb hβ hε hε1
  ⟨σ, h1.mono (mul_pow_pow_le_rpow_thermalConst hJ0 b hβ hN1 hε hε1 hn hl), h2⟩

/-! ### Local constraints on the configurations -/

omit [Nonempty V] [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype κ]
  [DecidableEq κ] in
/-- The projection to the configurations which obey a condition is an orthogonal projection. -/
theorem isOrthogonalProjection_diagonal (Q : Config X → Prop) [DecidablePred Q] :
    IsOrthogonalProjection (diagonal fun x ↦ if Q x then (1 : ℂ) else 0) := by
  constructor
  · rw [IsHermitian, diagonal_conjTranspose]
    congr 1
    funext x
    simp only [Pi.star_apply]
    split_ifs <;> simp
  · rw [diagonal_mul_diagonal]
    congr 1
    funext x
    split_ifs <;> simp

omit [Nonempty V] [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype κ]
  [DecidableEq κ] in
/-- The projection to the configurations which obey a condition commutes with every matrix whose
elements between a configuration that obeys the condition and one that does not vanish. -/
theorem commute_diagonal_of_forall {Q : Config X → Prop} [DecidablePred Q]
    {A : Matrix (Config X) (Config X) ℂ} (h : ∀ x y, A x y ≠ 0 → (Q x ↔ Q y)) :
    Commute (diagonal fun x ↦ if Q x then (1 : ℂ) else 0) A := by
  ext x y
  rw [diagonal_mul, mul_diagonal]
  by_cases h1 : A x y = 0
  · simp [h1]
  · by_cases h2 : Q x
    · simp [h2, (h x y h1).1 h2]
    · simp [h2, mt (h x y h1).2 h2]

end TNLean.Network
