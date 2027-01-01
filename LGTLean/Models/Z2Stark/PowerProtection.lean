/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.QuantumLinkRing.NoncompliantProtection
import LGTLean.Models.Z2Stark.NoResonance
import LGTLean.Reduction.GaussPenaltyPowers

/-!
# Bounded periodic weights that protect for times of any power of `V`, uniformly in the length

For the `ℤ₂` gauge theory with hard-core bosons on a ring or an open chain, let the local
pseudogenerators `W_j` be protected by `V Σ_j c_j (W_j - 1)` with the periodic weights
`c_j = 5^{j mod P}`. The values of `W_j` are `-1`, `1` and `3`, so that two values differ by at most
`4`, and the weights separate the values of the `W_j` on every interval of at most `P` sites. By
`LGT.IsGaussFamily.exists_power_protection` this gives, for `P ≥ q k + 1`, the bound
```
‖τ_t(K) - K‖ ≤ C (V^{1/q} / V + |t| / V^k)
```
for the spectral projections `K` of every `W_j`, on every ring whose length is a multiple of `P` and
on every open chain, where `C` depends only on `k`, `q` and the parameters of the Hamiltonian, **not
on the length** (`LGT.Z2Stark.exists_norm_flow_siteProj_sub_le`). So for every power `k` there are
bounded weights, `c_j ≤ 5^{P - 1}`, that protect every `W_j` for times that are small against `V^k`.
The leaving probability of a state is at most `L` times the square of the right side
(`LGT.Z2Stark.exists_leaving_le_powerWeight`).

The theorem is proved for a family of terms on the bonds of the chain
(`LGT.Z2Stark.exists_norm_flow_sub_le_of_terms`), which covers the errors of arXiv:2203.01338v3 and
of arXiv:2108.02203v2.

By `LGTLean/Models/Z2Stark/TranslationLimit.lean` periodic weights cannot protect all sectors of a
ring for indefinite times, so that no single choice of `P` is good for all powers `k`.

## Main definitions

* `LGT.Z2Stark.powerWeight`, `LGT.Z2Stark.siteProj`.

## Main results

* `LGT.Z2Stark.exists_norm_flow_sub_le_of_terms`.
* `LGT.Z2Stark.exists_norm_flow_siteProj_sub_le`, `LGT.Z2Stark.exists_leaving_le_powerWeight`.
-/

open Finset ManyBody ManyBody.Potential Matrix NormedSpace LGT.PeriodicAverage ProductFormula WithLp
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace LGT

namespace Z2Stark

open QuantumLinkRing Z2Staircase Z2Pseudogenerator

variable {L : ℕ} [NeZero L] {B : Finset (Fin L)}

/-! ### The supports, and the weights on intervals -/

/-- The sites of the term `j`: both sites of the bond for `j ∈ B`, and the site `j` for a link
without hopping. -/
def bondSites (B : Finset (Fin L)) (j : Fin L) : Finset (Fin L) :=
  if j ∈ B then {j, j + 1} else {j}

theorem card_bondSites_le (j : Fin L) : #(bondSites B j) ≤ 2 := by
  rw [bondSites]
  split_ifs
  · exact card_le_two
  · simp

theorem card_mem_bondSites_le (x : Fin L) : #{j | x ∈ bondSites B j} ≤ 2 := by
  refine (card_le_card (t := {x, x - 1}) fun j hj ↦ ?_).trans card_le_two
  have h := (mem_filter.mp hj).2
  rw [bondSites] at h
  split_ifs at h
  · rcases mem_insert.mp h with h | h
    · simp [h]
    · simp [mem_singleton.mp h]
  · simp [mem_singleton.mp h]

/-- The connected regions of the chain. -/
def IsInterval (B : Finset (Fin L)) (Z : Finset (Fin L)) : Prop :=
  IsConnectedIn (supportGraph (bondSites B)) Z

theorem isInterval_bondSites (hL : 2 ≤ L) (j : Fin L) : IsInterval B (bondSites B j) := by
  by_cases h : j ∈ B
  · rw [IsInterval, bondSites, ite_eq_left h]
    refine isConnectedIn_pair ⟨(add_one_ne_self hL j).symm, j, ?_, ?_⟩ <;> simp [bondSites, h]
  · rw [IsInterval, bondSites, ite_eq_right h]
    exact isConnectedIn_singleton _ _

/-- **The number of steps between two sites**: along a walk of length `n` the position changes by
an integer of absolute value at most `n`, modulo `L` on the ring, and exactly on the open chain. -/
private theorem exists_shift {N : ℤ} (hL : 2 ≤ L)
    (hN : N = L ∨ N = 0 ∧ B = openBonds L) {x y : Fin L}
    (w : (supportGraph (bondSites B)).Walk x y) :
    ∃ e : ℤ, |e| ≤ w.length ∧ ((y : ℕ) : ℤ) ≡ (x : ℕ) + e [ZMOD N] := by
  have hstep : ∀ j ∈ B, (((j + 1 : Fin L) : ℕ) : ℤ) ≡ (j : ℕ) + 1 [ZMOD N] := fun j hj ↦ by
    rcases hN with rfl | ⟨rfl, rfl⟩
    · rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < L)]
      push_cast
      exact Int.mod_modEq _ _
    · have h1 := (mem_filter.mp hj).2
      rw [val_add_one h1]
      push_cast
      rfl
  induction w with
  | nil => exact ⟨0, by simp, by simp⟩
  | @cons x z y h w ih =>
    obtain ⟨e, he, he'⟩ := ih
    obtain ⟨hne, j, hx, hz⟩ := supportGraph_adj.mp h
    have h1 : ∃ s : ℤ, |s| ≤ 1 ∧ ((z : ℕ) : ℤ) ≡ (x : ℕ) + s [ZMOD N] := by
      rw [bondSites] at hx hz
      split_ifs at hx hz with hj
      · simp only [mem_insert, mem_singleton] at hx hz
        rcases hx with rfl | rfl <;> rcases hz with rfl | rfl
        · exact absurd rfl hne
        · exact ⟨1, by norm_num, hstep _ hj⟩
        · refine ⟨-1, by norm_num, ?_⟩
          have h2 := (hstep _ hj).symm.add_right (-1)
          simpa using h2
        · exact absurd rfl hne
      · exact absurd ((mem_singleton.mp hx).trans (mem_singleton.mp hz).symm) hne
    obtain ⟨s, hs, hs'⟩ := h1
    refine ⟨s + e, ?_, ?_⟩
    · rw [SimpleGraph.Walk.length_cons]
      push_cast
      have := abs_add_le s e
      linarith
    · have h2 := he'.trans (hs'.add_right e)
      rwa [add_assoc] at h2

/-- **The position modulo `P` is injective on the intervals with at most `P` sites**, on rings whose
length is a multiple of `P` and on open chains. -/
theorem injOn_mod (hL : 2 ≤ L) {P : ℕ} (hB : P ∣ L ∨ B = openBonds L) {Z : Finset (Fin L)}
    (hZ : IsInterval B Z) (hP : #Z ≤ P) : Set.InjOn (fun j : Fin L ↦ (j : ℕ) % P) Z := by
  classical
  intro x hx y hy hxy
  obtain ⟨w, hw⟩ := (hZ ⟨x, hx⟩ ⟨y, hy⟩).exists_isPath
  have h1 : w.length < #Z := by simpa using hw.length_lt
  obtain ⟨N, hN, hPN⟩ : ∃ N : ℤ, (N = L ∨ N = 0 ∧ B = openBonds L) ∧ (P : ℤ) ∣ N := by
    rcases hB with h | h
    · exact ⟨L, Or.inl rfl, by exact_mod_cast h⟩
    · exact ⟨0, Or.inr ⟨rfl, h⟩, dvd_zero _⟩
  obtain ⟨e, he, he'⟩ := exists_shift hL hN
    (w.map (SimpleGraph.Embedding.induce (Z : Set (Fin L))).toHom)
  rw [SimpleGraph.Walk.length_map] at he
  change ((y : ℕ) : ℤ) ≡ (x : ℕ) + e [ZMOD N] at he'
  have h2 : ((x : ℕ) : ℤ) ≡ (y : ℕ) [ZMOD P] := by exact_mod_cast hxy
  have h3 : (P : ℤ) ∣ e := by
    have h4 := (h2.trans (he'.of_dvd hPN)).dvd
    simpa using h4
  have h5 : e = 0 := by
    refine Int.eq_zero_of_abs_lt_dvd h3 (he.trans_lt ?_)
    exact_mod_cast h1.trans_le hP
  rw [h5, add_zero] at he'
  have hx' := x.isLt
  have hy' := y.isLt
  rcases hN with rfl | ⟨rfl, -⟩
  · have h6 : (y : ℕ) ≡ x [MOD L] := by exact_mod_cast he'
    exact Fin.ext (Nat.ModEq.eq_of_lt_of_lt h6 hy' hx').symm
  · rw [Int.modEq_zero_iff] at he'
    exact Fin.ext (by exact_mod_cast he'.symm)

/-- **The weights `c_j = 5^{j mod P}`.** -/
def powerWeight (P : ℕ) (j : Fin L) : ℤ := 5 ^ ((j : ℕ) % P)

/-! ### The protection of a family of terms -/

/-- The spins on which the term `j` acts are the links and sites of `bondSites B j`. -/
theorem site_mem_bondSites {j : Fin L} {x : Fin L ⊕ Fin L}
    (h : x ∈ if j ∈ B then termSupport j else {.inr j}) : x.elim id id ∈ bondSites B j := by
  rw [bondSites]
  split_ifs at h ⊢
  · simp only [termSupport, mem_insert, mem_singleton] at h
    rcases h with rfl | rfl | rfl <;> simp
  · rw [mem_singleton.mp h]
    simp

theorem disjoint_gaussSupport {j u : Fin L} (h1 : u ≠ j) (h2 : u ≠ j + 1) :
    Disjoint (termSupport j) (gaussSupport u) := by
  rw [disjoint_left]
  intro x hx hx'
  simp only [termSupport, gaussSupport, mem_insert, mem_singleton] at hx hx'
  rcases hx with rfl | rfl | rfl
  · simp only [Sum.inl.injEq, reduceCtorEq, or_false] at hx'
    exact h1 hx'.symm
  · simp only [Sum.inr.injEq, reduceCtorEq, false_or] at hx'
    rcases hx' with h | h
    · exact h2 (sub_eq_iff_eq_add.mp h.symm)
    · exact h1 h.symm
  · simp only [Sum.inl.injEq, reduceCtorEq, or_false] at hx'
    exact h2 hx'.symm

/-- The spectrum of the diagonal matrix of an integer function consists of its values. -/
theorem exists_eq_of_mem_spectrum_intDiagonal {C : Type*} [Fintype C] [DecidableEq C] {w : C → ℤ}
    {μ : ℝ}
    (hμ : μ ∈ spectrum ℝ (intDiagonal w)) : ∃ b, (w b : ℝ) = μ := by
  rw [← spectrum.algebraMap_mem_iff ℂ, intDiagonal, spectrum_diagonal] at hμ
  obtain ⟨b, hb⟩ := hμ
  exact ⟨b, Complex.ofReal_injective (by simpa using hb)⟩

/-- **Protection for times of any power of `V`, for terms on the bonds of a chain.** Let `k ≥ 1`,
`q ≥ 2` and `M ≥ 0`. There are `C` and `V₀` such that for every `L ≥ 2`, every period
`P ≥ q k + 1`, and every set `B` of bonds, where `P` divides `L` or `B` is the open chain: let `Y_j`
be self-adjoint terms of norm at most `M`, on the bond `j` for `j ∈ B`, and on the link `j` and
commuting with the charges otherwise; let `w_j` be integer functions on the site `j` and its two
links, whose values differ by at most `4`. Then for every `K` in the algebra generated by `w_v`,
`V ≥ V₀` and `t`,
`‖τ_t(K) - K‖ ≤ C ‖K‖ (V^{1/q} / V + |t| / V^k)` under `V Σ_j 5^{j mod P} w_j + Σ_j Y_j`. -/
theorem exists_norm_flow_sub_le_of_terms {k q : ℕ} (hk : 1 ≤ k) (hq : 2 ≤ q) {M : ℝ} (hM : 0 ≤ M) :
    ∃ C V₀ : ℝ, 0 ≤ C ∧ 1 ≤ V₀ ∧ ∀ {L : ℕ} [NeZero L], 2 ≤ L → ∀ {P : ℕ}, q * k + 1 ≤ P →
      ∀ {B : Finset (Fin L)}, P ∣ L ∨ B = openBonds L →
      ∀ {Y : Fin L → Matrix (Config L) (Config L) ℂ} {w : Fin L → Config L → ℤ},
      (∀ j ∈ B, Y j ∈ (spinNet L).region (termSupport j)) →
      (∀ j ∉ B, Y j ∈ (spinNet L).region {.inr j} ∧ ∀ u, Commute (Y j) (intDiagonal (w u))) →
      (∀ j, IsSelfAdjoint (Y j)) → (∀ j, ‖Y j‖ ≤ M) →
      (∀ u, intDiagonal (w u) ∈ (spinNet L).region (gaussSupport u)) →
      (∀ u b b', |w u b - w u b'| ≤ 4) → ∀ {v : Fin L} {K : Matrix (Config L) (Config L) ℂ},
      K ∈ Algebra.adjoin ℂ {intDiagonal (w v)} → ∀ V, V₀ ≤ V → ∀ t : ℝ,
      ‖flow (V • ∑ u, (powerWeight P u : ℝ) • intDiagonal (w u) + ∑ j, Y j) t K - K‖ ≤
        C * ‖K‖ * (V ^ (1 / q : ℝ) / V + |t| / V ^ k) := by
  obtain ⟨C, V₀, hC, hV₀, h⟩ := IsGaussFamily.exists_power_protection hk hq 2 hM
  refine ⟨C, V₀, hC, hV₀, ?_⟩
  intro L _ hL P hP B hB Y w hY1 hY2 hYs hYM hw hw4 v K hK V hV t
  have hWW : ∀ u u', Commute (intDiagonal (w u)) (intDiagonal (w u')) := fun u u' ↦ by
    rw [commute_iff_eq, intDiagonal, intDiagonal, diagonal_mul_diagonal, diagonal_mul_diagonal]
    simp only [mul_comm]
  -- the terms on disjoint sets of sites commute
  have hYY : ∀ i j, Disjoint (bondSites B i) (bondSites B j) → Commute (Y i) (Y j) := by
    intro i j hd
    have hr : ∀ i, Y i ∈ (spinNet L).region (if i ∈ B then termSupport i else {.inr i}) := by
      intro i
      split_ifs with hi
      · exact hY1 i hi
      · exact (hY2 i hi).1
    refine (spinNet L).commute_of_disjoint ?_ (hr i) (hr j)
    rw [disjoint_left] at hd ⊢
    exact fun x hx hx' ↦ hd (site_mem_bondSites hx) (site_mem_bondSites hx')
  have hYW : ∀ j, ∀ u ∉ bondSites B j, Commute (Y j) (intDiagonal (w u)) := fun j u hu ↦ by
    by_cases hj : j ∈ B
    · rw [bondSites, ite_eq_left hj, mem_insert, mem_singleton, not_or] at hu
      exact (spinNet L).commute_of_disjoint (disjoint_gaussSupport hu.1 hu.2) (hY1 j hj) (hw u)
    · exact (hY2 j hj).2 u
  have hG := isGaussFamily_gaussNet (S := bondSites B) hWW hYY hYW
    (fun u ↦ isSelfAdjoint_intDiagonal _) fun u μ hμ ↦ by
      obtain ⟨b, hb⟩ := exists_eq_of_mem_spectrum_intDiagonal hμ
      exact ⟨_, hb⟩
  refine h hG (T := bondSites B) (h := Y)
    (star_gather (Equiv.refl _) (fun _ ↦ rfl) fun j ↦ (hYs j).star_eq.symm)
    (mem_gaussNet hWW hYY hYW) card_bondSites_le card_mem_bondSites_le hYM
    (P := IsInterval B) (isInterval_bondSites hL) (fun Z₁ Z₂ h1 h2 h3 ↦ h1.union h2 h3)
    (c := powerWeight P) (v := v) (fun Z hZ hv hcard ↦ ?_) ?_ ?_ V hV t
  · refine separates_pow hG.hasIntegerSpectrum (injOn_mod hL hB hZ (hcard.trans hP)) ?_ hv
    intro u _ μ hμ ν hν
    obtain ⟨b, rfl⟩ := exists_eq_of_mem_spectrum_intDiagonal hμ
    obtain ⟨b', rfl⟩ := exists_eq_of_mem_spectrum_intDiagonal hν
    have h1 := hw4 u b b'
    have h2 : |w u b - w u b'| < 5 := by omega
    exact_mod_cast h2
  · exact Algebra.adjoin_le (Set.singleton_subset_iff.mpr (hG.mem_region v)) hK
  · intro X hX
    refine Algebra.commute_of_mem_adjoin_of_forall_mem_commute hK ?_
    rintro _ rfl
    exact hX

/-! ### The operators of the chain -/

section Operators

variable {Z : Finset (Fin L ⊕ Fin L)} {j : Fin L}

omit [NeZero L] in
theorem tauX_mem (h : .inr j ∈ Z) : tauX j ∈ (spinNet L).region Z := by
  have h1 : tauX j = (2 : ℂ) • linkZ j := by
    rw [tauX, linkZ, ← diagonal_smul]
    congr 1
    funext b
    rw [Pi.smul_apply, smul_eq_mul]
    split_ifs <;> norm_num
  rw [h1]
  exact Subalgebra.smul_mem _ (linkZ_mem h) _

omit [NeZero L] in
theorem tauZ_mem (h : .inr j ∈ Z) : tauZ j ∈ (spinNet L).region Z :=
  add_mem (linkMove_mem h _) (linkMove_mem h _)

omit [NeZero L] in
theorem tauPM_mem (h : .inr j ∈ Z) (v : Bool) : tauPM j v ∈ (spinNet L).region Z :=
  Subalgebra.smul_mem _ (add_mem (tauX_mem h)
    (Subalgebra.smul_mem _ (mul_mem (tauZ_mem h) (tauX_mem h)) _)) _

omit [NeZero L] in
theorem number_mem (h : .inl j ∈ Z) : number j ∈ (spinNet L).region Z := by
  have h1 : number j = (1 / 2 : ℂ) • (matterZ j + 1) := by
    rw [number, matterZ, ← diagonal_one, diagonal_add, ← diagonal_smul]
    congr 1
    funext b
    rw [Pi.smul_apply, smul_eq_mul]
    split_ifs <;> norm_num
  rw [h1]
  exact Subalgebra.smul_mem _ (add_mem (matterZ_mem h) (one_mem _)) _

/-- A hopping term and its adjoint are localized on the bond. -/
theorem hopWith_add_mem {X : Matrix (Config L) (Config L) ℂ}
    (hX : X ∈ (spinNet L).region (termSupport j)) (hX' : Xᴴ ∈ (spinNet L).region (termSupport j)) :
    hopWith j X ∈ (spinNet L).region (termSupport j) ∧
      (hopWith j X)ᴴ ∈ (spinNet L).region (termSupport j) := by
  have h1 : ∀ v, matterMove j v ∈ (spinNet L).region (termSupport j) :=
    matterMove_mem (by simp [termSupport])
  have h2 : ∀ v, matterMove (j + 1) v ∈ (spinNet L).region (termSupport j) :=
    matterMove_mem (by simp [termSupport])
  refine ⟨mul_mem (mul_mem (h1 _) hX) (h2 _), ?_⟩
  rw [hopWith, conjTranspose_mul, conjTranspose_mul, conjTranspose_matterMove,
    conjTranspose_matterMove]
  exact mul_mem (h2 _) (mul_mem hX' (h1 _))

omit [NeZero L] in
theorem norm_diagonal_le {f : Config L → ℂ} (hf : ∀ b, ‖f b‖ ≤ 1) :
    ‖(diagonal f : Matrix (Config L) (Config L) ℂ)‖ ≤ 1 := by
  rw [l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr hf

omit [NeZero L] in
theorem norm_tauX_le (j : Fin L) : ‖tauX j‖ ≤ 1 :=
  norm_diagonal_le fun b ↦ by split_ifs <;> simp

omit [NeZero L] in
theorem norm_number_le (j : Fin L) : ‖number j‖ ≤ 1 :=
  norm_diagonal_le fun b ↦ by split_ifs <;> simp

omit [NeZero L] in
theorem norm_tauZ_le (j : Fin L) : ‖tauZ j‖ ≤ 2 :=
  (norm_add_le _ _).trans (by linarith [norm_linkMove_le j true, norm_linkMove_le j false])

omit [NeZero L] in
theorem norm_tauPM_le (j : Fin L) (v : Bool) : ‖tauPM j v‖ ≤ 2 := by
  have h1 : ‖(if v then 1 else -1 : ℂ) • (tauZ j * tauX j)‖ ≤ 2 := by
    rw [norm_smul, show ‖(if v then 1 else -1 : ℂ)‖ = 1 by cases v <;> simp, one_mul]
    refine (norm_mul_le _ _).trans ?_
    nlinarith [norm_tauZ_le j, norm_tauX_le j, norm_nonneg (tauZ j), norm_nonneg (tauX j)]
  rw [tauPM, norm_smul]
  have h2 := norm_add_le (tauX j) ((if v then 1 else -1 : ℂ) • (tauZ j * tauX j))
  have h3 := norm_tauX_le j
  rw [show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
  linarith

theorem norm_hopWith_le (j : Fin L) (X : Matrix (Config L) (Config L) ℂ) :
    ‖hopWith j X‖ ≤ ‖X‖ := by
  rw [hopWith]
  refine (norm_mul_le _ _).trans ?_
  refine (mul_le_of_le_one_right (norm_nonneg _) (norm_matterMove_le _ _)).trans ?_
  exact (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (norm_matterMove_le _ _))

theorem norm_errorHop_le (α₁ α₂ : ℝ) (j : Fin L) : ‖errorHop α₁ α₂ j‖ ≤ 2 * (|α₁| + |α₂|) := by
  have h : ∀ (α : ℝ) v, ‖(α : ℂ) • hopWith j (tauPM j v)‖ ≤ |α| * 2 := fun α v ↦ by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    gcongr
    exact (norm_hopWith_le _ _).trans (norm_tauPM_le _ _)
  refine (norm_add_le _ _).trans ?_
  linarith [h α₁ true, h α₂ false]

theorem errorHop_mem (α₁ α₂ : ℝ) (j : Fin L) :
    errorHop α₁ α₂ j ∈ (spinNet L).region (termSupport j) ∧
      (errorHop α₁ α₂ j)ᴴ ∈ (spinNet L).region (termSupport j) := by
  have h1 : (.inr j : Fin L ⊕ Fin L) ∈ termSupport j := by simp [termSupport]
  have h2 : ∀ v, hopWith j (tauPM j v) ∈ (spinNet L).region (termSupport j) ∧
      (hopWith j (tauPM j v))ᴴ ∈ (spinNet L).region (termSupport j) := fun v ↦
    hopWith_add_mem (tauPM_mem h1 v) (by rw [conjTranspose_tauPM]; exact tauPM_mem h1 _)
  refine ⟨add_mem (Subalgebra.smul_mem _ (h2 _).1 _) (Subalgebra.smul_mem _ (h2 _).1 _), ?_⟩
  rw [errorHop, conjTranspose_add, conjTranspose_smul, conjTranspose_smul]
  exact add_mem (Subalgebra.smul_mem _ (h2 _).2 _) (Subalgebra.smul_mem _ (h2 _).2 _)

end Operators

/-! ### The model of the Stark gauge protection -/

omit [NeZero L] in
/-- A constant in the Hamiltonian does not matter for the evolution of the observables. -/
theorem flow_sub_const (A : Matrix (Config L) (Config L) ℂ) (z : ℂ) (t : ℝ)
    (X : Matrix (Config L) (Config L) ℂ) : flow (A - z • 1) t X = flow A t X := by
  rw [sub_eq_add_neg, ← neg_smul, flow_generator_add]
  all_goals exact (Commute.one_right _).smul_right _

/-- The term of `H₀ + λ H₁` on the bond `j`, with the field of the link `j`. -/
def chainTerm (B : Finset (Fin L)) (p : Couplings) (j : Fin L) : Matrix (Config L) (Config L) ℂ :=
  (if j ∈ B then (p.J : ℂ) • (hopWith j (tauZ j) + (hopWith j (tauZ j))ᴴ) +
    (p.lam : ℂ) • ((errorHop p.α₁ p.α₂ j + hopWith j 1) +
      (errorHop p.α₁ p.α₂ j + hopWith j 1)ᴴ +
        ((p.α₃ : ℂ) • number j - (p.α₄ : ℂ) • number (j + 1) + 1) * tauZ j) else 0) -
    (p.h : ℂ) • tauX j

theorem sum_chainTerm (B : Finset (Fin L)) (p : Couplings) :
    ∑ j, chainTerm B p j = total B p := by
  simp only [chainTerm, sum_sub_distrib, sum_ite_mem, univ_inter, sum_add_distrib, ← smul_sum]
  rw [total, hamiltonian, errorTerm]
  simp only [sum_add_distrib, smul_add, ← smul_sum]
  abel

/-- A bound for the terms that does not depend on the length of the chain. -/
def termBound (p : Couplings) : ℝ :=
  4 * |p.J| + |p.lam| * (4 * (|p.α₁| + |p.α₂|) + 2 + 2 * (|p.α₃| + |p.α₄| + 1)) + |p.h|

theorem norm_chainTerm_le (B : Finset (Fin L)) (p : Couplings) (j : Fin L) :
    ‖chainTerm B p j‖ ≤ termBound p := by
  have hr : ∀ (x : ℝ) (A : Matrix (Config L) (Config L) ℂ), ‖(x : ℂ) • A‖ = |x| * ‖A‖ :=
    fun x A ↦ by rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
  have hs : ∀ (A : Matrix (Config L) (Config L) ℂ), ‖A + Aᴴ‖ ≤ 2 * ‖A‖ := fun A ↦ by
    refine (norm_add_le _ _).trans ?_
    rw [l2_opNorm_conjTranspose]
    linarith
  have h1 : ‖(p.J : ℂ) • (hopWith j (tauZ j) + (hopWith j (tauZ j))ᴴ)‖ ≤ 4 * |p.J| := by
    rw [hr]
    have := (hs _).trans (mul_le_mul_of_nonneg_left
      ((norm_hopWith_le j (tauZ j)).trans (norm_tauZ_le j)) zero_le_two)
    nlinarith [abs_nonneg p.J]
  have h2 : ‖errorHop p.α₁ p.α₂ j + hopWith j 1‖ ≤ 2 * (|p.α₁| + |p.α₂|) + 1 :=
    (norm_add_le _ _).trans (add_le_add (norm_errorHop_le _ _ _)
      ((norm_hopWith_le j 1).trans_eq CStarRing.norm_one))
  have h3 : ‖((p.α₃ : ℂ) • number j - (p.α₄ : ℂ) • number (j + 1) + 1) * tauZ j‖ ≤
      2 * (|p.α₃| + |p.α₄| + 1) := by
    have e1 : ‖(p.α₃ : ℂ) • number j - (p.α₄ : ℂ) • number (j + 1) + 1‖ ≤
        |p.α₃| + |p.α₄| + 1 := by
      refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans ?_)
        CStarRing.norm_one.le)
      rw [hr, hr]
      exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (norm_number_le _))
        (mul_le_of_le_one_right (abs_nonneg _) (norm_number_le _))
    refine (norm_mul_le _ _).trans ?_
    rw [mul_comm 2]
    exact mul_le_mul e1 (norm_tauZ_le j) (norm_nonneg _) (by positivity)
  have h4 : ‖(p.lam : ℂ) • ((errorHop p.α₁ p.α₂ j + hopWith j 1) +
      (errorHop p.α₁ p.α₂ j + hopWith j 1)ᴴ +
        ((p.α₃ : ℂ) • number j - (p.α₄ : ℂ) • number (j + 1) + 1) * tauZ j)‖ ≤
      |p.lam| * (4 * (|p.α₁| + |p.α₂|) + 2 + 2 * (|p.α₃| + |p.α₄| + 1)) := by
    rw [hr]
    gcongr
    refine (norm_add_le _ _).trans ?_
    linarith [hs (errorHop p.α₁ p.α₂ j + hopWith j 1)]
  have h5 : ‖(p.h : ℂ) • tauX j‖ ≤ |p.h| := by
    rw [hr]
    exact mul_le_of_le_one_right (abs_nonneg _) (norm_tauX_le j)
  rw [chainTerm, termBound]
  refine (norm_sub_le _ _).trans (add_le_add ?_ h5)
  split_ifs
  · exact (norm_add_le _ _).trans (add_le_add h1 h4)
  · rw [norm_zero]
    positivity

theorem isSelfAdjoint_chainTerm (B : Finset (Fin L)) (p : Couplings) (j : Fin L) :
    IsSelfAdjoint (chainTerm B p j) := by
  have hs : ∀ (x : ℝ) {A : Matrix (Config L) (Config L) ℂ}, A.IsHermitian →
      ((x : ℂ) • A).IsHermitian := fun x A hA ↦ by
    rw [Matrix.IsHermitian, conjTranspose_smul, hA.eq, Complex.star_def, Complex.conj_ofReal]
  refine Matrix.IsHermitian.sub ?_ (hs _ (isHermitian_tauX j))
  split_ifs
  · refine (hs _ (Matrix.isHermitian_add_transpose_self _)).add (hs _
      ((Matrix.isHermitian_add_transpose_self _).add ?_))
    have h1 := ((hs p.α₃ (isHermitian_number j)).sub (hs p.α₄ (isHermitian_number (j + 1)))).add
      (Matrix.isHermitian_one (n := Config L) (α := ℂ))
    rw [Matrix.IsHermitian, conjTranspose_mul, h1.eq, (isHermitian_tauZ j).eq]
    exact ((((commute_number_tauZ j j).smul_left _).sub_left
      ((commute_number_tauZ (j + 1) j).smul_left _)).add_left (Commute.one_left _)).eq.symm
  · exact Matrix.isHermitian_zero

theorem chainTerm_mem {p : Couplings} {j : Fin L} (hj : j ∈ B) :
    chainTerm B p j ∈ (spinNet L).region (termSupport j) := by
  have h1 : (.inr j : Fin L ⊕ Fin L) ∈ termSupport j := by simp [termSupport]
  have h2 : (.inl j : Fin L ⊕ Fin L) ∈ termSupport j := by simp [termSupport]
  have h3 : (.inl (j + 1) : Fin L ⊕ Fin L) ∈ termSupport j := by simp [termSupport]
  have a1 := hopWith_add_mem (tauZ_mem h1) (by rw [(isHermitian_tauZ j).eq]; exact tauZ_mem h1)
  have a2 := hopWith_add_mem (j := j) (one_mem _) (by rw [conjTranspose_one]; exact one_mem _)
  have a3 := errorHop_mem p.α₁ p.α₂ j
  rw [chainTerm, ite_eq_left hj, conjTranspose_add]
  refine sub_mem (add_mem (Subalgebra.smul_mem _ (add_mem a1.1 a1.2) _) (Subalgebra.smul_mem _
    (add_mem (add_mem (add_mem a3.1 a2.1) (add_mem a3.2 a2.2)) (mul_mem (add_mem (sub_mem
      (Subalgebra.smul_mem _ (number_mem h2) _) (Subalgebra.smul_mem _ (number_mem h3) _))
        (one_mem _)) (tauZ_mem h1))) _)) (Subalgebra.smul_mem _ (tauX_mem h1) _)

theorem intDiagonal_pseudoVal_mem (j : Fin L) :
    intDiagonal (pseudoVal j) ∈ (spinNet L).region (gaussSupport j) := by
  have h : intDiagonal (pseudoVal j) = tauX (j - 1) * tauX j + (2 : ℂ) • number j := by
    rw [intDiagonal, tauX, tauX, number, diagonal_mul_diagonal, ← diagonal_smul, diagonal_add]
    congr 1
    funext b
    rw [pseudoVal, linkPair, Pi.smul_apply, smul_eq_mul]
    cases b.1 (j - 1) <;> cases b.1 j <;> cases b.2 j <;> simp [sgn] <;> norm_num
  rw [h]
  exact add_mem (mul_mem (tauX_mem (by simp [gaussSupport])) (tauX_mem (by simp [gaussSupport])))
    (Subalgebra.smul_mem _ (number_mem (by simp [gaussSupport])) _)

/-- The projection onto the states with `W_j = a`. -/
def siteProj (j : Fin L) (a : ℤ) : Matrix (Config L) (Config L) ℂ :=
  diagonal fun b ↦ if pseudoVal j b = a then 1 else 0

omit [NeZero L] in
/-- The spectral projections of an integer function with the values `-1`, `1`, `3` are polynomials
in it. -/
theorem diagonal_mem_adjoin {w : Config L → ℤ} (hw : ∀ b, w b = -1 ∨ w b = 1 ∨ w b = 3) (a : ℤ) :
    (diagonal fun b ↦ if w b = a then 1 else 0 : Matrix (Config L) (Config L) ℂ) ∈
      Algebra.adjoin ℂ {intDiagonal w} := by
  have h0 := Algebra.subset_adjoin (R := ℂ) (Set.mem_singleton (intDiagonal w))
  have h1 : ∀ x y z : ℂ, z • ((intDiagonal w - x • 1) * (intDiagonal w - y • 1)) ∈
      Algebra.adjoin ℂ {intDiagonal w} := fun x y z ↦ Subalgebra.smul_mem _
    (mul_mem (sub_mem h0 (Subalgebra.smul_mem _ (one_mem _) _))
      (sub_mem h0 (Subalgebra.smul_mem _ (one_mem _) _))) _
  have h2 : ∀ x y z : ℂ, z • ((intDiagonal w - x • 1) * (intDiagonal w - y • 1)) =
      diagonal fun b ↦ z * ((w b - x) * (w b - y)) := fun x y z ↦ by
    rw [intDiagonal, smul_one_eq_diagonal, smul_one_eq_diagonal, diagonal_sub, diagonal_sub,
      diagonal_mul_diagonal, ← diagonal_smul]
    rfl
  simp only [h2] at h1
  by_cases ha : a = -1 ∨ a = 1 ∨ a = 3
  · rcases ha with rfl | rfl | rfl
    · convert h1 1 3 (1 / 8) using 3 with b
      rcases hw b with e | e | e <;> rw [e] <;> norm_num
    · convert h1 (-1) 3 (-1 / 4) using 3 with b
      rcases hw b with e | e | e <;> rw [e] <;> norm_num
    · convert h1 (-1) 1 (1 / 8) using 3 with b
      rcases hw b with e | e | e <;> rw [e] <;> norm_num
  · have h3 : (fun b ↦ if w b = a then 1 else 0 : Config L → ℂ) = fun _ ↦ 0 := by
      funext b
      rw [ite_eq_right]
      rintro rfl
      exact ha (hw b)
    rw [h3, diagonal_zero]
    exact zero_mem _

theorem pseudoVal_cases (j : Fin L) (b : Config L) :
    pseudoVal j b = -1 ∨ pseudoVal j b = 1 ∨ pseudoVal j b = 3 := by
  rw [pseudoVal, linkPair]
  cases b.1 (j - 1) <;> cases b.1 j <;> cases b.2 j <;> simp [sgn]

/-- **Every `W_j` is conserved for times that are small against `V^k`, uniformly in the length.**
For `k ≥ 1`, `q ≥ 2` and the parameters `p` there are `C` and `V₀` such that for the weights
`c_j = 5^{j mod P}` with any period `P ≥ q k + 1`, on every ring whose length `L ≥ 2` is a multiple
of `P` and on every open chain, for all `V ≥ V₀`, all sites `j`, all values `a` and all times `t`,
`‖τ_t(Q) - Q‖ ≤ C (V^{1/q} / V + |t| / V^k)` for the projection `Q` onto `W_j = a`. -/
theorem exists_norm_flow_siteProj_sub_le {k q : ℕ} (hk : 1 ≤ k) (hq : 2 ≤ q) (p : Couplings) :
    ∃ C V₀ : ℝ, 0 ≤ C ∧ 1 ≤ V₀ ∧ ∀ {L : ℕ} [NeZero L], 2 ≤ L → ∀ {P : ℕ}, q * k + 1 ≤ P →
      ∀ {B : Finset (Fin L)}, P ∣ L ∨ B = openBonds L → ∀ (j : Fin L) (a : ℤ) (V : ℝ), V₀ ≤ V →
      ∀ t : ℝ, ‖flow (faulty B (fun j ↦ powerWeight P j) p V) t (siteProj j a) - siteProj j a‖ ≤
        C * (V ^ (1 / q : ℝ) / V + |t| / V ^ k) := by
  obtain ⟨C, V₀, hC, hV₀, h⟩ := exists_norm_flow_sub_le_of_terms hk hq
    (show 0 ≤ termBound p by rw [termBound]; positivity)
  refine ⟨C, V₀, hC, hV₀, fun {L} _ hL {P} hP {B} hB j a V hV t ↦ ?_⟩
  have hV0 : 0 < V := one_pos.trans_le (hV₀.trans hV)
  have h1 := h hL hP hB (Y := chainTerm B p) (w := pseudoVal) (fun j hj ↦ chainTerm_mem hj)
    (fun j hj ↦ ?_) (isSelfAdjoint_chainTerm B p) (norm_chainTerm_le B p) intDiagonal_pseudoVal_mem
    (fun u b b' ↦ ?_) (diagonal_mem_adjoin (pseudoVal_cases j) a) V hV t
  · -- the protection differs from `Σ_j c_j W_j` by a constant
    have h2 : V • ∑ u, (powerWeight P u : ℝ) • intDiagonal (pseudoVal u) + ∑ j, chainTerm B p j -
        ((V * ∑ u : Fin L, (powerWeight P u : ℝ) : ℝ) : ℂ) • 1 =
          faulty B (fun j ↦ powerWeight P j) p V := by
      have h3 : diagonalReal (protection fun j : Fin L ↦ (powerWeight P j : ℝ)) =
          ∑ u, (powerWeight P u : ℝ) • intDiagonal (pseudoVal u) -
            ((∑ u : Fin L, (powerWeight P u : ℝ) : ℝ) : ℂ) • 1 := by
        ext b b'
        rw [Matrix.sub_apply, Matrix.sum_apply, diagonalReal, diagonal_apply, protection]
        simp only [Matrix.smul_apply, intDiagonal, diagonal_apply, Matrix.one_apply]
        split_ifs
        · simp only [mul_sub, mul_one, sum_sub_distrib]
          push_cast
          simp [Complex.real_smul]
        · simp
      rw [faulty, h3, sum_chainTerm, smul_sub, Complex.ofReal_mul, ← smul_smul, Complex.coe_smul V]
      abel
    rw [← h2, flow_sub_const]
    refine h1.trans ?_
    have h4 : ‖siteProj j a‖ ≤ 1 := norm_diagonal_le fun b ↦ by split_ifs <;> simp
    have h5 : 0 ≤ V ^ (1 / q : ℝ) / V + |t| / V ^ k := by positivity
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hC h4) h5
  · have h2 : chainTerm B p j = -((p.h : ℂ) • tauX j) := by
      rw [chainTerm, ite_eq_right hj, zero_sub]
    rw [h2]
    refine ⟨neg_mem (Subalgebra.smul_mem _ (tauX_mem (mem_singleton_self _)) _), fun u ↦ ?_⟩
    refine ((Commute.smul_left ?_ _).neg_left)
    rw [commute_iff_eq, tauX, intDiagonal, diagonal_mul_diagonal, diagonal_mul_diagonal]
    simp only [mul_comm]
  · rcases pseudoVal_cases u b with e | e | e <;> rcases pseudoVal_cases u b' with e' | e' | e' <;>
      rw [e, e'] <;> norm_num

/-- **The leaving probability for times that are small against `V^k`**: with the constants and
weights of `exists_norm_flow_siteProj_sub_le` the leaving probability of every state `ψ` is at most
`L (C (V^{1/q} / V + |t| / V^k))² ‖ψ‖²`, with `C` independent of `L`. -/
theorem exists_leaving_le_powerWeight {k q : ℕ} (hk : 1 ≤ k) (hq : 2 ≤ q) (p : Couplings) :
    ∃ C V₀ : ℝ, 0 ≤ C ∧ 1 ≤ V₀ ∧ ∀ {L : ℕ} [NeZero L], 2 ≤ L → ∀ {P : ℕ}, q * k + 1 ≤ P →
      ∀ {B : Finset (Fin L)}, P ∣ L ∨ B = openBonds L → ∀ (V : ℝ), V₀ ≤ V →
      ∀ (ψ : Config L → ℂ) (t : ℝ), leaving (faulty B (fun j ↦ powerWeight P j) p V) ψ t ≤
        L * (C * (V ^ (1 / q : ℝ) / V + |t| / V ^ k)) ^ 2 * ‖toLp 2 ψ‖ ^ 2 := by
  obtain ⟨C, V₀, hC, hV₀, h⟩ := exists_norm_flow_siteProj_sub_le hk hq p
  refine ⟨C, V₀, hC, hV₀, fun {L} _ hL {P} hP' {B} hB V hV ψ t ↦ ?_⟩
  have hV0 : 0 < V := one_pos.trans_le (hV₀.trans hV)
  set H := faulty B (fun j ↦ (powerWeight P j : ℝ)) p V
  have hH : H.IsHermitian := by
    refine (isHermitian_total B p).add ?_
    rw [Matrix.IsHermitian, conjTranspose_smul, (isHermitian_diagonalReal _).eq, star_trivial]
  set ε := C * (V ^ (1 / q : ℝ) / V + |t| / V ^ k)
  rw [← sum_norm_sectorPart ψ, leaving, mul_sum]
  refine sum_le_sum fun w _ ↦ ?_
  set χ := sectorPart w ψ with hχ
  set φ := exp ((-t) • (Complex.I • H)) *ᵥ χ
  -- one site at a time
  have h1 : ∀ j, ∑ b : Config L, (if pseudoVal j b = w j then (0 : ℝ) else ‖φ b‖ ^ 2) ≤
      ε ^ 2 * ‖toLp 2 χ‖ ^ 2 := fun j ↦ by
    have hP : siteProj j (w j) *ᵥ χ = χ := by
      funext b
      rw [siteProj, mulVec_diagonal, hχ, sectorPart]
      split_ifs with e1 e2 e2
      · simp
      · simp
      · exact absurd (congrFun e2 j) e1
      · simp
    have h2 := (norm_evolved_sub_le hH hP t).trans
      (mul_le_mul_of_nonneg_right (h hL hP' hB j (w j) V hV t) (norm_nonneg _))
    have h3 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    rw [mul_pow] at h3
    refine le_trans (le_of_eq ?_) h3
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (sum_nonneg fun b _ ↦ sq_nonneg _)]
    refine sum_congr rfl fun b _ ↦ ?_
    simp only [Pi.sub_apply, siteProj, mulVec_diagonal]
    split_ifs <;> simp [φ]
  calc _ ≤ ∑ b : Config L, ∑ j, (if pseudoVal j b = w j then (0 : ℝ) else ‖φ b‖ ^ 2) := by
        refine sum_le_sum fun b _ ↦ ?_
        have h0 : ∀ j ∈ univ, 0 ≤ (if pseudoVal j b = w j then (0 : ℝ) else ‖φ b‖ ^ 2) :=
          fun j _ ↦ by split_ifs <;> positivity
        split_ifs with e
        · exact sum_nonneg h0
        · obtain ⟨j, hj⟩ := Function.ne_iff.mp e
          refine le_trans (le_of_eq ?_) (single_le_sum h0 (mem_univ j))
          rw [ite_eq_right hj]
    _ = ∑ j, ∑ b : Config L, (if pseudoVal j b = w j then (0 : ℝ) else ‖φ b‖ ^ 2) := sum_comm
    _ ≤ ∑ _j : Fin L, ε ^ 2 * ‖toLp 2 χ‖ ^ 2 := sum_le_sum fun j _ ↦ h1 j
    _ = _ := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

end Z2Stark

end LGT

end
