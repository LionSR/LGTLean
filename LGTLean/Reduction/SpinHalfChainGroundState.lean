/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.PositiveFamily
import LGTLean.Reduction.SpinHalfChainFock
import LGTLean.Reduction.SpinHalfChainPaths

/-!
# The unique ground state of a chain of fermions of spin one half

Fermions with two components on a chain hop between neighbouring vertices, with amplitudes `t_k`
that do not vanish on an interval of links and vanish outside, and the rest `A` of the Hamiltonian
is diagonal in the states of the paths of spins. In every sector without total charge, with a given
number of fermions and with given numbers at the vertices outside the interval, at most one at each
end, the lowest state is unique, is separated by a gap, and has a nonzero overlap with the states of
all paths (`LGT.SpinHalfChain.exists_unique_groundState`). There is no assumption about the size of
`A` or about the signs and phases of the amplitudes.

The statements mention no gauge theory; the file moves to QICLean.
-/

open ManyBody
open scoped ComplexConjugate ComplexOrder

namespace LGT

namespace SpinHalfChain

noncomputable section

variable {F V κ : Type*} [AddCommGroup F] [Module ℂ F] {cd c : V → Fin 2 → Module.End ℂ F} {Ω : F}
  {e : ℕ → V} {N : ℕ} {b : Module.Basis κ ℂ F}

/-- The number of fermions of a vertex. -/
def siteNumber (cd c : V → Fin 2 → Module.End ℂ F) (v : V) : Module.End ℂ F :=
  cd v 0 * c v 0 + cd v 1 * c v 1

/-- The hop from `v` to `u`. -/
def fermionHop (cd c : V → Fin 2 → Module.End ℂ F) (u v : V) : Module.End ℂ F :=
  cd u 0 * c v 0 + cd u 1 * c v 1

/-- The square of the charge of the first `n` vertices. -/
def chargeSquare (cd c : V → Fin 2 → Module.End ℂ F) (e : ℕ → V) (n : ℕ) : Module.End ℂ F :=
  casimir (fun v ↦ cd v 0) (fun v ↦ cd v 1) (fun v ↦ c v 0) (fun v ↦ c v 1) e n

/-- The hopping terms with the amplitudes `t`. -/
def hopping (cd c : V → Fin 2 → Module.End ℂ F) (e : ℕ → V) (N : ℕ) (t : ℕ → ℂ) :
    Module.End ℂ F :=
  ∑ k ∈ Finset.range (N - 1), (t k • fermionHop cd c (e k) (e (k + 1)) +
    conj (t k) • fermionHop cd c (e (k + 1)) (e k))

/-- **The sector** without total charge, with `K` fermions and with `ν k` fermions at the vertices
`k` outside the interval from `l` to `r`. -/
def chargeSector (cd c : V → Fin 2 → Module.End ℂ F) (e : ℕ → V) (N l r K : ℕ) (ν : ℕ → ℕ) :
    Submodule ℂ F where
  carrier := {χ | partialSum e (raise (fun v ↦ cd v 0) fun v ↦ c v 1) N χ = 0 ∧
    partialSum e (lower (fun v ↦ cd v 1) fun v ↦ c v 0) N χ = 0 ∧
    partialSum e (weight (fun v ↦ cd v 0) (fun v ↦ cd v 1) (fun v ↦ c v 0) fun v ↦ c v 1) N χ = 0 ∧
    ∑ k ∈ Finset.range N, siteNumber cd c (e k) χ = (K : ℂ) • χ ∧
    ∀ k < N, k < l ∨ r < k → siteNumber cd c (e k) χ = (ν k : ℂ) • χ}
  zero_mem' := by simp
  add_mem' := by
    rintro χ χ' ⟨h1, h2, h3, h4, h5⟩ ⟨g1, g2, g3, g4, g5⟩
    refine ⟨by rw [map_add, h1, g1, add_zero], by rw [map_add, h2, g2, add_zero],
      by rw [map_add, h3, g3, add_zero], ?_, fun k hk hk' ↦ by
        rw [map_add, h5 k hk hk', g5 k hk hk', smul_add]⟩
    simp only [map_add, Finset.sum_add_distrib, h4, g4, smul_add]
  smul_mem' := by
    rintro z χ ⟨h1, h2, h3, h4, h5⟩
    refine ⟨by rw [map_smul, h1, smul_zero], by rw [map_smul, h2, smul_zero],
      by rw [map_smul, h3, smul_zero], ?_, fun k hk hk' ↦ by
        rw [map_smul, h5 k hk hk', smul_comm]⟩
    simp only [map_smul, ← Finset.smul_sum, h4]
    rw [smul_comm]

section

variable (hb : ∀ v a, IsAdjoint b (c v a) (cd v a))
include hb

theorem isAdjoint_fermionHop (u v : V) : IsAdjoint b (fermionHop cd c u v) (fermionHop cd c v u) :=
  ((hb u 0).symm.mul (hb v 0)).add ((hb u 1).symm.mul (hb v 1))

theorem isAdjoint_siteNumber (v : V) : IsAdjoint b (siteNumber cd c v) (siteNumber cd c v) :=
  isAdjoint_fermionHop hb v v

theorem isAdjoint_chargeSquare (n : ℕ) :
    IsAdjoint b (chargeSquare cd c e n) (chargeSquare cd c e n) := by
  have h1 : IsAdjoint b (partialSum e (raise (fun v ↦ cd v 0) fun v ↦ c v 1) n)
      (partialSum e (lower (fun v ↦ cd v 1) fun v ↦ c v 0) n) :=
    IsAdjoint.sum _ fun k _ ↦ (hb (e k) 0).symm.mul (hb (e k) 1)
  have h2 : IsAdjoint b
      (partialSum e (weight (fun v ↦ cd v 0) (fun v ↦ cd v 1) (fun v ↦ c v 0) fun v ↦ c v 1) n)
      (partialSum e (weight (fun v ↦ cd v 0) (fun v ↦ cd v 1) (fun v ↦ c v 0) fun v ↦ c v 1) n) :=
    IsAdjoint.sum _ fun k _ ↦ by
      have h3 := ((hb (e k) 0).symm.mul (hb (e k) 0)).add
        (((hb (e k) 1).symm.mul (hb (e k) 1)).smul (-1))
      simpa [weight, sub_eq_add_neg] using h3
  have h3 := (((h1.mul h1.symm).add (h1.symm.mul h1)).smul (1 / 2)).add ((h2.mul h2).smul (1 / 4))
  simpa [chargeSquare, casimir] using h3

/-- The hopping terms are self-adjoint. -/
theorem isAdjoint_hopping (t : ℕ → ℂ) : IsAdjoint b (hopping cd c e N t) (hopping cd c e N t) := by
  refine IsAdjoint.sum _ fun k _ ↦ ?_
  have h1 := ((isAdjoint_fermionHop hb (e k) (e (k + 1))).smul (t k)).add
    ((isAdjoint_fermionHop hb (e (k + 1)) (e k)).smul (conj (t k)))
  rw [add_comm (star (t k) • _)] at h1
  simpa using h1

variable (h : IsFermion cd c Ω) (he : Set.InjOn e (Set.Iio N))
include h he

/-- **The states of different paths are orthogonal.** -/
theorem basisInner_pathState_of_ne {s s' : ℕ → Site} (hs : IsPath N s) (hs' : IsPath N s')
    (hne : s ≠ s') : basisInner b (pathState cd Ω e N s) (pathState cd Ω e N s') = 0 := by
  by_contra h0
  have h1 : ∀ k < N, (s k).number = (s' k).number := fun k hk ↦ by
    by_contra h2
    refine h0 ((isAdjoint_siteNumber hb (e k)).basisInner_eq_zero (α := (s k).number)
      (β := (s' k).number) ?_ ?_ (by exact_mod_cast h2))
    · exact_mod_cast number_pathState h he s hk
    · exact_mod_cast number_pathState h he s' hk
  have h2 : ∀ k ≤ N, spin s k = spin s' k := fun k hk ↦ by
    by_contra h2
    have g1 : (0 : ℝ) ≤ spin s k := by exact_mod_cast hs.nonneg k hk
    have g2 : (0 : ℝ) ≤ spin s' k := by exact_mod_cast hs'.nonneg k hk
    refine h0 ((isAdjoint_chargeSquare (e := e) hb k).basisInner_eq_zero
      (α := spin s k / 2 * (spin s k / 2 + 1)) (β := spin s' k / 2 * (spin s' k / 2 + 1)) ?_ ?_
      fun h3 ↦ h2 ?_)
    · exact_mod_cast casimir_pathState h he s hk
    · exact_mod_cast casimir_pathState h he s' hk
    · have h4 : ((spin s k : ℝ) - spin s' k) * (spin s k + spin s' k + 2) = 0 := by linarith
      have h5 := (mul_eq_zero.1 h4).resolve_right (by linarith)
      exact_mod_cast sub_eq_zero.1 h5
  refine hne (funext fun v ↦ ?_)
  rcases Nat.lt_or_ge v N with hv | hv
  · have h3 := h2 (v + 1) hv
    rw [spin_succ, spin_succ, h2 v hv.le] at h3
    have h4 := h1 v hv
    cases ha : s v <;> cases hb' : s' v <;>
      simp only [ha, hb', Site.number, Site.step, reduceCtorEq] at h3 h4 ⊢ <;> omega
  · rw [hs.empty v hv, hs'.empty v hv]

/-- The states of paths have nonnegative inner products. -/
theorem basisInner_pathState_nonneg {s s' : ℕ → Site} (hs : IsPath N s)
    (hs' : ∀ v, N ≤ v → s' v = .empty) (hs'' : spin s' N = 0) :
    0 ≤ basisInner b (pathState cd Ω e N s) (pathState cd Ω e N s') := by
  by_cases h1 : ∀ k ≤ N, 0 ≤ spin s' k
  · rcases eq_or_ne s s' with rfl | hne
    · exact basisInner_self_nonneg b _
    · exact (basisInner_pathState_of_ne hb h he hs ⟨hs', h1, hs''⟩ hne).ge
  · push Not at h1
    obtain ⟨k, hk, hk'⟩ := h1
    rw [pathState_eq_zero h hk hk', map_zero]

/-- **The matrix elements of the hop between the states of paths.** -/
theorem basisInner_hop {s s' : ℕ → Site} (hs : IsPath N s) (hs' : IsPath N s') {k : ℕ}
    (hk : k + 2 ≤ N) :
    0 ≤ basisInner b (pathState cd Ω e N s')
        (fermionHop cd c (e k) (e (k + 1)) (pathState cd Ω e N s)) ∧
      (basisInner b (pathState cd Ω e N s')
        (fermionHop cd c (e k) (e (k + 1)) (pathState cd Ω e N s)) ≠ 0 ↔
          ∃ a a', coef (spin s k) (s k) (s (k + 1)) a a' ≠ 0 ∧ s' = replace s k a a') := by
  have h0 := hs.nonneg k (by omega)
  have h1 : basisInner b (pathState cd Ω e N s')
      (fermionHop cd c (e k) (e (k + 1)) (pathState cd Ω e N s)) =
      ∑ a, ∑ a', (coef (spin s k) (s k) (s (k + 1)) a a' : ℂ) *
        basisInner b (pathState cd Ω e N s') (pathState cd Ω e N (replace s k a a')) := by
    rw [fermionHop, hop_pathState h he s hk h0]
    simp only [map_sum, map_smul, smul_eq_mul]
  have h2 : ∀ a a', coef (spin s k) (s k) (s (k + 1)) a a' ≠ 0 →
      0 ≤ basisInner b (pathState cd Ω e N s') (pathState cd Ω e N (replace s k a a')) :=
    fun a a' ha ↦ basisInner_pathState_nonneg hb h he hs'
      (fun v hv ↦ by rw [replace_of_ne (by omega) (by omega), hs.empty v hv])
      (by rw [spin_replace_of_lt (by omega) (step_add_step ha), hs.last])
  have h3 : ∀ a a', (0 : ℂ) ≤ (coef (spin s k) (s k) (s (k + 1)) a a' : ℂ) *
      basisInner b (pathState cd Ω e N s') (pathState cd Ω e N (replace s k a a')) := fun a a' ↦ by
    rcases eq_or_ne (coef (spin s k) (s k) (s (k + 1)) a a') 0 with ha | ha
    · rw [ha, Complex.ofReal_zero, zero_mul]
    · exact mul_nonneg (Complex.zero_le_real.2 (coef_nonneg h0 _ _ _ _)) (h2 a a' ha)
  rw [h1]
  refine ⟨Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun a' _ ↦ h3 a a', ?_⟩
  rw [ne_eq, Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦ Finset.sum_nonneg fun a' _ ↦ h3 a a']
  simp only [Finset.sum_eq_zero_iff_of_nonneg fun a' _ ↦ h3 _ a', Finset.mem_univ, forall_const,
    not_forall]
  refine exists_congr fun a ↦ exists_congr fun a' ↦ ?_
  rw [← ne_eq, mul_ne_zero_iff, Complex.ofReal_ne_zero]
  refine and_congr_right fun ha ↦ ⟨fun h4 ↦ ?_, fun h4 ↦ ?_⟩
  · by_contra hne
    by_cases h5 : ∀ j ≤ N, 0 ≤ spin (replace s k a a') j
    · exact h4 (basisInner_pathState_of_ne hb h he hs' ⟨fun v hv ↦ by
        rw [replace_of_ne (by omega) (by omega), hs.empty v hv], h5, by
          rw [spin_replace_of_lt (by omega) (step_add_step ha), hs.last]⟩ hne)
    · push Not at h5
      obtain ⟨j, hj, hj'⟩ := h5
      exact h4 (by rw [pathState_eq_zero h hj hj', map_zero])
  · rw [← h4, ne_eq, basisInner_self_eq_zero_iff]
    exact pathState_ne_zero h he hs'.last hs'.nonneg

end

/-! ### The sector -/

section

variable (h : IsFermion cd c Ω)
include h

/-- **A one-body operator of the vertex `w` and a hop.** -/
theorem oneBody_mul_hop [DecidableEq V] (w u v : V) (a a' s : Fin 2) :
    cd w a * c w a' * (cd u s * c v s) = cd u s * c v s * (cd w a * c w a') +
      ((if w = u ∧ a' = s then cd w a * c v s else 0) -
        if v = w ∧ s = a then cd u s * c w a' else 0) := by
  have key : ∀ u v a a', c u a * cd v a' = (if u = v ∧ a = a' then 1 else 0) - cd v a' * c u a :=
    fun u v a a' ↦ by
      split_ifs with h1
      · obtain ⟨rfl, rfl⟩ := h1
        exact h.c_cd_self _ _
      · rw [zero_sub]
        exact h.c_cd _ _ _ _ (by tauto)
  have e1 : cd w a * c w a' * (cd u s * c v s) =
      cd w a * (if w = u ∧ a' = s then 1 else 0) * c v s - cd w a * cd u s * (c w a' * c v s) := by
    calc _ = cd w a * (c w a' * cd u s) * c v s := by noncomm_ring
      _ = _ := by rw [key]; noncomm_ring
  have e2 : cd u s * c v s * (cd w a * c w a') =
      cd u s * (if v = w ∧ s = a then 1 else 0) * c w a' - cd w a * cd u s * (c w a' * c v s) := by
    calc _ = cd u s * (c v s * cd w a) * c w a' := by noncomm_ring
      _ = cd u s * (if v = w ∧ s = a then 1 else 0) * c w a' -
          cd u s * cd w a * (c v s * c w a') := by rw [key]; noncomm_ring
      _ = _ := by rw [h.cd_cd u w, h.c_c v w]; noncomm_ring
  rw [e1, e2]
  split_ifs <;> noncomm_ring

/-- A one-body operator of one vertex commutes with a hop between other vertices. -/
theorem commute_oneBody_hop {w u v : V} (hu : w ≠ u) (hv : w ≠ v) (a a' : Fin 2) :
    cd w a * c w a' * fermionHop cd c u v = fermionHop cd c u v * (cd w a * c w a') := by
  classical
  rw [fermionHop, mul_add, add_mul, oneBody_mul_hop h, oneBody_mul_hop h]
  simp [hu, hv.symm]

/-- **The total charges and the total number commute with the hops.** -/
theorem commute_sum_oneBody_hop {m n : ℕ} (he : Set.InjOn e (Set.Iio N)) (hm : m < N) (hn : n < N)
    (a a' : Fin 2) :
    (∑ k ∈ Finset.range N, cd (e k) a * c (e k) a') * fermionHop cd c (e m) (e n) =
      fermionHop cd c (e m) (e n) * ∑ k ∈ Finset.range N, cd (e k) a * c (e k) a' := by
  classical
  have h1 : ∀ k ∈ Finset.range N, cd (e k) a * c (e k) a' * fermionHop cd c (e m) (e n) =
      fermionHop cd c (e m) (e n) * (cd (e k) a * c (e k) a') +
        ((if k = m then cd (e m) a * c (e n) a' else 0) -
          if k = n then cd (e m) a * c (e n) a' else 0) := fun k hk ↦ by
    have hk := Finset.mem_range.1 hk
    have i1 : e k = e m ↔ k = m := ⟨fun h' ↦ he hk hm h', fun h' ↦ h' ▸ rfl⟩
    have i2 : e n = e k ↔ k = n := ⟨fun h' ↦ (he hn hk h').symm, fun h' ↦ h' ▸ rfl⟩
    rw [fermionHop, mul_add, add_mul, oneBody_mul_hop h, oneBody_mul_hop h]
    simp only [i1, i2]
    rcases eq_or_ne k m with rfl | hkm <;> rcases eq_or_ne k n with rfl | hkn <;>
      fin_cases a <;> fin_cases a' <;> simp_all <;> abel
  rw [Finset.sum_mul, Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.mul_sum]
  simp [hm, hn]

end

/-- The paths of the sector `LGT.SpinHalfChain.chargeSector`. -/
def sectorPaths (N l r K : ℕ) (ν : ℕ → ℕ) : Set (ℕ → Site) :=
  {s | IsPath N s ∧ total N s = K ∧ ∀ k < N, k < l ∨ r < k → (s k).number = ν k}

/-- With at most one vertex outside the interval at each end the numbers of fermions determine the
vertices. -/
theorem sectorPaths_eq {l r K : ℕ} {ν : ℕ → ℕ} (hl : l ≤ 1) (hr : N ≤ r + 2) {s₀ : ℕ → Site}
    (hs₀ : s₀ ∈ sectorPaths N l r K ν) : sectorPaths N l r K ν = pathSet N l r K s₀ := by
  ext s
  refine and_congr_right fun hs ↦ and_congr_right fun _ ↦
    ⟨fun h1 k hk hk' ↦ ?_, fun h1 k hk hk' ↦ ?_⟩
  · have h2 := (h1 k hk hk').trans (hs₀.2.2 k hk hk').symm
    have key : ∀ s : ℕ → Site, IsPath N s → (k < l → s k ≠ .down) ∧ (r < k → s k ≠ .up) :=
      fun s hs ↦ by
        refine ⟨fun h3 h4 ↦ ?_, fun h3 h4 ↦ ?_⟩
        · obtain rfl : k = 0 := by omega
          have h5 := hs.nonneg 1 (by omega)
          rw [spin_succ, h4] at h5
          simp [spin, Site.step] at h5
        · have h5 := hs.nonneg k hk.le
          have h6 := hs.last
          obtain rfl : N = k + 1 := by omega
          rw [spin_succ, h4] at h6
          simp only [Site.step] at h6
          omega
    have k1 := key s hs
    have k2 := key s₀ hs₀.1
    cases ha : s k <;> cases hb : s₀ k <;>
      simp only [ha, hb, Site.number, ne_eq, reduceCtorEq, not_false_eq_true, not_true_eq_false,
        imp_false, implies_true] at h2 k1 k2 ⊢ <;> omega
  · rw [h1 k hk hk']
    exact hs₀.2.2 k hk hk'

section

variable (hb : ∀ v a, IsAdjoint b (c v a) (cd v a)) (h : IsFermion cd c Ω)
  (he : Set.InjOn e (Set.Iio N))
include h he

theorem siteNumber_pathState (s : ℕ → Site) {k : ℕ} (hk : k < N) :
    siteNumber cd c (e k) (pathState cd Ω e N s) =
      ((s k).number : ℂ) • pathState cd Ω e N s :=
  number_pathState h he s hk

theorem pathState_mem_sector {l r K : ℕ} {ν : ℕ → ℕ} {s : ℕ → Site}
    (hs : s ∈ sectorPaths N l r K ν) :
    pathState cd Ω e N s ∈ chargeSector cd c e N l r K ν := by
  obtain ⟨h1, h2, h3⟩ := charge_pathState h he hs.1.last
  refine ⟨h1, h2, h3, ?_, fun k hk hk' ↦ ?_⟩
  · rw [Finset.sum_congr rfl fun k hk ↦ siteNumber_pathState h he s (Finset.mem_range.1 hk),
      ← Finset.sum_smul, ← hs.2.1, total, Nat.cast_sum]
  · rw [siteNumber_pathState h he s hk, hs.2.2 k hk hk']

/-- **The states of the paths without a negative spin span the states without total charge.** -/
theorem mem_span_isPath (hV : ∀ v, ∃ k < N, e k = v) {χ : F}
    (hR : partialSum e (raise (fun v ↦ cd v 0) fun v ↦ c v 1) N χ = 0)
    (hL : partialSum e (lower (fun v ↦ cd v 1) fun v ↦ c v 0) N χ = 0)
    (hW : partialSum e (weight (fun v ↦ cd v 0) (fun v ↦ cd v 1) (fun v ↦ c v 0) fun v ↦ c v 1) N χ
      = 0) :
    χ ∈ Submodule.span ℂ (pathState cd Ω e N '' {s | IsPath N s}) := by
  refine Submodule.span_le.2 ?_ (mem_span_pathState h he hV hR hL hW)
  rintro _ ⟨s, hs, rfl⟩
  by_cases h2 : ∀ k ≤ N, 0 ≤ spin s k
  · have h3 : ∀ v < N, (fun v ↦ if v < N then s v else .empty) v = s v := fun v hv ↦
      ite_eq_left hv
    refine Submodule.subset_span ⟨fun v ↦ if v < N then s v else .empty,
      ⟨fun v hv ↦ ite_eq_right (by omega), fun k hk ↦ ?_, ?_⟩, ?_⟩
    · rw [spin_congr fun v hv ↦ h3 v (by omega)]
      exact h2 k hk
    · rw [spin_congr h3]
      exact hs
    · exact congrFun (congrFun (state_congr h3) 0) 0
  · push Not at h2
    obtain ⟨k, hk, hk'⟩ := h2
    rw [pathState_eq_zero h hk hk']
    exact zero_mem _

include hb

/-- **The states of the paths of a sector span the sector.** -/
theorem span_pathState_eq_sector (hV : ∀ v, ∃ k < N, e k = v) (l r K : ℕ) (ν : ℕ → ℕ) :
    Submodule.span ℂ (pathState cd Ω e N '' sectorPaths N l r K ν) =
      chargeSector cd c e N l r K ν := by
  classical
  refine le_antisymm (Submodule.span_le.2 ?_) fun χ hχ ↦ ?_
  · rintro _ ⟨s, hs, rfl⟩
    exact pathState_mem_sector h he hs
  have h1 := mem_span_isPath h he hV hχ.1 hχ.2.1 hχ.2.2.1
  have hfin := finite_setOf_isPath N
  rw [← hfin.coe_toFinset, Submodule.mem_span_image_finset_iff_exists_fun'] at h1
  obtain ⟨z, rfl⟩ := h1
  refine Submodule.sum_mem _ fun s hs ↦ ?_
  have hs : IsPath N s := hfin.mem_toFinset.1 hs
  by_cases hsec : s ∈ sectorPaths N l r K ν
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, hsec, rfl⟩)
  have h2 : basisInner b (pathState cd Ω e N s)
      (∑ s ∈ hfin.toFinset, z s • pathState cd Ω e N s) =
        z s * basisInner b (pathState cd Ω e N s) (pathState cd Ω e N s) := by
    rw [map_sum, Finset.sum_eq_single s]
    · rw [map_smul, smul_eq_mul]
    · intro s' hs' hne
      rw [map_smul, basisInner_pathState_of_ne hb h he hs (hfin.mem_toFinset.1 hs') hne.symm,
        smul_zero]
    · exact fun h' ↦ absurd (hfin.mem_toFinset.2 hs) h'
  generalize ∑ s ∈ hfin.toFinset, z s • pathState cd Ω e N s = χ at hχ h2
  have h3 : basisInner b (pathState cd Ω e N s) χ = 0 := by
    by_cases h4 : total N s = K
    · have h5 : ∃ k < N, (k < l ∨ r < k) ∧ (s k).number ≠ ν k := by
        by_contra h6
        push Not at h6
        exact hsec ⟨hs, h4, h6⟩
      obtain ⟨k, hk, hk', hne⟩ := h5
      refine (isAdjoint_siteNumber hb (e k)).basisInner_eq_zero (α := (s k).number) (β := ν k)
        ?_ ?_ (by exact_mod_cast hne)
      · exact_mod_cast number_pathState h he s hk
      · exact_mod_cast hχ.2.2.2.2 k hk hk'
    · refine (IsAdjoint.sum (Finset.range N) fun k _ ↦
        isAdjoint_siteNumber hb (e k)).basisInner_eq_zero (α := total N s) (β := K) ?_ ?_
          (by exact_mod_cast h4)
      · rw [LinearMap.sum_apply, Finset.sum_congr rfl fun k hk ↦
          siteNumber_pathState h he s (Finset.mem_range.1 hk), ← Finset.sum_smul, total]
        push_cast
        rfl
      · rw [LinearMap.sum_apply]
        exact_mod_cast hχ.2.2.2.1
  rw [h3, eq_comm, mul_eq_zero, basisInner_self_eq_zero_iff] at h2
  rw [h2.resolve_right (pathState_ne_zero h he hs.last hs.nonneg), zero_smul]
  exact zero_mem _

omit hb in
/-- **The hops in the interval preserve the sector.** -/
theorem hop_mem_sector {l r K : ℕ} {ν : ℕ → ℕ} {m n : ℕ} (hm : m < N) (hn : n < N)
    (hm' : l ≤ m ∧ m ≤ r) (hn' : l ≤ n ∧ n ≤ r) {χ : F}
    (hχ : χ ∈ chargeSector cd c e N l r K ν) :
    fermionHop cd c (e m) (e n) χ ∈ chargeSector cd c e N l r K ν := by
  have h1 := fun a a' ↦ commute_sum_oneBody_hop h he hm hn a a'
  have key : ∀ {A : Module.End ℂ F} {μ : ℂ}, A * fermionHop cd c (e m) (e n) =
      fermionHop cd c (e m) (e n) * A → A χ = μ • χ →
      A (fermionHop cd c (e m) (e n) χ) = μ • fermionHop cd c (e m) (e n) χ := fun hA hμ ↦ by
    rw [← mul_apply_eq_comp, hA, mul_apply_eq_comp, hμ, map_smul]
  obtain ⟨i1, i2, i3, i4, i5⟩ := hχ
  refine ⟨?_, ?_, ?_, ?_, fun k hk hk' ↦ key ?_ (i5 k hk hk')⟩
  · exact (key (μ := 0) (h1 0 1) (i1.trans (zero_smul _ _).symm)).trans (zero_smul _ _)
  · exact (key (μ := 0) (h1 1 0) (i2.trans (zero_smul _ _).symm)).trans (zero_smul _ _)
  · refine (key (μ := 0) ?_ (by rw [i3, zero_smul])).trans (zero_smul _ _)
    simp only [partialSum, weight, Finset.sum_sub_distrib]
    rw [sub_mul, mul_sub, h1 0 0, h1 1 1]
  · rw [← LinearMap.sum_apply] at i4 ⊢
    refine key ?_ i4
    simp only [siteNumber, Finset.sum_add_distrib]
    rw [add_mul, mul_add, h1 0 0, h1 1 1]
  · have j1 : e k ≠ e m := fun h' ↦ by
      have := he hk hm h'
      omega
    have j2 : e k ≠ e n := fun h' ↦ by
      have := he hk hn h'
      omega
    rw [siteNumber, add_mul, mul_add, commute_oneBody_hop h j1 j2, commute_oneBody_hop h j1 j2]

end

/-! ### The ground state -/

/-- The phase of a vertex that makes the hops with the amplitudes `t` negative. -/
def phase (t : ℕ → ℂ) : ℕ → ℂ
  | 0 => 1
  | k + 1 => phase t k * if t k = 0 then 1 else -(t k / ‖t k‖)

theorem norm_phase (t : ℕ → ℂ) (k : ℕ) : ‖phase t k‖ = 1 := by
  induction k with
  | zero => simp [phase]
  | succ k ih =>
    rw [phase, norm_mul, ih, one_mul]
    split_ifs with h1
    · exact norm_one
    · rw [norm_neg, norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 h1)]

theorem phase_mul (t : ℕ → ℂ) (k : ℕ) :
    phase t k * conj (phase t (k + 1)) * t k = -(‖t k‖ : ℂ) := by
  have h1 : phase t k * conj (phase t k) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_phase, one_pow, Complex.ofReal_one]
  rw [phase, map_mul, ← mul_assoc, h1, one_mul]
  split_ifs with h2
  · simp [h2]
  · have h3 : (‖t k‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h2)
    rw [map_neg, map_div₀, Complex.conj_ofReal, neg_mul, div_mul_eq_mul_div, mul_comm (conj (t k)),
      Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow, pow_two,
      mul_div_cancel_right₀ _ h3]

/-- The phase of a path. -/
def pathPhase (t : ℕ → ℂ) (N : ℕ) (s : ℕ → Site) : ℂ :=
  ∏ k ∈ Finset.range N, phase t k ^ (s k).number

theorem norm_pathPhase (t : ℕ → ℂ) (s : ℕ → Site) : ‖pathPhase t N s‖ = 1 := by
  rw [pathPhase, norm_prod]
  exact Finset.prod_eq_one fun k _ ↦ by rw [norm_pow, norm_phase, one_pow]

/-- A hop multiplies the phase of a path by the phase of the link. -/
theorem pathPhase_replace (t : ℕ → ℂ) {s : ℕ → Site} {k : ℕ} (hk : k + 2 ≤ N) {a a' : Site} {d : ℤ}
    (h : coef d (s k) (s (k + 1)) a a' ≠ 0) :
    pathPhase t N (replace s k a a') * conj (pathPhase t N s) =
      phase t k * conj (phase t (k + 1)) := by
  obtain ⟨n1, n2⟩ := number_of_coef h
  have key : ∀ g : ℕ → ℂ, ∏ k ∈ Finset.range N, g k =
      (∏ j ∈ (Finset.range N).erase k |>.erase (k + 1), g j) * (g k * g (k + 1)) := fun g ↦ by
    rw [← Finset.prod_erase_mul _ g (Finset.mem_range.2 (by omega : k < N)),
      ← Finset.prod_erase_mul _ g (Finset.mem_erase.2
        ⟨(by omega : k + 1 ≠ k), Finset.mem_range.2 (by omega : k + 1 < N)⟩)]
    ring
  have hone : ∀ {z : ℂ}, ‖z‖ = 1 → z * conj z = 1 := fun {z} hz ↦ by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz, one_pow, Complex.ofReal_one]
  have h1 : ∏ j ∈ (Finset.range N).erase k |>.erase (k + 1),
      phase t j ^ (replace s k a a' j).number =
      ∏ j ∈ (Finset.range N).erase k |>.erase (k + 1), phase t j ^ (s j).number :=
    Finset.prod_congr rfl fun j hj ↦ by
      simp only [Finset.mem_erase] at hj
      rw [replace_of_ne hj.2.1 hj.1]
  have h2 : ‖∏ j ∈ (Finset.range N).erase k |>.erase (k + 1), phase t j ^ (s j).number‖ = 1 := by
    rw [norm_prod]
    exact Finset.prod_eq_one fun j _ ↦ by rw [norm_pow, norm_phase, one_pow]
  have h3 := hone h2
  have h4 := hone (norm_phase t k)
  have h5 := hone (norm_phase t (k + 1))
  have h4' : (phase t k ^ (s k).number) * conj (phase t k ^ (s k).number) = 1 := by
    rw [map_pow, ← mul_pow, h4, one_pow]
  have h5' : (phase t (k + 1) ^ a'.number) * conj (phase t (k + 1) ^ a'.number) = 1 := by
    rw [map_pow, ← mul_pow, h5, one_pow]
  rw [pathPhase, pathPhase, key, key, h1, replace_left, replace_right, n1, n2, pow_succ, pow_succ]
  simp only [map_mul]
  generalize ∏ j ∈ (Finset.range N).erase k |>.erase (k + 1), phase t j ^ (s j).number = A at h3 ⊢
  generalize phase t k ^ (s k).number = B at h4' ⊢
  generalize phase t (k + 1) ^ a'.number = C at h5' ⊢
  linear_combination (phase t k * conj (phase t (k + 1))) *
    (B * conj B * (C * conj C) * h3 + C * conj C * h4' + h5')

section

variable (hb : ∀ v a, IsAdjoint b (c v a) (cd v a)) (h : IsFermion cd c Ω)
  (he : Set.InjOn e (Set.Iio N))
include hb h he

/-- The matrix element of the reversed hop. -/
theorem basisInner_hop_reverse {s s' : ℕ → Site} (hs : IsPath N s) (hs' : IsPath N s') {k : ℕ}
    (hk : k + 2 ≤ N) :
    basisInner b (pathState cd Ω e N s')
        (fermionHop cd c (e (k + 1)) (e k) (pathState cd Ω e N s)) =
      basisInner b (pathState cd Ω e N s)
        (fermionHop cd c (e k) (e (k + 1)) (pathState cd Ω e N s')) := by
  have h1 := (basisInner_hop hb h he hs' hs hk).1
  rw [← isAdjoint_fermionHop hb, ← star_basisInner, Complex.star_def, Complex.conj_eq_iff_im]
  exact (Complex.nonneg_iff.1 h1).2.symm

/-- **The matrix elements of the hopping terms** between the states of different paths: up to the
phases of the paths they are the elements of the hops in both directions, with the absolute values
of the amplitudes and the opposite sign. -/
theorem phase_mul_basisInner_hopping_eq (t : ℕ → ℂ) {s s' : ℕ → Site} (hs : IsPath N s)
    (hs' : IsPath N s') :
    pathPhase t N s' * basisInner b (pathState cd Ω e N s')
        (hopping cd c e N t (pathState cd Ω e N s)) * conj (pathPhase t N s) =
      -((∑ k ∈ Finset.range (N - 1), ‖t k‖ *
        ((basisInner b (pathState cd Ω e N s')
            (fermionHop cd c (e k) (e (k + 1)) (pathState cd Ω e N s))).re +
          (basisInner b (pathState cd Ω e N s)
            (fermionHop cd c (e k) (e (k + 1)) (pathState cd Ω e N s'))).re) : ℝ) : ℂ) := by
  set X : ℕ → ℂ := fun k ↦ basisInner b (pathState cd Ω e N s')
    (fermionHop cd c (e k) (e (k + 1)) (pathState cd Ω e N s)) with hX
  set Y : ℕ → ℂ := fun k ↦ basisInner b (pathState cd Ω e N s)
    (fermionHop cd c (e k) (e (k + 1)) (pathState cd Ω e N s')) with hY
  have hX0 : ∀ k, k + 2 ≤ N → 0 ≤ X k := fun k hk ↦ (basisInner_hop hb h he hs hs' hk).1
  have hY0 : ∀ k, k + 2 ≤ N → 0 ≤ Y k := fun k hk ↦ (basisInner_hop hb h he hs' hs hk).1
  have hre : ∀ {z : ℂ}, 0 ≤ z → z = (z.re : ℂ) ∧ 0 ≤ z.re := fun {z} hz ↦
    ⟨Complex.ext rfl (Complex.nonneg_iff.1 hz).2.symm, (Complex.nonneg_iff.1 hz).1⟩
  have hterm : ∀ k ∈ Finset.range (N - 1), pathPhase t N s' * (t k * X k + conj (t k) * Y k) *
      conj (pathPhase t N s) = -((‖t k‖ * ((X k).re + (Y k).re) : ℝ) : ℂ) := fun k hk ↦ by
    have hk : k + 2 ≤ N := by
      have := Finset.mem_range.1 hk
      omega
    have e1 : pathPhase t N s' * (t k * X k) * conj (pathPhase t N s) = -(‖t k‖ * X k) := by
      rcases eq_or_ne (X k) 0 with h1 | h1
      · simp [h1]
      obtain ⟨a, a', ha, rfl⟩ := (basisInner_hop hb h he hs hs' hk).2.1 h1
      linear_combination (t k * X k) * pathPhase_replace t hk ha + X k * phase_mul t k
    have e2 : pathPhase t N s' * (conj (t k) * Y k) * conj (pathPhase t N s) =
        -(‖t k‖ * Y k) := by
      rcases eq_or_ne (Y k) 0 with h1 | h1
      · simp [h1]
      obtain ⟨a, a', ha, h2⟩ := (basisInner_hop hb h he hs' hs hk).2.1 h1
      have h3 := pathPhase_replace t hk ha
      rw [← h2] at h3
      have h4 := congrArg conj h3
      have h5 := congrArg conj (phase_mul t k)
      simp only [map_mul, Complex.conj_conj, map_neg, Complex.conj_ofReal] at h4 h5
      linear_combination (conj (t k) * Y k) * h4 + Y k * h5
    rw [mul_add, add_mul, e1, e2]
    push_cast
    rw [← (hre (hX0 k hk)).1, ← (hre (hY0 k hk)).1]
    ring
  have h1 : basisInner b (pathState cd Ω e N s') (hopping cd c e N t (pathState cd Ω e N s)) =
      ∑ k ∈ Finset.range (N - 1), (t k * X k + conj (t k) * Y k) := by
    rw [hopping, LinearMap.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk : k + 2 ≤ N := by
      have := Finset.mem_range.1 hk
      omega
    rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, map_add, map_smul,
      map_smul, basisInner_hop_reverse hb h he hs hs' hk, smul_eq_mul, smul_eq_mul]
  rw [h1, Finset.mul_sum, Finset.sum_mul, Finset.sum_congr rfl hterm, Finset.sum_neg_distrib,
    Complex.ofReal_sum]

/-- **The matrix elements of the hopping terms** between the states of different paths are
nonpositive, up to the phases of the paths, and the terms do not cancel. -/
theorem phase_mul_basisInner_hopping (t : ℕ → ℂ) {s s' : ℕ → Site} (hs : IsPath N s)
    (hs' : IsPath N s') :
    ∃ R : ℝ, 0 ≤ R ∧ pathPhase t N s' * basisInner b (pathState cd Ω e N s')
        (hopping cd c e N t (pathState cd Ω e N s)) * conj (pathPhase t N s) = -(R : ℂ) ∧
      ∀ k, k + 2 ≤ N → t k ≠ 0 →
        (basisInner b (pathState cd Ω e N s')
            (fermionHop cd c (e k) (e (k + 1)) (pathState cd Ω e N s)) ≠ 0 ∨
          basisInner b (pathState cd Ω e N s)
            (fermionHop cd c (e k) (e (k + 1)) (pathState cd Ω e N s')) ≠ 0) → R ≠ 0 := by
  have hre : ∀ {z : ℂ}, 0 ≤ z → 0 ≤ z.re := fun {z} hz ↦ (Complex.nonneg_iff.1 hz).1
  have hR0 : ∀ k ∈ Finset.range (N - 1), 0 ≤ ‖t k‖ *
      ((basisInner b (pathState cd Ω e N s')
          (fermionHop cd c (e k) (e (k + 1)) (pathState cd Ω e N s))).re +
        (basisInner b (pathState cd Ω e N s)
          (fermionHop cd c (e k) (e (k + 1)) (pathState cd Ω e N s'))).re) := fun k hk ↦ by
    have hk : k + 2 ≤ N := by
      have := Finset.mem_range.1 hk
      omega
    exact mul_nonneg (norm_nonneg _) (add_nonneg (hre (basisInner_hop hb h he hs hs' hk).1)
      (hre (basisInner_hop hb h he hs' hs hk).1))
  refine ⟨_, Finset.sum_nonneg hR0, phase_mul_basisInner_hopping_eq hb h he t hs hs',
    fun k hk htk hXY hR ↦ ?_⟩
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg hR0).1 hR k (Finset.mem_range.2 (by omega))
  have h2 := (mul_eq_zero.1 h1).resolve_left (norm_ne_zero_iff.2 htk)
  have g1 := (basisInner_hop hb h he hs hs' hk).1
  have g2 := (basisInner_hop hb h he hs' hs hk).1
  have g3 := hre g1
  have g4 := hre g2
  rcases hXY with h3 | h3
  · exact h3 (Complex.ext (by rw [Complex.zero_re]; linarith) (Complex.nonneg_iff.1 g1).2.symm)
  · exact h3 (Complex.ext (by rw [Complex.zero_re]; linarith) (Complex.nonneg_iff.1 g2).2.symm)

/-- **The ground state of a chain of fermions of spin one half is unique.** The hops have nonzero
amplitudes, of any size and phase, on the links from `l` to `r` and vanish on the others, with at
most one vertex outside at each end. The rest `A` of the Hamiltonian is self-adjoint and diagonal in
the states of the paths, for instance any function of the numbers of the vertices and of the squares
of the charges of the initial parts. Then in the sector of a given number of fermions without total
charge the lowest eigenvalue `E` is simple, all others are at least `E + Δ` with `Δ > 0`, and the
eigenvector can be chosen with positive overlaps, up to the phases of the paths, with the states of
all paths of the sector. -/
theorem exists_unique_groundState (hV : ∀ v, ∃ k < N, e k = v) {l r K : ℕ} {ν : ℕ → ℕ}
    (hl : l ≤ 1) (hr : r < N) (hr' : N ≤ r + 2) {t : ℕ → ℂ} (ht : ∀ k, l ≤ k → k < r → t k ≠ 0)
    (ht0 : ∀ k, k < l ∨ r ≤ k → t k = 0) {A : Module.End ℂ F} (hA : IsAdjoint b A A)
    (hA' : ∀ s ∈ sectorPaths N l r K ν, ∃ a : ℂ,
      A (pathState cd Ω e N s) = a • pathState cd Ω e N s)
    (hne : chargeSector cd c e N l r K ν ≠ ⊥) :
    ∃ (E Δ : ℝ) (Φ : F), 0 < Δ ∧ Φ ∈ chargeSector cd c e N l r K ν ∧ Φ ≠ 0 ∧
      (A + hopping cd c e N t) Φ = (E : ℂ) • Φ ∧
      (∀ s ∈ sectorPaths N l r K ν,
        0 < pathPhase t N s * basisInner b (pathState cd Ω e N s) Φ) ∧
      ∀ Ψ ∈ chargeSector cd c e N l r K ν, ∀ μ : ℂ, Ψ ≠ 0 → (A + hopping cd c e N t) Ψ = μ • Ψ →
        (μ = E ∧ Ψ ∈ Submodule.span ℂ {Φ}) ∨ ((E + Δ : ℝ) : ℂ) ≤ μ := by
  set P := sectorPaths N l r K ν with hP
  have hspan := span_pathState_eq_sector hb h he hV l r K ν
  have hPne : P.Nonempty := by
    by_contra h1
    rw [← hP, Set.not_nonempty_iff_eq_empty.1 h1, Set.image_empty, Submodule.span_empty] at hspan
    exact hne hspan.symm
  obtain ⟨s₀, hs₀⟩ := hPne
  have hPs := sectorPaths_eq hl hr' hs₀
  have : Finite P := (finite_setOf_isPath N).subset fun s hs ↦ hs.1
  have := Fintype.ofFinite P
  have : Nonempty P := ⟨⟨s₀, hs₀⟩⟩
  set φ : P → F := fun s ↦ pathState cd Ω e N s with hφ
  have hrange : Submodule.span ℂ (Set.range φ) = chargeSector cd c e N l r K ν := by
    rw [← hspan, Set.image_eq_range]
  have hoff : ∀ i j : P, i ≠ j → basisInner b (φ i) ((A + hopping cd c e N t) (φ j)) =
      basisInner b (φ i) (hopping cd c e N t (φ j)) := fun i j hij ↦ by
    obtain ⟨a, ha⟩ := hA' j j.property
    rw [LinearMap.add_apply, map_add, ha, map_smul,
      basisInner_pathState_of_ne hb h he i.property.1 j.property.1 fun h' ↦
        hij (Subtype.ext h'), smul_zero,
      zero_add]
  have hH : IsAdjoint b (A + hopping cd c e N t) (A + hopping cd c e N t) :=
    hA.add (isAdjoint_hopping hb t)
  have hmap : ∀ i, (A + hopping cd c e N t) (φ i) ∈ Submodule.span ℂ (Set.range φ) := fun i ↦ by
    obtain ⟨a, ha⟩ := hA' i i.property
    have h1 := pathState_mem_sector h he i.property
    rw [hrange, LinearMap.add_apply, ha, hopping, LinearMap.sum_apply]
    refine add_mem (Submodule.smul_mem _ _ h1) (Submodule.sum_mem _ fun k hk ↦ ?_)
    have hk := Finset.mem_range.1 hk
    by_cases hk' : l ≤ k ∧ k < r
    · exact add_mem
        (Submodule.smul_mem _ _ (hop_mem_sector h he (by omega) (by omega) (by omega) (by omega)
          h1))
        (Submodule.smul_mem _ _ (hop_mem_sector h he (by omega) (by omega) (by omega) (by omega)
          h1))
    · rw [ht0 k (by omega), map_zero, zero_smul, zero_smul, add_zero, LinearMap.zero_apply]
      exact zero_mem _
  have hz : ∀ i : P, ‖pathPhase t N i‖ = 1 := fun i ↦ norm_pathPhase t _
  have hneg : ∀ i j : P, i ≠ j → pathPhase t N i *
      basisInner b (φ i) ((A + hopping cd c e N t) (φ j)) * conj (pathPhase t N j) =
        -(‖basisInner b (φ i) ((A + hopping cd c e N t) (φ j))‖ : ℂ) := fun i j hij ↦ by
    obtain ⟨R, hR, h1, -⟩ := phase_mul_basisInner_hopping hb h he t j.property.1 i.property.1
    have h2 := congrArg norm h1
    rw [norm_mul, norm_mul, RCLike.norm_conj, hz, hz, one_mul, mul_one, norm_neg,
      Complex.norm_real, Real.norm_of_nonneg hR] at h2
    rw [hoff i j hij, h2]
    exact h1
  have hconn : ∀ Z : Set P, Z.Nonempty → (∀ i ∈ Z, ∀ j,
      basisInner b (φ i) ((A + hopping cd c e N t) (φ j)) ≠ 0 → j ∈ Z) → Z = Set.univ := by
    intro Z hZ hcl
    have h1 := eq_of_closed (N := N) (l := l) (r := r) (K := K) (u := s₀) hr
      (Z := Subtype.val '' Z) (by
        rintro _ ⟨i, -, rfl⟩
        rw [← hPs]
        exact i.property) (hZ.image _) fun s hs k hk hk' a a' ha hs' ↦ by
      have hs₁ : s ∈ P := hPs.ge hs
      have hs₂ : replace s k a a' ∈ P := hPs.ge hs'
      have hne' : s ≠ replace s k a a' := fun h' ↦ by
        have h2 := (number_of_coef ha).1
        have h3 := congrFun h' k
        rw [replace_left] at h3
        rw [← h3] at h2
        omega
      have h2 : basisInner b (pathState cd Ω e N (replace s k a a'))
          (fermionHop cd c (e k) (e (k + 1)) (pathState cd Ω e N s)) ≠ 0 :=
        (basisInner_hop hb h he hs₁.1 hs₂.1 (by omega)).2.2 ⟨a, a', ha, rfl⟩
      have hconv : ∀ i j : P, i ≠ j →
          (basisInner b (φ i) (fermionHop cd c (e k) (e (k + 1)) (φ j)) ≠ 0 ∨
            basisInner b (φ j) (fermionHop cd c (e k) (e (k + 1)) (φ i)) ≠ 0) →
          i ∈ Z → j ∈ Z := fun i j hij h3 hi ↦ by
        refine hcl i hi j fun h4 ↦ ?_
        obtain ⟨R, -, h5, h6⟩ := phase_mul_basisInner_hopping hb h he t j.property.1 i.property.1
        rw [hoff i j hij] at h4
        change _ * basisInner b (φ i) (hopping cd c e N t (φ j)) * _ = _ at h5
        rw [h4, mul_zero, zero_mul, eq_comm, neg_eq_zero, Complex.ofReal_eq_zero] at h5
        exact h6 k (by omega) (ht k hk hk') h3 h5
      have hne1 : (⟨s, hs₁⟩ : P) ≠ ⟨_, hs₂⟩ := fun h' ↦ hne' (congrArg Subtype.val h')
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact ⟨⟨_, hs₂⟩, hconv i ⟨_, hs₂⟩ hne1 (.inr h2) hi, rfl⟩
      · rintro ⟨i, hi, h3⟩
        obtain rfl : i = ⟨_, hs₂⟩ := Subtype.ext h3
        exact ⟨⟨s, hs₁⟩, hconv _ ⟨s, hs₁⟩ hne1.symm (.inl h2) hi, rfl⟩
    refine Set.eq_univ_of_forall fun i ↦ ?_
    have h2 : i.val ∈ Subtype.val '' Z := by
      rw [h1, ← hPs]
      exact i.property
    obtain ⟨j, hj, h3⟩ := h2
    rwa [← Subtype.ext h3]
  obtain ⟨E, Δ, Φ, h1, h2, h3, h4, h5, h6⟩ := exists_unique_groundState_of_family (b := b)
    (φ := φ) (fun i ↦ pathState_ne_zero h he i.property.1.last i.property.1.nonneg)
    (fun i j hij ↦ basisInner_pathState_of_ne hb h he i.property.1 j.property.1 fun h' ↦
      hij (Subtype.ext h'))
    hH hmap hz hneg hconn
  rw [hrange] at h2 h6
  exact ⟨E, Δ, Φ, h1, h2, h3, h4, fun s hs ↦ h5 ⟨s, hs⟩, h6⟩

end

end

end SpinHalfChain

end LGT
