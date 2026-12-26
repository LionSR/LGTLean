/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.PositiveFamily
import LGTLean.Reduction.SpinHalfChainGroundState
import LGTLean.Reduction.StripConnected
import LGTLean.Reduction.StripRepresentation

/-!
# The ground state in the basis of chains of Young diagrams is unique

In a basis `φ_x` of chains of Young diagrams (`LGT.StripPaths.IsChainBasis`) the hops have
nonnegative elements, and connect all chains with the same strips at the ends. So the ground state
of `A + Σ_v (t_v T_v + h.c.)` with amplitudes `t_v ≠ 0` and an operator `A` that is diagonal in the
`φ_x` is unique (`LGT.StripPaths.IsChainBasis.exists_unique_groundState`), by the theorem of Perron
and Frobenius. At each end there may be one vertex without hops, with a fixed number of particles.
The phases of the amplitudes are removed by phases of the vertices.

The statements mention no gauge theory; the file moves to QICLean.
-/

open Finset ManyBody
open scoped ComplexConjugate ComplexOrder

namespace LGT

namespace StripPaths

noncomputable section

variable {N n k : ℕ} {κ M : Type*} [AddCommGroup M] [Module ℂ M] {b : Module.Basis κ ℂ M}
  {T R num : ℕ → Module.End ℂ M}

/-- The hopping terms with the amplitudes `t`. -/
def hopTerms (T R : ℕ → Module.End ℂ M) (n : ℕ) (t : ℕ → ℂ) : Module.End ℂ M :=
  ∑ v ∈ range (n - 1), (t v • T v + conj (t v) • R v)

/-- The phase of a chain of diagrams that makes the hops with the amplitudes `t` negative. -/
def chainPhase (t : ℕ → ℂ) (x : Chain N n k) : ℂ :=
  ∏ u ∈ range n, SpinHalfChain.phase t u ^ #(x.val u)

theorem norm_chainPhase (t : ℕ → ℂ) (x : Chain N n k) : ‖chainPhase t x‖ = 1 := by
  rw [chainPhase, norm_prod]
  exact prod_eq_one fun u _ ↦ by rw [norm_pow, SpinHalfChain.norm_phase, one_pow]

/-- A hop multiplies the phase of a chain by the phase of the link. -/
theorem chainPhase_of_hopMatrix (t : ℕ → ℂ) {v : ℕ} (hv : v + 1 < n) {x y : Chain N n k}
    (h : hopMatrix N n k v y x ≠ 0) :
    chainPhase t y * conj (chainPhase t x) =
      SpinHalfChain.phase t v * conj (SpinHalfChain.phase t (v + 1)) := by
  have hone : ∀ {z : ℂ}, ‖z‖ = 1 → z * conj z = 1 := fun {z} hz ↦ by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz, one_pow, Complex.ofReal_one]
  have hcard : ∀ u, (#(y.val u) : ℂ) =
      #(x.val u) + (if u = v then 1 else 0) - if u = v + 1 then 1 else 0 := card_of_hopMatrix h
  have h1 : #(y.val v) = #(x.val v) + 1 := by
    have := hcard v
    rw [ite_eq_left rfl, ite_eq_right (by omega), sub_zero] at this
    exact_mod_cast this
  have h2 : #(x.val (v + 1)) = #(y.val (v + 1)) + 1 := by
    have := hcard (v + 1)
    rw [ite_eq_left rfl, ite_eq_right (by omega), add_zero, eq_sub_iff_add_eq] at this
    exact_mod_cast this.symm
  have h3 : ∀ u, u ≠ v → u ≠ v + 1 → #(y.val u) = #(x.val u) := fun u hu hu' ↦ by
    have := hcard u
    rw [ite_eq_right hu, ite_eq_right hu', add_zero, sub_zero] at this
    exact_mod_cast this
  rw [chainPhase, chainPhase, map_prod, ← prod_mul_distrib,
    ← mul_prod_erase _ _ (mem_range.2 (by omega : v < n)),
    ← mul_prod_erase _ _ (mem_erase.2 ⟨(by omega : v + 1 ≠ v), mem_range.2 hv⟩),
    prod_eq_one, h1, h2, mul_one]
  · have g1 := hone (SpinHalfChain.norm_phase t v)
    have g2 := hone (SpinHalfChain.norm_phase t (v + 1))
    generalize SpinHalfChain.phase t v = p at *
    generalize SpinHalfChain.phase t (v + 1) = q at *
    have g3 : p ^ #(x.val v) * conj (p ^ #(x.val v)) = 1 := by rw [map_pow, ← mul_pow, g1, one_pow]
    have g4 : q ^ #(y.val (v + 1)) * conj (q ^ #(y.val (v + 1))) = 1 := by
      rw [map_pow, ← mul_pow, g2, one_pow]
    rw [pow_succ, pow_succ, map_mul]
    generalize p ^ #(x.val v) = P at *
    generalize q ^ #(y.val (v + 1)) = Q at *
    linear_combination p * conj q * (Q * conj Q * g3 + g4)
  · intro u hu
    simp only [mem_erase] at hu
    rw [h3 u hu.2.1 hu.1, map_pow, ← mul_pow, hone (SpinHalfChain.norm_phase t u), one_pow]

theorem hopMatrix_nonneg (v : ℕ) (y x : Chain N n k) : 0 ≤ hopMatrix N n k v y x := by
  rw [hopMatrix, Matrix.of_apply]
  exact sum_nonneg fun r _ ↦ rowHop_nonneg v r y x

variable {φ : Chain N n k → M}

/-- The elements of the hopping terms are nonpositive, up to the phases of the chains. -/
theorem IsChainBasis.phase_mul_basisInner (hφ : IsChainBasis b T R num φ) (t : ℕ → ℂ)
    (x y : Chain N n k) :
    chainPhase t y * basisInner b (φ y) (hopTerms T R n t (φ x)) * conj (chainPhase t x) =
      -((∑ v ∈ range (n - 1), ‖t v‖ *
        (hopMatrix N n k v y x + hopMatrix N n k v x y) : ℝ) : ℂ) := by
  classical
  have hin : ∀ c : Chain N n k → ℂ, basisInner b (φ y) (∑ z, c z • φ z) = c y := fun c ↦ by
    rw [map_sum, sum_eq_single y]
    · rw [map_smul, hφ.inner_self, smul_eq_mul, mul_one]
    · intro z _ hz
      rw [map_smul, hφ.inner_ne y z (Ne.symm hz), smul_zero]
    · exact fun h ↦ absurd (mem_univ _) h
  have h1 : basisInner b (φ y) (hopTerms T R n t (φ x)) =
      ∑ v ∈ range (n - 1), (t v * hopMatrix N n k v y x + conj (t v) * hopMatrix N n k v x y) := by
    rw [hopTerms, LinearMap.sum_apply, map_sum]
    refine sum_congr rfl fun v hv ↦ ?_
    have hv := mem_range.1 hv
    rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, hφ.hop v (by omega),
      hφ.hop_reverse v (by omega), map_add, map_smul, map_smul, hin, hin, smul_eq_mul, smul_eq_mul]
  rw [h1, mul_sum, sum_mul, Complex.ofReal_sum, ← sum_neg_distrib]
  refine sum_congr rfl fun v hv ↦ ?_
  have hv := mem_range.1 hv
  have h2 := SpinHalfChain.phase_mul t v
  have h3 := congrArg conj h2
  simp only [map_mul, Complex.conj_conj, map_neg, Complex.conj_ofReal] at h3
  have e1 : chainPhase t y * (t v * hopMatrix N n k v y x) * conj (chainPhase t x) =
      -(‖t v‖ * hopMatrix N n k v y x) := by
    by_cases h4 : hopMatrix N n k v y x = 0
    · simp [h4]
    · linear_combination (t v * hopMatrix N n k v y x) * chainPhase_of_hopMatrix t (by omega) h4 +
        (hopMatrix N n k v y x : ℂ) * h2
  have e2 : chainPhase t y * (conj (t v) * hopMatrix N n k v x y) * conj (chainPhase t x) =
      -(‖t v‖ * hopMatrix N n k v x y) := by
    by_cases h4 : hopMatrix N n k v x y = 0
    · simp [h4]
    · have h5 := congrArg conj (chainPhase_of_hopMatrix t (by omega) h4)
      simp only [map_mul, Complex.conj_conj] at h5
      linear_combination (conj (t v) * hopMatrix N n k v x y) * h5 +
        (hopMatrix N n k v x y : ℂ) * h3
  rw [mul_add, add_mul, e1, e2]
  push_cast
  ring

/-- The chains with `ν v` boxes in the strips `v` outside the interval from `l` to `r`. -/
def sectorChains (N n k l r : ℕ) (ν : ℕ → ℕ) : Set (Chain N n k) :=
  {x | ∀ v < n, v < l ∨ r < v → #(x.val v) = ν v}

/-- A hop inside the interval preserves the numbers of the boxes outside. -/
theorem mem_sectorChains_of_hopMatrix {l r v : ℕ} {ν : ℕ → ℕ} {x y : Chain N n k} (hv : l ≤ v)
    (hv' : v < r) (h : hopMatrix N n k v y x ≠ 0) :
    x ∈ sectorChains N n k l r ν ↔ y ∈ sectorChains N n k l r ν := by
  have h1 : ∀ w, w < l ∨ r < w → #(y.val w) = #(x.val w) := fun w hw ↦ by
    have h2 := card_of_hopMatrix h w
    rw [ite_eq_right (by omega), ite_eq_right (by omega), add_zero, sub_zero] at h2
    exact_mod_cast h2
  exact ⟨fun h2 w hw hw' ↦ (h1 w hw').trans (h2 w hw hw'),
    fun h2 w hw hw' ↦ (h1 w hw').symm.trans (h2 w hw hw')⟩

/-- **The ground state in a sector of the chains of diagrams is unique.** The hops have the
amplitudes `t`, of any size and phase, different from zero on the links from `l` to `r` and zero on
the others, with at most one vertex outside at each end. The numbers of the boxes of the strips
outside are fixed. The rest `A` of the Hamiltonian is self-adjoint and diagonal in the `φ_x`. The
eigenvector can be chosen with positive overlaps, up to phases, with all `φ_x` of the sector. -/
theorem IsChainBasis.exists_unique_groundState (hφ : IsChainBasis b T R num φ)
    (h : IsHopRep b n T R num) {l r : ℕ} {ν : ℕ → ℕ} (hl : l ≤ 1) (hr : r < n) (hr' : n ≤ r + 2)
    {t : ℕ → ℂ} (ht : ∀ v, l ≤ v → v < r → t v ≠ 0) (ht0 : ∀ v, v < l ∨ r ≤ v → t v = 0)
    {A : Module.End ℂ M} (hA : IsAdjoint b A A) (hA' : ∀ x, ∃ a : ℂ, A (φ x) = a • φ x)
    (hne : (sectorChains N n k l r ν).Nonempty) :
    ∃ (E Δ : ℝ) (Φ : M), 0 < Δ ∧ Φ ∈ Submodule.span ℂ (φ '' sectorChains N n k l r ν) ∧ Φ ≠ 0 ∧
      (A + hopTerms T R n t) Φ = (E : ℂ) • Φ ∧
      (∀ x ∈ sectorChains N n k l r ν, 0 < chainPhase t x * basisInner b (φ x) Φ) ∧
      ∀ Ψ ∈ Submodule.span ℂ (φ '' sectorChains N n k l r ν), ∀ μ : ℂ, Ψ ≠ 0 →
        (A + hopTerms T R n t) Ψ = μ • Ψ →
          (μ = E ∧ Ψ ∈ Submodule.span ℂ {Φ}) ∨ ((E + Δ : ℝ) : ℂ) ≤ μ := by
  classical
  set P := sectorChains N n k l r ν with hP
  have : Nonempty P := hne.to_subtype
  have h0 : ∀ x : P, φ x ≠ 0 := fun x h1 ↦ by
    have h2 := hφ.inner_self x
    rw [h1, map_zero] at h2
    exact zero_ne_one h2
  have hH : IsAdjoint b (A + hopTerms T R n t) (A + hopTerms T R n t) := by
    refine hA.add (IsAdjoint.sum _ fun v hv ↦ ?_)
    have hv := mem_range.1 hv
    have h1 := ((h.adjoint v (by omega)).smul (t v)).add
      ((h.adjoint v (by omega)).symm.smul (conj (t v)))
    rw [add_comm (star (t v) • _)] at h1
    simpa using h1
  have hmem : ∀ x : P, φ x ∈ Submodule.span ℂ (Set.range fun x : P ↦ φ x) := fun x ↦
    Submodule.subset_span ⟨x, rfl⟩
  have hspan : ∀ x : P, (A + hopTerms T R n t) (φ x) ∈
      Submodule.span ℂ (Set.range fun x : P ↦ φ x) := fun x ↦ by
    obtain ⟨a, ha⟩ := hA' x
    rw [LinearMap.add_apply, ha, hopTerms, LinearMap.sum_apply]
    refine add_mem (Submodule.smul_mem _ _ (hmem x)) (Submodule.sum_mem _ fun v hv ↦ ?_)
    have hv := mem_range.1 hv
    by_cases hlr : l ≤ v ∧ v < r
    · rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, hφ.hop v (by omega),
        hφ.hop_reverse v (by omega)]
      refine add_mem (Submodule.smul_mem _ _ (Submodule.sum_mem _ fun y _ ↦ ?_))
        (Submodule.smul_mem _ _ (Submodule.sum_mem _ fun y _ ↦ ?_))
      · by_cases h1 : hopMatrix N n k v y x = 0
        · rw [h1, Complex.ofReal_zero, zero_smul]
          exact zero_mem _
        · exact Submodule.smul_mem _ _
            (hmem ⟨y, (mem_sectorChains_of_hopMatrix hlr.1 hlr.2 h1).1 x.property⟩)
      · by_cases h1 : hopMatrix N n k v x y = 0
        · rw [h1, Complex.ofReal_zero, zero_smul]
          exact zero_mem _
        · exact Submodule.smul_mem _ _
            (hmem ⟨y, (mem_sectorChains_of_hopMatrix hlr.1 hlr.2 h1).2 x.property⟩)
    · rw [ht0 v (by omega), map_zero, zero_smul, zero_smul, add_zero, LinearMap.zero_apply]
      exact zero_mem _
  have hoff : ∀ y x : P, y ≠ x → basisInner b (φ y) ((A + hopTerms T R n t) (φ x)) =
      basisInner b (φ y) (hopTerms T R n t (φ x)) := fun y x hyx ↦ by
    obtain ⟨a, ha⟩ := hA' x
    rw [LinearMap.add_apply, map_add, ha, map_smul,
      hφ.inner_ne y x fun h' ↦ hyx (Subtype.ext h'), smul_zero, zero_add]
  have hpos : ∀ y x : Chain N n k, 0 ≤ ∑ v ∈ range (n - 1),
      ‖t v‖ * (hopMatrix N n k v y x + hopMatrix N n k v x y) := fun y x ↦
    sum_nonneg fun v _ ↦ mul_nonneg (norm_nonneg _)
      (add_nonneg (hopMatrix_nonneg v y x) (hopMatrix_nonneg v x y))
  have key := exists_unique_groundState_of_family (b := b) (φ := fun x : P ↦ φ x) h0
    (fun x y hxy ↦ hφ.inner_ne x y fun h' ↦ hxy (Subtype.ext h')) hH hspan
    (z := fun x : P ↦ chainPhase t x.val) (fun x ↦ norm_chainPhase t _) (fun y x hyx ↦ ?_)
    fun Z hZ hcl ↦ ?_
  · obtain ⟨E, Δ, Φ, h1, h2, h3, h4, h5, h6⟩ := key
    rw [Set.image_eq_range]
    exact ⟨E, Δ, Φ, h1, h2, h3, h4, fun x hx ↦ h5 ⟨x, hx⟩, h6⟩
  · have h1 := hφ.phase_mul_basisInner t x y
    have h2 := congrArg norm h1
    rw [norm_mul, norm_mul, RCLike.norm_conj, norm_chainPhase, norm_chainPhase, one_mul, mul_one,
      norm_neg, Complex.norm_real, Real.norm_of_nonneg (hpos y x)] at h2
    rw [hoff y x hyx, h1, h2]
  · have hstep : ∀ v, l ≤ v → v < r → ∀ x y : P,
        0 < hopMatrix N n k v y x + hopMatrix N n k v x y → y ∈ Z → x ∈ Z :=
      fun v hv hv' x y hxy hy ↦ by
        rcases eq_or_ne y x with rfl | hyx
        · exact hy
        refine hcl y hy x fun h1 ↦ ?_
        rw [hoff y x hyx] at h1
        have h2 := hφ.phase_mul_basisInner t x.val y.val
        rw [h1, mul_zero, zero_mul, eq_comm, neg_eq_zero, Complex.ofReal_eq_zero,
          sum_eq_zero_iff_of_nonneg fun v _ ↦ mul_nonneg (norm_nonneg _)
            (add_nonneg (hopMatrix_nonneg v _ _) (hopMatrix_nonneg v _ _))] at h2
        have h3 := h2 v (mem_range.2 (by omega))
        exact (mul_pos (norm_pos_iff.2 (ht v hv hv')) hxy).ne' h3
    obtain ⟨u, hu⟩ := hZ
    -- the strips outside are the same for all chains of the sector
    have hout : ∀ x ∈ P, ∀ v, v < l ∨ r < v → x.val v = u.val.val v := fun x hx ↦
      eq_of_card x.property u.val.property hl hr' fun v hv ↦ by
        rcases Nat.lt_or_ge v n with h1 | h1
        · rw [hx v h1 hv, u.property v h1 hv]
        · rw [x.property.empty v h1, u.val.property.empty v h1]
    have hin : ∀ x : Chain N n k, (∀ v, v < l ∨ r < v → x.val v = u.val.val v) → x ∈ P :=
      fun x hx v hv hv' ↦ by rw [hx v hv', u.property v hv hv']
    have h1 := eq_of_closed (l := l) hr (u := u.val) (Z := Subtype.val '' Z)
      (by
        rintro _ ⟨x, -, rfl⟩
        exact hout x x.property) ⟨_, u, hu, rfl⟩ fun v hv hv' x y hxy hx ↦ by
      have hxP := hin x hx
      have hyP := (mem_sectorChains_of_hopMatrix hv hv' hxy).1 hxP
      have h2 : 0 < hopMatrix N n k v y x := lt_of_le_of_ne (hopMatrix_nonneg v y x) (Ne.symm hxy)
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨⟨y, hyP⟩, hstep v hv hv' ⟨y, hyP⟩ z
          (add_pos_of_nonneg_of_pos (hopMatrix_nonneg v _ _) h2) hz, rfl⟩
      · rintro ⟨z, hz, rfl⟩
        exact ⟨⟨x, hxP⟩, hstep v hv hv' ⟨x, hxP⟩ z
          (add_pos_of_pos_of_nonneg h2 (hopMatrix_nonneg v _ _)) hz, rfl⟩
    refine Set.eq_univ_of_forall fun x ↦ ?_
    have h2 : x.val ∈ Subtype.val '' Z := h1.ge (hout x x.property)
    obtain ⟨z, hz, h3⟩ := h2
    rwa [← Subtype.ext h3]

/-- The states of a sector are the states of the span with the given numbers outside. -/
theorem IsChainBasis.mem_span_sector (hφ : IsChainBasis b T R num φ) {l r : ℕ} {ν : ℕ → ℕ} {χ : M}
    (hχ : χ ∈ Submodule.span ℂ (Set.range φ)) :
    χ ∈ Submodule.span ℂ (φ '' sectorChains N n k l r ν) ↔
      ∀ v < n, v < l ∨ r < v → num v χ = (ν v : ℂ) • χ := by
  classical
  constructor
  · intro h v hv hv'
    refine Submodule.span_induction (p := fun χ _ ↦ num v χ = (ν v : ℂ) • χ) ?_ ?_ ?_ ?_ h
    · rintro _ ⟨x, hx, rfl⟩
      rw [hφ.number, hx v hv hv']
    · rw [map_zero, smul_zero]
    · intro x y _ _ hx hy
      rw [map_add, hx, hy, smul_add]
    · intro z x _ hx
      rw [map_smul, hx, smul_comm]
  · intro h
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hχ
    refine Submodule.sum_mem _ fun x _ ↦ ?_
    by_cases hx : x ∈ sectorChains N n k l r ν
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, hx, rfl⟩)
    have hin : ∀ c : Chain N n k → ℂ, basisInner b (φ x) (∑ z, c z • φ z) = c x := fun c ↦ by
      rw [map_sum, sum_eq_single x]
      · rw [map_smul, hφ.inner_self, smul_eq_mul, mul_one]
      · intro z _ hz
        rw [map_smul, hφ.inner_ne x z (Ne.symm hz), smul_zero]
      · exact fun h ↦ absurd (mem_univ _) h
    simp only [sectorChains, Set.mem_ofPred_eq, not_forall] at hx
    obtain ⟨v, hv, hv', hne⟩ := hx
    have h1 := congrArg (basisInner b (φ x)) (h v hv hv')
    rw [map_smul, hin, map_sum, sum_congr rfl fun z _ ↦ (by
      rw [map_smul, hφ.number, smul_smul] :
        num v (a z • φ z) = (a z * #(z.val v)) • φ z), hin, smul_eq_mul, mul_comm] at h1
    have h2 : a x = 0 := by
      by_contra h3
      exact hne (by exact_mod_cast mul_right_cancel₀ h3 h1)
    rw [h2, zero_smul]
    exact zero_mem _

end

end StripPaths

end LGT
