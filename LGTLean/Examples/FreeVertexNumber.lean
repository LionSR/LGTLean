/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.FreeVertexForm

/-!
# The number of the fermions and the filling of a free sublattice

Fermions with a free sublattice `A`, as in `LGTLean/Examples/FreeVertices.lean`, on the
gauge-invariant states with `M₁` fermions.

* The number `M₁` and the number `N (|B| + K)` of a configuration with `K` full vertices of `A`
  differ by at most `N` times the energy of the configuration in units of `J`
  (`LGT.YangMills.MatterSites.abs_sub_fullNumber_le`): a hole in `B` costs energy, and a vertex
  of `A` that is neither empty nor full has a link with flux.
* So a lower bound of the energies `Φ(ν)` of the fillings that is linear in the number of the full
  vertices is a lower bound of the energies of the states, linear in the number of the fermions
  (`LGT.YangMills.MatterSites.energies_of_fillings`), and `Φ(ν)` is an upper bound for
  the number of fermions of `ν`, both with an error of the fifth order for every site.
-/

open ManyBody MeasureTheory LGT.FluxTail LGT.LocalCutoff LGT.PatternGap LGT.ProductVacuum
open scoped lp TensorProduct InnerProductSpace

noncomputable section

namespace LGT

namespace YangMills

namespace MatterSites

open RepFunctions GaugeSystem

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [LinearOrder n] {D : G →* Matrix n n ℂ}
  {κ V E P : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
  {b : Module.Basis κ ℂ (Space D)} {Λ : Lattice V E} {o : κ} {u : Bool → E → κ → ℝ}
  {plaq : P → Σ x : V, Λ.Path x x} {β : P → ℂ} {t : E → ℂ} {f : κ → ℕ} {Ji m₀ : ℝ}
  {s : V → Bool} {a₀ C : ℝ} {ev : κ → ℝ} {y : E ⊕ V → κ × Finset n}

variable (s) in
/-- The number of the full vertices, with those of the full sublattice. -/
def fullNumber (ν : V → Bool) : ℕ := (Finset.univ.filter fun v ↦ (s v || ν v) = true).card

omit [DecidableEq V] [DecidableEq E] [LinearOrder n] in
/-- The number of the fermions in the state of a filling. -/
theorem totalNumber_fillingState (ν : V → Bool) :
    totalNumber Finset.card (fillingState n E o s ν) = Fintype.card n * fullNumber s ν := by
  rw [totalNumber, fullNumber, Finset.card_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  change (fill n (s v || ν v)).card = _
  rw [card_fill]
  split_ifs <;> simp

variable [Nonempty n] [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] {ι : Type*} [Fintype ι] {μ : Measure G} [IsProbabilityMeasure μ]
  [μ.IsMulLeftInvariant]
  {hD : Continuous D} {T : ι → lieAlgebra D} {c J : ℝ} (r : V ↪ ℕ)
  (hm : IsFreeModel o u Ji m₀ s a₀ C ev n T Λ J)
  (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ)
  (hUl : IsUnitaryLink b f (linkU D) (linkUrev D))
  (hb : IsLinkBasis μ hD hU T b ev o c)
  {z₀ : G} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (Fintype.card n)) (hz₀ : D z₀ = ζ • 1)

include hm hb hζ hz₀ in
/-- **The number of the fermions** is that of the filling, up to the energy. -/
theorem abs_sub_fullNumber_le {χ : ConfigL2 (E ⊕ V) (κ × Finset n)}
    (hχ : χ ∈ physicalSubspace b (FermionFock.basis n) Λ (fun _ : V ↦ FermionFock.matter D) o ∅)
    (hy : χ y ≠ 0) :
    |(totalNumber Finset.card y : ℝ) - Fintype.card n * fullNumber s (fillingOf y)| ≤
      Fintype.card n / J * ∑ i, freeEnergy o u s m₀ Ji i y := by
  classical
  have hl := fun g ↦ (hb.isAdjoint_translations g).1
  have hr := fun g ↦ (hb.isAdjoint_translations g).2
  have hJ := hm.pos
  have hN1 : (1 : ℝ) ≤ Fintype.card n := by exact_mod_cast Fintype.card_pos
  let q : E → ℝ := fun e ↦ if (y (.inl e)).1 = o then 0 else 1
  have hq0 : ∀ e, 0 ≤ q e := fun e ↦ by simp only [q]; split_ifs <;> norm_num
  have hq : ∀ e, 2 * q e ≤ (u false e (y (.inl e)).1 + u true e (y (.inl e)).1) / J := fun e ↦ by
    simp only [q]
    split_ifs with h
    · rw [h, hm.vacuum, hm.vacuum]; simp
    · rw [le_div_iff₀ hJ]
      linarith [hm.le_electric false e _ h, hm.le_electric true e _ h]
  let w : V → ℝ := fun v ↦
    (if s v then m₀ * (Fintype.card n - ((y (.inr v)).2.card : ℝ)) else 0) / J
  have hle : ∀ v, ((y (.inr v)).2.card : ℝ) ≤ Fintype.card n := fun v ↦ by
    exact_mod_cast (y (.inr v)).2.card_le_univ
  have hw0 : ∀ v, 0 ≤ w v := fun v ↦ by
    simp only [w]
    refine div_nonneg ?_ hJ.le
    split_ifs
    · exact mul_nonneg (hJ.le.trans hm.le_mass) (sub_nonneg.2 (hle v))
    · exact le_rfl
  -- one vertex
  have hone : ∀ v, |((y (.inr v)).2.card : ℝ) -
      Fintype.card n * (if (s v || fillingOf y v) = true then 1 else 0)| ≤
      Fintype.card n * (w v + ∑ e, ((if Λ.src e = v then q e else 0) +
        if Λ.dst e = v then q e else 0)) := fun v ↦ by
    have hS0 : 0 ≤ ∑ e, ((if Λ.src e = v then q e else 0) + if Λ.dst e = v then q e else 0) :=
      Finset.sum_nonneg fun e _ ↦ add_nonneg (by split_ifs; exacts [hq0 e, le_rfl])
        (by split_ifs; exacts [hq0 e, le_rfl])
    by_cases hv : s v = true
    · rw [hv, Bool.true_or, ite_eq_left rfl, mul_one, abs_sub_comm,
        abs_of_nonneg (sub_nonneg.2 (hle v))]
      have h1 : (Fintype.card n : ℝ) - (y (.inr v)).2.card ≤ w v := by
        simp only [w, hv, ite_true]
        rw [le_div_iff₀ hJ, mul_comm]
        exact mul_le_mul_of_nonneg_right hm.le_mass (sub_nonneg.2 (hle v))
      calc _ ≤ w v := h1
        _ ≤ 1 * (w v + _) := by rw [one_mul]; exact le_add_of_nonneg_right hS0
        _ ≤ _ := mul_le_mul_of_nonneg_right hN1 (add_nonneg (hw0 v) hS0)
    · rw [Bool.not_eq_true] at hv
      rw [hv, Bool.false_or]
      have hR0 : 0 ≤ (Fintype.card n : ℝ) * (w v + ∑ e, ((if Λ.src e = v then q e else 0) +
        if Λ.dst e = v then q e else 0)) := mul_nonneg (by linarith) (add_nonneg (hw0 v) hS0)
      by_cases hf : (y (.inr v)).2.card = Fintype.card n
      · have hf' : fillingOf y v = true := decide_eq_true hf
        rw [ite_eq_left hf', hf, mul_one, sub_self, abs_zero]
        exact hR0
      · have hf' : fillingOf y v ≠ true := fun h ↦ hf (of_decide_eq_true h)
        rw [ite_eq_right hf', mul_zero, sub_zero, abs_of_nonneg (Nat.cast_nonneg _)]
        by_cases he : ∀ e, Λ.src e = v ∨ Λ.dst e = v → (y (.inl e)).1 = o
        · rcases card_eq_of_mem_physicalSubspace_of_incident hl hr hU hb.vacuum hζ hz₀ hχ hy v he
            with h | h
          · rw [h, Nat.cast_zero]
            exact hR0
          · exact absurd h hf
        · push Not at he
          obtain ⟨e, h1, h2⟩ := he
          have h3 : q e = 1 := ite_eq_right h2
          have h4 : (1 : ℝ) ≤ ∑ e, ((if Λ.src e = v then q e else 0) +
              if Λ.dst e = v then q e else 0) := by
            refine le_trans ?_ (Finset.single_le_sum (f := fun e ↦
              (if Λ.src e = v then q e else 0) + if Λ.dst e = v then q e else 0)
              (fun e _ ↦ add_nonneg
                (by split_ifs; exacts [hq0 e, le_rfl]) (by split_ifs; exacts [hq0 e, le_rfl]))
                  (Finset.mem_univ e))
            simp only [h3]
            rcases h1 with h1 | h1
            · rw [ite_eq_left h1]; split_ifs <;> norm_num
            · rw [ite_eq_left h1]; split_ifs <;> norm_num
          calc _ ≤ (Fintype.card n : ℝ) * 1 := by rw [mul_one]; exact hle v
            _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [hw0 v]) (by linarith)
  -- the sum
  have h1 : (totalNumber Finset.card y : ℝ) - Fintype.card n * fullNumber s (fillingOf y) =
      ∑ v, (((y (.inr v)).2.card : ℝ) -
        Fintype.card n * (if (s v || fillingOf y v) = true then 1 else 0)) := by
    rw [totalNumber, fullNumber, Finset.card_filter, Finset.sum_sub_distrib, ← Finset.mul_sum]
    push_cast
    rfl
  have h2 : ∑ v, ∑ e, ((if Λ.src e = v then q e else 0) + if Λ.dst e = v then q e else 0) =
      ∑ e, 2 * q e := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq,
      ite_eq_left (Finset.mem_univ _), ite_eq_left (Finset.mem_univ _), two_mul]
  have h3 : 0 ≤ ∑ c, if idleValue o ∅ c y = 1 then 0 else Ji := Finset.sum_nonneg fun c _ ↦ by
    split_ifs
    exacts [le_rfl, hJ.le.trans hm.le_idle]
  rw [h1]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun v _ ↦ hone v).trans ?_)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, h2, div_mul_eq_mul_div, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by linarith)
  rw [sum_freeEnergy hm.add_eq, ← Finset.sum_div, add_div, add_div, ← add_assoc]
  have h4 : ∑ e, 2 * q e ≤ (∑ e, a₀ * ev (y (.inl e)).1) / J := by
    rw [Finset.sum_div]
    exact Finset.sum_le_sum fun e _ ↦ by rw [← hm.add_eq]; exact hq e
  have h5 := div_nonneg h3 hJ.le
  linarith

include hU hb in
/-- **The states of the fillings are gauge invariant** and have `N` fermions at each full vertex. -/
theorem ketL2_fillingState_mem (hdet : ∀ g, (D g).det = 1) (ν : V → Bool) :
    (ketL2 (fillingState n E o s ν) : ConfigL2 (E ⊕ V) (κ × Finset n)) ∈
      physicalSubspace b (FermionFock.basis n) Λ (fun _ : V ↦ FermionFock.matter D) o ∅ ⊓
        numberSubspace κ V E Finset.card (Fintype.card n * fullNumber s ν) := by
  classical
  have h1 : fillingState n E o s ν = pattern o fun v ↦ s v || ν v := funext fun c ↦ by
    rcases c with e | v <;> rfl
  refine ⟨?_, fun x hx ↦ ?_⟩
  · rw [h1]
    exact ketL2_pattern_mem_physicalSubspace (fun g ↦ (hb.isAdjoint_translations g).1)
      (fun g ↦ (hb.isAdjoint_translations g).2) hU hdet hb.vacuum _
  · rw [ketL2_apply]
    exact ite_eq_right fun h ↦ hx (by rw [h, totalNumber_fillingState])

include hUl hb hζ hz₀

/-- **Energies from fillings.** If `Φ(ν) ≥ e₀ + N ξ K(ν)` for all fillings, with `K(ν)` the number
of the full vertices and `N |ξ| ≤ J / 2`, the energy of every gauge-invariant state with `M₁`
fermions is at least `e₀ + ξ M₁`, up to an error of the fifth order for each site. For every filling
`ν` there is a gauge-invariant state with `N K(ν)` fermions and the energy at most `Φ(ν)`, up to the
same error. -/
theorem energies_of_fillings [Fintype P] (hN : 3 ≤ Fintype.card n) (hdet : ∀ g, (D g).det = 1)
    (htr : ∀ g e x, Commute (diagonalEnd b fun k ↦ (u g e k : ℂ)) (leftHom D x) ∧
      Commute (diagonalEnd b fun k ↦ (u g e k : ℂ)) (rightHom D x))
    (hsp : HasSimplePlaquettes plaq) {τ : Finset (E ⊕ V) → ℝ} {a : ℝ}
    (hT : IsBoundedFamily (freeEnergy o u s m₀ Ji) freeSupport J (freeSpace b Λ o u Ji m₀ s r)
      (∑ i, couplingFamily b Λ plaq β t r i) τ) (hτ : HasWeight 4 τ a) (ha0 : 0 < a)
    (ha : a ≤ 1 / 400) :
    (∀ (M₁ : ℕ) (e₀ ξ : ℝ), Fintype.card n * |ξ| ≤ J / 2 →
      (∀ ν, e₀ + Fintype.card n * ξ * fullNumber s ν ≤ fillingEnergy b plaq β t r hm ν) →
      ∀ ψ ∈ physicalSubspace b (FermionFock.basis n) Λ (fun _ : V ↦ FermionFock.matter D) o ∅ ⊓
        numberSubspace κ V E Finset.card M₁, ‖ψ‖ = 1 → ∀ φ : ConfigL2 (E ⊕ V) (κ × Finset n),
        (∀ x, φ x = ((∑ i, freeEnergy o u s m₀ Ji i x : ℝ) : ℂ) * ψ x) →
        e₀ + ξ * M₁ - 3 * 10 ^ 9 * a ^ 5 * J * Fintype.card (E ⊕ V) ≤
          (⟪ψ, φ + (∑ i, quarkTerm b Λ plaq β t r i) ψ⟫_ℂ).re) ∧
    ∀ ν, ∃ ψ ∈ physicalSubspace b (FermionFock.basis n) Λ (fun _ : V ↦ FermionFock.matter D) o ∅ ⊓
        numberSubspace κ V E Finset.card (Fintype.card n * fullNumber s ν), ‖ψ‖ = 1 ∧
      ∃ φ : ConfigL2 (E ⊕ V) (κ × Finset n),
        (∀ x, φ x = ((∑ i, freeEnergy o u s m₀ Ji i x : ℝ) : ℂ) * ψ x) ∧
        (⟪ψ, φ + (∑ i, quarkTerm b Λ plaq β t r i) ψ⟫_ℂ).re ≤
          fillingEnergy b plaq β t r hm ν + 3 * 10 ^ 9 * a ^ 5 * J * Fintype.card (E ⊕ V) := by
  constructor
  · intro M₁ e₀ ξ hξ hlow ψ hψ hψ1 φ hφ
    obtain ⟨U, hU0, hU1, -, hU3, -⟩ := exists_form_fillings r hm hU hUl hb htr hζ hz₀ hN hsp hT hτ
      ha0 ha M₁ rfl
    obtain ⟨hs, h1⟩ := hU3 ψ hψ φ hφ
    refine le_trans ?_ h1
    rw [hψ1, one_pow, mul_one]
    refine sub_le_sub_right ?_ _
    set χ := U ψ with hχ
    have hχK := hU1 ψ hψ
    have hn1 : ∑' y, ‖χ y‖ ^ 2 = 1 := by
      have h2 : ‖χ‖ = 1 := by
        rw [hχ, ← hψ1]
        exact ContinuousLinearMap.norm_map_of_mem_unitary hU0 ψ
      rw [FluxTail.tsum_norm_sq, h2, one_pow]
    have hns : Summable fun y ↦ ‖χ y‖ ^ 2 := FluxTail.summable_norm_sq χ
    have hΦs : Summable fun y ↦ fillingEnergy b plaq β t r hm (fillingOf y) * ‖χ y‖ ^ 2 := by
      refine Summable.of_norm_bounded (hns.mul_left (∑ ν, |fillingEnergy b plaq β t r hm ν|))
        fun y ↦ ?_
      rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg ‖χ y‖)]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      exact Finset.single_le_sum (f := fun ν ↦ |fillingEnergy b plaq β t r hm ν|)
        (fun ν _ ↦ abs_nonneg _) (Finset.mem_univ _)
    have key : ∀ y, (e₀ + ξ * M₁) * ‖χ y‖ ^ 2 ≤
        1 / 2 * ((∑ i, freeEnergy o u s m₀ Ji i y) * ‖χ y‖ ^ 2) +
          fillingEnergy b plaq β t r hm (fillingOf y) * ‖χ y‖ ^ 2 := fun y ↦ by
      by_cases hy : χ y = 0
      · rw [hy]; simp
      · have h2 := abs_sub_fullNumber_le hm hU hb hζ hz₀ hχK.1 hy
        have h3 : totalNumber Finset.card y = M₁ := by
          by_contra h0
          exact hy (hχK.2 y h0)
        rw [h3] at h2
        have h4 := hlow (fillingOf y)
        have h5 : 0 ≤ ∑ i, freeEnergy o u s m₀ Ji i y := Finset.sum_nonneg fun i _ ↦ hm.nonneg i y
        have h6 : ξ * (M₁ - Fintype.card n * fullNumber s (fillingOf y)) ≤
            1 / 2 * ∑ i, freeEnergy o u s m₀ Ji i y := by
          refine (le_abs_self _).trans ?_
          rw [abs_mul]
          refine (mul_le_mul_of_nonneg_left h2 (abs_nonneg _)).trans ?_
          rw [← mul_assoc]
          refine mul_le_mul_of_nonneg_right ?_ h5
          rw [← mul_div_assoc, div_le_iff₀ hm.pos]
          linarith
        rw [← mul_assoc, ← add_mul]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        linarith
    have h2 := Summable.tsum_le_tsum key (hns.mul_left _) ((hs.mul_left _).add hΦs)
    rw [tsum_mul_left, hn1, mul_one, (hs.mul_left _).tsum_add hΦs, tsum_mul_left] at h2
    refine h2.trans (add_le_add_left (mul_le_mul_of_nonneg_right (by linarith) ?_) _)
    exact tsum_nonneg fun x ↦ mul_nonneg (Finset.sum_nonneg fun i _ ↦ hm.nonneg i x) (sq_nonneg _)
  · intro ν
    obtain ⟨U, hU0, -, hU2, -, hU4⟩ := exists_form_fillings r hm hU hUl hb htr hζ hz₀ hN hsp hT hτ
      ha0 ha (Fintype.card n * fullNumber s ν) rfl
    refine ⟨_, hU2 _ (ketL2_fillingState_mem hU hb hdet ν), ?_, hU4 ν⟩
    rw [ContinuousLinearMap.norm_map_of_mem_unitary (Unitary.star_mem hU0),
      LocalCutoff.norm_ketL2_eq_one]

end MatterSites

end YangMills

end LGT

end
